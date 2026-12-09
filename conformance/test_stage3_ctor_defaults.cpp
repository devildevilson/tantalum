// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta/format_v0.h"
#include "ta_compiler/compiler.hpp"
#include "ta_runtime/crypto.h"

#include <cstdlib>
#include <iostream>
#include <string>

namespace {

int g_failures = 0;

#define CHECK_EQ(actual, expected)                                                      \
  do {                                                                                  \
    auto _a = (actual);                                                                 \
    auto _e = (expected);                                                               \
    if (_a != _e) {                                                                     \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_EQ failed: " #actual          \
                << " (" << static_cast<long long>(_a) << ") != " #expected              \
                << " (" << static_cast<long long>(_e) << ")\n";                         \
      ++g_failures;                                                                     \
      return;                                                                           \
    }                                                                                   \
  } while (0)

#define CHECK_TRUE(cond)                                                                \
  do {                                                                                  \
    if (!(cond)) {                                                                      \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_TRUE failed: " #cond "\n";    \
      ++g_failures;                                                                     \
      return;                                                                           \
    }                                                                                   \
  } while (0)

void test_negative_ctor_and_copy_rules() {
  ta_comp::compile_options opts;

  // 1. Reading uninitialized field inside ctor rejected
  {
    auto r = ta_comp::compile_source(
        "module cneg1\n"
        "class s {\n"
        "  a : i32\n"
        "  b : i32\n"
        "  ctor() { a = b; b = 1 }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("uninitialized field") != std::string::npos);
  }

  // 2. Compound assignment on uninitialized field inside ctor rejected
  {
    auto r = ta_comp::compile_source(
        "module cneg2\n"
        "class s {\n"
        "  b : i32\n"
        "  ctor() { b += 1 }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("uninitialized field") != std::string::npos);
  }

  // 3. Constructor failing to initialize field rejected
  {
    auto r = ta_comp::compile_source(
        "module cneg3\n"
        "class s {\n"
        "  a : i32 = 4\n"
        "  b : i32\n"
        "  ctor() {}\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("does not initialize field 'b'") != std::string::npos);
  }

  // 4. Conditional initialization without else leaves field uninitialized -> rejected
  {
    auto r = ta_comp::compile_source(
        "module cneg4\n"
        "class s {\n"
        "  b : i32\n"
        "  ctor(flag : bool) { if flag { b = 1 } }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("does not initialize field 'b'") != std::string::npos);
  }

  // 5. Using `this` before all fields are initialized rejected
  {
    auto r = ta_comp::compile_source(
        "module cneg5\n"
        "class s {\n"
        "  b : i32\n"
        "  fn helper(this : self) : i32 { return this.b }\n"
        "  ctor() { x := this.helper(); b = x }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("before all fields are initialized") != std::string::npos);
  }

  // 6. Calling deleted default ctor `ctor() = delete` with `{}` rejected
  {
    auto r = ta_comp::compile_source(
        "module cneg6\n"
        "class s {\n"
        "  x : i32 = 1\n"
        "  ctor() = delete\n"
        "}\n"
        "fn f() : i32 { a : s = {}; return a.x }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("deleted") != std::string::npos);
  }

  // 7. Strict explicit: cannot implicitly pass `5` to `fn g(x : s)` (must write `g(s{5})`)
  {
    auto r = ta_comp::compile_source(
        "module cneg7\n"
        "class s {\n"
        "  x : i32\n"
        "  ctor(v : i32) { x = v }\n"
        "}\n"
        "fn g(a : s) : i32 { return a.x }\n"
        "fn f() : i32 { return g(5) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("mismatch") != std::string::npos);
  }

  // 8. `copy = delete` makes class move-only
  {
    auto r = ta_comp::compile_source(
        "module cneg8\n"
        "class nocopy {\n"
        "  x : i32\n"
        "  copy = delete\n"
        "}\n"
        "fn f() : i32 { a : nocopy = {1}; b := a; return b.x }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("move-only") != std::string::npos);
  }

  // 9. `move = delete` forbids explicit `move`
  {
    auto r = ta_comp::compile_source(
        "module cneg9\n"
        "class pinned {\n"
        "  x : i32\n"
        "  move = delete\n"
        "}\n"
        "fn f() : i32 { a : pinned = {1}; b := move a; return b.x }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("deleted") != std::string::npos);
  }

  // 10. Fallible `ctor(i32) : error` cannot directly initialize plain `C` (requires `variant(C, error)`)
  {
    auto r = ta_comp::compile_source(
        "module cneg10\n"
        "class fobj {\n"
        "  x : i32\n"
        "  ctor(v : i32) : error { x = v; return error(0) }\n"
        "}\n"
        "fn f() : i32 { a : fobj = {5}; return a.x }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("variant") != std::string::npos);
  }
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage3_ctor_defaults <ta_cli> <ctor_defaults_demo.ta>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }

  test_negative_ctor_and_copy_rules();

  // Execute built-in `ta test` over ctor_defaults_demo.ta!
  std::string cmd = std::string("\"") + argv[1] + "\" test \"" + argv[2] + "\"";
  int rc = std::system(cmd.c_str());
  if (rc != 0) {
    std::cerr << "ta test failed with rc=" << rc << "\n";
    ++g_failures;
  }

  if (g_failures == 0) {
    std::cout << "test_stage3_ctor_defaults: ALL PASSED\n";
    return 0;
  }
  std::cerr << "test_stage3_ctor_defaults: " << g_failures << " failure(s)\n";
  return 1;
}
