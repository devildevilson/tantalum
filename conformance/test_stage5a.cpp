// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta_compiler/compiler.hpp"
#include "ta_runtime/crypto.h"

#include <cstdlib>
#include <iostream>
#include <string>

namespace {

int g_failures = 0;

#define CHECK_TRUE(cond)                                                               \
  do {                                                                                 \
    if (!(cond)) {                                                                     \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_TRUE failed: " #cond "\n";   \
      ++g_failures;                                                                    \
    }                                                                                  \
  } while (0)

void test_negative_stage5a_rules() {
  ta_comp::compile_options opts;
  opts.include_tests = false;

  // 1. Bare single-arg ctor `a : box_i = 5` is REJECTED (must use `{5}` or `box_i{5}`)
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg1\n"
        "class box_i {\n"
        "  x : i32 = 0\n"
        "  ctor(v : i32) { x = v }\n"
        "}\n"
        "fn f() : i32 { a : box_i = 5; return a.x }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("{...}") != std::string::npos);
  }

  // 2. `swap = delete` rejects `swap(a, b)`
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg2\n"
        "class noswap {\n"
        "  x : i32 = 1\n"
        "  swap = delete\n"
        "}\n"
        "fn f() { a : mut noswap = {}; b : mut noswap = {}; swap(a, b) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("not swappable") != std::string::npos);
  }

  // 3. `swap(a, b)` rejects immutable binding
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg3\n"
        "fn f() { a := 1; b : mut = 2; swap(a, b) }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 4. `copy = default` on class with move-only field is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg4\n"
        "class nocopy { x : i32 = 1; copy = delete }\n"
        "class bad_wrap { inner : nocopy; copy = default }\n"
        "fn f() {}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("not copyable") != std::string::npos);
  }

  // 5. `ctor() = default` on class with non-defaultable field is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg5\n"
        "class nodef { x : i32; ctor() = delete }\n"
        "class bad_wrap { inner : nodef; ctor() = default }\n"
        "fn f() {}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("not default-constructible") != std::string::npos);
  }

  // 6. `for x : mut = ro_view` rejects read-only `view(i32)`
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg6\n"
        "fn f(v : view(i32)) { for x : mut = v { x += 1 } }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("read-only") != std::string::npos);
  }

  // 7. Old `for i in 0..5` syntax is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg7\n"
        "fn f() { for i in 0..5 {} }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 8. Heterogeneous tuple index out of bounds & runtime index rejected
  {
    auto r1 = ta_comp::compile_source(
        "module s5a_neg8a\n"
        "fn f() : i32 { t := {1, 2.5}; return t[2] }\n",
        opts);
    CHECK_TRUE(!r1.ok());
    CHECK_TRUE(r1.error.find("out of bounds") != std::string::npos);

    auto r2 = ta_comp::compile_source(
        "module s5a_neg8b\n"
        "fn f(i : usize) : i32 { t := {1, 2.5}; return t[i] }\n",
        opts);
    CHECK_TRUE(!r2.ok());
  }

  // 9. Duplicate concrete overload rejected
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg9\n"
        "fn dup(x : i32) : i32 { return x }\n"
        "fn dup(y : i32) : i32 { return y + 1 }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("duplicate function overload") != std::string::npos);
  }

  // 10. Ambiguous interface overload rejected
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg10\n"
        "interface ia { a : i32 }\n"
        "interface ib { b : i32 }\n"
        "class ab : ia, ib { a : i32 = 1; b : i32 = 2 }\n"
        "fn pick(x : ia) : i32 { return x.a }\n"
        "fn pick(x : ib) : i32 { return x.b }\n"
        "fn f() : i32 { v : ab = {}; return pick(v) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("ambiguous") != std::string::npos);
  }

  // 11. Ambiguous integer literal overload (i16 vs i64) rejected
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg11\n"
        "fn g(x : i16) : i32 { return 1 }\n"
        "fn g(x : i64) : i32 { return 2 }\n"
        "fn f() : i32 { return g(10) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("ambiguous") != std::string::npos);
  }

  // 12. Exporting two overloads with the same name in one export block rejected
  {
    auto r = ta_comp::compile_source(
        "module s5a_neg12\n"
        "export v1 {\n"
        "  fn exp_f(x : i32) : i32 { return x }\n"
        "  fn exp_f(x : i64) : i64 { return x }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("cannot export multiple overloads") != std::string::npos);
  }
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage5a <ta_cli> <stage5a_demo.ta>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }

  test_negative_stage5a_rules();

  const std::string ta_cli = argv[1];
  const std::string demo_ta = argv[2];
  std::string cmd = "\"" + ta_cli + "\" test \"" + demo_ta + "\"";
  int rc = std::system(cmd.c_str());
  CHECK_TRUE(rc == 0);

  if (g_failures == 0) {
    std::cout << "test_stage5a: ALL PASSED\n";
    return 0;
  }
  std::cerr << "test_stage5a: " << g_failures << " failure(s)\n";
  return 1;
}
