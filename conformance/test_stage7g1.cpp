// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta_compiler/compiler.hpp"
#include "ta_runtime/error_registry.h"
#include "ta_runtime/loader.h"

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace {

int g_failures = 0;

#define CHECK_TRUE(cond)                                                               \
  do {                                                                                 \
    if (!(cond)) {                                                                     \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_TRUE failed: " #cond "\n";   \
      ++g_failures;                                                                    \
    }                                                                                  \
  } while (0)

#define CHECK_EQ(a, b)                                                                 \
  do {                                                                                 \
    auto _va = (a);                                                                    \
    auto _vb = (b);                                                                    \
    if (_va != _vb) {                                                                  \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_EQ failed: " #a " (" << _va  \
                << ") != " #b " (" << _vb << ")\n";                                    \
      ++g_failures;                                                                    \
    }                                                                                  \
  } while (0)

void expect_compile_fail(const std::string &src, const std::string &substr, int line,
                         ta_comp::compile_options opts = {}) {
  auto r = ta_comp::compile_source(src, opts);
  if (r.ok()) {
    std::cerr << __FILE__ << ":" << line << " expected compile failure containing '" << substr
              << "', but compilation succeeded!\n";
    ++g_failures;
    return;
  }
  if (!substr.empty() && r.error.find(substr) == std::string::npos) {
    std::cerr << __FILE__ << ":" << line << " expected error containing '" << substr
              << "', got: " << r.error << "\n";
    ++g_failures;
  }
}

void write_text_file(const fs::path &p, const std::string &txt) {
  fs::create_directories(p.parent_path());
  std::ofstream f(p, std::ios::binary | std::ios::trunc);
  f << txt;
}

void test_negative_stage7g1_rules() {
  // 1. Compile-time string literal index out of bounds
  expect_compile_fail(
      "module s7g1_n1\n"
      "fn bad() : u8 { return \"abc\"[5] }\n",
      "string literal index 5 out of bounds", __LINE__);

  // 2. Compile-time UTF-16 string literal index out of bounds
  expect_compile_fail(
      "module s7g1_n2\n"
      "fn bad() : c16 { return c16\"ab\"[2] }\n",
      "string literal index 2 out of bounds", __LINE__);

  // 3. Compile-time fixed array index out of bounds
  expect_compile_fail(
      "module s7g1_n3\n"
      "fn bad() : i32 {\n"
      "  a : array(i32, 3) = {1, 2, 3}\n"
      "  return a[3]\n"
      "}\n",
      "array index 3 out of bounds", __LINE__);

  // 4. Forward declaration with missing implementation
  expect_compile_fail(
      "module s7g1_n4\n"
      "fn ghost(x : i32) : i32\n"
      "fn caller() : i32 { return ghost(1) }\n",
      "has no implementation", __LINE__);

  // 5. Forward declaration signature mismatch
  expect_compile_fail(
      "module s7g1_n5\n"
      "fn f(x : i32) : i32\n"
      "fn f(x : i32) : i64 { return i64(x) }\n",
      "does not match forward declaration", __LINE__);

  // 6. return / break inside defer rejected
  expect_compile_fail(
      "module s7g1_n6a\n"
      "fn bad() : i32 {\n"
      "  defer { return 1 }\n"
      "  return 0\n"
      "}\n",
      "not allowed inside 'defer'", __LINE__);

  expect_compile_fail(
      "module s7g1_n6b\n"
      "fn bad() : void {\n"
      "  while true {\n"
      "    defer { break }\n"
      "  }\n"
      "}\n",
      "not allowed inside 'defer'", __LINE__);

  // 7. errdefer inside non-error-returning function rejected
  expect_compile_fail(
      "module s7g1_n7\n"
      "fn bad() : i32 {\n"
      "  errdefer { x := 1 }\n"
      "  return 0\n"
      "}\n",
      "'errdefer' can only be used", __LINE__);

  // 8. Non-bool condition in C-style for rejected
  expect_compile_fail(
      "module s7g1_n8\n"
      "fn bad() : void {\n"
      "  for i : mut = 0; i; i += 1 {}\n"
      "}\n",
      "for condition must be explicit 'bool'", __LINE__);

  // 9. Duplicate integer match arm rejected
  expect_compile_fail(
      "module s7g1_n9\n"
      "fn bad(x : i32) : void {\n"
      "  match x {\n"
      "    1 {}\n"
      "    1 {}\n"
      "  }\n"
      "}\n",
      "duplicate match arm value", __LINE__);

  // 10. `default` argument for parameter without default value rejected
  expect_compile_fail(
      "module s7g1_n10\n"
      "fn f(a : i32, b : i32 = 2) : i32 { return a + b }\n"
      "fn bad() : i32 { return f(default, 3) }\n",
      "has no default value", __LINE__);

  // 11. Destructuring assignment into immutable variable rejected
  expect_compile_fail(
      "module s7g1_n11\n"
      "fn bad() : void {\n"
      "  a := 1\n"
      "  b : mut = 2\n"
      "  {a, b} = {b, a}\n"
      "}\n",
      "immutable variable 'a'", __LINE__);

  // 12. .get_mut on read-only view rejected
  expect_compile_fail(
      "module s7g1_n12\n"
      "fn bad(v : view(i32)) : void {\n"
      "  r := v.get_mut(0)\n"
      "}\n",
      "cannot call .get_mut() on read-only", __LINE__);
}

void test_error_registry_hash_and_quota(const std::string &ta_bin) {
  // 1. Stress O(1) open-addressing hash table with 10,000 unique keys + re-intern lookup
  ta_error_registry_t *reg = ta_error_registry_create();
  CHECK_TRUE(reg != nullptr);
  constexpr uint32_t N = 10000;
  std::vector<uint32_t> ids(N, 0);
  for (uint32_t i = 0; i < N; ++i) {
    std::string k = "int:deadbeef:mod::err_" + std::to_string(i);
    std::string p = "mod::err_" + std::to_string(i);
    CHECK_EQ(ta_error_intern_with_meta(reg, k.c_str(), "demo/lib", 8, p.c_str(), p.size(), &ids[i]), TA_OK);
    CHECK_EQ(ids[i], i + 1u);
  }
  for (uint32_t i = 0; i < N; ++i) {
    std::string k = "int:deadbeef:mod::err_" + std::to_string(i);
    uint32_t id2 = 0;
    CHECK_EQ(ta_error_intern_with_meta(reg, k.c_str(), "demo/lib", 8, "x", 1, &id2), TA_OK);
    CHECK_EQ(id2, ids[i]);
  }
  ta_error_registry_destroy(reg);

  // 2. Verify max_errors_per_lib quota enforcement in ta_lib_open
  fs::path tmp = fs::temp_directory_path() / "ta_stage7g1_quota";
  std::error_code ec;
  fs::remove_all(tmp, ec);
  fs::create_directories(tmp);
  fs::path src = tmp / "errs.ta";
  fs::path obj = tmp / "errs.taobj";
  fs::path dyn = tmp / "errs.tadyn";
  write_text_file(
      src,
      "module quota_mod\n"
      "error e { a, b, c }\n"
      "export v1 {\n"
      "  fn get_e() : error { return e::c }\n"
      "}\n");
  {
    std::string cmd = "\"" + ta_bin + "\" compile \"" + src.string() + "\" -o \"" + obj.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }
  {
    std::string cmd = "\"" + ta_bin + "\" link --in \"" + obj.string() + "\" --out \"" + dyn.string() +
                      "\" --id ta.test.quota --export-name v1";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }

  ta_error_registry_t *qreg = ta_error_registry_create();
  ta_lib_handle_t *h = nullptr;
  uint32_t init_err = 0;
  // Cap at 2 -> library has 3 errors -> MUST be rejected!
  ta_lib_read_opts_t opts_low{nullptr, qreg, nullptr, 0, 2};
  CHECK_EQ(ta_lib_open(dyn.string().c_str(), &opts_low, &h, &init_err), TA_ERR_OUT_OF_MEMORY);
  CHECK_TRUE(h == nullptr);

  // Cap at 3 -> allowed!
  ta_lib_read_opts_t opts_ok{nullptr, qreg, nullptr, 0, 3};
  CHECK_EQ(ta_lib_open(dyn.string().c_str(), &opts_ok, &h, &init_err), TA_OK);
  CHECK_TRUE(h != nullptr);
  uint32_t fini_err = 0;
  CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
  ta_error_registry_destroy(qreg);
  fs::remove_all(tmp, ec);
}

void test_multifile_forward_decl(const std::string &ta_bin) {
  fs::path tmp = fs::temp_directory_path() / "ta_stage7g1_fwd";
  std::error_code ec;
  fs::remove_all(tmp, ec);
  fs::create_directories(tmp);
  fs::path a = tmp / "decl.ta";
  fs::path b = tmp / "impl.ta";
  write_text_file(
      a,
      "module split_mod\n"
      "fn add_pair(x : i32, y : i32) : i32\n"
      "test \"multi-file forward decl\" {\n"
      "  assert(add_pair(19, 23) == 42)\n"
      "}\n");
  write_text_file(
      b,
      "module split_mod\n"
      "impl { fn add_pair(x : i32, y : i32) : i32 { return x + y } }\n");

  std::string cmd = "\"" + ta_bin + "\" test -O2 \"" + a.string() + "\" \"" + b.string() + "\"";
  CHECK_EQ(std::system(cmd.c_str()), 0);
  fs::remove_all(tmp, ec);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage7g1 <ta-bin> <fixtures-dir>\n";
    return 2;
  }
  const std::string ta_bin = argv[1];
  const fs::path fixtures = argv[2];

  test_negative_stage7g1_rules();
  test_error_registry_hash_and_quota(ta_bin);
  test_multifile_forward_decl(ta_bin);

  const fs::path demo = fixtures / "core" / "control_flow_defer.ta";
  for (const char *opt : {"-O0", "-O2"}) {
    std::string cmd = "\"" + ta_bin + "\" test " + opt + " \"" + demo.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }

  if (g_failures > 0) {
    std::cerr << "Stage 7G-1 conformance tests failed: " << g_failures << " failure(s)\n";
    return 1;
  }
  std::cout << "Stage 7G-1 conformance tests PASSED!\n";
  return 0;
}
