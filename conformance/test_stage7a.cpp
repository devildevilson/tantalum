// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta_compiler/compiler.hpp"
#include "ta_runtime/loader.h"

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <unistd.h>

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

bool write_file(const std::filesystem::path &p, const std::string &s) {
  std::ofstream ofs(p, std::ios::binary);
  return static_cast<bool>(ofs.write(s.data(), static_cast<std::streamsize>(s.size())));
}

void test_negative_stage7a_rules() {
  ta_comp::compile_options opts;

  // 1. Invalid UTF-8 bytes in .ta source rejected
  {
    std::string bad_utf8 = "module s7a_n1\nfn f() { s := \"\xFF\xFE\" }\n";
    auto r = ta_comp::compile_source(bad_utf8, opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("UTF-8") != std::string::npos);
  }

  // 2. Empty char literal '' rejected
  {
    auto r = ta_comp::compile_source("module s7a_n2\nfn f() { c := '' }\n", opts);
    CHECK_TRUE(!r.ok());
  }

  // 3. Multi-character char literal 'ab' rejected
  {
    auto r = ta_comp::compile_source("module s7a_n3\nfn f() { c := 'ab' }\n", opts);
    CHECK_TRUE(!r.ok());
  }

  // 4. Non-ASCII char in c8'ж' rejected
  {
    auto r = ta_comp::compile_source("module s7a_n4\nfn f() { c := c8'ж' }\n", opts);
    CHECK_TRUE(!r.ok());
  }

  // 5. Astral codepoint in c16'😀' rejected
  {
    auto r = ta_comp::compile_source("module s7a_n5\nfn f() { c := c16'😀' }\n", opts);
    CHECK_TRUE(!r.ok());
  }

  // 6. Unknown string literal prefix foo"bar" rejected
  {
    auto r = ta_comp::compile_source("module s7a_n6\nfn f() { s := foo\"bar\" }\n", opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("prefix") != std::string::npos);
  }

  // 7. Mixing view(u8) and view(c8) without explicit conversion rejected
  {
    auto r = ta_comp::compile_source(
        "module s7a_n7\n"
        "fn f() : bool { return \"abc\" == c8\"abc\" }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 8. Numeric interface constraints strictly reject mismatched numeric categories
  {
    auto r1 = ta_comp::compile_source(
        "module s7a_n8a\n"
        "fn only_s(x : signed) : i32 { return 1 }\n"
        "fn f() : i32 { return only_s(u32(1)) }\n",
        opts);
    CHECK_TRUE(!r1.ok());

    auto r2 = ta_comp::compile_source(
        "module s7a_n8b\n"
        "fn only_u(x : unsigned) : i32 { return 1 }\n"
        "fn f() : i32 { return only_u(i32(1)) }\n",
        opts);
    CHECK_TRUE(!r2.ok());

    auto r3 = ta_comp::compile_source(
        "module s7a_n8c\n"
        "fn only_i(x : integral) : i32 { return 1 }\n"
        "fn f() : i32 { return only_i(f64(1.0)) }\n",
        opts);
    CHECK_TRUE(!r3.ok());

    auto r4 = ta_comp::compile_source(
        "module s7a_n8d\n"
        "fn only_f(x : float) : i32 { return 1 }\n"
        "fn f() : i32 { return only_f(i32(1)) }\n",
        opts);
    CHECK_TRUE(!r4.ok());
  }

  // 9. `or` on non-error type i32 rejected
  {
    auto r = ta_comp::compile_source(
        "module s7a_n9\n"
        "fn f() : i32 { return 5 or 0 }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 10. `or` fallback type mismatch rejected
  {
    auto r = ta_comp::compile_source(
        "module s7a_n10\n"
        "error fail_e\n"
        "fn g() : variant(i32, error) { return fail_e }\n"
        "fn f() : i32 { return g() or f64(1.0) }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 11. Bare `error` with value fallback `err or 0` rejected
  {
    auto r = ta_comp::compile_source(
        "module s7a_n11\n"
        "error fail_e\n"
        "fn g() : error { return fail_e }\n"
        "fn f() { g() or 0 }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 12. Non-exiting `or { ... }` block without trailing value expression rejected
  {
    auto r = ta_comp::compile_source(
        "module s7a_n12\n"
        "error fail_e\n"
        "fn g() : variant(i32, error) { return fail_e }\n"
        "fn f() : i32 { return g() or { x := 1 } }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }
}

void test_error_owner_custom_lib_id(const std::string &ta_cli) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / ("ta_s7a_err_" + std::to_string(getpid()));
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  std::string src_ta = (tmp / "io_lib.ta").string();
  std::string obj_p  = (tmp / "io_lib.taobj").string();
  std::string exp_p  = (tmp / "io_lib.v1.taexp").string();
  std::string dyn_p  = (tmp / "io_lib.tadyn").string();

  CHECK_TRUE(write_file(src_ta,
      "module io_lib\n"
      "export v1 {\n"
      "  error io { eof, denied }\n"
      "  fn check_meta() : i32 {\n"
      "    if ta::error_str(io::eof) != \"io::eof\" { return -1 }\n"
      "    if ta::error_str(io::denied) != \"io::denied\" { return -2 }\n"
      "    if ta::error_owner(io::eof) != \"std/io\" || ta::error_module(io::eof) != \"io_lib\" { return -3 }\n"
      "    if ta::error_str(error(0)) != \"\" { return -4 }\n"
      "    return 42\n"
      "  }\n"
      "}\n"));

  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + src_ta + "\" -o \"" + obj_p +
                        "\" --emit-exp v1=\"" + exp_p + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" link --in \"" + obj_p +
                        "\" --export-from io_lib --export-exp \"" + exp_p +
                        "\" --out \"" + dyn_p + "\" --id std/io").c_str()), 0);

  ta_error_registry_t *ereg = ta_error_registry_create();
  ta_lib_handle_t *lib = nullptr;
  ta_lib_read_opts_t oopts{};
  oopts.error_registry = ereg;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(dyn_p.c_str(), &oopts, &lib, &init_err), TA_OK);
  CHECK_TRUE(lib != nullptr);
  if (lib) {
    void *fn_ptr = ta_lib_get_fn_by_name(lib, "v1", "check_meta");
    CHECK_TRUE(fn_ptr != nullptr);
    if (fn_ptr) {
      using fn_t = int32_t (*)();
      CHECK_EQ(reinterpret_cast<fn_t>(fn_ptr)(), 42);
    }
    uint32_t fini_err = 0;
    CHECK_EQ(ta_lib_close(lib, &fini_err), TA_OK);
  }
  ta_error_registry_destroy(ereg);
  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage7a <ta_cli> <stage7a_demo.ta>\n";
    return 2;
  }
  const std::string ta_cli  = argv[1];
  const std::string demo_ta = argv[2];

  test_negative_stage7a_rules();
  test_error_owner_custom_lib_id(ta_cli);

  std::string cmd = "\"" + ta_cli + "\" test \"" + demo_ta + "\"";
  CHECK_EQ(std::system(cmd.c_str()), 0);

  if (g_failures > 0) {
    std::cerr << "Stage 7A conformance FAILED with " << g_failures << " failure(s)\n";
    return 1;
  }
  std::cout << "Stage 7A conformance PASSED\n";
  return 0;
}
