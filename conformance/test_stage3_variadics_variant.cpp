// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta/format_v0.h"
#include "ta_compiler/compiler.hpp"
#include "ta_runtime/crypto.h"
#include "ta_runtime/error_registry.h"
#include "ta_runtime/format.h"
#include "ta_runtime/loader.h"

#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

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

bool read_bytes(const std::string &path, std::vector<uint8_t> &out) {
  std::ifstream ifs(path, std::ios::binary | std::ios::ate);
  if (!ifs) return false;
  auto sz = ifs.tellg();
  if (sz < 0) return false;
  out.resize(static_cast<size_t>(sz));
  ifs.seekg(0, std::ios::beg);
  return sz == 0 || static_cast<bool>(ifs.read(reinterpret_cast<char *>(out.data()), sz));
}

void test_negative_variadics_and_variant() {
  ta_comp::compile_options opts;

  // 1. At most one variadic parameter (vaargs/vatypes) per function
  {
    auto r = ta_comp::compile_source(
        "module bad_two_va\n"
        "fn f(a : vaargs i32, b : vaargs i32) {}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("at most one variadic") != std::string::npos);
  }

  // 2. Non-exhaustive match without `else`
  {
    auto r = ta_comp::compile_source(
        "module bad_match\n"
        "fn f(v : variant(i32, error)) : i32 {\n"
        "  match v {\n"
        "    i32 { return v }\n"
        "  }\n"
        "  return 0\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("non-exhaustive match") != std::string::npos);
  }

  // 3. Duplicate alternative in variant(...)
  {
    auto r = ta_comp::compile_source(
        "module bad_dup_var\n"
        "fn f(v : variant(i32, i32)) {}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("duplicate alternative") != std::string::npos);
  }

  // 4. Type mismatch inside typed `vaargs i32`
  {
    auto r = ta_comp::compile_source(
        "module bad_va_type\n"
        "fn sum(xs : vaargs i32) : i32 { return 0 }\n"
        "fn g() : i32 { return sum(1, 2.5) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("type mismatch") != std::string::npos);
  }
}

void test_e2e_variadics_variant_and_errors(const std::string &ta_cli, const std::string &demo_ta) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / "tantalum_stage3_variadics_variant";
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  // 1. Run embedded tests via `ta test` (interns .ta.errors via live error registry!)
  CHECK_EQ(std::system(("\"" + ta_cli + "\" test \"" + demo_ta + "\"").c_str()), 0);

  // 2. Compile to .taobj + .taexp (containing TA_TYPE_KIND_VARIANT + PubErrorDef[]) -> link -> load
  std::string obj_path = (tmp / "demo.taobj").string();
  std::string exp_path = (tmp / "demo.v1.taexp").string();
  std::string dyn_path = (tmp / "demo.tadyn").string();

  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + demo_ta + "\" -o \"" + obj_path +
                        "\" --emit-exp v1=\"" + exp_path + "\"").c_str()), 0);

  // Verify .taexp contains TA_TYPE_KIND_VARIANT and 2 public errors (`div_zero`, `overflow`)
  std::vector<uint8_t> exp_bytes;
  CHECK_TRUE(read_bytes(exp_path, exp_bytes));
  ta_export_view_t eview{};
  CHECK_EQ(ta_parse_export_block(exp_bytes.data(), exp_bytes.size(), &eview), TA_OK);
  CHECK_EQ(eview.header.type_count, 1u);
  CHECK_EQ(eview.types[0].kind, TA_TYPE_KIND_VARIANT);
  CHECK_EQ(eview.types[0].tag_bytes, 1u);
  CHECK_EQ(eview.types[0].payload_off, 4u);
  CHECK_EQ(eview.types[0].alt_count, 2u);
  CHECK_EQ(eview.header.pub_error_count, 2u);
  uint8_t api_hash[TA_HASH_SIZE]{};
  std::memcpy(api_hash, eview.exec_api_hash, TA_HASH_SIZE);
  ta_export_view_free(&eview);

  std::string link_cmd =
      "\"" + ta_cli + "\" link"
      " --in \"" + obj_path + "\""
      " --export-exp \"" + exp_path + "\""
      " --out \"" + dyn_path + "\""
      " --id org.tantalum.variadics_variant_demo";
  CHECK_EQ(std::system(link_cmd.c_str()), 0);

  // 3. Load .tadyn via ta_lib_open with host error registry and verify exact variant layout + error ID!
  ta_error_registry_t *reg = ta_error_registry_create();
  CHECK_TRUE(reg != nullptr);

  ta_lib_read_opts_t lopts{};
  lopts.error_registry = reg;
  ta_lib_handle_t *h = nullptr;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(dyn_path.c_str(), &lopts, &h, &init_err), TA_OK);

  // Compute expected public error ID for `div_zero` on the host side
  char key_buf[256]{};
  CHECK_EQ(ta_error_format_public_key("v1", 2, api_hash, "div_zero", 8, key_buf, sizeof(key_buf)), TA_OK);
  uint32_t expected_div_zero = 0;
  CHECK_EQ(ta_error_intern(reg, key_buf, &expected_div_zero), TA_OK);
  CHECK_TRUE(expected_div_zero != 0u);

  // abi(std) layout of variant(i32, error): tag_bytes=1, payload_off=4, size=8, align=4
  struct ta_var_i32_err {
    uint8_t tag;
    uint8_t pad[3];
    union {
      int32_t val;
      uint32_t err;
    } u;
  };
  static_assert(sizeof(ta_var_i32_err) == 8 && alignof(ta_var_i32_err) == 4);
  using safe_div_fn_t = ta_var_i32_err (*)(int32_t, int32_t);

  auto fn_div = reinterpret_cast<safe_div_fn_t>(ta_lib_get_fn_by_name(h, "v1", "safe_div"));
  CHECK_TRUE(fn_div != nullptr);

  ta_var_i32_err ok_res = fn_div(20, 4);
  CHECK_EQ(ok_res.tag, 0u);
  CHECK_EQ(ok_res.u.val, 5);

  ta_var_i32_err err_res = fn_div(20, 0);
  CHECK_EQ(err_res.tag, 1u);
  CHECK_EQ(err_res.u.err, expected_div_zero);

  uint32_t fini_err = 0;
  CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
  ta_error_registry_destroy(reg);
  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage3_variadics_variant <ta> <variadics_variant_demo.ta>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }

  test_negative_variadics_and_variant();
  test_e2e_variadics_variant_and_errors(argv[1], argv[2]);

  if (g_failures == 0) {
    std::cout << "STAGE 3 (VARIADICS + VARIANT + ERRORS) CONFORMANCE TEST PASSED\n";
    return 0;
  }
  std::cerr << g_failures << " Stage 3 variadics/variant check(s) FAILED\n";
  return 1;
}
