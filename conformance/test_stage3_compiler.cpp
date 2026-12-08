// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta/format_v0.h"
#include "ta_compiler/compiler.hpp"
#include "ta_runtime/crypto.h"
#include "ta_runtime/loader.h"

#include <cstdlib>
#include <filesystem>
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

void test_negative_strict_explicit_rules() {
  ta_comp::compile_options opts;

  // 1. if requires explicit bool
  {
    auto r = ta_comp::compile_source(
        "module bad1\nfn f() : i32 {\n  if 1 {\n    return 1\n  }\n  return 0\n}\n", opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("bool") != std::string::npos);
  }

  // 2. cannot assign to immutable variable
  {
    auto r = ta_comp::compile_source(
        "module bad2\nfn f() : i32 {\n  a := 1\n  a = 2\n  return a\n}\n", opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("immutable") != std::string::npos);
  }

  // 3. no implicit i32 + i64 widening in v0
  {
    auto r = ta_comp::compile_source(
        "module bad3\nfn f(a : i32, b : i64) : i64 {\n  return a + b\n}\n", opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("explicit") != std::string::npos);
  }

  // 4. class : interface missing required field
  {
    auto r = ta_comp::compile_source(
        "module bad4\ninterface I { x : i32\n y : i32 }\nclass C : I { x : i32 }\n", opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("missing required field 'y'") != std::string::npos);
  }
}

void test_cli_compile_link_run_and_ta_test(const std::string &ta_cli,
                                           const std::string &math_ta) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / "tantalum_stage3_e2e";
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  // 1. Run `ta test math_demo.ta` directly!
  std::string cmd_test = "\"" + ta_cli + "\" test \"" + math_ta + "\"";
  CHECK_EQ(std::system(cmd_test.c_str()), 0);

  // 2. Compile `math_demo.ta` -> `math_demo.taobj` -> signed `math_demo.tadyn`
  std::string obj_path = (tmp / "math_demo.taobj").string();
  std::string dyn_path = (tmp / "math_demo.tadyn").string();
  std::string pub_key  = (tmp / "pub.takey").string();
  std::string sec_key  = (tmp / "pub.tasec").string();

  CHECK_EQ(std::system(("\"" + ta_cli + "\" keygen --pub \"" + pub_key + "\" --sec \"" + sec_key + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + math_ta + "\" -o \"" + obj_path + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" inspect \"" + obj_path + "\"").c_str()), 0);

  std::string cmd_link =
      "\"" + ta_cli + "\" link"
      " --in \"" + obj_path + "\""
      " --out \"" + dyn_path + "\""
      " --id org.tantalum.math_demo"
      " --sec \"" + sec_key + "\"";
  CHECK_EQ(std::system(cmd_link.c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" verify \"" + dyn_path + "\" --key \"" + pub_key + "\"").c_str()), 0);

  // 3. Load compiled Tantalum .tadyn via trusted loader ta_lib_open (ZERO dlopen!) and call it!
  ta_lib_handle_t *h = nullptr;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(dyn_path.c_str(), nullptr, &h, &init_err), TA_OK);

  using series_fn_t = int64_t (*)(int32_t);
  using point_fn_t  = int32_t (*)(int32_t, int32_t);
  using min_fn_t    = int32_t (*)(int32_t, int32_t);

  auto fn_series = reinterpret_cast<series_fn_t>(ta_lib_get_fn_by_name(h, "v1", "compute_series"));
  auto fn_point  = reinterpret_cast<point_fn_t>(ta_lib_get_fn_by_name(h, "v1", "demo_point_math"));
  auto fn_min    = reinterpret_cast<min_fn_t>(ta_lib_get_fn_by_name(h, "v1", "demo_min_i32"));

  CHECK_TRUE(fn_series && fn_point && fn_min);
  CHECK_EQ(fn_series(100), 5050);
  CHECK_EQ(fn_point(7, -3), 34);
  CHECK_EQ(fn_min(42, -5), -5);

  uint32_t fini_err = 0;
  CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage3_compiler <ta> <math_demo.ta>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }

  test_negative_strict_explicit_rules();
  test_cli_compile_link_run_and_ta_test(argv[1], argv[2]);

  if (g_failures == 0) {
    std::cout << "STAGE 3 (COMPILER V0 + TA TEST) CONFORMANCE TEST PASSED\n";
    return 0;
  }
  std::cerr << g_failures << " Stage 3 check(s) FAILED\n";
  return 1;
}
