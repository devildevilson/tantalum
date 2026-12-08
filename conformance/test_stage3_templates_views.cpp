// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta/format_v0.h"
#include "ta_compiler/compiler.hpp"
#include "ta_runtime/crypto.h"
#include "ta_runtime/format.h"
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

void test_negative_template_and_view_rules() {
  ta_comp::compile_options opts;

  // 1. Cannot pass `mut T` as a `type` argument
  {
    auto r = ta_comp::compile_source(
        "module bad_mut_type\n"
        "fn f(T : type, x : T) : T { return x }\n"
        "fn g() : i32 { return f(mut i32, 1) }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 2. Cannot mutate element through immutable view(T)
  {
    auto r = ta_comp::compile_source(
        "module bad_ro_view\n"
        "fn f(v : view(i32)) {\n"
        "  v[0] = 5\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("immutable") != std::string::npos);
  }

  // 3. Cannot widen immutable view(T) to view(mut T)
  {
    auto r = ta_comp::compile_source(
        "module bad_view_widen\n"
        "fn take_mut(v : view(mut i32)) {}\n"
        "fn f(v : view(i32)) { take_mut(v) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("mismatch") != std::string::npos);
  }

  // 4. Cannot create .view() from heterogeneous tuple
  {
    auto r = ta_comp::compile_source(
        "module bad_hetero_view\n"
        "fn f() {\n"
        "  t := {1, 2.5}\n"
        "  _ := t.view()\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("heterogeneous") != std::string::npos);
  }

  // 5. Cannot create .view_mut() from immutable homogeneous tuple
  {
    auto r = ta_comp::compile_source(
        "module bad_immut_view_mut\n"
        "fn f() {\n"
        "  t := {1, 2, 3}\n"
        "  _ := t.view_mut()\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("immutable") != std::string::npos);
  }

  // 6. Runtime variable cannot be passed to `const` parameter
  {
    auto r = ta_comp::compile_source(
        "module bad_nonconst\n"
        "fn scale(N : const i32, x : i32) : i32 { return x * N }\n"
        "fn f(k : i32) : i32 { return scale(k, 10) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("compile-time constant") != std::string::npos);
  }

  // 7. Unsatisfied template interface constraint
  {
    auto r = ta_comp::compile_source(
        "module bad_iface_constraint\n"
        "interface getter(T : type) { fn get(this : self) : T }\n"
        "class plain { x : i32 }\n"
        "fn read_it(T : type, g : getter(T)) : T { return g.get() }\n"
        "fn f() : i32 { p : plain = {1}\n return read_it(i32, p) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("constraint") != std::string::npos);
  }
}

void test_e2e_templates_and_views(const std::string &ta_cli, const std::string &demo_ta) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / "tantalum_stage3_templates_views";
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  // 1. Execute all embedded Tantalum tests via `ta test` (loads TAELF via ta_lib_open, NO dlopen!)
  CHECK_EQ(std::system(("\"" + ta_cli + "\" test \"" + demo_ta + "\"").c_str()), 0);

  // 2. Compile to .taobj + .taexp (containing TA_TYPE_KIND_VIEW!) -> link to .tadyn -> run from C++
  std::string obj_path = (tmp / "demo.taobj").string();
  std::string exp_path = (tmp / "demo.v1.taexp").string();
  std::string dyn_path = (tmp / "demo.tadyn").string();

  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + demo_ta + "\" -o \"" + obj_path +
                        "\" --emit-exp v1=\"" + exp_path + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" verify \"" + exp_path + "\"").c_str()), 0);

  std::string link_cmd =
      "\"" + ta_cli + "\" link"
      " --in \"" + obj_path + "\""
      " --export-exp \"" + exp_path + "\""
      " --out \"" + dyn_path + "\""
      " --id org.tantalum.templates_views_demo";
  CHECK_EQ(std::system(link_cmd.c_str()), 0);

  // 3. Load .tadyn and pass a real host C++ buffer as abi(std) view(i32) / view(mut i32)!
  struct ta_view_i32 {
    int32_t *ptr;
    size_t len;
  };
  using sum_fn_t = int32_t (*)(ta_view_i32);
  using dbl_fn_t = void (*)(ta_view_i32);

  ta_lib_handle_t *h = nullptr;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(dyn_path.c_str(), nullptr, &h, &init_err), TA_OK);

  auto fn_sum = reinterpret_cast<sum_fn_t>(ta_lib_get_fn_by_name(h, "v1", "sum_i32_view"));
  auto fn_dbl = reinterpret_cast<dbl_fn_t>(ta_lib_get_fn_by_name(h, "v1", "double_in_place"));
  CHECK_TRUE(fn_sum && fn_dbl);

  int32_t buf[5] = {1, 2, 3, 4, 5};
  ta_view_i32 v{buf, 5};
  CHECK_EQ(fn_sum(v), 15);
  fn_dbl(v);
  CHECK_EQ(buf[0], 2);
  CHECK_EQ(buf[4], 10);
  CHECK_EQ(fn_sum(v), 30);

  uint32_t fini_err = 0;
  CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage3_templates_views <ta> <templates_views_demo.ta>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }

  test_negative_template_and_view_rules();
  test_e2e_templates_and_views(argv[1], argv[2]);

  if (g_failures == 0) {
    std::cout << "STAGE 3 (TEMPLATES + IF CONST + VIEW/ARRAY) CONFORMANCE TEST PASSED\n";
    return 0;
  }
  std::cerr << g_failures << " Stage 3 templates/views check(s) FAILED\n";
  return 1;
}
