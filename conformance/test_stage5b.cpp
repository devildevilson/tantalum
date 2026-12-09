// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta_compiler/compiler.hpp"
#include "ta_runtime/crypto.h"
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

void test_negative_stage5b_rules() {
  // 1. Duplicate key in a single TAVL --define document is REJECTED
  {
    ta_comp::compile_options opts;
    opts.defines.push_back("a = 1, a = 2");
    auto r = ta_comp::compile_source("module s5b_n1\nfn f() {}\n", opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("duplicate key") != std::string::npos);
  }

  // 2. Conflicting types across layers (`threads=4` vs `threads=true`) is REJECTED
  {
    ta_comp::compile_options opts;
    opts.defines.push_back("threads = 4");
    opts.defines.push_back("threads = true");
    auto r = ta_comp::compile_source("module s5b_n2\nfn f() {}\n", opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("conflicting types") != std::string::npos);
  }

  // 3. Overriding compiler-reserved `ta::build.target` via --define is REJECTED
  {
    ta_comp::compile_options opts;
    opts.defines.push_back("target = \"custom\"");
    auto r = ta_comp::compile_source("module s5b_n3\nfn f() {}\n", opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("compiler-reserved") != std::string::npos);
  }

  // 4. `ta::compile_error("...")` in a live branch fails compilation
  {
    ta_comp::compile_options opts;
    auto r = ta_comp::compile_source(
        "module s5b_n4\n"
        "fn f() { ta::compile_error(\"unsupported platform\") }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("unsupported platform") != std::string::npos);
  }

  // 5. `ta::static_assert(false, "...")` fails compilation
  {
    ta_comp::compile_options opts;
    auto r = ta_comp::compile_source(
        "module s5b_n5\n"
        "fn f() { ta::static_assert(ta::sizeof(i32) == usize(8), \"bad layout\") }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("bad layout") != std::string::npos);
  }

  // 6. Calling `const fn` with runtime non-constant argument is REJECTED
  {
    ta_comp::compile_options opts;
    auto r = ta_comp::compile_source(
        "module s5b_n6\n"
        "const fn dbl(x : i64) : i64 { return x * 2 }\n"
        "fn f(n : i64) : i64 { return dbl(n) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("compile-time") != std::string::npos);
  }

  // 7. `f.set(obj, val)` on immutable object is REJECTED
  {
    ta_comp::compile_options opts;
    auto r = ta_comp::compile_source(
        "module s5b_n7\n"
        "class pt { x : mut i32 = 1 }\n"
        "fn f() { p : pt = {}; fld := (meta pt).fields[0]; fld.set(p, 5) }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 8. Top-level `if const` with non-bool condition is REJECTED
  {
    ta_comp::compile_options opts;
    auto r = ta_comp::compile_source(
        "module s5b_n8\n"
        "if const 123 { fn f() {} }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("bool") != std::string::npos);
  }
}

void test_cross_object_link_ids(const std::string &ta_cli) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / ("ta_s5b_lid_" + std::to_string(getpid()));
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  fs::path mod_a_ta = tmp / "mod_a.ta";
  fs::path mod_b_ta = tmp / "mod_b.ta";
  fs::path mod_a_obj = tmp / "mod_a.taobj";
  fs::path mod_b_obj = tmp / "mod_b.taobj";
  fs::path out_dyn = tmp / "combined.tadyn";

  CHECK_TRUE(write_file(mod_a_ta,
      "module mod_a\n"
      "export v1 {\n"
      "  fn a_pos() : u64 { return ta::link_id(\"ecs.c\", \"pos\") }\n"
      "  fn a_vel() : u64 { return ta::link_id(\"ecs.c\", \"vel\") }\n"
      "}\n"));
  CHECK_TRUE(write_file(mod_b_ta,
      "module mod_b\n"
      "export v1 {\n"
      "  fn b_vel() : u64 { return ta::link_id(\"ecs.c\", \"vel\") }\n"
      "  fn b_mesh() : u64 { return ta::link_id(\"ecs.c\", \"mesh\") }\n"
      "  fn b_cnt() : u64 { return ta::link_count(\"ecs.c\") }\n"
      "}\n"));

  std::string cmd_a = "\"" + ta_cli + "\" compile \"" + mod_a_ta.string() + "\" -o \"" + mod_a_obj.string() + "\"";
  std::string cmd_b = "\"" + ta_cli + "\" compile \"" + mod_b_ta.string() + "\" -o \"" + mod_b_obj.string() + "\"";
  std::string cmd_l = "\"" + ta_cli + "\" link --in \"" + mod_a_obj.string() + "\" --in \"" + mod_b_obj.string() +
                      "\" --out \"" + out_dyn.string() + "\" --id org.ta.s5b.lids --export-name v1";
  CHECK_EQ(std::system(cmd_a.c_str()), 0);
  CHECK_EQ(std::system(cmd_b.c_str()), 0);
  CHECK_EQ(std::system(cmd_l.c_str()), 0);

  ta_lib_handle_t *lib = nullptr;
  ta_lib_read_opts_t lopts{};
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(out_dyn.c_str(), &lopts, &lib, &init_err), TA_OK);
  if (lib) {
    using fn_u64 = uint64_t (*)();
    auto f_a_pos  = reinterpret_cast<fn_u64>(ta_lib_get_fn_by_name(lib, "v1", "a_pos"));
    auto f_a_vel  = reinterpret_cast<fn_u64>(ta_lib_get_fn_by_name(lib, "v1", "a_vel"));
    auto f_b_vel  = reinterpret_cast<fn_u64>(ta_lib_get_fn_by_name(lib, "v1", "b_vel"));
    auto f_b_mesh = reinterpret_cast<fn_u64>(ta_lib_get_fn_by_name(lib, "v1", "b_mesh"));
    auto f_b_cnt  = reinterpret_cast<fn_u64>(ta_lib_get_fn_by_name(lib, "v1", "b_cnt"));
    CHECK_TRUE(f_a_pos && f_a_vel && f_b_vel && f_b_mesh && f_b_cnt);
    if (f_a_pos && f_a_vel && f_b_vel && f_b_mesh && f_b_cnt) {
      uint64_t pos = f_a_pos();
      uint64_t vel_a = f_a_vel();
      uint64_t vel_b = f_b_vel();
      uint64_t mesh = f_b_mesh();
      uint64_t cnt = f_b_cnt();
      CHECK_EQ(vel_a, vel_b);
      CHECK_EQ(cnt, 3u);
      CHECK_TRUE(pos != vel_a && pos != mesh && vel_a != mesh);
      CHECK_TRUE(pos < 3u && vel_a < 3u && mesh < 3u);
    }
    uint32_t fini_err = 0;
    ta_lib_close(lib, &fini_err);
  }
  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 4) {
    std::cerr << "usage: test_stage5b <ta_cli> <stage5b_demo.ta> <stage5b_base.tavl>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }

  test_negative_stage5b_rules();

  const std::string ta_cli = argv[1];
  const std::string demo_ta = argv[2];
  const std::string base_tavl = argv[3];

  // Run `ta test` with --define-file + multiple --define CLI overrides (including deep object merge)!
  std::string cmd = "\"" + ta_cli + "\" test \"" + demo_ta + "\""
                    " --define-file \"" + base_tavl + "\""
                    " --define \"debug=true\""
                    " --define \"threads=8\""
                    " --define \"net={tls=false}\""
                    " --define \"sha='abc123'\"";
  CHECK_EQ(std::system(cmd.c_str()), 0);

  // Verify cross-module `ta::link_id` / `ta::link_count` deduplication across 2 linked .taobj files!
  test_cross_object_link_ids(ta_cli);

  if (g_failures == 0) {
    std::cout << "test_stage5b: ALL PASSED\n";
    return 0;
  }
  std::cerr << "test_stage5b: " << g_failures << " failure(s)\n";
  return 1;
}
