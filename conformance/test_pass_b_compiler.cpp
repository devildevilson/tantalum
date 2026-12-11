// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta/format_v0.h"
#include "ta_compiler/compiler.hpp"
#include "ta_runtime/crypto.h"
#include "ta_runtime/loader.h"

#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <sys/wait.h>
#include <unistd.h>

namespace fs = std::filesystem;

namespace {

int g_failures = 0;

#define CHECK_EQ(a, b)                                                                  \
  do {                                                                                  \
    auto _va = (a);                                                                     \
    auto _vb = (b);                                                                     \
    if (_va != _vb) {                                                                   \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_EQ failed: " #a " (" << _va   \
                << ") != " #b " (" << _vb << ")\n";                                     \
      ++g_failures;                                                                     \
    }                                                                                   \
  } while (0)

#define CHECK_TRUE(cond)                                                                \
  do {                                                                                  \
    if (!(cond)) {                                                                      \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_TRUE failed: " #cond "\n";    \
      ++g_failures;                                                                     \
    }                                                                                   \
  } while (0)

void write_text(const fs::path &p, const std::string &s) {
  fs::create_directories(p.parent_path());
  std::ofstream out(p, std::ios::binary);
  out.write(s.data(), static_cast<std::streamsize>(s.size()));
}

void expect_compile_fail(const std::string &src, const std::string &substr, int line) {
  ta_comp::compile_options opts;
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

void expect_compile_ok(const std::string &src, int line) {
  ta_comp::compile_options opts;
  auto r = ta_comp::compile_source(src, opts);
  if (!r.ok()) {
    std::cerr << __FILE__ << ":" << line << " expected compile success, got: " << r.error << "\n";
    ++g_failures;
  }
}

// =========================================================================
// 1. Bidirectional SysV AMD64 C ABI (`abi(C)`): C++ -> Tantalum & Tantalum -> C
// =========================================================================

extern "C" {
struct c_pair_i32 { int32_t a; int32_t b; };
struct c_pair_f32 { float x; float y; };
struct c_mixed_16 { int64_t i; double d; };
struct c_big_24   { int64_t a; int64_t b; int64_t c; };
}

void test_bidirectional_c_abi(const std::string &ta_bin,
                              const fs::path &pass_b_ta,
                              const fs::path &c_prov_obj,
                              const fs::path &tmp) {
  for (const char *opt : {"-O0", "-O2"}) {
    std::string tag = (std::string(opt) == "-O0") ? "o0" : "o2";
    fs::path obj = tmp / ("pass_b_" + tag + ".taobj");
    fs::path dyn = tmp / ("pass_b_" + tag + ".tadyn");

    std::string cmd_c = "\"" + ta_bin + "\" compile " + opt + " \"" + pass_b_ta.string() +
                        "\" -o \"" + obj.string() + "\"";
    CHECK_EQ(std::system(cmd_c.c_str()), 0);
    std::string cmd_l = "\"" + ta_bin + "\" link --in \"" + obj.string() +
                        "\" --out \"" + dyn.string() + "\" --id ta.test.pass_b_" + tag;
    CHECK_EQ(std::system(cmd_l.c_str()), 0);

    // Direction A: C++ host (SysV AMD64 C ABI) calls Tantalum `export v1 abi(C)`!
    ta_error_registry_t *reg = ta_error_registry_create();
    ta_lib_read_opts_t ropts{};
    ropts.error_registry = reg;
    ta_lib_handle_t *h = nullptr;
    uint32_t init_err = 0;
    CHECK_EQ(ta_lib_open(dyn.c_str(), &ropts, &h, &init_err), TA_OK);
    if (h) {
      using swap_pair_t   = c_pair_i32 (*)(c_pair_i32);
      using scale_pair_t  = c_pair_f32 (*)(c_pair_f32, float);
      using bump_mixed_t  = c_mixed_16 (*)(c_mixed_16);
      using rotate_big_t  = c_big_24 (*)(c_big_24);
      using sum_big_t     = int64_t (*)(c_big_24);
      using roundtrip_t   = int32_t (*)(int32_t, int32_t);

      auto fn_swap = reinterpret_cast<swap_pair_t>(ta_lib_get_fn_by_name(h, "v1", "c_swap_pair"));
      auto fn_scal = reinterpret_cast<scale_pair_t>(ta_lib_get_fn_by_name(h, "v1", "c_scale_pair_f"));
      auto fn_mix  = reinterpret_cast<bump_mixed_t>(ta_lib_get_fn_by_name(h, "v1", "c_bump_mixed"));
      auto fn_rot  = reinterpret_cast<rotate_big_t>(ta_lib_get_fn_by_name(h, "v1", "c_rotate_big"));
      auto fn_sum  = reinterpret_cast<sum_big_t>(ta_lib_get_fn_by_name(h, "v1", "c_sum_big"));
      auto fn_rt   = reinterpret_cast<roundtrip_t>(ta_lib_get_fn_by_name(h, "v1", "c_roundtrip"));
      CHECK_TRUE(fn_swap && fn_scal && fn_mix && fn_rot && fn_sum && fn_rt);

      if (fn_swap && fn_scal && fn_mix && fn_rot && fn_sum && fn_rt) {
        c_pair_i32 p = fn_swap({11, 22});
        CHECK_EQ(p.a, 22);
        CHECK_EQ(p.b, 11);

        c_pair_f32 pf = fn_scal({1.5f, -2.5f}, 4.0f);
        CHECK_TRUE(std::fabs(pf.x - 6.0f) < 1e-5f);
        CHECK_TRUE(std::fabs(pf.y - (-10.0f)) < 1e-5f);

        c_mixed_16 m = fn_mix({100, 3.25});
        CHECK_EQ(m.i, 101);
        CHECK_TRUE(std::fabs(m.d - 6.5) < 1e-9);

        c_big_24 b = fn_rot({10, 20, 30});
        CHECK_EQ(b.a, 20);
        CHECK_EQ(b.b, 30);
        CHECK_EQ(b.c, 10);

        CHECK_EQ(fn_sum({100, 200, 300}), 600);
        CHECK_EQ(fn_rt(5, 7), 705 + 2000);
      }

      uint32_t fini_err = 0;
      CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
    }
    ta_error_registry_destroy(reg);

    // Direction B: Tantalum calls C-compiled object (`c_abi_provider.c`) via `abi(C)`!
    fs::path prov_ta = tmp / "c_abi_prov.ta";
    write_text(prov_ta,
        "module c_abi_prov\n"
        "class pair_i32 abi(C) { a : i32; b : i32 }\n"
        "class pair_f32 abi(C) { x : f32; y : f32 }\n"
        "class mixed_16 abi(C) { i : i64; d : f64 }\n"
        "class big_24 abi(C) { a : i64; b : i64; c : i64 }\n"
        "export v1 abi(C) {\n"
        "  fn prov_swap_pair(p : pair_i32) : pair_i32 { return p }\n"
        "  fn prov_scale_pair_f(p : pair_f32, k : f32) : pair_f32 { return p }\n"
        "  fn prov_bump_mixed(m : mixed_16) : mixed_16 { return m }\n"
        "  fn prov_rotate_big(v : big_24) : big_24 { return v }\n"
        "  fn prov_trap_if_zero(n : i32) : i32 { return n }\n"
        "}\n");
    fs::path caller_ta = tmp / "c_abi_caller.ta";
    write_text(caller_ta,
        "module c_abi_caller\n"
        "import mod c_abi_prov as cp\n"
        "export v1 abi(C) {\n"
        "  fn c_context(n : i32) : i32 { return cp::v1::prov_trap_if_zero(n) }\n"
        "  fn verify_c_calls() : i32 {\n"
        "    p := cp::v1::prov_swap_pair({3, 4})\n"
        "    if p.a != 14 || p.b != 23 { return -1 }\n"
        "    pf := cp::v1::prov_scale_pair_f({2.0, 3.0}, 5.0)\n"
        "    if pf.x < 10.9 || pf.x > 11.1 || pf.y < 16.9 || pf.y > 17.1 { return -2 }\n"
        "    m := cp::v1::prov_bump_mixed({i64(7), 2.5})\n"
        "    if m.i != i64(21) || m.d < 6.9 || m.d > 7.1 { return -3 }\n"
        "    b := cp::v1::prov_rotate_big({i64(10), i64(20), i64(30)})\n"
        "    if b.a != i64(31) || b.b != i64(12) || b.c != i64(23) { return -4 }\n"
        "    return 42\n"
        "  }\n"
        "}\n");

    fs::path c_taobj = tmp / ("c_prov_" + tag + ".taobj");
    fs::path caller_taobj = tmp / ("c_caller_" + tag + ".taobj");
    fs::path caller_exp = tmp / ("c_caller_" + tag + ".taexp");
    fs::path bidir_dyn = tmp / ("c_bidir_" + tag + ".tadyn");

    std::string cmd_pack = "\"" + ta_bin + "\" obj-pack --in \"" + c_prov_obj.string() +
                           "\" --out \"" + c_taobj.string() + "\" --module c_abi_prov";
    CHECK_EQ(std::system(cmd_pack.c_str()), 0);
    std::string cmd_cc = "\"" + ta_bin + "\" compile " + opt + " \"" + caller_ta.string() +
                         "\" --import-mod c_abi_prov=\"" + prov_ta.string() +
                         "\" -o \"" + caller_taobj.string() + "\" --emit-exp v1=\"" + caller_exp.string() + "\"";
    CHECK_EQ(std::system(cmd_cc.c_str()), 0);
    std::string cmd_cl = "\"" + ta_bin + "\" link --in \"" + c_taobj.string() +
                         "\" --in \"" + caller_taobj.string() +
                         "\" --export-exp \"" + caller_exp.string() +
                         "\" --out \"" + bidir_dyn.string() + "\" --id ta.test.c_bidir_" + tag;
    CHECK_EQ(std::system(cmd_cl.c_str()), 0);
    const auto child = "\"" + ta_bin + "\" run \"" + bidir_dyn.string() + "\" v1 c_context ";
    CHECK_EQ(std::system((child + "7").c_str()), 0);
    const int status = std::system((child + "0").c_str());
    CHECK_TRUE(WIFEXITED(status));
    CHECK_EQ(WEXITSTATUS(status), 1);

    ta_lib_handle_t *bh = nullptr;
    uint32_t berr = 0;
    CHECK_EQ(ta_lib_open(bidir_dyn.c_str(), nullptr, &bh, &berr), TA_OK);
    if (bh) {
      using verify_fn_t = int32_t (*)();
      auto fn_v = reinterpret_cast<verify_fn_t>(ta_lib_get_fn_by_name(bh, "v1", "verify_c_calls"));
      CHECK_TRUE(fn_v != nullptr);
      if (fn_v) CHECK_EQ(fn_v(), 42);
      uint32_t bfini = 0;
      CHECK_EQ(ta_lib_close(bh, &bfini), TA_OK);
    }
  }
}

// =========================================================================
// 2. `.taexp` round-trip for ref, union, array, fn_ptr, pure fn, unsafe fn
// =========================================================================

void test_taexp_extended_roundtrip(const std::string &ta_bin, const fs::path &tmp) {
  fs::path prov_ta = tmp / "ext_exp_prov.ta";
  write_text(prov_ta,
      "module ext_exp_prov\n"
      "union raw_bits abi(std) { f : f32; u : u32 }\n"
      "export v1 abi(std) {\n"
      "  pure fn add_pure(a : i32, b : i32) : i32 { return a + b }\n"
      "  unsafe fn peek_u32(r : raw_bits) : u32 { return r.u }\n"
      "  fn sum_arr(a : array(i32, 3)) : i32 { return a[0] + a[1] + a[2] }\n"
      "  fn bump_ref(r : ref mut i32) : void { r += 5 }\n"
      "}\n"
      "export callbacks abi(C) {\n"
      "  fn apply_fp(fp : fn_ptr(i32) : i32, x : i32) : i32 {\n"
      "    unsafe { return fp(x) }\n"
      "  }\n"
      "}\n");

  fs::path prov_obj = tmp / "ext_exp_prov.taobj";
  fs::path prov_exp = tmp / "ext_exp_prov.taexp";
  fs::path callback_exp = tmp / "ext_exp_callbacks.taexp";
  std::string cmd_p = "\"" + ta_bin + "\" compile \"" + prov_ta.string() +
                      "\" -o \"" + prov_obj.string() +
                      "\" --emit-exp v1=\"" + prov_exp.string() + "\"" +
                      " --emit-exp callbacks=\"" + callback_exp.string() + "\"";
  CHECK_EQ(std::system(cmd_p.c_str()), 0);
  std::string cmd_v = "\"" + ta_bin + "\" verify \"" + prov_exp.string() + "\"";
  CHECK_EQ(std::system(cmd_v.c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_bin + "\" verify \"" + callback_exp.string() + "\"").c_str()), 0);

  // Read .taexp bytes for direct compile_source negative & positive checks
  std::ifstream ef(prov_exp, std::ios::binary);
  std::vector<uint8_t> exp_bytes((std::istreambuf_iterator<char>(ef)),
                                 std::istreambuf_iterator<char>());
  CHECK_TRUE(!exp_bytes.empty());

  ta_comp::compile_options copts;
  copts.library_exports.push_back({"ext_prov", "v1", exp_bytes});
  std::ifstream cf(callback_exp, std::ios::binary);
  std::vector<uint8_t> callback_bytes((std::istreambuf_iterator<char>(cf)), std::istreambuf_iterator<char>());
  CHECK_TRUE(!callback_bytes.empty());
  copts.library_exports.push_back({"ext_prov", "callbacks", callback_bytes});

  // Positive: imported pure fn allowed inside pure fn, imported unsafe fn inside unsafe,
  // plus array, ref mut, union, fn_ptr all round-trip cleanly!
  {
    auto ok_res = ta_comp::compile_source(
        "module ext_cli_ok\n"
        "import ext_prov::v1 as p\n"
        "import ext_prov::callbacks as callbacks\n"
        "export targets abi(C) { fn dbl(x : i32) : i32 { return x * 2 } }\n"
        "pure fn use_pure(x : i32) : i32 { return p::add_pure(x, 1) }\n"
        "fn use_all() : i32 {\n"
        "  a : array(i32, 3) = {1, 2, 3}\n"
        "  s := p::sum_arr(a)\n"
        "  v : mut i32 = s\n"
        "  p::bump_ref(v)\n"
        "  r := callbacks::apply_fp(dbl, v)\n"
        "  u : p::raw_bits = {u := u32(7)}\n"
        "  bits : mut u32 = 0\n"
        "  unsafe { bits = p::peek_u32(u) }\n"
        "  return r + i32(bits)\n"
        "}\n",
        copts);
    if (!ok_res.ok()) {
      std::cerr << __FILE__ << ":" << __LINE__ << " .taexp roundtrip failed: " << ok_res.error << "\n";
      ++g_failures;
    }
  }

  // Negative: calling imported `unsafe fn` outside `unsafe` block must be rejected!
  {
    auto bad_res = ta_comp::compile_source(
        "module ext_cli_bad_unsafe\n"
        "import ext_prov::v1 as p\n"
        "fn bad() : u32 {\n"
        "  u : p::raw_bits = {u := u32(1)}\n"
        "  return p::peek_u32(u)\n"
        "}\n",
        copts);
    CHECK_TRUE(!bad_res.ok());
    if (!bad_res.ok()) {
      CHECK_TRUE(bad_res.error.find("unsafe") != std::string::npos);
    }
  }
}

// =========================================================================
// 3. Runtime traps in subprocesses (div0, INT_MIN/-1, i128 div0, shift>=w, OOB)
// =========================================================================

void expect_traps_in_child(void (*fn)(), const char *label) {
  pid_t pid = fork();
  if (pid == 0) {
    fn();
    _exit(0);
  }
  CHECK_TRUE(pid > 0);
  if (pid > 0) {
    int status = 0;
    CHECK_EQ(waitpid(pid, &status, 0), pid);
    if (!WIFSIGNALED(status)) {
      std::cerr << __FILE__ << ":" << __LINE__ << " expected trap signal for '" << label
                << "', but child exited with status=" << status << "\n";
      ++g_failures;
    }
  }
}

extern "C" void abort_in_c() {
  std::abort();
}

void test_runtime_traps(const std::string &ta_bin, const fs::path &tmp) {
  fs::path dep_ta = tmp / "trap_dep.ta";
  fs::path dep_obj = tmp / "trap_dep.taobj";
  write_text(dep_ta,
      "module trap_dep\n"
      "export v1 abi(std) { fn divide(a : i32, b : i32) : i32 { return a / b } }\n");
  CHECK_EQ(std::system(("\"" + ta_bin + "\" compile -O2 \"" + dep_ta.string() +
                        "\" -o \"" + dep_obj.string() + "\"").c_str()), 0);

  fs::path trap_ta = tmp / "traps.ta";
  write_text(trap_ta,
      "module traps_mod\n"
      "import mod trap_dep as dep\n"
      "export v1 abi(C) {\n"
      "  fn div_i32(a : i32, b : i32) : i32 { return a / b }\n"
      "  fn entry(n : i32) : i32 { return 42 / n }\n"
      "  fn entry_dep(n : i32) : i32 { return dep::v1::divide(42, n) }\n"
      "  fn div_dep(a : i32, b : i32) : i32 { return dep::v1::divide(a, b) }\n"
      "  fn invoke_c(p : fn_ptr() : void) : void { unsafe { p() } }\n"
      "  fn shl_i32(a : i32, b : i32) : i32 { return a << b }\n"
      "  fn div_i128_z(a : i64, b : i64) : i64 { return i64(i128(a) / i128(b)) }\n"
      "  fn rem_u128_z(a : u64, b : u64) : u64 { return u64(u128(a) % u128(b)) }\n"
      "  fn oob_view(idx : usize) : i32 {\n"
      "    arr : array(i32, 3) = {10, 20, 30}\n"
      "    v := arr.view()\n"
      "    return v[idx]\n"
      "  }\n"
      "}\n");
  fs::path trap_obj = tmp / "traps.taobj";
  fs::path trap_exp = tmp / "traps.taexp";
  fs::path trap_dyn = tmp / "traps.tadyn";
  CHECK_EQ(std::system(("\"" + ta_bin + "\" compile -O2 \"" + trap_ta.string() +
                        "\" --import-mod trap_dep=\"" + dep_ta.string() +
                        "\" -o \"" + trap_obj.string() + "\" --emit-exp v1=\"" + trap_exp.string() + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_bin + "\" link --in \"" + trap_obj.string() +
                        "\" --in \"" + dep_obj.string() + "\" --export-from traps_mod" +
                        " --export-exp \"" + trap_exp.string() + "\"" +
                        " --out \"" + trap_dyn.string() + "\" --id ta.test.traps").c_str()), 0);

  const auto run = "\"" + ta_bin + "\" run \"" + trap_dyn.string() + "\" v1 ";
  auto result_file = tmp / "context.stdout";
  CHECK_EQ(std::system((run + "entry 6 > \"" + result_file.string() + "\"").c_str()), 0);
  std::ifstream result_stream(result_file);
  std::string result;
  CHECK_TRUE(static_cast<bool>(std::getline(result_stream, result)));
  CHECK_EQ(result, std::string("7"));
  auto error_file = tmp / "context.stderr";
  const int trap_status = std::system((run + "entry 0 2> \"" + error_file.string() + "\"").c_str());
  CHECK_TRUE(WIFEXITED(trap_status));
  CHECK_EQ(WEXITSTATUS(trap_status), 1);
  std::ifstream error_stream(error_file);
  CHECK_TRUE(static_cast<bool>(std::getline(error_stream, result)));
  CHECK_TRUE(result.starts_with("context terminated by signal "));
  const int dep_status = std::system((run + "entry_dep 0").c_str());
  CHECK_TRUE(WIFEXITED(dep_status));
  CHECK_EQ(WEXITSTATUS(dep_status), 1);
  const int bad_entry_status = std::system((run + "div_i32 1").c_str());
  CHECK_TRUE(WIFEXITED(bad_entry_status));
  CHECK_EQ(WEXITSTATUS(bad_entry_status), 2);

  ta_lib_handle_t *h = nullptr;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(trap_dyn.c_str(), nullptr, &h, &init_err), TA_OK);
  if (!h) return;

  static int32_t (*s_div_i32)(int32_t, int32_t) = nullptr;
  static int32_t (*s_div_dep)(int32_t, int32_t) = nullptr;
  static void (*s_invoke_c)(void (*)()) = nullptr;
  static int32_t (*s_shl_i32)(int32_t, int32_t) = nullptr;
  static int64_t (*s_div_i128)(int64_t, int64_t) = nullptr;
  static uint64_t (*s_rem_u128)(uint64_t, uint64_t) = nullptr;
  static int32_t (*s_oob)(size_t) = nullptr;

  s_div_i32  = reinterpret_cast<int32_t (*)(int32_t, int32_t)>(ta_lib_get_fn_by_name(h, "v1", "div_i32"));
  s_div_dep  = reinterpret_cast<int32_t (*)(int32_t, int32_t)>(ta_lib_get_fn_by_name(h, "v1", "div_dep"));
  s_invoke_c = reinterpret_cast<void (*)(void (*)())>(ta_lib_get_fn_by_name(h, "v1", "invoke_c"));
  s_shl_i32  = reinterpret_cast<int32_t (*)(int32_t, int32_t)>(ta_lib_get_fn_by_name(h, "v1", "shl_i32"));
  s_div_i128 = reinterpret_cast<int64_t (*)(int64_t, int64_t)>(ta_lib_get_fn_by_name(h, "v1", "div_i128_z"));
  s_rem_u128 = reinterpret_cast<uint64_t (*)(uint64_t, uint64_t)>(ta_lib_get_fn_by_name(h, "v1", "rem_u128_z"));
  s_oob      = reinterpret_cast<int32_t (*)(size_t)>(ta_lib_get_fn_by_name(h, "v1", "oob_view"));
  CHECK_TRUE(s_div_i32 && s_div_dep && s_invoke_c && s_shl_i32 && s_div_i128 && s_rem_u128 && s_oob);

  if (s_div_i32 && s_div_dep && s_invoke_c && s_shl_i32 && s_div_i128 && s_rem_u128 && s_oob) {
    // Sanity non-trapping calls first
    CHECK_EQ(s_div_i32(42, 6), 7);
    CHECK_EQ(s_shl_i32(1, 5), 32);
    CHECK_EQ(s_div_i128(-100, 7), -14);
    CHECK_EQ(s_rem_u128(100, 7), 2u);
    CHECK_EQ(s_oob(2), 30);

    expect_traps_in_child([]() { volatile int32_t r = s_div_i32(10, 0); (void)r; }, "i32 / 0");
    expect_traps_in_child([]() { volatile int32_t r = s_div_dep(10, 0); (void)r; }, "abi(std) dependency");
    expect_traps_in_child([]() { s_invoke_c(abort_in_c); }, "abi(C) abort");
    expect_traps_in_child([]() { volatile int32_t r = s_div_i32(-2147483647 - 1, -1); (void)r; }, "INT_MIN / -1");
    expect_traps_in_child([]() { volatile int32_t r = s_shl_i32(1, 32); (void)r; }, "i32 << 32");
    expect_traps_in_child([]() { volatile int64_t r = s_div_i128(10, 0); (void)r; }, "i128 / 0");
    expect_traps_in_child([]() { volatile uint64_t r = s_rem_u128(10, 0); (void)r; }, "u128 % 0");
    expect_traps_in_child([]() { volatile int32_t r = s_oob(5); (void)r; }, "view OOB [5]");
    CHECK_EQ(s_div_dep(42, 6), 7);
  }

  uint32_t fini_err = 0;
  CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
}

// =========================================================================
// 4. Negative compiler tests (borrow-checker, pure, CT math, defer, unsafe, multi-file)
// =========================================================================

void test_negative_pass_b_rules() {
  // --- Borrow-checker ---
  // 1. Returning ref to by-value parameter rejected
  expect_compile_fail(
      "module pb_b1\n"
      "fn bad(x : i32) : ref i32 { return x }\n",
      "cannot return a borrow of local", __LINE__);

  // 2. Escaping local view into mut view parameter rejected
  expect_compile_fail(
      "module pb_b2\n"
      "fn leak(out : mut view(i32)) : void {\n"
      "  a : array(i32, 2) = {1, 2}\n"
      "  out = a.view()\n"
      "}\n",
      "stored in the memory of the caller", __LINE__);

  // 3. Escaping local view into outer struct field rejected
  expect_compile_fail(
      "module pb_b3\n"
      "class holder { v : view(i32) }\n"
      "fn leak_field(h : mut holder) : void {\n"
      "  a : array(i32, 2) = {1, 2}\n"
      "  h.v = a.view()\n"
      "}\n",
      "stored in the memory of the caller", __LINE__);

  // 4. Active defer keeps borrow alive across subsequent mutation
  expect_compile_fail(
      "module pb_b4\n"
      "fn use_ref(r : ref i32) : i32 { return r }\n"
      "fn bad() : void {\n"
      "  x : mut i32 = 1\n"
      "  r : ref i32 = x\n"
      "  defer { use_ref(r) }\n"
      "  x = 2\n"
      "}\n",
      "while borrowed", __LINE__);

  // 5. Mutating through ref mut while aliased by another ref rejected
  expect_compile_fail(
      "module pb_b5\n"
      "fn use_ref(r : ref i32) : i32 { return r }\n"
      "fn bad() : i32 {\n"
      "  x : mut i32 = 10\n"
      "  r1 : ref mut i32 = x\n"
      "  r2 : ref i32 = r1\n"
      "  r1 = 20\n"
      "  return use_ref(r2)\n"
      "}\n",
      "while borrowed by 'r2'", __LINE__);

  // 6. Positive: pure by-value arg does NOT pollute return lifetime!
  expect_compile_ok(
      "module pb_b6\n"
      "fn pick(a : ref i32, flag : i32) : ref i32 { if flag > 0 { return a }; return a }\n"
      "fn caller(x : ref i32) : ref i32 { f : i32 = 1; return pick(x, f) }\n",
      __LINE__);

  // --- Transitive pure fn ---
  // 7. pure fn creating local with non-pure dtor rejected
  expect_compile_fail(
      "module pb_p1\n"
      "static g : mut i32 = 0\n"
      "class noisy { x : i32 = 0; dtor { g += 1 } }\n"
      "pure fn bad() : i32 { n : noisy = {}; return n.x }\n",
      "pure", __LINE__);

  // 8. pure fn calling non-pure custom ctor rejected
  expect_compile_fail(
      "module pb_p2\n"
      "static g : mut i32 = 0\n"
      "class c { x : i32; ctor(v : i32) { g += 1; x = v } }\n"
      "pure fn bad() : i32 { o := c{1}; return o.x }\n",
      "pure", __LINE__);

  // 9. pure fn calling stateful global functor rejected
  expect_compile_fail(
      "module pb_p3\n"
      "fn counter [n : mut i32 = 0] () : i32 { n += 1; return n }\n"
      "pure fn bad() : i32 { return counter() }\n",
      "pure", __LINE__);

  // --- Compile-time arithmetic ---
  // 10. const fn division by zero rejected
  expect_compile_fail(
      "module pb_ct1\n"
      "const fn f() : i32 { return 10 / 0 }\n"
      "fn g() : i32 { return f() }\n",
      "division by zero", __LINE__);

  // 11. const fn INT_MIN / -1 rejected
  expect_compile_fail(
      "module pb_ct2\n"
      "const fn f() : i32 { return (-2147483647 - 1) / -1 }\n"
      "fn g() : i32 { return f() }\n",
      "overflow", __LINE__);

  // 12. const fn shift >= bit width rejected
  expect_compile_fail(
      "module pb_ct3\n"
      "const fn f() : i32 { return 1 << 32 }\n"
      "fn g() : i32 { return f() }\n",
      "shift", __LINE__);

  // --- defer / errdefer & unique runtime I ---
  // 13. `or return` inside `defer` rejected
  expect_compile_fail(
      "module pb_d1\n"
      "error e1\n"
      "fn fallible() : variant(i32, error) { return e1 }\n"
      "fn bad() : error {\n"
      "  defer { _ := fallible() or return err }\n"
      "  return error(0)\n"
      "}\n",
      "defer", __LINE__);

  // 14. Fallible `dtor() : error` class cannot be erased into `unique runtime I`
  expect_compile_fail(
      "module pb_u1\n"
      "error e1\n"
      "interface wi { fn v(this : self) : i32 }\n"
      "class wf : wi {\n"
      "  x : i32 = 1\n"
      "  fn v(this : self) : i32 { return this.x }\n"
      "  dtor : error { return e1 }\n"
      "}\n"
      "fn bad(u : move unique wf) : unique runtime wi { return move u }\n",
      "fallible destructor", __LINE__);

  // --- All `unsafe` enforcement paths ---
  // 15. `ta::unsafe_view` outside `unsafe` rejected
  expect_compile_fail(
      "module pb_un1\n"
      "fn bad(p : pointer) : view(u8) { return ta::unsafe_view(u8, p, usize(4)) }\n",
      "unsafe", __LINE__);

  // 16. Generic `unsafe fn` outside `unsafe` rejected
  expect_compile_fail(
      "module pb_un2\n"
      "unsafe fn g(x : any) : as x { return x }\n"
      "fn bad() : i32 { return g(1) }\n",
      "unsafe", __LINE__);

  // 17. `unsafe fn` coerced to safe `runtime fn` rejected
  expect_compile_fail(
      "module pb_un3\n"
      "unsafe fn danger(x : i32) : i32 { return x }\n"
      "fn take(f : runtime fn(i32) : i32) : i32 { return f(1) }\n"
      "fn bad() : i32 { return take(danger) }\n",
      "type mismatch", __LINE__);

  // 18. `unsafe fn` invoked through zero-sized functor outside `unsafe` rejected
  expect_compile_fail(
      "module pb_un4\n"
      "unsafe fn danger(x : i32) : i32 { return x }\n"
      "fn bad() : i32 { f := danger; return f(1) }\n",
      "unsafe", __LINE__);

  // 19. Interface `unsafe fn` called outside `unsafe` rejected
  expect_compile_fail(
      "module pb_un5\n"
      "interface raw_i { unsafe fn poke(this : self) : i32 }\n"
      "class raw_c : raw_i { unsafe fn poke(this : self) : i32 { return 1 } }\n"
      "fn bad(r : runtime raw_i) : i32 { return r.poke() }\n",
      "unsafe", __LINE__);

  // 20. Unsafe operator overload called outside `unsafe` rejected
  expect_compile_fail(
      "module pb_un6\n"
      "class num { v : i32; unsafe fn operator+(this : self, o : num) : num { return {this.v + o.v} } }\n"
      "fn bad(a : num, b : num) : num { return a + b }\n",
      "unsafe", __LINE__);

  // 21. Forward decl `unsafe` mismatch rejected
  expect_compile_fail(
      "module pb_un7\n"
      "fn f() : i32\n"
      "unsafe fn f() : i32 { return 1 }\n",
      "forward declaration", __LINE__);

  // 22. Duplicate concrete method on same class rejected
  expect_compile_fail(
      "module pb_un8\n"
      "class dup_c { fn m(this : self) : i32 { return 1 }; fn m(this : self) : i32 { return 2 } }\n",
      "duplicate method", __LINE__);

  // 23. `fn_ptr` binding to function with `copy` param rejected
  expect_compile_fail(
      "module pb_un9\n"
      "export callbacks abi(C) { fn take_copy(x : copy i32) : i32 { return x } }\n"
      "fn bad() : fn_ptr(i32) : i32 { return take_copy }\n",
      "no matching abi(C) function", __LINE__);
  expect_compile_fail(
      "module pb_std_pointer\n"
      "fn target(x : i32) : i32 { return x }\n"
      "fn bad() : fn_ptr(i32) : i32 { return target }\n",
      "no matching abi(C) function", __LINE__);
  expect_compile_fail(
      "module pb_std_pointer_export\n"
      "export v1 abi(std) { fn bad(p : fn_ptr(i32) : i32) : void {} }\n",
      "with fn_ptr outside abi(C)", __LINE__);

  // --- Multi-file diagnostics ---
  // 24. Error in extra_sources reports exact file name and line!
  {
    ta_comp::compile_options mopts;
    mopts.source_name = "first.ta";
    mopts.extra_sources.push_back({"second.ta", "module multi_diag\n\nfn bad() : i32 {\n  return true\n}\n"});
    auto mr = ta_comp::compile_source("module multi_diag\nfn good() : i32 { return 1 }\n", mopts);
    CHECK_TRUE(!mr.ok());
    CHECK_EQ(mr.error_file, "second.ta");
    CHECK_EQ(mr.error_line, 4u);
  }
}

// =========================================================================
// 5. `import mod` parity (enum, const, error, union, pure/unsafe, forward decl) + transitive imports
// =========================================================================

void test_import_mod_parity(const std::string &ta_bin, const fs::path &tmp) {
  fs::path mod_root = tmp / "mod_root";
  write_text(mod_root / "acme" / "base.ta",
      "module acme/base\n"
      "error base_err { denied }\n"
      "enum color { red = 1, green = 2, blue = 3 }\n"
      "magic : const i32 = 100\n"
      "union bits { f : f32; u : u32 }\n"
      "pure fn add_one(x : i32) : i32\n"
      "pure fn add_one(x : i32) : i32 { return x + 1 }\n"
      "unsafe fn raw_u(b : bits) : u32 { return b.u }\n");

  write_text(mod_root / "acme" / "mid.ta",
      "module acme/mid\n"
      "import acme/base as b\n"
      "pure fn mid_calc(x : i32) : i32 { return b::add_one(x) + b::magic }\n");

  fs::path app_ta = tmp / "mod_app.ta";
  write_text(app_ta,
      "module mod_app\n"
      "import acme/base as b\n"
      "import acme/mid as m\n"
      "pure fn pcheck() : i32 { return b::add_one(4) + m::mid_calc(5) }\n"
      "test \"import mod parity\" {\n"
      "  c : b::color = b::color::green\n"
      "  assert(i32(c) == 2)\n"
      "  assert(b::magic == 100)\n"
      "  assert(pcheck() == 5 + 106)\n"
      "  e : error = b::base_err::denied\n"
      "  assert(e == b::base_err::denied)\n"
      "  u : b::bits = {f := 1.0}\n"
      "  unsafe { assert(b::raw_u(u) == u32(0x3F800000)) }\n"
      "}\n");

  fs::path base_obj = tmp / "base.taobj";
  fs::path mid_obj  = tmp / "mid.taobj";
  fs::path app_obj  = tmp / "app.taobj";
  fs::path app_dyn  = tmp / "app.tadyn";

  CHECK_EQ(std::system(("\"" + ta_bin + "\" compile \"" + (mod_root / "acme" / "base.ta").string() +
                        "\" -o \"" + base_obj.string() + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_bin + "\" compile -I \"" + mod_root.string() + "\" \"" +
                        (mod_root / "acme" / "mid.ta").string() + "\" -o \"" + mid_obj.string() + "\"").c_str()), 0);

  // Also test `ta test` with `-I` (transitively loads acme/base from acme/mid!)
  fs::path app_only_mid = tmp / "app_only_mid.ta";
  write_text(app_only_mid,
      "module app_only_mid\n"
      "import acme/mid as m\n"
      "export v1 { fn run() : i32 { return m::mid_calc(9) } }\n");
  CHECK_EQ(std::system(("\"" + ta_bin + "\" compile -I \"" + mod_root.string() + "\" \"" +
                        app_only_mid.string() + "\" -o \"" + app_obj.string() + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_bin + "\" link --in \"" + base_obj.string() +
                        "\" --in \"" + mid_obj.string() +
                        "\" --in \"" + app_obj.string() +
                        "\" --out \"" + app_dyn.string() + "\" --id ta.test.mod_parity").c_str()), 0);

  ta_error_registry_t *reg1 = ta_error_registry_create();
  ta_lib_read_opts_t ropts1{};
  ropts1.error_registry = reg1;
  ta_lib_handle_t *h = nullptr;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(app_dyn.c_str(), &ropts1, &h, &init_err), TA_OK);
  if (h) {
    using run_fn_t = int32_t (*)();
    auto fn_run = reinterpret_cast<run_fn_t>(ta_lib_get_fn_by_name(h, "v1", "run"));
    CHECK_TRUE(fn_run != nullptr);
    if (fn_run) CHECK_EQ(fn_run(), 110);
    uint32_t fini_err = 0;
    CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
  }
  ta_error_registry_destroy(reg1);

  // Run full `app_ta` tests via `ta compile --import-mod` / `ta link`
  fs::path app2_obj = tmp / "app2.taobj";
  fs::path app2_ta = tmp / "app2.ta";
  write_text(app2_ta,
      "module app2\n"
      "import acme/base as b\n"
      "import acme/mid as m\n"
      "pure fn pcheck() : i32 { return b::add_one(4) + m::mid_calc(5) }\n"
      "export v1 {\n"
      "  fn run_all() : i32 {\n"
      "    c : b::color = b::color::green\n"
      "    if i32(c) != 2 { return -1 }\n"
      "    if b::magic != 100 { return -2 }\n"
      "    if pcheck() != 111 { return -3 }\n"
      "    e : error = b::base_err::denied\n"
      "    if e != b::base_err::denied { return -4 }\n"
      "    u : b::bits = {f := 1.0}\n"
      "    bits_v : mut u32 = 0\n"
      "    unsafe { bits_v = b::raw_u(u) }\n"
      "    if bits_v != u32(0x3F800000) { return -5 }\n"
      "    return 77\n"
      "  }\n"
      "}\n");
  fs::path app2_dyn = tmp / "app2.tadyn";
  CHECK_EQ(std::system(("\"" + ta_bin + "\" compile -I \"" + mod_root.string() + "\" \"" +
                        app2_ta.string() + "\" -o \"" + app2_obj.string() + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_bin + "\" link --in \"" + base_obj.string() +
                        "\" --in \"" + mid_obj.string() +
                        "\" --in \"" + app2_obj.string() +
                        "\" --out \"" + app2_dyn.string() + "\" --id ta.test.mod_parity2").c_str()), 0);

  ta_error_registry_t *reg2 = ta_error_registry_create();
  ta_lib_read_opts_t ropts2{};
  ropts2.error_registry = reg2;
  ta_lib_handle_t *h2 = nullptr;
  uint32_t init_err2 = 0;
  CHECK_EQ(ta_lib_open(app2_dyn.c_str(), &ropts2, &h2, &init_err2), TA_OK);
  if (h2) {
    using run_fn_t = int32_t (*)();
    auto fn_run = reinterpret_cast<run_fn_t>(ta_lib_get_fn_by_name(h2, "v1", "run_all"));
    CHECK_TRUE(fn_run != nullptr);
    if (fn_run) CHECK_EQ(fn_run(), 77);
    uint32_t fini_err2 = 0;
    CHECK_EQ(ta_lib_close(h2, &fini_err2), TA_OK);
  }
  ta_error_registry_destroy(reg2);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 4) {
    std::cerr << "usage: test_pass_b_compiler <ta-bin> <pass_b_hardening.ta> <c_abi_provider.o>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }

  const std::string ta_bin = argv[1];
  const fs::path pass_b_ta = argv[2];
  const fs::path c_prov_obj = argv[3];

  fs::path tmp = fs::temp_directory_path() / "tantalum_pass_b_conformance";
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  // 1. Run Pass B fixture via `ta test` at both -O0 and -O2
  for (const char *opt : {"-O0", "-O2"}) {
    std::string cmd = "\"" + ta_bin + "\" test " + opt + " \"" + pass_b_ta.string() + "\"";
    CHECK_EQ(std::system(cmd.c_str()), 0);
  }

  // 2. Bidirectional C <-> Tantalum SysV AMD64 C ABI (`abi(C)`)
  test_bidirectional_c_abi(ta_bin, pass_b_ta, c_prov_obj, tmp);

  // 3. Extended `.taexp` round-trip (ref, union, array, fn_ptr, pure, unsafe)
  test_taexp_extended_roundtrip(ta_bin, tmp);

  // 4. Runtime traps (div0, INT_MIN/-1, i128 div0, shift>=width, view OOB)
  test_runtime_traps(ta_bin, tmp);

  // 5. Negative Pass B compiler rules (24 checks)
  test_negative_pass_b_rules();

  // 6. `import mod` parity & transitive imports
  test_import_mod_parity(ta_bin, tmp);

  fs::remove_all(tmp);

  if (g_failures > 0) {
    std::cerr << "Pass B compiler conformance tests FAILED with " << g_failures << " error(s)\n";
    return 1;
  }
  std::cout << "Pass B compiler conformance tests PASSED!\n";
  return 0;
}
