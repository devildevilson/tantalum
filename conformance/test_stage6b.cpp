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

void test_negative_stage6b_rules() {
  ta_comp::compile_options opts;

  // 1. Passing non-callable i32 to `f : fn` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n1\n"
        "fn apply(f : fn, x : i32) : i32 { return f(x) }\n"
        "fn main() : i32 { return apply(123, 5) }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 2. Passing wrong signature to `f : fn(i32) : i32` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n2\n"
        "fn f_dbl(x : f64) : f64 { return x * 2.0 }\n"
        "fn apply(f : fn(i32) : i32, x : i32) : i32 { return f(x) }\n"
        "fn main() : i32 { return apply(f_dbl, 5) }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 3. Passing non-pure function to `f : pure fn(i32) : i32` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n3\n"
        "fn impure(x : i32) : i32 { return x + 1 }\n"
        "pure fn apply(f : pure fn(i32) : i32, x : i32) : i32 { return f(x) }\n"
        "fn main() : i32 { return apply(impure, 5) }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 4. Passing mutating functor to immutable `runtime fn() : i32` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n4\n"
        "fn call_ro(cb : runtime fn() : i32) : i32 { return cb() }\n"
        "fn main() : i32 {\n"
        "  fn counter [mut n : i32 = 0] () : i32 { n += 1; return n }\n"
        "  return call_ro(counter)\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 5. Mutating immutable captured variable `[k]` inside lambda is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n5\n"
        "fn main() {\n"
        "  k : i32 = 1\n"
        "  f := fn [k]() { k = 2 }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("immutable") != std::string::npos);
  }

  // 6. Returning lambda with `[&x]` reference capture (escape!) is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n6\n"
        "fn bad() : runtime fn() : i32 {\n"
        "  x : mut i32 = 7\n"
        "  f := fn [&x]() : i32 { return x }\n"
        "  return f\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("cannot return a borrow of local 'f'") != std::string::npos);
  }

  // 7. Moving `[&x]` lambda into `unique(...)` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n7\n"
        "fn allocate(sz : usize, al : usize) : variant(pointer, error) { return pointer(usize(0)) }\n"
        "fn free(p : pointer, sz : usize, al : usize) : error { return error(0) }\n"
        "fn bad() {\n"
        "  x : mut i32 = 7\n"
        "  f := fn [&x]() : i32 { return x }\n"
        "  u := unique(ta::typeof(f), f)\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("reference capture") != std::string::npos);
  }

  // 8. Capturing move-only variable by value `[u]` without `move` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n8\n"
        "class res { v : i32 = 1; dtor() {} }\n"
        "fn bad() {\n"
        "  r : res = {}\n"
        "  f := fn [r]() : i32 { return r.v }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("move-only") != std::string::npos);
  }

  // 9. Use-after-move after `[move r]` capture is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n9\n"
        "class res { v : i32 = 1; dtor() {} }\n"
        "fn bad() : i32 {\n"
        "  r : res = {}\n"
        "  f := fn [move r]() : i32 { return r.v }\n"
        "  return r.v\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("moved") != std::string::npos);
  }

  // 10. `pure fn` lambda with `[mut n := 0]` capture is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n10\n"
        "fn bad() {\n"
        "  f := pure fn [mut n := 0]() : i32 { return n }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("pure") != std::string::npos);
  }

  // 11. Using bare `fn(...) : R` as a concrete value variable type (without `runtime`) is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n11\n"
        "fn inc(x : i32) : i32 { return x + 1 }\n"
        "fn bad() {\n"
        "  f : fn(i32) : i32 = inc\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("runtime fn") != std::string::npos);
  }

  // 12. `class bad from fn(i32) : i32` with mismatched `operator()` signature is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6b_n12\n"
        "class bad from fn(i32) : i32 {\n"
        "  fn operator()(x : f64) : f64 { return x }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
  }
}

void test_static_direct_call_llvm_ir() {
  ta_comp::compile_options opts;
  opts.emit_llvm_ir = true;
  auto r = ta_comp::compile_source(
      "module inline_check\n"
      "pure fn det_step(x : i32) : i32 { return x * 3 + 1 }\n"
      "pure fn eval_static(f : pure fn(i32) : i32, x : i32) : i32 { return f(x) }\n"
      "export v1 {\n"
      "  pure fn run_static(x : i32) : i32 { return eval_static(det_step, x) }\n"
      "}\n",
      opts);
  CHECK_TRUE(r.ok());
  if (!r.ok()) {
    std::cerr << "compile error: " << r.error << "\n";
    return;
  }
  // Verify the specialized eval_static calls `@__ta_m_inline_check__det_step` DIRECTLY (zero indirect dispatch!)
  CHECK_TRUE(r.llvm_ir.find("call i32 @__ta_m_inline_check__det_step(i32") != std::string::npos);
}

void test_heap_erased_closures_e2e(const std::string &ta_cli,
                                   const std::string &budget_o,
                                   const std::string &fix_dir) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / ("ta_s6b_heap_" + std::to_string(getpid()));
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  std::string f_alloc_stub = (fs::path(fix_dir) / "ownership" / "allocator_stub.ta").string();
  std::string stub_obj     = (tmp / "allocator_stub.taobj").string();
  std::string alloc_exp    = (tmp / "allocator.v1.taexp").string();
  std::string budget_obj   = (tmp / "budget_alloc.taobj").string();
  std::string budget_lib   = (tmp / "budget_alloc.talib").string();
  std::string cls_ta       = (tmp / "closure_heap.ta").string();
  std::string cls_obj      = (tmp / "closure_heap.taobj").string();
  std::string cls_exp      = (tmp / "closure_heap.v1.taexp").string();
  std::string cls_dyn      = (tmp / "closure_heap.tadyn").string();

  CHECK_TRUE(write_file(cls_ta,
      "module closure_heap\n"
      "import sys_alloc::v1 as alloc\n"
      "\n"
      "fn make_unique_adder(k : i32) : variant(unique runtime fn(i32) : i32, error) {\n"
      "  lam := fn [k](x : i32) : i32 { return x + k }\n"
      "  u := unique(ta::typeof(lam), lam)\n"
      "  if u is unique ta::typeof(lam) { return move u } else { return u }\n"
      "}\n"
      "\n"
      "fn make_shared_mul(k : i32) : variant(shared runtime fn(i32) : i32, error) {\n"
      "  lam := fn [k](x : i32) : i32 { return x * k }\n"
      "  s := shared(ta::typeof(lam), lam)\n"
      "  if s is shared ta::typeof(lam) { return move s } else { return s }\n"
      "}\n"
      "\n"
      "export v1 {\n"
      "  fn run_heap_closures() : i32 {\n"
      "    alloc::reset()\n"
      "    sum : mut i32 = 0\n"
      "    do {\n"
      "      u_res := make_unique_adder(30)\n"
      "      if u_res is unique runtime fn(i32) : i32 {\n"
      "        sum += u_res(12)\n"
      "      } else {\n"
      "        return -1\n"
      "      }\n"
      "      s_res := make_shared_mul(5)\n"
      "      if s_res is shared runtime fn(i32) : i32 {\n"
      "        s2 := s_res.clone()\n"
      "        if s_res.strong_count() != u64(2) { return -2 }\n"
      "        sum += s2(10)\n"
      "      } else {\n"
      "        return -3\n"
      "      }\n"
      "    }\n"
      "    if alloc::get_live_allocs() != u64(0) { return -4 }\n"
      "    return sum\n"
      "  }\n"
      "}\n"));

  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_alloc_stub + "\" -o \"" + stub_obj +
                        "\" --emit-exp v1=\"" + alloc_exp + "\"").c_str()), 0);
  std::string pack_cmd =
      "\"" + ta_cli + "\" obj-pack"
      " --in \"" + budget_o + "\" --out \"" + budget_obj + "\" --module budget_alloc"
      " --contract v1=\"" + alloc_exp + "\""
      " --export v1:std:allocate:budget_allocate"
      " --export v1:std:free:budget_free"
      " --export v1:std:set_budget:budget_set_budget"
      " --export v1:std:get_live_allocs:budget_get_live_allocs"
      " --export v1:std:get_total_allocs:budget_get_total_allocs"
      " --export v1:std:get_total_frees:budget_get_total_frees"
      " --export v1:std:reset:budget_reset";
  CHECK_EQ(std::system(pack_cmd.c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" lib-pack --in \"" + budget_obj + "\" --out \"" +
                        budget_lib + "\" --id budget_alloc").c_str()), 0);

  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + cls_ta + "\" -o \"" + cls_obj +
                        "\" --emit-exp v1=\"" + cls_exp + "\""
                        " --import-exp sys_alloc::v1=\"" + alloc_exp + "\"").c_str()), 0);

  std::string link_cmd =
      "\"" + ta_cli + "\" link"
      " --in \"" + cls_obj + "\""
      " --in \"" + budget_lib + "\""
      " --provider-exp budget=\"" + alloc_exp + "\":budget_alloc:v1"
      " --bind closure_heap:alloc=budget"
      " --export-from closure_heap"
      " --export-exp \"" + cls_exp + "\""
      " --out \"" + cls_dyn + "\""
      " --id org.tantalum.closure_heap";
  CHECK_EQ(std::system(link_cmd.c_str()), 0);

  ta_error_registry_t *ereg = ta_error_registry_create();
  ta_lib_handle_t *lib = nullptr;
  ta_lib_read_opts_t oopts{};
  oopts.error_registry = ereg;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(cls_dyn.c_str(), &oopts, &lib, &init_err), TA_OK);
  CHECK_TRUE(lib != nullptr);
  if (lib) {
    void *fn_ptr = ta_lib_get_fn_by_name(lib, "v1", "run_heap_closures");
    CHECK_TRUE(fn_ptr != nullptr);
    if (fn_ptr) {
      using run_fn = int32_t (*)();
      int32_t rc = reinterpret_cast<run_fn>(fn_ptr)();
      CHECK_EQ(rc, 92); // (30+12) + (5*10) = 92
    }
    uint32_t fini_err = 0;
    CHECK_EQ(ta_lib_close(lib, &fini_err), TA_OK);
  }
  ta_error_registry_destroy(ereg);
  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 4) {
    std::cerr << "usage: test_stage6b <ta_cli> <budget_alloc.o> <fixtures_dir>\n";
    return 2;
  }
  const std::string ta_cli   = argv[1];
  const std::string budget_o = argv[2];
  const std::string fix_dir  = argv[3];

  test_negative_stage6b_rules();
  test_static_direct_call_llvm_ir();
  test_heap_erased_closures_e2e(ta_cli, budget_o, fix_dir);

  std::string demo_ta = (std::filesystem::path(fix_dir) / "meta" / "functors_lambdas.ta").string();
  std::string cmd = "\"" + ta_cli + "\" test \"" + demo_ta + "\"";
  CHECK_EQ(std::system(cmd.c_str()), 0);

  if (g_failures > 0) {
    std::cerr << "Stage 6B conformance FAILED with " << g_failures << " failure(s)\n";
    return 1;
  }
  std::cout << "Stage 6B conformance PASSED\n";
  return 0;
}
