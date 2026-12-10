// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta/format_v0.h"
#include "ta_compiler/compiler.hpp"
#include "ta_runtime/crypto.h"
#include "ta_runtime/loader.h"

#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <unistd.h>
#include <vector>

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

void test_negative_stage6a_rules() {
  ta_comp::compile_options opts;

  // 1. Ternary with non-bool condition is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n1\n"
        "fn f(x : i32) : i32 { return x ? 1 : 2 }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("bool") != std::string::npos);
  }

  // 2. Ternary with mismatched branch types is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n2\n"
        "fn f(c : bool) : i32 { a := c ? i32(1) : f64(2.0); return 0 }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("incompatible") != std::string::npos);
  }

  // 3. Bitwise '|' on plain non-flags enum is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n3\n"
        "enum color { red, green }\n"
        "fn f() { x := color::red | color::green }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 4. `flags(color)` on plain non-flags enum is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n4\n"
        "enum color { red, green }\n"
        "fn f(m : flags(color)) {}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("enum flags") != std::string::npos);
  }

  // 5. Implicit narrowing from `flags(perm)` to single `perm` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n5\n"
        "enum flags perm { read, write }\n"
        "fn f() { p : perm = perm::read | perm::write }\n",
        opts);
    CHECK_TRUE(!r.ok());
  }

  // 6. Non-exhaustive `match` on enum without `else` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n6\n"
        "enum color { red, green, blue }\n"
        "fn f(c : color) : i32 {\n"
        "  match c { color::red { return 1 } color::green { return 2 } }\n"
        "  return 0\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("non-exhaustive") != std::string::npos);
  }

  // 7. `pure fn` taking `mut` parameter is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n7\n"
        "pure fn bad(x : mut i32) { x += 1 }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("pure") != std::string::npos);
  }

  // 8. `pure fn` taking `view(mut T)` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n8\n"
        "pure fn bad(v : view(mut i32)) : i32 { return v[0] }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("pure") != std::string::npos);
  }

  // 9. `pure fn` taking raw `pointer` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n9\n"
        "pure fn bad(p : pointer) : usize { return usize(p) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("pure") != std::string::npos);
  }

  // 10. `pure fn` calling non-pure function is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n10\n"
        "fn helper(x : i32) : i32 { return x + 1 }\n"
        "pure fn bad(x : i32) : i32 { return helper(x) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("pure") != std::string::npos);
  }

  // 11. `pure fn` calling `ta::construct` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n11\n"
        "pure fn bad() {\n"
        "  raw : mut array(u8, 4) = {}\n"
        "  ta::construct(u8, raw.view_mut(), u8(1))\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("pure") != std::string::npos);
  }

  // 12. Class implementing `pure fn` interface method without `pure` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n12\n"
        "interface I { pure fn get(this : self) : i32 }\n"
        "class C : I {\n"
        "  v : i32 = 1\n"
        "  fn get(this : self) : i32 { return v }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("purity") != std::string::npos);
  }

  // 13. `ta::construct` on read-only `view(u8)` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n13\n"
        "fn f(buf : view(u8)) { ta::construct(u8, buf, u8(5)) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("view(mut u8)") != std::string::npos);
  }

  // 14. `ta::view_as_mut` on read-only `view(u8)` is REJECTED
  {
    auto r = ta_comp::compile_source(
        "module s6a_n14\n"
        "fn f(buf : view(u8)) : view(mut u8) { return ta::view_as_mut(u8, buf) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("view(mut u8)") != std::string::npos);
  }
}

void test_pure_taexp_and_llvm_attributes() {
  ta_comp::compile_options opts;
  opts.emit_llvm_ir = true;
  auto r = ta_comp::compile_source(
      "module pure_attr_check\n"
      "export v1 {\n"
      "  pure fn scalar_pure(a : i32, b : i32) : i32 { return a + b }\n"
      "  pure fn view_pure(v : view(i32)) : i32 {\n"
      "    s : mut i32 = 0\n"
      "    for x := v { s += x }\n"
      "    return s\n"
      "  }\n"
      "  fn regular_fn(a : i32) : i32 { return a * 2 }\n"
      "}\n",
      opts);
  CHECK_TRUE(r.ok());
  if (!r.ok()) {
    std::cerr << "compile error: " << r.error << "\n";
    return;
  }

  // 1. Check .taexp TA_FN_FLAG_PURE bit
  const ta_comp::emitted_export_block *eb = nullptr;
  for (const auto &b : r.exports) {
    if (b.block_name == "v1") { eb = &b; break; }
  }
  CHECK_TRUE(eb != nullptr);
  if (!eb) return;
  ta_export_view_t ev{};
  CHECK_EQ(ta_parse_export_block(eb->taexp_bytes.data(), eb->taexp_bytes.size(), &ev), TA_OK);
  bool saw_scalar = false, saw_view = false, saw_regular = false;
  for (uint32_t i = 0; i < ev.header.fn_count; ++i) {
    ta_str_slice_t sl{};
    CHECK_TRUE(ta_strpool_get(&ev.strings, ev.fns[i].name_str, &sl));
    std::string nm(sl.ptr, sl.len);
    if (nm == "scalar_pure") {
      saw_scalar = true;
      CHECK_TRUE((ev.fns[i].flags & TA_FN_FLAG_PURE) != 0);
    } else if (nm == "view_pure") {
      saw_view = true;
      CHECK_TRUE((ev.fns[i].flags & TA_FN_FLAG_PURE) != 0);
    } else if (nm == "regular_fn") {
      saw_regular = true;
      CHECK_TRUE((ev.fns[i].flags & TA_FN_FLAG_PURE) == 0);
    }
  }
  CHECK_TRUE(saw_scalar && saw_view && saw_regular);
  ta_export_view_free(&ev);

  // 2. Check LLVM IR emits memory(none), memory(read), nosync, nofree
  CHECK_TRUE(r.llvm_ir.find("memory(none)") != std::string::npos);
  CHECK_TRUE(r.llvm_ir.find("memory(read)") != std::string::npos);
  CHECK_TRUE(r.llvm_ir.find("nosync") != std::string::npos);
  CHECK_TRUE(r.llvm_ir.find("nofree") != std::string::npos);
}

void test_aligned_placement_e2e(const std::string &ta_cli,
                                const std::string &budget_o,
                                const std::string &fix_dir) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / ("ta_s6a_place_" + std::to_string(getpid()));
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  std::string f_alloc_stub = (fs::path(fix_dir) / "ownership" / "allocator_stub.ta").string();
  std::string stub_obj     = (tmp / "allocator_stub.taobj").string();
  std::string alloc_exp    = (tmp / "allocator.v1.taexp").string();
  std::string budget_obj   = (tmp / "budget_alloc.taobj").string();
  std::string budget_lib   = (tmp / "budget_alloc.talib").string();
  std::string place_ta     = (tmp / "place_demo.ta").string();
  std::string place_obj    = (tmp / "place_demo.taobj").string();
  std::string place_exp    = (tmp / "place_demo.v1.taexp").string();
  std::string place_dyn    = (tmp / "place_demo.tadyn").string();

  CHECK_TRUE(write_file(place_ta,
      "module place_demo\n"
      "import sys_alloc::v1 as alloc\n"
      "\n"
      "class tracked {\n"
      "  val : mut i32 = 0\n"
      "  log : view(mut i32)\n"
      "  ctor(v : i32, l : view(mut i32)) {\n"
      "    val = v\n"
      "    log = l\n"
      "    log[0] = log[0] + 1\n"
      "  }\n"
      "  dtor() {\n"
      "    log[1] = log[1] + 1\n"
      "  }\n"
      "}\n"
      "\n"
      "export v1 {\n"
      "  fn run_placement_cycle() : i32 {\n"
      "    alloc::reset()\n"
      "    log : mut array(i32, 2) = {0, 0}\n"
      "    res := alloc::allocate(usize(64), usize(16))\n"
      "    match res {\n"
      "      pointer {\n"
      "        // Single unsafe boundary: raw pointer -> checked view(mut u8)\n"
      "        unsafe {\n"
      "          buf := ta::unsafe_view_mut(u8, res, usize(64))\n"
      "          slot := buf.slice(usize(0), ta::sizeof(tracked))\n"
      "          ta::construct(tracked, slot, tracked{42, log.view_mut()})\n"
      "          if log[0] != 1 || log[1] != 0 { return -1 }\n"
      "\n"
      "          tv_mut := ta::view_as_mut(tracked, slot)\n"
      "          if tv_mut.len != usize(1) || tv_mut[0].val != 42 { return -2 }\n"
      "          tv_mut[0].val = 123\n"
      "\n"
      "          tv_ro := ta::view_as(tracked, slot.view())\n"
      "          if tv_ro[0].val != 123 { return -3 }\n"
      "\n"
      "          ta::destroy(tracked, slot)\n"
      "          if log[0] != 1 || log[1] != 1 { return -4 }\n"
      "        }\n"
      "\n"
      "        fe := alloc::free(res, usize(64), usize(16))\n"
      "        if fe != error(0) { return -5 }\n"
      "        if alloc::get_live_allocs() != u64(0) { return -6 }\n"
      "        return 123\n"
      "      }\n"
      "      error { return -99 }\n"
      "    }\n"
      "    return -100\n"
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

  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + place_ta + "\" -o \"" + place_obj +
                        "\" --emit-exp v1=\"" + place_exp + "\""
                        " --import-exp sys_alloc::v1=\"" + alloc_exp + "\"").c_str()), 0);

  std::string link_cmd =
      "\"" + ta_cli + "\" link"
      " --in \"" + place_obj + "\""
      " --in \"" + budget_lib + "\""
      " --provider-exp budget=\"" + alloc_exp + "\":budget_alloc:v1"
      " --bind place_demo:alloc=budget"
      " --export-from place_demo"
      " --export-exp \"" + place_exp + "\""
      " --out \"" + place_dyn + "\""
      " --id org.tantalum.place_demo";
  CHECK_EQ(std::system(link_cmd.c_str()), 0);

  ta_error_registry_t *ereg = ta_error_registry_create();
  ta_lib_handle_t *lib = nullptr;
  ta_lib_read_opts_t oopts{};
  oopts.error_registry = ereg;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(place_dyn.c_str(), &oopts, &lib, &init_err), TA_OK);
  CHECK_TRUE(lib != nullptr);
  if (lib) {
    void *fn_ptr = ta_lib_get_fn_by_name(lib, "v1", "run_placement_cycle");
    CHECK_TRUE(fn_ptr != nullptr);
    if (fn_ptr) {
      using run_fn = int32_t (*)();
      int32_t rc = reinterpret_cast<run_fn>(fn_ptr)();
      CHECK_EQ(rc, 123);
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
    std::cerr << "usage: test_stage6a <ta_cli> <budget_alloc.o> <fixtures_dir>\n";
    return 2;
  }
  const std::string ta_cli   = argv[1];
  const std::string budget_o = argv[2];
  const std::string fix_dir  = argv[3];

  test_negative_stage6a_rules();
  test_pure_taexp_and_llvm_attributes();
  test_aligned_placement_e2e(ta_cli, budget_o, fix_dir);

  std::string demo_ta = (std::filesystem::path(fix_dir) / "core" / "enums_pure_placement.ta").string();
  std::string cmd = "\"" + ta_cli + "\" test \"" + demo_ta + "\"";
  CHECK_EQ(std::system(cmd.c_str()), 0);

  if (g_failures > 0) {
    std::cerr << "Stage 6A conformance FAILED with " << g_failures << " failure(s)\n";
    return 1;
  }
  std::cout << "Stage 6A conformance PASSED\n";
  return 0;
}
