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

void test_negative_runtime_iface_rules() {
  const std::string prelude =
      "fn allocate(size : usize, align : usize) : variant(pointer, error) { return error(1) }\n"
      "fn free(ptr : pointer, size : usize, align : usize) : error { return error(0) }\n"
      "interface shape {\n"
      "  tag : i32\n"
      "  fn area(this : self) : i32\n"
      "  fn scale(this : mut self, f : i32)\n"
      "}\n"
      "class circle : shape {\n"
      "  tag : i32\n"
      "  r : i32\n"
      "  fn area(this : self) : i32 { return 3 * this.r * this.r }\n"
      "  fn scale(this : mut self, f : i32) { this.r = this.r * f }\n"
      "}\n"
      "class unrelated { x : i32 }\n";

  ta_comp::compile_options opts;

  // 1. Mutating field through immutable `runtime shape` rejected
  {
    auto r = ta_comp::compile_source(
        "module rneg1\n" + prelude +
        "fn f(s : runtime shape) { s.tag = 5 }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("immutable") != std::string::npos);
  }

  // 2. Calling `this : mut self` method through immutable `runtime shape` rejected
  {
    auto r = ta_comp::compile_source(
        "module rneg2\n" + prelude +
        "fn f(s : runtime shape) { s.scale(2) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("mutating method") != std::string::npos);
  }

  // 3. Passing immutable concrete `c : circle` to `runtime mut shape` rejected
  {
    auto r = ta_comp::compile_source(
        "module rneg3\n" + prelude +
        "fn g(s : runtime mut shape) { s.scale(2) }\n"
        "fn f() { c : circle = {1, 2}; g(c) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("immutable") != std::string::npos);
  }

  // 4. Coercing class that does not implement `shape` rejected
  {
    auto r = ta_comp::compile_source(
        "module rneg4\n" + prelude +
        "fn g(s : runtime shape) : i32 { return s.area() }\n"
        "fn f() : i32 { u : unrelated = {1}; return g(u) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("mismatch") != std::string::npos);
  }

  // 5. Mutating through `shared runtime shape` rejected
  {
    auto r = ta_comp::compile_source(
        "module rneg5\n" + prelude +
        "fn f(s : shared runtime shape) { s.scale(2) }\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("mutating method") != std::string::npos);
  }

  // 6. Boxing a class with `dtor : error` into `unique runtime shape` rejected
  {
    auto r = ta_comp::compile_source(
        "module rneg6\n" + prelude +
        "class bad_shape : shape {\n"
        "  tag : i32\n"
        "  fn area(this : self) : i32 { return 0 }\n"
        "  fn scale(this : mut self, f : i32) {}\n"
        "  dtor() : error { return error(0) }\n"
        "}\n"
        "fn f() : variant(unique runtime shape, error) {\n"
        "  u := unique(bad_shape, {1})\n"
        "  if u is unique bad_shape { return move u }\n"
        "  return error(1)\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("mismatch") != std::string::npos);
  }

  // 7. Implicit copy of `unique runtime shape` without `move` rejected
  {
    auto r = ta_comp::compile_source(
        "module rneg7\n" + prelude +
        "fn take(u : move unique runtime shape) : i32 { return u.area() }\n"
        "fn f(u : move unique runtime shape) : i32 {\n"
        "  return take(u)\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("move-only") != std::string::npos);
  }
}

void test_cross_library_runtime_iface_e2e(const std::string &ta_cli,
                                          const std::string &budget_o,
                                          const std::string &fix_dir) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / "tantalum_stage3_runtime_iface_e2e";
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  std::string f_alloc_stub = (fs::path(fix_dir) / "ownership" / "allocator_stub.ta").string();
  std::string f_lib        = (fs::path(fix_dir) / "interop" / "runtime_shapes_lib.ta").string();
  std::string f_client     = (fs::path(fix_dir) / "interop" / "runtime_shapes_client.ta").string();

  std::string stub_obj     = (tmp / "allocator_stub.taobj").string();
  std::string alloc_exp    = (tmp / "allocator.v1.taexp").string();
  std::string budget_obj   = (tmp / "budget_alloc.taobj").string();
  std::string budget_lib   = (tmp / "budget_alloc.talib").string();

  std::string shapes_obj   = (tmp / "rt_shapes.taobj").string();
  std::string shapes_exp   = (tmp / "rt_shapes.v1.taexp").string();
  std::string shapes_lib   = (tmp / "rt_shapes.talib").string();

  std::string client_obj   = (tmp / "rt_client.taobj").string();
  std::string client_exp   = (tmp / "rt_client.v1.taexp").string();
  std::string client_dyn   = (tmp / "rt_client.tadyn").string();

  // 1. Emit allocator.v1.taexp & pack budget_alloc.talib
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

  // 2. Compile provider `rt_shapes_lib.ta` -> rt_shapes.taobj + rt_shapes.v1.taexp -> rt_shapes.talib
  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_lib + "\" -o \"" + shapes_obj +
                        "\" --emit-exp v1=\"" + shapes_exp + "\""
                        " --import-exp sys_alloc::v1=\"" + alloc_exp + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" lib-pack --in \"" + shapes_obj + "\" --out \"" +
                        shapes_lib + "\" --id rt_shapes").c_str()), 0);

  // Verify rt_shapes.v1.taexp contains canonical IfaceDef[shape] with 1 field and 2 methods!
  {
    std::ifstream ifs(shapes_exp, std::ios::binary | std::ios::ate);
    CHECK_TRUE(static_cast<bool>(ifs));
    auto sz = ifs.tellg();
    std::vector<uint8_t> bytes(static_cast<size_t>(sz));
    ifs.seekg(0, std::ios::beg);
    CHECK_TRUE(static_cast<bool>(ifs.read(reinterpret_cast<char *>(bytes.data()), sz)));
    ta_export_view_t v{};
    CHECK_EQ(ta_parse_export_block(bytes.data(), bytes.size(), &v), TA_OK);
    CHECK_EQ(v.header.iface_count, 1u);
    CHECK_EQ(v.ifaces[0].field_count, 1u);
    CHECK_EQ(v.ifaces[0].method_count, 2u);
    ta_export_view_free(&v);
  }

  // 3. Compile client `rt_shapes_client.ta` importing ONLY `rt_shapes.v1.taexp` (never sees circle/rect!)
  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_client + "\" -o \"" + client_obj +
                        "\" --emit-exp v1=\"" + client_exp + "\""
                        " --import-exp sys_alloc::v1=\"" + alloc_exp + "\""
                        " --import-exp rt_shapes::v1=\"" + shapes_exp + "\"").c_str()), 0);

  // 4. Link rt_client + rt_shapes.talib + budget_alloc.talib -> rt_client.tadyn
  std::string link_cmd =
      "\"" + ta_cli + "\" link"
      " --in \"" + client_obj + "\""
      " --in \"" + shapes_lib + "\""
      " --in \"" + budget_lib + "\""
      " --provider-exp budget=\"" + alloc_exp + "\":budget_alloc:v1"
      " --provider-exp geom_prov=\"" + shapes_exp + "\":rt_shapes:v1"
      " --bind rt_shapes:alloc=budget"
      " --bind rt_client:alloc=budget"
      " --bind rt_client:geom=geom_prov"
      " --export-from rt_client"
      " --export-exp \"" + client_exp + "\""
      " --out \"" + client_dyn + "\""
      " --id org.tantalum.rt_client";
  CHECK_EQ(std::system(link_cmd.c_str()), 0);

  // 5. Load via TAELF loader (no dlopen, strict W^X, RELRO error slots!) and run all bidirectional tests
  ta_error_registry_t *ereg = ta_error_registry_create();
  CHECK_TRUE(ereg != nullptr);
  ta_lib_handle_t *lib = nullptr;
  ta_lib_read_opts_t oopts{};
  oopts.error_registry = ereg;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(client_dyn.c_str(), &oopts, &lib, &init_err), TA_OK);
  CHECK_TRUE(lib != nullptr);

  using fn_i32_void = int32_t (*)();
  using fn_u64_void = uint64_t (*)();

  auto f_unique = reinterpret_cast<fn_i32_void>(ta_lib_get_fn_by_name(lib, "v1", "test_cross_lib_unique"));
  auto f_shared = reinterpret_cast<fn_i32_void>(ta_lib_get_fn_by_name(lib, "v1", "test_cross_lib_shared"));
  auto f_c2p    = reinterpret_cast<fn_i32_void>(ta_lib_get_fn_by_name(lib, "v1", "test_client_to_provider_and_arena"));
  auto f_live   = reinterpret_cast<fn_u64_void>(ta_lib_get_fn_by_name(lib, "v1", "get_live_allocs"));

  CHECK_TRUE(f_unique && f_shared && f_c2p && f_live);

  CHECK_EQ(f_unique(), 100);
  CHECK_EQ(f_live(), 0u);

  CHECK_EQ(f_shared(), 200);
  CHECK_EQ(f_live(), 0u);

  CHECK_EQ(f_c2p(), 300);
  CHECK_EQ(f_live(), 0u);

  uint32_t fini_err = 0;
  CHECK_EQ(ta_lib_close(lib, &fini_err), TA_OK);
  ta_error_registry_destroy(ereg);
  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 4) {
    std::cerr << "usage: test_stage3_runtime_iface <ta_cli> <budget_alloc.o> <fixtures_dir>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }
  test_negative_runtime_iface_rules();
  test_cross_library_runtime_iface_e2e(argv[1], argv[2], argv[3]);
  if (g_failures == 0) {
    std::cout << "test_stage3_runtime_iface: ALL PASSED\n";
    return 0;
  }
  std::cerr << "test_stage3_runtime_iface: " << g_failures << " failure(s)\n";
  return 1;
}
