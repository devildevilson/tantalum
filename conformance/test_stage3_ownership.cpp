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

struct variant_i32_err {
  uint8_t tag;
  uint8_t pad[3];
  union {
    int32_t val;
    uint32_t err;
  } u;
};
static_assert(sizeof(variant_i32_err) == 8, "variant(i32, error) ABI size");

void test_negative_ownership_rules() {
  const std::string local_alloc =
      "fn allocate(size : usize, align : usize) : variant(pointer, error) {\n"
      "  return error(1)\n"
      "}\n"
      "fn free(ptr : pointer, size : usize, align : usize) : error {\n"
      "  return error(0)\n"
      "}\n";

  ta_comp::compile_options opts;

  // 1. Use-after-move rejected
  {
    auto r = ta_comp::compile_source(
        "module neg1\n" + local_alloc +
        "class res { x : i32  dtor() {} }\n"
        "fn f() : i32 {\n"
        "  a : res = {1}\n"
        "  b := move a\n"
        "  return a.x\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("moved") != std::string::npos);
  }

  // 2. Implicit copy of move-only type without `move` rejected
  {
    auto r = ta_comp::compile_source(
        "module neg2\n" + local_alloc +
        "class res { x : i32  dtor() {} }\n"
        "fn f() : i32 {\n"
        "  a : res = {1}\n"
        "  b := a\n"
        "  return b.x\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("move-only") != std::string::npos);
  }

  // 3. `shared T` forbidden when `T` has `dtor() : error`
  {
    auto r = ta_comp::compile_source(
        "module neg3\n" + local_alloc +
        "class bad_file {\n"
        "  fd : i32\n"
        "  dtor() : error { return error(0) }\n"
        "}\n"
        "fn f() : error {\n"
        "  r := shared(bad_file, {1})\n"
        "  return error(0)\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("shared") != std::string::npos);
  }

  // 4. Mutating field through `shared T` rejected
  {
    auto r = ta_comp::compile_source(
        "module neg4\n" + local_alloc +
        "class box { x : i32 }\n"
        "fn f() : i32 {\n"
        "  r : mut = shared(box, {1})\n"
        "  if r is shared box {\n"
        "    r.x = 2\n"
        "  }\n"
        "  return 0\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("shared") != std::string::npos);
  }

  // 5. Calling mutating method through `shared T` rejected
  {
    auto r = ta_comp::compile_source(
        "module neg5\n" + local_alloc +
        "class box {\n"
        "  x : i32\n"
        "  fn inc(this : mut self) { this.x = this.x + 1 }\n"
        "}\n"
        "fn f() : i32 {\n"
        "  r : mut = shared(box, {1})\n"
        "  if r is shared box {\n"
        "    r.inc()\n"
        "  }\n"
        "  return 0\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("mutating method") != std::string::npos);
  }

  // 6. Function returning `i32` cannot own a value with `dtor : error`
  {
    auto r = ta_comp::compile_source(
        "module neg6\n" + local_alloc +
        "class bad_file {\n"
        "  fd : i32\n"
        "  dtor() : error { return error(0) }\n"
        "}\n"
        "fn f() : i32 {\n"
        "  h : bad_file = {1}\n"
        "  return h.fd\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("fallible destructor") != std::string::npos);
  }

  // 7. Function returning `i32` cannot own `unique bad_file` either (transitive drop_effect!)
  {
    auto r = ta_comp::compile_source(
        "module neg7\n" + local_alloc +
        "class bad_file {\n"
        "  fd : i32\n"
        "  dtor() : error { return error(0) }\n"
        "}\n"
        "fn f() : i32 {\n"
        "  r := unique(bad_file, {1})\n"
        "  return 0\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("fallible destructor") != std::string::npos);
  }

  // 8. Cannot `move` out of borrowed parameter
  {
    auto r = ta_comp::compile_source(
        "module neg8\n" + local_alloc +
        "class box { x : i32 }\n"
        "fn steal(u : unique box) : unique box {\n"
        "  return move u\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("borrowed parameter") != std::string::npos);
  }

  // 9. `with allocator = immut_arena` rejected (allocator must be mutable)
  {
    auto r = ta_comp::compile_source(
        "module neg9\n"
        "class dummy_alloc {\n"
        "  x : i32\n"
        "  fn allocate(this : mut self, sz : usize, al : usize) : variant(pointer, error) { return error(1) }\n"
        "  fn free(this : mut self, p : pointer, sz : usize, al : usize) : error { return error(0) }\n"
        "}\n"
        "fn f() : i32 {\n"
        "  a : dummy_alloc = {}\n"
        "  with allocator = a {\n"
        "    r := unique(i32, 1)\n"
        "  }\n"
        "  return 0\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("immutable") != std::string::npos);
  }

  // 10. `with allocator = not_an_alloc` rejected (missing allocate/free methods)
  {
    auto r = ta_comp::compile_source(
        "module neg10\n"
        "class not_alloc { x : i32 }\n"
        "fn f() : i32 {\n"
        "  a : mut not_alloc = {}\n"
        "  with allocator = a {\n"
        "    r := unique(i32, 1)\n"
        "  }\n"
        "  return 0\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("allocate") != std::string::npos);
  }

  // 11. `with unknown_service = a` rejected cleanly
  {
    auto r = ta_comp::compile_source(
        "module neg11\n"
        "class dummy { x : i32 }\n"
        "fn f() : i32 {\n"
        "  a : mut dummy = {}\n"
        "  with bogus_svc = a {}\n"
        "  return 0\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("unsupported service") != std::string::npos);
  }
}

void test_ownership_e2e_with_budget_allocator(const std::string &ta_cli,
                                              const std::string &budget_o,
                                              const std::string &fix_dir) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / "tantalum_stage3_ownership_e2e";
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  std::string f_alloc_stub = (fs::path(fix_dir) / "ownership" / "allocator_stub.ta").string();
  std::string f_demo       = (fs::path(fix_dir) / "ownership" / "ownership_alloc.ta").string();

  std::string stub_obj     = (tmp / "allocator_stub.taobj").string();
  std::string alloc_exp    = (tmp / "allocator.v1.taexp").string();
  std::string budget_obj   = (tmp / "budget_alloc.taobj").string();
  std::string budget_lib   = (tmp / "budget_alloc.talib").string();
  std::string demo_obj     = (tmp / "ownership_demo.taobj").string();
  std::string demo_exp     = (tmp / "ownership_demo.v1.taexp").string();
  std::string demo_dyn     = (tmp / "ownership_demo.tadyn").string();

  // 1. Emit canonical allocator.v1.taexp from allocator_stub.ta
  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_alloc_stub + "\" -o \"" + stub_obj +
                        "\" --emit-exp v1=\"" + alloc_exp + "\"").c_str()), 0);

  // 2. Pack freestanding budget_alloc.o into budget_alloc.taobj -> budget_alloc.talib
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

  // 3. Compile ownership_demo.ta against allocator.v1.taexp (no libc, pure service import!)
  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_demo + "\" -o \"" + demo_obj +
                        "\" --emit-exp v1=\"" + demo_exp + "\""
                        " --import-exp sys_alloc::v1=\"" + alloc_exp + "\"").c_str()), 0);

  // 4. Link ownership_demo.taobj + budget_alloc.talib via `--bind ownership_demo:alloc=budget`!
  std::string link_cmd =
      "\"" + ta_cli + "\" link"
      " --in \"" + demo_obj + "\""
      " --in \"" + budget_lib + "\""
      " --provider-exp budget=\"" + alloc_exp + "\":budget_alloc:v1"
      " --bind ownership_demo:alloc=budget"
      " --export-from ownership_demo"
      " --export-exp \"" + demo_exp + "\""
      " --out \"" + demo_dyn + "\""
      " --id org.tantalum.ownership_demo";
  CHECK_EQ(std::system(link_cmd.c_str()), 0);

  // 5. Load ownership_demo.tadyn via ta_lib_open with live error registry (no dlopen!)
  std::vector<uint8_t> exp_bytes;
  {
    std::ifstream ifs(demo_exp, std::ios::binary | std::ios::ate);
    CHECK_TRUE(static_cast<bool>(ifs));
    auto sz = ifs.tellg();
    exp_bytes.resize(static_cast<size_t>(sz));
    ifs.seekg(0, std::ios::beg);
    CHECK_TRUE(static_cast<bool>(ifs.read(reinterpret_cast<char *>(exp_bytes.data()), sz)));
  }
  ta_export_view_t eview{};
  CHECK_EQ(ta_parse_export_block(exp_bytes.data(), exp_bytes.size(), &eview), TA_OK);
  uint8_t api_hash[TA_HASH_SIZE]{};
  std::memcpy(api_hash, eview.exec_api_hash, TA_HASH_SIZE);
  ta_export_view_free(&eview);

  ta_error_registry_t *ereg = ta_error_registry_create();
  CHECK_TRUE(ereg != nullptr);
  ta_lib_handle_t *lib = nullptr;
  ta_lib_read_opts_t oopts{};
  oopts.error_registry = ereg;
  uint32_t init_err = 0;
  CHECK_EQ(ta_lib_open(demo_dyn.c_str(), &oopts, &lib, &init_err), TA_OK);
  CHECK_TRUE(lib != nullptr);

  // Resolve process-unique error IDs for flush_failed & body_failed
  char k_flush[256]{}, k_body[256]{};
  CHECK_EQ(ta_error_format_public_key("v1", 2, api_hash, "flush_failed", 12, k_flush, sizeof(k_flush)), TA_OK);
  CHECK_EQ(ta_error_format_public_key("v1", 2, api_hash, "body_failed", 11, k_body, sizeof(k_body)), TA_OK);
  uint32_t err_flush = 0, err_body = 0;
  CHECK_EQ(ta_error_intern(ereg, k_flush, &err_flush), TA_OK);
  CHECK_EQ(ta_error_intern(ereg, k_body, &err_body), TA_OK);
  CHECK_TRUE(err_flush != 0 && err_body != 0 && err_flush != err_body);

  using fn_i32_void   = int32_t (*)();
  using fn_u64_void   = uint64_t (*)();
  using fn_var_bool   = variant_i32_err (*)(bool);
  using fn_var_void   = variant_i32_err (*)();
  using fn_err_bool   = uint32_t (*)(bool);

  auto f_dtor_order = reinterpret_cast<fn_i32_void>(ta_lib_get_fn_by_name(lib, "v1", "test_dtor_order"));
  auto f_dtor_prop  = reinterpret_cast<fn_var_bool>(ta_lib_get_fn_by_name(lib, "v1", "test_dtor_error_propagates"));
  auto f_dtor_first = reinterpret_cast<fn_var_void>(ta_lib_get_fn_by_name(lib, "v1", "test_dtor_first_error_wins"));
  auto f_uniq_ferr  = reinterpret_cast<fn_err_bool>(ta_lib_get_fn_by_name(lib, "v1", "test_unique_fallible_dtor"));
  auto f_uniq_life  = reinterpret_cast<fn_i32_void>(ta_lib_get_fn_by_name(lib, "v1", "test_unique_lifecycle"));
  auto f_shrd_life  = reinterpret_cast<fn_i32_void>(ta_lib_get_fn_by_name(lib, "v1", "test_shared_lifecycle"));
  auto f_live_cnt   = reinterpret_cast<fn_u64_void>(ta_lib_get_fn_by_name(lib, "v1", "get_live_allocs"));
  auto f_with_arena = reinterpret_cast<fn_i32_void>(ta_lib_get_fn_by_name(lib, "v1", "test_with_arena"));

  CHECK_TRUE(f_dtor_order && f_dtor_prop && f_dtor_first &&
             f_uniq_ferr && f_uniq_life && f_shrd_life && f_live_cnt && f_with_arena);

  // Test 1: reverse dtor order across blocks, break/continue, and move suppression
  CHECK_EQ(f_dtor_order(), 100);

  // Test 2a: fallible dtor succeeds when flag == false, overrides return with flush_failed when true
  {
    variant_i32_err ok_r = f_dtor_prop(false);
    CHECK_EQ(ok_r.tag, 0u);
    CHECK_EQ(ok_r.u.val, 42);

    variant_i32_err err_r = f_dtor_prop(true);
    CHECK_EQ(err_r.tag, 1u);
    CHECK_EQ(err_r.u.err, err_flush);
  }

  // Test 2b: first-error-wins when body returns body_failed AND dtor returns flush_failed
  {
    variant_i32_err r = f_dtor_first();
    CHECK_EQ(r.tag, 1u);
    CHECK_EQ(r.u.err, err_body);
  }

  // Test 2c: unique(fallible_handle) frees heap block AND propagates flush_failed!
  CHECK_EQ(f_uniq_ferr(false), 0u);
  CHECK_EQ(f_live_cnt(), 0u);
  CHECK_EQ(f_uniq_ferr(true), err_flush);
  CHECK_EQ(f_live_cnt(), 0u);

  // Test 3: unique T lifecycle + OOM budget + borrow + move + exact 0 live allocs
  CHECK_EQ(f_uniq_life(), 33);
  CHECK_EQ(f_live_cnt(), 0u);

  // Test 4: shared T single-block layout + explicit .clone() + strong_count + exact 0 live allocs
  CHECK_EQ(f_shrd_life(), 200);
  CHECK_EQ(f_live_cnt(), 0u);

  // Test 5: Step 4B `with allocator = my_arena { ... }` (pure-Tantalum bump arena, nested `with`, escaping `unique`)
  CHECK_EQ(f_with_arena(), 300);
  CHECK_EQ(f_live_cnt(), 0u);

  uint32_t fini_err = 0;
  CHECK_EQ(ta_lib_close(lib, &fini_err), TA_OK);
  ta_error_registry_destroy(ereg);
  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 4) {
    std::cerr << "usage: test_stage3_ownership <ta_cli> <budget_alloc.o> <fixtures_dir>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }
  test_negative_ownership_rules();
  test_ownership_e2e_with_budget_allocator(argv[1], argv[2], argv[3]);
  if (g_failures == 0) {
    std::cout << "test_stage3_ownership: ALL PASSED\n";
    return 0;
  }
  std::cerr << "test_stage3_ownership: " << g_failures << " failure(s)\n";
  return 1;
}
