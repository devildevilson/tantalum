// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

#include "ta/format_v0.h"
#include "ta_compiler/compiler.hpp"
#include "ta_runtime/context.h"
#include "ta_runtime/crypto.h"
#include "ta_runtime/elf_verify.h"
#include "ta_runtime/format.h"
#include "ta_runtime/loader.h"
#include "ta_runtime/obj.h"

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

void test_default_abi_rules() {
  ta_comp::compile_options opts;

  // 1. Class outside `export` defaults to `abi(native)` -> cannot cross export boundary
  {
    auto r = ta_comp::compile_source(
        "module abi_bad1\n"
        "class secret {\n"
        "  x : i32\n"
        "}\n"
        "export v1 {\n"
        "  fn leak(s : secret) : i32 {\n"
        "    return s.x\n"
        "  }\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("abi(native)") != std::string::npos);
  }

  // 2. Class explicitly marked `abi(native)` cannot be re-exported
  {
    auto r = ta_comp::compile_source(
        "module abi_bad2\n"
        "class secret abi(native) {\n"
        "  x : i32\n"
        "}\n"
        "export v1 {\n"
        "  secret\n"
        "}\n",
        opts);
    CHECK_TRUE(!r.ok());
    CHECK_TRUE(r.error.find("abi(native)") != std::string::npos);
  }

  // 3. Class declared inside `export v1` without explicit abi inherits `abi(std)`!
  {
    auto r = ta_comp::compile_source(
        "module abi_ok1\n"
        "export v1 {\n"
        "  class point {\n"
        "    x : i32\n"
        "    y : i32\n"
        "  }\n"
        "  fn sum(p : point) : i32 {\n"
        "    return p.x + p.y\n"
        "  }\n"
        "}\n",
        opts);
    CHECK_TRUE(r.ok());
    CHECK_EQ(r.exports.size(), 1u);
    CHECK_TRUE(r.exports[0].block_name == "v1");
    CHECK_TRUE(r.exports[0].abi_profile == "std");

    ta_export_view_t view{};
    CHECK_EQ(ta_parse_export_block(r.exports[0].taexp_bytes.data(),
                                   r.exports[0].taexp_bytes.size(), &view), TA_OK);
    CHECK_EQ(view.header.type_count, 1u);
    CHECK_EQ(view.header.fn_count, 1u);
    CHECK_EQ(view.fns[0].param_count, 1u);
    CHECK_EQ(view.fns[0].params[0].type_id, TA_TYPE_USER_BASE);
    CHECK_EQ(view.fns[0].ret_type_id, TA_TYPE_I32);
    ta_export_view_free(&view);
  }

  // 4. Class with default abi re-exported inside `export v1 { vec2 }` upgrades to export's abi(std)!
  {
    auto r = ta_comp::compile_source(
        "module abi_ok2\n"
        "class vec2 {\n"
        "  x : i32\n"
        "  y : i32\n"
        "}\n"
        "export v1 {\n"
        "  vec2\n"
        "  fn dot(a : vec2, b : vec2) : i32 {\n"
        "    return a.x * b.x + a.y * b.y\n"
        "  }\n"
        "}\n",
        opts);
    CHECK_TRUE(r.ok());
    CHECK_EQ(r.exports.size(), 1u);
  }
}

void test_cross_library_and_module_e2e(const std::string &ta_cli,
                                       const std::string &fix_dir) {
  namespace fs = std::filesystem;
  fs::path tmp = fs::temp_directory_path() / "tantalum_stage3_imports_e2e";
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  std::string f_svc_std = (fs::path(fix_dir) / "interop" / "service_std.ta").string();
  std::string f_svc_alt = (fs::path(fix_dir) / "interop" / "service_alt.ta").string();
  std::string f_svc_bad = (fs::path(fix_dir) / "interop" / "service_bad.ta").string();
  std::string f_helpers = (fs::path(fix_dir) / "interop" / "imports_helpers.ta").string();
  std::string f_client  = (fs::path(fix_dir) / "interop" / "imports_client.ta").string();

  std::string svc_std_obj = (tmp / "svc_std.taobj").string();
  std::string svc_std_exp = (tmp / "service.v1.taexp").string();
  std::string svc_std_lib = (tmp / "svc_std.talib").string();

  std::string svc_alt_obj = (tmp / "svc_alt.taobj").string();
  std::string svc_alt_exp = (tmp / "service_alt.v1.taexp").string();
  std::string svc_alt_lib = (tmp / "svc_alt.talib").string();

  std::string svc_bad_obj = (tmp / "svc_bad.taobj").string();
  std::string svc_bad_exp = (tmp / "service_bad.v1.taexp").string();
  std::string svc_bad_lib = (tmp / "svc_bad.talib").string();

  std::string helpers_obj = (tmp / "helpers.taobj").string();
  std::string client_obj  = (tmp / "client.taobj").string();
  std::string client_exp  = (tmp / "client.v1.taexp").string();

  std::string app_std_dyn = (tmp / "app_std.tadyn").string();
  std::string app_alt_dyn = (tmp / "app_alt.tadyn").string();
  std::string app_bad_dyn = (tmp / "app_bad.tadyn").string();

  // 1. Compile service_std, service_alt, service_bad + emit canonical .taexp + pack sealed .talib
  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_svc_std + "\" -o \"" + svc_std_obj +
                        "\" --emit-exp v1=\"" + svc_std_exp + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" lib-pack --in \"" + svc_std_obj + "\" --out \"" +
                        svc_std_lib + "\" --id service_std").c_str()), 0);

  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_svc_alt + "\" -o \"" + svc_alt_obj +
                        "\" --emit-exp v1=\"" + svc_alt_exp + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" lib-pack --in \"" + svc_alt_obj + "\" --out \"" +
                        svc_alt_lib + "\" --id service_alt").c_str()), 0);

  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_svc_bad + "\" -o \"" + svc_bad_obj +
                        "\" --emit-exp v1=\"" + svc_bad_exp + "\"").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" lib-pack --in \"" + svc_bad_obj + "\" --out \"" +
                        svc_bad_lib + "\" --id service_bad").c_str()), 0);

  // Confirm service_std and service_alt produced byte-identical canonical .taexp contracts!
  std::vector<uint8_t> exp_std_bytes, exp_alt_bytes, exp_bad_bytes;
  CHECK_TRUE(read_bytes(svc_std_exp, exp_std_bytes));
  CHECK_TRUE(read_bytes(svc_alt_exp, exp_alt_bytes));
  CHECK_TRUE(read_bytes(svc_bad_exp, exp_bad_bytes));
  CHECK_EQ(exp_std_bytes.size(), exp_alt_bytes.size());
  CHECK_TRUE(std::memcmp(exp_std_bytes.data(), exp_alt_bytes.data(), exp_std_bytes.size()) == 0);
  CHECK_TRUE(exp_std_bytes != exp_bad_bytes);

  // 2. Compile source module `helpers` (code <-> code)
  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_helpers + "\" -o \"" + helpers_obj + "\"").c_str()), 0);

  // 3. Compile `client` with BOTH `import service::v1 as svc` (.taexp) AND `import mod helpers as h` (.ta)
  CHECK_EQ(std::system(("\"" + ta_cli + "\" compile \"" + f_client + "\" -o \"" + client_obj +
                        "\" --emit-exp v1=\"" + client_exp + "\""
                        " --import-exp service::v1=\"" + svc_std_exp + "\""
                        " --import-mod helpers=\"" + f_helpers + "\"").c_str()), 0);

  // Inspect client.taobj metadata: must contain four ObjImportReq entries matching service.v1.taexp!
  std::vector<uint8_t> cobj_bytes;
  CHECK_TRUE(read_bytes(client_obj, cobj_bytes));
  ta_obj_verify_result_t ores{};
  CHECK_EQ(ta_verify_obj_bytes(cobj_bytes.data(), cobj_bytes.size(), nullptr, &ores), TA_OK);
  CHECK_EQ(ores.meta.header.import_req_count, 4u);
  ta_export_view_t sview{};
  CHECK_EQ(ta_parse_export_block(exp_std_bytes.data(), exp_std_bytes.size(), &sview), TA_OK);
  for (uint32_t i = 0; i < ores.meta.header.import_req_count; ++i) {
    CHECK_TRUE(std::memcmp(ores.meta.import_reqs[i].expected_api_hash,
                           sview.exec_api_hash, TA_HASH_SIZE) == 0);
  }
  ta_export_view_free(&sview);
  ta_obj_verify_result_free(&ores);

  // 4. Link client + helpers + svc_std.talib -> app_std.tadyn (with full typed --export-exp!)
  std::string link_std =
      "\"" + ta_cli + "\" link"
      " --in \"" + client_obj + "\""
      " --in \"" + helpers_obj + "\""
      " --in \"" + svc_std_lib + "\""
      " --provider-exp std_svc=\"" + svc_std_exp + "\":service_std:v1"
      " --bind client:svc=std_svc"
      " --export-from client"
      " --export-exp \"" + client_exp + "\""
      " --out \"" + app_std_dyn + "\""
      " --id org.tantalum.client_std";
  CHECK_EQ(std::system(link_std.c_str()), 0);

  // 5. Link the EXACT SAME client.taobj + helpers.taobj with svc_alt.talib (service substitution!)
  std::string link_alt =
      "\"" + ta_cli + "\" link"
      " --in \"" + client_obj + "\""
      " --in \"" + helpers_obj + "\""
      " --in \"" + svc_alt_lib + "\""
      " --provider-exp alt_svc=\"" + svc_alt_exp + "\":service_alt:v1"
      " --bind client:svc=alt_svc"
      " --export-from client"
      " --export-exp \"" + client_exp + "\""
      " --out \"" + app_alt_dyn + "\""
      " --id org.tantalum.client_alt";
  CHECK_EQ(std::system(link_alt.c_str()), 0);

  // 6. Negative: linking client.taobj against incompatible svc_bad.talib MUST FAIL (API hash mismatch!)
  std::string link_bad =
      "\"" + ta_cli + "\" link"
      " --in \"" + client_obj + "\""
      " --in \"" + helpers_obj + "\""
      " --in \"" + svc_bad_lib + "\""
      " --provider-exp bad_svc=\"" + svc_bad_exp + "\":service_bad:v1"
      " --bind client:svc=bad_svc"
      " --export-from client"
      " --out \"" + app_bad_dyn + "\""
      " --id org.tantalum.client_bad 2>/dev/null";
  CHECK_TRUE(std::system(link_bad.c_str()) != 0);

  // 7. Load app_std.tadyn via trusted loader ta_lib_open (NO dlopen!) and verify result == 123
  using run_all_fn_t = int64_t (*)(int32_t, int32_t, int64_t);
  {
    ta_lib_handle_t *h = nullptr;
    uint32_t init_err = 0;
    CHECK_EQ(ta_lib_open(app_std_dyn.c_str(), nullptr, &h, &init_err), TA_OK);
    auto fn = reinterpret_cast<run_all_fn_t>(ta_lib_get_fn_by_name(h, "v1", "run_all"));
    CHECK_TRUE(fn != nullptr);
    CHECK_EQ(fn(3, 4, 5), 123);
    uint32_t fini_err = 0;
    CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
  }

  // 8. Load app_alt.tadyn via trusted loader ta_lib_open (NO dlopen!) and verify result == 176
  {
    ta_lib_handle_t *h = nullptr;
    uint32_t init_err = 0;
    CHECK_EQ(ta_lib_open(app_alt_dyn.c_str(), nullptr, &h, &init_err), TA_OK);
    auto fn = reinterpret_cast<run_all_fn_t>(ta_lib_get_fn_by_name(h, "v1", "run_all"));
    CHECK_TRUE(fn != nullptr);
    CHECK_EQ(fn(3, 4, 5), 176);
    uint32_t fini_err = 0;
    CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
  }

  // Keep helpers static and import service dynamically. Exercise the same typed ABI
  // (class returns, ref mut and value arguments) without a static bootstrap archive.
  auto link_service = [&](const std::string &obj, const std::string &exp) {
    return std::system(("\"" + ta_cli + "\" link --in \"" + obj + "\" --export-exp \"" + exp +
                        "\" --id service --out \"" + (tmp / "service.tadyn").string() + "\"").c_str());
  };
  CHECK_EQ(link_service(svc_std_obj, svc_std_exp), 0);
  const std::string link_dynamic =
      "\"" + ta_cli + "\" link --in \"" + client_obj + "\" --in \"" + helpers_obj +
      "\" --provider-dyn svc=\"" + (tmp / "service.tadyn").string() + "\" --export-from client" +
      " --export-exp \"" + client_exp + "\" --id client --out \"" + (tmp / "client.tadyn").string() + "\"";
  CHECK_EQ(std::system(link_dynamic.c_str()), 0);
  const ta_context_edge_t edge{"svc", "v1", 0};
  const ta_context_image_t graph[] = {
      {"service.tadyn", "service", nullptr, nullptr, 0},
      {"client.tadyn", "client", nullptr, &edge, 1},
  };
  ta_context_t *ctx = nullptr;
  uint32_t failed = 0;
  CHECK_EQ(ta_context_prepare(tmp.c_str(), graph, 2, nullptr, nullptr, &ctx, &failed), TA_OK);
  CHECK_EQ(ta_context_activate(&ctx, &failed, nullptr), TA_OK);
  auto dynamic_run = reinterpret_cast<run_all_fn_t>(ta_context_get_fn(ctx, 1, "v1", 0));
  CHECK_TRUE(dynamic_run != nullptr);
  CHECK_EQ(dynamic_run(3, 4, 5), 123);
  CHECK_EQ(ta_context_close(ctx), 0u);
  ctx = nullptr;
  CHECK_EQ(link_service(svc_alt_obj, svc_alt_exp), 0);
  CHECK_EQ(ta_context_prepare(tmp.c_str(), graph, 2, nullptr, nullptr, &ctx, &failed), TA_ERR_HASH_MISMATCH);
  CHECK_TRUE(!ctx && failed == 1);
  CHECK_EQ(link_service(svc_bad_obj, svc_bad_exp), 0);
  CHECK_TRUE(std::system(link_dynamic.c_str()) != 0);

  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 3) {
    std::cerr << "usage: test_stage3_imports <ta> <fixtures_dir>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }

  test_default_abi_rules();
  test_cross_library_and_module_e2e(argv[1], argv[2]);

  if (g_failures == 0) {
    std::cout << "STAGE 3 (IMPORTS: LIB .TAEXP + MOD NAMESPACE + IMPL EXT) CONFORMANCE TEST PASSED\n";
    return 0;
  }
  std::cerr << g_failures << " Stage 3 imports check(s) FAILED\n";
  return 1;
}
