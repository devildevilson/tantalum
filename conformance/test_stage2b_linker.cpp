/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Stage 2B conformance test: .taobj, smart static library .talib, and `ta link`
 *   1. Packs 3 compiled PIC .o fixtures into .taobj via `ta obj-pack`
 *   2. Seals lib_c and lib_b into signed smart `.talib` via `ta lib-pack`
 *      (verifying internal `internal_helper()` symbol isolation!)
 *   3. Verifies `.talib` signatures via offline trust chain (`root -> org.tatrust`)
 *   4. Links `app.taobj + lib_b.talib + lib_c.talib` via `ta link` with:
 *      - static allocator binding: app -> default_alloc (64 KiB)
 *      - TRANSITIVE static allocator binding: lib_b (and sub-dep lib_c!) -> sandbox_alloc (2 KiB)
 *      - dense deduplicated link-time ID domains ("ecs.component" + "render.pass")
 *   5. Loads the resulting signed `.tadyn` via `ta_lib_open` (zero dlopen!) and executes
 *      all checks on real native x86-64 code.
 */

#include "ta/format_v0.h"
#include "ta_runtime/crypto.h"
#include "ta_runtime/format.h"
#include "ta_runtime/loader.h"
#include "ta_runtime/trust.h"

#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>

namespace {

int g_failures = 0;

#define CHECK_EQ(actual, expected)                                                      \
    do {                                                                                \
        auto _a = (actual);                                                             \
        auto _e = (expected);                                                           \
        if (_a != _e) {                                                                 \
            std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_EQ failed: " #actual    \
                      << " (" << static_cast<long long>(_a) << ") != " #expected        \
                      << " (" << static_cast<long long>(_e) << ")\n";                   \
            ++g_failures;                                                               \
            return;                                                                     \
        }                                                                               \
    } while (0)

#define CHECK_TRUE(cond)                                                                \
    do {                                                                                \
        if (!(cond)) {                                                                  \
            std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_TRUE failed: " #cond "\n"; \
            ++g_failures;                                                               \
            return;                                                                     \
        }                                                                               \
    } while (0)

std::string hex_str(const uint8_t *data, size_t len) {
    std::vector<char> tmp(len * 2 + 1, '\0');
    ta_hex_encode(data, len, tmp.data());
    return std::string(tmp.data(), len * 2);
}

bool read_file(const std::string &path, std::vector<uint8_t> &out) {
    std::ifstream ifs(path, std::ios::binary | std::ios::ate);
    if (!ifs) return false;
    auto sz = ifs.tellg();
    if (sz < 0) return false;
    out.resize(static_cast<size_t>(sz));
    ifs.seekg(0, std::ios::beg);
    return sz == 0 || static_cast<bool>(ifs.read(reinterpret_cast<char *>(out.data()), sz));
}

void run_stage2b_e2e(const std::string &ta_cli,
                     const std::string &obj_c_raw,
                     const std::string &obj_b_raw,
                     const std::string &obj_app_raw) {
    namespace fs = std::filesystem;
    fs::path tmp = fs::temp_directory_path() / "tantalum_stage2b_e2e";
    fs::remove_all(tmp);
    fs::create_directories(tmp);

    std::string root_pub = (tmp / "root.takey").string();
    std::string root_sec = (tmp / "root.tasec").string();
    std::string pub_pub  = (tmp / "pub.takey").string();
    std::string pub_sec  = (tmp / "pub.tasec").string();
    std::string trust_doc = (tmp / "org.tatrust").string();

    CHECK_EQ(std::system(("\"" + ta_cli + "\" keygen --pub \"" + root_pub + "\" --sec \"" + root_sec + "\"").c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" keygen --pub \"" + pub_pub + "\" --sec \"" + pub_sec + "\"").c_str()), 0);

    std::string cmd_grant =
        "\"" + ta_cli + "\" trust-grant"
        " --issuer-sec \"" + root_sec + "\""
        " --grant \"" + pub_pub + ":prefix:org.tantalum.:publisher\""
        " --out \"" + trust_doc + "\"";
    CHECK_EQ(std::system(cmd_grant.c_str()), 0);

    /* Compute canonical API hash for allocator service contract */
    uint8_t alloc_api_hash[TA_HASH_SIZE]{};
    {
        ta_fn_param_spec_t p_alloc[1] = {{TA_TYPE_USIZE, TA_PASS_VALUE}};
        ta_fn_param_spec_t p_free[2]  = {{TA_TYPE_POINTER, TA_PASS_VALUE}, {TA_TYPE_USIZE, TA_PASS_VALUE}};
        ta_fn_spec_t afns[2] = {
            {"alloc", nullptr, 0, TA_TYPE_POINTER, p_alloc, 1},
            {"free",  nullptr, 0, TA_TYPE_ERROR,   p_free,  2},
        };
        ta_export_build_input_t aein{
            TA_TRIPLET_LINUX_X86_64_V1, TA_ABI_PROFILE_STD, TA_CC_SYSV_AMD64,
            nullptr, 0, afns, 2, nullptr, 0, nullptr, 0, nullptr, 0, nullptr, 0
        };
        ta_buf_t abuf{};
        CHECK_EQ(ta_build_export_block(&aein, &abuf, alloc_api_hash), TA_OK);
        ta_buf_free(&abuf);
    }
    std::string alloc_hex = hex_str(alloc_api_hash, TA_HASH_SIZE);

    /* 1. Pack raw .o files into .taobj */
    std::string taobj_c   = (tmp / "lib_c.taobj").string();
    std::string taobj_b   = (tmp / "lib_b.taobj").string();
    std::string taobj_app = (tmp / "app.taobj").string();

    std::string cmd_obj_c =
        "\"" + ta_cli + "\" obj-pack"
        " --in \"" + obj_c_raw + "\" --out \"" + taobj_c + "\" --module mod_c"
        " --export v1:std:c_get_helper:c_get_helper"
        " --export v1:std:c_alloc_probe:c_alloc_probe"
        " --export v1:std:c_id_transform:c_id_transform"
        " --export v1:std:c_id_velocity:c_id_velocity"
        " --import sys_alloc:v1:" + alloc_hex + ":0:alloc:__ta_imp_sys_alloc_alloc"
        " --import sys_alloc:v1:" + alloc_hex + ":1:free:__ta_imp_sys_alloc_free"
        " --link-id ecs.component:Transform:lid_transform"
        " --link-id ecs.component:Velocity:lid_velocity";
    CHECK_EQ(std::system(cmd_obj_c.c_str()), 0);

    std::string cmd_obj_b =
        "\"" + ta_cli + "\" obj-pack"
        " --in \"" + obj_b_raw + "\" --out \"" + taobj_b + "\" --module mod_b"
        " --dep org.tantalum.libc_sub"
        " --export v1:std:b_get_helper:b_get_helper"
        " --export v1:std:b_get_c_helper:b_get_c_helper"
        " --export v1:std:b_alloc_probe:b_alloc_probe"
        " --export v1:std:b_call_c_alloc:b_call_c_alloc"
        " --export v1:std:b_id_velocity:b_id_velocity"
        " --export v1:std:b_id_mesh:b_id_mesh"
        " --export v1:std:b_ecs_count:b_ecs_count"
        " --export v1:std:b_id_shadow:b_id_shadow"
        " --import sys_alloc:v1:" + alloc_hex + ":0:alloc:__ta_imp_sys_alloc_alloc"
        " --import sys_alloc:v1:" + alloc_hex + ":1:free:__ta_imp_sys_alloc_free"
        " --link-id ecs.component:Velocity:lid_velocity"
        " --link-id ecs.component:Mesh:lid_mesh"
        " --link-count ecs.component:lid_ecs_cnt"
        " --link-id render.pass:Shadow:lid_shadow";
    CHECK_EQ(std::system(cmd_obj_b.c_str()), 0);

    std::string cmd_obj_app =
        "\"" + ta_cli + "\" obj-pack"
        " --in \"" + obj_app_raw + "\" --out \"" + taobj_app + "\" --module app_mod"
        " --export v1:std:app_alloc_probe:app_alloc_probe"
        " --export v1:std:app_default_calls:app_default_calls"
        " --export v1:std:app_sandbox_calls:app_sandbox_calls"
        " --import sys_alloc:v1:" + alloc_hex + ":0:alloc:__ta_imp_sys_alloc_alloc"
        " --import sys_alloc:v1:" + alloc_hex + ":1:free:__ta_imp_sys_alloc_free";
    CHECK_EQ(std::system(cmd_obj_app.c_str()), 0);

    /* 2. Seal lib_c and lib_b into signed smart static libraries (.talib) */
    std::string talib_c = (tmp / "lib_c.talib").string();
    std::string talib_b = (tmp / "lib_b.talib").string();

    CHECK_EQ(std::system(("\"" + ta_cli + "\" lib-pack --in \"" + taobj_c + "\" --out \"" + talib_c +
                          "\" --id org.tantalum.libc_sub --sec \"" + pub_sec + "\"").c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" lib-pack --in \"" + taobj_b + "\" --out \"" + talib_b +
                          "\" --id org.tantalum.libb --sec \"" + pub_sec + "\"").c_str()), 0);

    /* Verify both .talib via CLI inspect & verify --root --trust */
    CHECK_EQ(std::system(("\"" + ta_cli + "\" inspect \"" + talib_b + "\"").c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" verify \"" + talib_b + "\" --root \"" + root_pub +
                          "\" --trust \"" + trust_doc + "\"").c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" verify \"" + talib_c + "\" --root \"" + root_pub +
                          "\" --trust \"" + trust_doc + "\"").c_str()), 0);

    /* 3. Negative check: API hash mismatch on static service binding must fail closed! */
    std::string bad_hex(64, 'a');
    std::string linked_bad = (tmp / "linked_bad.tadyn").string();
    std::string cmd_link_bad =
        "\"" + ta_cli + "\" link"
        " --in \"" + taobj_app + "\" --in \"" + talib_b + "\" --in \"" + talib_c + "\""
        " --out \"" + linked_bad + "\" --id org.tantalum.linked_app"
        " --provider default_alloc:" + bad_hex + ":0:default_alloc_alloc"
        " --provider default_alloc:" + bad_hex + ":1:default_alloc_free"
        " --bind app_mod:sys_alloc=default_alloc"
        " --bind org.tantalum.libb:sys_alloc=default_alloc";
    CHECK_TRUE(std::system(cmd_link_bad.c_str()) != 0);

    /* 4. Link app.taobj + lib_b.talib + lib_c.talib -> signed linked_app.tadyn
          Notice: ONLY org.tantalum.libb is bound to sandbox_alloc; org.tantalum.libc_sub
          inherits sandbox_alloc TRANSITIVELY through lib_b's dep_libs! */
    std::string linked_tadyn = (tmp / "linked_app.tadyn").string();
    std::string cmd_link =
        "\"" + ta_cli + "\" link"
        " --in \"" + taobj_app + "\""
        " --in \"" + talib_b + "\""
        " --in \"" + talib_c + "\""
        " --out \"" + linked_tadyn + "\""
        " --id org.tantalum.linked_app"
        " --root \"" + root_pub + "\""
        " --trust \"" + trust_doc + "\""
        " --provider default_alloc:" + alloc_hex + ":0:default_alloc_alloc"
        " --provider default_alloc:" + alloc_hex + ":1:default_alloc_free"
        " --provider sandbox_alloc:" + alloc_hex + ":0:sandbox_alloc_alloc"
        " --provider sandbox_alloc:" + alloc_hex + ":1:sandbox_alloc_free"
        " --bind app_mod:sys_alloc=default_alloc"
        " --bind org.tantalum.libb:sys_alloc=sandbox_alloc"
        " --sec \"" + pub_sec + "\"";
    CHECK_EQ(std::system(cmd_link.c_str()), 0);

    CHECK_EQ(std::system(("\"" + ta_cli + "\" inspect \"" + linked_tadyn + "\"").c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" verify \"" + linked_tadyn + "\" --root \"" + root_pub +
                          "\" --trust \"" + trust_doc + "\"").c_str()), 0);

    /* 5. Load linked_app.tadyn via ta_lib_open (NO dlopen!) verified by offline trust_store */
    std::vector<uint8_t> rkb, tdb;
    CHECK_TRUE(read_file(root_pub, rkb));
    CHECK_TRUE(read_file(trust_doc, tdb));
    uint8_t rpk[TA_PUBKEY_SIZE]{};
    CHECK_EQ(ta_decode_pubkey_file(rkb.data(), rkb.size(), rpk), TA_OK);

    ta_trust_store_t *store = ta_trust_store_create();
    CHECK_EQ(ta_trust_store_add_root(store, rpk), TA_OK);
    CHECK_EQ(ta_trust_store_add_doc(store, tdb.data(), tdb.size(), 0), TA_OK);

    ta_elf_verify_opts_t vopts{};
    vopts.required_role = TA_SIG_ROLE_PUBLISHER;
    vopts.trust_store = store;
    ta_lib_read_opts_t ropts{};
    ropts.verify_opts = &vopts;

    ta_lib_handle_t *h = nullptr;
    uint32_t init_err = 0;
    CHECK_EQ(ta_lib_open(linked_tadyn.c_str(), &ropts, &h, &init_err), TA_OK);
    CHECK_EQ(init_err, 0u);

    using u64_fn_t   = uint64_t (*)();
    using probe_fn_t = uint32_t (*)(uint64_t);

    auto b_helper     = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "b_get_helper"));
    auto b_c_helper   = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "b_get_c_helper"));
    auto app_probe    = reinterpret_cast<probe_fn_t>(ta_lib_get_fn_by_name(h, "v1", "app_alloc_probe"));
    auto b_probe      = reinterpret_cast<probe_fn_t>(ta_lib_get_fn_by_name(h, "v1", "b_alloc_probe"));
    auto b_c_probe    = reinterpret_cast<probe_fn_t>(ta_lib_get_fn_by_name(h, "v1", "b_call_c_alloc"));
    auto def_calls    = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "app_default_calls"));
    auto sbx_calls    = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "app_sandbox_calls"));
    auto c_id_tr      = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "c_id_transform"));
    auto c_id_vel     = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "c_id_velocity"));
    auto b_id_vel     = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "b_id_velocity"));
    auto b_id_mesh    = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "b_id_mesh"));
    auto b_ecs_cnt    = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "b_ecs_count"));
    auto b_id_shadow  = reinterpret_cast<u64_fn_t>(ta_lib_get_fn_by_name(h, "v1", "b_id_shadow"));

    CHECK_TRUE(b_helper && b_c_helper && app_probe && b_probe && b_c_probe && def_calls && sbx_calls);
    CHECK_TRUE(c_id_tr && c_id_vel && b_id_vel && b_id_mesh && b_ecs_cnt && b_id_shadow);

    /* A. Internal symbol isolation: lib_b's internal_helper() == 20, lib_c's == 30! */
    CHECK_EQ(b_helper(), 20u);
    CHECK_EQ(b_c_helper(), 30u);

    /* B. Static transitive service substitution:
          - app uses default_alloc (64 KiB)
          - lib_b AND its sub-dependency lib_c use sandbox_alloc (2 KiB)! */
    CHECK_EQ(app_probe(8192), 0u);
    CHECK_EQ(def_calls(), 1u);
    CHECK_EQ(sbx_calls(), 0u);

    CHECK_EQ(b_probe(1024), 0u);
    CHECK_EQ(b_c_probe(1024), 0u);
    CHECK_EQ(def_calls(), 1u);
    CHECK_EQ(sbx_calls(), 2u);

    /* 4 KiB exceeds sandbox_alloc's 2 KiB budget -> OOM in lib_c (via lib_b),
       while app_probe(4096) still succeeds via default_alloc! */
    CHECK_EQ(b_c_probe(4096), 1u);
    CHECK_EQ(app_probe(4096), 0u);
    CHECK_EQ(def_calls(), 2u);
    CHECK_EQ(sbx_calls(), 3u);

    /* C. Link-time ID domains:
          - deduplicated ("ecs.component", "Velocity") matches across lib_b and lib_c
          - {"Transform", "Velocity", "Mesh"} form dense {0, 1, 2}
          - domain count == 3
          - independent domain ("render.pass", "Shadow") == 0 */
    uint64_t id_tr   = c_id_tr();
    uint64_t id_vc   = c_id_vel();
    uint64_t id_vb   = b_id_vel();
    uint64_t id_mesh = b_id_mesh();
    CHECK_EQ(id_vc, id_vb);
    std::set<uint64_t> ecs_ids{id_tr, id_vb, id_mesh};
    CHECK_EQ(ecs_ids.size(), 3u);
    CHECK_TRUE(ecs_ids.count(0) == 1 && ecs_ids.count(1) == 1 && ecs_ids.count(2) == 1);
    CHECK_EQ(b_ecs_cnt(), 3u);
    CHECK_EQ(b_id_shadow(), 0u);

    uint32_t fini_err = 0;
    CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
    ta_trust_store_destroy(store);
    fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 5) {
        std::cerr << "usage: test_stage2b_linker <ta> <lib_c.o> <lib_b.o> <app.o>\n";
        return 2;
    }
    if (ta_crypto_init() != TA_OK) {
        std::cerr << "ta_crypto_init failed\n";
        return 2;
    }

    run_stage2b_e2e(argv[1], argv[2], argv[3], argv[4]);

    if (g_failures == 0) {
        std::cout << "STAGE 2B (TAOBJ + TALIB + TA LINK) CONFORMANCE TEST PASSED\n";
        return 0;
    }
    std::cerr << g_failures << " Stage 2B check(s) FAILED\n";
    return 1;
}
