/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Stage 1 end-to-end conformance test:
 *   1. Generates publisher & unauthorized keys via `ta keygen` (.takey / .tasec)
 *   2. Packs a real compiled PIC ELF64 .so into a signed TAELF .tadyn via `ta pack`
 *   3. Verifies pure-data `ta inspect` and `ta verify --key` (zero code execution)
 *   4. Loads TWO independent instances via `ta_lib_open` (no dlopen!) with different
 *      budgeted allocators, checks isolated static state, 100 GiB OOM -> interned error,
 *      shared 32-bit error IDs, internal error keyed by payload_hash, and fail-closed
 *      rejection on tampering / unauthorized key before init().
 */

#include "ta/format_v0.h"
#include "ta_runtime/context.h"
#include "ta_runtime/crypto.h"
#include "ta_runtime/error_registry.h"
#include "ta_runtime/format.h"
#include "ta_runtime/loader.h"

#include <cstdint>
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

/* Two distinct host-provided budgeted allocators for Instance A and Instance B */
struct BudgetAllocState {
    size_t limit;
    size_t used;
    size_t alloc_calls;
    size_t free_calls;
};

BudgetAllocState g_alloc_a{4096, 0, 0, 0};
BudgetAllocState g_alloc_b{65536, 0, 0, 0};

void *alloc_impl(BudgetAllocState &st, size_t sz) {
    st.alloc_calls++;
    if (sz > st.limit || st.used > st.limit - sz) {
        return nullptr;
    }
    void *p = std::malloc(sz ? sz : 1);
    if (p) st.used += sz;
    return p;
}

uint32_t free_impl(BudgetAllocState &st, void *p, size_t sz) {
    st.free_calls++;
    if (p) {
        std::free(p);
        if (st.used >= sz) st.used -= sz;
    }
    return 0;
}

extern "C" {
void *alloc_a(size_t sz) { return alloc_impl(g_alloc_a, sz); }
uint32_t free_a(void *p, size_t sz) { return free_impl(g_alloc_a, p, sz); }
void *alloc_b(size_t sz) { return alloc_impl(g_alloc_b, sz); }
uint32_t free_b(void *p, size_t sz) { return free_impl(g_alloc_b, p, sz); }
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

void run_stage1_e2e(const std::string &ta_cli, const std::string &sample_so) {
    namespace fs = std::filesystem;
    fs::path tmp_dir = fs::temp_directory_path() / "tantalum_stage1_e2e";
    fs::remove_all(tmp_dir);  // keygen refuses to overwrite keys left by an aborted run
    fs::create_directories(tmp_dir);

    std::string pub_key_path = (tmp_dir / "publisher.takey").string();
    std::string sec_key_path = (tmp_dir / "publisher.tasec").string();
    std::string unauth_pub_path = (tmp_dir / "unauth.takey").string();
    std::string unauth_sec_path = (tmp_dir / "unauth.tasec").string();
    std::string tadyn_path = (tmp_dir / "sample.tadyn").string();
    std::string taexp_path = (tmp_dir / "sample.taexp").string();

    /* 1. Generate publisher keypair and unauthorized keypair via CLI */
    std::string cmd_kg1 = "\"" + ta_cli + "\" keygen --pub \"" + pub_key_path + "\" --sec \"" + sec_key_path + "\"";
    std::string cmd_kg2 = "\"" + ta_cli + "\" keygen --pub \"" + unauth_pub_path + "\" --sec \"" + unauth_sec_path + "\"";
    CHECK_EQ(std::system(cmd_kg1.c_str()), 0);
    CHECK_EQ(std::system(cmd_kg2.c_str()), 0);

    /* Compute canonical API hash for the allocator service contract */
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
    std::string alloc_hash_hex = hex_str(alloc_api_hash, TA_HASH_SIZE);

    /* 2. Pack real sample_lib.so -> signed sample.tadyn + external sample.taexp */
    std::string cmd_pack =
        "\"" + ta_cli + "\" pack"
        " --in \"" + sample_so + "\""
        " --out \"" + tadyn_path + "\""
        " --id org.tantalum.sample"
        " --version 0.1.0"
        " --export-name v1"
        " --abi std"
        " --embed-export"
        " --external-export \"" + taexp_path + "\""
        " --fn sample_alloc_and_sum"
        " --fn sample_inc_and_get"
        " --fn sample_trigger_internal_err"
        " --pub-error sample::oom"
        " --init sample_init"
        " --fini sample_fini"
        " --import sys_alloc:v1:" + alloc_hash_hex + ":0:alloc:0"
        " --import sys_alloc:v1:" + alloc_hash_hex + ":1:free:1"
        " --error-slot own:0:sample::oom:0"
        " --error-slot int:0:internal::bad_state:1"
        " --sec \"" + sec_key_path + "\"";
    CHECK_EQ(std::system(cmd_pack.c_str()), 0);

    /* 3. Pure-data CLI inspect & verify (both .tadyn and .taexp) */
    std::string cmd_inspect = "\"" + ta_cli + "\" inspect \"" + tadyn_path + "\"";
    std::string cmd_verify_ok = "\"" + ta_cli + "\" verify \"" + tadyn_path + "\" --key \"" + pub_key_path + "\" --role publisher";
    std::string cmd_verify_bad = "\"" + ta_cli + "\" verify \"" + tadyn_path + "\" --key \"" + unauth_pub_path + "\"";
    std::string cmd_verify_exp = "\"" + ta_cli + "\" verify \"" + taexp_path + "\"";
    CHECK_EQ(std::system(cmd_inspect.c_str()), 0);
    CHECK_EQ(std::system(cmd_verify_ok.c_str()), 0);
    CHECK_TRUE(std::system(cmd_verify_bad.c_str()) != 0);
    CHECK_EQ(std::system(cmd_verify_exp.c_str()), 0);

    /* Decode publisher & unauthorized public keys */
    std::vector<uint8_t> pub_raw, unauth_raw;
    CHECK_TRUE(read_file(pub_key_path, pub_raw));
    CHECK_TRUE(read_file(unauth_pub_path, unauth_raw));
    uint8_t pub_pk[TA_PUBKEY_SIZE]{}, unauth_pk[TA_PUBKEY_SIZE]{};
    CHECK_EQ(ta_decode_pubkey_file(pub_raw.data(), pub_raw.size(), pub_pk), TA_OK);
    CHECK_EQ(ta_decode_pubkey_file(unauth_raw.data(), unauth_raw.size(), unauth_pk), TA_OK);

    /* 4. Load TWO independent instances via ta_lib_open (NO dlopen!) */
    ta_error_registry_t *reg = ta_error_registry_create();
    CHECK_TRUE(reg != nullptr);

    const void *fns_a[2] = {reinterpret_cast<const void *>(&alloc_a),
                            reinterpret_cast<const void *>(&free_a)};
    const void *fns_b[2] = {reinterpret_cast<const void *>(&alloc_b),
                            reinterpret_cast<const void *>(&free_b)};

    ta_import_provider_t prov_a{"sys_alloc", "v1", alloc_api_hash, fns_a, 2, nullptr, nullptr, 0};
    ta_import_provider_t prov_b{"sys_alloc", "v1", alloc_api_hash, fns_b, 2, nullptr, nullptr, 0};

    ta_elf_verify_opts_t vopts_ok{pub_pk, TA_SIG_ROLE_PUBLISHER, nullptr, 0};
    ta_lib_read_opts_t ropts_a{&vopts_ok, reg, &prov_a, 1, 0};
    ta_lib_read_opts_t ropts_b{&vopts_ok, reg, &prov_b, 1, 0};

    ta_lib_handle_t *inst_a = nullptr;
    ta_lib_handle_t *inst_b = nullptr;
    uint32_t init_err = 0;

    ta_lib_handle_t *abandoned = nullptr;
    CHECK_EQ(ta_lib_prepare_file(tadyn_path.c_str(), &ropts_a, &abandoned), TA_OK);
    CHECK_TRUE(ta_lib_get_fn_by_name(abandoned, "v1", "sample_inc_and_get") == nullptr);
    uint32_t abandoned_fini = 999;
    CHECK_EQ(ta_lib_close(abandoned, &abandoned_fini), TA_OK);
    CHECK_EQ(abandoned_fini, 0u);

    CHECK_EQ(ta_lib_prepare_file(tadyn_path.c_str(), &ropts_a, &inst_a), TA_OK);
    CHECK_TRUE(ta_lib_get_fn(inst_a, "v1", 0) == nullptr);
    CHECK_TRUE(ta_lib_get_fn_by_name(inst_a, "v1", "sample_inc_and_get") == nullptr);
    void *binding = ta_lib_get_binding_fn(inst_a, "v1", 0);
    CHECK_TRUE(binding != nullptr);
    CHECK_EQ(ta_lib_activate(inst_a, &init_err), TA_OK);
    CHECK_EQ(init_err, 0u);
    CHECK_TRUE(ta_lib_get_fn(inst_a, "v1", 0) == binding);
    CHECK_EQ(ta_lib_activate(inst_a, &init_err), TA_ERR_INVALID_STATE);
    CHECK_EQ(ta_lib_open(tadyn_path.c_str(), &ropts_b, &inst_b, &init_err), TA_OK);
    CHECK_EQ(init_err, 0u);

    /* Resolve native function entries via embedded TAEX + .ta.bindings */
    using inc_fn_t = uint64_t (*)();
    using alloc_sum_fn_t = uint32_t (*)(uint64_t, uint64_t *);
    using int_err_fn_t = uint32_t (*)();

    auto a_inc = reinterpret_cast<inc_fn_t>(ta_lib_get_fn_by_name(inst_a, "v1", "sample_inc_and_get"));
    auto b_inc = reinterpret_cast<inc_fn_t>(ta_lib_get_fn_by_name(inst_b, "v1", "sample_inc_and_get"));
    auto a_alloc = reinterpret_cast<alloc_sum_fn_t>(ta_lib_get_fn_by_name(inst_a, "v1", "sample_alloc_and_sum"));
    auto b_alloc = reinterpret_cast<alloc_sum_fn_t>(ta_lib_get_fn_by_name(inst_b, "v1", "sample_alloc_and_sum"));
    auto a_ierr = reinterpret_cast<int_err_fn_t>(ta_lib_get_fn_by_name(inst_a, "v1", "sample_trigger_internal_err"));

    CHECK_TRUE(a_inc != nullptr && b_inc != nullptr);
    CHECK_TRUE(a_alloc != nullptr && b_alloc != nullptr);
    CHECK_TRUE(a_ierr != nullptr);
    CHECK_TRUE(reinterpret_cast<const void *>(a_inc) != reinterpret_cast<const void *>(b_inc));

    /* Check independent static memory & explicit init() (starts at 100) */
    CHECK_EQ(a_inc(), 101u);
    CHECK_EQ(a_inc(), 102u);
    CHECK_EQ(b_inc(), 101u);

    /* Check budgeted allocator A (4 KiB limit): 1 KiB succeeds */
    uint64_t sum = 0;
    CHECK_EQ(a_alloc(1024, &sum), 0u);
    CHECK_EQ(sum, 4ULL * (255ULL * 256ULL / 2ULL));
    CHECK_EQ(g_alloc_a.used, 0u);
    CHECK_EQ(g_alloc_a.alloc_calls, 1u);
    CHECK_EQ(g_alloc_a.free_calls, 1u);

    /* Check 100 GiB request on A -> returns interned public error sample::oom */
    const uint64_t hundred_gib = 100ULL * 1024ULL * 1024ULL * 1024ULL;
    uint32_t oom_a = a_alloc(hundred_gib, &sum);
    CHECK_TRUE(oom_a != 0u);
    const char *oom_key = ta_error_lookup(reg, oom_a);
    CHECK_TRUE(oom_key != nullptr);
    CHECK_TRUE(std::string(oom_key).find("pub:v1:") == 0);
    CHECK_TRUE(std::string(oom_key).ends_with(":sample::oom"));

    /* Check 8 KiB request: A rejects (limit 4 KiB), B succeeds (limit 64 KiB)! */
    CHECK_EQ(a_alloc(8192, &sum), oom_a);
    CHECK_EQ(b_alloc(8192, &sum), 0u);
    CHECK_EQ(g_alloc_b.used, 0u);

    /* Check 100 GiB request on B -> returns IDENTICAL 32-bit error ID */
    uint32_t oom_b = b_alloc(hundred_gib, &sum);
    CHECK_EQ(oom_b, oom_a);

    /* Check internal error is bound to payload_hash */
    uint32_t ierr = a_ierr();
    CHECK_TRUE(ierr != 0u && ierr != oom_a);
    const char *ierr_key = ta_error_lookup(reg, ierr);
    CHECK_TRUE(ierr_key != nullptr);
    std::string expected_int_prefix = "int:" + hex_str(ta_lib_payload_hash(inst_a), TA_HASH_SIZE) + ":internal::bad_state";
    CHECK_TRUE(std::string(ierr_key) == expected_int_prefix);

    /* Prepare A1 and A2 against a single B, then activate B before exposing either caller. */
    std::vector<uint8_t> dependency_exp;
    CHECK_TRUE(read_file(taexp_path, dependency_exp));
    uint8_t dependency_hash[TA_HASH_SIZE]{};
    ta_sha256(dependency_exp.data(), dependency_exp.size(), dependency_hash);
    std::string consumer_path = (tmp_dir / "consumer.tadyn").string();
    std::string pack_consumer =
        "\"" + ta_cli + "\" pack --in \"" + sample_so + "\" --out \"" + consumer_path + "\"" +
        " --id org.tantalum.consumer --embed-export --fn sample_tick_with_dependency" +
        " --init sample_init --fini sample_fini" +
        " --import dep:v1:" + hex_str(dependency_hash, TA_HASH_SIZE) + ":1:sample_inc_and_get:0" +
        " --sec \"" + sec_key_path + "\"";
    CHECK_EQ(std::system(pack_consumer.c_str()), 0);
    ta_lib_handle_t *dependency = nullptr;
    CHECK_EQ(ta_lib_prepare_file(tadyn_path.c_str(), &ropts_a, &dependency), TA_OK);
    const void *dep_functions[] = {nullptr, ta_lib_get_binding_fn(dependency, "v1", 1)};
    CHECK_TRUE(dep_functions[1] != nullptr);
    ta_import_provider_t dep_provider{"dep", "v1", dependency_hash, dep_functions, 2, nullptr, nullptr, 0};
    ta_lib_read_opts_t consumer_opts{&vopts_ok, reg, &dep_provider, 1, 0};
    ta_lib_handle_t *consumer_a = nullptr;
    ta_lib_handle_t *consumer_b = nullptr;
    CHECK_EQ(ta_lib_prepare_file(consumer_path.c_str(), &consumer_opts, &consumer_a), TA_OK);
    CHECK_EQ(ta_lib_prepare_file(consumer_path.c_str(), &consumer_opts, &consumer_b), TA_OK);
    CHECK_EQ(ta_lib_activate(dependency, nullptr), TA_OK);
    CHECK_TRUE(ta_lib_get_fn_by_name(dependency, "v1", "sample_inc_and_get") == dep_functions[1]);
    CHECK_EQ(ta_lib_activate(consumer_a, nullptr), TA_OK);
    CHECK_EQ(ta_lib_activate(consumer_b, nullptr), TA_OK);
    auto tick_a = reinterpret_cast<inc_fn_t>(ta_lib_get_fn_by_name(consumer_a, "v1", "sample_tick_with_dependency"));
    auto tick_b = reinterpret_cast<inc_fn_t>(ta_lib_get_fn_by_name(consumer_b, "v1", "sample_tick_with_dependency"));
    CHECK_TRUE(tick_a && tick_b);
    CHECK_EQ(tick_a(), 101101u);
    CHECK_EQ(tick_b(), 101102u);
    CHECK_EQ(ta_lib_close(consumer_a, nullptr), TA_OK);
    CHECK_EQ(tick_b(), 102103u);
    CHECK_EQ(ta_lib_close(consumer_b, nullptr), TA_OK);
    CHECK_EQ(ta_lib_close(dependency, nullptr), TA_OK);

    /* Context API also runs on builds without the optional static bootstrap. */
    std::string counter_path = (tmp_dir / "counter.tadyn").string();
    std::string pack_counter =
        "\"" + ta_cli + "\" pack --in \"" + sample_so + "\" --out \"" + counter_path + "\"" +
        " --id org.tantalum.counter --embed-export --fn sample_alloc_and_sum" +
        " --fn sample_inc_and_get --fn sample_trigger_internal_err --pub-error sample::oom" +
        " --init sample_init --fini sample_fini --sec \"" + sec_key_path + "\"";
    CHECK_EQ(std::system(pack_counter.c_str()), 0);
    ta_context_edge_t edge{"dep", "v1", 0};
    ta_context_image_t images[] = {
        {"counter.tadyn", "org.tantalum.counter", nullptr, nullptr, 0},
        {"consumer.tadyn", "org.tantalum.consumer", nullptr, &edge, 1},
    };
    ta_context_t *ctx = nullptr;
    uint32_t failed = 0;
    CHECK_EQ(ta_context_prepare(tmp_dir.c_str(), images, 2, nullptr, &vopts_ok, &ctx, &failed), TA_OK);
    CHECK_TRUE(!ta_context_get_fn(ctx, 1, "v1", 0));
    CHECK_EQ(ta_context_activate(&ctx, &failed, nullptr), TA_OK);
    CHECK_EQ(ta_context_activate(&ctx, &failed, nullptr), TA_ERR_INVALID_STATE);
    auto tick = reinterpret_cast<inc_fn_t>(ta_context_get_fn(ctx, 1, "v1", 0));
    CHECK_TRUE(tick && tick() == 101101u);
    CHECK_EQ(ta_context_close(ctx), 0u);
    ctx = nullptr;
    edge.provider = 1;
    CHECK_EQ(ta_context_prepare(tmp_dir.c_str(), images, 2, nullptr, &vopts_ok, &ctx, &failed),
             TA_ERR_UNRESOLVED_IMPORT);
    CHECK_TRUE(!ctx && failed == 1);
    edge.provider = 0;
    uint8_t wrong_pin[TA_HASH_SIZE]{};
    images[0].payload_hash = wrong_pin;
    CHECK_EQ(ta_context_prepare(tmp_dir.c_str(), images, 2, nullptr, &vopts_ok, &ctx, &failed),
             TA_ERR_HASH_MISMATCH);
    CHECK_TRUE(!ctx && failed == 0);

    std::string fail_init_path = (tmp_dir / "fail_init.tadyn").string();
    std::string pack_fail_init =
        "\"" + ta_cli + "\" pack --in \"" + sample_so + "\" --out \"" + fail_init_path + "\"" +
        " --id org.tantalum.fail-init --embed-export --fn sample_inc_and_get" +
        " --init sample_failing_init --fini sample_fini --sec \"" + sec_key_path + "\"";
    CHECK_EQ(std::system(pack_fail_init.c_str()), 0);
    ta_lib_handle_t *failed_init = nullptr;
    CHECK_EQ(ta_lib_prepare_file(fail_init_path.c_str(), &ropts_a, &failed_init), TA_OK);
    CHECK_EQ(ta_lib_activate(failed_init, &init_err), TA_ERR_INIT_FAILED);
    CHECK_EQ(init_err, 81u);
    CHECK_TRUE(ta_lib_get_fn(failed_init, "v1", 0) == nullptr);
    CHECK_EQ(ta_lib_activate(failed_init, nullptr), TA_ERR_INVALID_STATE);
    CHECK_EQ(ta_lib_close(failed_init, &abandoned_fini), TA_OK);
    CHECK_EQ(abandoned_fini, 0u);

    /* 5. Security fail-closed checks on loader (unauthorized key & tampered bytes) */
    {
        ta_elf_verify_opts_t vopts_unauth{unauth_pk, TA_SIG_ROLE_PUBLISHER, nullptr, 0};
        ta_lib_read_opts_t ropts_unauth{&vopts_unauth, reg, &prov_a, 1, 0};
        ta_lib_handle_t *bad_h = nullptr;
        CHECK_EQ(ta_lib_open(tadyn_path.c_str(), &ropts_unauth, &bad_h, &init_err),
                 TA_ERR_SIG_NOT_FOUND);
        CHECK_TRUE(bad_h == nullptr);

        /* Tamper with incompatible allocator API hash -> rejected before init */
        uint8_t wrong_hash[TA_HASH_SIZE]{};
        wrong_hash[0] = 0xAA;
        ta_import_provider_t bad_prov{"sys_alloc", "v1", wrong_hash, fns_a, 2, nullptr, nullptr, 0};
        ta_lib_read_opts_t ropts_bad_api{&vopts_ok, reg, &bad_prov, 1, 0};
        CHECK_EQ(ta_lib_open(tadyn_path.c_str(), &ropts_bad_api, &bad_h, &init_err),
                 TA_ERR_HASH_MISMATCH);
        CHECK_TRUE(bad_h == nullptr);
        /* Foreign custom triplet "abracadabra777" can be packed & inspected,
           but native linux-x86_64-v1 loader must reject it with TA_ERR_BAD_TARGET */
        std::string foreign_tadyn = (tmp_dir / "foreign.tadyn").string();
        std::string cmd_pack_foreign =
            "\"" + ta_cli + "\" pack"
            " --in \"" + sample_so + "\""
            " --out \"" + foreign_tadyn + "\""
            " --id org.tantalum.foreign"
            " --target abracadabra777"
            " --embed-export"
            " --fn sample_inc_and_get"
            " --sec \"" + sec_key_path + "\"";
        CHECK_EQ(std::system(cmd_pack_foreign.c_str()), 0);
        std::string cmd_verify_foreign =
            "\"" + ta_cli + "\" verify \"" + foreign_tadyn + "\" --key \"" + pub_key_path + "\"";
        CHECK_EQ(std::system(cmd_verify_foreign.c_str()), 0);

        ta_lib_read_opts_t ropts_foreign{&vopts_ok, reg, nullptr, 0, 0};
        CHECK_EQ(ta_lib_open(foreign_tadyn.c_str(), &ropts_foreign, &bad_h, &init_err),
                 TA_ERR_BAD_TARGET);
        CHECK_TRUE(bad_h == nullptr);
    }

    /* 6. Unload both instances and verify error strings persist in registry */
    uint32_t fini_err = 999;
    CHECK_EQ(ta_lib_close(inst_a, &fini_err), TA_OK);
    CHECK_EQ(fini_err, 0u);
    CHECK_EQ(ta_lib_close(inst_b, &fini_err), TA_OK);
    CHECK_EQ(fini_err, 0u);

    CHECK_TRUE(ta_error_lookup(reg, oom_a) != nullptr);
    CHECK_TRUE(ta_error_lookup(reg, ierr) != nullptr);

    ta_error_registry_destroy(reg);
    fs::remove_all(tmp_dir);
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 3) {
        std::cerr << "usage: test_stage1_e2e <path/to/ta> <path/to/sample_lib.so>\n";
        return 2;
    }
    if (ta_crypto_init() != TA_OK) {
        std::cerr << "ta_crypto_init failed\n";
        return 2;
    }

    run_stage1_e2e(argv[1], argv[2]);

    if (g_failures == 0) {
        std::cout << "STAGE 1 E2E CONFORMANCE TEST PASSED\n";
        return 0;
    }
    std::cerr << g_failures << " Stage 1 E2E check(s) FAILED\n";
    return 1;
}
