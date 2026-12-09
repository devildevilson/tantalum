/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Stage 2A conformance test suite:
 *   - .tatrust ("TATR") offline trust store: root -> delegator -> publisher chain,
 *     narrowing scope enforcement, scope escalation rejection, expiry, key & payload revocation
 *   - .tapkg canonical tar + zstd package: deterministic build, streaming verify,
 *     cfg/package.tavl + 3-letter dirs, .tasec & traversal rejection, payload tamper rejection
 *   - CLI e2e: ta keygen -> ta trust-grant -> ta pack -> ta pkg-pack -> ta inspect -> ta verify --root --trust
 *   - Loader integration: ta_lib_open verifying .tadyn via offline ta_trust_store_t
 */

#include "ta/format_v0.h"
#include "ta_runtime/crypto.h"
#include "ta_runtime/elf_verify.h"
#include "ta_runtime/error_registry.h"
#include "ta_runtime/format.h"
#include "ta_runtime/loader.h"
#include "ta_runtime/pkg.h"
#include "ta_runtime/trust.h"

#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <zstd.h>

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

bool read_file(const std::string &path, std::vector<uint8_t> &out) {
    std::ifstream ifs(path, std::ios::binary | std::ios::ate);
    if (!ifs) return false;
    auto sz = ifs.tellg();
    if (sz < 0) return false;
    out.resize(static_cast<size_t>(sz));
    ifs.seekg(0, std::ios::beg);
    return sz == 0 || static_cast<bool>(ifs.read(reinterpret_cast<char *>(out.data()), sz));
}

bool write_text(const std::filesystem::path &p, const std::string &txt) {
    std::filesystem::create_directories(p.parent_path());
    std::ofstream ofs(p, std::ios::binary | std::ios::trunc);
    if (!ofs) return false;
    ofs.write(txt.data(), static_cast<std::streamsize>(txt.size()));
    return static_cast<bool>(ofs);
}

void test_trust_delegation_narrowing_and_revocation() {
    uint8_t root_pk[TA_PUBKEY_SIZE]{}, root_sk[TA_SECKEY_SIZE]{};
    uint8_t org_pk[TA_PUBKEY_SIZE]{},  org_sk[TA_SECKEY_SIZE]{};
    uint8_t pub_pk[TA_PUBKEY_SIZE]{},  pub_sk[TA_SECKEY_SIZE]{};
    CHECK_EQ(ta_ed25519_keypair(root_pk, root_sk), TA_OK);
    CHECK_EQ(ta_ed25519_keypair(org_pk, org_sk), TA_OK);
    CHECK_EQ(ta_ed25519_keypair(pub_pk, pub_sk), TA_OK);

    /* 1. Root delegates PREFIX "tantalum/" with DELEGATOR | PUBLISHER to org */
    ta_trust_grant_spec_t g_org{};
    std::memcpy(g_org.subject_pubkey, org_pk, TA_PUBKEY_SIZE);
    g_org.allowed_roles = TA_TRUST_ROLE_DELEGATOR | TA_TRUST_ROLE_PUBLISHER;
    g_org.scope_kind = TA_TRUST_SCOPE_PREFIX;
    g_org.scope = "tantalum/";
    g_org.not_after_unix = 2000;

    ta_trust_build_input_t in_root{};
    in_root.seq_no = 1;
    in_root.issued_unix = 1000;
    in_root.expires_unix = 3000;
    std::memcpy(in_root.issuer_pk, root_pk, TA_PUBKEY_SIZE);
    std::memcpy(in_root.issuer_sk, root_sk, TA_SECKEY_SIZE);
    in_root.grants = &g_org;
    in_root.grant_count = 1;

    ta_buf_t doc_org{};
    CHECK_EQ(ta_build_trust_doc(&in_root, &doc_org), TA_OK);

    /* 2. Org narrows scope to EXACT "tantalum/sample" with PUBLISHER for pub */
    ta_trust_grant_spec_t g_pub{};
    std::memcpy(g_pub.subject_pubkey, pub_pk, TA_PUBKEY_SIZE);
    g_pub.allowed_roles = TA_TRUST_ROLE_PUBLISHER;
    g_pub.scope_kind = TA_TRUST_SCOPE_EXACT;
    g_pub.scope = "tantalum/sample";
    g_pub.not_after_unix = 2500; /* clamped by parent 2000! */

    ta_trust_build_input_t in_org{};
    in_org.seq_no = 1;
    in_org.issued_unix = 1000;
    in_org.expires_unix = 2500;
    std::memcpy(in_org.issuer_pk, org_pk, TA_PUBKEY_SIZE);
    std::memcpy(in_org.issuer_sk, org_sk, TA_SECKEY_SIZE);
    in_org.grants = &g_pub;
    in_org.grant_count = 1;

    ta_buf_t doc_pub{};
    CHECK_EQ(ta_build_trust_doc(&in_org, &doc_pub), TA_OK);

    /* 3. Scope escalation attempt by org ("other/" or "*") must be rejected */
    ta_trust_grant_spec_t g_bad{};
    std::memcpy(g_bad.subject_pubkey, pub_pk, TA_PUBKEY_SIZE);
    g_bad.allowed_roles = TA_TRUST_ROLE_PUBLISHER;
    g_bad.scope_kind = TA_TRUST_SCOPE_PREFIX;
    g_bad.scope = "other/";
    in_org.grants = &g_bad;
    ta_buf_t doc_escalate{};
    CHECK_EQ(ta_build_trust_doc(&in_org, &doc_escalate), TA_OK);

    ta_trust_store_t *store = ta_trust_store_create();
    CHECK_TRUE(store != nullptr);
    CHECK_EQ(ta_trust_store_add_root(store, root_pk), TA_OK);
    CHECK_EQ(ta_trust_store_add_doc(store, doc_org.data, doc_org.len, 1500), TA_OK);
    CHECK_EQ(ta_trust_store_add_doc(store, doc_escalate.data, doc_escalate.len, 1500),
             TA_ERR_TRUST_UNAUTHORIZED);
    CHECK_EQ(ta_trust_store_add_doc(store, doc_pub.data, doc_pub.len, 1500), TA_OK);

    /* Create a signed sample hash by publisher */
    uint8_t dummy_hash[TA_HASH_SIZE]{};
    ta_sha256(reinterpret_cast<const uint8_t *>("payload"), 7, dummy_hash);
    ta_sig_entry_t se{};
    se.alg = TA_SIG_ALG_ED25519;
    se.role = TA_SIG_ROLE_PUBLISHER;
    ta_ed25519_key_id(pub_pk, se.key_id);
    CHECK_EQ(ta_ed25519_sign_artifact(dummy_hash, pub_pk, pub_sk, TA_SIG_ROLE_PUBLISHER, se.signature),
             TA_OK);
    ta_buf_t sig_buf{};
    CHECK_EQ(ta_build_sig_section(dummy_hash, &se, 1, &sig_buf), TA_OK);
    ta_sig_view_t sview{};
    CHECK_EQ(ta_parse_sig_section(sig_buf.data, sig_buf.len, &sview), TA_OK);

    /* Valid within scope & time */
    CHECK_EQ(ta_trust_store_verify_sig(store, "tantalum/sample", dummy_hash, &sview,
                                       TA_SIG_ROLE_PUBLISHER, 1500), TA_OK);
    /* Out of scope -> UNAUTHORIZED */
    CHECK_EQ(ta_trust_store_verify_sig(store, "tantalum/other", dummy_hash, &sview,
                                       TA_SIG_ROLE_PUBLISHER, 1500), TA_ERR_TRUST_UNAUTHORIZED);
    /* Past clamped parent expiry (2000) -> EXPIRED */
    CHECK_EQ(ta_trust_store_verify_sig(store, "tantalum/sample", dummy_hash, &sview,
                                       TA_SIG_ROLE_PUBLISHER, 2100), TA_ERR_TRUST_EXPIRED);

    /* 4. Revoke payload_hash -> immediately rejected with TA_ERR_TRUST_REVOKED */
    ta_trust_revoke_spec_t rev_p{};
    rev_p.target_kind = TA_TRUST_REVOKE_PAYLOAD_HASH;
    std::memcpy(rev_p.target_hash, dummy_hash, TA_HASH_SIZE);
    rev_p.reason = "cve-test";

    ta_trust_build_input_t in_rev{};
    in_rev.seq_no = 2;
    in_rev.issued_unix = 1600;
    std::memcpy(in_rev.issuer_pk, root_pk, TA_PUBKEY_SIZE);
    std::memcpy(in_rev.issuer_sk, root_sk, TA_SECKEY_SIZE);
    in_rev.revokes = &rev_p;
    in_rev.revoke_count = 1;
    ta_buf_t doc_rev_p{};
    CHECK_EQ(ta_build_trust_doc(&in_rev, &doc_rev_p), TA_OK);
    CHECK_EQ(ta_trust_store_add_doc(store, doc_rev_p.data, doc_rev_p.len, 1600), TA_OK);
    CHECK_EQ(ta_trust_store_verify_sig(store, "tantalum/sample", dummy_hash, &sview,
                                       TA_SIG_ROLE_PUBLISHER, 1600), TA_ERR_TRUST_REVOKED);

    /* 5. Revoke publisher key_id -> rejects ANY other hash signed by pub */
    uint8_t other_hash[TA_HASH_SIZE]{};
    ta_sha256(reinterpret_cast<const uint8_t *>("payload2"), 8, other_hash);
    ta_sig_entry_t se2 = se;
    CHECK_EQ(ta_ed25519_sign_artifact(other_hash, pub_pk, pub_sk, TA_SIG_ROLE_PUBLISHER, se2.signature),
             TA_OK);
    ta_buf_t sig_buf2{};
    CHECK_EQ(ta_build_sig_section(other_hash, &se2, 1, &sig_buf2), TA_OK);
    ta_sig_view_t sview2{};
    CHECK_EQ(ta_parse_sig_section(sig_buf2.data, sig_buf2.len, &sview2), TA_OK);
    CHECK_EQ(ta_trust_store_verify_sig(store, "tantalum/sample", other_hash, &sview2,
                                       TA_SIG_ROLE_PUBLISHER, 1600), TA_OK);

    ta_trust_revoke_spec_t rev_k{};
    rev_k.target_kind = TA_TRUST_REVOKE_KEY_ID;
    ta_ed25519_key_id(pub_pk, rev_k.target_hash);
    in_rev.seq_no = 3;
    in_rev.revokes = &rev_k;
    ta_buf_t doc_rev_k{};
    CHECK_EQ(ta_build_trust_doc(&in_rev, &doc_rev_k), TA_OK);
    CHECK_EQ(ta_trust_store_add_doc(store, doc_rev_k.data, doc_rev_k.len, 1600), TA_OK);
    CHECK_EQ(ta_trust_store_verify_sig(store, "tantalum/sample", other_hash, &sview2,
                                       TA_SIG_ROLE_PUBLISHER, 1600), TA_ERR_TRUST_REVOKED);

    ta_sig_view_free(&sview);
    ta_sig_view_free(&sview2);
    ta_buf_free(&sig_buf);
    ta_buf_free(&sig_buf2);
    ta_buf_free(&doc_org);
    ta_buf_free(&doc_pub);
    ta_buf_free(&doc_escalate);
    ta_buf_free(&doc_rev_p);
    ta_buf_free(&doc_rev_k);
    ta_trust_store_destroy(store);
}

void test_pkg_canonical_and_negative_cases() {
    const std::string tavl_cfg = "package = \"tantalum/sample\"\nversion = \"0.1.0\"\n";
    const std::string src_ta = "module sample;\nexport v1 abi(std) {}\n";

    ta_pkg_input_file_t files_a[2] = {
        {"src/lib.ta", reinterpret_cast<const uint8_t *>(src_ta.data()), src_ta.size()},
        {"cfg/package.tavl", reinterpret_cast<const uint8_t *>(tavl_cfg.data()), tavl_cfg.size()},
    };
    ta_pkg_input_file_t files_b[2] = {files_a[1], files_a[0]};

    ta_pkg_build_input_t in_a{};
    in_a.family = "tantalum";
    in_a.name = "sample";
    in_a.version_tag = "0.1.0";
    in_a.files = files_a;
    in_a.file_count = 2;

    ta_pkg_build_input_t in_b = in_a;
    in_b.files = files_b;

    ta_buf_t pkg_a{}, pkg_b{};
    uint8_t rev_a[TA_HASH_SIZE]{}, rev_b[TA_HASH_SIZE]{};
    CHECK_EQ(ta_pkg_build(&in_a, &pkg_a, rev_a), TA_OK);
    CHECK_EQ(ta_pkg_build(&in_b, &pkg_b, rev_b), TA_OK);

    /* Canonical tar+zstd build must be byte-identical regardless of input file order */
    CHECK_EQ(pkg_a.len, pkg_b.len);
    CHECK_TRUE(std::memcmp(pkg_a.data, pkg_b.data, pkg_a.len) == 0);
    CHECK_TRUE(std::memcmp(rev_a, rev_b, TA_HASH_SIZE) == 0);

    ta_pkg_verify_result_t vres{};
    CHECK_EQ(ta_pkg_verify_bytes(pkg_a.data, pkg_a.len, nullptr, &vres), TA_OK);
    CHECK_EQ(vres.manifest.header.file_count, 2u);
    CHECK_TRUE(std::memcmp(vres.revision_hash, rev_a, TA_HASH_SIZE) == 0);
    ta_pkg_verify_result_free(&vres);

    /* Forbidden files: .tasec, traversal .., unknown directory */
    ta_pkg_input_file_t bad_sec{"key/leak.tasec", reinterpret_cast<const uint8_t *>("x"), 1};
    ta_pkg_build_input_t in_bad = in_a;
    in_bad.files = &bad_sec;
    in_bad.file_count = 1;
    ta_buf_t tmp{};
    CHECK_EQ(ta_pkg_build(&in_bad, &tmp, nullptr), TA_ERR_PKG_FORBIDDEN_FILE);

    ta_pkg_input_file_t bad_trav{"src/../escape.ta", reinterpret_cast<const uint8_t *>("x"), 1};
    in_bad.files = &bad_trav;
    CHECK_EQ(ta_pkg_build(&in_bad, &tmp, nullptr), TA_ERR_PKG_FORBIDDEN_FILE);

    ta_pkg_input_file_t bad_dir{"random/file.txt", reinterpret_cast<const uint8_t *>("x"), 1};
    in_bad.files = &bad_dir;
    CHECK_EQ(ta_pkg_build(&in_bad, &tmp, nullptr), TA_ERR_PKG_FORBIDDEN_FILE);

    /* Tamper 1 byte inside decompressed tar payload -> must fail with TA_ERR_HASH_MISMATCH */
    unsigned long long decomp_sz = ZSTD_getFrameContentSize(pkg_a.data, pkg_a.len);
    CHECK_TRUE(decomp_sz > 0 && decomp_sz < 1024 * 1024);
    std::vector<uint8_t> raw_tar(static_cast<size_t>(decomp_sz));
    size_t dret = ZSTD_decompress(raw_tar.data(), raw_tar.size(), pkg_a.data, pkg_a.len);
    CHECK_TRUE(!ZSTD_isError(dret));
    /* Flip a byte inside "module sample;" */
    bool flipped = false;
    for (size_t i = 0; i + 6 < raw_tar.size(); ++i) {
        if (std::memcmp(raw_tar.data() + i, "module", 6) == 0) {
            raw_tar[i] = 'M';
            flipped = true;
            break;
        }
    }
    CHECK_TRUE(flipped);
    std::vector<uint8_t> tampered_zst(ZSTD_compressBound(raw_tar.size()));
    size_t cret = ZSTD_compress(tampered_zst.data(), tampered_zst.size(),
                                raw_tar.data(), raw_tar.size(), 3);
    CHECK_TRUE(!ZSTD_isError(cret));
    tampered_zst.resize(cret);

    CHECK_EQ(ta_pkg_verify_bytes(tampered_zst.data(), tampered_zst.size(), nullptr, &vres),
             TA_ERR_HASH_MISMATCH);

    ta_buf_free(&pkg_a);
    ta_buf_free(&pkg_b);
}

void test_cli_trust_pkg_and_loader_e2e(const std::string &ta_cli, const std::string &sample_so) {
    namespace fs = std::filesystem;
    fs::path tmp_dir = fs::temp_directory_path() / "tantalum_stage2a_e2e";
    fs::remove_all(tmp_dir);
    fs::create_directories(tmp_dir);

    std::string root_pub = (tmp_dir / "root.takey").string();
    std::string root_sec = (tmp_dir / "root.tasec").string();
    std::string pub_pub  = (tmp_dir / "pub.takey").string();
    std::string pub_sec  = (tmp_dir / "pub.tasec").string();
    std::string trust_doc = (tmp_dir / "org.tatrust").string();

    /* 1. Generate root & publisher keys */
    CHECK_EQ(std::system(("\"" + ta_cli + "\" keygen --pub \"" + root_pub + "\" --sec \"" + root_sec + "\"").c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" keygen --pub \"" + pub_pub + "\" --sec \"" + pub_sec + "\"").c_str()), 0);

    /* 2. Root grants publisher scope for both library_id ("org.tantalum.") and package ("tantalum/") */
    std::string cmd_grant =
        "\"" + ta_cli + "\" trust-grant"
        " --issuer-sec \"" + root_sec + "\""
        " --grant \"" + pub_pub + ":prefix:org.tantalum.:publisher\""
        " --grant \"" + pub_pub + ":prefix:tantalum/:publisher\""
        " --out \"" + trust_doc + "\"";
    CHECK_EQ(std::system(cmd_grant.c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" inspect \"" + trust_doc + "\"").c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" verify \"" + trust_doc + "\" --root \"" + root_pub + "\"").c_str()), 0);

    /* 3. Stage a full development package with 3-letter dirs + TAVL config + packed .tadyn */
    fs::path stage = tmp_dir / "stage";
    fs::create_directories(stage / "cfg");
    fs::create_directories(stage / "src");
    fs::create_directories(stage / "exp" / "linux-x86_64-v1");
    fs::create_directories(stage / "doc");
    fs::create_directories(stage / "lib" / "linux-x86_64-v1");
    fs::create_directories(stage / "key");

    std::string tadyn_path = (stage / "lib" / "linux-x86_64-v1" / "sample.tadyn").string();
    std::string taexp_path = (stage / "exp" / "linux-x86_64-v1" / "v1.taexp").string();

    std::string cmd_pack =
        "\"" + ta_cli + "\" pack"
        " --in \"" + sample_so + "\""
        " --out \"" + tadyn_path + "\""
        " --id org.tantalum.sample"
        " --version 0.1.0"
        " --embed-export"
        " --external-export \"" + taexp_path + "\""
        " --fn sample_inc_and_get"
        " --init sample_init"
        " --fini sample_fini"
        " --sec \"" + pub_sec + "\"";
    CHECK_EQ(std::system(cmd_pack.c_str()), 0);

    CHECK_TRUE(write_text(stage / "cfg" / "package.tavl",
                          "# TAVL development package config\nfamily = \"tantalum\"\nname = \"sample\"\n"));
    CHECK_TRUE(write_text(stage / "src" / "sample.ta", "module sample;\n"));
    CHECK_TRUE(write_text(stage / "doc" / "v1.tah", "// Generated API view\nexport v1 abi(std) {}\n"));
    fs::copy_file(pub_pub, stage / "key" / "publisher.takey");
    fs::copy_file(trust_doc, stage / "key" / "org.tatrust");

    /* 4. Pack signed .tapkg using standard file naming convention */
    std::string pkg_path = (tmp_dir / "tantalum--sample@0.1.0.tapkg").string();
    std::string cmd_pkg =
        "\"" + ta_cli + "\" pkg-pack"
        " --family tantalum --name sample --version 0.1.0"
        " --dir \"" + stage.string() + "\""
        " --out \"" + pkg_path + "\""
        " --sec \"" + pub_sec + "\"";
    CHECK_EQ(std::system(cmd_pkg.c_str()), 0);

    /* 5. Verify both .tadyn and .tapkg through CLI using ONLY root.takey + org.tatrust! */
    CHECK_EQ(std::system(("\"" + ta_cli + "\" inspect \"" + pkg_path + "\"").c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" verify \"" + pkg_path + "\" --root \"" + root_pub + "\" --trust \"" + trust_doc + "\"").c_str()), 0);
    CHECK_EQ(std::system(("\"" + ta_cli + "\" verify \"" + tadyn_path + "\" --root \"" + root_pub + "\" --trust \"" + trust_doc + "\"").c_str()), 0);

    /* 6. Load .tadyn directly via ta_lib_open authorized ONLY by offline trust_store (root -> trust_doc) */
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
    CHECK_EQ(ta_lib_open(tadyn_path.c_str(), &ropts, &h, &init_err), TA_OK);
    CHECK_EQ(init_err, 0u);

    using inc_fn_t = uint64_t (*)();
    auto fn = reinterpret_cast<inc_fn_t>(ta_lib_get_fn_by_name(h, "v1", "sample_inc_and_get"));
    CHECK_TRUE(fn != nullptr);
    CHECK_EQ(fn(), 101u);

    uint32_t fini_err = 0;
    CHECK_EQ(ta_lib_close(h, &fini_err), TA_OK);
    CHECK_EQ(fini_err, 0u);

    ta_trust_store_destroy(store);
    fs::remove_all(tmp_dir);
}

} // namespace

int main(int argc, char **argv) {
    if (argc < 3) {
        std::cerr << "usage: test_stage2_trust_pkg <path/to/ta> <path/to/sample_lib.so>\n";
        return 2;
    }
    if (ta_crypto_init() != TA_OK) {
        std::cerr << "ta_crypto_init failed\n";
        return 2;
    }

    test_trust_delegation_narrowing_and_revocation();
    test_pkg_canonical_and_negative_cases();
    test_cli_trust_pkg_and_loader_e2e(argv[1], argv[2]);

    if (g_failures == 0) {
        std::cout << "STAGE 2A (TRUST + PKG) CONFORMANCE TEST PASSED\n";
        return 0;
    }
    std::cerr << g_failures << " Stage 2A check(s) FAILED\n";
    return 1;
}
