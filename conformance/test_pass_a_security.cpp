// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

/*
 * Pass A Security & Loader Hardening Regression Suite:
 *   - .tadyn signature bypasses (SHT_RELA in .ta.hints, sh_addr tampering,
 *     duplicate .ta.* sections, SHT_NOBITS on .ta.*, PT_LOAD page W^X)
 *   - .talib signature bypasses (sh_info/sh_link tampering, SHT_RELA .ta.hints,
 *     duplicate .ta.obj)
 *   - .tatrust monotone role attenuation, scoped revocations (no root/cross-scope
 *     revoke by scoped delegator), multi-grant issuer, issued > expires
 *   - String pool embedded NUL rejection
 *   - .tapkg smuggled trailing tar block, truncated zstd, symlink rejection
 *   - Loader import policies (PUBLISHER_ONLY, EXACT_PAYLOAD_HASH) + 0-sym verify
 *   - CLI hardening (.tasec 0600, verify --trust without --root, link kind-flip
 *     and shell injection symbol rejection)
 */

#include "ta/format_v0.h"
#include "ta_runtime/crypto.h"
#include "ta_runtime/elf_verify.h"
#include "ta_runtime/format.h"
#include "ta_runtime/loader.h"
#include "ta_runtime/obj.h"
#include "ta_runtime/pkg.h"
#include "ta_runtime/trust.h"

#include <elf.h>
#include <sys/stat.h>
#include <zstd.h>

#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {

namespace fs = std::filesystem;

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
    auto _a = (a);                                                                     \
    auto _b = (b);                                                                     \
    if (_a != _b) {                                                                    \
      std::cerr << __FILE__ << ":" << __LINE__ << " CHECK_EQ failed: " #a " (" << _a   \
                << ") != " #b " (" << _b << ")\n";                                     \
      ++g_failures;                                                                    \
    }                                                                                  \
  } while (0)

bool read_file(const fs::path &p, std::vector<uint8_t> &out) {
  std::ifstream ifs(p, std::ios::binary | std::ios::ate);
  if (!ifs) return false;
  auto sz = ifs.tellg();
  if (sz < 0) return false;
  out.resize(static_cast<size_t>(sz));
  ifs.seekg(0, std::ios::beg);
  return sz == 0 || static_cast<bool>(ifs.read(reinterpret_cast<char *>(out.data()), sz));
}

bool write_file(const fs::path &p, const std::vector<uint8_t> &data) {
  std::ofstream ofs(p, std::ios::binary | std::ios::trunc);
  if (!ofs) return false;
  if (!data.empty()) {
    ofs.write(reinterpret_cast<const char *>(data.data()),
              static_cast<std::streamsize>(data.size()));
  }
  return static_cast<bool>(ofs);
}

// Helper: append a raw section header + data (allowing duplicate names / arbitrary flags/types)
std::vector<uint8_t> elf_append_raw_section(const std::vector<uint8_t> &in_elf,
                                            const std::string &sec_name,
                                            Elf64_Word sh_type,
                                            Elf64_Xword sh_flags,
                                            const std::vector<uint8_t> &data) {
  Elf64_Ehdr ehdr{};
  std::memcpy(&ehdr, in_elf.data(), sizeof(ehdr));
  std::vector<Elf64_Shdr> shdrs(ehdr.e_shnum);
  std::memcpy(shdrs.data(), in_elf.data() + ehdr.e_shoff,
              static_cast<size_t>(ehdr.e_shnum) * sizeof(Elf64_Shdr));

  const Elf64_Shdr &old_shstr = shdrs[ehdr.e_shstrndx];
  std::vector<uint8_t> shstr(
      in_elf.begin() + static_cast<std::ptrdiff_t>(old_shstr.sh_offset),
      in_elf.begin() + static_cast<std::ptrdiff_t>(old_shstr.sh_offset + old_shstr.sh_size));
  if (shstr.empty() || shstr.back() != '\0') shstr.push_back('\0');

  std::vector<uint8_t> out = in_elf;
  auto align8 = [&]() {
    while (out.size() % 8 != 0) out.push_back(0);
  };

  align8();
  Elf64_Off data_off = out.size();
  out.insert(out.end(), data.begin(), data.end());

  Elf64_Word name_off = static_cast<Elf64_Word>(shstr.size());
  shstr.insert(shstr.end(), sec_name.begin(), sec_name.end());
  shstr.push_back('\0');

  Elf64_Shdr nsh{};
  nsh.sh_name = name_off;
  nsh.sh_type = sh_type;
  nsh.sh_flags = sh_flags;
  nsh.sh_offset = data_off;
  nsh.sh_size = data.size();
  nsh.sh_addralign = 8;
  shdrs.push_back(nsh);

  align8();
  shdrs[ehdr.e_shstrndx].sh_offset = out.size();
  shdrs[ehdr.e_shstrndx].sh_size = shstr.size();
  out.insert(out.end(), shstr.begin(), shstr.end());

  align8();
  ehdr.e_shoff = out.size();
  ehdr.e_shnum = static_cast<Elf64_Half>(shdrs.size());
  size_t sht_pos = out.size();
  out.resize(sht_pos + shdrs.size() * sizeof(Elf64_Shdr));
  std::memcpy(out.data() + sht_pos, shdrs.data(), shdrs.size() * sizeof(Elf64_Shdr));
  std::memcpy(out.data(), &ehdr, sizeof(ehdr));
  return out;
}

bool elf_find_shdr_idx(const std::vector<uint8_t> &elf, const char *name, uint16_t &out_idx) {
  Elf64_Ehdr ehdr{};
  std::memcpy(&ehdr, elf.data(), sizeof(ehdr));
  Elf64_Shdr shstr{};
  std::memcpy(&shstr, elf.data() + ehdr.e_shoff + static_cast<size_t>(ehdr.e_shstrndx) * sizeof(Elf64_Shdr),
              sizeof(shstr));
  const char *tab = reinterpret_cast<const char *>(elf.data() + shstr.sh_offset);
  for (uint16_t i = 1; i < ehdr.e_shnum; ++i) {
    Elf64_Shdr sh{};
    std::memcpy(&sh, elf.data() + ehdr.e_shoff + static_cast<size_t>(i) * sizeof(Elf64_Shdr), sizeof(sh));
    if (std::strcmp(tab + sh.sh_name, name) == 0) {
      out_idx = i;
      return true;
    }
  }
  return false;
}

void test_trust_hardening() {
  uint8_t root_pk[TA_PUBKEY_SIZE]{}, root_sk[TA_SECKEY_SIZE]{};
  uint8_t del_pk[TA_PUBKEY_SIZE]{}, del_sk[TA_SECKEY_SIZE]{};
  uint8_t pub_pk[TA_PUBKEY_SIZE]{}, pub_sk[TA_SECKEY_SIZE]{};
  uint8_t other_pk[TA_PUBKEY_SIZE]{}, other_sk[TA_SECKEY_SIZE]{};
  CHECK_EQ(ta_ed25519_keypair(root_pk, root_sk), TA_OK);
  CHECK_EQ(ta_ed25519_keypair(del_pk, del_sk), TA_OK);
  CHECK_EQ(ta_ed25519_keypair(pub_pk, pub_sk), TA_OK);
  CHECK_EQ(ta_ed25519_keypair(other_pk, other_sk), TA_OK);

  ta_trust_store_t *store = ta_trust_store_create();
  CHECK_TRUE(store != nullptr);
  CHECK_EQ(ta_trust_store_add_root(store, root_pk), TA_OK);

  // 1. Root grants del two scopes:
  //    - "alpha/" with DELEGATOR | BUILDER_ATTESTATION (NO PUBLISHER!)
  //    - "beta/"  with DELEGATOR | PUBLISHER
  ta_trust_grant_spec_t root_grants[3]{};
  std::memcpy(root_grants[0].subject_pubkey, del_pk, TA_PUBKEY_SIZE);
  root_grants[0].allowed_roles = TA_TRUST_ROLE_DELEGATOR | TA_TRUST_ROLE_BUILDER_ATTESTATION;
  root_grants[0].scope_kind = TA_TRUST_SCOPE_PREFIX;
  root_grants[0].scope = "alpha/";

  std::memcpy(root_grants[1].subject_pubkey, del_pk, TA_PUBKEY_SIZE);
  root_grants[1].allowed_roles = TA_TRUST_ROLE_DELEGATOR | TA_TRUST_ROLE_PUBLISHER;
  root_grants[1].scope_kind = TA_TRUST_SCOPE_PREFIX;
  root_grants[1].scope = "beta/";

  std::memcpy(root_grants[2].subject_pubkey, other_pk, TA_PUBKEY_SIZE);
  root_grants[2].allowed_roles = TA_TRUST_ROLE_PUBLISHER;
  root_grants[2].scope_kind = TA_TRUST_SCOPE_PREFIX;
  root_grants[2].scope = "other/";

  ta_trust_build_input_t in_root{};
  in_root.seq_no = 1;
  in_root.issued_unix = 1000;
  std::memcpy(in_root.issuer_pk, root_pk, TA_PUBKEY_SIZE);
  std::memcpy(in_root.issuer_sk, root_sk, TA_SECKEY_SIZE);
  in_root.grants = root_grants;
  in_root.grant_count = 3;
  ta_buf_t doc_root{};
  CHECK_EQ(ta_build_trust_doc(&in_root, &doc_root), TA_OK);
  CHECK_EQ(ta_trust_store_add_doc(store, doc_root.data, doc_root.len, 1000), TA_OK);

  // 2. Role escalation: del tries to mint PUBLISHER under "alpha/" (only has BUILDER) -> REJECT!
  ta_trust_grant_spec_t g_esc{};
  std::memcpy(g_esc.subject_pubkey, pub_pk, TA_PUBKEY_SIZE);
  g_esc.allowed_roles = TA_TRUST_ROLE_PUBLISHER;
  g_esc.scope_kind = TA_TRUST_SCOPE_EXACT;
  g_esc.scope = "alpha/lib";

  ta_trust_build_input_t in_del{};
  in_del.seq_no = 1;
  in_del.issued_unix = 1000;
  std::memcpy(in_del.issuer_pk, del_pk, TA_PUBKEY_SIZE);
  std::memcpy(in_del.issuer_sk, del_sk, TA_SECKEY_SIZE);
  in_del.grants = &g_esc;
  in_del.grant_count = 1;
  ta_buf_t doc_esc{};
  CHECK_EQ(ta_build_trust_doc(&in_del, &doc_esc), TA_OK);
  CHECK_EQ(ta_trust_store_add_doc(store, doc_esc.data, doc_esc.len, 1000),
           TA_ERR_TRUST_UNAUTHORIZED);

  // 3. Multi-grant issuer: del delegates PUBLISHER under SECOND grant "beta/lib" -> OK!
  ta_trust_grant_spec_t g_beta{};
  std::memcpy(g_beta.subject_pubkey, pub_pk, TA_PUBKEY_SIZE);
  g_beta.allowed_roles = TA_TRUST_ROLE_PUBLISHER;
  g_beta.scope_kind = TA_TRUST_SCOPE_EXACT;
  g_beta.scope = "beta/lib";
  in_del.grants = &g_beta;
  ta_buf_t doc_beta{};
  CHECK_EQ(ta_build_trust_doc(&in_del, &doc_beta), TA_OK);
  CHECK_EQ(ta_trust_store_add_doc(store, doc_beta.data, doc_beta.len, 1000), TA_OK);

  // 4. Scoped delegator tries to revoke root_pk and other_pk -> MUST NOT affect root or "other/"!
  ta_trust_revoke_spec_t bad_revs[2]{};
  bad_revs[0].target_kind = TA_TRUST_REVOKE_KEY_ID;
  ta_ed25519_key_id(root_pk, bad_revs[0].target_hash);
  bad_revs[1].target_kind = TA_TRUST_REVOKE_KEY_ID;
  ta_ed25519_key_id(other_pk, bad_revs[1].target_hash);

  ta_trust_build_input_t in_rev{};
  in_rev.seq_no = 2;
  in_rev.issued_unix = 1100;
  std::memcpy(in_rev.issuer_pk, del_pk, TA_PUBKEY_SIZE);
  std::memcpy(in_rev.issuer_sk, del_sk, TA_SECKEY_SIZE);
  in_rev.revokes = bad_revs;
  in_rev.revoke_count = 2;
  ta_buf_t doc_bad_rev{};
  CHECK_EQ(ta_build_trust_doc(&in_rev, &doc_bad_rev), TA_OK);
  CHECK_EQ(ta_trust_store_add_doc(store, doc_bad_rev.data, doc_bad_rev.len, 1100), TA_OK);

  // Verify other_pk STILL validates "other/svc" and root_pk STILL validates "gamma/app"!
  uint8_t ph[TA_HASH_SIZE]{};
  ta_sha256(reinterpret_cast<const uint8_t *>("test-art"), 8, ph);

  ta_sig_entry_t se_other{};
  se_other.alg = TA_SIG_ALG_ED25519;
  se_other.role = TA_SIG_ROLE_PUBLISHER;
  ta_ed25519_key_id(other_pk, se_other.key_id);
  CHECK_EQ(ta_ed25519_sign_artifact(ph, other_pk, other_sk, TA_SIG_ROLE_PUBLISHER, se_other.signature), TA_OK);
  ta_buf_t sig_other{};
  CHECK_EQ(ta_build_sig_section(ph, &se_other, 1, &sig_other), TA_OK);
  ta_sig_view_t sv_other{};
  CHECK_EQ(ta_parse_sig_section(sig_other.data, sig_other.len, &sv_other), TA_OK);
  CHECK_EQ(ta_trust_store_verify_sig(store, "other/svc", ph, &sv_other, TA_SIG_ROLE_PUBLISHER, 1100), TA_OK);

  ta_sig_entry_t se_root{};
  se_root.alg = TA_SIG_ALG_ED25519;
  se_root.role = TA_SIG_ROLE_PUBLISHER;
  ta_ed25519_key_id(root_pk, se_root.key_id);
  CHECK_EQ(ta_ed25519_sign_artifact(ph, root_pk, root_sk, TA_SIG_ROLE_PUBLISHER, se_root.signature), TA_OK);
  ta_buf_t sig_root{};
  CHECK_EQ(ta_build_sig_section(ph, &se_root, 1, &sig_root), TA_OK);
  ta_sig_view_t sv_root{};
  CHECK_EQ(ta_parse_sig_section(sig_root.data, sig_root.len, &sv_root), TA_OK);
  CHECK_EQ(ta_trust_store_verify_sig(store, "gamma/app", ph, &sv_root, TA_SIG_ROLE_PUBLISHER, 1100), TA_OK);
  // While inside del's own scope ("beta/x"), del's revocation of root_pk DOES apply:
  CHECK_EQ(ta_trust_store_verify_sig(store, "beta/x", ph, &sv_root, TA_SIG_ROLE_PUBLISHER, 1100),
           TA_ERR_TRUST_REVOKED);

  // 5. issued_unix > expires_unix rejected
  ta_trust_build_input_t in_bad_time{};
  in_bad_time.seq_no = 9;
  in_bad_time.issued_unix = 5000;
  in_bad_time.expires_unix = 4000;
  std::memcpy(in_bad_time.issuer_pk, root_pk, TA_PUBKEY_SIZE);
  std::memcpy(in_bad_time.issuer_sk, root_sk, TA_SECKEY_SIZE);
  ta_buf_t doc_bad_time{};
  CHECK_EQ(ta_build_trust_doc(&in_bad_time, &doc_bad_time), TA_OK);
  CHECK_EQ(ta_trust_store_add_doc(store, doc_bad_time.data, doc_bad_time.len, 0), TA_ERR_TRUST_EXPIRED);

  ta_sig_view_free(&sv_other);
  ta_sig_view_free(&sv_root);
  ta_buf_free(&sig_other);
  ta_buf_free(&sig_root);
  ta_buf_free(&doc_root);
  ta_buf_free(&doc_esc);
  ta_buf_free(&doc_beta);
  ta_buf_free(&doc_bad_rev);
  ta_buf_free(&doc_bad_time);
  ta_trust_store_destroy(store);
}

void test_string_pool_embedded_nul() {
  // Valid string pool with 2 strings: "", "a\0b" -> must reject embedded NUL
  // offs: [0, 0, 3], bytes: 'a', '\0', 'b'
  const uint8_t raw[] = {
    0, 0, 0, 0,
    0, 0, 0, 0,
    3, 0, 0, 0,
    'a', 0x00, 'b'
  };
  ta_strpool_view_t pool{};
  CHECK_EQ(ta_strpool_parse(raw, sizeof(raw), 2, &pool), TA_ERR_BAD_UTF8);
}

void test_pkg_hardening(const std::string &ta_cli) {
  const std::string src_ta = "module m;\n";
  ta_pkg_input_file_t f{"src/m.ta", reinterpret_cast<const uint8_t *>(src_ta.data()), src_ta.size()};
  ta_pkg_build_input_t in{};
  in.family = "acme";
  in.name = "pkg";
  in.version_tag = "0.1.0";
  in.files = &f;
  in.file_count = 1;
  ta_buf_t pkg{};
  CHECK_EQ(ta_pkg_build(&in, &pkg, nullptr), TA_OK);

  // 1. Decompress tar and append a non-zero block AFTER the EOF zero blocks
  unsigned long long dsz = ZSTD_getFrameContentSize(pkg.data, pkg.len);
  CHECK_TRUE(dsz > 0 && dsz < 1024 * 1024);
  std::vector<uint8_t> raw_tar(static_cast<size_t>(dsz));
  CHECK_TRUE(!ZSTD_isError(ZSTD_decompress(raw_tar.data(), raw_tar.size(), pkg.data, pkg.len)));

  std::vector<uint8_t> smuggled = raw_tar;
  smuggled.resize(smuggled.size() + 512, 0);
  smuggled[smuggled.size() - 512] = 'X';
  std::vector<uint8_t> smuggled_zst(ZSTD_compressBound(smuggled.size()));
  size_t csz = ZSTD_compress(smuggled_zst.data(), smuggled_zst.size(),
                             smuggled.data(), smuggled.size(), 3);
  CHECK_TRUE(!ZSTD_isError(csz));
  smuggled_zst.resize(csz);

  ta_pkg_verify_result_t vres{};
  CHECK_EQ(ta_pkg_verify_bytes(smuggled_zst.data(), smuggled_zst.size(), nullptr, &vres),
           TA_ERR_TRAILING_BYTES);

  // 2. Truncated zstd frame -> rejected
  CHECK_TRUE(ta_pkg_verify_bytes(pkg.data, pkg.len / 2, nullptr, &vres) != TA_OK);
  ta_buf_free(&pkg);

  // 3. ta pkg-pack rejects symlink in staging directory
  fs::path tmp = fs::temp_directory_path() / "tantalum_pass_a_pkg_sym";
  fs::remove_all(tmp);
  fs::create_directories(tmp / "stage" / "src");
  write_file(tmp / "real.ta", {'m', 'o', 'd', '\n'});
  fs::create_symlink(tmp / "real.ta", tmp / "stage" / "src" / "link.ta");
  std::string cmd = "\"" + ta_cli + "\" pkg-pack --family acme --name sym --version 0.1.0"
                    " --dir \"" + (tmp / "stage").string() + "\""
                    " --out \"" + (tmp / "out.tapkg").string() + "\"";
  CHECK_TRUE(std::system(cmd.c_str()) != 0);
  fs::remove_all(tmp);
}

void test_tadyn_talib_and_cli_hardening(const std::string &ta_cli,
                                        const std::string &sample_so,
                                        const std::string &fix_o) {
  fs::path tmp = fs::temp_directory_path() / "tantalum_pass_a_elf";
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  std::string pub_path = (tmp / "k.takey").string();
  std::string sec_path = (tmp / "k.tasec").string();
  CHECK_EQ(std::system(("\"" + ta_cli + "\" keygen --pub \"" + pub_path + "\" --sec \"" + sec_path + "\"").c_str()), 0);

  // Verify .tasec has strict 0600 permissions
  struct stat st_sec{};
  CHECK_EQ(::stat(sec_path.c_str(), &st_sec), 0);
  CHECK_EQ(st_sec.st_mode & 0777, 0600u);

  std::vector<uint8_t> pk_bytes;
  uint8_t pk[TA_PUBKEY_SIZE]{};
  CHECK_TRUE(read_file(pub_path, pk_bytes));
  CHECK_EQ(ta_decode_pubkey_file(pk_bytes.data(), pk_bytes.size(), pk), TA_OK);

  // Pack a signed .tadyn
  std::string tadyn_path = (tmp / "sample.tadyn").string();
  std::string cmd_pack = "\"" + ta_cli + "\" pack --in \"" + sample_so + "\" --out \"" + tadyn_path +
                         "\" --id org.tantalum.sec --embed-export --fn sample_inc_and_get --sec \"" + sec_path + "\"";
  CHECK_EQ(std::system(cmd_pack.c_str()), 0);

  std::vector<uint8_t> tadyn;
  CHECK_TRUE(read_file(tadyn_path, tadyn));

  ta_elf_verify_opts_t vopts{};
  vopts.required_pubkey = pk;
  vopts.required_role = TA_SIG_ROLE_PUBLISHER;
  ta_elf_verify_result_t vres{};
  CHECK_EQ(ta_verify_tadyn_bytes(tadyn.data(), tadyn.size(), &vopts, &vres), TA_OK);
  ta_elf_verify_result_free(&vres);

  // 1. SHT_RELA | SHF_ALLOC named ".ta.hints" -> REJECTED!
  {
    std::vector<uint8_t> bad = elf_append_raw_section(tadyn, ".ta.hints", SHT_RELA, SHF_ALLOC, std::vector<uint8_t>(24, 0));
    CHECK_EQ(ta_verify_tadyn_bytes(bad.data(), bad.size(), &vopts, &vres), TA_ERR_ELF_FORMAT);
  }

  // 2. Duplicate ".ta.manifest" -> REJECTED!
  {
    std::vector<uint8_t> bad = elf_append_raw_section(tadyn, TA_SEC_MANIFEST, SHT_PROGBITS, 0, std::vector<uint8_t>(16, 0));
    CHECK_EQ(ta_verify_tadyn_bytes(bad.data(), bad.size(), &vopts, &vres), TA_ERR_ELF_FORMAT);
  }

  // 3. SHT_NOBITS on ".ta.imports" -> REJECTED!
  {
    std::vector<uint8_t> bad = elf_append_raw_section(tadyn, TA_SEC_IMPORTS, SHT_NOBITS, 0, {});
    CHECK_EQ(ta_verify_tadyn_bytes(bad.data(), bad.size(), &vopts, &vres), TA_ERR_ELF_FORMAT);
  }

  // 4. Tampering sh_addr on ".ta.manifest" invalidates Ed25519 signature!
  {
    std::vector<uint8_t> bad = tadyn;
    uint16_t midx = 0;
    CHECK_TRUE(elf_find_shdr_idx(bad, TA_SEC_MANIFEST, midx));
    Elf64_Ehdr ehdr{};
    std::memcpy(&ehdr, bad.data(), sizeof(ehdr));
    Elf64_Shdr sh{};
    size_t sh_off = static_cast<size_t>(ehdr.e_shoff) + static_cast<size_t>(midx) * sizeof(Elf64_Shdr);
    std::memcpy(&sh, bad.data() + sh_off, sizeof(sh));
    sh.sh_addr = 0x1234000;
    std::memcpy(bad.data() + sh_off, &sh, sizeof(sh));
    CHECK_EQ(ta_verify_tadyn_bytes(bad.data(), bad.size(), &vopts, &vres), TA_ERR_SIG_INVALID);
  }

  // 5. PT_LOAD page-sharing W^X conflict -> REJECTED!
  {
    std::vector<uint8_t> bad = tadyn;
    Elf64_Ehdr ehdr{};
    std::memcpy(&ehdr, bad.data(), sizeof(ehdr));
    int rx_idx = -1, rw_idx = -1;
    for (uint16_t i = 0; i < ehdr.e_phnum; ++i) {
      Elf64_Phdr ph{};
      std::memcpy(&ph, bad.data() + ehdr.e_phoff + static_cast<size_t>(i) * sizeof(Elf64_Phdr), sizeof(ph));
      if (ph.p_type == PT_LOAD && (ph.p_flags & PF_X)) rx_idx = i;
      if (ph.p_type == PT_LOAD && (ph.p_flags & PF_W)) rw_idx = i;
    }
    if (rx_idx >= 0 && rw_idx >= 0) {
      Elf64_Phdr ph_rx{}, ph_rw{};
      std::memcpy(&ph_rx, bad.data() + ehdr.e_phoff + static_cast<size_t>(rx_idx) * sizeof(Elf64_Phdr), sizeof(ph_rx));
      std::memcpy(&ph_rw, bad.data() + ehdr.e_phoff + static_cast<size_t>(rw_idx) * sizeof(Elf64_Phdr), sizeof(ph_rw));
      // Place RW segment on the SAME 4KiB page as RX (non-overlapping bytes, same page!)
      uint64_t rx_end = ph_rx.p_vaddr + ph_rx.p_memsz;
      if ((rx_end & 0xFFFu) < 0xF00u) {
        ph_rw.p_vaddr = rx_end + 8u;
        ph_rw.p_memsz = ph_rw.p_filesz = 8u;
        std::memcpy(bad.data() + ehdr.e_phoff + static_cast<size_t>(rw_idx) * sizeof(Elf64_Phdr), &ph_rw, sizeof(ph_rw));
        CHECK_EQ(ta_verify_tadyn_bytes(bad.data(), bad.size(), nullptr, &vres), TA_ERR_ELF_WX_SEGMENT);
      }
    }
  }

  // 6. .talib sh_info tampering invalidates Ed25519 signature, duplicate .ta.obj & SHT_RELA .ta.hints rejected
  std::string taobj_path = (tmp / "c.taobj").string();
  std::string talib_path = (tmp / "c.talib").string();
  CHECK_EQ(std::system(("\"" + ta_cli + "\" obj-pack --in \"" + fix_o + "\" --out \"" + taobj_path +
                        "\" --module mod_c").c_str()), 0);
  CHECK_EQ(std::system(("\"" + ta_cli + "\" lib-pack --in \"" + taobj_path + "\" --out \"" + talib_path +
                        "\" --id org.tantalum.libc --sec \"" + sec_path + "\"").c_str()), 0);

  std::vector<uint8_t> talib;
  CHECK_TRUE(read_file(talib_path, talib));
  ta_obj_verify_result_t ores{};
  CHECK_EQ(ta_verify_obj_bytes(talib.data(), talib.size(), &vopts, &ores), TA_OK);
  ta_obj_verify_result_free(&ores);

  {
    std::vector<uint8_t> bad = talib;
    uint16_t tidx = 0;
    CHECK_TRUE(elf_find_shdr_idx(bad, ".text", tidx));
    Elf64_Ehdr ehdr{};
    std::memcpy(&ehdr, bad.data(), sizeof(ehdr));
    Elf64_Shdr sh{};
    size_t sh_off = static_cast<size_t>(ehdr.e_shoff) + static_cast<size_t>(tidx) * sizeof(Elf64_Shdr);
    std::memcpy(&sh, bad.data() + sh_off, sizeof(sh));
    sh.sh_info = 99;
    std::memcpy(bad.data() + sh_off, &sh, sizeof(sh));
    CHECK_EQ(ta_verify_obj_bytes(bad.data(), bad.size(), &vopts, &ores), TA_ERR_SIG_INVALID);
  }
  {
    std::vector<uint8_t> bad = elf_append_raw_section(talib, ".ta.hints", SHT_RELA, 0, std::vector<uint8_t>(24, 0));
    CHECK_EQ(ta_verify_obj_bytes(bad.data(), bad.size(), &vopts, &ores), TA_ERR_ELF_FORMAT);
  }
  {
    std::vector<uint8_t> bad = elf_append_raw_section(talib, TA_SEC_OBJ, SHT_PROGBITS, 0, std::vector<uint8_t>(16, 0));
    CHECK_EQ(ta_verify_obj_bytes(bad.data(), bad.size(), &vopts, &ores), TA_ERR_ELF_FORMAT);
  }

  // 7. ta verify --trust without --root MUST fail!
  {
    std::string trust_path = (tmp / "t.tatrust").string();
    CHECK_EQ(std::system(("\"" + ta_cli + "\" trust-grant --issuer-sec \"" + sec_path +
                          "\" --out \"" + trust_path + "\"").c_str()), 0);
    CHECK_TRUE(std::system(("\"" + ta_cli + "\" verify \"" + tadyn_path +
                            "\" --trust \"" + trust_path + "\"").c_str()) != 0);
  }

  // 8. ta link kind-flip bypass (.talib file whose internal kind is TAOBJ) MUST fail!
  {
    fs::path fake_talib = tmp / "fake.talib";
    fs::copy_file(taobj_path, fake_talib, fs::copy_options::overwrite_existing);
    std::string out_dyn = (tmp / "fail.tadyn").string();
    CHECK_TRUE(std::system(("\"" + ta_cli + "\" link --in \"" + fake_talib.string() +
                            "\" --out \"" + out_dyn + "\" --id org.tantalum.fail --root \"" + pub_path + "\"").c_str()) != 0);
  }

  // 9. ta link shell-injection symbol in .taobj MUST fail cleanly WITHOUT creating pwned marker!
  {
    fs::path pwn_marker = tmp / "pwned_marker";
    fs::remove(pwn_marker);
    std::string inj_sym = "bad\";touch " + pwn_marker.string() + ";#";
    std::string bad_obj = (tmp / "inj.taobj").string();
    std::string zero_hex(64, '0');
    // Build a .taobj with malicious local_sym directly via ta_build_obj_meta + raw append
    std::vector<uint8_t> raw_o;
    CHECK_TRUE(read_file(fix_o, raw_o));
    ta_obj_import_req_spec_t ireq{};
    ireq.alias = "svc";
    ireq.block = "v1";
    ireq.fn_idx = 0;
    ireq.fn_name = "f";
    ireq.local_sym = inj_sym.c_str();
    ta_obj_meta_build_input_t min{};
    min.kind = TA_OBJ_KIND_TAOBJ;
    min.target_triplet = TA_TRIPLET_LINUX_X86_64_V1;
    min.compiler_id = "test";
    min.module_or_lib_id = "inj_mod";
    min.import_reqs = &ireq;
    min.import_req_count = 1;
    ta_buf_t mbuf{};
    CHECK_EQ(ta_build_obj_meta(&min, &mbuf), TA_OK);
    std::vector<uint8_t> inj_bytes = elf_append_raw_section(
        raw_o, TA_SEC_OBJ, SHT_PROGBITS, 0, {mbuf.data, mbuf.data + mbuf.len});
    ta_buf_free(&mbuf);
    CHECK_TRUE(write_file(bad_obj, inj_bytes));

    std::string out_dyn = (tmp / "inj.tadyn").string();
    std::string cmd_inj = "\"" + ta_cli + "\" link --in \"" + bad_obj +
                          "\" --out \"" + out_dyn + "\" --id org.tantalum.inj"
                          " --provider p:" + zero_hex + ":0:foo --bind inj_mod:svc=p";
    CHECK_TRUE(std::system(cmd_inj.c_str()) != 0);
    CHECK_TRUE(!fs::exists(pwn_marker));
  }

  fs::remove_all(tmp);
}

void test_loader_import_policies(const std::string &ta_cli, const std::string &sample_so) {
  fs::path tmp = fs::temp_directory_path() / "tantalum_pass_a_pol";
  fs::remove_all(tmp);
  fs::create_directories(tmp);

  std::string tadyn_path = (tmp / "base.tadyn").string();
  CHECK_EQ(std::system(("\"" + ta_cli + "\" pack --in \"" + sample_so + "\" --out \"" + tadyn_path +
                        "\" --id org.tantalum.pol --embed-export --fn sample_inc_and_get").c_str()), 0);
  std::vector<uint8_t> base_bytes;
  CHECK_TRUE(read_file(tadyn_path, base_bytes));

  uint8_t api_hash[TA_HASH_SIZE]{};
  uint8_t exact_hash[TA_HASH_SIZE]{};
  uint8_t wrong_hash[TA_HASH_SIZE]{};
  std::memset(api_hash, 0x11, TA_HASH_SIZE);
  std::memset(exact_hash, 0x22, TA_HASH_SIZE);
  std::memset(wrong_hash, 0x33, TA_HASH_SIZE);

  // Test A: TA_POLICY_PUBLISHER_ONLY with 0 symbols (verifies both policy enforcement and 0-sym check!)
  {
    ta_import_lib_spec_t lspec{};
    lspec.alias = "svc";
    lspec.block = "v1";
    std::memcpy(lspec.expected_api_hash, api_hash, TA_HASH_SIZE);
    lspec.policy_kind = TA_POLICY_PUBLISHER_ONLY;
    lspec.required_lib_id = "org.trusted.svc";
    lspec.syms = nullptr;
    lspec.sym_count = 0;

    ta_buf_t ibuf{};
    CHECK_EQ(ta_build_imports(&lspec, 1, &ibuf), TA_OK);
    std::vector<uint8_t> mod_dyn = elf_append_raw_section(
        base_bytes, TA_SEC_IMPORTS, SHT_PROGBITS, 0, {ibuf.data, ibuf.data + ibuf.len});
    ta_buf_free(&ibuf);

    ta_lib_handle_t *h = nullptr;
    // Unverified provider -> TA_ERR_TRUST_UNAUTHORIZED
    ta_import_provider_t p_unver{"svc", "v1", api_hash, nullptr, 0, "org.trusted.svc", nullptr, 0};
    ta_lib_read_opts_t ropts{};
    ropts.providers = &p_unver;
    ropts.provider_count = 1;
    CHECK_EQ(ta_lib_read(mod_dyn.data(), mod_dyn.size(), &ropts, &h, nullptr), TA_ERR_TRUST_UNAUTHORIZED);

    // Wrong library_id -> TA_ERR_TRUST_UNAUTHORIZED
    ta_import_provider_t p_wrongid{"svc", "v1", api_hash, nullptr, 0, "org.evil.svc", nullptr, 1};
    ropts.providers = &p_wrongid;
    CHECK_EQ(ta_lib_read(mod_dyn.data(), mod_dyn.size(), &ropts, &h, nullptr), TA_ERR_TRUST_UNAUTHORIZED);

    // Verified + matching library_id -> TA_OK!
    ta_import_provider_t p_ok{"svc", "v1", api_hash, nullptr, 0, "org.trusted.svc", nullptr, 1};
    ropts.providers = &p_ok;
    CHECK_EQ(ta_lib_read(mod_dyn.data(), mod_dyn.size(), &ropts, &h, nullptr), TA_OK);
    CHECK_EQ(ta_lib_close(h, nullptr), TA_OK);
  }

  // Test B: TA_POLICY_EXACT_PAYLOAD_HASH with 0 symbols
  {
    ta_import_lib_spec_t lspec{};
    lspec.alias = "svc";
    lspec.block = "v1";
    std::memcpy(lspec.expected_api_hash, api_hash, TA_HASH_SIZE);
    lspec.policy_kind = TA_POLICY_EXACT_PAYLOAD_HASH;
    lspec.exact_hashes = exact_hash;
    lspec.exact_hash_count = 1;
    lspec.syms = nullptr;
    lspec.sym_count = 0;

    ta_buf_t ibuf{};
    CHECK_EQ(ta_build_imports(&lspec, 1, &ibuf), TA_OK);
    std::vector<uint8_t> mod_dyn = elf_append_raw_section(
        base_bytes, TA_SEC_IMPORTS, SHT_PROGBITS, 0, {ibuf.data, ibuf.data + ibuf.len});
    ta_buf_free(&ibuf);

    ta_lib_handle_t *h = nullptr;
    ta_import_provider_t p_bad{"svc", "v1", api_hash, nullptr, 0, nullptr, wrong_hash, 0};
    ta_lib_read_opts_t ropts{};
    ropts.providers = &p_bad;
    ropts.provider_count = 1;
    CHECK_EQ(ta_lib_read(mod_dyn.data(), mod_dyn.size(), &ropts, &h, nullptr), TA_ERR_HASH_MISMATCH);

    ta_import_provider_t p_ok{"svc", "v1", api_hash, nullptr, 0, nullptr, exact_hash, 0};
    ropts.providers = &p_ok;
    CHECK_EQ(ta_lib_read(mod_dyn.data(), mod_dyn.size(), &ropts, &h, nullptr), TA_OK);
    CHECK_EQ(ta_lib_close(h, nullptr), TA_OK);
  }

  fs::remove_all(tmp);
}

} // namespace

int main(int argc, char **argv) {
  if (argc < 4) {
    std::cerr << "usage: test_pass_a_security <ta> <sample_lib.so> <link_fix_c.o>\n";
    return 2;
  }
  if (ta_crypto_init() != TA_OK) {
    std::cerr << "ta_crypto_init failed\n";
    return 2;
  }

  test_trust_hardening();
  test_string_pool_embedded_nul();
  test_pkg_hardening(argv[1]);
  test_tadyn_talib_and_cli_hardening(argv[1], argv[2], argv[3]);
  test_loader_import_policies(argv[1], argv[2]);

  if (g_failures == 0) {
    std::cout << "PASS A SECURITY & LOADER HARDENING TESTS PASSED\n";
    return 0;
  }
  std::cerr << g_failures << " Pass A security check(s) FAILED\n";
  return 1;
}
