/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 */

#include "ta/format_v0.h"
#include "ta_runtime/crypto.h"
#include "ta_runtime/elf_verify.h"
#include "ta_runtime/format.h"

#include <elf.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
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

/* Minimal synthetic ELF64 ET_DYN builder for conformance tests */
struct SyntheticSection {
    std::string name;
    Elf64_Word  type = SHT_PROGBITS;
    Elf64_Xword flags = SHF_ALLOC;
    std::vector<uint8_t> data;
    bool in_load_rx = false;
};

struct SyntheticElfOpts {
    bool make_wx_segment = false;
    bool make_oob_segment = false;
    bool include_bindings = true;
    std::vector<SyntheticSection> extra_sections;
};

std::vector<uint8_t> make_empty_bindings() {
    std::vector<uint8_t> b(TA_WIRE_BINDING_HEADER_SIZE, 0);
    std::memcpy(b.data(), TA_MAGIC_BINDINGS, 4);
    b[4] = TA_FORMAT_VERSION_V1;
    return b;
}

std::vector<uint8_t> build_synthetic_tadyn(const std::vector<uint8_t> &manifest,
                                           const std::vector<uint8_t> &embedded_taex,
                                           const SyntheticElfOpts &opts) {
    std::vector<SyntheticSection> secs;

    /* 1: .text (RX) */
    SyntheticSection text;
    text.name = ".text";
    text.type = SHT_PROGBITS;
    text.flags = SHF_ALLOC | SHF_EXECINSTR;
    text.data = {0xC3, 0x90, 0x90, 0x90}; /* ret; nop; nop; nop */
    text.in_load_rx = true;
    secs.push_back(text);

    /* 2: .ta.manifest (RO) */
    SyntheticSection s_man;
    s_man.name = TA_SEC_MANIFEST;
    s_man.type = SHT_PROGBITS;
    s_man.flags = SHF_ALLOC;
    s_man.data = manifest;
    secs.push_back(s_man);

    /* 3: .ta.bindings (RO) */
    if (opts.include_bindings) {
        SyntheticSection s_bind;
        s_bind.name = TA_SEC_BINDINGS;
        s_bind.type = SHT_PROGBITS;
        s_bind.flags = SHF_ALLOC;
        s_bind.data = make_empty_bindings();
        secs.push_back(s_bind);
    }

    /* 4: .ta.export.v1 (RO) */
    if (!embedded_taex.empty()) {
        SyntheticSection s_exp;
        s_exp.name = ".ta.export.v1";
        s_exp.type = SHT_PROGBITS;
        s_exp.flags = SHF_ALLOC;
        s_exp.data = embedded_taex;
        secs.push_back(s_exp);
    }

    for (const auto &es : opts.extra_sections) {
        secs.push_back(es);
    }

    /* Build .shstrtab */
    std::vector<uint8_t> shstrtab;
    shstrtab.push_back('\0');
    std::vector<Elf64_Word> name_offs;
    for (const auto &s : secs) {
        name_offs.push_back(static_cast<Elf64_Word>(shstrtab.size()));
        shstrtab.insert(shstrtab.end(), s.name.begin(), s.name.end());
        shstrtab.push_back('\0');
    }
    Elf64_Word shstrtab_name_off = static_cast<Elf64_Word>(shstrtab.size());
    const std::string shstr_name = ".shstrtab";
    shstrtab.insert(shstrtab.end(), shstr_name.begin(), shstr_name.end());
    shstrtab.push_back('\0');

    /* Layout:
     * [0] Elf64_Ehdr
     * [Ehdr] 2 x Elf64_Phdr (PT_LOAD RX for .text, PT_LOAD RO for .ta.manifest)
     * [payloads of all sections]
     * [.shstrtab]
     * [Section Header Table]
     */
    const uint16_t phnum = 2;
    const uint16_t shnum = static_cast<uint16_t>(1 + secs.size() + 1); /* NULL + secs + .shstrtab */
    const uint16_t shstrndx = static_cast<uint16_t>(shnum - 1);

    std::vector<uint8_t> img(sizeof(Elf64_Ehdr) + phnum * sizeof(Elf64_Phdr), 0);

    std::vector<Elf64_Off> sec_offs(secs.size(), 0);
    for (size_t i = 0; i < secs.size(); ++i) {
        while (img.size() % 8 != 0) img.push_back(0);
        sec_offs[i] = img.size();
        img.insert(img.end(), secs[i].data.begin(), secs[i].data.end());
    }

    while (img.size() % 8 != 0) img.push_back(0);
    Elf64_Off shstr_off = img.size();
    img.insert(img.end(), shstrtab.begin(), shstrtab.end());

    while (img.size() % 8 != 0) img.push_back(0);
    Elf64_Off shoff = img.size();

    /* Reserve section headers */
    img.resize(img.size() + shnum * sizeof(Elf64_Shdr), 0);

    /* Fill ELF header */
    Elf64_Ehdr ehdr{};
    std::memcpy(ehdr.e_ident, ELFMAG, SELFMAG);
    ehdr.e_ident[EI_CLASS] = ELFCLASS64;
    ehdr.e_ident[EI_DATA] = ELFDATA2LSB;
    ehdr.e_ident[EI_VERSION] = EV_CURRENT;
    ehdr.e_type = ET_DYN;
    ehdr.e_machine = EM_X86_64;
    ehdr.e_version = EV_CURRENT;
    ehdr.e_phoff = sizeof(Elf64_Ehdr);
    ehdr.e_shoff = shoff;
    ehdr.e_ehsize = sizeof(Elf64_Ehdr);
    ehdr.e_phentsize = sizeof(Elf64_Phdr);
    ehdr.e_phnum = phnum;
    ehdr.e_shentsize = sizeof(Elf64_Shdr);
    ehdr.e_shnum = shnum;
    ehdr.e_shstrndx = shstrndx;
    std::memcpy(img.data(), &ehdr, sizeof(ehdr));

    /* Fill Program Headers */
    Elf64_Phdr ph0{};
    ph0.p_type = PT_LOAD;
    ph0.p_flags = opts.make_wx_segment ? (PF_R | PF_W | PF_X) : (PF_R | PF_X);
    ph0.p_offset = sec_offs[0];
    ph0.p_vaddr = 0x1000;
    ph0.p_paddr = 0x1000;
    ph0.p_filesz = opts.make_oob_segment ? (img.size() + 4096) : secs[0].data.size();
    ph0.p_memsz = ph0.p_filesz;
    ph0.p_align = 0x1000;

    Elf64_Phdr ph1{};
    ph1.p_type = PT_LOAD;
    ph1.p_flags = PF_R;
    ph1.p_offset = sec_offs[1];
    ph1.p_vaddr = 0x2000;
    ph1.p_paddr = 0x2000;
    ph1.p_filesz = secs[1].data.size();
    ph1.p_memsz = secs[1].data.size();
    ph1.p_align = 0x1000;

    std::memcpy(img.data() + sizeof(Elf64_Ehdr), &ph0, sizeof(ph0));
    std::memcpy(img.data() + sizeof(Elf64_Ehdr) + sizeof(Elf64_Phdr), &ph1, sizeof(ph1));

    /* Fill Section Headers */
    for (size_t i = 0; i < secs.size(); ++i) {
        Elf64_Shdr sh{};
        sh.sh_name = name_offs[i];
        sh.sh_type = secs[i].type;
        sh.sh_flags = secs[i].flags;
        sh.sh_offset = sec_offs[i];
        sh.sh_size = secs[i].data.size();
        sh.sh_addralign = 8;
        std::memcpy(img.data() + shoff + (i + 1) * sizeof(Elf64_Shdr), &sh, sizeof(sh));
    }

    Elf64_Shdr sh_str{};
    sh_str.sh_name = shstrtab_name_off;
    sh_str.sh_type = SHT_STRTAB;
    sh_str.sh_offset = shstr_off;
    sh_str.sh_size = shstrtab.size();
    sh_str.sh_addralign = 1;
    std::memcpy(img.data() + shoff + shstrndx * sizeof(Elf64_Shdr), &sh_str, sizeof(sh_str));

    return img;
}

void test_taex_canonical_roundtrip() {
    ta_fn_param_spec_t p_add[2] = {
        {TA_TYPE_I32, TA_PASS_VALUE},
        {TA_TYPE_I32, TA_PASS_VALUE},
    };
    ta_fn_spec_t fns_a[2] = {
        {"zeta", nullptr, TA_FN_FLAG_PURE, TA_TYPE_I32, p_add, 2},
        {"alpha", nullptr, 0, TA_TYPE_ERROR, nullptr, 0},
    };
    ta_fn_spec_t fns_b[2] = {fns_a[1], fns_a[0]};

    const char *errs_a[2] = {"parse::eof", "alloc::oom"};
    const char *errs_b[2] = {"alloc::oom", "parse::eof"};

    ta_export_build_input_t in_a{
        TA_TRIPLET_LINUX_X86_64_V1, TA_ABI_PROFILE_STD, TA_CC_SYSV_AMD64,
        nullptr, 0, fns_a, 2, errs_a, 2, nullptr, 0
    };
    ta_export_build_input_t in_b{
        TA_TRIPLET_LINUX_X86_64_V1, TA_ABI_PROFILE_STD, TA_CC_SYSV_AMD64,
        nullptr, 0, fns_b, 2, errs_b, 2, nullptr, 0
    };

    ta_buf_t buf_a{}, buf_b{};
    uint8_t hash_a[TA_HASH_SIZE]{}, hash_b[TA_HASH_SIZE]{};
    CHECK_EQ(ta_build_export_block(&in_a, &buf_a, hash_a), TA_OK);
    CHECK_EQ(ta_build_export_block(&in_b, &buf_b, hash_b), TA_OK);

    /* Canonical encoding must be byte-identical regardless of input order */
    CHECK_EQ(buf_a.len, buf_b.len);
    CHECK_TRUE(std::memcmp(buf_a.data, buf_b.data, buf_a.len) == 0);
    CHECK_TRUE(std::memcmp(hash_a, hash_b, TA_HASH_SIZE) == 0);

    ta_export_view_t view{};
    CHECK_EQ(ta_parse_export_block(buf_a.data, buf_a.len, &view), TA_OK);
    CHECK_EQ(view.header.format_version, TA_EXPORT_FORMAT_VERSION);
    CHECK_EQ(view.header.fn_count, 2u);
    CHECK_EQ(view.header.pub_error_count, 2u);
    CHECK_TRUE(std::memcmp(view.exec_api_hash, hash_a, TA_HASH_SIZE) == 0);

    ta_str_slice_t s0{}, s1{};
    CHECK_TRUE(ta_strpool_get(&view.strings, view.fns[0].name_str, &s0));
    CHECK_TRUE(ta_strpool_get(&view.strings, view.fns[1].name_str, &s1));
    CHECK_TRUE(std::string_view(s0.ptr, s0.len) == "alpha");
    CHECK_TRUE(std::string_view(s1.ptr, s1.len) == "zeta");

    ta_export_view_free(&view);
    buf_a.data[4] = TA_FORMAT_VERSION_V1;
    CHECK_EQ(ta_parse_export_block(buf_a.data, buf_a.len, &view), TA_ERR_UNSUPPORTED_VERSION);
    ta_buf_free(&buf_a);
    ta_buf_free(&buf_b);
}

void test_taex_negative_cases() {
    /* 0. Custom user-defined triplet / profile / cc (no central ID registry!) */
    {
        ta_export_build_input_t custom_in{
            "abracadabra777", "gpu.std140", "my_fastcc",
            nullptr, 0, nullptr, 0, nullptr, 0, nullptr, 0
        };
        ta_buf_t cbuf{};
        CHECK_EQ(ta_build_export_block(&custom_in, &cbuf, nullptr), TA_OK);
        ta_export_view_t cv{};
        CHECK_EQ(ta_parse_export_block(cbuf.data, cbuf.len, &cv), TA_OK);
        CHECK_TRUE(std::string(cv.header.target_triplet) == "abracadabra777");
        CHECK_TRUE(std::string(cv.header.abi_profile) == "gpu.std140");
        CHECK_TRUE(std::string(cv.header.target_cc) == "my_fastcc");
        ta_export_view_free(&cv);
        ta_buf_free(&cbuf);
    }

    ta_export_build_input_t in{
        TA_TRIPLET_LINUX_X86_64_V1, TA_ABI_PROFILE_STD, TA_CC_SYSV_AMD64,
        nullptr, 0, nullptr, 0, nullptr, 0, nullptr, 0
    };
    ta_buf_t buf{};
    CHECK_EQ(ta_build_export_block(&in, &buf, nullptr), TA_OK);

    /* 1. Reject abi("native") */
    std::vector<uint8_t> bad_abi(buf.data, buf.data + buf.len);
    std::memset(bad_abi.data() + 40, 0, TA_ABI_PROFILE_SIZE);
    std::memcpy(bad_abi.data() + 40, "native", 6);
    ta_export_view_t v{};
    CHECK_EQ(ta_parse_export_block(bad_abi.data(), bad_abi.size(), &v), TA_ERR_BAD_ABI_PROFILE);

    /* 2. Reject non-zero reserved field */
    std::vector<uint8_t> bad_res(buf.data, buf.data + buf.len);
    bad_res[6] = 1;
    CHECK_EQ(ta_parse_export_block(bad_res.data(), bad_res.size(), &v), TA_ERR_NONZERO_RESERVED);

    /* 3. Reject non-zero garbage after '\0' inside target_triplet[32] */
    std::vector<uint8_t> bad_pad(buf.data, buf.data + buf.len);
    bad_pad[8 + TA_TRIPLET_SIZE - 1] = 'X';
    CHECK_EQ(ta_parse_export_block(bad_pad.data(), bad_pad.size(), &v), TA_ERR_NONZERO_RESERVED);

    /* 4. Reject trailing garbage bytes */
    std::vector<uint8_t> bad_trail(buf.data, buf.data + buf.len);
    bad_trail.push_back(0x00);
    CHECK_EQ(ta_parse_export_block(bad_trail.data(), bad_trail.size(), &v), TA_ERR_TRAILING_BYTES);

    ta_buf_free(&buf);
}

void test_tadyn_verify_payload_hash_and_ed25519() {
    ta_fn_spec_t fn{"hello", nullptr, TA_FN_FLAG_PURE, TA_TYPE_U32, nullptr, 0};
    ta_export_build_input_t ein{
        TA_TRIPLET_LINUX_X86_64_V1, TA_ABI_PROFILE_STD, TA_CC_SYSV_AMD64,
        nullptr, 0, &fn, 1, nullptr, 0, nullptr, 0
    };
    ta_buf_t taex{};
    uint8_t api_hash[TA_HASH_SIZE]{};
    CHECK_EQ(ta_build_export_block(&ein, &taex, api_hash), TA_OK);

    ta_manifest_export_spec_t exp_spec{};
    exp_spec.name = "v1";
    exp_spec.section_name = ".ta.export.v1";
    exp_spec.abi_profile = TA_ABI_PROFILE_STD;
    exp_spec.is_embedded = 1;
    exp_spec.has_compile_layer = 0;
    std::memcpy(exp_spec.exec_api_hash, api_hash, TA_HASH_SIZE);

    ta_manifest_build_input_t min{};
    min.flags = 0;
    min.target_triplet = TA_TRIPLET_LINUX_X86_64_V1;
    min.cpu_features = nullptr;
    min.library_id = "org.tantalum.testlib";
    min.version_tag = "0.1.0";
    min.exports = &exp_spec;
    min.export_count = 1;

    ta_buf_t manifest{};
    CHECK_EQ(ta_build_manifest(&min, &manifest), TA_OK);

    std::vector<uint8_t> man_vec(manifest.data, manifest.data + manifest.len);
    std::vector<uint8_t> exp_vec(taex.data, taex.data + taex.len);

    /* Base unsigned artifact */
    SyntheticElfOpts opts1;
    auto img1 = build_synthetic_tadyn(man_vec, exp_vec, opts1);

    ta_elf_verify_result_t res1{};
    CHECK_EQ(ta_verify_tadyn_bytes(img1.data(), img1.size(), nullptr, &res1), TA_OK);
    CHECK_EQ(res1.pt_load_count, 2u);
    CHECK_TRUE(!res1.has_sig);

    /* Adding .ta.doc and .ta.sig MUST NOT change payload_hash! */
    uint8_t pk[TA_PUBKEY_SIZE]{}, sk[TA_SECKEY_SIZE]{};
    CHECK_EQ(ta_ed25519_keypair(pk, sk), TA_OK);

    ta_sig_entry_t sig_entry{};
    sig_entry.alg = TA_SIG_ALG_ED25519;
    sig_entry.role = TA_SIG_ROLE_PUBLISHER;
    ta_ed25519_key_id(pk, sig_entry.key_id);
    sig_entry.timestamp_unix = 1796750000ULL;
    CHECK_EQ(ta_ed25519_sign_artifact(res1.payload_hash, pk, sk,
                                      TA_SIG_ROLE_PUBLISHER, sig_entry.signature),
             TA_OK);

    ta_buf_t sig_sec{};
    CHECK_EQ(ta_build_sig_section(res1.payload_hash, &sig_entry, 1, &sig_sec), TA_OK);

    SyntheticElfOpts opts2;
    SyntheticSection doc_sec;
    doc_sec.name = TA_SEC_DOC;
    doc_sec.type = SHT_PROGBITS;
    doc_sec.flags = 0; /* non-alloc */
    const std::string doc_txt = "Human-readable header doc";
    doc_sec.data.assign(doc_txt.begin(), doc_txt.end());
    opts2.extra_sections.push_back(doc_sec);

    SyntheticSection s_sig;
    s_sig.name = TA_SEC_SIG;
    s_sig.type = SHT_PROGBITS;
    s_sig.flags = 0;
    s_sig.data.assign(sig_sec.data, sig_sec.data + sig_sec.len);
    opts2.extra_sections.push_back(s_sig);

    auto img2 = build_synthetic_tadyn(man_vec, exp_vec, opts2);

    ta_elf_verify_opts_t vopts{};
    vopts.required_pubkey = pk;
    vopts.required_role = TA_SIG_ROLE_PUBLISHER;

    ta_elf_verify_result_t res2{};
    CHECK_EQ(ta_verify_tadyn_bytes(img2.data(), img2.size(), &vopts, &res2), TA_OK);
    CHECK_TRUE(res2.has_sig);
    CHECK_TRUE(res2.sig_verified);
    CHECK_TRUE(std::memcmp(res1.payload_hash, res2.payload_hash, TA_HASH_SIZE) == 0);

    /* Wrong pubkey must be rejected */
    uint8_t other_pk[TA_PUBKEY_SIZE]{}, other_sk[TA_SECKEY_SIZE]{};
    CHECK_EQ(ta_ed25519_keypair(other_pk, other_sk), TA_OK);
    vopts.required_pubkey = other_pk;
    ta_elf_verify_result_t res_bad{};
    CHECK_EQ(ta_verify_tadyn_bytes(img2.data(), img2.size(), &vopts, &res_bad), TA_ERR_SIG_NOT_FOUND);

    /* Tampering 1 byte of .text must fail signature check even though SigHeader still has old hash */
    auto img_tampered = img2;
    Elf64_Phdr ph0{};
    std::memcpy(&ph0, img_tampered.data() + sizeof(Elf64_Ehdr), sizeof(ph0));
    img_tampered[ph0.p_offset] ^= 0xFFu;
    vopts.required_pubkey = pk;
    CHECK_EQ(ta_verify_tadyn_bytes(img_tampered.data(), img_tampered.size(), &vopts, &res_bad),
             TA_ERR_SIG_INVALID);

    /* Tampering embedded export block must trigger TA_ERR_HASH_MISMATCH */
    auto exp_tampered = exp_vec;
    /* Keep valid ASCII/UTF-8 by changing 'o' -> 'p' in "hello" */
    bool changed = false;
    for (auto &b : exp_tampered) {
        if (b == 'o') { b = 'p'; changed = true; break; }
    }
    CHECK_TRUE(changed);
    auto img_bad_exp = build_synthetic_tadyn(man_vec, exp_tampered, opts1);
    CHECK_EQ(ta_verify_tadyn_bytes(img_bad_exp.data(), img_bad_exp.size(), nullptr, &res_bad),
             TA_ERR_HASH_MISMATCH);

    ta_elf_verify_result_free(&res1);
    ta_elf_verify_result_free(&res2);
    ta_buf_free(&sig_sec);
    ta_buf_free(&manifest);
    ta_buf_free(&taex);
}

void test_tadyn_security_rejections() {
    ta_manifest_build_input_t min{};
    min.target_triplet = TA_TRIPLET_LINUX_X86_64_V1;
    min.library_id = "org.tantalum.sec";
    min.version_tag = "0.1.0";

    ta_buf_t manifest{};
    CHECK_EQ(ta_build_manifest(&min, &manifest), TA_OK);
    std::vector<uint8_t> man_vec(manifest.data, manifest.data + manifest.len);
    std::vector<uint8_t> empty_exp;
    ta_elf_verify_result_t res{};

    /* 1. W+X PT_LOAD rejected */
    {
        SyntheticElfOpts o;
        o.make_wx_segment = true;
        auto img = build_synthetic_tadyn(man_vec, empty_exp, o);
        CHECK_EQ(ta_verify_tadyn_bytes(img.data(), img.size(), nullptr, &res), TA_ERR_ELF_WX_SEGMENT);
    }

    /* 2. Out-of-bounds PT_LOAD rejected */
    {
        SyntheticElfOpts o;
        o.make_oob_segment = true;
        auto img = build_synthetic_tadyn(man_vec, empty_exp, o);
        CHECK_EQ(ta_verify_tadyn_bytes(img.data(), img.size(), nullptr, &res), TA_ERR_ELF_OVERLAP_OR_OOB);
    }

    /* 3. SHT_INIT_ARRAY rejected */
    {
        SyntheticElfOpts o;
        SyntheticSection init_arr;
        init_arr.name = ".init_array";
        init_arr.type = SHT_INIT_ARRAY;
        init_arr.flags = SHF_ALLOC | SHF_WRITE;
        init_arr.data.resize(8, 0);
        o.extra_sections.push_back(init_arr);
        auto img = build_synthetic_tadyn(man_vec, empty_exp, o);
        CHECK_EQ(ta_verify_tadyn_bytes(img.data(), img.size(), nullptr, &res),
                 TA_ERR_ELF_FORBIDDEN_INIT_FINI);
    }

    /* 4. DT_INIT in SHT_DYNAMIC rejected */
    {
        SyntheticElfOpts o;
        SyntheticSection dyn;
        dyn.name = ".dynamic";
        dyn.type = SHT_DYNAMIC;
        dyn.flags = SHF_ALLOC;
        Elf64_Dyn entries[2]{};
        entries[0].d_tag = DT_INIT;
        entries[0].d_un.d_ptr = 0x1000;
        entries[1].d_tag = DT_NULL;
        dyn.data.resize(sizeof(entries));
        std::memcpy(dyn.data.data(), entries, sizeof(entries));
        o.extra_sections.push_back(dyn);
        auto img = build_synthetic_tadyn(man_vec, empty_exp, o);
        CHECK_EQ(ta_verify_tadyn_bytes(img.data(), img.size(), nullptr, &res),
                 TA_ERR_ELF_FORBIDDEN_INIT_FINI);
    }

    /* 5. STT_GNU_IFUNC symbol rejected */
    {
        SyntheticElfOpts o;
        SyntheticSection symtab;
        symtab.name = ".symtab";
        symtab.type = SHT_SYMTAB;
        symtab.flags = 0;
        Elf64_Sym sym{};
        sym.st_info = ELF64_ST_INFO(STB_GLOBAL, STT_GNU_IFUNC);
        symtab.data.resize(sizeof(sym));
        std::memcpy(symtab.data.data(), &sym, sizeof(sym));
        o.extra_sections.push_back(symtab);
        auto img = build_synthetic_tadyn(man_vec, empty_exp, o);
        CHECK_EQ(ta_verify_tadyn_bytes(img.data(), img.size(), nullptr, &res),
                 TA_ERR_ELF_FORBIDDEN_IFUNC);
    }

    /* 6. R_X86_64_IRELATIVE relocation rejected */
    {
        SyntheticElfOpts o;
        SyntheticSection rela_sec;
        rela_sec.name = ".rela.plt";
        rela_sec.type = SHT_RELA;
        rela_sec.flags = SHF_ALLOC;
        Elf64_Rela rela{};
        rela.r_info = ELF64_R_INFO(0, R_X86_64_IRELATIVE);
        rela_sec.data.resize(sizeof(rela));
        std::memcpy(rela_sec.data.data(), &rela, sizeof(rela));
        o.extra_sections.push_back(rela_sec);
        auto img = build_synthetic_tadyn(man_vec, empty_exp, o);
        CHECK_EQ(ta_verify_tadyn_bytes(img.data(), img.size(), nullptr, &res),
                 TA_ERR_ELF_FORBIDDEN_IFUNC);
    }

    /* 7. Missing .ta.bindings rejected */
    {
        SyntheticElfOpts o;
        o.include_bindings = false;
        auto img = build_synthetic_tadyn(man_vec, empty_exp, o);
        CHECK_EQ(ta_verify_tadyn_bytes(img.data(), img.size(), nullptr, &res),
                 TA_ERR_MISSING_REQUIRED_SECTION);
    }

    ta_buf_free(&manifest);
}

} // namespace

int main() {
    if (ta_crypto_init() != TA_OK) {
        std::cerr << "ta_crypto_init failed\n";
        return 2;
    }

    test_taex_canonical_roundtrip();
    test_taex_negative_cases();
    test_tadyn_verify_payload_hash_and_ed25519();
    test_tadyn_security_rejections();

    if (g_failures == 0) {
        std::cout << "ALL CONFORMANCE TESTS PASSED\n";
        return 0;
    }
    std::cerr << g_failures << " conformance check(s) FAILED\n";
    return 1;
}
