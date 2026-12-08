/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "ta/format_v0.h"
#include "ta_packer.hpp"
#include "ta_runtime/crypto.h"
#include "ta_runtime/elf_verify.h"
#include "ta_runtime/format.h"

#include <algorithm>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <vector>

namespace {

std::string hex_str(const uint8_t *data, size_t len) {
    std::vector<char> tmp(len * 2 + 1, '\0');
    ta_hex_encode(data, len, tmp.data());
    return std::string(tmp.data(), len * 2);
}

const char *abi_profile_name(uint8_t prof) {
    switch (prof) {
        case TA_ABI_NATIVE: return "native";
        case TA_ABI_STD:    return "std";
        case TA_ABI_C:      return "C";
        default:            return "unknown";
    }
}

const char *sig_role_name(uint8_t role) {
    switch (role) {
        case TA_SIG_ROLE_PUBLISHER:           return "publisher";
        case TA_SIG_ROLE_BUILDER_ATTESTATION: return "builder-attestation";
        default:                              return "unknown";
    }
}

std::string_view pool_sv(const ta_strpool_view_t &pool, uint32_t idx) {
    ta_str_slice_t s{};
    if (!ta_strpool_get(&pool, idx, &s)) {
        return "<invalid>";
    }
    return {s.ptr, s.len};
}

bool read_file_bytes(const std::string &path, std::vector<uint8_t> &out) {
    std::ifstream ifs(path, std::ios::binary | std::ios::ate);
    if (!ifs) return false;
    auto sz = ifs.tellg();
    if (sz < 0) return false;
    out.resize(static_cast<size_t>(sz));
    ifs.seekg(0, std::ios::beg);
    if (sz > 0 && !ifs.read(reinterpret_cast<char *>(out.data()), sz)) return false;
    return true;
}

bool write_file_bytes(const std::string &path, const uint8_t *data, size_t len) {
    std::ofstream ofs(path, std::ios::binary | std::ios::trunc);
    if (!ofs) return false;
    if (len > 0) {
        ofs.write(reinterpret_cast<const char *>(data), static_cast<std::streamsize>(len));
    }
    return static_cast<bool>(ofs);
}

bool is_elf_magic(const std::vector<uint8_t> &bytes) {
    return bytes.size() >= 4 &&
           bytes[0] == 0x7Fu && bytes[1] == 'E' && bytes[2] == 'L' && bytes[3] == 'F';
}

bool is_taex_magic(const std::vector<uint8_t> &bytes) {
    return bytes.size() >= 4 && std::memcmp(bytes.data(), TA_MAGIC_EXPORT, 4) == 0;
}

std::vector<std::string> split_char(const std::string &s, char delim) {
    std::vector<std::string> parts;
    std::stringstream ss(s);
    std::string item;
    while (std::getline(ss, item, delim)) {
        parts.push_back(item);
    }
    return parts;
}

void print_usage() {
    std::cout
        << "Tantalum (ta) CLI v0.0.1-dev (GPL-3.0-or-later)\n"
        << "Usage:\n"
        << "  ta keygen  --pub <out.takey> --sec <out.tasec>\n"
        << "  ta pack    --in <in.so> --out <out.tadyn> --id <library_id> [options]\n"
        << "             [--version <tag>] [--export-name <v1>] [--abi std|C]\n"
        << "             [--embed-export] [--external-export <out.taexp>]\n"
        << "             [--fn <sym>]... [--pub-error <path>]...\n"
        << "             [--init <sym>] [--fini <sym>]\n"
        << "             [--import <alias>:<block>:<api_hash_hex>:<fn_idx>:<fn_name>:<slot_idx>]...\n"
        << "             [--error-slot <own|imp|int>:<owner_idx>:<path>:<slot_idx>]...\n"
        << "             [--sec <key.tasec>] [--role publisher|builder]\n"
        << "  ta sign    --in <in.tadyn> --out <out.tadyn> --sec <key.tasec> [--role publisher|builder]\n"
        << "  ta inspect <file.taexp | file.tadyn>\n"
        << "  ta verify  <file.taexp | file.tadyn> [--key <pub.takey> | --pubkey <64-hex>] [--role publisher|builder]\n"
        << "  ta --version | --help\n";
}

int cmd_keygen(int argc, char **argv) {
    std::string pub_path, sec_path;
    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--pub" && i + 1 < argc) pub_path = argv[++i];
        else if (arg == "--sec" && i + 1 < argc) sec_path = argv[++i];
        else {
            std::cerr << "error: unexpected argument: " << arg << "\n";
            return 1;
        }
    }
    if (pub_path.empty() || sec_path.empty()) {
        std::cerr << "error: keygen requires --pub <out.takey> and --sec <out.tasec>\n";
        return 1;
    }

    uint8_t pk[TA_PUBKEY_SIZE]{}, sk[TA_SECKEY_SIZE]{};
    if (ta_ed25519_keypair(pk, sk) != TA_OK) {
        std::cerr << "error: keypair generation failed\n";
        return 1;
    }

    uint8_t pub_wire[TA_WIRE_PUBKEY_FILE_SIZE]{};
    uint8_t sec_wire[TA_WIRE_SECKEY_FILE_SIZE]{};
    ta_encode_pubkey_file(pk, pub_wire);
    ta_encode_seckey_file(pk, sk, sec_wire);

    if (!write_file_bytes(pub_path, pub_wire, sizeof(pub_wire)) ||
        !write_file_bytes(sec_path, sec_wire, sizeof(sec_wire))) {
        std::cerr << "error: failed to write key files\n";
        return 1;
    }
    chmod(sec_path.c_str(), 0600);

    uint8_t key_id[TA_HASH_SIZE]{};
    ta_ed25519_key_id(pk, key_id);
    std::cout << "OK keygen key_id=" << hex_str(key_id, TA_HASH_SIZE)
              << " pubkey=" << hex_str(pk, TA_PUBKEY_SIZE) << "\n";
    return 0;
}

int sign_tadyn_bytes(const std::vector<uint8_t> &in_bytes,
                     const uint8_t pk[TA_PUBKEY_SIZE],
                     const uint8_t sk[TA_SECKEY_SIZE],
                     uint8_t role,
                     std::vector<uint8_t> &out_bytes,
                     uint8_t out_payload_hash[TA_HASH_SIZE]) {
    ta_elf_verify_result_t vres{};
    ta_status_t st = ta_verify_tadyn_bytes(in_bytes.data(), in_bytes.size(), nullptr, &vres);
    if (st != TA_OK) {
        std::cerr << "error: cannot sign invalid .tadyn: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::memcpy(out_payload_hash, vres.payload_hash, TA_HASH_SIZE);

    std::vector<ta_sig_entry_t> entries;
    if (vres.has_sig) {
        entries.assign(vres.sig.entries, vres.sig.entries + vres.sig.header.sig_count);
    }

    ta_sig_entry_t entry{};
    entry.alg = TA_SIG_ALG_ED25519;
    entry.role = role;
    ta_ed25519_key_id(pk, entry.key_id);
    entry.timestamp_unix = static_cast<uint64_t>(std::time(nullptr));
    st = ta_ed25519_sign_artifact(vres.payload_hash, pk, sk, role, entry.signature);
    ta_elf_verify_result_free(&vres);
    if (st != TA_OK) {
        std::cerr << "error: signing failed: " << ta_status_str(st) << "\n";
        return 1;
    }
    entries.push_back(entry);

    ta_buf_t sig_buf{};
    st = ta_build_sig_section(out_payload_hash, entries.data(),
                              static_cast<uint16_t>(entries.size()), &sig_buf);
    if (st != TA_OK) {
        std::cerr << "error: build .ta.sig failed: " << ta_status_str(st) << "\n";
        return 1;
    }

    ta_tools::ElfAddedSection s;
    s.name = TA_SEC_SIG;
    s.sh_type = 1; /* SHT_PROGBITS */
    s.sh_flags = 0; /* non-alloc */
    s.data.assign(sig_buf.data, sig_buf.data + sig_buf.len);
    ta_buf_free(&sig_buf);

    std::string err;
    if (!ta_tools::elf_upsert_sections(in_bytes, {s}, out_bytes, err)) {
        std::cerr << "error: failed to embed .ta.sig: " << err << "\n";
        return 1;
    }
    return 0;
}

int cmd_sign(int argc, char **argv) {
    std::string in_path, out_path, sec_path;
    uint8_t role = TA_SIG_ROLE_PUBLISHER;
    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--in" && i + 1 < argc) in_path = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--sec" && i + 1 < argc) sec_path = argv[++i];
        else if (arg == "--role" && i + 1 < argc) {
            std::string_view r = argv[++i];
            if (r == "publisher") role = TA_SIG_ROLE_PUBLISHER;
            else if (r == "builder") role = TA_SIG_ROLE_BUILDER_ATTESTATION;
            else { std::cerr << "error: invalid --role\n"; return 1; }
        } else {
            std::cerr << "error: unexpected argument: " << arg << "\n";
            return 1;
        }
    }
    if (in_path.empty() || out_path.empty() || sec_path.empty()) {
        std::cerr << "error: sign requires --in, --out, and --sec\n";
        return 1;
    }

    std::vector<uint8_t> in_bytes, sec_bytes;
    if (!read_file_bytes(in_path, in_bytes) || !read_file_bytes(sec_path, sec_bytes)) {
        std::cerr << "error: failed to read input or key file\n";
        return 1;
    }

    uint8_t pk[TA_PUBKEY_SIZE]{}, sk[TA_SECKEY_SIZE]{};
    ta_status_t st = ta_decode_seckey_file(sec_bytes.data(), sec_bytes.size(), pk, sk);
    if (st != TA_OK) {
        std::cerr << "error: invalid .tasec file: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::vector<uint8_t> out_bytes;
    uint8_t phash[TA_HASH_SIZE]{};
    if (sign_tadyn_bytes(in_bytes, pk, sk, role, out_bytes, phash) != 0) {
        return 1;
    }
    if (!write_file_bytes(out_path, out_bytes.data(), out_bytes.size())) {
        std::cerr << "error: failed to write output .tadyn\n";
        return 1;
    }

    std::cout << "OK sign payload_hash=" << hex_str(phash, TA_HASH_SIZE) << "\n";
    return 0;
}

struct ParsedImportArg {
    std::string alias;
    std::string block;
    uint8_t     api_hash[TA_HASH_SIZE]{};
    uint32_t    fn_idx = 0;
    std::string fn_name;
    uint32_t    slot_idx = 0;
};

struct ParsedErrorSlotArg {
    uint8_t     kind = 0;
    uint32_t    owner_idx = 0;
    std::string path;
    uint32_t    slot_idx = 0;
};

int cmd_pack(int argc, char **argv) {
    std::string in_path, out_path, lib_id, ext_exp_path, sec_path;
    std::string version_tag = "0.1.0";
    std::string export_name = "v1";
    std::string init_sym, fini_sym;
    uint8_t abi_profile = TA_ABI_STD;
    uint8_t role = TA_SIG_ROLE_PUBLISHER;
    bool embed_export = false;
    std::vector<std::string> fn_names;
    std::vector<std::string> pub_errors;
    std::vector<ParsedImportArg> import_args;
    std::vector<ParsedErrorSlotArg> err_slot_args;

    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--in" && i + 1 < argc) in_path = argv[++i];
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--id" && i + 1 < argc) lib_id = argv[++i];
        else if (arg == "--version" && i + 1 < argc) version_tag = argv[++i];
        else if (arg == "--export-name" && i + 1 < argc) export_name = argv[++i];
        else if (arg == "--abi" && i + 1 < argc) {
            std::string_view a = argv[++i];
            if (a == "std") abi_profile = TA_ABI_STD;
            else if (a == "C") abi_profile = TA_ABI_C;
            else { std::cerr << "error: --abi must be std or C\n"; return 1; }
        }
        else if (arg == "--embed-export") embed_export = true;
        else if (arg == "--external-export" && i + 1 < argc) ext_exp_path = argv[++i];
        else if (arg == "--fn" && i + 1 < argc) fn_names.emplace_back(argv[++i]);
        else if (arg == "--pub-error" && i + 1 < argc) pub_errors.emplace_back(argv[++i]);
        else if (arg == "--init" && i + 1 < argc) init_sym = argv[++i];
        else if (arg == "--fini" && i + 1 < argc) fini_sym = argv[++i];
        else if (arg == "--sec" && i + 1 < argc) sec_path = argv[++i];
        else if (arg == "--role" && i + 1 < argc) {
            std::string_view r = argv[++i];
            if (r == "publisher") role = TA_SIG_ROLE_PUBLISHER;
            else if (r == "builder") role = TA_SIG_ROLE_BUILDER_ATTESTATION;
            else { std::cerr << "error: invalid --role\n"; return 1; }
        }
        else if (arg == "--import" && i + 1 < argc) {
            auto parts = split_char(argv[++i], ':');
            if (parts.size() != 6) {
                std::cerr << "error: --import format is alias:block:api_hash_hex:fn_idx:fn_name:slot_idx\n";
                return 1;
            }
            ParsedImportArg ia;
            ia.alias = parts[0];
            ia.block = parts[1];
            if (!ta_hex_decode(parts[2].c_str(), ia.api_hash, TA_HASH_SIZE)) {
                std::cerr << "error: invalid 64-hex api_hash in --import\n";
                return 1;
            }
            ia.fn_idx = static_cast<uint32_t>(std::stoul(parts[3]));
            ia.fn_name = parts[4];
            ia.slot_idx = static_cast<uint32_t>(std::stoul(parts[5]));
            import_args.push_back(ia);
        }
        else if (arg == "--error-slot" && i + 1 < argc) {
            /* Format: own|imp|int:owner_idx:path:slot_idx (path may contain "::", so split carefully) */
            std::string spec = argv[++i];
            auto p1 = spec.find(':');
            auto p2 = (p1 != std::string::npos) ? spec.find(':', p1 + 1) : std::string::npos;
            auto p3 = spec.rfind(':');
            if (p1 == std::string::npos || p2 == std::string::npos || p3 <= p2) {
                std::cerr << "error: --error-slot format is own|imp|int:owner_idx:path:slot_idx\n";
                return 1;
            }
            ParsedErrorSlotArg ea;
            std::string kstr = spec.substr(0, p1);
            if (kstr == "own") ea.kind = TA_ERR_OWN_EXPORT;
            else if (kstr == "imp") ea.kind = TA_ERR_IMPORTED_API;
            else if (kstr == "int") ea.kind = TA_ERR_INTERNAL_FILE;
            else { std::cerr << "error: invalid error-slot kind\n"; return 1; }
            ea.owner_idx = static_cast<uint32_t>(std::stoul(spec.substr(p1 + 1, p2 - p1 - 1)));
            ea.path = spec.substr(p2 + 1, p3 - p2 - 1);
            ea.slot_idx = static_cast<uint32_t>(std::stoul(spec.substr(p3 + 1)));
            err_slot_args.push_back(ea);
        }
        else {
            std::cerr << "error: unexpected argument: " << arg << "\n";
            return 1;
        }
    }

    if (in_path.empty() || out_path.empty() || lib_id.empty()) {
        std::cerr << "error: pack requires --in, --out, and --id\n";
        return 1;
    }

    std::vector<uint8_t> in_elf;
    if (!read_file_bytes(in_path, in_elf)) {
        std::cerr << "error: cannot read input ELF: " << in_path << "\n";
        return 1;
    }

    /* Sort function names canonically so fn_idx matches TAEX order */
    std::sort(fn_names.begin(), fn_names.end());

    std::vector<ta_fn_spec_t> fn_specs;
    std::vector<ta_fn_binding_t> fn_binds;
    for (uint32_t i = 0; i < fn_names.size(); ++i) {
        uint64_t rva = 0;
        if (!ta_tools::elf_find_symbol_rva(in_elf, fn_names[i], rva)) {
            std::cerr << "error: exported symbol not found in ELF: " << fn_names[i] << "\n";
            return 1;
        }
        ta_fn_spec_t fs{};
        fs.name = fn_names[i].c_str();
        fs.calling_conv = TA_CC_SYSV_AMD64;
        fs.flags = 0;
        fs.ret_type_id = TA_TYPE_UNIT;
        fn_specs.push_back(fs);

        ta_fn_binding_t fb{};
        fb.export_idx = 0;
        fb.fn_idx = i;
        fb.code_rva = rva;
        fb.unified_rva = 0;
        fn_binds.push_back(fb);
    }

    std::vector<const char *> err_ptrs;
    for (const auto &pe : pub_errors) err_ptrs.push_back(pe.c_str());

    ta_export_build_input_t ein{};
    ein.abi_profile = abi_profile;
    ein.target_platform = TA_PLATFORM_LINUX;
    ein.target_arch = TA_ARCH_X86_64;
    ein.target_abi_ver = TA_ABI_VER_V1;
    ein.target_cc = TA_CC_SYSV_AMD64;
    ein.fns = fn_specs.empty() ? nullptr : fn_specs.data();
    ein.fn_count = static_cast<uint32_t>(fn_specs.size());
    ein.pub_errors = err_ptrs.empty() ? nullptr : err_ptrs.data();
    ein.pub_error_count = static_cast<uint32_t>(err_ptrs.size());

    ta_buf_t taex_buf{};
    uint8_t api_hash[TA_HASH_SIZE]{};
    ta_status_t st = ta_build_export_block(&ein, &taex_buf, api_hash);
    if (st != TA_OK) {
        std::cerr << "error: failed to build TAEX: " << ta_status_str(st) << "\n";
        return 1;
    }

    if (!ext_exp_path.empty()) {
        if (!write_file_bytes(ext_exp_path, taex_buf.data, taex_buf.len)) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: failed to write .taexp: " << ext_exp_path << "\n";
            return 1;
        }
    }

    /* Group imports by alias */
    struct ImpGroup {
        std::string alias;
        std::string block;
        uint8_t     api_hash[TA_HASH_SIZE]{};
        std::vector<ta_import_sym_spec_t> syms;
    };
    std::map<std::string, ImpGroup> imp_groups;
    uint32_t max_imp_slot = 0;
    for (const auto &ia : import_args) {
        auto &g = imp_groups[ia.alias];
        if (g.alias.empty()) {
            g.alias = ia.alias;
            g.block = ia.block;
            std::memcpy(g.api_hash, ia.api_hash, TA_HASH_SIZE);
        }
        ta_import_sym_spec_t ss{};
        ss.fn_idx = ia.fn_idx;
        ss.fn_name = ia.fn_name.c_str();
        ss.slot_idx = ia.slot_idx;
        g.syms.push_back(ss);
        if (ia.slot_idx + 1 > max_imp_slot) max_imp_slot = ia.slot_idx + 1;
    }

    std::vector<ta_import_lib_spec_t> imp_lib_specs;
    for (auto &[k, g] : imp_groups) {
        ta_import_lib_spec_t ls{};
        ls.alias = g.alias.c_str();
        ls.block = g.block.c_str();
        std::memcpy(ls.expected_api_hash, g.api_hash, TA_HASH_SIZE);
        ls.policy_kind = TA_POLICY_ANY_COMPATIBLE;
        ls.syms = g.syms.data();
        ls.sym_count = static_cast<uint32_t>(g.syms.size());
        imp_lib_specs.push_back(ls);
    }

    uint32_t max_err_slot = 0;
    std::vector<ta_error_key_spec_t> err_key_specs;
    for (const auto &ea : err_slot_args) {
        ta_error_key_spec_t ks{};
        ks.kind = ea.kind;
        ks.owner_idx = ea.owner_idx;
        ks.path = ea.path.c_str();
        ks.slot_idx = ea.slot_idx;
        err_key_specs.push_back(ks);
        if (ea.slot_idx + 1 > max_err_slot) max_err_slot = ea.slot_idx + 1;
    }

    uint16_t man_flags = 0;
    uint64_t init_rva = 0, fini_rva = 0;
    if (!init_sym.empty()) {
        if (!ta_tools::elf_find_symbol_rva(in_elf, init_sym, init_rva)) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: init symbol not found: " << init_sym << "\n";
            return 1;
        }
        man_flags |= TA_MANIFEST_FLAG_HAS_INIT;
    }
    if (!fini_sym.empty()) {
        if (!ta_tools::elf_find_symbol_rva(in_elf, fini_sym, fini_rva)) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: fini symbol not found: " << fini_sym << "\n";
            return 1;
        }
        man_flags |= TA_MANIFEST_FLAG_HAS_FINI;
    }

    std::string exp_sec_name = std::string(TA_SEC_EXPORT_PFX) + export_name;
    ta_manifest_export_spec_t mexp{};
    mexp.name = export_name.c_str();
    mexp.section_name = embed_export ? exp_sec_name.c_str() : nullptr;
    mexp.abi_profile = abi_profile;
    mexp.is_embedded = embed_export ? 1 : 0;
    mexp.has_compile_layer = 0;
    std::memcpy(mexp.exec_api_hash, api_hash, TA_HASH_SIZE);

    ta_manifest_build_input_t min{};
    min.flags = man_flags;
    min.target_platform = TA_PLATFORM_LINUX;
    min.target_arch = TA_ARCH_X86_64;
    min.target_abi_ver = TA_ABI_VER_V1;
    min.library_id = lib_id.c_str();
    min.version_tag = version_tag.c_str();
    min.init_rva = init_rva;
    min.fini_rva = fini_rva;
    min.exports = &mexp;
    min.export_count = 1;
    min.import_lib_count = static_cast<uint32_t>(imp_lib_specs.size());
    min.import_slot_count = max_imp_slot;
    min.error_slot_count = max_err_slot;

    ta_buf_t man_buf{}, bind_buf{}, imp_buf{}, err_buf{};
    st = ta_build_manifest(&min, &man_buf);
    if (st == TA_OK) {
        st = ta_build_bindings(fn_binds.empty() ? nullptr : fn_binds.data(),
                               static_cast<uint32_t>(fn_binds.size()),
                               nullptr, 0, &bind_buf);
    }
    if (st == TA_OK && !imp_lib_specs.empty()) {
        st = ta_build_imports(imp_lib_specs.data(),
                              static_cast<uint32_t>(imp_lib_specs.size()), &imp_buf);
    }
    if (st == TA_OK && !err_key_specs.empty()) {
        st = ta_build_errors(err_key_specs.data(),
                             static_cast<uint32_t>(err_key_specs.size()), &err_buf);
    }
    if (st != TA_OK) {
        ta_buf_free(&taex_buf);
        ta_buf_free(&man_buf);
        ta_buf_free(&bind_buf);
        ta_buf_free(&imp_buf);
        ta_buf_free(&err_buf);
        std::cerr << "error: failed to build .ta.* sections: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::vector<ta_tools::ElfAddedSection> added;
    added.push_back({TA_SEC_MANIFEST, 1, 0, {man_buf.data, man_buf.data + man_buf.len}});
    added.push_back({TA_SEC_BINDINGS, 1, 0, {bind_buf.data, bind_buf.data + bind_buf.len}});
    if (embed_export) {
        added.push_back({exp_sec_name, 1, 0, {taex_buf.data, taex_buf.data + taex_buf.len}});
    }
    if (imp_buf.len > 0) {
        added.push_back({TA_SEC_IMPORTS, 1, 0, {imp_buf.data, imp_buf.data + imp_buf.len}});
    }
    if (err_buf.len > 0) {
        added.push_back({TA_SEC_ERRORS, 1, 0, {err_buf.data, err_buf.data + err_buf.len}});
    }

    ta_buf_free(&taex_buf);
    ta_buf_free(&man_buf);
    ta_buf_free(&bind_buf);
    ta_buf_free(&imp_buf);
    ta_buf_free(&err_buf);

    std::vector<uint8_t> packed;
    std::string elf_err;
    if (!ta_tools::elf_upsert_sections(in_elf, added, packed, elf_err)) {
        std::cerr << "error: pack failed: " << elf_err << "\n";
        return 1;
    }

    uint8_t payload_hash[TA_HASH_SIZE]{};
    if (!sec_path.empty()) {
        std::vector<uint8_t> sec_bytes;
        if (!read_file_bytes(sec_path, sec_bytes)) {
            std::cerr << "error: cannot read secret key: " << sec_path << "\n";
            return 1;
        }
        uint8_t pk[TA_PUBKEY_SIZE]{}, sk[TA_SECKEY_SIZE]{};
        st = ta_decode_seckey_file(sec_bytes.data(), sec_bytes.size(), pk, sk);
        if (st != TA_OK) {
            std::cerr << "error: invalid .tasec file: " << ta_status_str(st) << "\n";
            return 1;
        }
        std::vector<uint8_t> signed_bytes;
        if (sign_tadyn_bytes(packed, pk, sk, role, signed_bytes, payload_hash) != 0) {
            return 1;
        }
        packed = std::move(signed_bytes);
    } else {
        ta_elf_verify_result_t vres{};
        st = ta_verify_tadyn_bytes(packed.data(), packed.size(), nullptr, &vres);
        if (st != TA_OK) {
            std::cerr << "error: packed artifact failed self-verification: " << ta_status_str(st) << "\n";
            return 1;
        }
        std::memcpy(payload_hash, vres.payload_hash, TA_HASH_SIZE);
        ta_elf_verify_result_free(&vres);
    }

    if (!write_file_bytes(out_path, packed.data(), packed.size())) {
        std::cerr << "error: cannot write output .tadyn: " << out_path << "\n";
        return 1;
    }

    std::cout << "OK pack api_hash=" << hex_str(api_hash, TA_HASH_SIZE)
              << " payload_hash=" << hex_str(payload_hash, TA_HASH_SIZE)
              << (sec_path.empty() ? " unsigned\n" : " signed\n");
    return 0;
}

int cmd_inspect_taexp(const std::vector<uint8_t> &bytes) {
    ta_export_view_t view{};
    ta_status_t st = ta_parse_export_block(bytes.data(), bytes.size(), &view);
    if (st != TA_OK) {
        std::cerr << "error: invalid TAEX export block: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::cout << "Artifact:     TAEX export block (v" << view.header.format_version << ")\n";
    std::cout << "Target:       linux-x86_64-v1 (sysv_amd64)\n";
    std::cout << "ABI profile:  abi(" << abi_profile_name(view.header.abi_profile) << ")\n";
    std::cout << "API SHA-256:  " << hex_str(view.exec_api_hash, TA_HASH_SIZE) << "\n";
    std::cout << "Counts:       deps=" << view.header.dep_api_count
              << " types=" << view.header.type_count
              << " ifaces=" << view.header.iface_count
              << " fns=" << view.header.fn_count
              << " pub_errors=" << view.header.pub_error_count << "\n";

    if (view.header.fn_count > 0) {
        std::cout << "Functions:\n";
        for (uint32_t i = 0; i < view.header.fn_count; ++i) {
            std::cout << "  [" << i << "] " << pool_sv(view.strings, view.fns[i].name_str)
                      << " (params=" << view.fns[i].param_count
                      << ", ret_tid=" << view.fns[i].ret_type_id << ")\n";
        }
    }
    if (view.header.pub_error_count > 0) {
        std::cout << "Public errors:\n";
        for (uint32_t i = 0; i < view.header.pub_error_count; ++i) {
            std::cout << "  [" << i << "] " << pool_sv(view.strings, view.pub_error_strs[i]) << "\n";
        }
    }

    ta_export_view_free(&view);
    return 0;
}

int cmd_inspect_tadyn(const std::vector<uint8_t> &bytes) {
    ta_elf_verify_result_t res{};
    ta_status_t st = ta_verify_tadyn_bytes(bytes.data(), bytes.size(), nullptr, &res);
    if (st != TA_OK) {
        std::cerr << "error: invalid .tadyn (TAELF) artifact: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::cout << "Artifact:     TAELF .tadyn (manifest v" << res.manifest.header.format_version << ")\n";
    std::cout << "Library ID:   " << pool_sv(res.manifest.strings, res.manifest.header.library_id_str) << "\n";
    std::cout << "Version tag:  " << pool_sv(res.manifest.strings, res.manifest.header.version_tag_str) << "\n";
    std::cout << "Target:       linux-x86_64-v1\n";
    std::cout << "Payload hash: " << hex_str(res.payload_hash, TA_HASH_SIZE) << "\n";
    std::cout << "ELF layout:   PT_LOAD=" << res.pt_load_count
              << " .ta.* sections=" << res.ta_section_count
              << " import_slots=" << res.manifest.header.import_slot_count
              << " error_slots=" << res.manifest.header.error_slot_count << "\n";

    std::cout << "Exports (" << res.manifest.header.export_count << "):\n";
    for (uint32_t i = 0; i < res.manifest.header.export_count; ++i) {
        const auto &e = res.manifest.exports[i];
        std::cout << "  - " << pool_sv(res.manifest.strings, e.name_str)
                  << " abi(" << abi_profile_name(e.abi_profile) << ")"
                  << (e.is_embedded ? " [embedded]" : " [external]")
                  << " api=" << hex_str(e.exec_api_hash, TA_HASH_SIZE) << "\n";
    }

    if (res.has_sig) {
        std::cout << "Signatures (" << res.sig.header.sig_count << "):\n";
        for (uint16_t i = 0; i < res.sig.header.sig_count; ++i) {
            const auto &s = res.sig.entries[i];
            std::cout << "  - role=" << sig_role_name(s.role)
                      << " key_id=" << hex_str(s.key_id, TA_HASH_SIZE)
                      << " ts=" << s.timestamp_unix << "\n";
        }
    } else {
        std::cout << "Signatures:   none (unsigned)\n";
    }

    ta_elf_verify_result_free(&res);
    return 0;
}

} // namespace

int main(int argc, char **argv) {
    if (ta_crypto_init() != TA_OK) {
        std::cerr << "error: failed to initialize crypto backend\n";
        return 2;
    }

    if (argc < 2) {
        print_usage();
        return 1;
    }

    std::string_view cmd = argv[1];
    if (cmd == "--help" || cmd == "-h") {
        print_usage();
        return 0;
    }
    if (cmd == "--version") {
        std::cout << "ta 0.0.1-dev (linux-x86_64-v1)\n";
        return 0;
    }
    if (cmd == "keygen") return cmd_keygen(argc, argv);
    if (cmd == "pack")   return cmd_pack(argc, argv);
    if (cmd == "sign")   return cmd_sign(argc, argv);

    if ((cmd == "inspect" || cmd == "verify") && argc >= 3) {
        std::string path = argv[2];
        std::vector<uint8_t> bytes;
        if (!read_file_bytes(path, bytes)) {
            std::cerr << "error: cannot read file: " << path << "\n";
            return 1;
        }

        if (cmd == "inspect") {
            if (is_taex_magic(bytes)) return cmd_inspect_taexp(bytes);
            if (is_elf_magic(bytes))  return cmd_inspect_tadyn(bytes);
            std::cerr << "error: unrecognized file format (expected TAEX or TAELF .tadyn)\n";
            return 1;
        }

        uint8_t pubkey[TA_PUBKEY_SIZE]{};
        bool has_pubkey = false;
        uint8_t req_role = 0;

        for (int i = 3; i < argc; ++i) {
            std::string_view arg = argv[i];
            if (arg == "--pubkey" && i + 1 < argc) {
                if (!ta_hex_decode(argv[++i], pubkey, TA_PUBKEY_SIZE)) {
                    std::cerr << "error: --pubkey must be 64 hex characters (32 bytes Ed25519)\n";
                    return 1;
                }
                has_pubkey = true;
            } else if (arg == "--key" && i + 1 < argc) {
                std::vector<uint8_t> kbytes;
                if (!read_file_bytes(argv[++i], kbytes)) {
                    std::cerr << "error: cannot read .takey file\n";
                    return 1;
                }
                ta_status_t kst = ta_decode_pubkey_file(kbytes.data(), kbytes.size(), pubkey);
                if (kst != TA_OK) {
                    std::cerr << "error: invalid .takey file: " << ta_status_str(kst) << "\n";
                    return 1;
                }
                has_pubkey = true;
            } else if (arg == "--role" && i + 1 < argc) {
                std::string_view r = argv[++i];
                if (r == "publisher") req_role = TA_SIG_ROLE_PUBLISHER;
                else if (r == "builder") req_role = TA_SIG_ROLE_BUILDER_ATTESTATION;
                else {
                    std::cerr << "error: unknown --role (expected publisher or builder)\n";
                    return 1;
                }
            } else {
                std::cerr << "error: unexpected argument: " << arg << "\n";
                return 1;
            }
        }

        if (is_taex_magic(bytes)) {
            if (has_pubkey) {
                std::cerr << "error: --key/--pubkey applies to .tadyn (TAELF) artifacts, not raw .taexp blocks\n";
                return 1;
            }
            ta_export_view_t view{};
            ta_status_t st = ta_parse_export_block(bytes.data(), bytes.size(), &view);
            if (st != TA_OK) {
                std::cerr << "FAIL: " << ta_status_str(st) << "\n";
                return 1;
            }
            std::cout << "OK taexp api_hash=" << hex_str(view.exec_api_hash, TA_HASH_SIZE) << "\n";
            ta_export_view_free(&view);
            return 0;
        }

        if (is_elf_magic(bytes)) {
            ta_elf_verify_opts_t opts{};
            opts.required_pubkey = has_pubkey ? pubkey : nullptr;
            opts.required_role = req_role;

            ta_elf_verify_result_t res{};
            ta_status_t st = ta_verify_tadyn_bytes(bytes.data(), bytes.size(), &opts, &res);
            if (st != TA_OK) {
                std::cerr << "FAIL: " << ta_status_str(st) << "\n";
                return 1;
            }
            std::cout << "OK tadyn payload_hash=" << hex_str(res.payload_hash, TA_HASH_SIZE)
                      << " sig=" << (res.sig_verified ? "verified" : (res.has_sig ? "present-unchecked" : "unsigned"))
                      << "\n";
            ta_elf_verify_result_free(&res);
            return 0;
        }

        std::cerr << "FAIL: unrecognized file format\n";
        return 1;
    }

    print_usage();
    return 1;
}
