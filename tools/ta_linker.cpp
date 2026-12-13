/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: GPL-3.0-or-later
 */

#include "ta_elf_symbols.hpp"
#include "ta_linker.hpp"
#include "ta_startup.hpp"
#include "ta_exe_start.hpp"
#include "ta_packer.hpp"
#include "ta_process.hpp"

#include "ta/format_v0.h"
#include "ta_runtime/crypto.h"
#include "ta_runtime/elf_verify.h"
#include "ta_runtime/format.h"
#include "ta_runtime/obj.h"
#include "ta_runtime/trust.h"

#include <elf.h>
#include <sodium.h>

#include <algorithm>
#include <charconv>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <tuple>
#include <functional>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <unistd.h>
#include <vector>

namespace ta_tools {

namespace {

namespace fs = std::filesystem;

std::string hex_str(const uint8_t *data, size_t len) {
    std::vector<char> tmp(len * 2 + 1, '\0');
    ta_hex_encode(data, len, tmp.data());
    return std::string(tmp.data(), len * 2);
}

bool read_bytes(const std::string &path, std::vector<uint8_t> &out) {
    std::ifstream ifs(path, std::ios::binary | std::ios::ate);
    if (!ifs) return false;
    auto sz = ifs.tellg();
    if (sz < 0) return false;
    out.resize(static_cast<size_t>(sz));
    ifs.seekg(0, std::ios::beg);
    return sz == 0 || static_cast<bool>(ifs.read(reinterpret_cast<char *>(out.data()), sz));
}

bool write_bytes(const std::string &path, const uint8_t *data, size_t len) {
    std::ofstream ofs(path, std::ios::binary | std::ios::trunc);
    if (!ofs) return false;
    if (len > 0) ofs.write(reinterpret_cast<const char *>(data), static_cast<std::streamsize>(len));
    return static_cast<bool>(ofs);
}

std::string pool_str(const ta_strpool_view_t &pool, uint32_t idx) {
    ta_str_slice_t s{};
    if (!ta_strpool_get(&pool, idx, &s)) return {};
    return std::string(s.ptr, s.len);
}

std::vector<std::string> split_char(const std::string &s, char delim) {
    std::vector<std::string> parts;
    std::stringstream ss(s);
    std::string item;
    while (std::getline(ss, item, delim)) parts.push_back(item);
    return parts;
}

bool parse_u32_strict(const std::string &s, uint32_t &out) {
    if (s.empty()) return false;
    uint32_t v = 0;
    auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
    if (ec != std::errc{} || ptr != s.data() + s.size()) return false;
    out = v;
    return true;
}

bool parse_u64_strict(const std::string &s, uint64_t &out) {
    if (s.empty()) return false;
    uint64_t v = 0;
    auto [ptr, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
    if (ec != std::errc{} || ptr != s.data() + s.size()) return false;
    out = v;
    return true;
}

bool is_safe_elf_sym(const std::string &s) {
    if (s.empty() || s.size() > 512 || s[0] == '-') return false;
    for (unsigned char c : s) {
        if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
            (c >= '0' && c <= '9') || c == '_' || c == '.' || c == '$' ||
            c == '@' || c == '/') {
            continue;
        }
        return false;
    }
    return true;
}

bool find_elf_section_addr_size(const std::vector<uint8_t> &elf_bytes,
                                const char *sec_name,
                                uint64_t &out_addr,
                                uint64_t &out_size) {
    Elf64_Shdr sh{};
    if (!elf_find_section(elf_bytes, sec_name, sh)) return false;
    out_addr = sh.sh_addr;
    out_size = sh.sh_size;
    return true;
}

// Inspect only data. A provider may itself have unsatisfied dynamic imports at link time.
bool read_dynamic_provider(DynamicProvider &p, const std::string &triplet,
                           const ta_elf_verify_opts_t &opts) {
    std::vector<uint8_t> bytes;
    if (!read_bytes(p.path, bytes)) {
        std::cerr << "error: cannot read --provider-dyn file: " << p.path << '\n';
        return false;
    }
    ta_elf_verify_result_t verified{};
    ta_status_t st = ta_verify_tadyn_bytes(bytes.data(), bytes.size(), &opts, &verified);
    if (st != TA_OK) {
        std::cerr << "error: invalid dynamic provider " << p.path << ": " << ta_status_str(st) << '\n';
        return false;
    }
    const auto &manifest = verified.manifest;
    const bool compatible = triplet == manifest.header.target_triplet;
    p.library_id = pool_str(manifest.strings, manifest.header.library_id_str);
    std::memcpy(p.payload_hash, verified.payload_hash, TA_HASH_SIZE);
    uint32_t index = 0;
    std::string section;
    for (; index < manifest.header.export_count; ++index) {
        const auto &entry = manifest.exports[index];
        if (pool_str(manifest.strings, entry.name_str) != p.block) continue;
        if (entry.is_embedded) section = pool_str(manifest.strings, entry.section_name_str);
        break;
    }
    const auto imports = elf_section_data(bytes, TA_SEC_IMPORTS);
    const bool missing_imports = manifest.header.import_lib_count && imports.empty();
    if (!imports.empty()) p.imports.assign(imports.begin(), imports.end());
    ta_elf_verify_result_free(&verified);
    if (missing_imports) {
        std::cerr << "error: missing imports in " << p.path << '\n';
        return false;
    }
    if (!compatible || section.empty()) {
        std::cerr << "error: dynamic provider " << p.path << " requires target " << triplet
                  << " and embedded export block '" << p.block << "'\n";
        return false;
    }
    const auto data = elf_section_data(bytes, section);
    ta_export_view_t contract{};
    if (ta_parse_export_block(data.data(), data.size(), &contract) != TA_OK) {
        std::cerr << "error: invalid dynamic export block in " << p.path << '\n';
        return false;
    }
    std::memcpy(p.api_hash, contract.exec_api_hash, TA_HASH_SIZE);
    for (uint32_t i = 0; i < contract.header.fn_count; ++i)
        p.functions.push_back(pool_str(contract.strings, contract.fns[i].name_str));
    for (uint32_t i = 0; i < contract.header.pub_error_count; ++i)
        p.errors.insert(pool_str(contract.strings, contract.pub_error_strs[i]));
    ta_export_view_free(&contract);

    const auto binding_data = elf_section_data(bytes, TA_SEC_BINDINGS);
    ta_bindings_view_t bindings{};
    st = ta_parse_bindings(binding_data.data(), binding_data.size(), &bindings);
    std::vector<bool> bound(p.functions.size());
    if (st == TA_OK) {
        for (uint32_t i = 0; i < bindings.header.fn_bind_count; ++i) {
            const auto &fn = bindings.fn_bindings[i];
            if (fn.export_idx != index) continue;
            if (fn.fn_idx >= bound.size() || bound[fn.fn_idx]) {
                st = TA_ERR_INVALID_INDEX;
                break;
            }
            bound[fn.fn_idx] = true;
        }
    }
    ta_bindings_view_free(&bindings);
    if (st != TA_OK || std::find(bound.begin(), bound.end(), false) != bound.end()) {
        std::cerr << "error: invalid or missing function binding in " << p.path << '\n';
        return false;
    }
    return true;
}

std::string import_stub(uint32_t slot) {
    return "__ta_istub_" + std::to_string(slot);
}

bool assemble_import_stubs(const fs::path &scratch, uint32_t count, std::vector<std::string> &ld_args) {
    const auto source = scratch / "imports.s";
    const auto object = (scratch / "imports.o").string();
    std::ofstream out(source);
    out << ".section " TA_SEC_IMPORT_SLOTS ",\"aw\",@progbits\n.p2align 3\n"
           ".Lslots: .zero " << uint64_t(count) * 8 << "\n.text\n";
    // Only generated numeric names reach the assembler. The tail jump preserves
    // both the argument registers and the caller's return address.
    for (uint32_t i = 0; i < count; ++i) {
        const auto name = import_stub(i);
        out << ".globl " << name << "\n.hidden " << name << "\n.type " << name << ",@function\n"
            << name << ": jmp *.Lslots+" << uint64_t(i) * 8 << "(%rip)\n"
            << ".size " << name << ", .-" << name << '\n';
    }
    out << ".section .note.GNU-stack,\"\",@progbits\n";
    out.close();
    if (!out || run_exec({"as", "--64", "-o", object, source.string()}) != 0) {
        std::cerr << "error: cannot assemble dynamic import stubs\n";
        return false;
    }
    ld_args.push_back(object);
    return true;
}

bool encode_dynamic_imports(DynamicProviders &providers, uint32_t &count, std::vector<uint8_t> &bytes) {
    std::vector<ta_import_lib_spec_t> libs;
    std::vector<std::vector<ta_import_sym_spec_t>> symbols;
    // ta_build_imports sorts by alias. TAER owner_idx must use exactly that order.
    for (auto &[name, p] : providers) {
        if (!p.used) continue;
        p.import_index = static_cast<uint32_t>(libs.size());
        auto &syms = symbols.emplace_back();
        for (const auto &[fn, slot] : p.slots)
            syms.push_back({fn, p.functions[fn].c_str(), slot});
        auto &lib = libs.emplace_back();
        lib.alias = name.c_str();
        lib.block = p.block.c_str();
        std::memcpy(lib.expected_api_hash, p.api_hash, TA_HASH_SIZE);
        lib.policy_kind = p.policy;
        if (p.policy == TA_POLICY_EXACT_PAYLOAD_HASH) {
            lib.exact_hash_count = 1;
            lib.exact_hashes = p.payload_hash;
        } else {
            lib.required_lib_id = p.library_id.c_str();
        }
        lib.syms = syms.data();
        lib.sym_count = static_cast<uint32_t>(syms.size());
    }
    count = static_cast<uint32_t>(libs.size());
    if (!count) return true;
    ta_buf_t buf{};
    const auto st = ta_build_imports(libs.data(), count, &buf);
    if (st != TA_OK) {
        std::cerr << "error: build .ta.imports failed: " << ta_status_str(st) << '\n';
        return false;
    }
    bytes.assign(buf.data, buf.data + buf.len);
    ta_buf_free(&buf);
    return true;
}

struct OwnedExportFrag {
    std::string block_name;
    std::string abi_profile;
    std::string export_fn_name;
    std::string elf_sym;
};

struct OwnedImportReq {
    std::string alias;
    std::string block;
    uint8_t     expected_api_hash[TA_HASH_SIZE]{};
    uint32_t    fn_idx = 0;
    std::string fn_name;
    std::string local_sym;
};

struct OwnedLinkIdReq {
    std::string domain_key;
    std::string entity_key;
    std::string target_sym;
    uint64_t    target_offset = 0;
    uint8_t     is_domain_count = 0;
    std::string declaring_module{};
};

/* Canonical TAEX contract embedded as .ta.contract.<module>:<block> (covered by payload_hash). */
struct OwnedContract {
    std::string              module;
    std::string              block;
    uint8_t                  api_hash[TA_HASH_SIZE]{};
    std::vector<std::string> fn_names;
};

struct LoadedObj {
    std::string                 path;
    std::vector<uint8_t>        raw;
    uint8_t                     kind = 0;
    std::string                 target_triplet;
    std::string                 compiler_id;
    std::string                 id;
    std::string                 module;  /* the id its metadata names, before any --id renaming */
    std::vector<OwnedExportFrag> exports;
    std::vector<OwnedImportReq>  imports;
    std::vector<OwnedLinkIdReq>  link_ids;
    std::vector<std::string>     dep_libs;
    std::vector<OwnedContract>   contracts;
    std::string error_module(const std::string &path) const {
        for (const auto &r : link_ids) {
            if (r.domain_key == "__ta_err_own" && r.entity_key == path && !r.declaring_module.empty())
                return r.declaring_module;
        }
        return module;
    }
};

/* Parses every .ta.contract.* section of an already verified ET_REL image. Each must be a valid
 * TAEX whose functions are all export fragments of its block in this object. */
bool load_contracts(LoadedObj &out) {
    const std::vector<uint8_t> &b = out.raw;
    Elf64_Ehdr ehdr{};
    std::memcpy(&ehdr, b.data(), sizeof(ehdr));
    Elf64_Shdr shstr{};
    std::memcpy(&shstr, b.data() + ehdr.e_shoff + static_cast<size_t>(ehdr.e_shstrndx) * sizeof(Elf64_Shdr),
                sizeof(shstr));
    const char *names = reinterpret_cast<const char *>(b.data() + shstr.sh_offset);
    const size_t pfx_len = std::strlen(TA_SEC_CONTRACT_PFX);
    for (uint16_t i = 1; i < ehdr.e_shnum; ++i) {
        Elf64_Shdr sh{};
        std::memcpy(&sh, b.data() + ehdr.e_shoff + static_cast<size_t>(i) * sizeof(Elf64_Shdr), sizeof(sh));
        const std::string sname = names + sh.sh_name;
        if (sname.compare(0, pfx_len, TA_SEC_CONTRACT_PFX) != 0) continue;
        const std::string tail = sname.substr(pfx_len);
        const auto colon = tail.rfind(':');
        if (colon == std::string::npos || colon == 0 || colon + 1 == tail.size() ||
            sh.sh_type != SHT_PROGBITS || (sh.sh_flags & SHF_ALLOC) != 0) {
            std::cerr << "error: malformed contract section '" << sname << "' in " << out.path << "\n";
            return false;
        }
        OwnedContract c;
        c.module = tail.substr(0, colon);
        c.block = tail.substr(colon + 1);
        ta_export_view_t ev{};
        if (ta_parse_export_block(b.data() + sh.sh_offset, static_cast<size_t>(sh.sh_size), &ev) != TA_OK) {
            std::cerr << "error: invalid TAEX in contract section '" << sname << "' of " << out.path << "\n";
            return false;
        }
        std::memcpy(c.api_hash, ev.exec_api_hash, TA_HASH_SIZE);
        for (uint32_t fi = 0; fi < ev.header.fn_count; ++fi) {
            c.fn_names.push_back(pool_str(ev.strings, ev.fns[fi].name_str));
        }
        ta_export_view_free(&ev);
        for (const auto &fn : c.fn_names) {
            bool found = false;
            for (const auto &e : out.exports) {
                if (e.block_name == c.block && e.export_fn_name == fn) { found = true; break; }
            }
            if (!found) {
                std::cerr << "error: contract '" << sname << "' of " << out.path << " declares '" << fn
                          << "' which the object does not export in block '" << c.block << "'\n";
                return false;
            }
        }
        out.contracts.push_back(std::move(c));
    }
    return true;
}

const OwnedContract *find_contract(const LoadedObj &o, const std::string &block,
                                   const uint8_t api_hash[TA_HASH_SIZE]) {
    for (const auto &c : o.contracts) {
        if (c.block == block && std::memcmp(c.api_hash, api_hash, TA_HASH_SIZE) == 0) return &c;
    }
    return nullptr;
}

bool load_and_verify_obj(const std::string &path,
                         const ta_elf_verify_opts_t *vopts,
                         LoadedObj &out) {
    out.path = path;
    if (!read_bytes(path, out.raw)) {
        std::cerr << "error: cannot read object file: " << path << "\n";
        return false;
    }
    ta_obj_verify_result_t vres{};
    ta_status_t st = ta_verify_obj_bytes(out.raw.data(), out.raw.size(), vopts, &vres);
    if (st != TA_OK) {
        std::cerr << "error: object verification failed (" << path << "): " << ta_status_str(st) << "\n";
        return false;
    }

    out.kind = vres.meta.header.kind;
    out.target_triplet = vres.meta.header.target_triplet;
    out.compiler_id = vres.meta.header.compiler_id;
    out.id = pool_str(vres.meta.strings, vres.meta.header.module_or_lib_str);
    out.module = out.id;

    for (uint32_t i = 0; i < vres.meta.header.export_frag_count; ++i) {
        const auto &e = vres.meta.export_frags[i];
        out.exports.push_back({
            pool_str(vres.meta.strings, e.block_name_str),
            e.abi_profile,
            pool_str(vres.meta.strings, e.export_fn_name_str),
            pool_str(vres.meta.strings, e.elf_sym_str)
        });
    }
    for (uint32_t i = 0; i < vres.meta.header.import_req_count; ++i) {
        const auto &r = vres.meta.import_reqs[i];
        OwnedImportReq oir;
        oir.alias = pool_str(vres.meta.strings, r.alias_str);
        oir.block = pool_str(vres.meta.strings, r.block_str);
        std::memcpy(oir.expected_api_hash, r.expected_api_hash, TA_HASH_SIZE);
        oir.fn_idx = r.fn_idx;
        oir.fn_name = pool_str(vres.meta.strings, r.fn_name_str);
        oir.local_sym = pool_str(vres.meta.strings, r.local_sym_str);
        out.imports.push_back(std::move(oir));
    }
    for (uint32_t i = 0; i < vres.meta.header.link_id_req_count; ++i) {
        const auto &l = vres.meta.link_id_reqs[i];
        out.link_ids.push_back({
            pool_str(vres.meta.strings, l.domain_key_str),
            l.is_domain_count ? std::string() : pool_str(vres.meta.strings, l.entity_key_str),
            pool_str(vres.meta.strings, l.target_sym_str),
            l.target_offset,
            l.is_domain_count
        });
    }
    // An archive's id names the library, while its individual errors retain their module.
    for (auto &r : out.link_ids) {
        if (r.domain_key != "__ta_err_packed_own" && r.domain_key != "__ta_err_packed_int") continue;
        auto space = r.entity_key.find(' ');
        if (out.kind != TA_OBJ_KIND_TALIB || space == std::string::npos || !space || space + 1 == r.entity_key.size()) {
            ta_obj_verify_result_free(&vres);
            std::cerr << "error: invalid archived error declaration\n";
            return false;
        }
        r.declaring_module = r.entity_key.substr(0, space);
        r.entity_key.erase(0, space + 1);
        r.domain_key = r.domain_key == "__ta_err_packed_own" ? "__ta_err_own" : "__ta_err_int";
    }
    for (uint32_t i = 0; i < vres.meta.header.dep_lib_count; ++i) {
        out.dep_libs.push_back(pool_str(vres.meta.strings, vres.meta.dep_lib_strs[i]));
    }

    ta_obj_verify_result_free(&vres);
    return load_contracts(out);
}

bool write_exe_start(const fs::path &path, const std::vector<OwnedLinkIdReq> &errors,
                     const std::vector<std::string> &owners) {
    std::ofstream out(path);
    out << exe_start_asm
        << ".set .Lerror_status, " << TA_EXE_ERROR_STATUS << '\n'
        << ".set .Lerror_count, " << errors.size() << '\n';
    // Four tables indexed by the error id; entry 0 is for an id nothing declares.
    std::vector<std::string> messages{"error: unknown program error\n"};
    std::vector<std::string> paths{""}, modules{""};
    for (size_t i = 0; i < errors.size(); ++i) {
        modules.push_back(errors[i].declaring_module);
        messages.push_back("error: " + errors[i].entity_key + " (" + modules.back() + ")\n");
        paths.push_back(errors[i].entity_key);
    }
    std::vector<std::string> owner_names{""};
    owner_names.insert(owner_names.end(), owners.begin(), owners.end());
    // Emit bytes rather than interpolating object metadata into assembler strings.
    auto table = [&](const char *name, const std::vector<std::string> &texts) {
        for (size_t id = 0; id < texts.size(); ++id) {
            out << name << "_" << id << ":\n";
            for (unsigned char byte : texts[id]) out << ".byte " << static_cast<unsigned>(byte) << '\n';
        }
        out << ".p2align 3\n" << name << ":\n";
        for (size_t id = 0; id < texts.size(); ++id) {
            if (texts[id].empty()) out << ".quad 0, 0\n";
            else out << ".quad " << name << "_" << id << ", " << texts[id].size() << '\n';
        }
    };
    table(".Lerrors", messages);
    table(".Lerror_paths", paths);
    table(".Lerror_owners", owner_names);
    table(".Lerror_modules", modules);
    out.close();
    return static_cast<bool>(out);
}

bool is_error_domain(const std::string &domain) {
    return domain == "__ta_err_int" || domain == "__ta_err_own" || domain == "__ta_err_src_int" ||
           domain == "__ta_err_src_own" || domain == "__ta_err_lib";
}

/* Splits the entity key `<module or alias> <path>` of an error a module names but does not declare. */
bool split_error_key(const std::string &key, std::string &scope, std::string &path) {
    const size_t sp = key.find(' ');
    if (sp == std::string::npos || sp == 0 || sp + 1 == key.size()) return false;
    scope = key.substr(0, sp);
    path = key.substr(sp + 1);
    return true;
}

/* The error ids of an executable, 1.. in order of first use. An error is one per module declaring
 * it and its path there: the declaring object, the objects importing that module from its source
 * and those importing its library through a .taexp (by the provider bound to their alias) name
 * the same one. A packed module retains the archive id as owner. */
bool assign_executable_errors(std::vector<LoadedObj> &objects,
                              const std::function<const LoadedObj *(const LoadedObj &, const std::string &)> &provider_of,
                              const std::function<bool(const LoadedObj &, const std::string &)> &is_dynamic,
                              std::vector<OwnedLinkIdReq> &errors, std::vector<std::string> &owners) {
    std::map<std::pair<std::string, std::string>, uint32_t> ids; // (module, path) -> id
    std::map<std::string, std::string> owner_of;
    std::map<std::pair<std::string, std::string>, bool> declared; // (module, path) -> exported
    for (const auto &object : objects) {
        for (const auto &request : object.link_ids) {
            if (request.domain_key == "__ta_err_own" || request.domain_key == "__ta_err_int") {
                const auto &mod = request.declaring_module.empty() ? object.module : request.declaring_module;
                owner_of[mod] = object.module;
                declared[{mod, request.entity_key}] = request.domain_key == "__ta_err_own";
            }
        }
    }
    for (auto &object : objects) {
        size_t object_slots = 0;
        for (const auto &request : object.link_ids) {
            if (!is_error_domain(request.domain_key)) continue;
            if (request.is_domain_count || request.target_offset != 0 || request.entity_key.empty()) {
                std::cerr << "error: invalid executable error slot request\n";
                return false;
            }
            ++object_slots;
            std::string module = request.declaring_module.empty() ? object.module : request.declaring_module;
            std::string path = request.entity_key;
            if (request.domain_key == "__ta_err_src_own" || request.domain_key == "__ta_err_src_int") {
                if (!split_error_key(request.entity_key, module, path)) {
                    std::cerr << "error: invalid error reference in '" << object.id << "'\n";
                    return false;
                }
                auto dit = declared.find({module, path});
                if (dit == declared.end() || dit->second != (request.domain_key == "__ta_err_src_own")) {
                    std::cerr << "error: '" << object.id << "' names error '" << path << "' of module '" << module
                              << "', which no linked object of that module declares\n";
                    return false;
                }
            } else if (request.domain_key == "__ta_err_lib") {
                std::string alias;
                if (!split_error_key(request.entity_key, alias, path)) {
                    std::cerr << "error: invalid error reference in '" << object.id << "'\n";
                    return false;
                }
                if (is_dynamic(object, alias)) continue; // the bootstrap binds this slot
                const LoadedObj *provider = provider_of(object, alias);
                if (!provider) {
                    std::cerr << "error: unresolved error import '" << alias << "::" << path << "' for '"
                              << object.id << "'\n";
                    return false;
                }
                module = provider->error_module(path);
                auto dit = declared.find({module, path});
                if (dit == declared.end() || !dit->second) {
                    std::cerr << "error: provider '" << provider->id << "' bound to '" << object.id << ":" << alias
                              << "' does not export error '" << path << "'\n";
                    return false;
                }
            }
            uint32_t id = static_cast<uint32_t>(errors.size() + 1);
            auto [it, fresh] = ids.try_emplace({module, path}, id);
            id = it->second;
            std::string error;
            if (!elf_assign_error_slot(object.raw, request.target_sym, id, error)) {
                std::cerr << "error: " << error << '\n';
                return false;
            }
            if (fresh) {
                OwnedLinkIdReq named = request;
                named.entity_key = path;
                named.declaring_module = module;
                errors.push_back(std::move(named));
                owners.push_back(owner_of.at(module));
            }
        }
        uint64_t address = 0, size = 0;
        find_elf_section_addr_size(object.raw, TA_SEC_ERROR_SLOTS, address, size);
        if (size != object_slots * sizeof(uint32_t)) {
            std::cerr << "error: executable error slots do not match the object metadata\n";
            return false;
        }
    }
    return true;
}

bool prepare_executable(std::vector<LoadedObj> &objects, const std::string &id) {
    LoadedObj *entry = nullptr;
    for (auto &object : objects) {
        uint64_t address = 0, size = 0;
        if (object.target_triplet != "linux-x86_64-v1") {
            std::cerr << "error: link --exe requires linux-x86_64-v1 inputs\n";
            return false;
        }
        if (elf_find_symbol_rva(object.raw, TA_EXE_ENTRY_V0, address)) {
            if (entry || object.kind != TA_OBJ_KIND_TAOBJ) {
                std::cerr << "error: link --exe requires exactly one entry defined by a .taobj\n";
                return false;
            }
            entry = &object;
        }
        if (find_elf_section_addr_size(object.raw, TA_SEC_IMPORT_SLOTS, address, size)) {
            std::cerr << "error: link --exe cannot link inputs with runtime import slots\n";
            return false;
        }
    }
    if (!entry) {
        std::cerr << "error: executable entry is missing; compile the main module with ta compile --exe\n";
        return false;
    }
    if (!id.empty()) entry->id = id;
    std::set<std::string> unique_ids;
    for (const auto &object : objects) {
        if (!unique_ids.insert(object.id).second) {
            std::cerr << "error: duplicate executable link input id: " << object.id << '\n';
            return false;
        }
    }
    return true;
}

} // namespace

/* ============================================================================
 * ta obj-pack: raw .o -> .taobj
 * ============================================================================ */

int cmd_obj_pack(int argc, char **argv) {
    std::string in_path, out_path, mod_name;
    std::string target_triplet = TA_TRIPLET_LINUX_X86_64_V1;
    std::string compiler_id = "ta-proto-0.1";
    std::vector<OwnedExportFrag> exports;
    std::vector<OwnedImportReq> imports;
    std::vector<OwnedLinkIdReq> link_ids;
    std::vector<std::string> deps;
    std::vector<std::pair<std::string, std::string>> contract_specs; /* (block, path.taexp) */

    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--in" && i + 1 < argc) in_path = argv[++i];
        else if (arg == "--contract" && i + 1 < argc) {
            std::string spec = argv[++i];
            auto eq = spec.find('=');
            if (eq == std::string::npos || eq == 0 || eq + 1 == spec.size()) {
                std::cerr << "error: --contract format is block=path.taexp\n";
                return 1;
            }
            contract_specs.push_back({spec.substr(0, eq), spec.substr(eq + 1)});
        }
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--module" && i + 1 < argc) mod_name = argv[++i];
        else if (arg == "--target" && i + 1 < argc) target_triplet = argv[++i];
        else if (arg == "--compiler" && i + 1 < argc) compiler_id = argv[++i];
        else if (arg == "--dep" && i + 1 < argc) deps.emplace_back(argv[++i]);
        else if (arg == "--export" && i + 1 < argc) {
            auto p = split_char(argv[++i], ':');
            if (p.size() != 4) {
                std::cerr << "error: --export format is block:abi:export_fn:elf_sym\n";
                return 1;
            }
            exports.push_back({p[0], p[1], p[2], p[3]});
        }
        else if (arg == "--import" && i + 1 < argc) {
            auto p = split_char(argv[++i], ':');
            if (p.size() != 6) {
                std::cerr << "error: --import format is alias:block:api_hash_hex:fn_idx:fn_name:local_sym\n";
                return 1;
            }
            OwnedImportReq r;
            r.alias = p[0];
            r.block = p[1];
            if (!ta_hex_decode(p[2].c_str(), r.expected_api_hash, TA_HASH_SIZE)) {
                std::cerr << "error: invalid 64-hex api_hash in --import\n";
                return 1;
            }
            if (!parse_u32_strict(p[3], r.fn_idx)) {
                std::cerr << "error: invalid fn_idx in --import\n";
                return 1;
            }
            r.fn_name = p[4];
            r.local_sym = p[5];
            imports.push_back(std::move(r));
        }
        else if (arg == "--link-id" && i + 1 < argc) {
            auto p = split_char(argv[++i], ':');
            if (p.size() < 3 || p.size() > 4) {
                std::cerr << "error: --link-id format is domain:entity:target_sym[:offset]\n";
                return 1;
            }
            OwnedLinkIdReq l;
            l.domain_key = p[0];
            l.entity_key = p[1];
            l.target_sym = p[2];
            l.target_offset = 0;
            if (p.size() == 4 && !parse_u64_strict(p[3], l.target_offset)) {
                std::cerr << "error: invalid offset in --link-id\n";
                return 1;
            }
            l.is_domain_count = 0;
            link_ids.push_back(std::move(l));
        }
        else if (arg == "--link-count" && i + 1 < argc) {
            auto p = split_char(argv[++i], ':');
            if (p.size() < 2 || p.size() > 3) {
                std::cerr << "error: --link-count format is domain:target_sym[:offset]\n";
                return 1;
            }
            OwnedLinkIdReq l;
            l.domain_key = p[0];
            l.target_sym = p[1];
            l.target_offset = 0;
            if (p.size() == 3 && !parse_u64_strict(p[2], l.target_offset)) {
                std::cerr << "error: invalid offset in --link-count\n";
                return 1;
            }
            l.is_domain_count = 1;
            link_ids.push_back(std::move(l));
        }
        else {
            std::cerr << "error: unexpected argument in obj-pack: " << arg << "\n";
            return 1;
        }
    }

    if (in_path.empty() || out_path.empty() || mod_name.empty()) {
        std::cerr << "error: obj-pack requires --in, --out, and --module\n";
        return 1;
    }

    std::vector<uint8_t> in_o;
    if (!read_bytes(in_path, in_o)) {
        std::cerr << "error: cannot read input .o: " << in_path << "\n";
        return 1;
    }

    std::vector<ta_obj_export_frag_spec_t> ef_specs;
    for (const auto &e : exports) {
        ef_specs.push_back({e.block_name.c_str(), e.abi_profile.c_str(),
                            e.export_fn_name.c_str(), e.elf_sym.c_str()});
    }
    std::vector<ta_obj_import_req_spec_t> ir_specs;
    for (const auto &r : imports) {
        ta_obj_import_req_spec_t s{};
        s.alias = r.alias.c_str();
        s.block = r.block.c_str();
        std::memcpy(s.expected_api_hash, r.expected_api_hash, TA_HASH_SIZE);
        s.fn_idx = r.fn_idx;
        s.fn_name = r.fn_name.c_str();
        s.local_sym = r.local_sym.c_str();
        ir_specs.push_back(s);
    }
    std::vector<ta_obj_link_id_req_spec_t> lr_specs;
    for (const auto &l : link_ids) {
        lr_specs.push_back({l.domain_key.c_str(),
                            l.is_domain_count ? nullptr : l.entity_key.c_str(),
                            l.target_sym.c_str(), l.target_offset, l.is_domain_count});
    }
    std::vector<const char *> dep_ptrs;
    for (const auto &d : deps) dep_ptrs.push_back(d.c_str());

    ta_obj_meta_build_input_t min{};
    min.kind = TA_OBJ_KIND_TAOBJ;
    min.target_triplet = target_triplet.c_str();
    min.compiler_id = compiler_id.c_str();
    min.module_or_lib_id = mod_name.c_str();
    min.export_frags = ef_specs.empty() ? nullptr : ef_specs.data();
    min.export_frag_count = static_cast<uint32_t>(ef_specs.size());
    min.import_reqs = ir_specs.empty() ? nullptr : ir_specs.data();
    min.import_req_count = static_cast<uint32_t>(ir_specs.size());
    min.link_id_reqs = lr_specs.empty() ? nullptr : lr_specs.data();
    min.link_id_req_count = static_cast<uint32_t>(lr_specs.size());
    min.dep_libs = dep_ptrs.empty() ? nullptr : dep_ptrs.data();
    min.dep_lib_count = static_cast<uint32_t>(dep_ptrs.size());

    ta_buf_t meta_buf{};
    ta_status_t st = ta_build_obj_meta(&min, &meta_buf);
    if (st != TA_OK) {
        std::cerr << "error: failed to build .ta.obj: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::vector<uint8_t> packed;
    std::string err;
    std::vector<ElfAddedSection> added;
    added.push_back({TA_SEC_OBJ, 1, 0, {meta_buf.data, meta_buf.data + meta_buf.len}});
    ta_buf_free(&meta_buf);
    /* A foreign (e.g. C) object has no compiler-made contract: the packer asserts one explicitly,
     * and from here on it is part of the signed payload. */
    for (const auto &[blk, cpath] : contract_specs) {
        std::vector<uint8_t> cbytes;
        if (!read_bytes(cpath, cbytes)) {
            std::cerr << "error: cannot read --contract file: " << cpath << "\n";
            return 1;
        }
        ta_export_view_t ev{};
        if (ta_parse_export_block(cbytes.data(), cbytes.size(), &ev) != TA_OK) {
            std::cerr << "error: invalid .taexp in --contract: " << cpath << "\n";
            return 1;
        }
        ta_export_view_free(&ev);
        added.push_back({std::string(TA_SEC_CONTRACT_PFX) + mod_name + ":" + blk, 1, 0, std::move(cbytes)});
    }
    if (!elf_upsert_sections(in_o, added, packed, err)) {
        std::cerr << "error: obj-pack failed: " << err << "\n";
        return 1;
    }

    ta_obj_verify_result_t vres{};
    st = ta_verify_obj_bytes(packed.data(), packed.size(), nullptr, &vres);
    if (st != TA_OK) {
        std::cerr << "error: packed .taobj failed self-verification: " << ta_status_str(st) << "\n";
        return 1;
    }
    std::string phash = hex_str(vres.payload_hash, TA_HASH_SIZE);
    ta_obj_verify_result_free(&vres);
    {
        LoadedObj probe;
        probe.path = out_path;
        probe.raw = packed;
        probe.exports = exports;
        if (!load_contracts(probe)) return 1;
    }

    if (!write_bytes(out_path, packed.data(), packed.size())) {
        std::cerr << "error: cannot write .taobj: " << out_path << "\n";
        return 1;
    }
    std::cout << "OK obj-pack module=" << mod_name << " payload_hash=" << phash << "\n";
    return 0;
}

/* ============================================================================
 * ta lib-pack: .taobj... -> sealed smart static library .talib
 * ============================================================================ */

int cmd_lib_pack(int argc, char **argv) {
    std::vector<std::string> inputs;
    std::string out_path, lib_id, sec_path;
    uint8_t role = TA_SIG_ROLE_PUBLISHER;

    for (int i = 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--in" && i + 1 < argc) inputs.emplace_back(argv[++i]);
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--id" && i + 1 < argc) lib_id = argv[++i];
        else if (arg == "--sec" && i + 1 < argc) sec_path = argv[++i];
        else if (arg == "--role" && i + 1 < argc) {
            std::string_view r = argv[++i];
            if (r == "publisher") role = TA_SIG_ROLE_PUBLISHER;
            else if (r == "builder") role = TA_SIG_ROLE_BUILDER_ATTESTATION;
            else { std::cerr << "error: invalid --role\n"; return 1; }
        }
        else {
            std::cerr << "error: unexpected argument in lib-pack: " << arg << "\n";
            return 1;
        }
    }
    if (inputs.empty() || out_path.empty() || lib_id.empty()) {
        std::cerr << "error: lib-pack requires --in, --out, and --id\n";
        return 1;
    }

    std::vector<LoadedObj> objs(inputs.size());
    for (size_t i = 0; i < inputs.size(); ++i) {
        if (!load_and_verify_obj(inputs[i], nullptr, objs[i])) return 1;
        if (objs[i].target_triplet != objs[0].target_triplet) {
            std::cerr << "error: target_triplet mismatch across lib-pack inputs\n";
            return 1;
        }
    }

    fs::path scratch = make_scratch_dir("libpack");
    if (scratch.empty()) return 1;
    std::string combined_o = (scratch / "combined.o").string();
    std::string sealed_o   = (scratch / "sealed.o").string();
    std::string keep_file  = (scratch / "keep.syms").string();

    /* Strip .ta.* sections from scratch copies and combine via ld -r */
    std::vector<std::string> ld_args = {"ld", "-r", "-o", combined_o};
    for (size_t i = 0; i < objs.size(); ++i) {
        std::string raw_o = (scratch / ("in_" + std::to_string(i) + ".o")).string();
        if (!write_bytes(raw_o, objs[i].raw.data(), objs[i].raw.size())) {
            fs::remove_all(scratch);
            return 1;
        }
        std::string clean_o = (scratch / ("clean_" + std::to_string(i) + ".o")).string();
        if (run_exec({"objcopy", "--remove-section=.ta.obj", "--remove-section=.ta.sig", raw_o, clean_o}) != 0) {
            fs::remove_all(scratch);
            std::cerr << "error: objcopy strip failed\n";
            return 1;
        }
        ld_args.push_back(clean_o);
    }

    if (objs.size() == 1) {
        fs::copy_file(scratch / "clean_0.o", combined_o, fs::copy_options::overwrite_existing);
    } else if (run_exec(ld_args) != 0) {
        fs::remove_all(scratch);
        std::cerr << "error: ld -r failed during lib-pack\n";
        return 1;
    }

    /* Seal internal symbols: keep ONLY exported symbols, import symbols, and link-id targets global */
    std::set<std::string> keep_syms;
    std::vector<OwnedExportFrag> all_exports;
    std::vector<OwnedImportReq>  all_imports;
    std::vector<OwnedLinkIdReq>  all_link_ids;
    std::set<std::string>        all_deps;

    for (const auto &o : objs) {
        for (const auto &e : o.exports) {
            if (!is_safe_elf_sym(e.elf_sym)) {
                fs::remove_all(scratch);
                std::cerr << "error: invalid ELF symbol name in export: " << e.elf_sym << "\n";
                return 1;
            }
            all_exports.push_back(e);
            keep_syms.insert(e.elf_sym);
        }
        for (const auto &r : o.imports) {
            if (!is_safe_elf_sym(r.local_sym)) {
                fs::remove_all(scratch);
                std::cerr << "error: invalid ELF symbol name in import: " << r.local_sym << "\n";
                return 1;
            }
            all_imports.push_back(r);
            keep_syms.insert(r.local_sym);
        }
        for (const auto &l : o.link_ids) {
            if (!is_safe_elf_sym(l.target_sym)) {
                fs::remove_all(scratch);
                std::cerr << "error: invalid ELF symbol name in link-id: " << l.target_sym << "\n";
                return 1;
            }
            all_link_ids.push_back(l);
            if (l.domain_key == "__ta_err_own" || l.domain_key == "__ta_err_int") {
                auto &packed = all_link_ids.back();
                packed.domain_key = l.domain_key == "__ta_err_own" ? "__ta_err_packed_own" : "__ta_err_packed_int";
                packed.entity_key = (l.declaring_module.empty() ? o.module : l.declaring_module) + " " + l.entity_key;
            }
            keep_syms.insert(l.target_sym);
        }
        for (const auto &d : o.dep_libs) all_deps.insert(d);
    }

    if (keep_syms.empty()) {
        if (run_exec({"objcopy", "-w", "--localize-symbol=*", combined_o, sealed_o}) != 0) {
            fs::remove_all(scratch);
            std::cerr << "error: objcopy symbol sealing failed\n";
            return 1;
        }
    } else {
        {
            std::ofstream kfs(keep_file);
            for (const auto &s : keep_syms) kfs << s << "\n";
        }
        if (run_exec({"objcopy", "--keep-global-symbols=" + keep_file, combined_o, sealed_o}) != 0) {
            fs::remove_all(scratch);
            std::cerr << "error: objcopy symbol sealing failed\n";
            return 1;
        }
    }

    std::vector<uint8_t> sealed_bytes;
    if (!read_bytes(sealed_o, sealed_bytes)) {
        fs::remove_all(scratch);
        return 1;
    }
    fs::remove_all(scratch);

    /* Build combined TA_OBJ_KIND_TALIB metadata */
    std::vector<ta_obj_export_frag_spec_t> ef_specs;
    for (const auto &e : all_exports) {
        ef_specs.push_back({e.block_name.c_str(), e.abi_profile.c_str(),
                            e.export_fn_name.c_str(), e.elf_sym.c_str()});
    }
    std::vector<ta_obj_import_req_spec_t> ir_specs;
    for (const auto &r : all_imports) {
        ta_obj_import_req_spec_t s{};
        s.alias = r.alias.c_str();
        s.block = r.block.c_str();
        std::memcpy(s.expected_api_hash, r.expected_api_hash, TA_HASH_SIZE);
        s.fn_idx = r.fn_idx;
        s.fn_name = r.fn_name.c_str();
        s.local_sym = r.local_sym.c_str();
        ir_specs.push_back(s);
    }
    std::vector<ta_obj_link_id_req_spec_t> lr_specs;
    for (const auto &l : all_link_ids) {
        lr_specs.push_back({l.domain_key.c_str(),
                            l.is_domain_count ? nullptr : l.entity_key.c_str(),
                            l.target_sym.c_str(), l.target_offset, l.is_domain_count});
    }
    std::vector<const char *> dep_ptrs;
    for (const auto &d : all_deps) dep_ptrs.push_back(d.c_str());

    ta_obj_meta_build_input_t min{};
    min.kind = TA_OBJ_KIND_TALIB;
    min.target_triplet = objs[0].target_triplet.c_str();
    min.compiler_id = objs[0].compiler_id.c_str();
    min.module_or_lib_id = lib_id.c_str();
    min.export_frags = ef_specs.empty() ? nullptr : ef_specs.data();
    min.export_frag_count = static_cast<uint32_t>(ef_specs.size());
    min.import_reqs = ir_specs.empty() ? nullptr : ir_specs.data();
    min.import_req_count = static_cast<uint32_t>(ir_specs.size());
    min.link_id_reqs = lr_specs.empty() ? nullptr : lr_specs.data();
    min.link_id_req_count = static_cast<uint32_t>(lr_specs.size());
    min.dep_libs = dep_ptrs.empty() ? nullptr : dep_ptrs.data();
    min.dep_lib_count = static_cast<uint32_t>(dep_ptrs.size());

    ta_buf_t meta_buf{};
    ta_status_t st = ta_build_obj_meta(&min, &meta_buf);
    if (st != TA_OK) {
        std::cerr << "error: failed to build .talib meta: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::vector<uint8_t> talib_bytes;
    std::string err;
    ElfAddedSection sec{TA_SEC_OBJ, 1, 0, {meta_buf.data, meta_buf.data + meta_buf.len}};
    ta_buf_free(&meta_buf);
    if (!elf_upsert_sections(sealed_bytes, {sec}, talib_bytes, err)) {
        std::cerr << "error: lib-pack upsert failed: " << err << "\n";
        return 1;
    }

    ta_obj_verify_result_t vres{};
    st = ta_verify_obj_bytes(talib_bytes.data(), talib_bytes.size(), nullptr, &vres);
    if (st != TA_OK) {
        std::cerr << "error: .talib self-verification failed: " << ta_status_str(st) << "\n";
        return 1;
    }
    uint8_t phash[TA_HASH_SIZE]{};
    std::memcpy(phash, vres.payload_hash, TA_HASH_SIZE);
    ta_obj_verify_result_free(&vres);

    if (!sec_path.empty()) {
        std::vector<uint8_t> sec_bytes;
        uint8_t pk[TA_PUBKEY_SIZE]{}, sk[TA_SECKEY_SIZE]{};
        if (!read_bytes(sec_path, sec_bytes) ||
            ta_decode_seckey_file(sec_bytes.data(), sec_bytes.size(), pk, sk) != TA_OK) {
            if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
            sodium_memzero(sk, sizeof(sk));
            std::cerr << "error: invalid .tasec file\n";
            return 1;
        }
        if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
        ta_sig_entry_t se{};
        se.alg = TA_SIG_ALG_ED25519;
        se.role = role;
        ta_ed25519_key_id(pk, se.key_id);
        se.timestamp_unix = static_cast<uint64_t>(std::time(nullptr));
        st = ta_ed25519_sign_artifact(phash, pk, sk, role, se.signature);
        sodium_memzero(sk, sizeof(sk));
        if (st != TA_OK) { std::cerr << "error: signing .talib failed\n"; return 1; }
        ta_buf_t sig_buf{};
        st = ta_build_sig_section(phash, &se, 1, &sig_buf);
        if (st != TA_OK) { std::cerr << "error: build .ta.sig failed\n"; return 1; }
        std::vector<uint8_t> signed_bytes;
        ElfAddedSection ssec{TA_SEC_SIG, 1, 0, {sig_buf.data, sig_buf.data + sig_buf.len}};
        ta_buf_free(&sig_buf);
        if (!elf_upsert_sections(talib_bytes, {ssec}, signed_bytes, err)) {
            std::cerr << "error: failed to embed .ta.sig: " << err << "\n";
            return 1;
        }
        talib_bytes = std::move(signed_bytes);
    }

    if (!write_bytes(out_path, talib_bytes.data(), talib_bytes.size())) {
        std::cerr << "error: cannot write .talib: " << out_path << "\n";
        return 1;
    }

    std::cout << "OK lib-pack id=" << lib_id << " payload_hash=" << hex_str(phash, TA_HASH_SIZE)
              << (sec_path.empty() ? " unsigned\n" : " signed\n");
    return 0;
}

/* ============================================================================
 * ta link: .taobj + .talib -> verified, signed TAELF .tadyn
 *   - verifies .talib trust signatures before linking
 *   - isolates internal symbols & redirects service imports transitively
 *   - deduplicates and patches dense 0..N-1 link-time ID domains + counts
 * ============================================================================ */

int cmd_link(int argc, char **argv) {
    const bool executable = argc > 2 && std::string_view(argv[2]) == "--exe";

    std::vector<std::string> inputs;
    std::string out_path, lib_id, sec_path, init_sym, fini_sym;
    std::string version_tag = "0.1.0";
    std::string export_name = "v1";
    std::string abi_profile = TA_ABI_PROFILE_STD;
    std::string target_cc = TA_CC_SYSV_AMD64;
    bool embed_export = true;
    bool require_signed = false;
    bool has_now_unix = false;
    uint64_t now_unix = 0;
    uint8_t role = TA_SIG_ROLE_PUBLISHER;
    std::vector<std::string> root_paths;
    std::vector<std::string> trust_paths;
    std::set<size_t> strict_lib_indices;

    struct ProviderDef {
        uint8_t api_hash[TA_HASH_SIZE]{};
        std::map<uint32_t, std::string> fn_syms; /* fn_idx -> target ELF symbol */
    };
    struct ProviderExpSpec {
        std::string prov_name;
        std::string taexp_path;
        std::string obj_id;
        std::string block;
    };
    std::map<std::string, ProviderDef> providers;
    std::vector<ProviderExpSpec> provider_exps;
    DynamicProviders dynamic;
    Startup startup;
    std::map<std::string, uint8_t> dynamic_policies;
    std::set<std::string> provider_obj_ids;
    std::set<std::string> export_from_ids;
    std::string export_exp_path;
    /* (scope_id, alias) -> provider_name */
    std::map<std::pair<std::string, std::string>, std::string> explicit_binds;
    std::map<std::tuple<std::string, std::string, std::string>, std::string> contract_binds;
    std::map<std::string, std::string> import_maps;

    for (int i = executable ? 3 : 2; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (executable && (arg == "--version" || arg == "--export-name" || arg == "--export-exp" ||
                           arg == "--export-from" || arg == "--abi" || arg == "--cc" ||
                           arg == "--init" || arg == "--fini" || arg == "--sec" ||
                           arg == "--no-embed-export")) {
            std::cerr << "error: " << arg << " applies to library output\n";
            return 1;
        }
        if (arg == "--in" && i + 1 < argc) inputs.emplace_back(argv[++i]);
        else if (arg == "--in-lib" && i + 1 < argc) {
            strict_lib_indices.insert(inputs.size());
            inputs.emplace_back(argv[++i]);
        }
        else if (arg == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (arg == "--id" && i + 1 < argc) lib_id = argv[++i];
        else if (arg == "--version" && i + 1 < argc) version_tag = argv[++i];
        else if (arg == "--export-name" && i + 1 < argc) export_name = argv[++i];
        else if (arg == "--export-exp" && i + 1 < argc) export_exp_path = argv[++i];
        else if (arg == "--export-from" && i + 1 < argc) export_from_ids.insert(argv[++i]);
        else if (arg == "--abi" && i + 1 < argc) abi_profile = argv[++i];
        else if (arg == "--cc" && i + 1 < argc) target_cc = argv[++i];
        else if (arg == "--init" && i + 1 < argc) init_sym = argv[++i];
        else if (arg == "--fini" && i + 1 < argc) fini_sym = argv[++i];
        else if (arg == "--sec" && i + 1 < argc) sec_path = argv[++i];
        else if (arg == "--root" && i + 1 < argc) root_paths.emplace_back(argv[++i]);
        else if (arg == "--trust" && i + 1 < argc) trust_paths.emplace_back(argv[++i]);
        else if (arg == "--now" && i + 1 < argc) {
            if (!parse_u64_strict(argv[++i], now_unix)) {
                std::cerr << "error: invalid --now timestamp\n";
                return 1;
            }
            has_now_unix = true;
        }
        else if (arg == "--require-signed") require_signed = true;
        else if (arg == "--no-embed-export") embed_export = false;
        else if (executable && arg == "--boot-archive" && i + 1 < argc) startup.archive = argv[++i];
        else if (arg == "--provider-dyn" && i + 1 < argc) {
            const std::string spec = argv[++i];
            const auto eq = spec.find('=');
            const auto colon = spec.rfind(':');
            const bool has_block = colon != std::string::npos && colon > eq;
            if (!eq || eq == std::string::npos || eq + 1 == spec.size() ||
                (has_block && (colon == eq + 1 || colon + 1 == spec.size()))) {
                std::cerr << "error: --provider-dyn expects name=path.tadyn[:block]\n";
                return 1;
            }
            auto [it, fresh] = dynamic.try_emplace(spec.substr(0, eq));
            if (!fresh) {
                std::cerr << "error: duplicate dynamic provider '" << it->first << "'\n";
                return 1;
            }
            it->second.path = spec.substr(eq + 1, has_block ? colon - eq - 1 : std::string::npos);
            it->second.block = has_block ? spec.substr(colon + 1) : "v1";
        }
        else if (arg == "--dyn-policy" && i + 1 < argc) {
            const std::string spec = argv[++i];
            const auto eq = spec.find('=');
            const auto policy = eq == std::string::npos ? "" : spec.substr(eq + 1);
            if (!eq || (policy != "publisher" && policy != "exact") ||
                !dynamic_policies.emplace(spec.substr(0, eq), policy == "publisher" ?
                    TA_POLICY_PUBLISHER_ONLY : TA_POLICY_EXACT_PAYLOAD_HASH).second) {
                std::cerr << "error: expected unique --dyn-policy name=exact|publisher\n";
                return 1;
            }
        }
        else if (arg == "--provider-exp" && i + 1 < argc) {
            /* Format: prov_name=path.taexp:obj_id:block */
            std::string spec = argv[++i];
            auto eq = spec.find('=');
            if (eq == std::string::npos) {
                std::cerr << "error: --provider-exp format is prov_name=path.taexp:obj_id:block\n";
                return 1;
            }
            std::string pname = spec.substr(0, eq);
            std::string rhs = spec.substr(eq + 1);
            auto c2 = rhs.rfind(':');
            if (c2 == std::string::npos || c2 == 0) {
                std::cerr << "error: --provider-exp format is prov_name=path.taexp:obj_id:block\n";
                return 1;
            }
            auto c1 = rhs.rfind(':', c2 - 1);
            if (c1 == std::string::npos) {
                std::cerr << "error: --provider-exp format is prov_name=path.taexp:obj_id:block\n";
                return 1;
            }
            ProviderExpSpec ps;
            ps.prov_name = pname;
            ps.taexp_path = rhs.substr(0, c1);
            ps.obj_id = rhs.substr(c1 + 1, c2 - c1 - 1);
            ps.block = rhs.substr(c2 + 1);
            provider_obj_ids.insert(ps.obj_id);
            provider_exps.push_back(std::move(ps));
        }
        else if (arg == "--provider" && i + 1 < argc) {
            /* Format: prov_name:api_hash_hex:fn_idx:target_elf_sym */
            auto p = split_char(argv[++i], ':');
            if (p.size() != 4) {
                std::cerr << "error: --provider format is prov_name:api_hash_hex:fn_idx:target_elf_sym\n";
                return 1;
            }
            auto &pr = providers[p[0]];
            if (!ta_hex_decode(p[1].c_str(), pr.api_hash, TA_HASH_SIZE)) {
                std::cerr << "error: invalid api_hash in --provider\n";
                return 1;
            }
            uint32_t fn_idx = 0;
            if (!parse_u32_strict(p[2], fn_idx)) {
                std::cerr << "error: invalid fn_idx in --provider\n";
                return 1;
            }
            if (!is_safe_elf_sym(p[3])) {
                std::cerr << "error: invalid target symbol in --provider: " << p[3] << "\n";
                return 1;
            }
            pr.fn_syms[fn_idx] = p[3];
        }
        else if (arg == "--bind" && i + 1 < argc) {
            /* Format: scope_id:alias=prov_name */
            std::string spec = argv[++i];
            auto eq = spec.find('=');
            auto col = spec.find(':');
            if (eq == std::string::npos || col == std::string::npos || col > eq) {
                std::cerr << "error: --bind format is scope_id:alias=prov_name\n";
                return 1;
            }
            explicit_binds[{spec.substr(0, col), spec.substr(col + 1, eq - col - 1)}] =
                spec.substr(eq + 1);
        }
        else if (arg == "--bind-contract" && i + 1 < argc) {
            const std::string spec = argv[++i];
            const auto equals = spec.find('=');
            const auto parts = split_char(spec.substr(0, equals), ':');
            if (equals == std::string::npos || parts.size() != 3 ||
                std::any_of(parts.begin(), parts.end(), [](const auto &part) { return part.empty(); }) ||
                equals + 1 == spec.size() ||
                !contract_binds.emplace(std::make_tuple(parts[0], parts[1], parts[2]), spec.substr(equals + 1)).second) {
                std::cerr << "error: expected unique --bind-contract scope:module:block=provider\n";
                return 1;
            }
        }
        else if (arg == "--bind-import-map" && i + 1 < argc) {
            const std::string spec = argv[++i];
            const auto equals = spec.find('=');
            if (equals == std::string::npos ||
                !import_maps.emplace(spec.substr(0, equals), spec.substr(equals + 1)).second) {
                std::cerr << "error: expected unique --bind-import-map scope=file\n";
                return 1;
            }
        }
        else {
            std::cerr << "error: unexpected argument in link: " << arg << "\n";
            return 1;
        }
    }

    if (inputs.empty() || out_path.empty() || (!executable && lib_id.empty())) {
        std::cerr << (executable ? "error: link --exe requires --in and --out\n"
                                 : "error: link requires --in, --out, and --id\n");
        return 1;
    }

    if (!trust_paths.empty() && root_paths.empty()) {
        std::cerr << "error: --trust requires at least one --root .takey\n";
        return 1;
    }
    if (require_signed && root_paths.empty()) {
        std::cerr << "error: --require-signed requires at least one --root .takey\n";
        return 1;
    }

    const bool boot = executable && !dynamic.empty();
    if (boot) {
        if (root_paths.empty()) {
            std::cerr << "error: dynamic executable requires --root <publisher.takey>\n";
            return 1;
        }
        if (startup.archive.empty()) {
            startup.archive = fs::read_symlink("/proc/self/exe").parent_path().parent_path() /
                              "lib/tantalum/linux-x86_64-v1/libta_boot.a";
        }
        if (!fs::is_regular_file(startup.archive)) {
            std::cerr << "error: missing bootstrap archive " << startup.archive
                      << " (configure TA_SODIUM_STATIC or pass --boot-archive)\n";
            return 1;
        }
        startup.archive = fs::absolute(startup.archive);
    } else if (!startup.archive.empty()) {
        std::cerr << "error: --boot-archive requires --provider-dyn\n";
        return 1;
    }
    for (const auto &[name, policy] : dynamic_policies) {
        auto it = dynamic.find(name);
        if (it == dynamic.end()) {
            std::cerr << "error: --dyn-policy names unknown dynamic provider '" << name << "'\n";
            return 1;
        }
        it->second.policy = policy;
    }
    for (const auto &[name, p] : dynamic) {
        if (providers.contains(name) || std::any_of(provider_exps.begin(), provider_exps.end(),
            [&](const auto &exp) { return exp.prov_name == name; })) {
            std::cerr << "error: both static and dynamic definitions of provider '" << name << "'\n";
            return 1;
        }
    }

    /* Build offline trust store if --root given (enforced on all .talib inputs!) */
    ta_trust_store_t *store = nullptr;
    uint64_t eff_now = has_now_unix ? now_unix : static_cast<uint64_t>(std::time(nullptr));
    if (!root_paths.empty()) {
        store = ta_trust_store_create();
        if (!store) {
            std::cerr << "error: cannot create trust store\n";
            return 1;
        }
        for (const auto &rp : root_paths) {
            std::vector<uint8_t> kb;
            uint8_t rpk[TA_PUBKEY_SIZE]{};
            if (!read_bytes(rp, kb) || ta_decode_pubkey_file(kb.data(), kb.size(), rpk) != TA_OK) {
                std::cerr << "error: invalid --root .takey: " << rp << "\n";
                ta_trust_store_destroy(store);
                return 1;
            }
            if (boot) startup.roots.insert(startup.roots.end(), rpk, rpk + TA_PUBKEY_SIZE);
            if (ta_trust_store_add_root(store, rpk) != TA_OK) {
                std::cerr << "error: cannot load trust root " << rp << '\n';
                ta_trust_store_destroy(store);
                return 1;
            }
        }
        auto &tdocs = startup.documents;
        tdocs.resize(trust_paths.size());
        std::vector<const uint8_t *> tptrs;
        std::vector<size_t> tlens;
        for (size_t ti = 0; ti < trust_paths.size(); ++ti) {
            if (!read_bytes(trust_paths[ti], tdocs[ti])) {
                std::cerr << "error: cannot read --trust doc: " << trust_paths[ti] << "\n";
                ta_trust_store_destroy(store);
                return 1;
            }
            tptrs.push_back(tdocs[ti].data());
            tlens.push_back(tdocs[ti].size());
        }
        std::vector<ta_status_t> tsts(trust_paths.size(), TA_OK);
        ta_status_t tst = ta_trust_store_add_docs(store, tptrs.data(), tlens.data(), tptrs.size(),
                                                  eff_now, tsts.data());
        for (size_t ti = 0; ti < trust_paths.size(); ++ti) {
            if (tsts[ti] == TA_ERR_TRUST_REVOKED || tsts[ti] == TA_ERR_TRUST_EXPIRED) {
                std::cerr << "warning: --trust " << trust_paths[ti] << " grants nothing: "
                          << ta_status_str(tsts[ti]) << "\n";
            } else if (tsts[ti] != TA_OK) {
                std::cerr << "error: invalid --trust doc: " << trust_paths[ti] << ": "
                          << ta_status_str(tsts[ti]) << "\n";
            }
        }
        if (tst != TA_OK) {
            ta_trust_store_destroy(store);
            return 1;
        }
    }

    std::vector<LoadedObj> objs(inputs.size());
    for (size_t i = 0; i < inputs.size(); ++i) {
        /* First inspect kind; enforce trust store on all .talib inputs (and prevent kind-flip bypass) */
        if (!load_and_verify_obj(inputs[i], nullptr, objs[i])) {
            ta_trust_store_destroy(store);
            return 1;
        }
        bool expects_talib = strict_lib_indices.count(i) > 0 ||
                             (inputs[i].size() >= 6 &&
                              inputs[i].compare(inputs[i].size() - 6, 6, ".talib") == 0);
        if (expects_talib && objs[i].kind != TA_OBJ_KIND_TALIB) {
            std::cerr << "error: expected .talib artifact but got non-library object kind: "
                      << inputs[i] << "\n";
            ta_trust_store_destroy(store);
            return 1;
        }
        if (store && (objs[i].kind == TA_OBJ_KIND_TALIB || require_signed)) {
            ta_elf_verify_opts_t vopts{};
            vopts.required_role = TA_SIG_ROLE_PUBLISHER;
            vopts.trust_store = store;
            vopts.now_unix = eff_now;
            ta_obj_verify_result_t tv{};
            ta_status_t st = ta_verify_obj_bytes(objs[i].raw.data(), objs[i].raw.size(), &vopts, &tv);
            ta_obj_verify_result_free(&tv);
            if (st != TA_OK) {
                std::cerr << "error: untrusted .talib input (" << inputs[i] << "): " << ta_status_str(st) << "\n";
                ta_trust_store_destroy(store);
                return 1;
            }
        }
        if (objs[i].target_triplet != objs[0].target_triplet) {
            std::cerr << "error: target_triplet mismatch across link inputs\n";
            ta_trust_store_destroy(store);
            return 1;
        }
    }
    for (auto &[name, p] : dynamic) {
        const ta_elf_verify_opts_t opts{nullptr, TA_SIG_ROLE_PUBLISHER, store, eff_now};
        if (!read_dynamic_provider(p, objs[0].target_triplet, opts)) {
            ta_trust_store_destroy(store);
            return 1;
        }
    }
    ta_trust_store_destroy(store);
    std::vector<OwnedLinkIdReq> executable_errors;
    std::vector<std::string> executable_error_owners;
    if (executable && !prepare_executable(objs, lib_id)) return 1;

    /* A .talib bound as a provider keeps its code to itself: each symbol it defines gets a name of
     * its own here, so it neither collides with nor serves the same module's code compiled into
     * the image. Only the bindings below reach its exports. */
    auto isolated = [&](const LoadedObj &o) {
        return o.kind == TA_OBJ_KIND_TALIB && provider_obj_ids.contains(o.id);
    };
    auto isolated_name = [&](const LoadedObj &o, const std::string &sym) {
        return "__ta_lib" + std::to_string(&o - objs.data()) + "_" + sym;
    };

    /* Resolve --provider-exp declarations from .taexp contracts + loaded provider objects */
    for (const auto &ps : provider_exps) {
        std::vector<uint8_t> ebytes;
        if (!read_bytes(ps.taexp_path, ebytes)) {
            std::cerr << "error: cannot read --provider-exp file: " << ps.taexp_path << "\n";
            return 1;
        }
        ta_export_view_t eview{};
        ta_status_t est = ta_parse_export_block(ebytes.data(), ebytes.size(), &eview);
        if (est != TA_OK) {
            std::cerr << "error: invalid .taexp in --provider-exp (" << ps.taexp_path
                      << "): " << ta_status_str(est) << "\n";
            return 1;
        }
        const LoadedObj *pobj = nullptr;
        for (const auto &o : objs) {
            if (o.id == ps.obj_id) { pobj = &o; break; }
        }
        if (!pobj) {
            ta_export_view_free(&eview);
            std::cerr << "error: --provider-exp references unknown input object id '" << ps.obj_id << "'\n";
            return 1;
        }
        /* The .taexp only names the contract; the provider object must itself declare it. */
        if (!find_contract(*pobj, ps.block, eview.exec_api_hash)) {
            std::cerr << "error: provider object '" << ps.obj_id << "' does not implement the contract "
                      << ps.taexp_path << " (api_hash " << hex_str(eview.exec_api_hash, TA_HASH_SIZE)
                      << ") in block '" << ps.block << "'\n";
            ta_export_view_free(&eview);
            return 1;
        }
        ProviderDef &pd = providers[ps.prov_name];
        std::memcpy(pd.api_hash, eview.exec_api_hash, TA_HASH_SIZE);
        for (uint32_t fi = 0; fi < eview.header.fn_count; ++fi) {
            std::string fname = pool_str(eview.strings, eview.fns[fi].name_str);
            bool matched = false;
            for (const auto &ef : pobj->exports) {
                if (ef.block_name == ps.block && ef.export_fn_name == fname) {
                    pd.fn_syms[fi] = isolated(*pobj) ? isolated_name(*pobj, ef.elf_sym) : ef.elf_sym;
                    matched = true;
                    break;
                }
            }
            if (!matched) {
                ta_export_view_free(&eview);
                std::cerr << "error: provider object '" << ps.obj_id << "' missing export '"
                          << ps.block << "::" << fname << "' required by " << ps.taexp_path << "\n";
                return 1;
            }
        }
        ta_export_view_free(&eview);
    }

    for (const auto &[scope, path] : import_maps) {
        std::ifstream input(path);
        if (!input) {
            std::cerr << "error: cannot read import map " << path << '\n';
            return 1;
        }
        for (std::string line; std::getline(input, line);) {
            std::istringstream row(line);
            std::string alias, module, block, extra;
            if (!(row >> alias >> module >> block) || row >> extra) {
                std::cerr << "error: invalid import map " << path << '\n';
                return 1;
            }
            const auto binding = contract_binds.find({scope, module, block});
            if (binding != contract_binds.end()) explicit_binds.try_emplace({scope, alias}, binding->second);
        }
        if (!input.eof() || input.bad()) {
            std::cerr << "error: invalid import map " << path << '\n';
            return 1;
        }
    }

    /* Compute transitive service bindings (parent --bind propagates to dep_libs unless overridden) */
    std::map<std::string, std::vector<std::string>> dep_graph;
    for (const auto &o : objs) {
        dep_graph[o.id] = o.dep_libs;
    }

    std::map<std::pair<std::string, std::string>, std::string> effective_binds = explicit_binds;
    bool changed = true;
    while (changed) {
        changed = false;
        for (const auto &o : objs) {
            for (const auto &dep_id : o.dep_libs) {
                for (const auto &[k, prov_name] : effective_binds) {
                    if (k.first != o.id) continue;
                    std::pair<std::string, std::string> child_key{dep_id, k.second};
                    if (effective_binds.find(child_key) == effective_binds.end()) {
                        effective_binds[child_key] = prov_name;
                        changed = true;
                    }
                }
            }
        }
    }

    // Explicit (including transitive) bindings take precedence over matching aliases.
    auto bound_name = [&](const LoadedObj &o, const std::string &alias) -> const std::string & {
        const auto bit = effective_binds.find({o.id, alias});
        return bit == effective_binds.end() ? alias : bit->second;
    };

    // The object a library imported through a .taexp is bound to, for object `o` and its alias.
    auto provider_of = [&](const LoadedObj &o, const std::string &alias) -> const LoadedObj * {
        auto bit = effective_binds.find({o.id, alias});
        if (bit == effective_binds.end()) return nullptr;
        for (const auto &ps : provider_exps) {
            if (ps.prov_name != bit->second) continue;
            for (const auto &p : objs) {
                if (p.id == ps.obj_id) return &p;
            }
        }
        return nullptr;
    };
    auto is_dynamic = [&](const LoadedObj &o, const std::string &alias) {
        return dynamic.contains(bound_name(o, alias));
    };
    if (executable && !assign_executable_errors(objs, provider_of, is_dynamic, executable_errors, executable_error_owners)) {
        return 1;
    }
    // The objects whose export fragments make up the export block of a .tadyn, by module.
    auto contributes = [&](const LoadedObj &o) {
        return !executable && (!export_from_ids.empty() ? export_from_ids.contains(o.id) : !provider_obj_ids.contains(o.id));
    };
    std::map<std::string, bool> exporting_modules; // module -> its exports form the block
    for (const auto &o : objs) {
        // An object with neither exports nor a contract (a module's code compiled for this image
        // from its HIR) adds nothing to the block.
        if (!contributes(o) || (o.exports.empty() && o.contracts.empty())) continue;
        exporting_modules[o.module] = true;
        for (const auto &r : o.link_ids)
            if (!r.declaring_module.empty()) exporting_modules[r.declaring_module] = true;
    }
    std::map<std::string, std::string> public_error_module; // a public error path -> its module

    /* Prepare rewritten scratch objects: rebind service imports & unique link-id targets */
    std::error_code output_error;
    const auto destination = executable ? fs::absolute(out_path, output_error) : fs::path{};
    if (output_error) {
        std::cerr << "error: cannot resolve executable output path: " << output_error.message() << '\n';
        return 1;
    }
    ScratchDir temporary(executable ? "exe" : "link",
                         executable ? destination.parent_path() : fs::temp_directory_path());
    const auto &scratch = temporary.path;
    if (scratch.empty()) return 1;
    const auto linked_image = (scratch / "linked").string();
    std::vector<std::string> ld_args;
    if (boot) {
        ld_args = {"cc", "-static", "-no-pie", "-Wl,--gc-sections,-z,noexecstack,--build-id=none",
                   "-o", linked_image};
    } else if (executable) {
        const auto source = scratch / "start.s";
        const auto start = (scratch / "start.o").string();
        if (!write_exe_start(source, executable_errors, executable_error_owners) ||
            run_exec({"as", "--64", "-o", start, source.string()}) != 0) {
            std::cerr << "error: cannot assemble the executable bootstrap\n";
            return 1;
        }
        ld_args = {"ld", "-m", "elf_x86_64", "-static", "-no-pie", "-nostdlib", "--fatal-warnings",
                   "-z", "noexecstack", "-z", "separate-code", "--build-id=none",
                   "-e", "_start", "-o", linked_image, start};
    } else {
        ld_args = {"ld", "-shared", "-nostdlib", "-Bsymbolic", "-z", "norelro",
                   "--hash-style=sysv", "--build-id=none", "-o", linked_image};
    }

    struct PendingPatch {
        std::string domain_key;
        std::string entity_key;
        std::string unique_sym;
        uint64_t    offset = 0;
        uint8_t     is_count = 0;
    };
    struct PendingErrorSlot {
        bool is_own_export = false;
        std::string path;
        std::string unique_sym;
        std::string module;
        const DynamicProvider *imported = nullptr;
    };
    uint32_t slot_count = 0;
    std::vector<PendingPatch> patches;
    std::vector<PendingErrorSlot> pending_errors;
    std::map<std::string, std::set<std::string>> domain_entities;
    std::map<std::string, std::string> export_fn_to_sym; /* export_fn_name -> elf_sym */

    for (size_t i = 0; i < objs.size(); ++i) {
        const auto &o = objs[i];
        std::string raw_o = (scratch / ("raw_" + std::to_string(i) + ".o")).string();
        std::string rew_o = (scratch / ("rew_" + std::to_string(i) + ".o")).string();
        if (!write_bytes(raw_o, o.raw.data(), o.raw.size())) {
            return 1;
        }

        std::vector<std::string> oc_args = {
            "objcopy", "--remove-section=.ta.obj", "--remove-section=.ta.sig",
            "--remove-section=" TA_SEC_CONTRACT_PFX "*"
        };
        uint64_t error_section_address = 0, error_section_size = 0;
        if (executable && !boot && find_elf_section_addr_size(o.raw, TA_SEC_ERROR_SLOTS, error_section_address,
                                                     error_section_size) && error_section_size != 0) {
            oc_args.push_back("--set-section-flags=" TA_SEC_ERROR_SLOTS "=alloc,load,readonly,data,contents");
        }
        uint64_t hooks_address = 0, hooks_size = 0;
        if (executable && !boot && find_elf_section_addr_size(o.raw, TA_SEC_RT_HOOKS, hooks_address, hooks_size)) {
            // A C-identifier name makes ld define __start_/__stop_ta_rt_hooks for _start.
            oc_args.push_back("--rename-section=" TA_SEC_RT_HOOKS "=ta_rt_hooks");
        }

        /* Validate & rebind every service import of this object */
        for (const auto &imp : o.imports) {
            if (!is_safe_elf_sym(imp.local_sym)) {
                std::cerr << "error: invalid ELF symbol name in import: " << imp.local_sym << "\n";
                return 1;
            }
            auto dyn = dynamic.find(bound_name(o, imp.alias));
            if (dyn != dynamic.end()) {
                auto &p = dyn->second;
                if (p.block != imp.block || std::memcmp(p.api_hash, imp.expected_api_hash, TA_HASH_SIZE)) {
                    std::cerr << "error: block or API hash mismatch binding '" << o.id << ":" << imp.alias
                              << "' to dynamic provider '" << dyn->first << "'\n";
                    return 1;
                }
                if (imp.fn_idx >= p.functions.size() || p.functions[imp.fn_idx] != imp.fn_name) {
                    std::cerr << "error: dynamic provider '" << dyn->first << "' does not export '"
                              << imp.fn_name << "' at fn_idx " << imp.fn_idx << '\n';
                    return 1;
                }
                p.used = true;
                auto [slot, fresh] = p.slots.try_emplace(imp.fn_idx, slot_count);
                if (fresh) ++slot_count;
                oc_args.push_back("--redefine-sym");
                oc_args.push_back(imp.local_sym + "=" + import_stub(slot->second));
                continue;
            }
            auto bit = effective_binds.find({o.id, imp.alias});
            if (bit == effective_binds.end()) {
                std::cerr << "error: unresolved static import '" << imp.alias
                          << "' for '" << o.id << "'\n";
                return 1;
            }
            auto pit = providers.find(bit->second);
            if (pit == providers.end()) {
                std::cerr << "error: unknown provider '" << bit->second << "'\n";
                return 1;
            }
            if (std::memcmp(pit->second.api_hash, imp.expected_api_hash, TA_HASH_SIZE) != 0) {
                std::cerr << "error: API hash mismatch binding '" << o.id << ":" << imp.alias
                          << "' to provider '" << bit->second << "'\n";
                return 1;
            }
            auto fit = pit->second.fn_syms.find(imp.fn_idx);
            if (fit == pit->second.fn_syms.end()) {
                std::cerr << "error: provider '" << bit->second << "' missing fn_idx " << imp.fn_idx << "\n";
                return 1;
            }
            if (!is_safe_elf_sym(fit->second)) {
                std::cerr << "error: invalid provider ELF symbol name: " << fit->second << "\n";
                return 1;
            }
            oc_args.push_back("--redefine-sym");
            oc_args.push_back(imp.local_sym + "=" + fit->second);
        }

        if (isolated(o)) {
            std::vector<std::string> defined, undefined;
            if (!ta_tools::elf_global_symbols(o.raw, defined, undefined)) {
                std::cerr << "error: cannot read the symbols of " << o.path << "\n";
                return 1;
            }
            std::set<std::string> targets;
            for (const auto &l : o.link_ids) targets.insert(l.target_sym);
            for (const auto &sym : defined) {
                if (targets.contains(sym)) continue; /* renamed with the link-time IDs below */
                if (!is_safe_elf_sym(sym)) {
                    std::cerr << "error: invalid ELF symbol name in " << o.path << ": " << sym << "\n";
                    return 1;
                }
                oc_args.push_back("--redefine-sym");
                oc_args.push_back(sym + "=" + isolated_name(o, sym));
            }
        }

        /* Uniquify link-time ID target symbols so static names never collide across objects */
        std::map<std::string, std::string> renamed_lids;
        for (const auto &l : o.link_ids) {
            if (!is_safe_elf_sym(l.target_sym)) {
                std::cerr << "error: invalid ELF symbol name in link-id: " << l.target_sym << "\n";
                return 1;
            }
            std::string usym;
            auto rit = renamed_lids.find(l.target_sym);
            if (rit == renamed_lids.end()) {
                usym = "__ta_lid_" + std::to_string(i) + "_" + l.target_sym;
                renamed_lids[l.target_sym] = usym;
                oc_args.push_back("--redefine-sym");
                oc_args.push_back(l.target_sym + "=" + usym);
            } else {
                usym = rit->second;
            }
            if (is_error_domain(l.domain_key)) {
                // In a .tadyn an error of a module whose exports make up the export block and
                // that it exports is public: keyed by the block and its path, which importers of
                // the library name too. Every other error is the image's own, keyed by its
                // module and path. The owning library is identified by the image manifest.
                if (!executable || (boot && l.domain_key == "__ta_err_lib")) {
                    std::string module = l.declaring_module.empty() ? o.module : l.declaring_module, path = l.entity_key;
                    bool exported = l.domain_key == "__ta_err_own";
                    if (l.domain_key != "__ta_err_own" && l.domain_key != "__ta_err_int") {
                        std::string scope;
                        if (!split_error_key(l.entity_key, scope, path)) {
                            std::cerr << "error: invalid error reference in '" << o.id << "'\n";
                            return 1;
                        }
                        module = scope;
                        exported = l.domain_key != "__ta_err_src_int";
                        if (l.domain_key == "__ta_err_lib") {
                            auto dyn = dynamic.find(bound_name(o, scope));
                            if (dyn != dynamic.end()) {
                                auto &p = dyn->second;
                                if (!p.errors.contains(path)) {
                                    std::cerr << "error: dynamic provider '" << dyn->first
                                              << "' does not export error '" << path << "'\n";
                                    return 1;
                                }
                                p.used = true;
                                pending_errors.push_back({false, path, usym, {}, &p});
                                continue;
                            }
                            if (boot) continue; // static ID already assigned
                            const LoadedObj *provider = provider_of(o, scope);
                            if (!provider) {
                                std::cerr << "error: unresolved error import '" << scope << "::" << path << "' for '"
                                          << o.id << "'\n";
                                return 1;
                            }
                            module = provider->error_module(path);
                        }
                    }
                    const bool is_public = exported && exporting_modules[module];
                    if (is_public) {
                        auto [pit, fresh] = public_error_module.try_emplace(path, module);
                        if (!fresh && pit->second != module) {
                            std::cerr << "error: modules '" << pit->second << "' and '" << module
                                      << "' both export error '" << path << "' from one library\n";
                            return 1;
                        }
                    }
                    pending_errors.push_back({is_public, path, usym, module});
                }
                continue;
            }
            if (!l.is_domain_count) {
                domain_entities[l.domain_key].insert(l.entity_key);
            }
            patches.push_back({l.domain_key, l.entity_key, usym, l.target_offset, l.is_domain_count});
        }

        const bool contribute_exports = contributes(o);
        if (contribute_exports) {
            for (const auto &e : o.exports) {
                if (e.block_name == export_name) {
                    if (export_fn_to_sym.count(e.export_fn_name)) {
                        std::cerr << "error: duplicate exported function in block '" << export_name
                                  << "': " << e.export_fn_name << "\n";
                        return 1;
                    }
                    export_fn_to_sym[e.export_fn_name] = e.elf_sym;
                }
            }
        }

        oc_args.push_back(raw_o);
        oc_args.push_back(rew_o);
        if (run_exec(oc_args) != 0) {
            std::cerr << "error: objcopy rewrite failed for " << o.path << "\n";
            return 1;
        }
        ld_args.push_back(rew_o);
    }

    uint32_t import_count = 0;
    std::vector<uint8_t> import_bytes;
    if (!encode_dynamic_imports(dynamic, import_count, import_bytes)) return 1;
    if (slot_count && !assemble_import_stubs(scratch, slot_count, ld_args)) return 1;

    // Reserve the exact TAER size before ld. Final slot indices are only
    // available once ld has laid out all of the executable's input objects.
    auto program_errors = [&](const std::vector<uint8_t> *elf, std::vector<uint8_t> &bytes) {
        if (pending_errors.empty()) return true;
        uint64_t addr = 0, size = 0;
        if (elf && !find_elf_section_addr_size(*elf, TA_SEC_ERROR_SLOTS, addr, size)) return false;
        std::vector<ta_error_key_spec_t> specs;
        for (const auto &e : pending_errors) {
            uint64_t rva = 0;
            if (elf && (!elf_find_symbol_rva(*elf, e.unique_sym, rva) ||
                        rva < addr || rva - addr >= size || (rva - addr) % 4)) return false;
            specs.push_back({TA_ERR_IMPORTED_API, e.imported->import_index, e.path.c_str(),
                             static_cast<uint32_t>((rva - addr) / 4), nullptr});
        }
        ta_buf_t buf{};
        if (ta_build_errors(specs.data(), specs.size(), &buf) != TA_OK) return false;
        bytes.assign(buf.data, buf.data + buf.len);
        ta_buf_free(&buf);
        return true;
    };
    std::vector<uint8_t> boot_errors;
    if (boot) {
        for (size_t i = 0; i < executable_errors.size(); ++i)
            startup.errors.push_back({executable_error_owners[i], executable_errors[i].declaring_module, executable_errors[i].entity_key});
        if (!program_errors(nullptr, boot_errors)) {
            std::cerr << "error: cannot encode startup errors\n";
            return 1;
        }
        if (!startup.assemble(scratch, destination, dynamic, import_bytes, boot_errors.size(), ld_args)) return 1;
    }

    /* RELRO layout: every slot section the loader patches and then seals read-only gets pages of
     * its own (page-aligned start, size rounded up to whole pages), so sealing it can never
     * leave it writable next to ordinary data or make ordinary data read-only. */
    if (!executable || boot) {
        std::string script;
        for (const char *sec : {TA_SEC_IMPORT_SLOTS, TA_SEC_ERROR_SLOTS, TA_SEC_RT_HOOKS}) {
            const bool generated = slot_count && std::string_view(sec) == TA_SEC_IMPORT_SLOTS;
            bool present = generated;
            for (const auto &o : objs) {
                uint64_t a = 0, sz = 0;
                if (find_elf_section_addr_size(o.raw, sec, a, sz) && sz != 0) {
                    if (generated) {
                        std::cerr << "error: input already contains import slots: " << o.path << '\n';
                        return 1;
                    }
                    present = true;
                    break;
                }
            }
            if (boot) {
                const std::string prefix = std::string_view(sec) == TA_SEC_IMPORT_SLOTS ? "__ta_import" :
                                           std::string_view(sec) == TA_SEC_ERROR_SLOTS ? "__ta_error" : "__ta_hook";
                script += "  HIDDEN(" + prefix + "_base = " + (present ? std::string("ADDR(") + sec + ")" : "0") + ");\n";
                script += "  HIDDEN(" + prefix + "_bytes = " + (present ? std::string("SIZEOF(") + sec + ")" : "0") + ");\n";
            }
            if (!present) continue;
            script += std::string("  ") + sec + " ALIGN(" + std::to_string(TA_RELRO_PAGE_SIZE) + ") : { KEEP(*(" +
                      sec + ")) . = ALIGN(" + std::to_string(TA_RELRO_PAGE_SIZE) + "); }\n";
        }
        if (!script.empty()) {
            const std::string script_path = (scratch / "relro.ld").string();
            std::ofstream sfs(script_path);
            sfs << "SECTIONS\n{\n" << script << "}\nINSERT AFTER .data;\n";
            if (!sfs) {
                std::cerr << "error: cannot write linker script\n";
                return 1;
            }
            sfs.close();
            ld_args.push_back("-T");
            ld_args.push_back(script_path);
        }
    }

    /* Link rewritten objects into the selected ELF image. */
    if (run_exec(ld_args) != 0) {
        std::cerr << "error: ld failed linking " << (executable ? "the executable" : "the dynamic library") << '\n';
        return 1;
    }

    std::vector<uint8_t> elf_bytes;
    if (!read_bytes(linked_image, elf_bytes)) {
        return 1;
    }

    /* Assign dense 0..N-1 per link-time ID domain and patch u64 cells in ELF */
    std::map<std::pair<std::string, std::string>, uint64_t> assigned_ids;
    std::map<std::string, uint64_t> domain_counts;
    for (const auto &[dom, ents] : domain_entities) {
        uint64_t next_id = 0;
        for (const auto &ent : ents) {
            assigned_ids[{dom, ent}] = next_id++;
        }
        domain_counts[dom] = next_id;
    }

    std::string patch_err;
    for (const auto &p : patches) {
        uint64_t val = 0;
        if (p.is_count) {
            auto cit = domain_counts.find(p.domain_key);
            val = (cit != domain_counts.end()) ? cit->second : 0;
        } else {
            val = assigned_ids.at({p.domain_key, p.entity_key});
        }
        if (!elf_patch_symbol_u64(elf_bytes, p.unique_sym, p.offset, val, patch_err)) {
            std::cerr << "error: " << patch_err << "\n";
            return 1;
        }
    }

    if (executable) {
        if (!boot_errors.empty()) {
            Elf64_Shdr sh{};
            if (!program_errors(&elf_bytes, boot_errors) ||
                !elf_find_section(elf_bytes, TA_SEC_ERRORS, sh) || sh.sh_size != boot_errors.size() ||
                sh.sh_offset > elf_bytes.size() || sh.sh_size > elf_bytes.size() - sh.sh_offset) {
                std::cerr << "error: cannot resolve program error slots\n";
                return 1;
            }
            std::memcpy(elf_bytes.data() + sh.sh_offset, boot_errors.data(), boot_errors.size());
        }
        if ((!patches.empty() || !boot_errors.empty()) && !write_bytes(linked_image, elf_bytes.data(), elf_bytes.size())) {
            std::cerr << "error: cannot write patched executable\n";
            return 1;
        }
        fs::rename(linked_image, destination, output_error);
        if (output_error) {
            std::cerr << "error: cannot publish executable: " << output_error.message() << '\n';
            return 1;
        }
        return 0;
    }

    /* Build unified TAEX (or load full typed --export-exp), .ta.manifest, .ta.bindings */
    std::vector<ta_fn_binding_t> fn_binds;
    ta_buf_t taex_buf{}, man_buf{}, bind_buf{};
    uint8_t api_hash[TA_HASH_SIZE]{};
    ta_status_t st = TA_OK;

    if (!export_exp_path.empty()) {
        std::vector<uint8_t> ebytes;
        if (!read_bytes(export_exp_path, ebytes)) {
            std::cerr << "error: cannot read --export-exp file: " << export_exp_path << "\n";
            return 1;
        }
        ta_export_view_t eview{};
        st = ta_parse_export_block(ebytes.data(), ebytes.size(), &eview);
        if (st != TA_OK) {
            std::cerr << "error: invalid --export-exp: " << ta_status_str(st) << "\n";
            return 1;
        }
        /* The typed contract must be declared by one of the exporting objects, and every function
         * it lists must be bound to that object's own export symbol. */
        const LoadedObj *cobj = nullptr;
        const OwnedContract *contract = nullptr;
        for (const auto &o : objs) {
            bool contributes = !export_from_ids.empty() ? export_from_ids.count(o.id) > 0
                                                        : provider_obj_ids.count(o.id) == 0;
            if (!contributes) continue;
            if ((contract = find_contract(o, export_name, eview.exec_api_hash)) != nullptr) {
                cobj = &o;
                break;
            }
        }
        if (!contract) {
            std::cerr << "error: --export-exp " << export_exp_path << " (api_hash "
                      << hex_str(eview.exec_api_hash, TA_HASH_SIZE) << ") is not the contract of block '"
                      << export_name << "' declared by any exporting object\n";
            ta_export_view_free(&eview);
            return 1;
        }
        for (uint32_t fi = 0; fi < eview.header.fn_count; ++fi) {
            std::string fname = pool_str(eview.strings, eview.fns[fi].name_str);
            const OwnedExportFrag *own = nullptr;
            for (const auto &e : cobj->exports) {
                if (e.block_name == export_name && e.export_fn_name == fname) { own = &e; break; }
            }
            auto eit = export_fn_to_sym.find(fname);
            if (!own || eit == export_fn_to_sym.end() || eit->second != own->elf_sym) {
                std::cerr << "error: --export-exp function '" << fname << "' is not bound to the code of '"
                          << cobj->id << "'\n";
                ta_export_view_free(&eview);
                return 1;
            }
        }
        abi_profile = eview.header.abi_profile;
        std::memcpy(api_hash, eview.exec_api_hash, TA_HASH_SIZE);
        for (uint32_t fi = 0; fi < eview.header.fn_count; ++fi) {
            std::string fname = pool_str(eview.strings, eview.fns[fi].name_str);
            auto eit = export_fn_to_sym.find(fname);
            if (eit == export_fn_to_sym.end()) {
                ta_export_view_free(&eview);
                std::cerr << "error: --export-exp function '" << fname << "' not exported by linked objects\n";
                return 1;
            }
            uint64_t rva = 0;
            if (!elf_find_symbol_rva(elf_bytes, eit->second, rva, /*globals_only=*/true)) {
                ta_export_view_free(&eview);
                std::cerr << "error: exported ELF symbol is not a unique global symbol of default visibility "
                             "in linked output: " << eit->second << "\n";
                return 1;
            }
            ta_fn_binding_t fb{};
            fb.export_idx = 0;
            fb.fn_idx = fi;
            fb.code_rva = rva;
            fn_binds.push_back(fb);
        }
        ta_export_view_free(&eview);
        taex_buf.data = static_cast<uint8_t *>(std::malloc(ebytes.size()));
        if (!taex_buf.data) { std::cerr << "error: out of memory\n"; return 1; }
        std::memcpy(taex_buf.data, ebytes.data(), ebytes.size());
        taex_buf.len = ebytes.size();
        taex_buf.cap = ebytes.size();
    } else {
        std::vector<ta_fn_spec_t> fn_specs;
        uint32_t fidx = 0;
        for (const auto &[exp_fn, elf_sym] : export_fn_to_sym) {
            uint64_t rva = 0;
            if (!elf_find_symbol_rva(elf_bytes, elf_sym, rva, /*globals_only=*/true)) {
                std::cerr << "error: exported ELF symbol is not a unique global symbol of default visibility "
                             "in linked output: " << elf_sym << "\n";
                return 1;
            }
            ta_fn_spec_t fs{};
            fs.name = exp_fn.c_str();
            fs.calling_conv = nullptr;
            fs.ret_type_id = TA_TYPE_UNIT;
            fn_specs.push_back(fs);

            ta_fn_binding_t fb{};
            fb.export_idx = 0;
            fb.fn_idx = fidx++;
            fb.code_rva = rva;
            fn_binds.push_back(fb);
        }

        ta_export_build_input_t ein{};
        ein.target_triplet = objs[0].target_triplet.c_str();
        ein.abi_profile = abi_profile.c_str();
        ein.target_cc = target_cc.c_str();
        ein.fns = fn_specs.empty() ? nullptr : fn_specs.data();
        ein.fn_count = static_cast<uint32_t>(fn_specs.size());

        st = ta_build_export_block(&ein, &taex_buf, api_hash);
        if (st != TA_OK) {
            std::cerr << "error: build TAEX failed: " << ta_status_str(st) << "\n";
            return 1;
        }
    }

    uint16_t mflags = 0;
    uint64_t init_rva = 0, fini_rva = 0;
    if (!init_sym.empty()) {
        if (!elf_find_symbol_rva(elf_bytes, init_sym, init_rva)) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: init symbol not found: " << init_sym << "\n";
            return 1;
        }
        mflags |= TA_MANIFEST_FLAG_HAS_INIT;
    }
    if (!fini_sym.empty()) {
        if (!elf_find_symbol_rva(elf_bytes, fini_sym, fini_rva)) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: fini symbol not found: " << fini_sym << "\n";
            return 1;
        }
        mflags |= TA_MANIFEST_FLAG_HAS_FINI;
    }

    std::string exp_sec = std::string(TA_SEC_EXPORT_PFX) + export_name;
    ta_manifest_export_spec_t mexp{};
    mexp.name = export_name.c_str();
    mexp.section_name = embed_export ? exp_sec.c_str() : nullptr;
    mexp.abi_profile = abi_profile.c_str();
    mexp.is_embedded = embed_export ? 1 : 0;
    std::memcpy(mexp.exec_api_hash, api_hash, TA_HASH_SIZE);

    /* Build .ta.errors ("TAER") for any declared error slots in .ta.error_slots */
    ta_buf_t err_buf{};
    uint32_t error_slot_count = 0;
    if (!pending_errors.empty()) {
        uint64_t es_addr = 0, es_size = 0;
        if (!find_elf_section_addr_size(elf_bytes, TA_SEC_ERROR_SLOTS, es_addr, es_size)) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: missing " << TA_SEC_ERROR_SLOTS << " section for declared errors\n";
            return 1;
        }
        error_slot_count = static_cast<uint32_t>(es_size / 4u);
        std::vector<ta_error_key_spec_t> especs;
        for (const auto &pe : pending_errors) {
            uint64_t sym_rva = 0;
            if (!elf_find_symbol_rva(elf_bytes, pe.unique_sym, sym_rva) ||
                sym_rva < es_addr || (sym_rva - es_addr) + 4u > es_size ||
                ((sym_rva - es_addr) % 4u) != 0) {
                ta_buf_free(&taex_buf);
                std::cerr << "error: error slot symbol out of " << TA_SEC_ERROR_SLOTS << ": " << pe.unique_sym << "\n";
                return 1;
            }
            ta_error_key_spec_t es{};
            es.kind = pe.imported ? TA_ERR_IMPORTED_API :
                      pe.is_own_export ? TA_ERR_OWN_EXPORT : TA_ERR_INTERNAL_FILE;
            es.owner_idx = pe.imported ? pe.imported->import_index : 0;
            es.path = pe.path.c_str();
            es.module = pe.module.c_str();
            es.slot_idx = static_cast<uint32_t>((sym_rva - es_addr) / 4u);
            especs.push_back(es);
        }
        st = ta_build_errors(especs.data(), static_cast<uint32_t>(especs.size()), &err_buf);
        if (st != TA_OK) {
            ta_buf_free(&taex_buf);
            std::cerr << "error: build .ta.errors failed: " << ta_status_str(st) << "\n";
            return 1;
        }
    }

    ta_manifest_build_input_t min{};
    min.flags = mflags;
    min.target_triplet = objs[0].target_triplet.c_str();
    min.library_id = lib_id.c_str();
    min.version_tag = version_tag.c_str();
    min.init_rva = init_rva;
    min.fini_rva = fini_rva;
    min.exports = &mexp;
    min.export_count = 1;
    min.import_lib_count = import_count;
    min.import_slot_count = slot_count;
    min.error_slot_count = error_slot_count;

    st = ta_build_manifest(&min, &man_buf);
    if (st == TA_OK) {
        st = ta_build_bindings(fn_binds.empty() ? nullptr : fn_binds.data(),
                               static_cast<uint32_t>(fn_binds.size()), nullptr, 0, &bind_buf);
    }
    if (st != TA_OK) {
        ta_buf_free(&taex_buf); ta_buf_free(&man_buf); ta_buf_free(&bind_buf); ta_buf_free(&err_buf);
        std::cerr << "error: build manifest/bindings failed: " << ta_status_str(st) << "\n";
        return 1;
    }

    std::vector<ElfAddedSection> added;
    added.push_back({TA_SEC_MANIFEST, 1, 0, {man_buf.data, man_buf.data + man_buf.len}});
    added.push_back({TA_SEC_BINDINGS, 1, 0, {bind_buf.data, bind_buf.data + bind_buf.len}});
    if (embed_export) {
        added.push_back({exp_sec, 1, 0, {taex_buf.data, taex_buf.data + taex_buf.len}});
    }
    if (import_count) {
        added.push_back({TA_SEC_IMPORTS, 1, 0, std::move(import_bytes)});
    }
    if (err_buf.len > 0) {
        added.push_back({TA_SEC_ERRORS, 1, 0, {err_buf.data, err_buf.data + err_buf.len}});
    }
    ta_buf_free(&taex_buf); ta_buf_free(&man_buf); ta_buf_free(&bind_buf); ta_buf_free(&err_buf);

    std::vector<uint8_t> final_tadyn;
    std::string uerr;
    if (!elf_upsert_sections(elf_bytes, added, final_tadyn, uerr)) {
        std::cerr << "error: link section embed failed: " << uerr << "\n";
        return 1;
    }

    ta_elf_verify_result_t vres{};
    st = ta_verify_tadyn_bytes(final_tadyn.data(), final_tadyn.size(), nullptr, &vres);
    if (st != TA_OK) {
        std::cerr << "error: linked .tadyn failed self-verification: " << ta_status_str(st) << "\n";
        return 1;
    }
    uint8_t phash[TA_HASH_SIZE]{};
    std::memcpy(phash, vres.payload_hash, TA_HASH_SIZE);
    ta_elf_verify_result_free(&vres);

    if (!sec_path.empty()) {
        std::vector<uint8_t> sec_bytes;
        uint8_t pk[TA_PUBKEY_SIZE]{}, sk[TA_SECKEY_SIZE]{};
        if (!read_bytes(sec_path, sec_bytes) ||
            ta_decode_seckey_file(sec_bytes.data(), sec_bytes.size(), pk, sk) != TA_OK) {
            if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
            sodium_memzero(sk, sizeof(sk));
            std::cerr << "error: invalid .tasec file\n";
            return 1;
        }
        if (!sec_bytes.empty()) sodium_memzero(sec_bytes.data(), sec_bytes.size());
        ta_sig_entry_t se{};
        se.alg = TA_SIG_ALG_ED25519;
        se.role = role;
        ta_ed25519_key_id(pk, se.key_id);
        se.timestamp_unix = static_cast<uint64_t>(std::time(nullptr));
        st = ta_ed25519_sign_artifact(phash, pk, sk, role, se.signature);
        sodium_memzero(sk, sizeof(sk));
        if (st != TA_OK) { std::cerr << "error: signing linked .tadyn failed\n"; return 1; }
        ta_buf_t sig_buf{};
        st = ta_build_sig_section(phash, &se, 1, &sig_buf);
        if (st != TA_OK) { std::cerr << "error: build .ta.sig failed\n"; return 1; }
        std::vector<uint8_t> signed_bytes;
        ElfAddedSection ssec{TA_SEC_SIG, 1, 0, {sig_buf.data, sig_buf.data + sig_buf.len}};
        ta_buf_free(&sig_buf);
        if (!elf_upsert_sections(final_tadyn, {ssec}, signed_bytes, uerr)) {
            std::cerr << "error: failed to embed .ta.sig: " << uerr << "\n";
            return 1;
        }
        final_tadyn = std::move(signed_bytes);
    }

    if (!write_bytes(out_path, final_tadyn.data(), final_tadyn.size())) {
        std::cerr << "error: cannot write linked .tadyn: " << out_path << "\n";
        return 1;
    }

    std::cout << "OK link id=" << lib_id
              << " exports=" << export_fn_to_sym.size()
              << " link_id_domains=" << domain_counts.size()
              << " payload_hash=" << hex_str(phash, TA_HASH_SIZE)
              << (sec_path.empty() ? " unsigned\n" : " signed\n");
    return 0;
}

} // namespace ta_tools
