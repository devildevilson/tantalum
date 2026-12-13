// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: GPL-3.0-or-later
#include "ta_startup.hpp"
#include "ta_process.hpp"
#include "ta_packer.hpp"
#include "ta_runtime/format.h"
#include "../runtime/boot/boot.h"

#include <cstddef>
#include <cstring>
#include <string_view>
#include <fstream>
#include <iostream>
#include <span>

namespace ta_tools {
namespace {
namespace fs = std::filesystem;

std::string string_at(const ta_strpool_view_t &pool, uint32_t index) {
    ta_str_slice_t text{};
    ta_strpool_get(&pool, index, &text);
    return {text.ptr, text.len};
}

struct Edge {
    std::string alias, block;
    size_t provider;
};

struct Image {
    std::string path, id;
    std::vector<Edge> edges;
};

// Providers are explicitly supplied by the root, including transitive imports.
// Reuse the same node for all blocks and aliases of an image.
struct Graph {
    const DynamicProviders &providers;
    const fs::path directory;
    std::vector<Image> images;
    std::map<std::string, size_t> indices;
    std::set<std::string> visiting;

    bool resolve(const std::vector<uint8_t> &bytes, std::vector<Edge> &edges) {
        if (bytes.empty()) return true;
        ta_imports_view_t imports{};
        auto st = ta_parse_imports(bytes.data(), bytes.size(), &imports);
        if (st != TA_OK) {
            std::cerr << "error: invalid startup imports: " << ta_status_str(st) << '\n';
            return false;
        }
        bool ok = true;
        for (uint32_t i = 0; i < imports.header.lib_count && ok; ++i) {
            const auto &lib = imports.libs[i];
            const auto alias = string_at(imports.strings, lib.alias_str);
            const auto block = string_at(imports.strings, lib.block_str);
            auto found = providers.find(alias);
            if (found == providers.end()) {
                std::cerr << "error: missing startup provider '" << alias << "' for block " << block << '\n';
                ok = false;
                break;
            }
            const auto &p = found->second;
            bool matches = true;
            if (lib.policy_kind == TA_POLICY_EXACT_PAYLOAD_HASH) {
                matches = false;
                for (uint32_t j = 0; j < lib.exact_hash_cnt; ++j) {
                    const auto offset = (size_t(lib.exact_hash_off) + j) * TA_HASH_SIZE;
                    if (!std::memcmp(imports.exact_hashes + offset, p.payload_hash, TA_HASH_SIZE)) matches = true;
                }
            } else if (lib.policy_kind == TA_POLICY_PUBLISHER_ONLY && lib.required_lib_id) {
                matches = p.library_id == string_at(imports.strings, lib.required_lib_id);
            }
            if (!matches || block != p.block || std::memcmp(lib.expected_api_hash, p.api_hash, TA_HASH_SIZE)) {
                std::cerr << "error: incompatible startup provider '" << alias << "'\n";
                ok = false;
                break;
            }
            auto path = fs::absolute(p.path).lexically_normal().lexically_relative(directory).generic_string();
            if (path.empty() || path == "." || !visiting.insert(p.library_id).second) {
                std::cerr << "error: invalid path or startup dependency cycle at " << p.library_id << '\n';
                ok = false;
                break;
            }
            if (!indices.contains(p.library_id)) {
                Image image{path, p.library_id, {}};
                ok = resolve(p.imports, image.edges);
                if (!ok) break;
                indices.emplace(p.library_id, images.size());
                images.push_back(std::move(image));
            }
            visiting.erase(p.library_id);
            const auto index = indices.at(p.library_id);
            if (images[index].path != path) {
                std::cerr << "error: multiple startup paths for " << p.library_id << '\n';
                ok = false;
                break;
            }
            edges.push_back({alias, block, index});
        }
        ta_imports_view_free(&imports);
        return ok;
    }
};

// Only internal labels and numbers enter the assembler. Paths and identifiers
// are emitted as data and cannot introduce assembly directives.
void emit_bytes(std::ostream &out, std::span<const uint8_t> bytes) {
    for (size_t i = 0; i < bytes.size(); ++i)
        out << (i % 24 == 0 ? "\n.byte " : ",") << unsigned(bytes[i]);
    out << '\n';
}

// Native v0 handoff for the non-PIE Linux x86-64 bootstrap. Addresses are
// resolved by ld. Keep the layout checked against the C consumer.
static_assert(sizeof(ta_context_edge_t) == 24 && sizeof(ta_context_image_t) == 40);
static_assert(sizeof(ta_static_error_t) == 32 && sizeof(ta_program_image_t) == 112);
static_assert(offsetof(ta_boot_plan_t, program) == 16 && offsetof(ta_boot_plan_t, roots) == 128 &&
              sizeof(ta_boot_plan_t) == 168);
} // namespace

// Never dereference a pointer from the executable. Resolve virtual addresses
// only inside the file-backed startup section of this ABI.
bool inspect_startup(const std::vector<uint8_t> &bytes) {
    Elf64_Shdr sh{};
    const auto data = elf_section_data(bytes, ".ta.startup");
    if (data.size() < sizeof(ta_boot_plan_t) || !elf_find_section(bytes, ".ta.startup", sh)) return false;
    auto word = [&](size_t offset) {
        uint64_t value;
        std::memcpy(&value, data.data() + offset, sizeof(value));
        return value;
    };
    auto text = [&](uint64_t address) -> std::string_view {
        if (address < sh.sh_addr || address - sh.sh_addr >= data.size()) return {};
        const size_t offset = address - sh.sh_addr;
        const char *start = reinterpret_cast<const char *>(data.data() + offset);
        const char *end = static_cast<const char *>(std::memchr(start, 0, data.size() - offset));
        if (!end) return {};
        return {start, size_t(end - start)};
    };
    const auto base = word(offsetof(ta_boot_plan_t, images));
    const auto count = word(offsetof(ta_boot_plan_t, image_count));
    if (!count || base < sh.sh_addr || base - sh.sh_addr >= data.size() ||
        count > (data.size() - (base - sh.sh_addr)) / sizeof(ta_context_image_t)) return false;
    std::cout << "Artifact:     taexe (C bootstrap)\nStartup libraries (" << count << "):\n";
    for (size_t i = 0; i < count; ++i) {
        const size_t pos = base - sh.sh_addr + i * sizeof(ta_context_image_t);
        const auto path = text(word(pos + offsetof(ta_context_image_t, path)));
        const auto id = text(word(pos + offsetof(ta_context_image_t, library_id)));
        if (path.empty() || id.empty()) return false;
        std::cout << "  [" << i << "] " << id << "  " << path << '\n';
    }
    return true;
}

bool Startup::assemble(const fs::path &scratch, const fs::path &destination,
                       const DynamicProviders &providers, const std::vector<uint8_t> &imports,
                       size_t error_bytes, std::vector<std::string> &ld_args) const {
    Graph graph{providers, destination.parent_path().lexically_normal(), {}, {}, {}};
    std::vector<Edge> main_edges;
    if (!graph.resolve(imports, main_edges)) return false;
    if (main_edges.empty()) {
        std::cerr << "error: no imports bound to --provider-dyn\n";
        return false;
    }
    const auto source = scratch / "startup.s";
    const auto object = scratch / "startup.o";
    std::ofstream out(source);
    out << ".section .ta.trust_anchor,\"a\",@progbits\n.Lroots:";
    emit_bytes(out, roots);
    for (size_t i = 0; i < documents.size(); ++i) {
        out << ".Ldoc" << i << ":";
        emit_bytes(out, documents[i]);
    }
    out << ".p2align 3\n.Ldocs:\n";
    for (size_t i = 0; i < documents.size(); ++i) out << ".quad .Ldoc" << i << '\n';
    out << ".Llengths:\n";
    for (const auto &doc : documents) out << ".quad " << doc.size() << '\n';

    out << ".section " TA_SEC_IMPORTS ",\"a\",@progbits\n.Limports:";
    emit_bytes(out, imports);
    if (error_bytes)
        out << ".section " TA_SEC_ERRORS ",\"a\",@progbits\n.Lerrors: .zero " << error_bytes << '\n';

    out << ".section .ta.startup,\"a\",@progbits\n.p2align 3\n"
           ".globl __ta_boot_plan\n.hidden __ta_boot_plan\n__ta_boot_plan:\n"
           ".quad .Limages," << graph.images.size() << "\n"
           ".quad .Lmain_edges," << main_edges.size() << "\n"
           ".quad .Limports," << imports.size() << "\n"
           ".quad " << (error_bytes ? ".Lerrors" : "0") << ',' << error_bytes << "\n"
           ".quad __ta_import_base,__ta_import_bytes,__ta_error_base,__ta_error_bytes\n"
           ".quad __ta_hook_base,__ta_hook_bytes,.Lstatic_errors," << errors.size() << "\n"
           ".quad .Lroots," << roots.size() / TA_PUBKEY_SIZE << ",.Ldocs,.Llengths," << documents.size() << '\n';

    std::map<std::string, size_t> strings;
    auto str = [&](const std::string &value) {
        const auto it = strings.try_emplace(value, strings.size()).first;
        return ".Lstr" + std::to_string(it->second);
    };
    out << ".Limages:\n";
    for (size_t i = 0; i < graph.images.size(); ++i) {
        const auto &image = graph.images[i];
        out << ".quad " << str(image.path) << ',' << str(image.id) << ",0,.Ledges"
            << i << ',' << image.edges.size() << '\n';
    }
    auto emit_edges = [&](const auto &edges) {
        for (const auto &e : edges)
            out << ".quad " << str(e.alias) << ',' << str(e.block) << ',' << e.provider << '\n';
    };
    out << ".Lmain_edges:\n";
    emit_edges(main_edges);
    for (size_t i = 0; i < graph.images.size(); ++i) {
        out << ".Ledges" << i << ":\n";
        emit_edges(graph.images[i].edges);
    }
    out << ".Lstatic_errors:\n";
    for (const auto &[owner, module, path] : errors)
        out << ".quad " << str(module + " " + path) << ',' << str(owner) << ',' << str(path) << ',' << str(module) << '\n';
    for (const auto &[value, id] : strings) {
        out << ".Lstr" << id << ":";
        emit_bytes(out, {reinterpret_cast<const uint8_t *>(value.c_str()), value.size() + 1});
    }
    out << ".section .note.GNU-stack,\"\",@progbits\n";
    out.close();
    if (!out || run_exec({"as", "--64", "-o", object.string(), source.string()}) != 0) {
        std::cerr << "error: cannot assemble startup plan\n";
        return false;
    }
    ld_args.push_back(object.string());
    ld_args.push_back(archive.string());
    return true;
}

} // namespace ta_tools
