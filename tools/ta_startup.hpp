// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: GPL-3.0-or-later
#ifndef TA_TOOLS_STARTUP_HPP
#define TA_TOOLS_STARTUP_HPP

#include "ta/format_v0.h"
#include <cstddef>
#include <filesystem>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace ta_tools {

struct DynamicProvider {
    std::string path, block, library_id;
    uint8_t api_hash[TA_HASH_SIZE]{};
    uint8_t payload_hash[TA_HASH_SIZE]{};
    uint8_t policy = TA_POLICY_EXACT_PAYLOAD_HASH;
    std::vector<std::string> functions;
    std::set<std::string> errors;
    std::map<uint32_t, uint32_t> slots; // fn_idx -> slot_idx
    bool used = false; // includes imports of errors only
    uint32_t import_index = 0;
    std::vector<uint8_t> imports;
};

using DynamicProviders = std::map<std::string, DynamicProvider>;

bool inspect_startup(const std::vector<uint8_t> &bytes);

struct Startup {
    std::vector<uint8_t> roots;
    std::vector<std::vector<uint8_t>> documents;
    struct Error { std::string owner, module, path; };
    std::vector<Error> errors; // in ID order
    std::filesystem::path archive;

    bool assemble(const std::filesystem::path &scratch, const std::filesystem::path &destination,
                  const DynamicProviders &providers, const std::vector<uint8_t> &imports,
                  size_t error_bytes, std::vector<std::string> &ld_args) const;
};

} // namespace ta_tools
#endif
