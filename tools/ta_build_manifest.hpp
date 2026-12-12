// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: GPL-3.0-or-later

#ifndef TA_TOOLS_BUILD_MANIFEST_HPP
#define TA_TOOLS_BUILD_MANIFEST_HPP

#include "tavl.hpp"

#include <algorithm>
#include <filesystem>
#include <initializer_list>
#include <stdexcept>

namespace ta_tools::build {

using ta_comp::tavl_kind;
using ta_comp::tavl_position;
using ta_comp::tavl_value;

struct ConfigError : std::runtime_error {
    ConfigError(tavl_position position, const std::string &message)
        : std::runtime_error(message), position(position) {}

    tavl_position position;
    tavl_position previous;
    std::filesystem::path file;
    std::filesystem::path previous_file;
};

template <typename Object>
auto *find_field(Object &object, std::string_view key) {
    auto it = std::find_if(object.fields.begin(), object.fields.end(),
                           [key](const auto &field) { return field.first == key; });
    return it == object.fields.end() ? nullptr : &it->second;
}

std::string location_text(const std::filesystem::path &file, tavl_position position);
void check_keys(const tavl_value &object, std::initializer_list<std::string_view> keys,
                const std::string &where);
const std::string &require_string(const tavl_value *value, std::string_view where,
                                  tavl_position fallback = {});
const tavl_value &require_object(const tavl_value &parent, const char *key);
bool identifier(std::string_view value);
tavl_value read_manifest(const std::filesystem::path &file);
tavl_value read_source_list(const std::filesystem::path &file);

struct Platform {
    std::string triplet;
    std::string os;
    std::string arch;
};

struct ConditionContext {
    const Platform &target;
    const Platform &host;
    std::string_view profile;
};

tavl_value apply_conditions(const tavl_value &declaration, const ConditionContext &context,
                            std::string_view kind);
std::vector<const tavl_value *> profile_chain(const tavl_value &profiles, std::string_view name);
tavl_value resolve_profile(const std::vector<const tavl_value *> &chain,
                           const ConditionContext &context);
std::string profile_triplet(const std::vector<const tavl_value *> &chain);
void overlay(tavl_value &base, const tavl_value &patch);

} // namespace ta_tools::build

#endif
