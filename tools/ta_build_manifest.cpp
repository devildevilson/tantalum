// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: GPL-3.0-or-later

#include "ta_build_manifest.hpp"

#include <fstream>
#include <iterator>
#include <map>
#include <set>

namespace ta_tools::build {
namespace {

namespace fs = std::filesystem;
using ta_comp::tavl_path_kind;

tavl_path_kind path_field(std::span<const std::string_view> fields) {
    for (auto name : fields) {
        if (name == "set" || name == "params" || name == "if" || name == "args" || name == "env") {
            return tavl_path_kind::none;
        }
    }
    const auto name = fields.back();
    if (name == "sources" || name == "source_lists" || name == "inputs" || name == "outputs") {
        return tavl_path_kind::array;
    }
    if (name == "main" || name == "path" || name == "from" ||
        name == "to" || name == "into" || name == "publish" || name == "output") {
        return tavl_path_kind::scalar;
    }
    return tavl_path_kind::none;
}

std::string_view marker_table(std::string_view key) {
    if (key == "target") return "targets";
    if (key == "dep") return "deps";
    if (key == "profile") return "profiles";
    if (key == "param") return "params";
    if (key == "provider") return "providers";
    if (key == "subproject") return "subprojects";
    return {};
}

tavl_value &insert(tavl_value &table, const std::string &key, tavl_value value) {
    if (const auto *previous = find_field(table, key)) {
        ConfigError error(value.key_position, "duplicate declaration '" + key + "'");
        error.previous = previous->key_position;
        throw error;
    }
    return table.fields.emplace_back(key, std::move(value)).second;
}

tavl_value &table_for(tavl_value &root, std::string_view key, tavl_position position) {
    if (auto *table = find_field(root, key)) {
        if (table->kind != tavl_kind::object_v) {
            throw ConfigError(table->position, std::string(key) + " must be an object");
        }
        return *table;
    }
    auto table = tavl_value::make_object();
    table.position = position;
    return insert(root, std::string(key), std::move(table));
}

void merge_section(tavl_value &root, tavl_value &section) {
    check_keys(section, {"name", "targets", "deps", "profiles", "params", "providers", "seal", "override", "subprojects"},
               "section");
    const auto *section_name = find_field(section, "name");
    for (auto &[key, value] : section.fields) {
        if (key == "name") continue;
        if (key == "seal" || key == "override") {
            auto *array = find_field(root, key);
            if (!array) {
                insert(root, key, std::move(value));
                continue;
            }
            if (value.kind != tavl_kind::array_v || array->kind != tavl_kind::array_v) {
                throw ConfigError(value.position, key + " must be an array");
            }
            array->elems.insert(array->elems.end(), std::make_move_iterator(value.elems.begin()),
                                std::make_move_iterator(value.elems.end()));
            continue;
        }
        if (value.kind != tavl_kind::object_v) throw ConfigError(value.position, key + " must be an object");
        auto &table = table_for(root, key, value.position);
        for (auto &[name, declaration] : value.fields) {
            const auto qualified = key == "targets" && section_name ? section_name->str_val + "::" + name : name;
            insert(table, qualified, std::move(declaration));
        }
    }
}

tavl_value normalize(tavl_value assignments) {
    auto root = tavl_value::make_object();
    root.position = assignments.position;
    auto section = tavl_value::make_object();
    tavl_value *record = nullptr;
    std::string_view record_table;
    std::map<std::string, tavl_position> section_names;
    const auto add_section = [&](const tavl_value &value) {
        const auto &name = require_string(&value, "section name");
        if (!identifier(name)) throw ConfigError(value.position, "invalid section name '" + name + "'");
        const auto [existing, added] = section_names.emplace(name, value.position);
        if (!added) {
            ConfigError error(value.position, "duplicate section '" + name + "'");
            error.previous = existing->second;
            throw error;
        }
    };
    const bool flat = std::any_of(assignments.fields.begin(), assignments.fields.end(), [](const auto &field) {
        return field.first == "section" || !marker_table(field.first).empty();
    });
    if (!flat) {
        for (auto &[key, value] : assignments.fields) insert(root, key, std::move(value));
        auto it = std::find_if(root.fields.begin(), root.fields.end(),
                               [](const auto &field) { return field.first == "sections"; });
        if (it == root.fields.end()) return root;
        auto sections = std::move(it->second);
        root.fields.erase(it);
        if (sections.kind != tavl_kind::array_v) throw ConfigError(sections.position, "sections must be an array");
        for (auto &item : sections.elems) {
            const auto *name = find_field(item, "name");
            if (!name) throw ConfigError(item.position, "section requires a name");
            add_section(*name);
            merge_section(root, item);
        }
        return root;
    }
    for (auto &[key, value] : assignments.fields) {
        const auto table = marker_table(key);
        if (key == "section") {
            add_section(value);
            merge_section(root, section);
            section = tavl_value::make_object();
            section.position = value.position;
            insert(section, "name", value);
            record = nullptr;
        } else if (!table.empty()) {
            const auto &name = require_string(&value, key + " name");
            if (!identifier(name)) throw ConfigError(value.position, "invalid " + key + " name '" + name + "'");
            auto declaration = tavl_value::make_object();
            declaration.position = value.position;
            declaration.key_position = value.key_position;
            auto &container = section.position.line ? section : root;
            record = &insert(table_for(container, table, value.position), name, std::move(declaration));
            record_table = table;
        } else if (record) {
            if (record_table == "deps" && key == "use_target") key = "target";
            if (record_table == "deps" && key == "use_profile") key = "profile";
            if (record_table == "deps" && key == "use_subproject") key = "subproject";
            if (record_table == "subprojects" && key == "use_profile") key = "profile";
            insert(*record, key, std::move(value));
        } else {
            insert(section.position.line ? section : root, key, std::move(value));
        }
    }
    merge_section(root, section);
    return root;
}

tavl_value read_assignments(const fs::path &file) {
    if (!fs::is_regular_file(file)) throw std::runtime_error("input is not a regular file: " + file.string());
    std::ifstream stream(file, std::ios::binary);
    if (!stream) throw std::runtime_error("cannot read " + file.string());
    const std::string source((std::istreambuf_iterator<char>(stream)), {});
    if (stream.bad()) throw std::runtime_error("cannot read " + file.string());
    tavl_value document;
    std::string message;
    tavl_position position;
    if (!ta_comp::parse_tavl_assignments(source, document, message, position, path_field)) {
        throw ConfigError(position, message);
    }
    return document;
}

bool matches(const tavl_value &predicate, const ConditionContext &context) {
    if (predicate.kind != tavl_kind::object_v || predicate.fields.empty()) {
        throw ConfigError(predicate.position, "when.if must be a nonempty object");
    }
    const std::map<std::string_view, std::string_view> values{
        {"profile", context.profile}, {"triplet", context.target.triplet},
        {"os", context.target.os}, {"arch", context.target.arch},
        {"build_triplet", context.host.triplet}, {"build_os", context.host.os},
        {"build_arch", context.host.arch}};
    bool selected = true;
    for (const auto &[key, value] : predicate.fields) {
        const auto found = values.find(key);
        if (found == values.end()) throw ConfigError(value.key_position, "unsupported condition '" + key + "'");
        if (found->second.empty()) {
            throw ConfigError(value.key_position, "platform does not describe '" + key + "'");
        }
        bool match = false;
        if (value.kind == tavl_kind::array_v) {
            if (value.elems.empty()) throw ConfigError(value.position, "condition list must be nonempty");
            for (const auto &candidate : value.elems) {
                if (require_string(&candidate, "condition value") == found->second) match = true;
            }
        } else {
            match = require_string(&value, "condition value") == found->second;
        }
        selected = selected && match;
    }
    return selected;
}

} // namespace

std::string location_text(const fs::path &file, tavl_position position) {
    auto text = file.string();
    if (position.line) {
        text += ':' + std::to_string(position.line);
        if (position.column) text += ':' + std::to_string(position.column);
    }
    return text;
}

void check_keys(const tavl_value &object, std::initializer_list<std::string_view> keys,
                const std::string &where) {
    if (object.kind != tavl_kind::object_v) throw ConfigError(object.position, where + " must be an object");
    for (const auto &[key, value] : object.fields) {
        if (std::find(keys.begin(), keys.end(), key) == keys.end()) {
            throw ConfigError(value.key_position, "unsupported key " + where + "." + key);
        }
    }
}

const std::string &require_string(const tavl_value *value, std::string_view where,
                                  tavl_position fallback) {
    if (!value || value->kind != tavl_kind::str_v || value->str_val.empty() ||
        value->str_val.find('\0') != std::string::npos) {
        throw ConfigError(value ? value->position : fallback, std::string(where) + " must be a nonempty string");
    }
    return value->str_val;
}

const tavl_value &require_object(const tavl_value &parent, const char *key) {
    const auto *value = find_field(parent, key);
    if (!value || value->kind != tavl_kind::object_v || value->fields.empty()) {
        throw ConfigError(value ? value->position : parent.position, std::string(key) + " must be a nonempty object");
    }
    return *value;
}

bool identifier(std::string_view value) {
    constexpr std::string_view first = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_";
    constexpr std::string_view rest = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_0123456789";
    return !value.empty() && first.find(value.front()) != std::string_view::npos &&
           value.find_first_not_of(rest) == std::string_view::npos;
}

tavl_value read_manifest(const fs::path &file) {
    return normalize(read_assignments(file));
}

tavl_value read_source_list(const fs::path &file) {
    try {
        auto list = read_assignments(file);
        check_keys(list, {"sources"}, "source list");
        if (list.fields.size() != 1) throw ConfigError(list.position, "source list requires exactly one sources field");
        return list;
    } catch (ConfigError &error) {
        error.file = file;
        throw;
    }
}

void overlay(tavl_value &base, const tavl_value &patch) {
    for (const auto &[key, value] : patch.fields) {
        if (auto *old = find_field(base, key)) {
            if (old->kind == tavl_kind::object_v && value.kind == tavl_kind::object_v) overlay(*old, value);
            else *old = value;
        } else {
            base.fields.emplace_back(key, value);
        }
    }
}

tavl_value apply_conditions(const tavl_value &declaration, const ConditionContext &context,
                            std::string_view kind) {
    auto result = declaration;
    const auto *rules = find_field(declaration, "when");
    if (!rules) return result;
    if (rules->kind != tavl_kind::array_v) throw ConfigError(rules->position, "when must be an array");
    for (const auto &rule : rules->elems) {
        check_keys(rule, {"if", "apply", "append"}, "when");
        const auto *predicate = find_field(rule, "if");
        const auto *apply = find_field(rule, "apply");
        const auto *append = find_field(rule, "append");
        if (!predicate || (!apply && !append)) {
            throw ConfigError(rule.position, "when requires if and at least one of apply and append");
        }
        const bool selected = matches(*predicate, context);
        if (apply) {
            if (kind == "profile") {
                check_keys(*apply, {"opt", "debug_info", "lto", "set", "deps", "providers", "seal", "program"},
                           "when.apply");
                if (const auto *program = find_field(*apply, "program")) {
                    check_keys(*program, {"runtime", "sanitize", "abi"}, "when.apply.program");
                }
            } else if (kind == "steps") {
                check_keys(*apply, {"enabled", "steps"}, "when.apply");
            } else if (kind == "group") {
                check_keys(*apply, {"enabled", "members"}, "when.apply");
            } else {
                check_keys(*apply, {"sources", "source_lists", "generated_sources", "deps", "runtime_deps", "prebuild", "postbuild",
                                    "enabled", "opt", "debug_info", "lto", "set", "entry", "exports", "forms"},
                           "when.apply");
            }
            if (selected) overlay(result, *apply);
        }
        if (append) {
            if (kind == "profile" || kind == "steps" || kind == "group") {
                throw ConfigError(append->key_position, "when.append is only supported for executable and library targets");
            }
            check_keys(*append, {"sources", "source_lists", "generated_sources", "deps", "runtime_deps", "prebuild", "postbuild"},
                       "when.append");
            for (const auto &[name, additions] : append->fields) {
                if (additions.kind != tavl_kind::array_v) {
                    throw ConfigError(additions.position, "when.append." + name + " must be an array");
                }
                if (!selected) continue;
                if (auto *existing = find_field(result, name)) {
                    if (existing->kind != tavl_kind::array_v) {
                        throw ConfigError(existing->position, name + " must be an array");
                    }
                    existing->elems.insert(existing->elems.end(), additions.elems.begin(), additions.elems.end());
                } else {
                    result.fields.emplace_back(name, additions);
                }
            }
        }
    }
    result.fields.erase(std::remove_if(result.fields.begin(), result.fields.end(),
                                       [](const auto &field) { return field.first == "when"; }),
                        result.fields.end());
    return result;
}

std::vector<const tavl_value *> profile_chain(const tavl_value &profiles, std::string_view name) {
    std::vector<const tavl_value *> chain;
    std::set<std::string_view> seen;
    const tavl_value *edge = nullptr;
    while (true) {
        if (!seen.insert(name).second) throw ConfigError(edge->position, "profile inheritance cycle at " + std::string(name));
        const auto *profile = find_field(profiles, name);
        if (!profile) {
            throw ConfigError(edge ? edge->position : profiles.position, "unknown profile: " + std::string(name));
        }
        check_keys(*profile, {"base", "opt", "debug_info", "lto", "set", "deps", "providers", "seal", "program", "when"},
                   "profiles." + std::string(name));
        if (const auto *program = find_field(*profile, "program")) {
            check_keys(*program, {"triplet", "runtime", "sanitize", "abi"}, "program");
        }
        chain.push_back(profile);
        edge = find_field(*profile, "base");
        if (!edge) break;
        name = require_string(edge, "base profile");
    }
    std::reverse(chain.begin(), chain.end());
    return chain;
}

tavl_value resolve_profile(const std::vector<const tavl_value *> &chain,
                           const ConditionContext &context) {
    auto result = tavl_value::make_object();
    for (const auto *profile : chain) {
        auto level = apply_conditions(*profile, context, "profile");
        // An append is only legal on a target, so this level is independent of its base.
        overlay(result, level);
    }
    return result;
}

std::string profile_triplet(const std::vector<const tavl_value *> &chain) {
    for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
        if (const auto *program = find_field(**it, "program")) {
            if (const auto *triplet = find_field(*program, "triplet")) {
                return require_string(triplet, "program.triplet");
            }
        }
    }
    return "linux-x86_64-v1";
}

} // namespace ta_tools::build
