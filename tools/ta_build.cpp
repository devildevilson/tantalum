// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: GPL-3.0-or-later

#include "ta_build.hpp"
#include "ta_build_manifest.hpp"
#include "ta_process.hpp"

#include <algorithm>
#include <cerrno>
#include <charconv>
#include <deque>
#include <filesystem>
#include <fstream>
#include <initializer_list>
#include <iostream>
#include <iterator>
#include <map>
#include <queue>
#include <set>
#include <stdexcept>
#include <string_view>
#include <sys/wait.h>
#include <tuple>
#include <optional>

namespace ta_tools {
namespace {

namespace fs = std::filesystem;
using namespace build;

constexpr char target_triplet[] = "linux-x86_64-v1";
constexpr char driver[] = "/proc/self/exe";

fs::path copy_destination(const std::string &name) {
    const fs::path path(name);
    if (path.is_absolute() || !path.has_filename() || path.filename() == "." ||
        std::find(path.begin(), path.end(), fs::path("..")) != path.end()) {
        throw std::runtime_error("copy.to must name a file relative to the profile output directory: " + name);
    }
    return path.lexically_normal();
}

struct Dependency {
    size_t target;
    std::string block;
    tavl_position position;
    std::string alias;
    bool runtime = false; // staged only, not a binary import
    bool dynamic = false; // selected library form
};

struct LocatedPath {
    fs::path path;
    fs::path file;
    tavl_position position;
};

struct Project {
    fs::path manifest;
    std::string mount;
    std::string profile;
    std::string default_profile;
    tavl_value document;
    tavl_value settings;
};

fs::path namespace_path(std::string_view name) {
    fs::path result;
    while (!name.empty()) {
        const auto separator = name.find("::");
        result /= name.substr(0, separator);
        if (separator == std::string_view::npos) break;
        name.remove_prefix(separator + 2);
    }
    return result;
}

std::string qualified(std::string_view parent, std::string_view name) {
    return parent.empty() ? std::string(name) : std::string(parent) + "::" + std::string(name);
}

struct Target {
    std::string name;
    std::string local_name;
    std::string section;
    std::string short_name;
    std::string output_name;
    const Project *project = nullptr;
    std::string module;
    std::string entry = "main";
    std::string opt;
    bool enabled = true;
    bool executable = false;
    bool static_library = false;
    bool dynamic_library = false;
    bool steps_only = false;
    bool group = false;
    tavl_position position;
    std::vector<LocatedPath> sources;
    std::vector<LocatedPath> source_lists;
    std::vector<std::string> exports;
    std::vector<Dependency> deps;
    tavl_value config;
    std::vector<std::string> defines;

    fs::path output_scope() const {
        auto path = namespace_path(project->mount);
        if (!section.empty()) path /= section;
        return path;
    }
    fs::path executable_path() const { return output_scope() / "bin" / target_triplet / output_name; }
    fs::path library_path(const char *suffix) const { return output_scope() / "lib" / target_triplet / (output_name + suffix); }
    fs::path contract_path(const std::string &block) const {
        return output_scope() / "exp" / target_triplet / short_name / (block + ".taexp");
    }
    std::string link_id() const { return executable ? namespace_path(name).generic_string() : module; }
};

struct Copy {
    fs::path source;
    fs::path output;
};

struct Action {
    std::string label;
    std::vector<std::string> command;
    std::vector<size_t> inputs;
    tavl_position position{};
    std::string target{};
    std::optional<Copy> copy{};
    std::vector<Copy> copies{};
    fs::path cwd{};
    std::vector<std::pair<std::string, std::string>> environment{};
    std::vector<fs::path> outputs{};
    std::vector<LocatedPath> source_rules{};
    tavl_position hook_position{};
    fs::path manifest{};
    fs::path hook_manifest{};
    std::string profile{};
};

void run_actions(const std::vector<Action> &actions, unsigned jobs, const fs::path &manifest,
                 const fs::path &work, const std::string &profile) {
    std::vector<size_t> pending(actions.size());
    std::vector<std::vector<size_t>> consumers(actions.size());
    std::queue<size_t> ready;
    for (size_t i = 0; i < actions.size(); ++i) {
        pending[i] = actions[i].inputs.size();
        if (pending[i] == 0) ready.push(i);
        for (const auto input : actions[i].inputs) consumers[input].push_back(i);
    }

    std::map<pid_t, size_t> running;
    bool failed = false;
    size_t finished = 0;
    const auto report = [&](const Action &action, const std::string &reason, const LocatedPath *source = nullptr) {
        const auto &config = action.manifest.empty() ? manifest : action.manifest;
        const auto where = source ? location_text(source->file.empty() ? config : source->file, source->position)
                                  : location_text(config, action.position);
        std::cerr << where << (source ? ": note: " : ": error: ") << action.label
                  << " failed: " << reason << '\n';
        if (action.hook_position.line) {
            std::cerr << location_text(action.hook_manifest, action.hook_position) << ": note: step selected here\n";
        }
        std::cerr << "note: target '" << action.target << "' ("
                  << (action.profile.empty() ? profile : action.profile) << ", " << target_triplet << ")\n";
        failed = true;
    };
    const auto finish = [&](size_t index) {
        ++finished;
        for (const auto consumer : consumers[index]) {
            if (--pending[consumer] == 0) ready.push(consumer);
        }
    };
    const auto log_file = [&](size_t index) { return work / ("action-" + std::to_string(index) + ".log"); };
    while (!ready.empty() || !running.empty()) {
        while (!failed && !ready.empty() && running.size() < jobs) {
            const auto index = ready.front();
            ready.pop();
            const auto &action = actions[index];
            std::cout << action.label << '\n' << std::flush;
            if (action.copy) {
                std::error_code error;
                fs::copy_file(action.copy->source, action.copy->output, error);
                if (error) report(action, action.copy->source.string() + ": " + error.message());
                else finish(index);
                continue;
            }
            if (action.command.empty()) {
                for (const auto &copy : action.copies) {
                    std::error_code error;
                    fs::copy_file(copy.source, copy.output, error);
                    if (error) {
                        report(action, copy.source.string() + ": " + error.message());
                        break;
                    }
                }
                if (!failed) finish(index);
                continue;
            }
            const auto pid = spawn_exec(action.command, action.cwd, log_file(index), action.environment);
            if (pid < 0) report(action, "cannot start process: " + std::generic_category().message(errno));
            else running.emplace(pid, index);
        }
        if (running.empty()) break;

        int status = 0;
        pid_t pid;
        do {
            pid = ::waitpid(-1, &status, 0);
        } while (pid < 0 && errno == EINTR);
        if (pid < 0) throw std::runtime_error("cannot wait for build jobs");
        const auto index = running.at(pid);
        const auto &action = actions[index];
        running.erase(pid);
        std::ifstream diagnostics(log_file(index), std::ios::binary);
        const LocatedPath *source = nullptr;
        for (std::string line; std::getline(diagnostics, line);) {
            std::cerr << line << '\n';
            if (source) continue;
            for (const auto &location : action.source_rules) {
                if (line.starts_with(location.path.string() + ':')) {
                    source = &location;
                    break;
                }
            }
        }
        if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
            if (WIFSIGNALED(status)) report(action, "terminated by signal " + std::to_string(WTERMSIG(status)), source);
            else report(action, "exit status " + std::to_string(WEXITSTATUS(status)), source);
            continue;
        }
        const auto missing = std::find_if(action.outputs.begin(), action.outputs.end(), [](const auto &path) {
            std::error_code error;
            return !fs::is_regular_file(path, error);
        });
        if (missing != action.outputs.end()) {
            report(action, "did not produce " + missing->filename().string());
            continue;
        }
        finish(index);
    }
    if (failed) throw std::runtime_error("build stopped after a failed action");
    if (finished != actions.size()) {
        const auto stalled = std::find_if(pending.begin(), pending.end(), [](size_t n) { return n != 0; });
        const auto &action = actions[stalled - pending.begin()];
        throw ConfigError(action.position, "dependency cycle blocks " + action.label);
    }
}

// Preserve the declared order while visiting a shared dependency only once.
std::vector<size_t> dependency_closure(const std::vector<Target> &targets, std::vector<size_t> ordered) {
    std::set<size_t> seen(ordered.begin(), ordered.end());
    for (size_t i = 0; i < ordered.size(); ++i) {
        for (const auto &dep : targets[ordered[i]].deps) {
            if (!dep.dynamic && seen.insert(dep.target).second) ordered.push_back(dep.target);
        }
    }
    return ordered;
}

std::vector<std::string> string_list(const tavl_value *value, const std::string &where) {
    if (!value) return {};
    if (value->kind != tavl_kind::array_v) throw ConfigError(value->position, where + " must be an array");
    std::vector<std::string> result;
    for (const auto &item : value->elems) result.push_back(require_string(&item, where + " entry"));
    return result;
}

std::string opt_flag(const tavl_value *value) {
    if (!value) return "-O0";
    if (value->kind != tavl_kind::int_v || value->int_val < 0 || value->int_val > 3) {
        throw ConfigError(value->position, "opt must be an integer from 0 to 3");
    }
    return "-O" + std::to_string(value->int_val);
}

void check_backend_options(const tavl_value &settings) {
    if (const auto *debug = find_field(settings, "debug_info")) {
        if (require_string(debug, "debug_info") != "none") {
            throw ConfigError(debug->position, "debug_info requires compiler support");
        }
    }
    if (const auto *lto = find_field(settings, "lto")) {
        if (require_string(lto, "lto") != "off") {
            throw ConfigError(lto->position, "LTO is not supported by this build driver");
        }
    }
}

void add_paths(std::vector<LocatedPath> &paths, const tavl_value *values,
               const fs::path &file, std::string_view field) {
    if (!values) return;
    if (values->kind != tavl_kind::array_v) {
        ConfigError error(values->position, std::string(field) + " must be an array");
        error.file = file;
        throw error;
    }
    for (const auto &value : values->elems) {
        try {
            paths.push_back({file.parent_path() / require_string(&value, std::string(field)),
                             file, value.position});
        } catch (ConfigError &error) {
            error.file = file;
            throw;
        }
    }
}

void read_targets(std::vector<Target> &targets, const Project &project, const ConditionContext &context) {
    const auto *table = find_field(project.document, "targets");
    if (!table) return;
    if (table->kind != tavl_kind::object_v) throw ConfigError(table->position, "targets must be an object");
    const auto &manifest = project.manifest;
    const auto &profile = project.settings;
    for (const auto &[name, declaration] : table->fields) {
        Target target;
        const auto separator = name.find("::");
        if (separator != std::string::npos) target.section = name.substr(0, separator);
        target.short_name = separator == std::string::npos ? name : name.substr(separator + 2);
        target.name = qualified(project.mount, name);
        target.local_name = name;
        target.output_name = target.short_name;
        target.module = target.short_name;
        target.project = &project;
        target.position = declaration.key_position;
        const std::string where = "targets." + name;
        if (!identifier(target.short_name) || (!target.section.empty() && !identifier(target.section))) {
            throw ConfigError(target.position, "invalid target name '" + name + "'");
        }
        if (declaration.kind != tavl_kind::object_v) {
            throw ConfigError(declaration.position, where + " must be an object");
        }
        const auto kind = require_string(find_field(declaration, "kind"), where + ".kind", target.position);
        target.config = apply_conditions(declaration, context, kind);
        const auto &config = target.config;
        if (const auto *enabled = find_field(config, "enabled")) {
            if (enabled->kind != tavl_kind::bool_v) throw ConfigError(enabled->position, "enabled must be a bool");
            target.enabled = enabled->bool_val;
        }
        target.executable = kind == "exe";
        target.steps_only = kind == "steps";
        target.group = kind == "group";
        if (target.steps_only) {
            check_keys(config, {"kind", "enabled", "steps"}, where);
        } else if (target.group) {
            check_keys(config, {"kind", "enabled", "members"}, where);
        } else if (target.executable) {
            check_keys(config, {"kind", "enabled", "entry", "sources", "source_lists", "generated_sources",
                                "deps", "runtime_deps", "output_name", "opt", "debug_info", "lto", "set", "prebuild", "postbuild"}, where);
            if (const auto *entry = find_field(config, "entry")) {
                target.entry = require_string(entry, where + ".entry");
            }
        } else if (kind == "lib") {
            check_keys(config, {"kind", "enabled", "module", "sources", "source_lists", "generated_sources",
                                "exports", "forms", "deps", "runtime_deps", "output_name", "opt", "debug_info", "lto", "set", "prebuild", "postbuild"},
                       where);
            if (const auto *module = find_field(config, "module")) target.module = require_string(module, where + ".module");
            target.exports = string_list(find_field(config, "exports"), where + ".exports");
            std::set<std::string> names;
            for (const auto &block : target.exports) {
                if (!identifier(block) || !names.insert(block).second) {
                    throw ConfigError(target.position, where + ".exports contains an invalid or duplicate block: " + block);
                }
            }
            if (target.exports.empty()) throw ConfigError(target.position, where + ".exports must name at least one block");

            const auto *forms = find_field(config, "forms");
            auto allowed = forms ? string_list(forms, where + ".forms")
                                 : std::vector<std::string>{"static", "dynamic"};
            for (const auto &form : allowed) {
                if (form == "static" && !target.static_library) target.static_library = true;
                else if (form == "dynamic" && !target.dynamic_library) target.dynamic_library = true;
                else throw ConfigError(forms->position, where + ".forms contains an invalid or duplicate form: " + form);
            }
            if (allowed.empty()) throw ConfigError(forms->position, where + ".forms must name at least one form");
            if (target.dynamic_library && target.exports.size() != 1) {
                throw ConfigError(target.position, where + " requires one export block for the current .tadyn linker");
            }
        } else {
            throw ConfigError(target.position, where + ".kind must be exe, lib, steps or group");
        }
        if (const auto *output = find_field(config, "output_name")) {
            target.output_name = require_string(output, "output_name");
            if (target.output_name == "." || target.output_name == ".." ||
                target.output_name.find_first_of("/\\") != std::string::npos) {
                throw ConfigError(output->position, "output_name must be a single filename stem");
            }
        }
        add_paths(target.sources, find_field(config, "sources"), manifest, where + ".sources");
        add_paths(target.source_lists, find_field(config, "source_lists"), manifest, where + ".source_lists");
        const auto *opt = find_field(config, "opt");
        target.opt = opt_flag(opt ? opt : find_field(profile, "opt"));
        targets.push_back(std::move(target));
    }
}

std::optional<size_t> find_target(const std::vector<Target> &targets, std::string_view mount,
                                  std::string_view section, std::string_view reference,
                                  tavl_position position) {
    const auto match = [&](std::string_view local_name) -> std::optional<size_t> {
        const auto name = qualified(mount, local_name);
        for (size_t index = 0; index < targets.size(); ++index) {
            if (targets[index].name == name) return index;
        }
        return {};
    };
    if (reference.find("::") != std::string_view::npos) return match(reference);
    if (!section.empty()) {
        if (auto scoped = match(qualified(section, reference))) return scoped;
    }
    if (auto direct = match(reference)) return direct;
    std::optional<size_t> found;
    for (size_t index = 0; index < targets.size(); ++index) {
        const auto &target = targets[index];
        if (target.project->mount != mount || target.short_name != reference) continue;
        if (found) throw ConfigError(position, "ambiguous target '" + std::string(reference) + "'; qualify its section");
        found = index;
    }
    return found;
}

size_t lookup_target(const std::vector<Target> &targets, const tavl_value &name, const Target &context) {
    const auto &text = require_string(&name, "target reference");
    const auto found = find_target(targets, context.project->mount, context.section, text, name.position);
    if (!found) throw ConfigError(name.position, "unknown target '" + text + "'");
    if (!targets[*found].enabled) throw ConfigError(name.position, "target '" + text + "' is disabled");
    return *found;
}

const tavl_value *dependency_declaration(const Project &project, std::string_view name) {
    if (const auto *deps = find_field(project.document, "deps")) return find_field(*deps, name);
    return nullptr;
}

void resolve_dependencies(std::vector<Target> &targets, size_t index) {
    auto &target = targets[index];
    std::set<std::pair<size_t, bool>> seen;
    for (const char *field : {"deps", "runtime_deps"}) {
        const auto *entries = find_field(target.config, field);
        if (!entries) continue;
        const bool runtime = std::string_view(field) == "runtime_deps";
        const std::string where = "targets." + target.name + "." + field;
        if (entries->kind != tavl_kind::array_v) throw ConfigError(entries->position, where + " must be an array");
        for (const auto &entry : entries->elems) {
            std::string name;
            std::string block;
            const tavl_value *link = nullptr;
            bool dynamic = runtime;
            auto select_form = [&](const tavl_value *value) {
                const auto &form = require_string(value, "dependency link");
                if (form != "dynamic" && (runtime || form != "static"))
                    throw ConfigError(value->position, runtime ? "runtime_deps require dynamic" : "link must be static or dynamic");
                dynamic = form == "dynamic";
            };
            if (entry.kind == tavl_kind::object_v) {
                check_keys(entry, {"name", "block", "link"}, where);
                name = require_string(find_field(entry, "name"), where + ".name", entry.position);
                if (const auto *value = find_field(entry, "block")) block = require_string(value, where + ".block");
                link = find_field(entry, "link");
            } else {
                name = require_string(&entry, where);
            }
            const auto local = [&] {
                return find_target(targets, target.project->mount, target.section, name, entry.position);
            };
            const auto *declaration = dependency_declaration(*target.project, name);
            auto resolved = local();
            if (!declaration && !resolved && entry.kind == tavl_kind::str_v && !runtime) {
                const auto separator = name.rfind("::");
                if (separator != std::string::npos) {
                    block = name.substr(separator + 2);
                    name.resize(separator);
                    if (block.empty()) throw ConfigError(entry.position, where + ": missing export block");
                    declaration = dependency_declaration(*target.project, name);
                    resolved = local();
                }
            }
            if (resolved && declaration) throw ConfigError(entry.position, "ambiguous dependency '" + name + "'");
            if (declaration) {
                auto config = *declaration;
                if (const auto *overrides = find_field(target.project->settings, "deps")) {
                    if (const auto *override = find_field(*overrides, name)) overlay(config, *override);
                }
                check_keys(config, {"subproject", "path", "target", "profile", "link"}, "deps." + name);
                const auto *path = find_field(config, "path");
                const auto *child = find_field(config, "subproject");
                if (static_cast<bool>(path) == static_cast<bool>(child)) {
                    throw ConfigError(config.position, "dependency '" + name + "' requires one local source (subproject or path)");
                }
                const auto mount = qualified(target.project->mount, path ? name : require_string(child, "dependency subproject"));
                if (const auto *ref = find_field(config, "target")) {
                    resolved = find_target(targets, mount, {}, require_string(ref, "dependency target"), ref->position);
                } else {
                    for (size_t candidate = 0; candidate < targets.size(); ++candidate) {
                        const auto &provider = targets[candidate];
                        if (provider.project->mount != mount || (!provider.static_library && !provider.dynamic_library)) continue;
                        if (resolved) throw ConfigError(entry.position, "select a target for dependency '" + name + "'");
                        resolved = candidate;
                    }
                }
                if (resolved) {
                    if (const auto *profile = find_field(config, "profile");
                        profile && require_string(profile, "dependency profile") != targets[*resolved].project->profile) {
                        throw ConfigError(profile->position, "select the dependency profile on its subproject declaration");
                    }
                }
                if (!link) {
                    if (const auto *configured = find_field(config, "link")) select_form(configured);
                }
            }
            if (link) select_form(link);
            if (!resolved) throw ConfigError(entry.position, where + ": unknown library " + name);
            const auto &provider = targets[*resolved];
            if (!provider.enabled) throw ConfigError(entry.position, where + ": disabled target " + name);
            if (dynamic ? !provider.dynamic_library : !provider.static_library) {
                throw ConfigError(entry.position, where + ": " + name + (dynamic ? " must offer the dynamic form" : " must offer the static form"));
            }
            if (!seen.emplace(*resolved, runtime).second) throw ConfigError(entry.position, where + ": repeated dependency " + name);
            if (!runtime && block.empty()) {
                if (provider.exports.size() != 1) throw ConfigError(entry.position, where + ": select a block for " + name);
                block = provider.exports.front();
            }
            if (!block.empty() && std::find(provider.exports.begin(), provider.exports.end(), block) == provider.exports.end()) {
                throw ConfigError(entry.position, where + ": " + name + " does not export block " + block);
            }
            target.deps.push_back({*resolved, std::move(block), entry.position, name, runtime, dynamic});
        }
    }
}

const std::vector<tavl_value> &array_field(const tavl_value &object, const char *field) {
    static const std::vector<tavl_value> empty;
    const auto *value = find_field(object, field);
    if (!value) return empty;
    if (value->kind != tavl_kind::array_v) throw ConfigError(value->position, std::string(field) + " must be an array");
    return value->elems;
}

const std::vector<tavl_value> &sequence_steps(const Target &sequence) {
    if (!sequence.steps_only) throw ConfigError(sequence.position, sequence.name + " must be a steps target");
    const auto &steps = array_field(sequence.config, "steps");
    if (steps.empty()) throw ConfigError(sequence.position, sequence.name + " requires a nonempty steps array");
    return steps;
}

size_t local_tool(const std::vector<Target> &targets, const tavl_value &step, const Target &sequence) {
    const auto *tool = find_field(step, "tool");
    if (!tool || tool->kind != tavl_kind::object_v) {
        throw ConfigError(tool ? tool->position : step.position, "run.tool requires a local { target }");
    }
    check_keys(*tool, {"target", "profile"}, "run.tool");
    const auto *reference = find_field(*tool, "target");
    if (!reference) throw ConfigError(tool->position, "run.tool requires a target");
    const auto index = lookup_target(targets, *reference, sequence);
    if (!targets[index].executable) throw ConfigError(reference->position, "run.tool must be an executable");
    return index;
}

struct ActionIds {
    size_t compile = 0;
    size_t pack = 0;
    std::optional<size_t> link;
};

enum ArtifactForm : unsigned { executable_form = 1, static_form = 2, dynamic_form = 4, steps_form = 8 };

unsigned produced_forms(const Target &target) {
    return (target.executable ? executable_form : 0u) |
           (target.static_library ? static_form : 0u) |
           (target.dynamic_library ? dynamic_form : 0u) |
           (target.steps_only ? steps_form : 0u);
}

struct ArtifactQuery {
    size_t target;
    unsigned forms;
    std::string role;
    std::string block;
};

ArtifactQuery artifact_query(const std::vector<Target> &targets, const Target &owner, const Target &sequence,
                             const tavl_value &step, bool runtime) {
    const auto *from = find_field(step, "from");
    if (!from) {
        if (runtime) return {static_cast<size_t>(&owner - targets.data()), 0, {}, {}};
        throw ConfigError(step.position, "copy_artifacts requires from");
    }
    if (runtime) check_keys(*from, {"target", "dep"}, "copy_dependencies.from");
    else check_keys(*from, {"target", "dep", "form", "role", "block"}, "copy_artifacts.from");
    const auto *target = find_field(*from, "target");
    const auto *dep = find_field(*from, "dep");
    if (static_cast<bool>(target) == static_cast<bool>(dep)) {
        throw ConfigError(from->position, "artifact selection requires one of target or dep");
    }
    ArtifactQuery query{};
    if (dep) {
        const auto &alias = require_string(dep, "artifact dependency");
        const auto found = std::find_if(owner.deps.begin(), owner.deps.end(), [&](const auto &edge) {
            return edge.alias == alias;
        });
        if (found == owner.deps.end()) throw ConfigError(dep->position, "unknown dependency '" + alias + "'");
        if (std::any_of(std::next(found), owner.deps.end(), [&](const auto &edge) { return edge.alias == alias; })) {
            throw ConfigError(dep->position, "ambiguous dependency '" + alias + "'; select by target and form");
        }
        query.target = found->target;
        query.forms = found->dynamic ? dynamic_form : static_form;
        if (find_field(*from, "form")) throw ConfigError(from->position, "a dependency already selects its artifact form");
    } else {
        query.target = lookup_target(targets, *target, sequence);
        query.forms = produced_forms(targets[query.target]);
        if (const auto *form = find_field(*from, "form")) {
            const auto &text = require_string(form, "artifact form");
            if (text == "static") query.forms &= static_form;
            else if (text == "dynamic") query.forms &= dynamic_form;
            else if (text == "exe") query.forms &= executable_form;
            else throw ConfigError(form->position, "unknown artifact form '" + text + "'");
        }
    }
    if (!runtime && !query.forms) throw ConfigError(from->position, "target does not provide the requested artifact form");
    if (const auto *role = find_field(*from, "role")) {
        query.role = require_string(role, "artifact role");
        if (query.role != "exe" && query.role != "static" && query.role != "dynamic" &&
            query.role != "contract" && query.role != "debug" && query.role != "file") {
            throw ConfigError(role->position, "unknown artifact role '" + query.role + "'");
        }
    }
    if (const auto *block = find_field(*from, "block")) {
        query.block = require_string(block, "artifact block");
        if (!query.role.empty() && query.role != "contract") {
            throw ConfigError(block->position, "only contract artifacts have blocks");
        }
        query.role = "contract";
    }
    return query;
}

struct Artifact {
    fs::path path;
    fs::path source;
    size_t producer;
    unsigned forms;
    std::string_view role;
    std::string block;
};

struct Collection {
    size_t action;
    ArtifactQuery query;
    bool runtime;
    fs::path publish;
};

struct StepPlan {
    const std::vector<Target> &targets;
    const std::vector<ActionIds> &ids;
    std::vector<Action> &actions;
    std::vector<std::vector<Artifact>> &artifacts;
    std::vector<Collection> &collections;
    const fs::path &work;
    const fs::path &staging;
};

using StepFiles = std::map<std::tuple<std::string, std::string, std::string>, fs::path>;

fs::path step_input(const std::vector<Target> &targets, const tavl_value &value, const StepFiles &files,
                    const Target &context, const fs::path &artifact, bool generated = false) {
    if (value.kind == tavl_kind::str_v && !generated) {
        return context.project->manifest.parent_path() / require_string(&value, "step input");
    }
    if (const auto *primary = find_field(value, "artifact"); primary && !generated) {
        check_keys(value, {"artifact"}, "step input");
        if (require_string(primary, "artifact") != "primary" || artifact.empty()) {
            throw ConfigError(primary->position, "artifact = primary requires a postbuild step");
        }
        return artifact;
    }
    check_keys(value, {"target", "step", "output"}, "step output reference");
    const auto *target = find_field(value, "target");
    if (!target && generated) throw ConfigError(value.position, "generated source requires an output target");
    const auto &owner = target ? targets[lookup_target(targets, *target, context)].name : context.name;
    const auto &step = require_string(find_field(value, "step"), "output step", value.position);
    const auto &output = require_string(find_field(value, "output"), "output path", value.position);
    const auto found = files.find({owner, step, fs::path(output).lexically_normal().generic_string()});
    if (found == files.end()) throw ConfigError(value.position, "unknown or forward step output '" + output + "'");
    return found->second;
}

std::optional<size_t> plan_steps(const StepPlan &plan, const Target &owner,
                                const std::vector<size_t> &sequences, StepFiles &files,
                                const std::string &phase, unsigned form, const fs::path &artifact,
                                std::optional<size_t> previous, std::set<fs::path> *published) {
    const auto &[targets, ids, actions, artifacts, collections, work, staging] = plan;
    std::set<size_t> visited;
    for (const auto index : sequences) {
        const auto &sequence = targets[index];
        if (!visited.insert(index).second) throw ConfigError(sequence.position, "repeated steps target " + sequence.name);
        tavl_position hook_position;
        const char *hook = phase == "prebuild" ? "prebuild" : "postbuild";
        for (const auto &reference : array_field(owner.config, hook)) {
            if (require_string(&reference, hook) == sequence.name) hook_position = reference.position;
        }
        std::set<std::string> step_names;
        for (const auto &step : sequence_steps(sequence)) {
            const auto &name = require_string(find_field(step, "name"), "step.name", step.position);
            const auto &kind = require_string(find_field(step, "kind"), "step.kind", step.position);
            if (!identifier(name) || !step_names.insert(name).second) {
                throw ConfigError(step.position, "invalid or repeated step name '" + name + "'");
            }
            Action action;
            action.position = step.position;
            action.manifest = sequence.project->manifest;
            action.hook_position = hook_position;
            action.hook_manifest = owner.project->manifest;
            action.target = owner.name;
            action.profile = owner.project->profile;
            action.label = phase + " " + sequence.name + "/" + name;
            action.cwd = work / "steps" / namespace_path(owner.name) / phase / namespace_path(sequence.name) / name;
            fs::create_directories(action.cwd);
            if (previous) action.inputs.push_back(*previous);
            const auto declare_output = [&](const tavl_value *value) {
                const auto &raw = require_string(value, "step output", step.position);
                fs::path relative;
                try {
                    relative = copy_destination(raw);
                } catch (const std::runtime_error &error) {
                    throw ConfigError(value->position, error.what());
                }
                auto path = action.cwd / relative;
                if (!files.emplace(std::make_tuple(sequence.name, name, relative.generic_string()), path).second) {
                    throw ConfigError(value->position, "repeated step output '" + raw + "'");
                }
                fs::create_directories(path.parent_path());
                return path;
            };
            const tavl_value *publish = nullptr;
            if (kind == "copy") {
                check_keys(step, {"name", "kind", "from", "to", "publish"}, "copy step");
                const auto *from = find_field(step, "from");
                if (!from) throw ConfigError(step.position, "copy requires from");
                action.position = from->position;
                const auto source = step_input(targets, *from, files, sequence, artifact);
                const auto output = declare_output(find_field(step, "to"));
                action.copy = Copy{source, output};
                publish = find_field(step, "publish");
            } else if (kind == "run") {
                check_keys(step, {"name", "kind", "tool", "inputs", "outputs", "args", "env"}, "run step");
                const auto tool = local_tool(targets, step, sequence);
                action.inputs.push_back(ids[tool].link.value());
                action.command.push_back((staging / targets[tool].executable_path()).string());
                std::vector<fs::path> inputs;
                for (const auto &input : array_field(step, "inputs")) {
                    auto path = step_input(targets, input, files, sequence, artifact);
                    if (input.kind == tavl_kind::str_v && !fs::is_regular_file(path)) {
                        throw ConfigError(input.position, "input is not a regular file: " + path.string());
                    }
                    inputs.push_back(std::move(path));
                }
                for (const auto &output : array_field(step, "outputs")) {
                    action.outputs.push_back(declare_output(&output));
                }
                for (const auto &argument : array_field(step, "args")) {
                    if (argument.kind == tavl_kind::str_v && argument.str_val.find('\0') == std::string::npos) {
                        action.command.push_back(argument.str_val);
                        continue;
                    }
                    check_keys(argument, {"input", "output"}, "tool argument");
                    if (argument.fields.size() != 1) {
                        throw ConfigError(argument.position, "tool argument requires one input or output index");
                    }
                    const auto &[key, value] = argument.fields.front();
                    const auto &paths = key == "input" ? inputs : action.outputs;
                    if (value.kind != tavl_kind::int_v || value.int_val < 0 ||
                        static_cast<uint64_t>(value.int_val) >= paths.size()) {
                        throw ConfigError(value.position, "tool argument index out of range");
                    }
                    action.command.push_back(paths[static_cast<size_t>(value.int_val)].string());
                }
                if (const auto *env = find_field(step, "env")) {
                    if (env->kind != tavl_kind::object_v) throw ConfigError(env->position, "run.env must be an object");
                    for (const auto &[key, value] : env->fields) {
                        if (!identifier(key) || value.kind != tavl_kind::str_v ||
                            value.str_val.find('\0') != std::string::npos) {
                            throw ConfigError(value.position, "run.env requires string values and valid names");
                        }
                        action.environment.emplace_back(key, value.str_val);
                    }
                }
            } else if (kind == "copy_artifacts" || kind == "copy_dependencies") {
                check_keys(step, {"name", "kind", "from", "into", "publish"}, kind);
                const bool runtime = kind == "copy_dependencies";
                const auto query = artifact_query(targets, owner, sequence, step, runtime);
                if (const auto *into = find_field(step, "into")) {
                    action.cwd /= copy_destination(require_string(into, kind + ".into"));
                }
                fs::path destination;
                if (const auto *output = find_field(step, "publish"); output && published) {
                    const auto &path = require_string(output, kind + ".publish");
                    destination = owner.output_scope();
                    if (path != ".") destination /= copy_destination(path);
                    // A root-level "." is a publication into the profile directory.
                    if (destination.empty()) destination = ".";
                }
                collections.push_back({actions.size(), query, runtime, std::move(destination)});
            } else {
                throw ConfigError(step.position, "unknown step kind '" + kind + "'");
            }
            previous = actions.size();
            actions.push_back(std::move(action));
            if (publish) {
                const auto relative = copy_destination(require_string(publish, "publish"));
                artifacts[static_cast<size_t>(&owner - targets.data())].push_back(
                    {relative, actions[*previous].copy->output, *previous, form, "file", {}});
                if (!published) continue;
                const auto output = owner.output_scope() / relative;
                if (!published->insert(output).second) {
                    throw ConfigError(publish->position, "multiple outputs for " + relative.generic_string());
                }
                const auto destination = staging / output;
                fs::create_directories(destination.parent_path());
                Action stage{"publish " + relative.generic_string(), {}, {*previous},
                             publish->position, owner.name};
                stage.manifest = sequence.project->manifest;
                stage.profile = owner.project->profile;
                stage.copy = Copy{actions[*previous].copy->output, destination};
                actions.push_back(std::move(stage));
            }
        }
    }
    return previous;
}

std::vector<size_t> hook_targets(const std::vector<Target> &targets, const Target &owner, const char *phase) {
    std::vector<size_t> result;
    for (const auto &reference : array_field(owner.config, phase)) {
        const auto index = lookup_target(targets, reference, owner);
        if (!targets[index].steps_only) throw ConfigError(reference.position, "hook requires a steps target");
        result.push_back(index);
    }
    return result;
}

struct BuildGraph {
    std::vector<size_t> active;
    std::vector<unsigned> forms;
};

std::vector<size_t> expand_groups(const std::vector<Target> &targets, const std::vector<size_t> &roots) {
    std::vector<size_t> result;
    std::set<size_t> visiting;
    std::set<size_t> done;
    const auto visit = [&](const auto &self, size_t index) -> void {
        if (done.contains(index)) return;
        const auto &target = targets[index];
        if (!visiting.insert(index).second) throw ConfigError(target.position, "target group cycle at " + target.name);
        if (target.group) {
            const auto &members = array_field(target.config, "members");
            if (members.empty()) throw ConfigError(target.position, "group requires members");
            for (const auto &member : members) self(self, lookup_target(targets, member, target));
        } else {
            result.push_back(index);
        }
        visiting.erase(index);
        done.insert(index);
    };
    for (const auto index : roots) visit(visit, index);
    return result;
}

BuildGraph collect_graph(std::vector<Target> &targets, const std::vector<size_t> &roots) {
    BuildGraph graph{{}, std::vector<unsigned>(targets.size())};
    std::set<size_t> active;
    std::set<size_t> resolved;
    const auto request = [&](size_t index, unsigned forms) {
        graph.forms[index] |= forms;
        if (active.insert(index).second) graph.active.push_back(index);
    };
    const auto resolve = [&](size_t index) {
        if (!resolved.insert(index).second) return;
        try {
            resolve_dependencies(targets, index);
        } catch (ConfigError &error) {
            if (error.file.empty()) error.file = targets[index].project->manifest;
            throw;
        }
    };
    const auto request_runtime = [&](size_t index) {
        std::vector<size_t> queue{index};
        std::set<size_t> visited{index};
        for (size_t i = 0; i < queue.size(); ++i) {
            resolve(queue[i]);
            for (const auto &dep : targets[queue[i]].deps) {
                if (dep.dynamic && dep.target != index) request(dep.target, dynamic_form);
                if (visited.insert(dep.target).second) queue.push_back(dep.target);
            }
        }
    };
    for (const auto index : roots) request(index, produced_forms(targets[index]));
    for (size_t i = 0; i < graph.active.size(); ++i) {
        const auto index = graph.active[i];
        const auto &target = targets[index];
        try {
            resolve(index);
            for (const auto &dep : target.deps) request(dep.target, dep.dynamic ? dynamic_form : static_form);
            auto sequences = hook_targets(targets, target, "prebuild");
            auto postbuild = hook_targets(targets, target, "postbuild");
            sequences.insert(sequences.end(), postbuild.begin(), postbuild.end());
            if (target.steps_only) sequences.push_back(index);
            for (const auto sequence : sequences) {
                for (const auto &step : sequence_steps(targets[sequence])) {
                    const auto &kind = require_string(find_field(step, "kind"), "step.kind", step.position);
                    if (kind == "run") {
                        const auto tool = local_tool(targets, step, targets[sequence]);
                        const auto *tool_profile = find_field(*find_field(step, "tool"), "profile");
                        const std::string_view selected = tool_profile ? require_string(tool_profile, "tool.profile")
                            : targets[tool].project->default_profile;
                        if (selected != targets[tool].project->profile) {
                            throw ConfigError(tool_profile ? tool_profile->position : step.position,
                                              "select the tool's profile on its subproject declaration");
                        }
                        request(tool, executable_form);
                    } else if (kind == "copy_artifacts" || kind == "copy_dependencies") {
                        const auto query = artifact_query(targets, target, targets[sequence], step, kind == "copy_dependencies");
                        if (targets[query.target].group) throw ConfigError(step.position, "artifact query requires a producing target");
                        if (kind == "copy_artifacts") request(query.target, query.forms);
                        else request_runtime(query.target);
                    }
                }
            }
        } catch (ConfigError &error) {
            if (error.file.empty()) error.file = target.project->manifest;
            throw;
        }
    }
    return graph;
}

std::set<size_t> runtime_libraries(const std::vector<Target> &targets, size_t root) {
    std::vector<size_t> queue{root};
    std::set<size_t> visited{root}, libraries;
    for (size_t index = 0; index < queue.size(); ++index) {
        for (const auto &dep : targets[queue[index]].deps) {
            if (dep.dynamic) libraries.insert(dep.target);
            if (visited.insert(dep.target).second) queue.push_back(dep.target);
        }
    }
    libraries.erase(root);
    return libraries;
}

void plan_collections(const StepPlan &plan, std::set<fs::path> &outputs) {
    const auto &[targets, ids, actions, artifacts, collections, work, staging] = plan;
    for (const auto &collection : collections) {
        auto &action = actions[collection.action];
        std::map<fs::path, const Artifact *> selected;
        const auto add = [&](const Artifact &artifact) {
            const auto path = collection.runtime ? artifact.path.filename() : artifact.path;
            const auto [previous, inserted] = selected.emplace(path, &artifact);
            if (!inserted && previous->second->source != artifact.source) {
                throw ConfigError(action.position, "artifact filename collision at " + path.generic_string());
            }
        };
        if (collection.runtime) {
            for (const auto library : runtime_libraries(targets, collection.query.target)) {
                for (const auto &artifact : artifacts[library]) {
                    if (artifact.role == "dynamic") add(artifact);
                }
            }
        } else {
            for (const auto &artifact : artifacts[collection.query.target]) {
                if ((artifact.forms & collection.query.forms) == 0 ||
                    (!collection.query.role.empty() && artifact.role != collection.query.role) ||
                    (!collection.query.block.empty() && artifact.block != collection.query.block)) continue;
                add(artifact);
            }
            if (selected.empty()) throw ConfigError(action.position, "artifact query matched no outputs");
        }
        for (const auto &[path, artifact] : selected) {
            const auto output = action.cwd / path;
            fs::create_directories(output.parent_path());
            action.inputs.push_back(artifact->producer);
            action.copies.push_back({artifact->source, output});
            if (!collection.publish.empty()) {
                const auto relative = (collection.publish / path).lexically_normal();
                if (!outputs.insert(relative).second) {
                    throw ConfigError(action.position, "multiple outputs for " + relative.generic_string());
                }
                const auto destination = staging / relative;
                fs::create_directories(destination.parent_path());
                action.copies.push_back({output, destination});
            }
        }
    }
}

// Follow binary imports across image boundaries. Staging-only runtime_deps
// do not participate in startup or in the one-form-per-module check.
std::set<size_t> startup_libraries(const std::vector<Target> &targets, size_t index) {
    std::set<size_t> libraries, visited{index};
    std::vector<size_t> queue{index};
    std::map<std::string, bool> forms;
    for (size_t i = 0; i < queue.size(); ++i) {
        for (const auto &dep : targets[queue[i]].deps) {
            if (dep.runtime) continue;
            const auto &module = targets[dep.target].module;
            auto [it, fresh] = forms.emplace(module, dep.dynamic);
            if (!fresh && it->second != dep.dynamic)
                throw ConfigError(dep.position, "both static and dynamic imports of module " + module);
            if (dep.dynamic) libraries.insert(dep.target);
            if (visited.insert(dep.target).second) queue.push_back(dep.target);
        }
    }
    return libraries;
}

struct Signing {
    std::string secret;
    std::vector<std::string> trust;
    bool c_runtime = false;
};

Signing signing_options(const Project &project, const fs::path &work) {
    Signing result;
    const auto &settings = project.settings;
    if (const auto *program = find_field(settings, "program")) {
        if (const auto *runtime = find_field(*program, "runtime"))
            result.c_runtime = require_string(runtime, "program.runtime") == "c";
    }
    const auto *sign = find_field(settings, "sign");
    const auto *trust = find_field(settings, "trust");
    const auto base = project.manifest.parent_path();
    if (sign) {
        check_keys(*sign, {"key", "ephemeral"}, "sign");
        if (const auto *ephemeral = find_field(*sign, "ephemeral")) {
            if (ephemeral->kind != tavl_kind::bool_v || !ephemeral->bool_val || find_field(*sign, "key") || trust)
                throw ConfigError(sign->position, "sign.ephemeral = true supplies its own key and trust root");
            result.secret = (work / "publisher.tasec").string();
            const auto pub = (work / "publisher.takey").string();
            if (run_exec({driver, "keygen", "--pub", pub, "--sec", result.secret}) != 0)
                throw ConfigError(sign->position, "cannot create temporary signing key");
            result.trust = {"--root", pub};
        } else {
            result.secret = (base / require_string(find_field(*sign, "key"), "sign.key", sign->position)).string();
        }
    }
    if (trust) {
        check_keys(*trust, {"roots", "docs"}, "trust");
        for (const auto &file : string_list(find_field(*trust, "roots"), "trust.roots"))
            result.trust.insert(result.trust.end(), {"--root", (base / file).string()});
        if (result.trust.empty()) throw ConfigError(trust->position, "trust.roots must contain a public key");
        for (const auto &file : string_list(find_field(*trust, "docs"), "trust.docs"))
            result.trust.insert(result.trust.end(), {"--trust", (base / file).string()});
    }
    return result;
}

std::vector<Action> plan_actions(const std::vector<Target> &targets, const std::vector<size_t> &roots,
                                const BuildGraph &graph, const fs::path &staging, const fs::path &work,
                                std::set<fs::path> &outputs, const Signing &signing) {
    const auto &active = graph.active;
    std::vector<ActionIds> ids(targets.size());
    std::vector<Action> actions;
    std::vector<std::vector<Artifact>> artifacts(targets.size());
    std::vector<Collection> collections;
    const StepPlan step_plan{targets, ids, actions, artifacts, collections, work, staging};
    const auto record_artifact = [&](size_t index, const fs::path &path, size_t producer,
                                     unsigned forms, std::string_view role, std::string block = {}) {
        const auto scope = targets[index].output_scope();
        const auto relative = scope.empty() ? path : path.lexically_relative(scope);
        artifacts[index].push_back({relative, staging / path, producer, forms, role, std::move(block)});
    };
    for (const auto index : active) {
        const auto &target = targets[index];
        if (target.steps_only) continue;
        const auto object = work / namespace_path(target.name + ".taobj");
        fs::create_directories(object.parent_path());
        Action compile{"compile " + target.name, {driver, "compile", "--target", target_triplet, target.opt, "-o", object.string()},
                       {}, target.position, target.name};
        compile.manifest = target.project->manifest;
        compile.profile = target.project->profile;
        compile.outputs.push_back(object);
        if (target.executable) {
            compile.command.insert(compile.command.end(), {"--exe", "--entry", target.entry});
        }
        if (!target.deps.empty()) {
            const auto map = work / namespace_path(target.name + ".imports");
            compile.command.insert(compile.command.end(), {"--emit-import-map",
                map.string()});
            compile.outputs.push_back(map);
        }
        for (const auto &define : target.defines) compile.command.insert(compile.command.end(), {"--define", define});
        for (const auto &block : target.exports) {
            const auto contract = staging / target.contract_path(block);
            fs::create_directories(contract.parent_path());
            compile.command.insert(compile.command.end(), {"--emit-exp", block + "=" + contract.string()});
            compile.outputs.push_back(contract);
            record_artifact(index, target.contract_path(block), actions.size(), graph.forms[index], "contract", block);
        }
        ids[index].compile = actions.size();
        actions.push_back(std::move(compile));

        if (!target.executable && (graph.forms[index] & (static_form | dynamic_form))) {
            const auto library = staging / target.library_path(".talib");
            fs::create_directories(library.parent_path());
            ids[index].pack = actions.size();
            actions.push_back({"pack " + target.name + ".talib",
                {driver, "lib-pack", "--in", object, "--out", library.string(), "--id", target.module},
                {ids[index].compile}, target.position, target.name});
            actions.back().manifest = target.project->manifest;
            actions.back().profile = target.project->profile;
            actions.back().outputs.push_back(library);
            if (!signing.secret.empty()) {
                auto &pack = actions.back().command;
                pack.insert(pack.end(), {"--sec", signing.secret});
            }
            if (graph.forms[index] & static_form) {
                record_artifact(index, target.library_path(".talib"), ids[index].pack, static_form, "static");
            }
        }
    }

    for (const auto index : active) {
        const auto &target = targets[index];
        if (target.steps_only) continue;
        auto &compile = actions[ids[index].compile];
        for (const auto &dep : target.deps) {
            if (dep.runtime) continue;
            const auto &provider = targets[dep.target];
            const auto contract = staging / provider.contract_path(dep.block);
            compile.command.insert(compile.command.end(),
                {"--import-exp", provider.module + "::" + dep.block + "=" + contract.string(),
                 "--dep", provider.module});
            compile.inputs.push_back(ids[dep.target].compile);
        }
    }

    std::vector<std::pair<size_t, size_t>> pending_links;
    for (const auto index : active) {
        const auto &target = targets[index];
        if (!(graph.forms[index] & (executable_form | dynamic_form))) continue;
        Action link;
        if (target.executable) {
            const auto executable = staging / target.executable_path();
            fs::create_directories(executable.parent_path());
            link = {"link " + target.name,
                {driver, "link", "--exe", "--id", target.link_id(),
                 "--in", (work / namespace_path(target.name + ".taobj")).string(), "--out", executable.string()},
                {ids[index].compile}, target.position, target.name};
        } else {
            const auto library = staging / target.library_path(".tadyn");
            const auto &block = target.exports.front();
            link = {"link " + target.name + ".tadyn",
                {driver, "link", "--id", target.module, "--out", library.string(),
                 "--export-name", block, "--export-from", target.module,
                 "--export-exp", (staging / target.contract_path(block)).string()}, {}, target.position, target.name};
        }

        // The executable sees the full startup graph. A library names just the
        // dynamic providers imported by itself and by its static inputs.
        auto startup = target.executable ? startup_libraries(targets, index) : std::set<size_t>{};
        std::set<std::pair<size_t, std::string>> providers;
        for (const auto input : dependency_closure(targets, {index})) {
            const auto &consumer = targets[input];
            if (!consumer.deps.empty()) {
                link.command.insert(link.command.end(), {"--bind-import-map",
                    consumer.link_id() + "=" + (work / namespace_path(consumer.name + ".imports")).string()});
            }
            if (!consumer.executable) {
                link.command.insert(link.command.end(),
                    {"--in-lib", (staging / consumer.library_path(".talib")).string()});
                link.inputs.push_back(ids[input].pack);
            }
            for (const auto &dep : consumer.deps) {
                if (dep.runtime) continue;
                const auto &provider = targets[dep.target];
                const auto key = dep.dynamic ? provider.name : provider.name + "." + dep.block;
                if (dep.dynamic) {
                    startup.insert(dep.target);
                } else if (providers.emplace(dep.target, dep.block).second) {
                    const auto contract = staging / provider.contract_path(dep.block);
                    link.command.insert(link.command.end(),
                        {"--provider-exp", key + "=" + contract.string() + ":" + provider.module + ":" + dep.block});
                }
                link.command.insert(link.command.end(), {"--bind-contract",
                    consumer.link_id() + ":" + provider.module + ":" + dep.block + "=" + key});
            }
        }
        if (!target.executable && !signing.secret.empty())
            link.command.insert(link.command.end(), {"--sec", signing.secret});
        if (target.executable && startup.empty() && signing.c_runtime && target.project->mount.empty())
            throw ConfigError(target.position, "program.runtime = c currently requires a dynamic binary import");
        if (target.executable && !startup.empty()) {
            if (!signing.c_runtime)
                throw ConfigError(target.position, "dynamic startup requires program.runtime = c");
            if (signing.secret.empty() || signing.trust.empty())
                throw ConfigError(target.position, "dynamic startup requires sign.key and trust.roots or sign.ephemeral = true");
        }
        if (!startup.empty()) link.command.insert(link.command.end(), signing.trust.begin(), signing.trust.end());
        for (const auto provider_index : startup) {
            const auto &provider = targets[provider_index];
            const auto &block = provider.exports.front();
            const auto file = staging / provider.library_path(".tadyn");
            link.command.insert(link.command.end(), {"--provider-dyn", provider.name + "=" + file.string() + ":" + block});
            pending_links.emplace_back(actions.size(), provider_index);
        }
        ids[index].link = actions.size();
        link.manifest = target.project->manifest;
        link.profile = target.project->profile;
        const auto path = target.executable ? target.executable_path() : target.library_path(".tadyn");
        link.outputs.push_back(staging / path);
        record_artifact(index, path, actions.size(), target.executable ? executable_form : dynamic_form,
                        target.executable ? "exe" : "dynamic");
        actions.push_back(std::move(link));
    }

    for (const auto &[consumer, provider] : pending_links)
        actions[consumer].inputs.push_back(ids[provider].link.value());

    for (const auto index : active) {
        const auto &target = targets[index];
        const bool requested = std::find(roots.begin(), roots.end(), index) != roots.end();
        auto *published = requested ? &outputs : nullptr;
        StepFiles files;
        if (target.steps_only) {
            plan_steps(step_plan, target, {index}, files, "steps", steps_form, {}, {}, published);
            continue;
        }
        const auto pre = plan_steps(step_plan, target, hook_targets(targets, target, "prebuild"), files,
                                    "prebuild", graph.forms[index], {}, {}, published);
        auto &compile = actions[ids[index].compile];
        if (pre) compile.inputs.push_back(*pre);
        auto sources = target.sources;
        for (const auto &source_list : target.source_lists) {
            if (!fs::is_regular_file(source_list.path)) {
                ConfigError error(source_list.position, "source list is not a regular file: " + source_list.path.string());
                error.file = source_list.file;
                throw error;
            }
            const auto document = read_source_list(source_list.path);
            add_paths(sources, find_field(document, "sources"), source_list.path, "sources");
        }
        std::map<fs::path, LocatedPath> inputs;
        for (const auto &source : sources) {
            if (!fs::is_regular_file(source.path)) {
                ConfigError error(source.position, "missing source: " + source.path.string());
                error.file = source.file;
                throw error;
            }
            const auto [previous, added] = inputs.emplace(fs::canonical(source.path), source);
            if (!added) {
                ConfigError error(source.position, "repeated source: " + source.path.string());
                error.file = source.file;
                error.previous = previous->second.position;
                error.previous_file = previous->second.file;
                throw error;
            }
            compile.source_rules.push_back(source);
            compile.command.push_back(source.path.string());
        }
        for (const auto &reference : array_field(target.config, "generated_sources")) {
            const auto path = step_input(targets, reference, files, target, {}, true);
            if (path.extension() != ".ta") throw ConfigError(reference.position, "generated source must end in .ta");
            const LocatedPath source{path, {}, reference.position};
            if (!inputs.emplace(path, source).second) throw ConfigError(reference.position, "repeated generated source");
            compile.source_rules.push_back(source);
            compile.command.push_back(path.string());
        }
        if (inputs.empty()) throw ConfigError(target.position, "target '" + target.name + "' has no sources");
        if (sources.size() == 1 && !find_field(target.config, "source_lists")) {
            compile.position = sources.front().position;
        }

        const auto post = hook_targets(targets, target, "postbuild");
        files.clear();
        if (graph.forms[index] & static_form) {
            plan_steps(step_plan, target, post, files, "postbuild-static", static_form,
                       staging / target.library_path(".talib"), ids[index].pack, published);
        }
        files.clear();
        if (ids[index].link) {
            const auto output = target.executable ? target.executable_path() : target.library_path(".tadyn");
            plan_steps(step_plan, target, post, files, "postbuild",
                       target.executable ? executable_form : dynamic_form, staging / output, ids[index].link, published);
        }
    }
    plan_collections(step_plan, outputs);
    std::map<fs::path, const Action *> planned_paths;
    for (const auto &action : actions) {
        const auto record = [&](const fs::path &path) {
            const auto [previous, inserted] = planned_paths.emplace(path.lexically_normal(), &action);
            if (inserted) return;
            ConfigError error(action.position, "multiple actions write " + path.filename().string());
            error.file = action.manifest;
            error.previous = previous->second->position;
            error.previous_file = previous->second->manifest;
            throw error;
        };
        if (action.copy) record(action.copy->output);
        for (const auto &copy : action.copies) record(copy.output);
        for (const auto &path : action.outputs) record(path);
    }
    return actions;
}

void require_supported_program(const tavl_value &settings) {
    const auto *program = find_field(settings, "program");
    if (!program) return;
    if (const auto *runtime = find_field(*program, "runtime")) {
        const auto &name = require_string(runtime, "program.runtime");
        if (name != "freestanding" && name != "c")
            throw ConfigError(runtime->position, "program.runtime must be freestanding or c");
    }
    if (const auto *sanitizers = find_field(*program, "sanitize")) {
        if (sanitizers->kind != tavl_kind::array_v || !sanitizers->elems.empty()) {
            throw ConfigError(sanitizers->position, "sanitizers are not supported by this build driver");
        }
    }
    if (const auto *abi = find_field(*program, "abi")) {
        if (require_string(abi, "program.abi") != "mixed") {
            throw ConfigError(abi->position, "the graph-wide ABI policy is not supported by this build driver");
        }
    }
}

std::string define_text(const tavl_value &value) {
    if (value.kind == tavl_kind::bool_v) return value.bool_val ? "true" : "false";
    if (value.kind == tavl_kind::int_v) return std::to_string(value.int_val);
    std::string text = "\"";
    for (char c : value.str_val) {
        switch (c) {
        case '\\': text += "\\\\"; break;
        case '"': text += "\\\""; break;
        case '\n': text += "\\n"; break;
        case '\r': text += "\\r"; break;
        case '\t': text += "\\t"; break;
        case '\0': text += "\\0"; break;
        default: text += c; break;
        }
    }
    return text + '"';
}

bool bool_field(const tavl_value &object, const char *key) {
    const auto *value = find_field(object, key);
    if (!value) return false;
    if (value->kind != tavl_kind::bool_v) throw ConfigError(value->position, std::string(key) + " must be a bool");
    return value->bool_val;
}

void check_param_value(const tavl_value *parameters, const std::string &name,
                       const tavl_value &value, bool key_position = false) {
    const auto *parameter = parameters ? find_field(*parameters, name) : nullptr;
    if (!parameter) {
        throw ConfigError(key_position ? value.key_position : value.position, "unknown build parameter '" + name + "'");
    }
    const auto &type = require_string(find_field(*parameter, "type"), name + ".type", parameter->position);
    const bool valid = (type == "bool" && value.kind == tavl_kind::bool_v) ||
                       (type == "string" && value.kind == tavl_kind::str_v) ||
                       (type == "i64" && value.kind == tavl_kind::int_v);
    if (!valid) throw ConfigError(value.position, name + " must have type " + type);
}

void check_parameters(const tavl_value *parameters) {
    if (!parameters) return;
    if (parameters->kind != tavl_kind::object_v) throw ConfigError(parameters->position, "params must be an object");
    for (const auto &[name, definition] : parameters->fields) {
        if (!identifier(name) || name == "target" || name == "triplet") {
            throw ConfigError(definition.key_position, "invalid build parameter '" + name + "'");
        }
        check_keys(definition, {"type", "default", "inherit", "required", "doc"}, "params." + name);
        const auto *type_value = find_field(definition, "type");
        const auto &type = require_string(type_value, name + ".type", definition.position);
        if (type != "bool" && type != "string" && type != "i64") {
            throw ConfigError(type_value->position, "parameter type '" + type + "' is not supported by this build driver");
        }
        if (bool_field(definition, "inherit")) {
            throw ConfigError(find_field(definition, "inherit")->position, "parameter inheritance is not implemented");
        }
        const bool required = bool_field(definition, "required");
        if (const auto *value = find_field(definition, "default")) {
            if (required) throw ConfigError(value->position, "mandatory parameter cannot have a default");
            check_param_value(parameters, name, *value);
        }
    }
}

void check_set(const tavl_value *parameters, const tavl_value &sets, bool own) {
    if (sets.kind != tavl_kind::object_v) throw ConfigError(sets.position, "set must be an object");
    for (const auto &[name, value] : sets.fields) {
        check_param_value(parameters, name, value, true);
        if (own && bool_field(*find_field(*parameters, name), "required")) {
            throw ConfigError(value.key_position, "mandatory parameter '" + name + "' requires an explicit --set");
        }
    }
}

void configure_parameters(std::vector<Target> &targets, const std::vector<size_t> &roots,
                          const BuildGraph &graph, const Project &root, const tavl_value &overrides) {
    try {
        check_set(find_field(root.document, "params"), overrides, false);
    } catch (const ConfigError &error) {
        throw ConfigError({}, "--set: " + std::string(error.what()));
    }
    std::set<const Project *> checked;
    for (const auto index : graph.active) {
        auto &target = targets[index];
        if (target.steps_only) continue;
        const auto &project = *target.project;
        try {
            const auto *parameters = find_field(project.document, "params");
            const auto *profile_set = find_field(project.settings, "set");
            if (checked.insert(&project).second) {
                check_parameters(parameters);
                if (profile_set) check_set(parameters, *profile_set, true);
            }
            const auto *local_set = find_field(target.config, "set");
            if (local_set) check_set(parameters, *local_set, true);
            if (!parameters) continue;
            const bool requested = &project == &root && std::find(roots.begin(), roots.end(), index) != roots.end();
            for (const auto &[name, definition] : parameters->fields) {
                const tavl_value *value = requested ? find_field(overrides, name) : nullptr;
                if (!value && local_set) value = find_field(*local_set, name);
                if (!value && profile_set) value = find_field(*profile_set, name);
                if (!value) value = find_field(definition, "default");
                if (value) target.defines.push_back(name + "=" + define_text(*value));
                else if (bool_field(definition, "required")) {
                    ConfigError error(target.position, "missing explicit value for parameter '" + name + "'");
                    error.previous = definition.key_position;
                    throw error;
                }
            }
        } catch (ConfigError &error) {
            if (error.file.empty()) error.file = project.manifest;
            throw;
        }
    }
}

std::set<std::string> hook_names(const tavl_value &table) {
    std::set<std::string> result;
    const auto add = [&](const tavl_value &target) {
        for (const char *field : {"prebuild", "postbuild"}) {
            for (const auto &name : array_field(target, field)) {
                result.insert(require_string(&name, field));
            }
        }
    };
    for (const auto &[name, target] : table.fields) {
        add(target);
        for (const auto &rule : array_field(target, "when")) {
            if (const auto *apply = find_field(rule, "apply")) add(*apply);
            if (const auto *append = find_field(rule, "append")) add(*append);
        }
    }
    return result;
}

fs::path project_manifest(const fs::path &directory) {
    const auto config = directory / "build.cfg";
    const auto tavl = directory / "build.tavl";
    const bool has_config = fs::is_regular_file(config);
    const bool has_tavl = fs::is_regular_file(tavl);
    if (has_config && has_tavl) {
        throw std::runtime_error("both build.cfg and build.tavl exist in " + directory.string() + "; select one explicitly");
    }
    if (!has_config && !has_tavl) {
        throw std::runtime_error("cannot find build.cfg or build.tavl in " + directory.string());
    }
    return has_config ? config : tavl;
}

void load_project(std::deque<Project> &projects, std::set<fs::path> &ancestors, const fs::path &manifest,
                  const std::string &mount, std::string requested, const std::string &triplet_override) {
    const auto canonical = fs::canonical(manifest);
    if (!ancestors.insert(canonical).second) {
        throw std::runtime_error("subproject cycle at " + manifest.string());
    }
    try {
        auto document = read_manifest(manifest);
        const auto *format = find_field(document, "build_format");
        if (!format || format->kind != tavl_kind::int_v || format->int_val != 1) {
            throw ConfigError(format ? format->position : document.position, "expected build_format = 1");
        }
        check_keys(document, {"build_format", "project", "default_profile", "profiles", "targets", "subprojects",
                              "params", "deps", "providers", "seal", "override"}, "build");
        require_string(find_field(document, "project"), "project");
        for (const auto *field : {"providers", "seal", "override"}) {
            if (const auto *value = find_field(document, field); value && (!value->fields.empty() || !value->elems.empty())) {
                throw ConfigError(value->key_position, std::string(field) + " is not implemented by this build driver");
            }
        }
        const auto &profiles = require_object(document, "profiles");
        std::string default_profile;
        if (const auto *value = find_field(document, "default_profile")) {
            default_profile = require_string(value, "default_profile");
            if (!find_field(profiles, default_profile)) throw ConfigError(value->position, "unknown default profile");
        } else if (profiles.fields.size() == 1) {
            default_profile = profiles.fields.front().first;
        } else {
            throw ConfigError(profiles.position, "default_profile is required when multiple profiles are declared");
        }
        if (requested.empty()) requested = default_profile;
        const auto chain = profile_chain(profiles, requested);
        if (mount.empty()) {
            const auto triplet = triplet_override.empty() ? profile_triplet(chain) : triplet_override;
            if (triplet != target_triplet) {
                throw ConfigError(chain.back()->position, "unsupported target triplet '" + triplet + "'");
            }
        }
        const Platform platform{target_triplet, "linux", "x86_64"};
        auto settings = resolve_profile(chain, ConditionContext{platform, platform, requested});
        if (mount.empty()) require_supported_program(settings);
        for (const auto *field : {"providers", "seal"}) {
            if (const auto *value = find_field(settings, field); value && (!value->fields.empty() || !value->elems.empty())) {
                throw ConfigError(value->key_position, std::string("profile.") + field + " is not implemented by this build driver");
            }
        }
        auto &project = projects.emplace_back(Project{manifest, mount, std::move(requested), std::move(default_profile),
                                                       std::move(document), std::move(settings)});
        std::set<std::string> mounts;
        const auto load_child = [&](const std::string &name, const tavl_value &entry) {
            if (!identifier(name) || !mounts.insert(name).second) {
                throw ConfigError(entry.key_position, "invalid or duplicate subproject '" + name + "'");
            }
            const auto *path = find_field(entry, "path");
            const auto directory = manifest.parent_path() / require_string(path, "subproject path", entry.position);
            const auto *profile = find_field(entry, "profile");
            const auto selected = profile ? require_string(profile, "subproject profile") : std::string();
            fs::path child;
            try {
                child = project_manifest(directory);
                if (ancestors.contains(fs::canonical(child))) {
                    throw std::runtime_error("subproject cycle at " + child.string());
                }
            } catch (const std::runtime_error &error) {
                throw ConfigError(path->position, error.what());
            }
            load_project(projects, ancestors, child, qualified(mount, name), selected, {});
        };
        if (const auto *children = find_field(project.document, "subprojects")) {
            if (children->kind != tavl_kind::object_v) {
                throw ConfigError(children->position, "subprojects must be an object");
            }
            for (const auto &[name, entry] : children->fields) {
                check_keys(entry, {"path", "profile"}, "subprojects." + name);
                load_child(name, entry);
            }
        }
        if (const auto *deps = find_field(project.document, "deps")) {
            if (deps->kind != tavl_kind::object_v) throw ConfigError(deps->position, "deps must be an object");
            for (const auto &[name, entry] : deps->fields) {
                if (find_field(entry, "path")) load_child(name, entry);
            }
        }
    } catch (ConfigError &error) {
        if (error.file.empty()) error.file = manifest;
        throw;
    }
    ancestors.erase(canonical);
}

void build_project(const fs::path &manifest, const fs::path &out, std::string profile,
                   const std::string &selected_target, const std::string &triplet_override,
                   const tavl_value &overrides, unsigned jobs) {
    const auto root = manifest.parent_path();
    std::deque<Project> projects;
    std::set<fs::path> ancestors;
    load_project(projects, ancestors, manifest, {}, std::move(profile), triplet_override);
    const auto &project = projects.front();
    profile = project.profile;
    const auto &document = project.document;
    const auto project_name = require_string(find_field(document, "project"), "project");
    std::vector<Target> targets;
    const Platform platform{target_triplet, "linux", "x86_64"};
    for (const auto &entry : projects) {
        try {
            read_targets(targets, entry, ConditionContext{platform, platform, entry.profile});
        } catch (ConfigError &error) {
            if (error.file.empty()) error.file = entry.manifest;
            throw;
        }
    }
    std::map<std::string_view, const Target *> names;
    for (const auto &target : targets) {
        const auto [previous, inserted] = names.emplace(target.name, &target);
        if (!inserted) {
            ConfigError error(target.position, "duplicate workspace target '" + target.name + "'");
            error.file = target.project->manifest;
            error.previous = previous->second->position;
            error.previous_file = previous->second->project->manifest;
            throw error;
        }
    }
    std::vector<size_t> selected;
    if (!selected_target.empty()) {
        const auto index = find_target(targets, {}, {}, selected_target, {});
        if (!index) throw ConfigError({}, "unknown target: " + selected_target);
        const auto &target = targets[*index];
        if (!target.enabled) throw ConfigError(target.position, "target '" + target.name + "' is disabled");
        selected.push_back(*index);
    } else {
        const auto *table = find_field(document, "targets");
        const auto used_as_hook = table ? hook_names(*table) : std::set<std::string>{};
        for (size_t i = 0; i < targets.size(); ++i) {
            const auto &target = targets[i];
            if (!target.project->mount.empty() || !target.enabled) continue;
            if (target.steps_only && (used_as_hook.contains(target.local_name) ||
                                      used_as_hook.contains(target.short_name))) continue;
            selected.push_back(i);
        }
    }
    if (selected.empty()) throw ConfigError(document.position, "no enabled root build targets");
    const auto roots = expand_groups(targets, selected);
    const auto graph = collect_graph(targets, roots);
    std::set<fs::path> outputs;
    const auto publish = [&](const Target &target, const fs::path &path) {
        if (!outputs.insert(path).second) {
            throw ConfigError(target.position, "multiple outputs for " + path.generic_string());
        }
    };
    std::set<size_t> published_dynamic;
    for (const auto index : roots) {
        const auto &target = targets[index];
        if (target.executable) publish(target, target.executable_path());
        if (target.static_library) publish(target, target.library_path(".talib"));
        if (target.dynamic_library) published_dynamic.insert(index);
        if (target.executable || target.dynamic_library) {
            const auto startup = startup_libraries(targets, index);
            published_dynamic.insert(startup.begin(), startup.end());
        }
        for (const auto &block : target.exports) publish(target, target.contract_path(block));
    }
    for (const auto index : published_dynamic)
        publish(targets[index], targets[index].library_path(".tadyn"));
    for (const auto index : graph.active) {
        const auto &target = targets[index];
        if (target.steps_only) continue;
        auto effective = target.project->settings;
        overlay(effective, target.config);
        check_backend_options(effective);
    }
    configure_parameters(targets, roots, graph, project, overrides);

    const auto destination = fs::absolute(out.empty() ? root / "out" : out) / profile;
    fs::create_directories(destination);
    ScratchDir scratch("build", destination);
    if (scratch.path.empty()) throw std::runtime_error("cannot start build");
    const auto staging = scratch.path / "artifacts";
    const auto signing = signing_options(project, scratch.path);
    const auto actions = plan_actions(targets, roots, graph, staging, scratch.path, outputs, signing);
    for (const auto &output : outputs) {
        for (auto parent = output.parent_path(); !parent.empty(); parent = parent.parent_path()) {
            if (outputs.contains(parent)) {
                throw std::runtime_error("output is also used as a directory: " + parent.generic_string());
            }
        }
    }

    run_actions(actions, jobs, manifest, scratch.path, profile);
    // Prepare destinations before publishing completed files from the same filesystem.
    for (const auto &output : outputs) {
        const auto path = destination / output;
        if (fs::is_directory(path)) throw std::runtime_error("output is a directory: " + path.string());
        fs::create_directories(path.parent_path());
    }
    for (const auto &output : outputs) {
        fs::rename(staging / output, destination / output);
        std::cout << "OK build " << project_name << '/' << profile << " " << (destination / output).string() << '\n';
    }
}

} // namespace

int cmd_build(int argc, char **argv) {
    fs::path manifest;
    fs::path out;
    std::string profile, target, triplet;
    auto overrides = tavl_value::make_object();
    unsigned jobs = 0;
    for (int i = 2; i < argc; ++i) {
        const std::string_view arg = argv[i];
        const bool has_value = i + 1 < argc && argv[i + 1][0] && !std::string_view(argv[i + 1]).starts_with("--");
        if (arg == "--file" && manifest.empty() && has_value) {
            manifest = argv[++i];
        } else if (arg == "--out" && out.empty() && has_value) {
            out = argv[++i];
        } else if ((arg == "--profile" || arg == "-p") && profile.empty() && has_value) {
            profile = argv[++i];
        } else if (arg == "--triplet" && triplet.empty() && has_value) {
            triplet = argv[++i];
        } else if (arg == "--set" && has_value) {
            tavl_value value;
            std::string message;
            const std::string assignment = argv[++i];
            if (!ta_comp::parse_tavl_document(assignment, value, message) || value.fields.size() != 1) {
                std::cerr << "error: --set requires a single name=value for a project parameter\n";
                return 1;
            }
            auto &[name, setting] = value.fields.front();
            if (find_field(overrides, name)) {
                std::cerr << "error: repeated --set for '" << name << "'\n";
                return 1;
            }
            setting.position = {};
            setting.key_position = {};
            overrides.fields.emplace_back(std::move(name), std::move(setting));
        } else if ((arg == "--jobs" || arg.starts_with("-j")) && jobs == 0) {
            std::string_view count = "";
            if (arg.starts_with("-j") && arg.size() > 2) {
                count = arg.substr(2);
            } else if (has_value) {
                count = argv[++i];
            }
            const auto [end, error] = std::from_chars(count.data(), count.data() + count.size(), jobs);
            if (error != std::errc{} || end != count.data() + count.size() || jobs == 0) {
                std::cerr << "error: --jobs requires a positive integer\n";
                return 1;
            }
        } else if (!arg.empty() && !arg.starts_with("-") && target.empty()) {
            target = arg;
        } else {
            std::cerr << "error: unexpected or incomplete argument in build: " << arg << '\n';
            return 1;
        }
    }
    try {
        if (manifest.empty()) {
            const fs::path config = "build.cfg";
            const fs::path tavl = "build.tavl";
            const bool has_config = fs::exists(config);
            const bool has_tavl = fs::exists(tavl);
            if (has_config && has_tavl) {
                std::cerr << "error: both build.cfg and build.tavl exist. Select a manifest with --file\n";
                return 1;
            }
            if (!has_config && !has_tavl) {
                std::cerr << "error: cannot find build.cfg or build.tavl in the current directory\n";
                return 1;
            }
            manifest = has_tavl ? tavl : config;
        }
        build_project(fs::absolute(manifest), out, profile, target, triplet, overrides, jobs == 0 ? 1 : jobs);
        return 0;
    } catch (const ConfigError &error) {
        const auto file = error.file.empty() ? manifest : error.file;
        std::cerr << location_text(file, error.position) << ": error: " << error.what() << '\n';
        if (error.previous.line) {
            std::cerr << location_text(error.previous_file.empty() ? file : error.previous_file, error.previous)
                      << ": note: previous declaration\n";
        }
        return 1;
    } catch (const std::exception &error) {
        std::cerr << "error: " << manifest.string() << ": " << error.what() << '\n';
        return 1;
    }
}

} // namespace ta_tools
