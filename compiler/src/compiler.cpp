// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "ta_compiler/compiler.hpp"

#include "codegen_llvm.hpp"
#include "export_contract.hpp"
#include "ta_runtime/format.h"
#include "mir/mir.hpp"
#include "lexer.hpp"
#include "module_hir.hpp"
#include "parser.hpp"
#include "sema.hpp"
#include "tavl.hpp"

#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <optional>
#include <set>
#include <tuple>
#include <unordered_map>

namespace ta_comp {

namespace {

bool read_file_bytes(const std::filesystem::path &p, std::vector<uint8_t> &out) {
  std::ifstream ifs(p, std::ios::binary | std::ios::ate);
  if (!ifs) return false;
  auto sz = ifs.tellg();
  if (sz < 0) return false;
  out.resize(static_cast<size_t>(sz));
  ifs.seekg(0, std::ios::beg);
  return sz == 0 || static_cast<bool>(ifs.read(reinterpret_cast<char *>(out.data()), sz));
}

std::string hex_hash(const hir_api_hash &hash) {
  static constexpr char digits[] = "0123456789abcdef";
  std::string text;
  for (uint8_t byte : hash) {
    text.push_back(digits[byte >> 4]);
    text.push_back(digits[byte & 15]);
  }
  return text;
}

void record_exports(hir_contracts &result, const std::vector<emitted_export_block> &blocks,
                    const std::map<std::string, std::vector<std::string>> &source_only) {
  for (const auto &[block, reasons] : source_only) {
    if (!reasons.empty()) result.source_only.emplace(block, reasons.front());
  }
  for (const auto &block : blocks) {
    if (!result.source_only.contains(block.block_name)) result.exports.emplace(block.block_name, block.api_hash);
  }
}

// Bodies of a module read from its HIR that wait in the file until the analysis needs them.
size_t count_kept_bodies(const module_ast &m) {
  size_t n = 0;
  auto fns = [&n](const std::vector<fn_decl> &v) {
    for (const auto &f : v) n += f.lazy.src ? 1 : 0;
  };
  fns(m.functions);
  for (const auto &c : m.classes) fns(c.methods);
  for (const auto &i : m.interfaces) fns(i.methods);
  for (const auto &i : m.impls) fns(i.methods);
  for (const auto &t : m.tests) n += t.lazy.src ? 1 : 0;
  return n;
}

void merge_module_ast(module_ast &dst, module_ast &&src) {
  auto append_vec = [](auto &a, auto &&b) {
    a.reserve(a.size() + b.size());
    for (auto &el : b) a.push_back(std::move(el));
  };
  append_vec(dst.imports, std::move(src.imports));
  append_vec(dst.usings, std::move(src.usings));
  append_vec(dst.errors, std::move(src.errors));
  append_vec(dst.consts, std::move(src.consts));
  append_vec(dst.statics, std::move(src.statics));
  append_vec(dst.enums, std::move(src.enums));
  append_vec(dst.interfaces, std::move(src.interfaces));
  append_vec(dst.classes, std::move(src.classes));
  append_vec(dst.export_blocks, std::move(src.export_blocks));
  append_vec(dst.impls, std::move(src.impls));
  append_vec(dst.functions, std::move(src.functions));
  append_vec(dst.tests, std::move(src.tests));
  append_vec(dst.reexports, std::move(src.reexports));
  append_vec(dst.top_if_consts, std::move(src.top_if_consts));
}

bool load_source_module_from_dir(const std::filesystem::path &dir,
                                 const std::string &expected_name,
                                 module_ast &out_mod,
                                 std::string &out_err) {
  namespace fs = std::filesystem;
  if (!fs::is_directory(dir)) return false;
  std::vector<fs::path> ta_files;
  for (const auto &entry : fs::directory_iterator(dir)) {
    if (entry.is_regular_file() && entry.path().extension() == ".ta") {
      ta_files.push_back(entry.path());
    }
  }
  if (ta_files.empty()) return false;
  std::sort(ta_files.begin(), ta_files.end());

  bool first = true;
  for (const auto &fp : ta_files) {
    std::vector<uint8_t> raw;
    if (!read_file_bytes(fp, raw)) {
      out_err = "cannot read source module file '" + fp.string() + "'";
      return false;
    }
    std::string msrc(reinterpret_cast<const char *>(raw.data()), raw.size());
    // Each file's positions name it: file ids count the module's files.
    const uint32_t fid = first ? 0u : static_cast<uint32_t>(out_mod.source_files.size());
    auto mlex = lex_source(msrc, fid);
    if (!mlex.ok()) {
      out_err = "lex error in '" + fp.string() + "': " + mlex.error;
      return false;
    }
    auto mparsed = parse_tokens(mlex.tokens);
    if (!mparsed.ok()) {
      out_err = "parse error in '" + fp.string() + "': " + mparsed.error;
      return false;
    }
    if (first) {
      out_mod = std::move(mparsed.mod);
      if (out_mod.module_name == "main") out_mod.module_name = expected_name;
      out_mod.source_files = {fp.string()};
      first = false;
    } else {
      out_mod.source_files.push_back(fp.string());
      if (mparsed.mod.module_name != out_mod.module_name && mparsed.mod.module_name != "main") {
        out_err = "module name mismatch in '" + fp.string() + "': expected '" +
                  out_mod.module_name + "', got '" + mparsed.mod.module_name + "'";
        return false;
      }
      merge_module_ast(out_mod, std::move(mparsed.mod));
    }
  }
  return true;
}

const char *flow_check_name(mir::flow_check k) {
  switch (k) {
    case mir::flow_check::moved: return "moved";
    case mir::flow_check::return_path: return "return-path";
    case mir::flow_check::borrow_conflict: return "borrow-conflict";
    case mir::flow_check::borrow_escape: return "borrow-escape";
  }
  return "?";
}

} // namespace

class phase_clock {
public:
  void lap(std::vector<std::pair<std::string, double>> &out, std::string name) {
    const auto now = std::chrono::steady_clock::now();
    out.emplace_back(std::move(name), std::chrono::duration<double, std::milli>(now - start_).count());
    start_ = now;
  }

private:
  std::chrono::steady_clock::time_point start_ = std::chrono::steady_clock::now();
};

// The language edition a module's HIR is prepared for.
constexpr const char *k_edition = "v0";

compile_output compile_parsed(module_ast mod, bool main_bound, const module_hir_config *main_config,
                              const compile_options &opts, std::vector<std::pair<std::string, double>> times);

compile_output compile_source(const std::string &source, const compile_options &opts) {
  compile_output out;
  phase_clock clock;

  auto lex = lex_source(source, 0);
  if (!lex.ok()) {
    out.error_file = opts.source_name;
    out.error = "lex error: " + lex.error;
    return out;
  }

  auto parsed = parse_tokens(lex.tokens);
  if (!parsed.ok()) {
    out.error_file = opts.source_name;
    out.error = "parse error: " + parsed.error;
    return out;
  }
  parsed.mod.source_files.push_back(opts.source_name);

  // Multi-file module compilation: lex, parse, and merge all extra `.ta` files of the same module
  for (const auto &[efname, esrc] : opts.extra_sources) {
    uint32_t fid = static_cast<uint32_t>(parsed.mod.source_files.size());
    parsed.mod.source_files.push_back(efname);
    auto elex = lex_source(esrc, fid);
    if (!elex.ok()) {
      out.error_file = efname;
      out.error = "lex error: " + elex.error;
      return out;
    }
    auto eparsed = parse_tokens(elex.tokens);
    if (!eparsed.ok()) {
      out.error_file = efname;
      out.error = "parse error: " + eparsed.error;
      return out;
    }
    if (eparsed.mod.module_name != parsed.mod.module_name) {
      out.error_file = efname;
      out.error = "module name mismatch in multi-file build ('" + efname + "'): expected '" +
                  parsed.mod.module_name + "', got '" + eparsed.mod.module_name + "'";
      return out;
    }
    merge_module_ast(parsed.mod, std::move(eparsed.mod));
  }

  std::vector<std::pair<std::string, double>> times;
  clock.lap(times, "parse");
  return compile_parsed(std::move(parsed.mod), false, nullptr, opts, std::move(times));
}

compile_output compile_module_hir(const std::vector<uint8_t> &hir, const compile_options &opts) {
  compile_output out;
  phase_clock clock;
  module_ast mod;
  module_hir_config config;
  std::string err;
  if (!read_module_hir(hir.data(), hir.size(), mod, config, err)) {
    out.error_file = opts.source_name;
    out.error = "invalid module HIR: " + err;
    return out;
  }
  std::vector<std::pair<std::string, double>> times;
  clock.lap(times, "read module HIR");
  return compile_parsed(std::move(mod), true, &config, opts, std::move(times));
}

compile_output compile_parsed(module_ast mod, bool main_bound, const module_hir_config *main_config,
                              const compile_options &opts, std::vector<std::pair<std::string, double>> times) {
  compile_output out;
  phase_clock clock;

  // Build `ta::build` TAVL configuration from compiler defaults + --define-file + --define
  tavl_value build_cfg = tavl_value::make_object();
  build_cfg.fields.push_back({"target", tavl_value::make_str(opts.target_triplet)});
  build_cfg.fields.push_back({"triplet", tavl_value::make_str(opts.target_triplet)});
  const std::set<std::string> reserved_build_keys = {"target", "triplet"};

  for (const auto &df_path : opts.define_files) {
    std::vector<uint8_t> raw;
    if (!read_file_bytes(df_path, raw)) {
      out.error = "cannot read --define-file: " + df_path;
      return out;
    }
    std::string df_src(reinterpret_cast<const char *>(raw.data()), raw.size());
    tavl_value doc;
    std::string terr;
    if (!parse_tavl_document(df_src, doc, terr)) {
      out.error = "error in --define-file '" + df_path + "': " + terr;
      return out;
    }
    if (!merge_tavl_objects(build_cfg, doc, reserved_build_keys, terr)) {
      out.error = "error merging --define-file '" + df_path + "': " + terr;
      return out;
    }
  }
  for (const auto &def_arg : opts.defines) {
    tavl_value doc;
    std::string terr;
    if (!parse_tavl_document(def_arg, doc, terr)) {
      out.error = "error in --define '" + def_arg + "': " + terr;
      return out;
    }
    if (!merge_tavl_objects(build_cfg, doc, reserved_build_keys, terr)) {
      out.error = "error merging --define '" + def_arg + "': " + terr;
      return out;
    }
  }
  // A module's HIR is used only under the configuration it was prepared for.
  module_hir_config config{opts.compiler_id, opts.target_triplet, k_edition, build_cfg};
  if (main_config) {
    if (auto why = module_hir_config_mismatch(*main_config, config); !why.empty()) {
      out.error_file = opts.source_name;
      out.error = "module HIR of '" + mod.module_name + "' cannot be used here: " + why;
      return out;
    }
  }

  // Resolve imported .taexp contracts and imported source modules (explicit opts + sys_roots + search_paths)
  std::vector<imported_export_input> resolved_exps = opts.library_exports;
  std::vector<resolved_source_module> resolved_mods;
  std::map<std::string, hir_contracts> contracts;
  size_t hir_bodies_kept = 0; // bodies of imported modules left in their HIR until needed

  for (const auto &sm : opts.source_modules) {
    const std::string where = sm.path.empty() ? sm.mod_name : sm.path;
    if (!sm.hir.empty()) {
      resolved_source_module rm{sm.mod_name, {}, true, true};
      module_hir_config have;
      std::string err;
      if (!read_module_hir(sm.hir.data(), sm.hir.size(), rm.ast, have, err, {true, true, where})) {
        out.error = "invalid module HIR '" + where + "': " + err;
        return out;
      }
      if (auto why = module_hir_config_mismatch(have, config); !why.empty()) {
        out.error = "module HIR '" + where + "' cannot be used here: " + why;
        return out;
      }
      contracts.emplace(sm.mod_name, std::move(have.contracts));
      hir_bodies_kept += count_kept_bodies(rm.ast);
      resolved_mods.push_back(std::move(rm));
      continue;
    }
    auto mlex = lex_source(sm.source);
    if (!mlex.ok()) {
      out.error = "lex error in imported module '" + sm.mod_name + "': " + mlex.error;
      return out;
    }
    auto mparsed = parse_tokens(mlex.tokens);
    if (!mparsed.ok()) {
      out.error = "parse error in imported module '" + sm.mod_name + "': " + mparsed.error;
      return out;
    }
    mparsed.mod.source_files = {where};
    resolved_mods.push_back({sm.mod_name, std::move(mparsed.mod)});
  }

  // Collect all import declarations recursively (including inside top-level `const if`),
  // and iteratively resolve transitive imports from loaded source modules until fixed point!
  std::vector<import_decl> pending_imports;
  auto collect_imports = [&](auto &self, const module_ast &m) -> void {
    for (const auto &imp : m.imports) pending_imports.push_back(imp);
    for (const auto &tic : m.top_if_consts) {
      if (tic.then_mod) self(self, *tic.then_mod);
      if (tic.else_mod) self(self, *tic.else_mod);
    }
  };
  collect_imports(collect_imports, mod);
  size_t scanned_mods = 0;

  // Ordered search roots: system roots first, then user/package search_paths
  std::vector<std::string> roots;
  roots.reserve(opts.sys_roots.size() + opts.search_paths.size());
  for (const auto &r : opts.sys_roots) roots.push_back(r);
  for (const auto &r : opts.search_paths) roots.push_back(r);

  // A discovered module ends the search at its root, after checking that root's
  // contract for each requested block. An explicitly supplied module skips discovery.
  std::map<std::string, std::string> source_roots;
  size_t imp_cursor = 0;
  while (imp_cursor < pending_imports.size() || scanned_mods < resolved_mods.size()) {
    while (scanned_mods < resolved_mods.size()) {
      collect_imports(collect_imports, resolved_mods[scanned_mods].ast);
      scanned_mods++;
    }
    if (imp_cursor >= pending_imports.size()) break;
    const import_decl imp = pending_imports[imp_cursor++];
    auto has_exp = [&](const std::string &blk) {
      for (const auto &re : resolved_exps) {
        if (re.lib_name == imp.primary && (blk.empty() || re.block_name == blk)) return true;
      }
      return false;
    };
    auto has_mod = [&]() {
      for (const auto &rm : resolved_mods) {
        if (rm.mod_name == imp.primary || rm.ast.module_name == imp.primary) return true;
      }
      return false;
    };

    if (imp.is_logical_path) {
      std::string want_blk = imp.block.empty() ? "v1" : imp.block;
      // A source found for a previous namespace does not decide this block.
      // Only an explicit module input suppresses discovery of adjacent contracts.
      const auto root = source_roots.find(imp.primary);
      if ((!imp.is_source_mod && has_exp(want_blk)) || (has_mod() && root == source_roots.end())) continue;

      bool found_any = false;
      for (const auto &dir : roots) {
        std::filesystem::path base = std::filesystem::path(dir) / imp.primary;
        // 1. Library `.taexp` contract (unless explicitly `import mod`)
        if (!imp.is_source_mod) {
          std::vector<std::filesystem::path> exp_cands = {
            base / (want_blk + ".taexp"),
            std::filesystem::path(dir) / (imp.primary + "." + want_blk + ".taexp")
          };
          if (imp.block.empty()) {
            exp_cands.push_back(std::filesystem::path(dir) / (imp.primary + ".taexp"));
          }
          for (const auto &cand : exp_cands) {
            std::vector<uint8_t> raw;
            if (read_file_bytes(cand, raw)) {
              resolved_exps.push_back({imp.primary, want_blk, std::move(raw), true});
              found_any = true;
              break;
            }
          }
          if (found_any) break;
        }
        if (root != source_roots.end()) {
          if (root->second == dir) break;
          continue;
        }
        // 2. Multi-file source module directory `<root>/<family>/<name>/*.ta`
        {
          module_ast dir_mod;
          std::string derr;
          if (load_source_module_from_dir(base, imp.primary, dir_mod, derr)) {
            resolved_mods.push_back({imp.primary, std::move(dir_mod)});
            source_roots.emplace(imp.primary, dir);
            break;
          }
          if (!derr.empty()) {
            out.error = derr;
            return out;
          }
        }
        // 3. Single-file source module `<root>/<family>/<name>.ta`
        {
          std::filesystem::path cand = std::filesystem::path(dir) / (imp.primary + ".ta");
          std::vector<uint8_t> raw;
          if (read_file_bytes(cand, raw)) {
            std::string msrc(reinterpret_cast<const char *>(raw.data()), raw.size());
            auto mlex = lex_source(msrc);
            if (!mlex.ok()) {
              out.error = "lex error in '" + cand.string() + "': " + mlex.error;
              return out;
            }
            auto mparsed = parse_tokens(mlex.tokens);
            if (!mparsed.ok()) {
              out.error = "parse error in '" + cand.string() + "': " + mparsed.error;
              return out;
            }
            resolved_mods.push_back({imp.primary, std::move(mparsed.mod)});
            source_roots.emplace(imp.primary, dir);
            break;
          }
        }
      }
      continue;
    }

    if (imp.is_source_mod) {
      if (!has_mod()) {
        for (const auto &dir : roots) {
          std::filesystem::path base = std::filesystem::path(dir) / imp.primary;
          module_ast dir_mod;
          std::string derr;
          if (load_source_module_from_dir(base, imp.primary, dir_mod, derr)) {
            resolved_mods.push_back({imp.primary, std::move(dir_mod)});
            break;
          }
          if (!derr.empty()) {
            out.error = derr;
            return out;
          }
          std::filesystem::path cand = std::filesystem::path(dir) / (imp.primary + ".ta");
          std::vector<uint8_t> raw;
          if (read_file_bytes(cand, raw)) {
            std::string msrc(reinterpret_cast<const char *>(raw.data()), raw.size());
            auto mlex = lex_source(msrc);
            if (!mlex.ok()) {
              out.error = "lex error in '" + cand.string() + "': " + mlex.error;
              return out;
            }
            auto mparsed = parse_tokens(mlex.tokens);
            if (!mparsed.ok()) {
              out.error = "parse error in '" + cand.string() + "': " + mparsed.error;
              return out;
            }
            resolved_mods.push_back({imp.primary, std::move(mparsed.mod)});
            break;
          }
        }
      }
    } else {
      if (!has_exp(imp.block)) {
        for (const auto &dir : roots) {
          std::filesystem::path cand =
              std::filesystem::path(dir) / (imp.primary + "." + imp.block + ".taexp");
          std::vector<uint8_t> raw;
          if (read_file_bytes(cand, raw)) {
            resolved_exps.push_back({imp.primary, imp.block, std::move(raw), true});
            break;
          }
        }
      }
    }
  }

  clock.lap(times, "find and read imported modules");
  auto bind = [&](module_ast &module) {
    auto error = bind_implementations(module);
    if (error.empty()) return true;
    out.error = "sema error: " + error;
    return false;
  };
  if (!main_bound && !bind(mod)) return out;
  for (auto &rm : resolved_mods) if (!rm.bound && !bind(rm.ast)) return out;

  sema_context sctx;
  sctx.target_triplet = opts.target_triplet;
  sctx.source_name = mod.source_files.empty() ? opts.source_name : mod.source_files.front();
  sctx.build_config = &build_cfg;
  sctx.library_exports = &resolved_exps;
  sctx.source_modules = &resolved_mods;
  sctx.selection_report = opts.selection_report;
  sctx.local_unit = opts.local_unit && main_config;

  // Index the explicit and discovered names together. Aliases of one input are fine,
  // but two different inputs must never share a declaration or storage by accident.
  std::map<std::string, const resolved_source_module *> modules;
  for (const auto &rm : resolved_mods) {
    for (const auto &name : {rm.mod_name, rm.ast.module_name}) {
      if (name.empty()) continue;
      auto [it, fresh] = modules.emplace(name, &rm);
      if (!fresh && it->second != &rm) {
        out.error = "ambiguous module '" + name + "': supplied by both '" + it->second->mod_name +
                    "' and '" + rm.mod_name + "'";
        return out;
      }
    }
  }

  // HIR already carries canonical target-specific hashes. Only raw sources need a
  // separate analysis, once per module, when a contract is requested or recorded.
  auto contracts_for = [&](const resolved_source_module &src) -> const hir_contracts * {
    if (auto it = contracts.find(src.mod_name); it != contracts.end()) return &it->second;
    sema_context mctx = sctx;
    mctx.source_name = src.ast.source_files.empty() ? src.mod_name : src.ast.source_files.front();
    mctx.selection_report = false;
    mctx.local_unit = false;
    auto checked = analyze_module(src.ast, false, mctx);
    if (!checked.ok()) {
      out.error = "sema error: " + checked.error + "\n  note: while checking the contract of '" + src.mod_name + "'";
      out.error_file = checked.error_file;
      out.error_line = checked.error_line;
      out.error_col = checked.error_col;
      return nullptr;
    }
    std::vector<emitted_export_block> blocks;
    std::string err;
    if (!build_export_contracts(checked, opts.target_triplet, blocks, err)) {
      out.error = "cannot build the contract of module '" + src.mod_name + "': " + err;
      return nullptr;
    }
    auto &result = contracts[src.mod_name];
    record_exports(result, blocks, checked.source_only_exports);
    return &result;
  };

  std::map<hir_block_key, hir_api_hash> presented;
  for (const auto &e : resolved_exps) {
    const std::string what = "'" + e.lib_name + "::" + e.block_name + "'";
    auto [it, fresh] = presented.try_emplace({e.lib_name, e.block_name});
    if (!fresh) {
      out.error = "two contracts given for " + what;
      return out;
    }
    ta_export_view_t view{};
    if (ta_parse_export_block(e.bytes.data(), e.bytes.size(), &view) != TA_OK) {
      out.error = "invalid .taexp for " + what;
      return out;
    }
    const std::string triplet = view.header.target_triplet;
    std::copy_n(view.exec_api_hash, it->second.size(), it->second.begin());
    ta_export_view_free(&view);
    if (triplet != opts.target_triplet) {
      out.error = "target triplet mismatch in contract " + what + ": expected " + opts.target_triplet + ", got " + triplet;
      return out;
    }
    const hir_contracts *owner = nullptr;
    if (main_config && opts.local_unit && e.lib_name == mod.module_name) {
      owner = &main_config->contracts;
    } else if (auto src = modules.find(e.lib_name); src != modules.end()) {
      owner = contracts_for(*src->second);
      if (!owner) return out;
    }
    if (!owner) continue;
    if (auto so = owner->source_only.find(e.block_name); so != owner->source_only.end()) {
      out.error = "contract " + what + " binds a block that holds " + so->second +
                  ": a binary contract cannot carry templates or const fn";
      return out;
    }
    auto want = owner->exports.find(e.block_name);
    if (want == owner->exports.end()) {
      out.error = "contract " + what + " binds no export block of module '" + e.lib_name + "'";
      return out;
    }
    if (want->second != it->second) {
      out.error = "contract " + what + " does not match the module: expected exec_api_hash " +
                  hex_hash(want->second) + ", got " + hex_hash(it->second);
      return out;
    }
  }

  // An expectation belongs to the module that was prepared, not to the client's
  // choice of provider. A matching local module may replace a binary dependency.
  auto check_dependencies = [&](const std::string &name, const hir_contracts &saved, bool importing) {
    for (const auto &[key, expected] : saved.dependencies) {
      const hir_api_hash *got = nullptr;
      if (auto it = presented.find(key); it != presented.end()) {
        got = &it->second;
      } else if (auto src = modules.find(key.first); src != modules.end()) {
        const auto *local = contracts_for(*src->second);
        if (!local) return false;
        if (auto block = local->exports.find(key.second); block != local->exports.end()) got = &block->second;
      } else if (importing) {
        // An unopened body may be the only user. As with a source import, its
        // dependency is required when that body is compiled, not at declaration lookup.
        continue;
      }
      if (got && *got == expected) continue;
      out.error = "contract '" + key.first + "::" + key.second + "' required by module HIR '" + name +
                  "': expected exec_api_hash " + hex_hash(expected) +
                  (got ? ", got " + hex_hash(*got) : ", missing contract");
      return false;
    }
    return true;
  };
  if (main_config && !check_dependencies(mod.module_name, main_config->contracts, false)) return out;
  for (const auto &rm : resolved_mods) {
    if (rm.names_resolved && !check_dependencies(rm.mod_name, contracts.at(rm.mod_name), true)) return out;
  }

  clock.lap(times, "check contracts");
  auto sema = analyze_module(mod, opts.include_tests, sctx);
  if (!sema.ok()) {
    out.error = "sema error: " + sema.error;
    out.error_file = sema.error_file;
    out.error_line = sema.error_line;
    out.error_col = sema.error_col;
    return out;
  }

  if (opts.emit_module_hir) {
    // Only selected imports belong in the HIR. A block used only in an uninstantiated
    // template still matters, while unused --import-exp inputs and dead branches do not.
    for (const auto &imp : sema.module_imports) {
      const hir_block_key key{imp.primary, imp.block.empty() ? "v1" : imp.block};
      if (auto src = modules.find(imp.primary); src != modules.end()) {
        const auto *dep = contracts_for(*src->second);
        if (!dep) return out;
        for (const auto &[block, hash] : dep->exports) {
          if (imp.block.empty() || block == imp.block) config.contracts.dependencies[{imp.primary, block}] = hash;
        }
      } else if (auto it = presented.find(key); it != presented.end()) {
        config.contracts.dependencies.emplace(key, it->second);
      }
    }
  }

  {
    // The analysis in its steps; what follows them is its last part.
    clock.lap(times, "sema");
    double total = times.back().second;
    times.pop_back();
    for (const auto &p : sema.phase_ms) {
      times.push_back(p);
      total -= p.second;
    }
    times.emplace_back("sema: import requirements and report", total);
  }
  mir::module m = mir::lower_module(sema);
  {
    // Moves, initialization, return paths and borrows are checked on MIR. The error is the first
    // finding by position; a finding on a compiler temporary alone is a defect of the lowering.
    std::optional<mir::flow_finding> first;
    std::string first_fn;
    auto before = [](const mir::flow_finding &a, const mir::flow_finding &b) {
      if (a.internal != b.internal) return !a.internal;
      return std::tie(a.loc.file_id, a.loc.line, a.loc.col) < std::tie(b.loc.file_id, b.loc.line, b.loc.col);
    };
    for (const auto &b : m.bodies) {
      std::string verr;
      if (!mir::validate(sema, b, verr)) {
        out.error = "internal error: invalid MIR for " + sema.functions[b.fn_index].source_name + ": " + verr;
        return out;
      }
      auto findings = mir::check_flow(sema, b);
      for (auto &f : mir::check_borrows(sema, b)) findings.push_back(std::move(f));
      for (auto &f : findings) {
        if (opts.flow_report) {
          out.flow_report.push_back(std::string(f.internal ? "internal " : "") + flow_check_name(f.kind) + " in " +
                                    sema.functions[b.fn_index].source_name + ": " + std::to_string(f.loc.line) + ":" +
                                    std::to_string(f.loc.col) + ": " + f.msg);
        }
        if (!first || before(f, *first)) {
          first = std::move(f);
          first_fn = sema.functions[b.fn_index].source_name;
        }
      }
    }
    if (first) {
      const auto &f = *first;
      const std::string where = std::to_string(f.loc.line) + ":" + std::to_string(f.loc.col) + ": ";
      out.error = f.internal ? "internal error: " + where + "in " + first_fn + ": " + f.msg : "error: " + where + f.msg;
      out.error_file = f.loc.file_id < mod.source_files.size() ? mod.source_files[f.loc.file_id] : opts.source_name;
      out.error_line = f.loc.line;
      out.error_col = f.loc.col;
      return out;
    }
  }
  if (!m.skipped.empty()) {
    const auto &s = m.skipped.front();
    out.error = "unsupported: " + std::to_string(s.loc.line) + ":" + std::to_string(s.loc.col) + ": in function '" +
                sema.functions[s.fn_index].source_name + "': " + s.reason;
    out.error_file = s.loc.file_id < mod.source_files.size() ? mod.source_files[s.loc.file_id] : opts.source_name;
    out.error_line = s.loc.line;
    out.error_col = s.loc.col;
    return out;
  }

  for (auto &b : m.bodies) {
    mir::elaborate_drops(sema, b);
    std::string verr;
    if (!mir::validate(sema, b, verr)) {
      out.error = "internal error: invalid MIR after drop elaboration for " + sema.functions[b.fn_index].source_name +
                  ": " + verr;
      return out;
    }
  }

  clock.lap(times, "MIR and flow checks");
  auto res = emit_llvm_taobj(sema, opts, m);
  if (!res.ok()) return res;
  {
    clock.lap(times, "codegen");
    double total = times.back().second;
    times.pop_back();
    for (const auto &p : res.phase_times) {
      times.push_back(p);
      total -= p.second;
    }
    times.emplace_back("codegen: object metadata", total);
  }
  if (opts.emit_mir) res.mir_text = mir::print_module(sema, m);
  if (opts.emit_module_hir) {
    if (opts.local_unit && main_config) {
      config.contracts = main_config->contracts;
    } else {
      record_exports(config.contracts, res.exports, sema.source_only_exports);
    }
    res.module_hir = write_module_hir(mod, sema.top_if_choices, config, opts.module_hir_repr);
    if (res.module_hir.empty()) {
      res.error = "internal error: the top-level 'const if' choices do not match the module";
      return res;
    }
  }
  res.selection_report = std::move(sema.selection_report);
  clock.lap(times, "module HIR and reports");
  res.phase_times = std::move(times);
  res.analysis_stats = std::move(sema.stats);
  if (hir_bodies_kept) res.analysis_stats.emplace_back("module bodies kept in HIR", double(hir_bodies_kept));
  return res;
}

} // namespace ta_comp
