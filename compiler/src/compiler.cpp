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
  const module_hir_config config{opts.compiler_id, opts.target_triplet, k_edition, build_cfg};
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

  for (const auto &sm : opts.source_modules) {
    const std::string where = sm.path.empty() ? sm.mod_name : sm.path;
    if (!sm.hir.empty()) {
      resolved_source_module rm{sm.mod_name, {}, true, true, &sm.hir};
      module_hir_config have;
      std::string err;
      if (!read_module_hir(sm.hir.data(), sm.hir.size(), rm.ast, have, err, true)) {
        out.error = "invalid module HIR '" + where + "': " + err;
        return out;
      }
      if (auto why = module_hir_config_mismatch(have, config); !why.empty()) {
        out.error = "module HIR '" + where + "' cannot be used here: " + why;
        return out;
      }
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
      if (has_exp(imp.block) || has_mod()) continue;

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
        // 2. Multi-file source module directory `<root>/<family>/<name>/*.ta`
        {
          module_ast dir_mod;
          std::string derr;
          if (load_source_module_from_dir(base, imp.primary, dir_mod, derr)) {
            resolved_mods.push_back({imp.primary, std::move(dir_mod)});
            found_any = true;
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
            found_any = true;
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

  // A contract presented for a block of a module also read from source binds that block, so it
  // must be the contract the module's own declarations give for this target. A wrong one stops
  // the build: the module's code is never used in its place.
  {
    auto hex = [](const uint8_t *h) {
      static const char digits[] = "0123456789abcdef";
      std::string text;
      for (size_t i = 0; i < TA_HASH_SIZE; ++i) {
        text.push_back(digits[h[i] >> 4]);
        text.push_back(digits[h[i] & 15]);
      }
      return text;
    };
    struct module_contracts {
      std::vector<emitted_export_block> blocks;
      std::map<std::string, std::vector<std::string>> source_only;
    };
    std::map<const resolved_source_module *, module_contracts> expected;
    std::set<std::pair<std::string, std::string>> presented;
    for (const auto &e : resolved_exps) {
      if (!presented.insert({e.lib_name, e.block_name}).second) {
        out.error = "two contracts given for '" + e.lib_name + "::" + e.block_name + "'";
        return out;
      }
    }
    for (const auto &e : resolved_exps) {
      const resolved_source_module *src = nullptr;
      for (const auto &rm : resolved_mods) {
        if (rm.mod_name == e.lib_name || rm.ast.module_name == e.lib_name) {
          src = &rm;
          break;
        }
      }
      if (!src) continue;
      const std::string what = "'" + e.lib_name + "::" + e.block_name + "'";
      ta_export_view_t view{};
      if (ta_parse_export_block(e.bytes.data(), e.bytes.size(), &view) != TA_OK) {
        out.error = "invalid .taexp for " + what;
        return out;
      }
      const std::string triplet = view.header.target_triplet;
      const std::string got = hex(view.exec_api_hash);
      ta_export_view_free(&view);
      if (triplet != opts.target_triplet) {
        out.error = "target triplet mismatch in contract " + what + ": expected " + opts.target_triplet + ", got " + triplet;
        return out;
      }
      auto it = expected.find(src);
      if (it == expected.end()) {
        sema_context mctx = sctx;
        mctx.source_name = src->ast.source_files.empty() ? e.lib_name : src->ast.source_files.front();
        mctx.selection_report = false;
        // A module read from its HIR for this client has its names qualified; checked alone it
        // is read again with names as the module itself sees them.
        module_ast own;
        if (src->names_resolved && src->hir) {
          module_hir_config have;
          std::string err;
          if (!read_module_hir(src->hir->data(), src->hir->size(), own, have, err)) {
            out.error = "invalid module HIR for " + what + ": " + err;
            return out;
          }
        }
        auto msema = analyze_module(src->names_resolved && src->hir ? own : src->ast, false, mctx);
        if (!msema.ok()) {
          out.error = "sema error: " + msema.error + "\n  note: while checking the contract " + what;
          out.error_file = msema.error_file;
          out.error_line = msema.error_line;
          out.error_col = msema.error_col;
          return out;
        }
        module_contracts mc;
        mc.source_only = msema.source_only_exports;
        std::string err;
        if (!build_export_contracts(msema, opts.target_triplet, mc.blocks, err)) {
          out.error = "cannot build the contract of module '" + e.lib_name + "': " + err;
          return out;
        }
        it = expected.emplace(src, std::move(mc)).first;
      }
      const emitted_export_block *want = nullptr;
      for (const auto &b : it->second.blocks) {
        if (b.block_name == e.block_name) want = &b;
      }
      if (auto so = it->second.source_only.find(e.block_name); so != it->second.source_only.end()) {
        out.error = "contract " + what + " binds a block that holds " + so->second.front() +
                    ": a binary contract cannot carry templates or const fn";
        return out;
      }
      if (!want) {
        out.error = "contract " + what + " binds no export block of module '" + e.lib_name + "'";
        return out;
      }
      if (hex(want->api_hash.data()) != got) {
        out.error = "contract " + what + " does not match the module: expected exec_api_hash " +
                    hex(want->api_hash.data()) + ", got " + got;
        return out;
      }
    }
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
    res.module_hir = write_module_hir(mod, sema.top_if_choices, config);
    if (res.module_hir.empty()) {
      res.error = "internal error: the top-level 'const if' choices do not match the module";
      return res;
    }
  }
  res.selection_report = std::move(sema.selection_report);
  clock.lap(times, "module HIR and reports");
  res.phase_times = std::move(times);
  res.analysis_stats = std::move(sema.stats);
  return res;
}

} // namespace ta_comp
