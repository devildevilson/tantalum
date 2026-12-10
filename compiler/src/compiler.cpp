// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "ta_compiler/compiler.hpp"

#include "codegen_llvm.hpp"
#include "mir/mir.hpp"
#include "lexer.hpp"
#include "parser.hpp"
#include "sema.hpp"
#include "tavl.hpp"

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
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
    auto mlex = lex_source(msrc);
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
      first = false;
    } else {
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

const char *flow_check_name(flow_check k) {
  switch (k) {
    case flow_check::moved: return "moved";
    case flow_check::return_path: return "return-path";
    case flow_check::borrow_conflict: return "borrow-conflict";
    case flow_check::borrow_escape: return "borrow-escape";
  }
  return "?";
}

// Compares the flow diagnostics of sema with the findings of the MIR analyses, function by
// function and check by check. `complete`: sema checked every function (else only the functions
// sema reported on are compared). `dump`: the MIR of a function that diverges follows its lines.
std::string shadow_compare(const sema_result &sema, const std::string &source_name, bool complete, bool dump) {
  std::ostringstream rep;
  std::unordered_map<std::string, uint32_t> by_sym;
  for (uint32_t i = 0; i < sema.functions.size(); ++i) by_sym.emplace(sema.functions[i].elf_symbol, i);

  // function -> check -> first sema diagnostic
  std::map<uint32_t, std::map<flow_check, const flow_diag *>> sema_has;
  for (const auto &d : sema.flow_diags) {
    auto it = by_sym.find(d.fn_sym);
    if (it == by_sym.end()) {
      rep << "mir-shadow: " << source_name << ": " << flow_check_name(d.kind) << " not compared (outside a function '"
          << d.fn_sym << "'): " << d.msg << "\n";
      continue;
    }
    sema_has[it->second].emplace(d.kind, &d);
  }

  mir::module m = mir::lower_module(sema);
  std::set<uint32_t> lowered;
  for (const auto &b : m.bodies) {
    lowered.insert(b.fn_index);
    const std::string &fname = sema.functions[b.fn_index].source_name;
    if (!complete && !sema_has.count(b.fn_index)) continue;
    std::string verr;
    if (!mir::validate(sema, b, verr)) {
      rep << "mir-shadow: " << source_name << ": internal: invalid MIR for " << fname << ": " << verr << "\n";
      continue;
    }
    auto findings = mir::check_flow(sema, b);
    for (auto &f : mir::check_borrows(sema, b)) findings.push_back(std::move(f));
    std::map<flow_check, const mir::flow_finding *> mir_has;
    for (const auto &f : findings) {
      if (!f.internal) mir_has.emplace(f.kind, &f);
    }
    // A finding on a compiler temporary alone is a defect of the lowering (or one sema cannot
    // see); next to a finding on a variable it is the same error seen twice.
    for (const auto &f : findings) {
      if (!f.internal || mir_has.count(f.kind)) continue;
      rep << "mir-shadow: " << source_name << ": internal in " << fname << ": " << f.loc.line << ":" << f.loc.col << ": "
          << f.msg << "\n";
    }
    auto sit = sema_has.find(b.fn_index);
    const size_t before = rep.tellp();
    for (flow_check k : {flow_check::moved, flow_check::return_path, flow_check::borrow_conflict,
                         flow_check::borrow_escape}) {
      const flow_diag *sd = nullptr;
      if (sit != sema_has.end()) {
        auto kit = sit->second.find(k);
        if (kit != sit->second.end()) sd = kit->second;
      }
      auto mit = mir_has.find(k);
      const mir::flow_finding *mf = mit == mir_has.end() ? nullptr : mit->second;
      if (sd && mf) {
        rep << "mir-shadow-ok: " << source_name << ": " << flow_check_name(k) << " in " << fname << ": sema "
            << sd->line << ":" << sd->col << ", mir " << mf->loc.line << ":" << mf->loc.col << ": " << mf->msg << "\n";
      } else if (sd && !mf) {
        rep << "mir-shadow: " << source_name << ": " << flow_check_name(k) << " sema-only in " << fname << ": "
            << sd->msg << "\n";
      } else if (mf && !sd) {
        rep << "mir-shadow: " << source_name << ": " << flow_check_name(k) << " mir-only in " << fname << ": "
            << mf->loc.line << ":" << mf->loc.col << ": " << mf->msg << "\n";
      }
    }
    if (dump && static_cast<size_t>(rep.tellp()) != before && rep.str().find("mir-shadow:", before) != std::string::npos) {
      rep << mir::print_body(sema, b);
    }
  }
  for (const auto &[fi, kinds] : sema_has) {
    if (lowered.count(fi)) continue;
    for (const auto &[k, d] : kinds) {
      rep << "mir-shadow: " << source_name << ": " << flow_check_name(k) << " not compared (" << sema.functions[fi].source_name
          << " not lowered): " << d->msg << "\n";
    }
  }
  return rep.str();
}

} // namespace

compile_output compile_source(const std::string &source, const compile_options &opts) {
  compile_output out;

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

  // Resolve imported .taexp contracts and imported source modules (explicit opts + sys_roots + search_paths)
  std::vector<imported_export_input> resolved_exps = opts.library_exports;
  std::vector<resolved_source_module> resolved_mods;

  for (const auto &sm : opts.source_modules) {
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
    resolved_mods.push_back({sm.mod_name, std::move(mparsed.mod)});
  }

  // Build `ta::build` TAVL configuration from compiler defaults + --define-file + --define
  tavl_value build_cfg = tavl_value::make_object();
  build_cfg.fields.push_back({"target", tavl_value::make_str(opts.target_triplet)});
  const std::set<std::string> reserved_build_keys = {"target"};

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

  // Collect all import declarations recursively (including inside top-level `if const`),
  // and iteratively resolve transitive imports from loaded source modules until fixed point!
  std::vector<import_decl> pending_imports;
  auto collect_imports = [&](auto &self, const module_ast &m) -> void {
    for (const auto &imp : m.imports) pending_imports.push_back(imp);
    for (const auto &tic : m.top_if_consts) {
      if (tic.then_mod) self(self, *tic.then_mod);
      if (tic.else_mod) self(self, *tic.else_mod);
    }
  };
  collect_imports(collect_imports, parsed.mod);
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
              resolved_exps.push_back({imp.primary, want_blk, std::move(raw)});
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
            resolved_exps.push_back({imp.primary, imp.block, std::move(raw)});
            break;
          }
        }
      }
    }
  }

  sema_context sctx;
  sctx.target_triplet = opts.target_triplet;
  sctx.source_name = opts.source_name;
  sctx.build_config = &build_cfg;
  sctx.library_exports = &resolved_exps;
  sctx.source_modules = &resolved_mods;

  const char *shadow_log = std::getenv("TA_MIR_SHADOW");
  const bool shadow = opts.mir_shadow || (shadow_log && *shadow_log);
  sctx.shadow_flow = shadow;

  auto sema = analyze_module(parsed.mod, opts.include_tests, sctx);
  if (shadow) {
    std::string report;
    if (sema.ok() || sema.flow_diag_first) report = shadow_compare(sema, opts.source_name, sema.ok(), opts.emit_mir);
    if (!report.empty() && shadow_log && *shadow_log) {
      if (FILE *f = std::fopen(shadow_log, "a")) {
        std::fwrite(report.data(), 1, report.size(), f);
        std::fclose(f);
      }
    }
    out.shadow_report = report;
    if (!sema.flow_diags.empty() && (sema.ok() || sema.flow_diag_first)) {
      // Without shadow mode sema would have stopped at the first of them.
      const auto &d = sema.flow_diags.front();
      out.error = "sema error: " + d.msg;
      out.error_file = d.file;
      out.error_line = d.line;
      out.error_col = d.col;
      return out;
    }
  }
  if (!sema.ok()) {
    out.error = "sema error: " + sema.error;
    out.error_file = sema.error_file;
    out.error_line = sema.error_line;
    out.error_col = sema.error_col;
    return out;
  }

  std::string backend = opts.backend;
  if (backend.empty()) {
    const char *env = std::getenv("TA_BACKEND");
    backend = (env && *env) ? env : "ast";
  }
  if (backend != "ast" && backend != "mir" && backend != "auto") {
    out.error = "unknown backend '" + backend + "' (expected ast, mir or auto)";
    return out;
  }

  mir::module m;
  if (opts.emit_mir || backend != "ast") {
    m = mir::lower_module(sema);
    for (const auto &b : m.bodies) {
      std::string verr;
      if (!mir::validate(sema, b, verr)) {
        out.error = "internal error: invalid MIR for " + sema.functions[b.fn_index].source_name + ": " + verr;
        return out;
      }
    }
    if (backend == "mir" && !m.skipped.empty()) {
      const auto &s = m.skipped.front();
      out.error = "mir backend error: " + std::to_string(s.loc.line) + ":" + std::to_string(s.loc.col) +
                  ": function '" + sema.functions[s.fn_index].source_name + "' is not supported: " + s.reason;
      out.error_line = s.loc.line;
      out.error_col = s.loc.col;
      return out;
    }
  }

  auto res = emit_llvm_taobj(sema, opts, backend != "ast" ? &m : nullptr);
  if (opts.emit_mir) res.mir_text = mir::print_module(sema, m);
  res.shadow_report = std::move(out.shadow_report);
  return res;
}

} // namespace ta_comp
