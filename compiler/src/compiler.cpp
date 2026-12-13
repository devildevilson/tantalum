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
    mparsed.mod.source_files = {sm.path.empty() ? sm.mod_name : sm.path};
    resolved_mods.push_back({sm.mod_name, std::move(mparsed.mod)});
  }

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

  auto bind = [&](module_ast &module) {
    auto error = bind_implementations(module);
    if (error.empty()) return true;
    out.error = "sema error: " + error;
    return false;
  };
  if (!bind(parsed.mod)) return out;
  for (auto &rm : resolved_mods) if (!bind(rm.ast)) return out;

  sema_context sctx;
  sctx.target_triplet = opts.target_triplet;
  sctx.source_name = opts.source_name;
  sctx.build_config = &build_cfg;
  sctx.library_exports = &resolved_exps;
  sctx.source_modules = &resolved_mods;

  auto sema = analyze_module(parsed.mod, opts.include_tests, sctx);
  if (!sema.ok()) {
    out.error = "sema error: " + sema.error;
    out.error_file = sema.error_file;
    out.error_line = sema.error_line;
    out.error_col = sema.error_col;
    return out;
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
      out.error_file = f.loc.file_id < parsed.mod.source_files.size() ? parsed.mod.source_files[f.loc.file_id] : opts.source_name;
      out.error_line = f.loc.line;
      out.error_col = f.loc.col;
      return out;
    }
  }
  if (!m.skipped.empty()) {
    const auto &s = m.skipped.front();
    out.error = "unsupported: " + std::to_string(s.loc.line) + ":" + std::to_string(s.loc.col) + ": in function '" +
                sema.functions[s.fn_index].source_name + "': " + s.reason;
    out.error_file = s.loc.file_id < parsed.mod.source_files.size() ? parsed.mod.source_files[s.loc.file_id] : opts.source_name;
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

  auto res = emit_llvm_taobj(sema, opts, m);
  if (opts.emit_mir) res.mir_text = mir::print_module(sema, m);
  return res;
}

} // namespace ta_comp
