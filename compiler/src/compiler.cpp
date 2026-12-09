// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "ta_compiler/compiler.hpp"

#include "codegen_llvm.hpp"
#include "lexer.hpp"
#include "parser.hpp"
#include "sema.hpp"
#include "tavl.hpp"

#include <filesystem>
#include <fstream>
#include <set>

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

} // namespace

compile_output compile_source(const std::string &source, const compile_options &opts) {
  compile_output out;

  auto lex = lex_source(source);
  if (!lex.ok()) {
    out.error = "lex error: " + lex.error;
    return out;
  }

  auto parsed = parse_tokens(lex.tokens);
  if (!parsed.ok()) {
    out.error = "parse error: " + parsed.error;
    return out;
  }

  // Resolve imported .taexp contracts and imported source modules (explicit opts + search_paths)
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

  // Collect all import declarations recursively (including inside top-level `if const`)
  std::vector<const import_decl *> all_imports;
  auto collect_imports = [&](auto &self, const module_ast &m) -> void {
    for (const auto &imp : m.imports) all_imports.push_back(&imp);
    for (const auto &tic : m.top_if_consts) {
      if (tic.then_mod) self(self, *tic.then_mod);
      if (tic.else_mod) self(self, *tic.else_mod);
    }
  };
  collect_imports(collect_imports, parsed.mod);

  for (const import_decl *imp_ptr : all_imports) {
    const auto &imp = *imp_ptr;
    if (imp.is_source_mod) {
      bool already = false;
      for (const auto &rm : resolved_mods) {
        if (rm.mod_name == imp.primary || rm.ast.module_name == imp.primary) {
          already = true;
          break;
        }
      }
      if (!already) {
        for (const auto &dir : opts.search_paths) {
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
      bool already = false;
      for (const auto &re : resolved_exps) {
        if (re.lib_name == imp.primary && re.block_name == imp.block) {
          already = true;
          break;
        }
      }
      if (!already) {
        for (const auto &dir : opts.search_paths) {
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

  auto sema = analyze_module(parsed.mod, opts.include_tests, sctx);
  if (!sema.ok()) {
    out.error = "sema error: " + sema.error;
    return out;
  }

  return emit_llvm_taobj(sema, opts);
}

} // namespace ta_comp
