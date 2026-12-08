// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#include "ta_compiler/compiler.hpp"

#include "codegen_llvm.hpp"
#include "lexer.hpp"
#include "parser.hpp"
#include "sema.hpp"

#include <filesystem>
#include <fstream>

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

  for (const auto &imp : parsed.mod.imports) {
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
