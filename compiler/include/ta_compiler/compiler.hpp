// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_COMPILER_HPP
#define TA_COMPILER_COMPILER_HPP

#include <array>
#include <cstdint>
#include <map>
#include <string>
#include <utility>
#include <vector>

namespace ta_comp {

struct imported_export_input {
  std::string lib_name;        // e.g. "lib_a"
  std::string block_name;      // e.g. "v1"
  std::vector<uint8_t> bytes;  // raw .taexp bytes
  bool found_by_search = false; // found in a search root rather than given explicitly
};

struct imported_module_input {
  std::string mod_name;        // e.g. "helpers"
  std::string source;          // .ta source code
  std::string path;            // where it was read from, for diagnostics (may be empty)
  std::vector<uint8_t> hir;    // the module's prepared HIR (.tamod) instead of its source
};

struct compile_options {
  std::string target_triplet = "linux-x86_64-v1";
  std::string compiler_id = "ta-llvm23-v0";
  std::string source_name = "<input>";
  std::string opt_level = "O0"; // "O0", "O1", "O2", "O3", "Os", "Oz"
  bool include_tests = false;
  bool emit_llvm_ir = false;
  bool emit_mir = false; // lower to MIR, validate and print it (functions outside the supported subset are listed)
  // List every finding of the flow analyses (moves, initialization, return paths, borrows) in
  // `compile_output::flow_report`, not only the first one, which is still the error.
  bool flow_report = false;
  // Fill `compile_output::selection_report`: for each call, where the code it runs comes from.
  bool selection_report = false;
  std::vector<imported_export_input> library_exports;
  std::vector<imported_module_input> source_modules;
  std::vector<std::string> sys_roots;    // system search roots (searched first)
  std::vector<std::string> search_paths; // user / package search roots (-I / --pkg-dir)
  std::vector<std::string> dep_libs;
  std::vector<std::string> defines;      // --define key=tavl_val
  std::vector<std::string> define_files; // --define-file path.tavl
  // Additional `.ta` files belonging to the same multi-file module: (filename, source)
  std::vector<std::pair<std::string, std::string>> extra_sources;
  bool emit_exe_entry = false; // check the entry function and emit the private executable adapter
  std::string exe_entry = "main";
  // Fill `compile_output::module_hir` with the module's HIR, for its clients to compile against.
  bool emit_module_hir = false;
  // Its representation: 'A' (a tree with resolved names) or 'B' (tables of names, types and
  // declarations, and bodies read when needed). A reader takes either.
  char module_hir_repr = 'B';
  // The module is code of one link unit, not a library: no export block or contract of it is
  // emitted, and only the definitions `keep_symbols` need are (the symbols its clients there
  // leave undefined; others are ignored). Used with `compile_module_hir`.
  bool local_unit = false;
  std::vector<std::string> keep_symbols;
};

struct compiled_test_entry {
  std::string symbol_name;
  std::string title;
};

struct emitted_export_block {
  std::string block_name;
  std::string abi_profile;
  std::vector<uint8_t> taexp_bytes;
  std::array<uint8_t, 32> api_hash{};
};

struct compiled_import {
  std::string alias;
  std::string module;
  std::string block;
};

struct compile_output {
  std::string module_name;
  std::vector<uint8_t> taobj_bytes;
  std::vector<emitted_export_block> exports;
  // Exported templates and `const fn` by export block: a .taexp cannot carry them, so a block
  // having any is not emitted as one.
  std::map<std::string, std::vector<std::string>> source_only_exports;
  std::vector<compiled_import> imports;
  std::string llvm_ir;
  std::string mir_text;
  // `compile_options::flow_report`: one line per finding, "<check> in <function>: <line>:<col>:
  // <message>"; a finding on a compiler temporary (a defect of the lowering) starts with "internal ".
  std::vector<std::string> flow_report;
  // `compile_options::selection_report`: the bound blocks ("binding <module>::<block> ..."), then
  // one line per call before optimization, "<file>:<line>:<col> <caller> -> <declaration> [export
  // <block>] <decision>". The decision is "taex <module>::<block> fn=<name>#<index> alias=<alias>
  // api=<hash prefix>" for a call through a binary contract, "object <module>" for code of an
  // imported module's own object, "here <module>" for its body compiled into this object (a
  // template instance), "local" for this module's code and "const" for a call evaluated at
  // compile time.
  std::vector<std::string> selection_report;
  std::vector<compiled_test_entry> tests;
  std::vector<uint8_t> module_hir; // `compile_options::emit_module_hir`: the .tamod bytes
  // Wall time of each compilation phase, in milliseconds, in order.
  std::vector<std::pair<std::string, double>> phase_times;
  std::vector<std::pair<std::string, double>> analysis_stats; // counters of the analysis
  std::string error;
  std::string error_file;
  uint32_t error_line = 0;
  uint32_t error_col = 0;

  bool ok() const { return error.empty(); }
};

compile_output compile_source(const std::string &source, const compile_options &opts);

// Compiles a module from its HIR (a .tamod), prepared by a compilation with `emit_module_hir`
// for the same compiler, target and `ta::build` configuration.
compile_output compile_module_hir(const std::vector<uint8_t> &hir, const compile_options &opts);

} // namespace ta_comp

#endif // TA_COMPILER_COMPILER_HPP
