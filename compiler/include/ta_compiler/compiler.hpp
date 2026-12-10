// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_COMPILER_HPP
#define TA_COMPILER_COMPILER_HPP

#include <array>
#include <cstdint>
#include <string>
#include <vector>

namespace ta_comp {

struct imported_export_input {
  std::string lib_name;        // e.g. "lib_a"
  std::string block_name;      // e.g. "v1"
  std::vector<uint8_t> bytes;  // raw .taexp bytes
};

struct imported_module_input {
  std::string mod_name;        // e.g. "helpers"
  std::string source;          // .ta source code
};

struct compile_options {
  std::string target_triplet = "linux-x86_64-v1";
  std::string compiler_id = "ta-llvm23-v0";
  std::string source_name = "<input>";
  std::string opt_level = "O0"; // "O0", "O1", "O2", "O3", "Os", "Oz"
  bool include_tests = false;
  bool emit_llvm_ir = false;
  bool emit_mir = false; // lower to MIR, validate and print it (functions outside the supported subset are listed)
  // Code generation path: "ast" — from the syntax tree; "mir" — every function through MIR (an
  // error if one cannot be lowered); "auto" — through MIR where lowering supports the function,
  // from the syntax tree otherwise. Empty: the TA_BACKEND environment variable, else "ast".
  std::string backend;
  // Shadow mode: the move and return-path checks of sema are also made by MIR analyses and the
  // two are compared; divergences go to `compile_output::shadow_report`. The program is accepted
  // or rejected by sema as without it. The TA_MIR_SHADOW environment variable (a file path)
  // turns it on as well and appends the report to that file.
  bool mir_shadow = false;
  std::vector<imported_export_input> library_exports;
  std::vector<imported_module_input> source_modules;
  std::vector<std::string> sys_roots;    // system search roots (searched first)
  std::vector<std::string> search_paths; // user / package search roots (-I / --pkg-dir)
  std::vector<std::string> dep_libs;
  std::vector<std::string> defines;      // --define key=tavl_val
  std::vector<std::string> define_files; // --define-file path.tavl
  // Additional `.ta` files belonging to the same multi-file module: (filename, source)
  std::vector<std::pair<std::string, std::string>> extra_sources;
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

struct compile_output {
  std::string module_name;
  std::vector<uint8_t> taobj_bytes;
  std::vector<emitted_export_block> exports;
  std::string llvm_ir;
  std::string mir_text;
  std::string shadow_report; // one line per divergence (shadow mode)
  std::vector<compiled_test_entry> tests;
  std::string error;
  std::string error_file;
  uint32_t error_line = 0;
  uint32_t error_col = 0;

  bool ok() const { return error.empty(); }
};

compile_output compile_source(const std::string &source, const compile_options &opts);

} // namespace ta_comp

#endif // TA_COMPILER_COMPILER_HPP
