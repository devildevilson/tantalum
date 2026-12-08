// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_COMPILER_HPP
#define TA_COMPILER_COMPILER_HPP

#include <cstdint>
#include <string>
#include <vector>

namespace ta_comp {

struct compile_options {
  std::string target_triplet = "linux-x86_64-v1";
  std::string compiler_id = "ta-llvm23-v0";
  bool include_tests = false;
  bool emit_llvm_ir = false;
};

struct compiled_test_entry {
  std::string symbol_name;
  std::string title;
};

struct compile_output {
  std::string module_name;
  std::vector<uint8_t> taobj_bytes;
  std::string llvm_ir;
  std::vector<compiled_test_entry> tests;
  std::string error;

  bool ok() const { return error.empty(); }
};

compile_output compile_source(const std::string &source, const compile_options &opts);

} // namespace ta_comp

#endif // TA_COMPILER_COMPILER_HPP
