// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_MODULE_HIR_HPP
#define TA_COMPILER_MODULE_HIR_HPP

#include "ast.hpp"
#include "tavl.hpp"

#include <array>
#include <cstdint>
#include <map>
#include <string>
#include <vector>

namespace ta_comp {

// Canonical TAEX hashes for the target below. No image identity or runtime binding is saved.
using hir_api_hash = std::array<uint8_t, 32>;
using hir_block_key = std::pair<std::string, std::string>; // logical module, block
struct hir_contracts {
  std::map<std::string, hir_api_hash> exports;
  std::map<std::string, std::string> source_only; // first declaration preventing a binary contract
  std::map<hir_block_key, hir_api_hash> dependencies;
};

// The configuration a module's HIR was prepared for. A reader accepts it only for the same one:
// the module's bodies are checked again by the consumer, under its `ta::build` values.
struct module_hir_config {
  std::string compiler_id;
  std::string target_triplet;
  std::string edition;
  tavl_value build_config;
  hir_contracts contracts{};
};

// Experimental `.tamod`, representation A: the module's syntax tree after its files are merged,
// its `impl` blocks bound and its top-level `const if` branches chosen (`top_if_choices`, in the
// order the analysis evaluated them), with its own imports and source positions. Function bodies
// are a table that declarations refer to by index. Each name in it is marked when it names a
// declaration of the module (or one of its own imports).
//
// Representation B (`representation` 'B') keeps the same module as tables: names of the module,
// types of declarations, declarations, and a directory of bodies, each of which can be read alone.
std::vector<uint8_t> write_module_hir(const module_ast &m, const std::vector<bool> &top_if_choices,
                                      const module_hir_config &config, char representation = 'B');

struct module_hir_read_options {
  // Names resolved to the module's declarations get the prefix `<module>::` under which a client
  // registers the module; without it they keep their text, as the module itself sees them.
  bool qualify_names = false;
  // B only: a body of a function or a test stays in the file until the analysis needs it.
  bool lazy_bodies = false;
  std::string where; // the file, named when a body read later is damaged
};

// Reads and checks a `.tamod`: its digest, revision, every size, index, reference and node kind.
// The result is the bound tree of the module; either representation is read.
bool read_module_hir(const uint8_t *data, size_t size, module_ast &out, module_hir_config &config,
                     std::string &error, const module_hir_read_options &opts = {});

// Why a module prepared for `have` cannot be used under `want`; empty when it can.
std::string module_hir_config_mismatch(const module_hir_config &have, const module_hir_config &want);

} // namespace ta_comp

#endif // TA_COMPILER_MODULE_HIR_HPP
