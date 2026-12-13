// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_MODULE_HIR_HPP
#define TA_COMPILER_MODULE_HIR_HPP

#include "ast.hpp"
#include "tavl.hpp"

#include <cstdint>
#include <string>
#include <vector>

namespace ta_comp {

// The configuration a module's HIR was prepared for. A reader accepts it only for the same one:
// the module's bodies are checked again by the consumer, under its `ta::build` values.
struct module_hir_config {
  std::string compiler_id;
  std::string target_triplet;
  std::string edition;
  tavl_value build_config;
};

// Experimental `.tamod`, representation A: the module's syntax tree after its files are merged,
// its `impl` blocks bound and its top-level `const if` branches chosen (`top_if_choices`, in the
// order the analysis evaluated them), with its own imports and source positions. Function bodies
// are a table that declarations refer to by index. Each name in it is marked when it names a
// declaration of the module (or one of its own imports).
std::vector<uint8_t> write_module_hir(const module_ast &m, const std::vector<bool> &top_if_choices,
                                      const module_hir_config &config);

// Reads and checks a `.tamod`: its digest, revision, every size, index, reference and node kind.
// The result is the bound tree of the module. Names resolved to the module's declarations when it
// was prepared keep their text, or with `qualify_names` (the module read for a client) get the
// prefix `<module>::` under which the client registers the module.
bool read_module_hir(const uint8_t *data, size_t size, module_ast &out, module_hir_config &config,
                     std::string &error, bool qualify_names = false);

// Why a module prepared for `have` cannot be used under `want`; empty when it can.
std::string module_hir_config_mismatch(const module_hir_config &have, const module_hir_config &want);

} // namespace ta_comp

#endif // TA_COMPILER_MODULE_HIR_HPP
