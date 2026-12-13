// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#pragma once

#include "sema.hpp"

#include <string>
#include <vector>

namespace ta_comp {

// The canonical contract of each export block of the analyzed module `sema`, for `target_triplet`.
bool build_export_contracts(const sema_result &sema, const std::string &target_triplet,
                            std::vector<emitted_export_block> &out_exps, std::string &out_err);

} // namespace ta_comp
