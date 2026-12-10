// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: MPL-2.0

#ifndef TA_COMPILER_CODEGEN_LLVM_HPP
#define TA_COMPILER_CODEGEN_LLVM_HPP

#include "sema.hpp"
#include "ta_compiler/compiler.hpp"

namespace ta_comp {

namespace mir {
struct module;
}

// `mir` (optional) holds the MIR bodies of the module; with backend `mir` or `auto` the lowered
// functions are emitted from it, the rest from the AST.
compile_output emit_llvm_taobj(const sema_result &sema, const compile_options &opts,
                               const mir::module *mir = nullptr);

} // namespace ta_comp

#endif // TA_COMPILER_CODEGEN_LLVM_HPP
