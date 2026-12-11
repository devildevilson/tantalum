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

// Emits the module from its MIR bodies (one for every function with a body).
compile_output emit_llvm_taobj(const sema_result &sema, const compile_options &opts, const mir::module &mir);

} // namespace ta_comp

#endif // TA_COMPILER_CODEGEN_LLVM_HPP
