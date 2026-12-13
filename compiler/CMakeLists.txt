# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

find_program(LLVM_CONFIG_EXE llvm-config REQUIRED)

execute_process(
  COMMAND ${LLVM_CONFIG_EXE} --includedir
  RESULT_VARIABLE LLVM_INC_RC
  OUTPUT_VARIABLE LLVM_INCLUDE_DIR
  OUTPUT_STRIP_TRAILING_WHITESPACE
)
if(NOT LLVM_INC_RC EQUAL 0 OR "${LLVM_INCLUDE_DIR}" STREQUAL "")
  message(FATAL_ERROR "llvm-config --includedir failed (rc=${LLVM_INC_RC})")
endif()

execute_process(
  COMMAND ${LLVM_CONFIG_EXE} --link-shared --libs
  RESULT_VARIABLE LLVM_LIBS_RC
  OUTPUT_VARIABLE LLVM_SHARED_LIBS
  OUTPUT_STRIP_TRAILING_WHITESPACE
)
if(NOT LLVM_LIBS_RC EQUAL 0 OR "${LLVM_SHARED_LIBS}" STREQUAL "")
  message(FATAL_ERROR "llvm-config --link-shared --libs failed (rc=${LLVM_LIBS_RC})")
endif()

execute_process(
  COMMAND ${LLVM_CONFIG_EXE} --ldflags
  RESULT_VARIABLE LLVM_LDFLAGS_RC
  OUTPUT_VARIABLE LLVM_LDFLAGS
  OUTPUT_STRIP_TRAILING_WHITESPACE
)
if(NOT LLVM_LDFLAGS_RC EQUAL 0)
  message(FATAL_ERROR "llvm-config --ldflags failed (rc=${LLVM_LDFLAGS_RC})")
endif()

separate_arguments(LLVM_SHARED_LIBS_LIST UNIX_COMMAND "${LLVM_SHARED_LIBS}")
separate_arguments(LLVM_LDFLAGS_LIST UNIX_COMMAND "${LLVM_LDFLAGS}")

add_library(ta_compiler STATIC
  src/lexer.cpp
  src/parser.cpp
  src/tavl.cpp
  src/sema.cpp
  src/sema_types.cpp
  src/sema_imports.cpp
  src/sema_templates.cpp
  src/sema_borrow.cpp
  src/sema_stmt.cpp
  src/sema_expr.cpp
  src/codegen_llvm.cpp
  src/export_contract.cpp
  src/module_hir.cpp
  src/codegen_abi.cpp
  src/codegen_ownership.cpp
  src/codegen_values.cpp
  src/compiler.cpp
  src/mir/mir.cpp
  src/mir/mir_build.cpp
  src/mir/mir_borrow.cpp
  src/mir/mir_check.cpp
  src/mir/mir_interp.cpp
  src/mir/mir_llvm.cpp
)

target_include_directories(ta_compiler
  PUBLIC
    "${CMAKE_CURRENT_SOURCE_DIR}/include"
  PRIVATE
    "${LLVM_INCLUDE_DIR}"
)

target_link_libraries(ta_compiler
  PUBLIC
    ta_runtime
  PRIVATE
    ${LLVM_LDFLAGS_LIST}
    ${LLVM_SHARED_LIBS_LIST}
)

target_compile_features(ta_compiler PUBLIC cxx_std_20)
target_compile_options(ta_compiler PRIVATE -Wall -Wextra -Wpedantic -Werror)
