# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

find_program(LLVM_CONFIG_EXE llvm-config REQUIRED)

execute_process(
  COMMAND ${LLVM_CONFIG_EXE} --includedir
  OUTPUT_VARIABLE LLVM_INCLUDE_DIR
  OUTPUT_STRIP_TRAILING_WHITESPACE
)
execute_process(
  COMMAND ${LLVM_CONFIG_EXE} --link-shared --libs
  OUTPUT_VARIABLE LLVM_SHARED_LIBS
  OUTPUT_STRIP_TRAILING_WHITESPACE
)
execute_process(
  COMMAND ${LLVM_CONFIG_EXE} --ldflags
  OUTPUT_VARIABLE LLVM_LDFLAGS
  OUTPUT_STRIP_TRAILING_WHITESPACE
)

separate_arguments(LLVM_SHARED_LIBS_LIST UNIX_COMMAND "${LLVM_SHARED_LIBS}")
separate_arguments(LLVM_LDFLAGS_LIST UNIX_COMMAND "${LLVM_LDFLAGS}")

add_library(ta_compiler STATIC
  src/lexer.cpp
  src/parser.cpp
  src/tavl.cpp
  src/sema.cpp
  src/codegen_llvm.cpp
  src/compiler.cpp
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
