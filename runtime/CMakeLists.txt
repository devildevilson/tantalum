# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

find_package(PkgConfig REQUIRED)
find_package(Threads REQUIRED)
pkg_check_modules(SODIUM REQUIRED IMPORTED_TARGET libsodium)
pkg_check_modules(ZSTD REQUIRED IMPORTED_TARGET libzstd)

add_library(ta_runtime STATIC
    src/crypto_sodium.c
    src/format.c
    src/elf_verify.c
    src/error_registry.c
    src/loader.c
    src/trust.c
    src/pkg.c
    src/obj.c
)

target_include_directories(ta_runtime
    PUBLIC
        "${CMAKE_SOURCE_DIR}/include"
        "${CMAKE_CURRENT_SOURCE_DIR}/include"
)

target_link_libraries(ta_runtime
    PUBLIC
        PkgConfig::SODIUM
        PkgConfig::ZSTD
        Threads::Threads
)

target_compile_features(ta_runtime PUBLIC c_std_11)
target_compile_options(ta_runtime PRIVATE -Wall -Wextra -Wpedantic -Werror)
