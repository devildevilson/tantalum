# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

find_package(PkgConfig REQUIRED)
find_package(Threads REQUIRED)
pkg_check_modules(SODIUM REQUIRED IMPORTED_TARGET libsodium)
pkg_check_modules(ZSTD REQUIRED IMPORTED_TARGET libzstd)

set(TA_LOADER_SOURCES
    src/context.c
    src/crypto_sodium.c
    src/format.c
    src/elf_verify.c
    src/error_registry.c
    src/loader.c
    src/trust.c
)

add_library(ta_runtime STATIC
    ${TA_LOADER_SOURCES}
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

set(TA_SODIUM_STATIC "" CACHE FILEPATH "Static libsodium.a for the optional Linux x86-64 C bootstrap")
if(TA_SODIUM_STATIC)
    if(NOT EXISTS "${TA_SODIUM_STATIC}")
        message(FATAL_ERROR "TA_SODIUM_STATIC does not exist: ${TA_SODIUM_STATIC}")
    endif()
    add_library(ta_boot_core STATIC boot/boot.c ${TA_LOADER_SOURCES})
    target_include_directories(ta_boot_core PRIVATE
        "${CMAKE_SOURCE_DIR}/include" "${CMAKE_CURRENT_SOURCE_DIR}/include" ${SODIUM_INCLUDE_DIRS})
    target_compile_features(ta_boot_core PRIVATE c_std_11)
    target_compile_options(ta_boot_core PRIVATE -Wall -Wextra -Wpedantic -Werror -fno-pie
                           -fno-sanitize=all -ffunction-sections -fdata-sections)

    set(TA_BOOT_ARCHIVE "${CMAKE_BINARY_DIR}/lib/tantalum/linux-x86_64-v1/libta_boot.a")
    file(GENERATE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/boot.mri" CONTENT
"CREATE libta_boot.a
ADDLIB $<TARGET_FILE_NAME:ta_boot_core>
ADDLIB sodium.a
SAVE
END
")
    add_custom_command(OUTPUT "${TA_BOOT_ARCHIVE}"
        COMMAND "${CMAKE_COMMAND}" -E copy_if_different "${TA_SODIUM_STATIC}" sodium.a
        COMMAND "${CMAKE_COMMAND}" "-DAR=${CMAKE_AR}" -P "${CMAKE_CURRENT_SOURCE_DIR}/boot/merge.cmake"
        COMMAND "${CMAKE_COMMAND}" -E copy libta_boot.a "${TA_BOOT_ARCHIVE}"
        DEPENDS ta_boot_core "${TA_SODIUM_STATIC}" boot.mri boot/merge.cmake
        BYPRODUCTS sodium.a libta_boot.a
        VERBATIM)
    add_custom_target(ta_boot ALL DEPENDS "${TA_BOOT_ARCHIVE}")
    set(TA_BOOT_ARCHIVE "${TA_BOOT_ARCHIVE}" PARENT_SCOPE)
    install(FILES "${TA_BOOT_ARCHIVE}" DESTINATION lib/tantalum/linux-x86_64-v1)
endif()
