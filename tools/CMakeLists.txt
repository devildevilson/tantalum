# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

add_executable(ta
    ta_cli.cpp
    ta_packer.cpp
    ta_linker.cpp
)

target_link_libraries(ta PRIVATE ta_runtime)
target_compile_features(ta PRIVATE cxx_std_20)
target_compile_options(ta PRIVATE -Wall -Wextra -Wpedantic -Werror)
