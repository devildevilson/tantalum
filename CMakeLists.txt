# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

cmake_minimum_required(VERSION 3.20)
project(tantalum VERSION 0.0.1 LANGUAGES C CXX)

option(TA_BUILD_COMPILER "Build Tantalum v0 compiler library (MPL-2.0, LLVM C API)" ON)
option(TA_BUILD_TOOLS "Build Tantalum CLI tools (GPL-3.0-or-later)" ON)
option(TA_BUILD_CONFORMANCE "Build Tantalum conformance test suite (Apache-2.0)" ON)

add_subdirectory(runtime)

if(TA_BUILD_COMPILER)
  add_subdirectory(compiler)
endif()

if(TA_BUILD_TOOLS)
  add_subdirectory(tools)
endif()

if(TA_BUILD_CONFORMANCE)
    enable_testing()
    add_subdirectory(conformance)
endif()
