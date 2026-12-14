# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

add_executable(test_format_v0
    test_format_v0.cpp
)

target_link_libraries(test_format_v0 PRIVATE ta_runtime)
target_compile_features(test_format_v0 PRIVATE cxx_std_20)
target_compile_options(test_format_v0 PRIVATE -Wall -Wextra -Wpedantic -Werror)

add_test(NAME conformance_format_v0 COMMAND test_format_v0)

# Freestanding PIC native fixture compiled without libc / init_array / IFUNC
add_library(sample_lib_raw SHARED
    fixtures/abi_linking/sample_lib.c
)
set_target_properties(sample_lib_raw PROPERTIES
    PREFIX ""
    SUFFIX ".so"
    LINKER_LANGUAGE C
)
target_compile_options(sample_lib_raw PRIVATE
    -fPIC
    -fno-plt
    -fno-asynchronous-unwind-tables
    -fno-stack-protector
    -Wall -Wextra -Wpedantic -Werror
)
target_link_options(sample_lib_raw PRIVATE
    -nostdlib
    -Wl,-z,norelro
    -Wl,--hash-style=sysv
    -Wl,--build-id=none
)

if(TA_BUILD_TOOLS)
    add_executable(test_stage1_e2e
        test_stage1_e2e.cpp
    )
    target_link_libraries(test_stage1_e2e PRIVATE ta_runtime)
    target_compile_features(test_stage1_e2e PRIVATE cxx_std_20)
    target_compile_options(test_stage1_e2e PRIVATE -Wall -Wextra -Wpedantic -Werror)
    add_dependencies(test_stage1_e2e ta sample_lib_raw)

    add_test(
        NAME conformance_stage1_e2e
        COMMAND test_stage1_e2e $<TARGET_FILE:ta> $<TARGET_FILE:sample_lib_raw>
    )

    add_executable(test_stage2_trust_pkg
        test_stage2_trust_pkg.cpp
    )
    target_link_libraries(test_stage2_trust_pkg PRIVATE ta_runtime)
    target_compile_features(test_stage2_trust_pkg PRIVATE cxx_std_20)
    target_compile_options(test_stage2_trust_pkg PRIVATE -Wall -Wextra -Wpedantic -Werror)
    add_dependencies(test_stage2_trust_pkg ta sample_lib_raw)

    add_test(
        NAME conformance_stage2_trust_pkg
        COMMAND test_stage2_trust_pkg $<TARGET_FILE:ta> $<TARGET_FILE:sample_lib_raw>
    )

    # Stage 2B freestanding PIC object fixtures for .taobj / .talib / ta link
    add_library(link_fix_c OBJECT fixtures/abi_linking/link_lib_c.c)
    add_library(link_fix_b OBJECT fixtures/abi_linking/link_lib_b.c)
    add_library(link_fix_app OBJECT fixtures/abi_linking/link_app.c)
    foreach(t link_fix_c link_fix_b link_fix_app)
        target_compile_options(${t} PRIVATE
            -fPIC
            -fno-plt
            -fno-asynchronous-unwind-tables
            -fno-stack-protector
            -Wall -Wextra -Wpedantic -Werror
        )
    endforeach()

    add_executable(test_stage2b_linker
        test_stage2b_linker.cpp
    )
    target_link_libraries(test_stage2b_linker PRIVATE ta_runtime)
    target_compile_features(test_stage2b_linker PRIVATE cxx_std_20)
    target_compile_options(test_stage2b_linker PRIVATE -Wall -Wextra -Wpedantic -Werror)
    add_dependencies(test_stage2b_linker ta link_fix_c link_fix_b link_fix_app)

    add_test(
        NAME conformance_stage2b_linker
        COMMAND test_stage2b_linker
            $<TARGET_FILE:ta>
            $<TARGET_OBJECTS:link_fix_c>
            $<TARGET_OBJECTS:link_fix_b>
            $<TARGET_OBJECTS:link_fix_app>
    )

    add_executable(test_pass_a_security
        test_pass_a_security.cpp
    )
    target_link_libraries(test_pass_a_security PRIVATE ta_runtime)
    target_compile_features(test_pass_a_security PRIVATE cxx_std_20)
    target_compile_options(test_pass_a_security PRIVATE -Wall -Wextra -Wpedantic -Werror)
    add_dependencies(test_pass_a_security ta sample_lib_raw link_fix_c)

    add_test(
        NAME conformance_pass_a_security
        COMMAND test_pass_a_security
            $<TARGET_FILE:ta>
            $<TARGET_FILE:sample_lib_raw>
            $<TARGET_OBJECTS:link_fix_c>
    )

    if(TA_BUILD_COMPILER)
      add_executable(test_stage3_compiler
        test_stage3_compiler.cpp
      )
      target_link_libraries(test_stage3_compiler PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage3_compiler PRIVATE cxx_std_20)
      target_compile_options(test_stage3_compiler PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage3_compiler ta)

      add_test(
        NAME conformance_stage3_compiler
        COMMAND test_stage3_compiler
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/core/math.ta"
      )

      add_executable(test_stage3_imports
        test_stage3_imports.cpp
      )
      target_link_libraries(test_stage3_imports PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage3_imports PRIVATE cxx_std_20)
      target_compile_options(test_stage3_imports PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage3_imports ta)

      add_test(
        NAME conformance_stage3_imports
        COMMAND test_stage3_imports
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
      )

      add_executable(test_stage3_templates_views
        test_stage3_templates_views.cpp
      )
      target_link_libraries(test_stage3_templates_views PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage3_templates_views PRIVATE cxx_std_20)
      target_compile_options(test_stage3_templates_views PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage3_templates_views ta)

      add_test(
        NAME conformance_stage3_templates_views
        COMMAND test_stage3_templates_views
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/templates/templates_views.ta"
      )

      add_executable(test_stage3_variadics_variant
        test_stage3_variadics_variant.cpp
      )
      target_link_libraries(test_stage3_variadics_variant PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage3_variadics_variant PRIVATE cxx_std_20)
      target_compile_options(test_stage3_variadics_variant PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage3_variadics_variant ta)

      add_test(
        NAME conformance_stage3_variadics_variant
        COMMAND test_stage3_variadics_variant
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/templates/variadics_variant.ta"
      )

      add_library(budget_alloc_obj OBJECT fixtures/abi_linking/budget_alloc.c)
      target_compile_options(budget_alloc_obj PRIVATE
        -fPIC
        -fno-plt
        -fno-asynchronous-unwind-tables
        -fno-stack-protector
        -Wall -Wextra -Wpedantic -Werror
      )

      add_executable(test_stage3_ownership
        test_stage3_ownership.cpp
      )
      target_link_libraries(test_stage3_ownership PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage3_ownership PRIVATE cxx_std_20)
      target_compile_options(test_stage3_ownership PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage3_ownership ta budget_alloc_obj)

      add_test(
        NAME conformance_stage3_ownership
        COMMAND test_stage3_ownership
          $<TARGET_FILE:ta>
          $<TARGET_OBJECTS:budget_alloc_obj>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
      )

      add_executable(test_stage3_runtime_iface
        test_stage3_runtime_iface.cpp
      )
      target_link_libraries(test_stage3_runtime_iface PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage3_runtime_iface PRIVATE cxx_std_20)
      target_compile_options(test_stage3_runtime_iface PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage3_runtime_iface ta budget_alloc_obj)

      add_test(
        NAME conformance_stage3_runtime_iface
        COMMAND test_stage3_runtime_iface
          $<TARGET_FILE:ta>
          $<TARGET_OBJECTS:budget_alloc_obj>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
      )

      add_executable(test_stage3_ctor_defaults
        test_stage3_ctor_defaults.cpp
      )
      target_link_libraries(test_stage3_ctor_defaults PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage3_ctor_defaults PRIVATE cxx_std_20)
      target_compile_options(test_stage3_ctor_defaults PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage3_ctor_defaults ta)

      add_test(
        NAME conformance_stage3_ctor_defaults
        COMMAND test_stage3_ctor_defaults
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/ownership/ctor_defaults.ta"
      )

      add_executable(test_stage5a
        test_stage5a.cpp
      )
      target_link_libraries(test_stage5a PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage5a PRIVATE cxx_std_20)
      target_compile_options(test_stage5a PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage5a ta)

      add_test(
        NAME conformance_stage5a
        COMMAND test_stage5a
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/templates/overloads_tuples.ta"
      )

      add_executable(test_stage5b
        test_stage5b.cpp
      )
      target_link_libraries(test_stage5b PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage5b PRIVATE cxx_std_20)
      target_compile_options(test_stage5b PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage5b ta)

      add_test(
        NAME conformance_stage5b
        COMMAND test_stage5b
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/meta/reflection_tavl.ta"
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/meta/reflection_base.tavl"
      )

      add_executable(test_stage6a
        test_stage6a.cpp
      )
      target_link_libraries(test_stage6a PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage6a PRIVATE cxx_std_20)
      target_compile_options(test_stage6a PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage6a ta budget_alloc_obj)

      add_test(
        NAME conformance_stage6a
        COMMAND test_stage6a
          $<TARGET_FILE:ta>
          $<TARGET_OBJECTS:budget_alloc_obj>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
      )

      add_executable(test_stage6b
        test_stage6b.cpp
      )
      target_link_libraries(test_stage6b PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage6b PRIVATE cxx_std_20)
      target_compile_options(test_stage6b PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage6b ta budget_alloc_obj)

      add_test(
        NAME conformance_stage6b
        COMMAND test_stage6b
          $<TARGET_FILE:ta>
          $<TARGET_OBJECTS:budget_alloc_obj>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
      )

      add_executable(test_stage7a
        test_stage7a.cpp
      )
      target_link_libraries(test_stage7a PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage7a PRIVATE cxx_std_20)
      target_compile_options(test_stage7a PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage7a ta)

      add_test(
        NAME conformance_stage7a
        COMMAND test_stage7a
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/core/strings_errors_or.ta"
      )

      add_executable(test_stage7b
        test_stage7b.cpp
      )
      target_link_libraries(test_stage7b PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage7b PRIVATE cxx_std_20)
      target_compile_options(test_stage7b PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage7b ta)

      add_test(
        NAME conformance_stage7b
        COMMAND test_stage7b
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/core/refs_operators_iterators.ta"
      )

      add_executable(test_stage7c
        test_stage7c.cpp
      )
      target_link_libraries(test_stage7c PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage7c PRIVATE cxx_std_20)
      target_compile_options(test_stage7c PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage7c ta)

      add_test(
        NAME conformance_stage7c
        COMMAND test_stage7c
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
      )

      add_executable(test_stage7g1
        test_stage7g1.cpp
      )
      target_link_libraries(test_stage7g1 PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage7g1 PRIVATE cxx_std_20)
      target_compile_options(test_stage7g1 PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage7g1 ta)

      add_test(
        NAME conformance_stage7g1
        COMMAND test_stage7g1
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
      )

      add_executable(test_stage7g2
        test_stage7g2.cpp
      )
      target_link_libraries(test_stage7g2 PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_stage7g2 PRIVATE cxx_std_20)
      target_compile_options(test_stage7g2 PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_stage7g2 ta)

      add_test(
        NAME conformance_stage7g2
        COMMAND test_stage7g2
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
      )

      # Pass B freestanding PIC C object fixture for bidirectional SysV AMD64 abi(C) interop
      add_library(c_abi_provider_obj OBJECT fixtures/abi_linking/c_abi_provider.c)
      target_compile_options(c_abi_provider_obj PRIVATE
          -fPIC
          -fno-plt
          -fno-asynchronous-unwind-tables
          -fno-stack-protector
          -Wall -Wextra -Wpedantic -Werror
      )

      add_executable(test_pass_b_compiler
        test_pass_b_compiler.cpp
      )
      target_link_libraries(test_pass_b_compiler PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_pass_b_compiler PRIVATE cxx_std_20)
      target_compile_options(test_pass_b_compiler PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_pass_b_compiler ta c_abi_provider_obj)

      add_test(
        NAME conformance_pass_b_compiler
        COMMAND test_pass_b_compiler
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/core/pass_b_hardening.ta"
          $<TARGET_OBJECTS:c_abi_provider_obj>
      )

      foreach(case launch outcomes syscall contract stdio stdio_lib)
        add_test(
          NAME conformance_taexe_${case}
          COMMAND ${CMAKE_COMMAND}
            "-DTA=$<TARGET_FILE:ta>"
            "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/taexe_${case}"
            "-DCASE=${case}"
            "-DSTDLIB=${PROJECT_SOURCE_DIR}/stdlib"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/test_taexe.cmake"
        )
      endforeach()

      # The standard library: each module's own tests, and its use from other modules
      foreach(case fmt fmt_import)
        add_test(
          NAME conformance_stdlib_${case}
          COMMAND ${CMAKE_COMMAND}
            "-DTA=$<TARGET_FILE:ta>"
            "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/stdlib_${case}"
            "-DCASE=${case}"
            "-DSTDLIB=${PROJECT_SOURCE_DIR}/stdlib"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/test_stdlib.cmake"
        )
      endforeach()

      add_test(
        NAME conformance_ta_build
        COMMAND ${CMAKE_COMMAND}
          "-DTA=$<TARGET_FILE:ta>"
          "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/ta_build"
          "-DPROJECT=${PROJECT_SOURCE_DIR}/examples/hello"
          -P "${CMAKE_CURRENT_SOURCE_DIR}/test_ta_build.cmake"
      )
      add_test(
        NAME conformance_hello_world
        COMMAND ${CMAKE_COMMAND}
          "-DTA=$<TARGET_FILE:ta>"
          "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/hello_world"
          "-DPROJECT=${PROJECT_SOURCE_DIR}/examples/hello_world"
          -P "${CMAKE_CURRENT_SOURCE_DIR}/test_hello_world.cmake"
      )
      add_test(
        NAME conformance_ta_build_graph
        COMMAND ${CMAKE_COMMAND}
          "-DTA=$<TARGET_FILE:ta>"
          "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/ta_build_graph"
          "-DPROJECT=${PROJECT_SOURCE_DIR}/examples/modules"
          -P "${CMAKE_CURRENT_SOURCE_DIR}/test_ta_build_graph.cmake"
      )

      # Security and memory-safety regressions (sema UAF, keygen, pkg-pack, verify defaults)
      # Compiler correctness regressions (missing return, ...)
      add_executable(test_compiler_regressions
        test_compiler_regressions.cpp
      )
      target_link_libraries(test_compiler_regressions PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_compiler_regressions PRIVATE cxx_std_20)
      target_compile_options(test_compiler_regressions PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_compiler_regressions ta)

      add_test(
        NAME conformance_compiler_regressions
        COMMAND test_compiler_regressions
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/regressions"
      )

      # A module's HIR (.tamod) between independent compilations
      add_executable(test_tamod_hir
        test_tamod_hir.cpp
      )
      target_include_directories(test_tamod_hir PRIVATE "${PROJECT_SOURCE_DIR}/compiler/src")
      target_link_libraries(test_tamod_hir PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_tamod_hir PRIVATE cxx_std_20)
      target_compile_options(test_tamod_hir PRIVATE -Wall -Wextra -Wpedantic -Werror)

      add_test(
        NAME conformance_tamod_hir
        COMMAND test_tamod_hir
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
          "${PROJECT_SOURCE_DIR}/stdlib"
          "${PROJECT_SOURCE_DIR}/examples"
      )

      # MIR lowering: golden printouts and the validator over the fixture corpus
      add_executable(test_mir
        test_mir.cpp
      )
      target_link_libraries(test_mir PRIVATE ta_compiler ta_runtime)
      target_compile_features(test_mir PRIVATE cxx_std_20)
      target_compile_options(test_mir PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_mir ta)

      add_test(
        NAME conformance_mir
        COMMAND test_mir
          $<TARGET_FILE:ta>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/mir"
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures"
      )

      add_library(shadow_lib_obj OBJECT fixtures/regressions/shadow_lib.c)
      add_library(shadow_app_obj OBJECT fixtures/regressions/shadow_app.c)
      add_library(shadow_app_hidden_obj OBJECT fixtures/regressions/shadow_app.c)
      target_compile_definitions(shadow_app_hidden_obj PRIVATE SHADOW_HIDDEN)
      foreach(t shadow_lib_obj shadow_app_obj shadow_app_hidden_obj)
        target_compile_options(${t} PRIVATE
          -fPIC
          -fno-plt
          -fno-asynchronous-unwind-tables
          -fno-stack-protector
          -Wall -Wextra -Wpedantic -Werror
        )
      endforeach()

      add_executable(test_security_regressions
        test_security_regressions.cpp
      )
      target_link_libraries(test_security_regressions PRIVATE ta_runtime)
      target_compile_features(test_security_regressions PRIVATE cxx_std_20)
      target_compile_options(test_security_regressions PRIVATE -Wall -Wextra -Wpedantic -Werror)
      add_dependencies(test_security_regressions ta sample_lib_raw
        shadow_lib_obj shadow_app_obj shadow_app_hidden_obj)

      add_test(
        NAME conformance_security_regressions
        COMMAND test_security_regressions
          $<TARGET_FILE:ta>
          $<TARGET_FILE:sample_lib_raw>
          "${CMAKE_CURRENT_SOURCE_DIR}/fixtures/regressions"
          $<TARGET_OBJECTS:shadow_lib_obj>
          $<TARGET_OBJECTS:shadow_app_obj>
          $<TARGET_OBJECTS:shadow_app_hidden_obj>
      )
    endif()
endif()

if(TA_BUILD_TOOLS AND TARGET ta_boot)
    add_executable(boot_metadata fixtures/boot/metadata.c)
    target_link_libraries(boot_metadata PRIVATE ta_runtime)
    add_dependencies(boot_metadata ta ta_boot)
    set(boot_test_args
        "-DTA=$<TARGET_FILE:ta>" "-DCC=${CMAKE_C_COMPILER}" "-DBOOT=${TA_BOOT_ARCHIVE}"
        "-DMETA=$<TARGET_FILE:boot_metadata>" "-DSRC=${CMAKE_SOURCE_DIR}")
    add_test(NAME conformance_boot COMMAND "${CMAKE_COMMAND}" ${boot_test_args}
        "-DCOMPILER=${TA_BUILD_COMPILER}" "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/boot"
        -P "${CMAKE_CURRENT_SOURCE_DIR}/test_boot.cmake")
    if(TA_BUILD_COMPILER)
        add_test(NAME conformance_boot_dynamic COMMAND "${CMAKE_COMMAND}" ${boot_test_args}
            "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/boot_dynamic"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/test_boot_dynamic.cmake")
    endif()
endif()

# Selecting a module's function body or its binary contract, per call (the .tadyn runs need the
# C bootstrap).
if(TA_BUILD_TOOLS AND TA_BUILD_COMPILER)
    if(TARGET ta_boot)
        set(tamod_dynamic ON)
    else()
        set(tamod_dynamic OFF)
    endif()
    add_test(NAME conformance_tamod_select COMMAND "${CMAKE_COMMAND}"
        "-DTA=$<TARGET_FILE:ta>" "-DSRC=${CMAKE_SOURCE_DIR}" "-DDYNAMIC=${tamod_dynamic}"
        "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/tamod_select"
        -P "${CMAKE_CURRENT_SOURCE_DIR}/test_tamod_select.cmake")
    foreach(repr A B)
        string(TOLOWER "${repr}" repr_lower)
        add_test(NAME conformance_tamod_unit_${repr_lower} COMMAND "${CMAKE_COMMAND}"
            "-DTA=$<TARGET_FILE:ta>" "-DSRC=${CMAKE_SOURCE_DIR}" "-DDYNAMIC=${tamod_dynamic}" "-DNM=${CMAKE_NM}"
            "-DREPR=${repr}" "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/tamod_unit_${repr_lower}"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/test_tamod_unit.cmake")
    endforeach()
endif()

if(TA_BUILD_TOOLS AND TA_BUILD_COMPILER AND TARGET ta_boot)
    add_test(NAME conformance_hello_world_dynamic COMMAND "${CMAKE_COMMAND}"
        "-DTA=$<TARGET_FILE:ta>" "-DWORK=${CMAKE_CURRENT_BINARY_DIR}/hello_world_dynamic"
        "-DPROJECT=${PROJECT_SOURCE_DIR}/examples/hello_world"
        -P "${CMAKE_CURRENT_SOURCE_DIR}/test_hello_world_dynamic.cmake")
endif()
