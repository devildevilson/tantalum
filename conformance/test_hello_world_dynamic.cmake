# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

set(bin bin/linux-x86_64-v1/hello_world)
set(lib std/lib/linux-x86_64-v1/io.tadyn)
set(bundle "${WORK}/relocated bundle")
file(MAKE_DIRECTORY "${WORK}/other")
function(build_example output)
    execute_process(COMMAND "${TA}" build --file "${PROJECT}/build.cfg" --profile dynamic --out "${output}" -j4
        WORKING_DIRECTORY "${WORK}/other" OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
    file(GLOB_RECURSE secrets "${output}/dynamic/*.tasec" "${output}/dynamic/*.taseckey")
    if(secrets)
        message(FATAL_ERROR "signing key published in the example")
    endif()
endfunction()
function(check status output reason)
    execute_process(COMMAND "${bundle}/${bin}" WORKING_DIRECTORY "${WORK}/other"
        RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err)
    if(NOT rc STREQUAL "${status}" OR NOT out STREQUAL "${output}" OR NOT err MATCHES "${reason}")
        message(FATAL_ERROR "hello_world: exit ${rc}, stdout [${out}], stderr [${err}]")
    endif()
endfunction()
build_example("${WORK}/out")
file(COPY "${WORK}/out/dynamic/" DESTINATION "${bundle}")
execute_process(COMMAND "${TA}" inspect "${bundle}/${bin}" OUTPUT_VARIABLE dump COMMAND_ERROR_IS_FATAL ANY)
if(NOT dump MATCHES "std/io  ../../std/lib/linux-x86_64-v1/io.tadyn" OR NOT dump MATCHES " exact="
   OR NOT dump MATCHES "fd.write slot=" OR NOT dump MATCHES "stdout slot=" OR NOT dump MATCHES "write_all slot=")
    message(FATAL_ERROR "missing startup bindings: ${dump}")
endif()
check(0 "Hello, world!\n" "^$")
execute_process(COMMAND sh -c "exec \"$0\" >/dev/full" "${bundle}/${bin}"
                RESULT_VARIABLE rc ERROR_VARIABLE err)
if(NOT rc STREQUAL "16" OR NOT err STREQUAL "error: no_space (std/io)\n")
    message(FATAL_ERROR "unexpected std/io error: exit ${rc}, stderr [${err}]")
endif()
find_program(READELF readelf REQUIRED)
execute_process(COMMAND "${READELF}" -W -l -S "${bundle}/${bin}" OUTPUT_VARIABLE elf COMMAND_ERROR_IS_FATAL ANY)
if(elf MATCHES "INTERP|DYNAMIC" OR NOT elf MATCHES ".ta.startup" OR NOT elf MATCHES ".ta.trust_anchor")
    message(FATAL_ERROR "expected a static executable containing its startup plan and trust anchor")
endif()

# A valid library in cwd must not be used in place of a missing bundled provider.
file(RENAME "${bundle}/${lib}" "${WORK}/other/io.tadyn")
check(125 "" "io.tadyn: I/O")
build_example("${WORK}/rebuild")
configure_file("${WORK}/rebuild/dynamic/${lib}" "${bundle}/${lib}" COPYONLY)
check(125 "" "io.tadyn: signer")
configure_file("${WORK}/other/io.tadyn" "${bundle}/${lib}" COPYONLY)
check(0 "Hello, world!\n" "^$")
