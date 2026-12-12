# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0
#
# The hello_world example: built by `ta build` with std/io from the standard library of this
# repository, it writes its greeting to the standard output.

execute_process(COMMAND "${TA}" build --out "${WORK}" WORKING_DIRECTORY "${PROJECT}"
                OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${WORK}/release/bin/linux-x86_64-v1/hello_world"
                RESULT_VARIABLE status OUTPUT_VARIABLE stdout ERROR_VARIABLE stderr)
if(NOT status STREQUAL "0" OR NOT stdout STREQUAL "Hello, world!\n" OR NOT stderr STREQUAL "")
  message(FATAL_ERROR "hello_world: exit ${status}, stdout [${stdout}], stderr [${stderr}]")
endif()
