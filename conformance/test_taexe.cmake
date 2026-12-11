# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

file(MAKE_DIRECTORY "${WORK}")

function(build_program name)
  execute_process(
    COMMAND "${TA}" compile --exe ${ARGN} "${WORK}/${name}.ta" -o "${WORK}/${name}.taobj"
    COMMAND_ERROR_IS_FATAL ANY
  )
  execute_process(
    COMMAND "${TA}" link --exe --in "${WORK}/${name}.taobj" --out "${WORK}/${name}"
    COMMAND_ERROR_IS_FATAL ANY
  )
endfunction()

function(check_run name expected_status expected_stderr)
  execute_process(
    COMMAND "${WORK}/${name}" ${ARGN}
    RESULT_VARIABLE status OUTPUT_VARIABLE stdout ERROR_VARIABLE stderr
  )
  if(NOT "${status}" STREQUAL "${expected_status}" OR NOT "${stdout}" STREQUAL "" OR
     NOT "${stderr}" STREQUAL "${expected_stderr}")
    message(FATAL_ERROR "${name}: expected exit ${expected_status} and stderr [${expected_stderr}], got exit ${status}, stdout [${stdout}], stderr [${stderr}]")
  endif()
endfunction()

if(CASE STREQUAL "launch")
  file(WRITE "${WORK}/zero.ta" [=[
fn main(args : view(view(u8))) : variant(i32, error) { return 0 }
]=])
  build_program(zero)
  check_run(zero 0 "")

  find_program(READELF readelf REQUIRED)
  execute_process(COMMAND "${READELF}" -W -h -l "${WORK}/zero"
                  OUTPUT_VARIABLE elf COMMAND_ERROR_IS_FATAL ANY)
  if(NOT elf MATCHES "Type: +EXEC" OR elf MATCHES "INTERP|DYNAMIC")
    message(FATAL_ERROR "expected a static executable ELF, got\n${elf}")
  endif()

  file(WRITE "${WORK}/args.ta" [=[
fn main(args : view(view(u8))) : variant(i32, error) {
  if args.len != 33 || args[0].len == 0 { return 2 }
  if args[1].len != 3 || args[1][0] != 97 || args[1][2] != 99 { return 3 }
  if args[32].len != 4 { return 4 }
  return 0
}
]=])
  build_program(args -O2)
  set(args abc)
  foreach(index RANGE 2 32)
    list(APPEND args last)
  endforeach()
  check_run(args 0 "" ${args})

  file(WRITE "${WORK}/wrong-main.ta" "fn main() : i32 { return 0 }\n")
  execute_process(COMMAND "${TA}" compile --exe "${WORK}/wrong-main.ta" -o "${WORK}/wrong-main.taobj"
                  RESULT_VARIABLE status ERROR_VARIABLE stderr)
  if(NOT status STREQUAL "1" OR NOT stderr MATCHES "--exe requires fn main")
    message(FATAL_ERROR "expected main signature rejection, got exit ${status}, stderr [${stderr}]")
  endif()
elseif(CASE STREQUAL "outcomes")
  file(WRITE "${WORK}/result.ta" [=[
error hello_world

fn main(args : view(view(u8))) : variant(i32, error) {
  if args.len == 1 { return hello_world }
  if args.len == 2 { return i32(1) }
  return i32(0x10)
}
]=])
  build_program(result -O2)
  check_run(result 16 "error: hello_world\n")
  # hello_world is the sole declared error and receives ID 1.
  check_run(result 1 "" number)
  check_run(result 1 "error: invalid or reserved exit status\n" reserved code)

  execute_process(COMMAND "${TA}" compile "${WORK}/result.ta" -o "${WORK}/plain.taobj"
                  COMMAND_ERROR_IS_FATAL ANY)
  execute_process(COMMAND "${TA}" link --exe --in "${WORK}/plain.taobj" --out "${WORK}/plain"
                  RESULT_VARIABLE status ERROR_VARIABLE stderr)
  if(NOT status STREQUAL "1" OR NOT stderr MATCHES "executable entry is missing")
    message(FATAL_ERROR "expected an object missing an entry to be rejected, got exit ${status}, stderr [${stderr}]")
  endif()
else()
  message(FATAL_ERROR "unknown taexe test case [${CASE}]")
endif()
