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
elseif(CASE STREQUAL "syscall")
  # Copies stdin to stdout through raw system calls; a closed descriptor gives -EBADF.
  file(WRITE "${WORK}/echo.ta" [=[
fn main(args : view(view(u8))) : variant(i32, error) {
  buf : mut array(u8, 7) = {}
  b := buf.view_mut()
  bad : mut i64 = 0
  unsafe { bad = ta::syscall(1, 99, b.ptr, usize(1)) }
  if bad != -9 { return 2 }
  while true {
    n : mut i64 = 0
    unsafe { n = ta::syscall(0, 0, b.ptr, b.len) }
    if n < 0 { return 3 }
    if n == 0 { return 0 }
    off : mut i64 = 0
    while off < n {
      w : mut i64 = 0
      unsafe { w = ta::syscall(u32(1), i8(1), pointer(usize(b.ptr) + usize(off)), n - off) }
      if w <= 0 { return 4 }
      off += w
    }
  }
}
]=])
  build_program(echo -O2)
  set(input "")
  foreach(index RANGE 1 300)
    string(APPEND input "line ${index}\n")
  endforeach()
  execute_process(COMMAND "${WORK}/echo" INPUT_FILE /dev/null RESULT_VARIABLE status OUTPUT_VARIABLE stdout)
  if(NOT status STREQUAL "0" OR NOT stdout STREQUAL "")
    message(FATAL_ERROR "echo of empty input: exit ${status}, stdout [${stdout}]")
  endif()
  file(WRITE "${WORK}/input.txt" "${input}")
  execute_process(COMMAND "${WORK}/echo" INPUT_FILE "${WORK}/input.txt" RESULT_VARIABLE status OUTPUT_VARIABLE stdout)
  if(NOT status STREQUAL "0" OR NOT stdout STREQUAL "${input}")
    message(FATAL_ERROR "echo: exit ${status}, stdout of [${stdout}]")
  endif()

  function(reject_syscall name expected)
    file(WRITE "${WORK}/${name}.ta" "${ARGN}\n")
    execute_process(COMMAND "${TA}" compile --exe "${WORK}/${name}.ta" -o "${WORK}/${name}.taobj"
                    RESULT_VARIABLE status ERROR_VARIABLE stderr)
    if(NOT status STREQUAL "1" OR NOT stderr MATCHES "${expected}")
      message(FATAL_ERROR "ta::syscall ${name}: expected [${expected}], got exit ${status}, stderr [${stderr}]")
    endif()
  endfunction()
  set(main_head "fn main(args : view(view(u8))) : variant(i32, error) {")
  reject_syscall(outside "requires an 'unsafe' block" "${main_head} r := ta::syscall(39)\n return 0 }")
  reject_syscall(pure "pure fn" "pure fn f() : i64 { unsafe { return ta::syscall(39) } }\n${main_head} return 0 }")
  reject_syscall(arity "at most 6 arguments" "${main_head} unsafe { r := ta::syscall(1, 2, 3, 4, 5, 6, 7, 8) }\n return 0 }")
  reject_syscall(float "at most 64 bits or a pointer" "${main_head} unsafe { r := ta::syscall(1, 1.5) }\n return 0 }")
  reject_syscall(wide "at most 64 bits or a pointer" "${main_head} x : i128 = 1\n unsafe { r := ta::syscall(1, x) }\n return 0 }")
  reject_syscall(number "number must be an integer" "${main_head} p : pointer = null\n unsafe { r := ta::syscall(p) }\n return 0 }")
else()
  message(FATAL_ERROR "unknown taexe test case [${CASE}]")
endif()
