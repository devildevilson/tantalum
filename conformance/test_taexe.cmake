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
  check_run(result 16 "error: hello_world (main)\n")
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
elseif(CASE STREQUAL "contract")
  # Enums, `flags(E)` and constant field defaults reach a consumer through a binary contract.
  file(WRITE "${WORK}/kit.ta" [=[
module kit_source

class scratch { a : i32 = 0 }

export v1 {
  error unavailable
  enum stream : u8 { input, output, diag = 7 }
  enum flags perm : u16 { read, write, exec, rw = read | write }
  class point {
    x : i32 = -7
    y : u64 = 18446744073709551615
    fn sum() : i64 { return i64(x) + 1 }
    // takes a class of abi(native): stays out of the contract
    fn _fill(s : ref mut scratch) { s.a = x }
  }
  class config {
    s : stream = stream::diag
    p : flags(perm) = perm::rw
    name : view(u8) = "kit \"v1\""
    scale : f32 = -0.5
    on : bool = true
    at : point = {y := 3}
    pair : {i8, i64} = {-1, 2}
    raw : pointer = null
    plain : i32
  }
  fn describe(c : config) : i64 { return i64(c.s) * 100 + i64(c.at.x) }

  // Constants: compile-time values for the client too.
  max_len : const usize = 24
  ratio : const f64 = -0.25
  label : const view(u8) = "kit"
  loud : const stream = stream::diag
  masks : const array(u16, 3) = {1, 2, 4}
  namespace limits { floor : const i32 = -40 }
}
]=])
  file(WRITE "${WORK}/app.ta" [=[
import kit::v1 as k

fn main(args : view(view(u8))) : variant(i32, error) {
  if ta::error_owner(k::unavailable) != "kit" || ta::error_module(k::unavailable) != "kit_source" ||
     ta::error_str(k::unavailable) != "unavailable" { return 12 }
  c := k::config{}
  if c.s != k::stream::diag || i32(k::stream::output) != 1 { return 2 }
  if !(k::perm::write in c.p) || k::perm::exec in c.p { return 3 }
  if c.name != "kit \"v1\"" || c.scale != -0.5 || !c.on || c.plain != 0 { return 4 }
  if c.at.x != -7 || c.at.y != 3 { return 5 }
  pt := k::point{}
  if pt.sum() != -6 { return 9 }
  if pt.y != 18446744073709551615 { return 8 }
  if c.pair[0] != -1 || c.pair[1] != 2 || c.raw != null { return 6 }
  d := k::config{s := k::stream::input}
  if k::describe(c) != 693 || k::describe(d) != -7 { return 7 }
  b : array(u8, k::max_len) = {}
  if b.len != 24 || k::ratio != -0.25 || k::label != "kit" || k::loud != k::stream::diag { return 10 }
  if k::masks[2] != 4 || k::limits::floor != -40 { return 11 }
  const if k::max_len != 24 { ta::compile_error("a constant of the contract is not a compile-time value") }
  return 0
}
]=])
  foreach(step
      "compile;${WORK}/kit.ta;-o;${WORK}/kit.taobj;--emit-exp;v1=${WORK}/kit.taexp"
      "lib-pack;--in;${WORK}/kit.taobj;--out;${WORK}/kit.talib;--id;kit"
      "compile;--exe;${WORK}/app.ta;-o;${WORK}/app.taobj;--import-exp;kit::v1=${WORK}/kit.taexp"
      "link;--exe;--in;${WORK}/app.taobj;--in-lib;${WORK}/kit.talib;--provider-exp;kit=${WORK}/kit.taexp:kit:v1;--bind;main:k=kit;--out;${WORK}/app")
    execute_process(COMMAND "${TA}" ${step} OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
  endforeach()
  check_run(app 0 "")

  execute_process(COMMAND "${TA}" inspect "${WORK}/kit.taexp" OUTPUT_VARIABLE dump COMMAND_ERROR_IS_FATAL ANY)
  if(NOT dump MATCHES "point\\.sum \\(params=1" OR dump MATCHES "_fill")
    message(FATAL_ERROR "inspect of kit.taexp: methods are wrong:\n${dump}")
  endif()
  foreach(line "Constants:\n  label : tid=[0-9]+ = \"kit\"\n  limits::floor : tid=6 = -40\n"
               "  masks : tid=[0-9]+ = {1, 2, 4}\n  max_len : tid=12 = 24\n  ratio : tid=11 = -0.25"
               "Enum perm \\(flags\\)" "  rw = 3 \\(composite\\)" "  diag = 7"
               "  name : tid=[0-9]+ @[0-9]+ = \"kit \\\\\"v1\\\\\"\"" "  at : tid=[0-9]+ @[0-9]+ = {y := 3}"
               "  pair : tid=[0-9]+ @[0-9]+ = {-1, 2}" "  y : tid=9 @8 = 18446744073709551615")
    if(NOT dump MATCHES "${line}")
      message(FATAL_ERROR "inspect of kit.taexp lacks [${line}]:\n${dump}")
    endif()
  endforeach()

  # A binary contract lists only what its client calls: a block exporting templates or `const fn`
  # belongs to a source library and is no contract. Inner templates are the library's own.
  file(WRITE "${WORK}/gen.ta" [=[
module gen

fn twice(x : any) : i32 { return i32(x) * 2 }

export v1 {
  fn run() : i32 { return twice(u8(3)) }
}
export v2 {
  fn size() : i32 { return 1 }
  fn pick(x : any) : i32 { return 2 }
  const fn limit() : i32 { return 3 }
}
]=])
  execute_process(COMMAND "${TA}" compile "${WORK}/gen.ta" -o "${WORK}/gen.taobj" --emit-exp "v1=${WORK}/gen.v1.taexp"
                  OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
  execute_process(COMMAND "${TA}" compile "${WORK}/gen.ta" -o "${WORK}/gen.taobj" --emit-exp "v2=${WORK}/gen.v2.taexp"
                  RESULT_VARIABLE status ERROR_VARIABLE err OUTPUT_QUIET)
  if(status STREQUAL "0" OR NOT err MATCHES "export block 'v2' of gen cannot be a binary contract: it exports template fn pick, const fn limit")
    message(FATAL_ERROR "gen.ta v2: expected the contract to be refused, got exit ${status}: ${err}")
  endif()

  # A default that runs code cannot cross a binary contract, also in a class reached only
  # through an exported one.
  file(WRITE "${WORK}/dynamic.ta" [=[
module dynamic

fn seed() : i32 { return 5 }
class inner { v : i32 = seed() }
export v1 {
  class outer { i : inner }
}
]=])
  execute_process(COMMAND "${TA}" compile "${WORK}/dynamic.ta" -o "${WORK}/dynamic.taobj"
                  RESULT_VARIABLE status ERROR_VARIABLE stderr)
  if(NOT status STREQUAL "1" OR NOT stderr MATCHES "4:25: default of field 'v' of exported class 'inner' is not a constant")
    message(FATAL_ERROR "non-constant default: exit ${status}, stderr [${stderr}]")
  endif()
elseif(CASE STREQUAL "stdio" OR CASE STREQUAL "stdio_lib")
  # std/io from stdlib/: imported from its source with its object linked in (stdio), or through
  # its binary contract from a library (stdio_lib). Copies the input through a small buffer; a
  # writer into memory takes the same `write_all`, and so does `fd` as `runtime mut io::output`.
  file(WRITE "${WORK}/app.ta" [=[
import std/io::v1 as io

class memory : io::output {
  _buf : view(mut u8)
  _len : usize = 0
  mut fn write(bytes : view(u8)) : variant(usize, error) {
    n : mut usize = 0
    while n < bytes.len && _len < _buf.len {
      _buf[_len] = bytes[n]
      _len += 1
      n += 1
    }
    if n == 0 && bytes.len != 0 { return io::no_space }
    return n
  }
}

fn main(args : view(view(u8))) : variant(i32, error) {
  store : mut array(u8, 4) = {}
  m : mut memory = {_buf := store.view_mut()}
  io::write_all(m, "abc") or return
  if io::write_all(m, "de") != io::no_space || m._len != 4 { return 7 }

  buf : mut array(u8, 5) = {}
  b := buf.view_mut()
  input : mut io::fd = io::stdin()
  out : mut io::fd = io::stdout()
  total : mut usize = 0
  while true {
    n := input.read(b) or return
    if n == 0 { break }
    io::write_all(out, b.slice(0, n)) or return
    total += n
  }
  if total == 0 { report(io::stderr()) or return }
  if out.number() != 1 { return 8 }
  return 0
}

fn report(o : runtime mut io::output) : error {
  return io::write_all(o, "empty\n")
}
]=])
  if(CASE STREQUAL "stdio")
    set(steps
        "compile|${STDLIB}/std/io/io.ta|-o|${WORK}/io.taobj"
        "compile|--exe|${WORK}/app.ta|-I|${STDLIB}|-o|${WORK}/app.taobj"
        "link|--exe|--in|${WORK}/app.taobj|--in|${WORK}/io.taobj|--out|${WORK}/app")
  else()
    set(steps
        "compile|${STDLIB}/std/io/io.ta|-o|${WORK}/io.taobj|--emit-exp|v1=${WORK}/io.taexp"
        "lib-pack|--in|${WORK}/io.taobj|--out|${WORK}/io.talib|--id|std/io"
        "compile|--exe|${WORK}/app.ta|-o|${WORK}/app.taobj|--import-exp|std/io::v1=${WORK}/io.taexp"
        "link|--exe|--in|${WORK}/app.taobj|--in-lib|${WORK}/io.talib|--provider-exp|std/io=${WORK}/io.taexp:std/io:v1|--bind|main:io=std/io|--out|${WORK}/app")
  endif()
  # Steps are `|`-separated: a list of lists would flatten.
  foreach(step IN LISTS steps)
    string(REPLACE "|" ";" step "${step}")
    execute_process(COMMAND "${TA}" ${step} OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
  endforeach()
  if(CASE STREQUAL "stdio_lib")
    # The contract carries the methods of `fd` and the interfaces it implements.
    execute_process(COMMAND "${TA}" inspect "${WORK}/io.taexp" OUTPUT_VARIABLE dump COMMAND_ERROR_IS_FATAL ANY)
    foreach(line "Class fd \\(size=4\\) : input, output" "fd\\.read \\(params=2, ret_tid=[0-9]+\\) method"
                 "fd\\.write \\(params=2, ret_tid=[0-9]+\\) method" "  \\[[0-9]\\] closed\n")
      if(NOT dump MATCHES "${line}")
        message(FATAL_ERROR "inspect of io.taexp lacks [${line}]:\n${dump}")
      endif()
    endforeach()
  endif()

  set(input "")
  foreach(index RANGE 1 200)
    string(APPEND input "строка ${index}\n")
  endforeach()
  file(WRITE "${WORK}/input.txt" "${input}")
  execute_process(COMMAND "${WORK}/app" INPUT_FILE "${WORK}/input.txt"
                  RESULT_VARIABLE status OUTPUT_VARIABLE stdout ERROR_VARIABLE stderr)
  if(NOT status STREQUAL "0" OR NOT stdout STREQUAL "${input}" OR NOT stderr STREQUAL "")
    message(FATAL_ERROR "copy: exit ${status}, stderr [${stderr}]")
  endif()
  execute_process(COMMAND "${WORK}/app" INPUT_FILE /dev/null
                  RESULT_VARIABLE status OUTPUT_VARIABLE stdout ERROR_VARIABLE stderr)
  if(NOT status STREQUAL "0" OR NOT stdout STREQUAL "" OR NOT stderr STREQUAL "empty\n")
    message(FATAL_ERROR "empty input: exit ${status}, stdout [${stdout}], stderr [${stderr}]")
  endif()

  # Failures of the output stream reach `main` as errors of std/io.
  foreach(redirect_key "&-;closed (std/io)" "/dev/full;no_space (std/io)")
    list(GET redirect_key 0 redirect)
    list(GET redirect_key 1 key)
    execute_process(COMMAND sh -c "exec \"$0\" <\"$1\" >${redirect}" "${WORK}/app" "${WORK}/input.txt"
                    RESULT_VARIABLE status ERROR_VARIABLE stderr)
    if(NOT status STREQUAL "16" OR NOT stderr STREQUAL "error: ${key}\n")
      message(FATAL_ERROR "output ${redirect}: exit ${status}, stderr [${stderr}]")
    endif()
  endforeach()
else()
  message(FATAL_ERROR "unknown taexe test case [${CASE}]")
endif()
