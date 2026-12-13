# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0
#
# The standard library from its sources: the tests of a module, and the module used by another
# one (a source import, the module's own object linked in).

file(MAKE_DIRECTORY "${WORK}")

# Runs `ta test` on a file; every test must pass.
function(run_tests file)
  foreach(opt -O0 -O2)
    execute_process(
      COMMAND "${TA}" test "${file}" ${opt} ${ARGN}
      RESULT_VARIABLE status OUTPUT_VARIABLE out ERROR_VARIABLE err
    )
    if(NOT status STREQUAL "0" OR NOT out MATCHES "test result: [1-9][0-9]* passed, 0 failed")
      message(FATAL_ERROR "ta test ${file} ${opt}: exit ${status}\n${out}${err}")
    endif()
  endforeach()
endfunction()

# Expects compiling `name`.ta to fail with stderr matching `pattern`.
function(compile_fails name pattern)
  execute_process(
    COMMAND "${TA}" compile "${WORK}/${name}.ta" -I "${STDLIB}" -o "${WORK}/${name}.taobj"
    RESULT_VARIABLE status ERROR_VARIABLE err OUTPUT_QUIET
  )
  if(status STREQUAL "0" OR NOT err MATCHES "${pattern}")
    message(FATAL_ERROR "${name}: expected a compile error matching [${pattern}], got exit ${status}: ${err}")
  endif()
endfunction()

execute_process(
  COMMAND "${TA}" compile "${STDLIB}/std/io/io.ta" -o "${WORK}/io.taobj"
  OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY
)

if(CASE STREQUAL "fmt")
  run_tests("${STDLIB}/std/fmt/fmt.ta" -I "${STDLIB}" --link "${WORK}/io.taobj")

elseif(CASE STREQUAL "fmt_import")
  execute_process(
    COMMAND "${TA}" compile "${STDLIB}/std/fmt/fmt.ta" -I "${STDLIB}" -o "${WORK}/fmt.taobj"
    OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY
  )

  # The program's own names equal to the library's inner ones change nothing in it.
  set(app_decls [=[
import std/fmt::v1 as fmt

enum level { low, high }
enum flags mode : u8 { read, write }
impl flags(mode) {
  fn format(w : ref mut fmt::writer, sp : fmt::spec) : error
}
impl flags(mode) {
  // in place of the names of the flags: the bits
  fn format(w : ref mut fmt::writer, sp : fmt::spec) : error {
    fmt::value(w, u8(this), sp) or return
  }
}
class point {
  x : i32 = 0
  y : i32 = 0
  fn format(w : ref mut fmt::writer, sp : fmt::spec) : error {
    fmt::write(w, "<{}:{}>", x, y) or return
  }
}
error app { boom }

fn problem(x : i32) : i32 { return x }
class writer { z : i32 = 0 }
const fn segment_count(f : view(u8)) : usize { return 99 }

fn render(out : view(mut u8)) : variant(usize, error) {
  m : flags(mode) = mode::read | mode::write
  return fmt::to(out, "{} {:>5} {} [{:<4}] {:#06x} {} {:.2f} {}", point{x := 1, y := -2}, level::high, m, "s",
                 problem(255), true, 2.675, f32(0.1))
}
]=])
  file(WRITE "${WORK}/app.ta" "module app\nimport t/aux::v1 as aux\n${app_decls}" [=[

test "fmt from another module" {
  b : mut array(u8, 64) = {}
  n := render(b.view_mut()) or { 0 }
  r : view(u8) = b.view().slice(0, n)
  assert(r == "<1:-2>  high 3 [s   ] 0x00ff true 2.67 0.1")
  e : error = app::boom
  k := fmt::to_rt(b.view_mut(), "{1}/{0}", e, level::low) or { 0 }
  r2 : view(u8) = b.view().slice(0, k)
  assert(r2 == "low/app::boom (app)")
}

// In one library image errors of different modules stay apart, each owned by its module.
error no_room
error oops
test "errors of the modules of one library" {
  assert(aux::get() != oops && ta::error_module(aux::get()) == "t/aux" && ta::error_str(aux::get()) == "oops")
  assert(ta::error_module(oops) == "app")
  assert(ta::error_owner(oops) == ta::error_owner(aux::get()))
  assert(no_room != fmt::no_room)
  assert(ta::error_str(fmt::no_room) == "no_room" && ta::error_module(fmt::no_room) == "std/fmt")
  assert(ta::error_str(no_room) == "no_room" && ta::error_module(no_room) == "app")
  b : mut array(u8, 2) = {}
  r := fmt::to(b.view_mut(), "abc")
  match r {
    usize { assert(false) }
    error { assert(r == fmt::no_room && r != no_room) }
  }
}
]=])
  # `aux` has an inner error named like one of the program's.
  file(WRITE "${WORK}/t/aux.ta" "module t/aux\nerror oops\nexport v1 {\n  fn get() : error { return oops }\n}\n")
  execute_process(COMMAND "${TA}" compile "${WORK}/t/aux.ta" -o "${WORK}/aux.taobj" OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
  run_tests("${WORK}/app.ta" -I "${STDLIB}" -I "${WORK}" --link "${WORK}/fmt.taobj"
            --link "${WORK}/io.taobj" --link "${WORK}/aux.taobj")

  # A program writing what it formats; an error prints its path in the module declaring it and
  # that module. The program's own `closed` is another error than the one of std/io.
  file(WRITE "${WORK}/main.ta" "module main\nimport std/io::v1 as io\n${app_decls}" [=[
error closed

fn main(args : view(view(u8))) : variant(i32, error) {
  if closed == io::closed { return 3 }
  b : mut array(u8, 96) = {}
  n := render(b.view_mut()) or return
  w : mut fmt::writer = {_out := b.view_mut().slice(n, b.len)}
  fmt::write(w, " {} {}\n", io::closed, closed) or return
  total := n + w.len()
  io::write_all(io::stdout(), b.view().slice(0, total)) or return
  return 0
}
]=])
  execute_process(
    COMMAND "${TA}" compile --exe "${WORK}/main.ta" -I "${STDLIB}" -o "${WORK}/main.taobj"
    OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY
  )
  execute_process(
    COMMAND "${TA}" link --exe --in "${WORK}/main.taobj" --in "${WORK}/fmt.taobj" --in "${WORK}/io.taobj"
            --out "${WORK}/main"
    OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY
  )
  execute_process(
    COMMAND "${WORK}/main"
    RESULT_VARIABLE status OUTPUT_VARIABLE out ERROR_VARIABLE err
  )
  set(want "<1:-2>  high 3 [s   ] 0x00ff true 2.67 0.1 closed (std/io) closed (main)\n")
  if(NOT status STREQUAL "0" OR NOT out STREQUAL want OR NOT err STREQUAL "")
    message(FATAL_ERROR "main: expected [${want}], got exit ${status}, stdout [${out}], stderr [${err}]")
  endif()

  # Only fmt is imported by the caller. Exercise all three writer operations
  # across buffer boundaries, including a newline after an exactly full buffer.
  file(WRITE "${WORK}/print.ta" [=[
import std/fmt::v1 as fmt

static calls : mut i32 = 0
error rejected
class reject {
  fn format(w : ref mut fmt::writer, sp : fmt::spec) : error { return rejected }
}
class wide {
  fn format(w : ref mut fmt::writer, sp : fmt::spec) : error {
    calls += 1
    w.repeat('x', 8191) or return
    w.put("yz") or return
    n := w.len()
    fmt::write(w, "({})", n) or return
  }
}

fn main(args : view(view(u8))) : variant(i32, error) {
  if args.len > 1 {
    fmt::println("{}", wide{}) or return
    return 0
  }
  if fmt::println("{}", reject{}) != rejected { return 3 }
  fmt::print("") or return
  fmt::print("Hello, {}!", "world") or return
  fmt::println() or return
  fmt::println("{{{1:#06x}}} {0:.2f} {2}", 2.675, 255, true) or return
  fmt::println("{}", wide{}) or return
  fmt::println("{:>4096}", "z") or return
  fmt::println("done") or return
  if calls != 1 { return 4 }
  return 0
}
]=])
  string(REPEAT "x" 8191 xs)
  string(REPEAT " " 4095 pad)
  set(want "Hello, world!\n{0x00ff} 2.67 true\n${xs}yz(8193)\n${pad}z\ndone\n")
  foreach(opt -O0 -O2)
    execute_process(COMMAND "${TA}" compile --exe "${WORK}/print.ta" -I "${STDLIB}" ${opt} -o "${WORK}/print.taobj"
                    OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
    execute_process(COMMAND "${TA}" link --exe --in "${WORK}/print.taobj" --in "${WORK}/fmt.taobj"
                    --in "${WORK}/io.taobj" --out "${WORK}/print" OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
    execute_process(COMMAND "${WORK}/print" RESULT_VARIABLE status OUTPUT_VARIABLE out ERROR_VARIABLE err)
    if(NOT status STREQUAL "0" OR NOT out STREQUAL want OR NOT err STREQUAL "")
      message(FATAL_ERROR "print ${opt}: exit ${status}, unexpected output, stderr [${err}]")
    endif()
    foreach(arg "" "long")
      execute_process(COMMAND sh -c "exec \"$0\" \"$@\" >/dev/full" "${WORK}/print" ${arg}
                      RESULT_VARIABLE status ERROR_VARIABLE err)
      if(NOT status STREQUAL "16" OR NOT err STREQUAL "error: no_space (std/io)\n")
        message(FATAL_ERROR "print ${opt} ${arg}: exit ${status}, stderr [${err}]")
      endif()
    endforeach()
  endforeach()

  # A format string the arguments do not fit is a compile error at the call.
  set(print_head "module bad\nimport std/fmt::v1 as fmt\nfn f() : error {\n")
  file(WRITE "${WORK}/bad_print.ta" "${print_head}  fmt::print(\"{} {}\", 1) or return\n}\n")
  compile_fails(bad_print "a field has no argument")
  file(WRITE "${WORK}/bad_println.ta" "${print_head}  fmt::println(\"{:x}\", \"text\") or return\n}\n")
  compile_fails(bad_println "the field type does not suit its argument")
  set(bad_head "module bad\nimport std/fmt::v1 as fmt\nfn f(b : view(mut u8)) : usize {\n")
  file(WRITE "${WORK}/bad_count.ta" "${bad_head}  return fmt::to(b, \"{} {}\", 1) or { 0 }\n}\n")
  compile_fails(bad_count "fmt.ta:sema error: [0-9]+:[0-9]+: compile_error: format string: a field has no argument\n  note: in 'write' called at [^\n]*fmt.ta:[0-9]+:[0-9]+\n  note: in 'fmt::to' called at [^\n]*bad_count.ta:4:10")
  file(WRITE "${WORK}/bad_kind.ta" "${bad_head}  return fmt::to(b, \"{:x}\", \"text\") or { 0 }\n}\n")
  compile_fails(bad_kind "the field type does not suit its argument")
  file(WRITE "${WORK}/bad_wide.ta" "${bad_head}  return fmt::to(b, \"{}\", i128(1)) or { 0 }\n}\n")
  compile_fails(bad_wide "128-bit numbers are not supported yet")
  file(WRITE "${WORK}/bad_precision.ta" "${bad_head}  return fmt::to(b, \"{:.2}\", 7) or { 0 }\n}\n")
  compile_fails(bad_precision "a precision is only for floating-point numbers")
  file(WRITE "${WORK}/bad_float_kind.ta" "${bad_head}  return fmt::to(b, \"{:x}\", 1.5) or { 0 }\n}\n")
  compile_fails(bad_float_kind "the field type does not suit its argument")
  file(WRITE "${WORK}/bad_type.ta" "${bad_head}  return fmt::to(b, \"{}\", fmt::spec{}) or { 0 }\n}\n")
  compile_fails(bad_type "this type has no format")

else()
  message(FATAL_ERROR "unknown case ${CASE}")
endif()
