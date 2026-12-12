# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

set(out "${WORK}/example output")
execute_process(COMMAND "${TA}" build --out "${out}"
                WORKING_DIRECTORY "${PROJECT}" COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${TA}" build --file "${PROJECT}/build.cfg" -p release -j8 --out "${out}" hello
                COMMAND_ERROR_IS_FATAL ANY)
foreach(profile debug release)
  set(executable "${out}/${profile}/bin/linux-x86_64-v1/hello")
  execute_process(COMMAND "${executable}" COMMAND_ERROR_IS_FATAL ANY)
  file(SHA256 "${executable}" ${profile}_hash)
  execute_process(COMMAND "${CMAKE_COMMAND}" -E compare_files
    "${PROJECT}/main.ta" "${out}/${profile}/share/hello/main.ta" COMMAND_ERROR_IS_FATAL ANY)
endforeach()
if(debug_hash STREQUAL release_hash)
  message(FATAL_ERROR "debug and release unexpectedly produced identical executables")
endif()

set(config_project "${WORK}/config only")
file(MAKE_DIRECTORY "${config_project}")
configure_file("${PROJECT}/build.cfg" "${config_project}/build.cfg" COPYONLY)
configure_file("${PROJECT}/main.ta" "${config_project}/main.ta" COPYONLY)
execute_process(COMMAND "${TA}" build -j8
                WORKING_DIRECTORY "${config_project}" COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${config_project}/out/debug/bin/linux-x86_64-v1/hello"
                COMMAND_ERROR_IS_FATAL ANY)

set(ambiguous_project "${WORK}/ambiguous project")
file(MAKE_DIRECTORY "${ambiguous_project}")
configure_file("${PROJECT}/build.cfg" "${ambiguous_project}/build.cfg" COPYONLY)
configure_file("${PROJECT}/build.cfg" "${ambiguous_project}/build.tavl" COPYONLY)
execute_process(COMMAND "${TA}" build WORKING_DIRECTORY "${ambiguous_project}"
                RESULT_VARIABLE status ERROR_VARIABLE stderr)
if(NOT status STREQUAL "1" OR NOT stderr MATCHES "both build.cfg and build.tavl exist")
  message(FATAL_ERROR "expected ambiguous manifest rejection, got exit ${status}, stderr [${stderr}]")
endif()

set(flat "${WORK}/flat")
file(MAKE_DIRECTORY "${flat}/src" "${flat}/lists")
file(WRITE "${flat}/src/main.ta" [=[
namespace cli {
  fn start(args : view(view(u8))) : variant(i32, error) {
    ta::static_assert(ta::build.feature, "expected the command-line parameter")
    ta::static_assert(ta::build.triplet == "linux-x86_64-v1", "expected the target triplet")
    return from_list() + from_step() + from_platform()
  }
}
]=])
file(WRITE "${flat}/src/listed.ta" "fn from_list() : i32 { return 0 }\n")
file(WRITE "${flat}/src/linux.ta" "fn from_platform() : i32 { return 0 }\n")
file(WRITE "${flat}/fragment.ta" "fn from_step() : i32 { return 0 }\n")
file(WRITE "${flat}/src/tool.ta" "fn main(args : view(view(u8))) : variant(i32, error) { return 0 }\n")
file(WRITE "${flat}/lists/main.tavl" "sources = [ ../src / listed.ta ]\n")
file(WRITE "${flat}/build.cfg" [=[
build_format = 1
project = flat
default_profile = release

section = configuration
param = feature
type = bool
default = false
profile = base
opt = 1
profile = release
base = base
when = [{ if = { os = linux }, apply = { set = { feature = false } } }]

section = application
target = server
kind = exe
entry = "cli::start"
sources = [ src / main.ta ]
source_lists = [lists/main.tavl]
generated_sources = [{ target = prepare, step = fragment, output = generated.ta }]
prebuild = [prepare]
postbuild = [stage_windows]
when = [
  { if = { os = windows }, append = { sources = [src/absent.ta] } },
  { if = { os = linux, profile = release }, apply = { postbuild = [stage] }, append = { sources = [src/linux.ta] } }
]

section = steps
target = prepare
kind = steps
steps = [
  { kind = copy, name = fragment, from = fragment.ta, to = generated.ta },
  { kind = run, name = verify, tool = { target = check }, inputs = [{ step = fragment, output = generated.ta }], args = [{ input = 0 }] }
]
target = check
kind = exe
sources = [src/tool.ta]
target = stage
kind = steps
steps = [{ kind = copy, name = binary, from = { artifact = primary }, to = server-copy, publish = share/server-copy }]
target = stage_windows
kind = steps
steps = [{ kind = copy, name = unused, from = absent.txt, to = absent.txt }]
]=])
execute_process(COMMAND "${TA}" build -p release -j8 --set feature=true server
                WORKING_DIRECTORY "${flat}" COMMAND_ERROR_IS_FATAL ANY)
set(flat_binary "${flat}/out/release/application/bin/linux-x86_64-v1/server")
execute_process(COMMAND "${flat_binary}" COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${CMAKE_COMMAND}" -E compare_files
  "${flat_binary}" "${flat}/out/release/application/share/server-copy" COMMAND_ERROR_IS_FATAL ANY)

file(WRITE "${flat}/invalid.cfg" [=[
build_format = 1
project = invalid
profile = debug
target = bad
kind = exe
when = [{ if = { os = linux }, append = { sources = [src/missing.ta] } }]
]=])
execute_process(COMMAND "${TA}" build --file "${flat}/invalid.cfg"
                RESULT_VARIABLE status ERROR_VARIABLE stderr)
if(NOT status STREQUAL "1" OR NOT stderr MATCHES "invalid.cfg:6:[0-9]+: error: missing source")
  message(FATAL_ERROR "expected source position from when, got exit ${status}, stderr [${stderr}]")
endif()

file(WRITE "${flat}/src/diag.ta" "namespace cli { fn start(args : view(view(u8))) : variant(i32, error) { return 0 } }\n")
file(WRITE "${flat}/src/broken.ta" "fn step() : i32 { return unknown_name }\n")
file(WRITE "${flat}/compiler-error.cfg" [=[
build_format = 1
project = diagnostic
profile = debug
target = server
kind = exe
entry = "cli::start"
sources = [src/diag.ta, src/broken.ta]
]=])
execute_process(COMMAND "${TA}" build --file "${flat}/compiler-error.cfg"
                RESULT_VARIABLE status ERROR_VARIABLE stderr)
if(NOT status STREQUAL "1" OR NOT stderr MATCHES "broken.ta:sema error:"
   OR NOT stderr MATCHES "compiler-error.cfg:7:25: note: compile server failed: exit status 1")
  message(FATAL_ERROR "expected compiler and manifest positions, got exit ${status}, stderr [${stderr}]")
endif()

file(WRITE "${flat}/duplicate.cfg" [=[
build_format = 1
project = duplicate
section = first
target = server
kind = exe
target = server
kind = exe
]=])
execute_process(COMMAND "${TA}" build --file "${flat}/duplicate.cfg"
                RESULT_VARIABLE status ERROR_VARIABLE stderr)
if(NOT status STREQUAL "1" OR NOT stderr MATCHES "duplicate.cfg:6:1: error: duplicate declaration"
   OR NOT stderr MATCHES "duplicate.cfg:4:1: note: previous declaration")
  message(FATAL_ERROR "expected both declaration positions, got exit ${status}, stderr [${stderr}]")
endif()

execute_process(COMMAND "${TA}" build --file "${PROJECT}/build.cfg" --profile missing --out "${out}"
                RESULT_VARIABLE status ERROR_VARIABLE stderr)
if(NOT status STREQUAL "1" OR NOT stderr MATCHES "unknown profile: missing")
  message(FATAL_ERROR "expected unknown profile rejection, got exit ${status}, stderr [${stderr}]")
endif()

set(legacy "${WORK}/legacy")
file(MAKE_DIRECTORY "${legacy}")
file(WRITE "${legacy}/main.ta" "fn main(args : view(view(u8))) : variant(i32, error) { return 0 }\n")
file(WRITE "${legacy}/main.cfg" [=[
build_format = 1
project = legacy
profile = debug
target = app
kind = exe
main = main.ta
]=])
file(WRITE "${legacy}/copy.cfg" [=[
build_format = 1
project = legacy
copy = [{ from = main.ta, to = main.ta }]
profile = debug
target = app
kind = exe
sources = [main.ta]
]=])
foreach(manifest main copy)
  execute_process(COMMAND "${TA}" build --file "${legacy}/${manifest}.cfg" --out "${legacy}/out"
                  RESULT_VARIABLE status ERROR_VARIABLE stderr)
  if(NOT status STREQUAL "1" OR NOT stderr MATCHES "unsupported key [a-z.]*\\.${manifest}")
    message(FATAL_ERROR "expected the non-standard field '${manifest}' to be rejected, got exit ${status}, stderr [${stderr}]")
  endif()
endforeach()

set(workspace "${WORK}/workspace")
file(MAKE_DIRECTORY "${workspace}/libs/codec")
file(WRITE "${workspace}/main.ta" [=[
module server
import workspace/codec::v1 as decoder

fn main(args : view(view(u8))) : variant(i32, error) {
  return decoder::value() - 17
}
]=])
file(WRITE "${workspace}/libs/codec/core.ta" [=[
module workspace/codec
export v1 {
  fn value() : i32 {
    ta::static_assert(ta::build.value == 17, "expected the child manifest's build parameter")
    return 17
  }
}
]=])
file(WRITE "${workspace}/libs/codec/support.ta" [=[
module workspace/support
export v1 { fn value() : i32 { return 1 } }
]=])
file(WRITE "${workspace}/libs/codec/readme.txt" "Codec SDK\n")
file(WRITE "${workspace}/libs/codec/build.cfg" [=[
build_format = 1
project = codec
default_profile = release
param = value
type = i64
default = 17
profile = release
opt = 2

section = lib
target = core
kind = lib
module = "workspace/codec"
output_name = codec
sources = [core.ta]
exports = [v1]
runtime_deps = ["support::core"]
postbuild = [notes]
target = notes
kind = steps
steps = [{ name = readme, kind = copy, from = readme.txt, to = readme.txt, publish = doc/readme.txt }]

section = support
target = core
kind = lib
module = "workspace/support"
output_name = support
sources = [support.ta]
exports = [v1]
forms = [dynamic]
target = unused
kind = exe
sources = [absent.ta]
]=])
file(WRITE "${workspace}/build.cfg" [=[
build_format = 1
project = workspace
profile = debug
subproject = codec
path = libs/codec
dep = codec_api
use_subproject = codec
use_target = "lib::core"
link = static

section = app
target = server
kind = exe
sources = [main.ta]
deps = [codec_api]
runtime_deps = ["codec::lib::core"]
postbuild = [install]
target = install
kind = steps
steps = [
  { name = runtime, kind = copy_dependencies, publish = bin/linux-x86_64-v1 },
  { name = sdk, kind = copy_artifacts, from = { dep = codec_api }, publish = sdk },
  { name = dynamic_only, kind = copy_artifacts, from = { target = "codec::support::core", form = dynamic, role = dynamic }, publish = tools }
]

section = workspace
target = all
kind = group
members = ["app::server"]
]=])
execute_process(COMMAND "${TA}" build -j8 workspace::all
                WORKING_DIRECTORY "${workspace}" COMMAND_ERROR_IS_FATAL ANY)
set(out "${workspace}/out/debug/app")
execute_process(COMMAND "${out}/bin/linux-x86_64-v1/server" COMMAND_ERROR_IS_FATAL ANY)
foreach(library codec support)
  execute_process(COMMAND "${TA}" inspect "${out}/bin/linux-x86_64-v1/${library}.tadyn"
                  COMMAND_ERROR_IS_FATAL ANY)
endforeach()
execute_process(COMMAND "${TA}" inspect "${out}/sdk/lib/linux-x86_64-v1/codec.talib"
                COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${TA}" inspect "${out}/sdk/exp/linux-x86_64-v1/core/v1.taexp"
                COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${CMAKE_COMMAND}" -E compare_files
  "${workspace}/libs/codec/readme.txt" "${out}/sdk/doc/readme.txt" COMMAND_ERROR_IS_FATAL ANY)
execute_process(COMMAND "${CMAKE_COMMAND}" -E compare_files
  "${out}/bin/linux-x86_64-v1/support.tadyn" "${out}/tools/lib/linux-x86_64-v1/support.tadyn"
  COMMAND_ERROR_IS_FATAL ANY)
if(EXISTS "${out}/sdk/lib/linux-x86_64-v1/codec.tadyn" OR EXISTS "${out}/sdk/lib/linux-x86_64-v1/support.tadyn")
  message(FATAL_ERROR "copy_artifacts included outputs outside the dependency's selected form")
endif()

file(WRITE "${workspace}/layout.cfg" [=[
build_format = 1
project = layout
profile = debug
subproject = codec
path = libs/codec
target = unwritten
kind = exe
sources = [absent.ta]
runtime_deps = ["codec::lib::core"]
target = layout
kind = steps
steps = [{ name = bundle, kind = copy_dependencies, from = { target = unwritten }, publish = lib }]
]=])
execute_process(COMMAND "${TA}" build --file layout.cfg --out layout-out layout
                WORKING_DIRECTORY "${workspace}" COMMAND_ERROR_IS_FATAL ANY)
foreach(library codec support)
  execute_process(COMMAND "${TA}" inspect "${workspace}/layout-out/debug/lib/${library}.tadyn"
                  COMMAND_ERROR_IS_FATAL ANY)
endforeach()

file(READ "${workspace}/libs/codec/build.cfg" codec_manifest)
string(REPLACE "output_name = support" "output_name = codec" collision_manifest "${codec_manifest}")
file(WRITE "${workspace}/libs/codec/build.cfg" "${collision_manifest}")
execute_process(COMMAND "${TA}" build --file layout.cfg --out collision-out layout
                WORKING_DIRECTORY "${workspace}" RESULT_VARIABLE status ERROR_VARIABLE stderr)
file(WRITE "${workspace}/libs/codec/build.cfg" "${codec_manifest}")
if(NOT status STREQUAL "1" OR NOT stderr MATCHES "artifact filename collision at codec.tadyn")
  message(FATAL_ERROR "expected duplicate dynamic basenames to be rejected, got exit ${status}, stderr [${stderr}]")
endif()
