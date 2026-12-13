# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

set(fix "${SRC}/conformance/fixtures/boot")
file(MAKE_DIRECTORY "${WORK}" "${WORK}/elsewhere")
function(run)
    execute_process(COMMAND ${ARGV} WORKING_DIRECTORY "${WORK}" COMMAND_ERROR_IS_FATAL ANY)
endfunction()
function(reject reason)
    execute_process(COMMAND "${TA}" link ${ARGN} WORKING_DIRECTORY "${WORK}"
                    RESULT_VARIABLE rc ERROR_VARIABLE err)
    if(NOT rc STREQUAL "1" OR NOT err MATCHES "${reason}")
        message(FATAL_ERROR "expected rejection /${reason}/, got ${rc}: ${err}")
    endif()
endfunction()
function(check status reason)
    execute_process(COMMAND "${WORK}/app" WORKING_DIRECTORY "${WORK}/elsewhere"
                    RESULT_VARIABLE rc ERROR_VARIABLE err)
    if(NOT rc STREQUAL "${status}" OR NOT err MATCHES "${reason}")
        message(FATAL_ERROR "expected ${status} /${reason}/, got ${rc}: ${err}")
    endif()
endfunction()
foreach(key publisher other)
    file(REMOVE "${WORK}/${key}.takey" "${WORK}/${key}.tasec")
    run("${TA}" keygen --pub "${key}.takey" --sec "${key}.tasec")
endforeach()

run("${TA}" compile "${fix}/counter.ta" -o counter.taobj --emit-exp v1=counter.taexp -O2)
set(counter --in counter.taobj --export-exp counter.taexp --id org.ta.counter --out counter.tadyn)
run("${TA}" link ${counter} --sec publisher.tasec)
set(counter_id org.ta.counter)
foreach(branch left right)
    configure_file("${fix}/branch.ta.in" "${WORK}/${branch}.ta" @ONLY)
    run("${TA}" compile "${branch}.ta" -o "${branch}.taobj" --emit-exp "v1=${branch}.taexp"
        --import-exp counter::v1=counter.taexp -O2)
    execute_process(COMMAND "${TA}" inspect "${WORK}/${branch}.taexp"
                    OUTPUT_VARIABLE contract COMMAND_ERROR_IS_FATAL ANY)
    if(NOT contract MATCHES "pub_errors=0")
        message(FATAL_ERROR "importing counter re-exported its errors in ${branch}")
    endif()
    set(${branch} --in "${branch}.taobj" --out "${branch}.tadyn" --id "org.ta.${branch}"
        --export-exp "${branch}.taexp" --root publisher.takey --sec publisher.tasec)
endforeach()
set(provider --provider-dyn dep=counter.tadyn:v1 --bind left:c=dep)
run("${TA}" link ${left} ${provider})
run("${TA}" link ${right} --provider-dyn other=counter.tadyn --bind right:c=other --dyn-policy other=publisher)
foreach(branch left right)
    execute_process(COMMAND "${TA}" inspect "${WORK}/${branch}.tadyn"
                    OUTPUT_VARIABLE dump COMMAND_ERROR_IS_FATAL ANY)
    if(NOT dump MATCHES "import_slots=2" OR NOT dump MATCHES "failure slot=" OR NOT dump MATCHES "tick slot="
       OR (branch STREQUAL "left" AND NOT dump MATCHES "dep::v1 .* exact=")
       OR (branch STREQUAL "right" AND NOT dump MATCHES "other::v1 .* publisher id=org.ta.counter"))
        message(FATAL_ERROR "unexpected dynamic imports in ${branch}: ${dump}")
    endif()
endforeach()
run("${TA}" compile --exe "${fix}/main.ta" -o main.taobj -O2
    --import-exp left::v1=left.taexp --import-exp right::v1=right.taexp)
set(app --exe --in main.taobj --out app --provider-dyn left=left.tadyn --provider-dyn right=right.tadyn
    --dyn-policy left=publisher --dyn-policy right=publisher)
reject("requires --root" ${app})
reject("missing startup provider" ${app} --root publisher.takey)
run("${TA}" link ${app} --root publisher.takey --provider-dyn dep=counter.tadyn --provider-dyn other=counter.tadyn)
check(12 "^$")

# Replace the implementation while keeping the original typed contract. The
# exact edge rejects it. Rebind only that edge, then swap implementations again.
file(READ "${fix}/counter.ta" code)
string(REPLACE "value += 1" "value += 2" code "${code}")
file(WRITE "${WORK}/alternate.ta" "${code}")
run("${TA}" compile alternate.ta -o alternate.taobj -O2)
run("${TA}" link --in alternate.taobj --export-exp counter.taexp --id org.ta.counter
    --out counter.tadyn --sec publisher.tasec)
check(125 "left.tadyn: cryptographic hash mismatch")
run("${TA}" link ${left} ${provider} --dyn-policy dep=publisher)
check(24 "^$")
run("${TA}" link ${counter} --sec publisher.tasec)
check(12 "^$")

# An error-only reference still needs a provider edge, with no function slots.
file(WRITE "${WORK}/only_error.ta" [=[
module left
import counter::v1 as c
export v1 {
    fn forward() : i32 {
        if ta::error_owner(c::exhausted) != "org.ta.counter" || ta::error_module(c::exhausted) != "counter" { return 91 }
        return 0
    }
}
]=])
run("${TA}" compile only_error.ta --import-exp counter::v1=counter.taexp -o only_error.taobj)
run("${TA}" link --in only_error.taobj --export-exp left.taexp --out left.tadyn --id org.ta.left
    --sec publisher.tasec ${provider})
check(1 "^$")
run("${TA}" link ${left} ${provider} --dyn-policy dep=publisher)
check(12 "^$")
run("${TA}" link ${counter} --sec other.tasec)
check(125 "counter.tadyn: signer")
reject("invalid dynamic provider" ${left} ${provider})
run("${TA}" link ${counter} --sec publisher.tasec)
reject("embedded export block" ${left} --provider-dyn dep=counter.tadyn:missing)
reject("duplicate dynamic provider" ${left} ${provider} --provider-dyn dep=counter.tadyn)
reject("unknown dynamic provider" ${left} ${provider} --dyn-policy missing=publisher)
check(12 "^$")
# Build the same graph with the driver and explicit root-level signing settings.
configure_file("${fix}/counter.ta" "${WORK}/counter.ta" COPYONLY)
configure_file("${fix}/main.ta" "${WORK}/main.ta" COPYONLY)
file(WRITE "${WORK}/build.cfg" [=[
build_format = 1
project = diamond
profile = demo
program = { runtime = c }
sign = { key = publisher.tasec }
trust = { roots = [publisher.takey] }
target = counter
kind = lib
sources = [counter.ta]
exports = [v1]
forms = [dynamic]
target = left
kind = lib
sources = [left.ta]
exports = [v1]
forms = [dynamic]
deps = [{name = counter, link = dynamic}]
target = right
kind = lib
sources = [right.ta]
exports = [v1]
forms = [dynamic]
deps = [{name = counter, link = dynamic}]
target = app
kind = exe
sources = [main.ta]
deps = [{name = left, link = dynamic}, {name = right, link = dynamic}]
]=])
set(counter_id counter)
foreach(branch left right)
    configure_file("${fix}/branch.ta.in" "${WORK}/${branch}.ta" @ONLY)
endforeach()
run("${TA}" build app --out built -j4)
execute_process(COMMAND "${WORK}/built/demo/bin/linux-x86_64-v1/app" RESULT_VARIABLE result)
if(NOT result STREQUAL "12")
    message(FATAL_ERROR "ta build diamond returned ${result}")
endif()
file(REMOVE "${WORK}/publisher.tasec" "${WORK}/other.tasec")
