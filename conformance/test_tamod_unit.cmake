# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

# A module's HIR (.tamod) used in new processes, and the code of one link unit.
#
# Each module is prepared once. Its clients compile against the .tamod alone: neither the module's
# source nor its object is given. The module's code for an image is compiled from the same .tamod
# for the clients linked there (`--for`): only what they leave undefined, with no export block,
# and with the one storage of each static. The same file also gives the binary providers (.talib
# and .tadyn) of its block v1.
#
# Counter (see test_tamod_select.cmake): local 123, split 112, nested 123. A provider whose counter
# steps by 2 has the same contract: with policy publisher an unchanged client goes to 246 (nested)
# and 214 (split); with exact the image is refused before entry.
#
# REPR selects the representation of every .tamod (A or B); the results are the same.
#
# demo/store: a template uses the module's static directly. Two clients compiled apart reach one
# storage (1 + 11 + 21 + 22 = 55); bound to a provider, the provider keeps its own
# (1 + 10 + 20 + 2 = 33).

set(fix "${SRC}/conformance/fixtures/tamod")
if(NOT REPR)
    set(REPR B)
endif()
file(REMOVE_RECURSE "${WORK}")
file(MAKE_DIRECTORY "${WORK}/module" "${WORK}/client")
function(run)
    execute_process(COMMAND ${ARGV} WORKING_DIRECTORY "${WORK}/client" OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
endfunction()
function(expect_run app expected label)
    execute_process(COMMAND "${WORK}/client/${app}" WORKING_DIRECTORY "${WORK}/client" RESULT_VARIABLE rc
                    ERROR_VARIABLE err)
    if(NOT rc STREQUAL "${expected}")
        message(FATAL_ERROR "${label}: expected ${expected}, got ${rc}: ${err}")
    endif()
endfunction()
function(expect_refused app pattern label)
    execute_process(COMMAND "${WORK}/client/${app}" WORKING_DIRECTORY "${WORK}/client" RESULT_VARIABLE rc
                    ERROR_VARIABLE err)
    if(NOT rc STREQUAL "125" OR NOT err MATCHES "${pattern}")
        message(FATAL_ERROR "${label}: expected refusal /${pattern}/, got ${rc}: ${err}")
    endif()
endfunction()
function(compile_fails pattern)
    execute_process(COMMAND "${TA}" compile ${ARGN} WORKING_DIRECTORY "${WORK}/client"
                    RESULT_VARIABLE rc OUTPUT_QUIET ERROR_VARIABLE err)
    if(rc STREQUAL "0" OR NOT err MATCHES "${pattern}")
        message(FATAL_ERROR "expected a compile error /${pattern}/, got ${rc}: ${err}")
    endif()
endfunction()
# The module's global symbols an object defines: "T name" for code, "B name" for data.
function(defined file out)
    execute_process(COMMAND "${NM}" --defined-only -g "${WORK}/client/${file}" OUTPUT_VARIABLE dump
                    COMMAND_ERROR_IS_FATAL ANY)
    string(REGEX MATCHALL "[A-Za-z] __ta_[^\n]*" found "${dump}")
    set(${out} "${found}" PARENT_SCOPE)
endfunction()
function(expect_defined file expected label)
    defined("${file}" found)
    if(NOT found STREQUAL "${expected}")
        message(FATAL_ERROR "${label}: ${file} should define [${expected}], defines [${found}]")
    endif()
endfunction()
function(exports file count label)
    execute_process(COMMAND "${TA}" inspect "${WORK}/client/${file}" OUTPUT_VARIABLE dump COMMAND_ERROR_IS_FATAL ANY)
    if(NOT dump MATCHES "exports=${count} " AND NOT dump MATCHES "Exports \\(${count}\\):")
        message(FATAL_ERROR "${label}: expected exports=${count} in ${file}:\n${dump}")
    endif()
endfunction()

# Preparing the modules: their HIR, their contract, nothing else reaches the clients.
file(READ "${fix}/counter.ta" code)
string(REPLACE "fn template_def(T : type) : i32 { return abc() }" "fn template_def(T : type) : i32 { return v1::def() }"
       via "${code}")
string(REPLACE "return v1::def()" "return bridge()" bridge "${via}")
string(REPLACE "namespace ops {" "fn bridge() : i32 { return v1::def() }\nnamespace ops {" bridge "${bridge}")
string(REPLACE "counter += 1" "counter += 2" step2 "${code}")
if(via STREQUAL code OR step2 STREQUAL code)
    message(FATAL_ERROR "counter.ta no longer has the template body or the step this test changes")
endif()
file(WRITE "${WORK}/module/counter.ta" "${code}")
file(WRITE "${WORK}/module/bridge.ta" "${bridge}")
file(WRITE "${WORK}/module/via.ta" "${via}")
file(WRITE "${WORK}/module/step2.ta" "${step2}")
configure_file("${fix}/store.ta" "${WORK}/module/store.ta" COPYONLY)
foreach(m counter via bridge step2 store)
    execute_process(COMMAND "${TA}" compile "${m}.ta" -o "${m}.taobj" --emit-mod "${WORK}/client/${m}.tamod"
                            --mod-repr "${REPR}" --emit-exp "v1=${WORK}/client/${m}.taexp"
                    WORKING_DIRECTORY "${WORK}/module" OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
endforeach()
foreach(m via bridge step2)
    file(SHA256 "${WORK}/client/${m}.taexp" h)
    file(SHA256 "${WORK}/client/counter.taexp" c)
    if(NOT h STREQUAL c)
        message(FATAL_ERROR "${m}.ta must keep the contract of counter.ta")
    endif()
endforeach()
if(DYNAMIC)
    run("${TA}" keygen --pub local.takey --sec local.tasec)
endif()

# Neither a compile-time call nor a call in a dead function requires a runtime provider.
run("${TA}" compile "${fix}/square.ta" --emit-exp v1=square.taexp --emit-mod square.tamod --mod-repr "${REPR}" -o square.taobj)
file(WRITE "${WORK}/client/constant.ta" [=[
import demo/square::v1 as s
const fn nine() : i32 { return s::sq(3) }
fn main(args : view(view(u8))) : variant(i32, error) { return nine() }
]=])
file(WRITE "${WORK}/client/unused.ta" [=[
module demo/unused
import demo/counter::v1 as c
fn reachable() : i32 { return 7 }
fn unused() : i32 { return c::def() }
]=])
file(WRITE "${WORK}/client/dead.ta" [=[
import demo/unused as u
fn main(args : view(view(u8))) : variant(i32, error) { return u::reachable() }
]=])
run("${TA}" compile unused.ta --import-exp demo/counter::v1=counter.taexp --emit-mod unused.tamod
    --mod-repr "${REPR}" -o unused.taobj)

foreach(opt -O0 -O2)
    run("${TA}" compile --exe constant.ta ${opt} --import-mod demo/square=square.tamod
        --import-exp demo/square::v1=square.taexp -o constant.taobj)
    run("${TA}" link --exe --in constant.taobj --out constant)
    expect_run(constant 9 "compile-time only ${opt}")
    run("${TA}" compile --exe dead.ta ${opt} --import-mod demo/unused=unused.tamod -o dead.taobj)
    run("${TA}" compile unused.tamod ${opt} --for dead.taobj --import-exp demo/counter::v1=counter.taexp -o dead_unit.taobj)
    run("${TA}" link --exe --in dead.taobj --in dead_unit.taobj --out dead)
    expect_run(dead 7 "removed import ${opt}")
    compile_fails("expected exec_api_hash .*got" unused.tamod --for dead.taobj
        --import-exp demo/counter::v1=store.taexp -o bad.taobj)

    # The providers come from the .tamod too, without preparing the module again.
    foreach(m counter step2 store)
        run("${TA}" compile "${m}.tamod" ${opt} -o "${m}.provider.taobj" --emit-exp "v1=${m}.check.taexp")
        file(SHA256 "${WORK}/client/${m}.check.taexp" a)
        file(SHA256 "${WORK}/client/${m}.taexp" b)
        if(NOT a STREQUAL b)
            message(FATAL_ERROR "the module compiled from ${m}.tamod has another contract")
        endif()
    endforeach()
    run("${TA}" lib-pack --in counter.provider.taobj --out counter.talib --id org.demo.counter)
    run("${TA}" lib-pack --in store.provider.taobj --out store.talib --id org.demo.store)
    if(DYNAMIC)
        foreach(m counter step2)
            run("${TA}" link --in "${m}.provider.taobj" --export-exp counter.taexp --id demo/counter
                --out "${m}.v.tadyn" --sec local.tasec)
        endforeach()
        run("${TA}" link --in store.provider.taobj --export-exp store.taexp --id demo/store --out store.tadyn
            --sec local.tasec)
    endif()

    # mode|module|expected|expected after the update|definitions of the unit
    foreach(entry
            "local|counter|123||T __ta_m_demo/counter__abc,T __ta_m_demo/counter__e_v1__def"
            "split|counter|112|214|T __ta_m_demo/counter__abc"
            "nested|via|123|246|"
            "bridge|bridge|123|246|T __ta_m_demo/counter__bridge")
        string(REPLACE "|" ";" row "${entry}")
        list(GET row 0 mode)
        list(GET row 1 m)
        list(GET row 2 expected)
        list(GET row 3 updated)
        list(GET row 4 unit)
        string(REPLACE "," ";" unit "${unit}")
        set(label "${mode} ${opt}")
        set(contract)
        if(NOT mode STREQUAL "local")
            set(contract --import-exp demo/counter::v1=counter.taexp)
        endif()
        run("${TA}" compile --exe "${fix}/main.ta" ${opt} --import-mod "demo/counter=${m}.tamod" ${contract}
            -o main.taobj)
        run("${TA}" compile "${m}.tamod" ${opt} --for main.taobj ${contract} -o unit.taobj)
        set(unit_bind)
        if(mode STREQUAL "bridge")
            set(unit_bind --bind demo/counter:demo/counter::v1=dep)
            compile_fails("expected exec_api_hash .*got" bridge.tamod --for main.taobj
                --import-exp demo/counter::v1=store.taexp -o bad.taobj)
        endif()
        expect_defined(unit.taobj "${unit}" "${label}")
        exports(unit.taobj 0 "${label}")
        if(mode STREQUAL "local")
            run("${TA}" link --exe --in main.taobj --in unit.taobj --out app)
            expect_run(app ${expected} "${label}")
            # Two clients compiled apart, one unit for both.
            run("${TA}" compile "${fix}/helper.ta" ${opt} --import-mod "demo/counter=${m}.tamod" -o helper.taobj)
            run("${TA}" compile --exe "${fix}/two_clients.ta" ${opt} --import-mod "demo/counter=${m}.tamod"
                --import-mod "demo/helper=${fix}/helper.ta" -o main.taobj)
            run("${TA}" compile "${m}.tamod" ${opt} --for main.taobj --for helper.taobj -o unit.taobj)
            run("${TA}" link --exe --in main.taobj --in helper.taobj --in unit.taobj --out app)
            expect_run(app 123 "two clients ${label}")
            continue()
        endif()
        # A static provider next to the same module's code in one image: each keeps its own.
        run("${TA}" link --exe --in main.taobj --in unit.taobj --in-lib counter.talib
            --provider-exp dep=counter.taexp:org.demo.counter:v1 --bind main:provider=dep ${unit_bind} --out app)
        expect_run(app ${expected} "${label} static")
        if(DYNAMIC)
            configure_file("${WORK}/client/counter.v.tadyn" "${WORK}/client/counter.tadyn" COPYONLY)
            foreach(policy publisher exact)
                run("${TA}" link --exe --in main.taobj --in unit.taobj --provider-dyn dep=counter.tadyn
                    --root local.takey --bind main:provider=dep ${unit_bind} --dyn-policy dep=${policy} --out "app_${policy}")
                expect_run("app_${policy}" ${expected} "${label} ${policy}")
            endforeach()
            # The update: the same contract, another implementation.
            configure_file("${WORK}/client/step2.v.tadyn" "${WORK}/client/counter.tadyn" COPYONLY)
            expect_run(app_publisher ${updated} "${label} publisher after the update")
            expect_refused(app_exact "cryptographic hash mismatch" "${label} exact after the update")
        endif()
    endforeach()

    # The module's static from template instances of two clients compiled apart.
    run("${TA}" compile "${fix}/store_user.ta" ${opt} --import-mod demo/store=store.tamod -o user.taobj
        --emit-mod user.tamod --mod-repr "${REPR}" --emit-exp v1=user.taexp)
    run("${TA}" compile --exe "${fix}/store_main.ta" ${opt} --import-mod demo/store=store.tamod
        --import-mod demo/user=user.tamod -o main.taobj)
    run("${TA}" compile store.tamod ${opt} --for main.taobj --for user.taobj -o unit.taobj)
    expect_defined(unit.taobj "T __ta_m_demo/store__e_v1__next;B __ta_stat_demo/store__hits"
                   "store ${opt}")
    run("${TA}" link --exe --in main.taobj --in user.taobj --in unit.taobj --out app)
    expect_run(app 55 "store ${opt}")
    run("${TA}" compile --exe "${fix}/store_main.ta" ${opt} --import-mod demo/store=store.tamod
        --import-mod demo/user=user.tamod --import-exp demo/store::v1=store.taexp -o main.taobj)
    run("${TA}" compile store.tamod ${opt} --for main.taobj --for user.taobj -o unit.taobj)
    expect_defined(unit.taobj "B __ta_stat_demo/store__hits" "store bound ${opt}")
    run("${TA}" link --exe --in main.taobj --in user.taobj --in unit.taobj --in-lib store.talib
        --provider-exp dep=store.taexp:org.demo.store:v1 --bind main:s=dep --out app)
    expect_run(app 33 "store static provider ${opt}")
    if(DYNAMIC)
        run("${TA}" link --exe --in main.taobj --in user.taobj --in unit.taobj --provider-dyn dep=store.tadyn
            --root local.takey --bind main:s=dep --out app)
        expect_run(app 33 "store dynamic provider ${opt}")
        # demo/user as a library: its export block is its own, demo/store's code adds nothing to it.
        run("${TA}" compile store.tamod ${opt} --for user.taobj -o user_unit.taobj)
        run("${TA}" link --in user.taobj --in user_unit.taobj --export-exp user.taexp --id demo/user --out user.tadyn
            --sec local.tasec)
        exports(user.tadyn 1 "demo/user library ${opt}")
    endif()
endforeach()

# Refusals: another configuration, a file that is not a module's HIR.
compile_fails("module HIR 'counter.tamod' cannot be used here: prepared with another value of ta::build.debug"
    --exe "${fix}/main.ta" --import-mod demo/counter=counter.tamod --define debug=true -o x.taobj)
compile_fails("counter.tamod:module HIR of 'demo/counter' cannot be used here: prepared for target linux-x86_64-v1, not other-target"
    counter.tamod --target other-target -o x.taobj)
configure_file("${fix}/counter.ta" "${WORK}/client/fake.tamod" COPYONLY)
compile_fails("invalid module HIR 'fake.tamod': not a .tamod file"
    --exe "${fix}/main.ta" --import-mod demo/counter=fake.tamod -o x.taobj)

file(REMOVE "${WORK}/client/local.tasec")
