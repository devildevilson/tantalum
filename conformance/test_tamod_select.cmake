# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

# Choosing between a function body of an imported module and its binary contract.
#
# Module demo/counter has a binary block v1 with `def` and a namespace ops with a template.
# Both share one counter. The client calls def, the template, then def again and returns the
# three values as digits. In "local" every call runs the module's own code (123). In "split"
# v1 comes from a .tadyn while the template still calls the module's helper `abc` (112). In
# "nested" the template calls `v1::def()`, which must use the same contract as the direct call
# (123). The second module version differs from the first only in the template body, so both
# have the same contract and the same .tadyn serves both.
#
# Runs without the C bootstrap: the contracts, the import requirements of each object and the
# local programs. With DYNAMIC also the programs bound to the .tadyn.

set(fix "${SRC}/conformance/fixtures/tamod")
file(REMOVE_RECURSE "${WORK}")
file(MAKE_DIRECTORY "${WORK}")
function(run)
    execute_process(COMMAND ${ARGV} WORKING_DIRECTORY "${WORK}" OUTPUT_QUIET COMMAND_ERROR_IS_FATAL ANY)
endfunction()
function(inspect file out)
    execute_process(COMMAND "${TA}" inspect "${WORK}/${file}" OUTPUT_VARIABLE dump COMMAND_ERROR_IS_FATAL ANY)
    set(${out} "${dump}" PARENT_SCOPE)
endfunction()
# The number of import requirements of `file` for `def` of demo/counter::v1.
function(expect_def_imports file count label)
    inspect("${file}" dump)
    string(REGEX MATCHALL "::v1 def fn=0 " found "${dump}")
    list(LENGTH found n)
    if(NOT n EQUAL count OR NOT dump MATCHES "imports=${count} ")
        message(FATAL_ERROR "${label}: expected ${count} import(s) of def in ${file}, got:\n${dump}")
    endif()
endfunction()
function(expect_report file pattern label)
    file(READ "${WORK}/${file}" report)
    if(NOT report MATCHES "${pattern}")
        message(FATAL_ERROR "${label}: no line /${pattern}/ in the selection report:\n${report}")
    endif()
endfunction()
function(compile_fails pattern)
    execute_process(COMMAND "${TA}" compile ${ARGN} WORKING_DIRECTORY "${WORK}"
                    RESULT_VARIABLE rc OUTPUT_QUIET ERROR_VARIABLE err)
    if(rc STREQUAL "0" OR NOT err MATCHES "${pattern}")
        message(FATAL_ERROR "expected a compile error /${pattern}/, got ${rc}: ${err}")
    endif()
endfunction()
function(expect_run expected label)
    execute_process(COMMAND "${WORK}/app" WORKING_DIRECTORY "${WORK}" RESULT_VARIABLE rc)
    if(NOT rc STREQUAL "${expected}")
        message(FATAL_ERROR "${label}: expected ${expected}, got ${rc}")
    endif()
endfunction()

configure_file("${fix}/counter.ta" "${WORK}/counter.ta" COPYONLY)
configure_file("${fix}/helper.ta" "${WORK}/helper.ta" COPYONLY)
file(READ "${fix}/counter.ta" code)
set(local_call "fn template_def(T : type) : i32 { return abc() }")
string(REPLACE "${local_call}" "fn template_def(T : type) : i32 { return v1::def() }" via "${code}")
if(via STREQUAL code)
    message(FATAL_ERROR "the template of counter.ta no longer reads: ${local_call}")
endif()
file(WRITE "${WORK}/via.ta" "${via}")
if(DYNAMIC)
    run("${TA}" keygen --pub local.takey --sec local.tasec)
endif()

# client|expected local|split|nested
set(clients
    "main|123|112|123"
    "reversed|123|112|123"
    "two_clients|123|112|123"
    "template_only|12|12|12")

foreach(opt -O0 -O2)
    foreach(src counter via)
        run("${TA}" compile "${src}.ta" ${opt} -o "${src}.taobj" --emit-exp "v1=${src}.taexp")
    endforeach()
    file(SHA256 "${WORK}/counter.taexp" counter_hash)
    file(SHA256 "${WORK}/via.taexp" via_hash)
    inspect(counter.taexp contract)
    if(NOT counter_hash STREQUAL via_hash OR NOT contract MATCHES "fns=1 " OR NOT contract MATCHES "\\[0\\] def "
       OR contract MATCHES "template_def|abc")
        message(FATAL_ERROR "the contract must be exactly v1::def in both versions (${opt}):\n${contract}")
    endif()
    if(DYNAMIC)
        run("${TA}" link --in counter.taobj --export-exp counter.taexp --id demo/counter --out counter.tadyn
            --sec local.tasec)
    endif()

    foreach(mode local split nested)
        if(mode STREQUAL "nested")
            set(src via)
        else()
            set(src counter)
        endif()
        set(contract)
        if(NOT mode STREQUAL "local")
            set(contract --import-exp demo/counter::v1=counter.taexp)
        endif()
        set(module --import-mod "demo/counter=${src}.ta" ${contract})
        run("${TA}" compile helper.ta ${opt} -o helper.taobj ${module})
        # The template reaches the binary block only in "nested"; there helper never imports
        # v1 itself, so its requirement carries the canonical alias of the block.
        if(mode STREQUAL "nested")
            expect_def_imports(helper.taobj 1 "helper ${mode} ${opt}")
        else()
            expect_def_imports(helper.taobj 0 "helper ${mode} ${opt}")
        endif()

        foreach(entry IN LISTS clients)
            string(REPLACE "|" ";" row "${entry}")
            list(GET row 0 client)
            if(mode STREQUAL "local")
                list(GET row 1 expected)
            elseif(mode STREQUAL "split")
                list(GET row 2 expected)
            else()
                list(GET row 3 expected)
            endif()
            set(label "${client} ${mode} ${opt}")
            set(extra)
            set(inputs --in main.taobj --in "${src}.taobj")
            if(client STREQUAL "two_clients")
                set(extra --import-mod demo/helper=helper.ta)
                list(APPEND inputs --in helper.taobj)
            endif()
            run("${TA}" compile --exe "${fix}/${client}.ta" ${opt} -o main.taobj ${module} ${extra}
                --emit-selection main.sel)
            # The report names the code each call runs, before optimization.
            if(client STREQUAL "main")
                if(mode STREQUAL "local")
                    expect_report(main.sel "main.ta:8:8 main -> demo/counter::v1::def \\[export v1\\] object demo/counter"
                                  "${label}")
                else()
                    expect_report(main.sel "main.ta:8:8 main -> demo/counter::v1::def \\[export v1\\] taex demo/counter::v1 fn=def#0 alias=provider"
                                  "${label}")
                endif()
                if(mode STREQUAL "nested")
                    expect_report(main.sel "via.ta:[0-9]+:[0-9]+ demo/counter::ops::template_def[^\n]* -> demo/counter::v1::def \\[export v1\\] taex"
                                  "${label}")
                elseif(mode STREQUAL "split")
                    expect_report(main.sel "counter.ta:[0-9]+:[0-9]+ demo/counter::ops::template_def[^\n]* -> demo/counter::abc object demo/counter"
                                  "${label}")
                endif()
            endif()

            # One requirement serves every call of def: direct, through another alias or from
            # inside the template.
            set(alias provider)
            if(client STREQUAL "reversed")
                set(alias p)
            elseif(client STREQUAL "template_only")
                set(alias demo/counter::v1)
            endif()
            set(binds "main:${alias}=dep")
            if(client STREQUAL "two_clients" AND mode STREQUAL "nested")
                list(APPEND binds "demo/helper:demo/counter::v1=dep")
            endif()
            if(mode STREQUAL "local" OR (client STREQUAL "template_only" AND mode STREQUAL "split"))
                expect_def_imports(main.taobj 0 "${label}")
                set(binds)
            else()
                expect_def_imports(main.taobj 1 "${label}")
            endif()

            if(NOT binds)
                run("${TA}" link --exe ${inputs} --out app)
            elseif(DYNAMIC)
                set(provider --provider-dyn dep=counter.tadyn:v1 --root local.takey)
                foreach(bind IN LISTS binds)
                    list(APPEND provider --bind "${bind}")
                endforeach()
                run("${TA}" link --exe ${inputs} ${provider} --out app)
            else()
                continue()
            endif()
            expect_run(${expected} "${label}")
        endforeach()
    endforeach()
endforeach()

# A template that uses its module's own import: `io` inside demo/greet is std/io whether the client
# does not import std/io, imports it as `other` or uses `io` for an unrelated module.
set(stdlib "${SRC}/stdlib")
run("${TA}" compile "${stdlib}/std/io/io.ta" -o io.taobj --emit-exp v1=io.taexp)
run("${TA}" compile "${fix}/greet.ta" -I "${stdlib}" -o greet.taobj)
run("${TA}" compile "${fix}/fake.ta" -o fake.taobj)
if(DYNAMIC)
    run("${TA}" link --in io.taobj --export-exp io.taexp --id std/io --out io.tadyn --sec local.tasec)
endif()
set(sources --import-mod "demo/greet=${fix}/greet.ta" --import-mod "demo/fake=${fix}/fake.ta")
foreach(entry "io_none|2|std/io::v1" "io_other|12|other" "io_shadow|101|std/io::v1")
    string(REPLACE "|" ";" row "${entry}")
    list(GET row 0 client)
    list(GET row 1 expected)
    list(GET row 2 alias)
    run("${TA}" compile --exe "${fix}/${client}.ta" -I "${stdlib}" ${sources} -o main.taobj --emit-selection main.sel)
    expect_report(main.sel "greet.ta:10:37 demo/greet::t::fd_of[^\n]* -> std/io::v1::stderr \\[export v1\\] object std/io"
                  "${client} from source")
    run("${TA}" link --exe --in main.taobj --in greet.taobj --in io.taobj --in fake.taobj --out app)
    expect_run(${expected} "${client} from source")
    # Only the contract of std/io: the template calls it through the client's own requirement.
    run("${TA}" compile --exe "${fix}/${client}.ta" -I "${stdlib}" ${sources} -o main.taobj
        --import-exp std/io::v1=io.taexp --emit-selection main.sel)
    expect_report(main.sel "greet.ta:10:37 demo/greet::t::fd_of[^\n]* -> std/io::v1::stderr \\[export v1\\] taex std/io::v1 fn=stderr#[0-9]+ alias=${alias} "
                  "${client} through the contract")
    if(DYNAMIC)
        # demo/greet's own object is built against the same contract.
        run("${TA}" compile "${fix}/greet.ta" -I "${stdlib}" --import-exp std/io::v1=io.taexp -o greet_bin.taobj)
        run("${TA}" link --exe --in main.taobj --in greet_bin.taobj --in fake.taobj --provider-dyn dep=io.tadyn
            --bind "main:${alias}=dep" --bind demo/greet:io=dep --root local.takey --out app)
        expect_run(${expected} "${client} through the contract")
    endif()
endforeach()

# Two aliases of one block and a template of its module name one type.
run("${TA}" compile "${fix}/shapes.ta" -o shapes.taobj --emit-exp v1=shapes.taexp)
run("${TA}" compile --exe "${fix}/shapes_client.ta" --import-mod "demo/shapes=${fix}/shapes.ta" -o main.taobj)
run("${TA}" link --exe --in main.taobj --in shapes.taobj --out app)
expect_run(57 "shapes from source")
run("${TA}" compile --exe "${fix}/shapes_client.ta" --import-mod "demo/shapes=${fix}/shapes.ta"
    --import-exp demo/shapes::v1=shapes.taexp -o main.taobj --emit-import-map main.map)
# A method of a class of the block is `Class.method` of the contract.
inspect(main.taobj dump)
if(NOT dump MATCHES "imports=3 " OR NOT dump MATCHES "a::v1 point.diff fn=")
    message(FATAL_ERROR "shapes: make, sum and point.diff go through the contract:\n${dump}")
endif()
file(READ "${WORK}/main.map" map)
if(NOT map STREQUAL "a\tdemo/shapes\tv1\n")
    message(FATAL_ERROR "shapes: one bound block under the first alias expected, got: ${map}")
endif()
if(DYNAMIC)
    run("${TA}" link --in shapes.taobj --export-exp shapes.taexp --id demo/shapes --out shapes.tadyn --sec local.tasec)
    run("${TA}" link --exe --in main.taobj --in shapes.taobj --provider-dyn dep=shapes.tadyn --bind main:a=dep
        --root local.takey --out app)
    expect_run(57 "shapes through the contract")
endif()

# A pure function computes a constant from the module's body at compile time, while its call at
# run time goes to the bound library: here one whose implementation differs under the same contract.
run("${TA}" compile "${fix}/square.ta" -o square.taobj --emit-exp v1=square.taexp)
file(READ "${fix}/square.ta" code)
string(REPLACE "return x * x }" "return x * x + 100 }" code "${code}")
file(WRITE "${WORK}/square_alt.ta" "${code}")
run("${TA}" compile square_alt.ta -o square_alt.taobj --emit-exp v1=square_alt.taexp)
file(SHA256 "${WORK}/square.taexp" square_hash)
file(SHA256 "${WORK}/square_alt.taexp" square_alt_hash)
if(NOT square_hash STREQUAL square_alt_hash)
    message(FATAL_ERROR "the two implementations of demo/square must share their contract")
endif()
if(DYNAMIC)
    run("${TA}" link --in square_alt.taobj --export-exp square.taexp --id demo/square --out square.tadyn
        --sec local.tasec)
endif()
foreach(opt -O0 -O2)
    run("${TA}" compile --exe "${fix}/square_client.ta" ${opt} --import-mod "demo/square=${fix}/square.ta" -o main.taobj)
    run("${TA}" link --exe --in main.taobj --in square.taobj --out app)
    expect_run(13 "square from source ${opt}")
    run("${TA}" compile --exe "${fix}/square_client.ta" ${opt} --import-mod "demo/square=${fix}/square.ta"
        --import-exp demo/square::v1=square.taexp -o main.taobj --emit-selection main.sel)
    expect_report(main.sel "square_client.ta:10:21 main -> nine const" "square ${opt}")
    expect_report(main.sel "square_client.ta:12:19 main -> demo/square::v1::sq \\[export v1\\] taex" "square ${opt}")
    if(DYNAMIC)
        run("${TA}" link --exe --in main.taobj --in square.taobj --provider-dyn dep=square.tadyn --bind main:s=dep
            --root local.takey --out app)
        expect_run(113 "square through the replaced library ${opt}")
    endif()
endforeach()

# Two blocks of one module, only v1 bound: v2 stays the module's own code.
run("${TA}" compile "${fix}/blocks.ta" -o blocks.taobj --emit-exp v1=blocks.taexp)
run("${TA}" compile --exe "${fix}/blocks_client.ta" --import-mod "demo/blocks=${fix}/blocks.ta" -o main.taobj)
run("${TA}" link --exe --in main.taobj --in blocks.taobj --out app)
expect_run(123 "blocks from source")
run("${TA}" compile --exe "${fix}/blocks_client.ta" --import-mod "demo/blocks=${fix}/blocks.ta"
    --import-exp demo/blocks::v1=blocks.taexp -o main.taobj)
inspect(main.taobj dump)
if(NOT dump MATCHES "imports=1 " OR NOT dump MATCHES "one::v1 first fn=0 ")
    message(FATAL_ERROR "blocks: only v1::first goes through the contract:\n${dump}")
endif()
if(DYNAMIC)
    run("${TA}" link --in blocks.taobj --export-exp blocks.taexp --id demo/blocks --out blocks.tadyn --sec local.tasec)
    run("${TA}" link --exe --in main.taobj --in blocks.taobj --provider-dyn dep=blocks.tadyn --bind main:one=dep
        --root local.takey --out app)
    expect_run(112 "blocks with v1 bound")
endif()

# A module of two files from a search root, its implementation in `impl v1` of the second file.
set(multi "${fix}/multi/demo/multi")
run("${TA}" compile "${multi}/a.ta" "${multi}/b.ta" -o multi.taobj --emit-exp v1=multi.taexp)
run("${TA}" compile --exe "${fix}/multi_client.ta" -I "${fix}/multi" -o main.taobj)
run("${TA}" link --exe --in main.taobj --in multi.taobj --out app)
expect_run(78 "multi from source")
run("${TA}" compile --exe "${fix}/multi_client.ta" -I "${fix}/multi" --import-exp demo/multi::v1=multi.taexp
    -o main.taobj --emit-selection main.sel)
inspect(main.taobj dump)
if(NOT dump MATCHES "imports=1 " OR NOT dump MATCHES "m::v1 get fn=0 ")
    message(FATAL_ERROR "multi: one requirement for v1::get expected:\n${dump}")
endif()
expect_report(main.sel "a.ta:12:35 demo/multi::extra::via[^\n]* -> demo/multi::v1::get \\[export v1\\] taex demo/multi::v1 fn=get#0 alias=m "
              "multi through the contract")

# Rejections. A contract that differs from the module's declarations names both hashes, even
# though the module's code could serve the call.
string(REPLACE "fn def() : i32 { return abc() }" "fn def() : i64 { return i64(abc()) }" wide "${via}")
file(WRITE "${WORK}/wide.ta" "${wide}")
run("${TA}" compile wide.ta -o wide.taobj --emit-exp v1=wide.taexp)
run("${TA}" compile counter.ta -o counter.taobj --emit-exp v1=counter.taexp)
compile_fails("contract 'demo/counter::v1' does not match the module: expected exec_api_hash [0-9a-f]+, got [0-9a-f]+"
    --exe "${fix}/main.ta" --import-mod demo/counter=counter.ta --import-exp demo/counter::v1=wide.taexp -o x.taobj)
compile_fails("two contracts given for 'demo/counter::v1'"
    --exe "${fix}/main.ta" --import-mod demo/counter=counter.ta --import-exp demo/counter::v1=counter.taexp
    --import-exp demo/counter::v1=counter.taexp -o x.taobj)
file(WRITE "${WORK}/template_block.ta" "module demo/counter\nexport v1 {\n  fn def() : i32 { return 1 }\n  fn tdef(T : type) : i32 { return 2 }\n}\nnamespace ops {\n  fn template_def(T : type) : i32 { return 3 }\n}\n")
compile_fails("binds a block that holds template fn tdef"
    --exe "${fix}/main.ta" --import-mod demo/counter=template_block.ta --import-exp demo/counter::v1=counter.taexp
    -o x.taobj)
file(WRITE "${WORK}/typo.ta" "import demo/counter::v9 as x\nfn main(args : view(view(u8))) : variant(i32, error) { return 0 }\n")
compile_fails("module 'demo/counter' has no export block or namespace 'v9'"
    --exe typo.ta --import-mod demo/counter=counter.ta -o x.taobj)
# Without the module, the contract gives v1 and nothing else.
compile_fails("cannot resolve logical import 'demo/counter::ops'"
    --exe "${fix}/main.ta" --import-exp demo/counter::v1=counter.taexp -o x.taobj)
# A contract lying in a search root binds nothing when the module is given explicitly.
file(MAKE_DIRECTORY "${WORK}/neighbour/demo/counter")
configure_file("${WORK}/counter.taexp" "${WORK}/neighbour/demo/counter/v1.taexp" COPYONLY)
run("${TA}" compile --exe "${fix}/main.ta" -I neighbour --import-mod demo/counter=counter.ta -o main.taobj)
expect_def_imports(main.taobj 0 "neighbour contract")
run("${TA}" link --exe --in main.taobj --in counter.taobj --out app)
expect_run(123 "neighbour contract")

# With discovery enabled, finding the namespace first must not hide the other block.
configure_file("${WORK}/counter.ta" "${WORK}/neighbour/demo/counter/counter.ta" COPYONLY)
foreach(client main reversed)
    run("${TA}" compile --exe "${fix}/${client}.ta" -I neighbour -o main.taobj)
    expect_def_imports(main.taobj 1 "discovery order ${client}")
endforeach()

file(REMOVE "${WORK}/local.tasec")
