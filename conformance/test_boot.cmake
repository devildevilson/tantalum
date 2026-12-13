# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

set(fix "${SRC}/conformance/fixtures/boot")
file(MAKE_DIRECTORY "${WORK}" "${WORK}/elsewhere")
function(run)
    execute_process(COMMAND ${ARGV} WORKING_DIRECTORY "${WORK}" COMMAND_ERROR_IS_FATAL ANY)
endfunction()
function(check name arg status trace reason)
    execute_process(COMMAND "${WORK}/${name}" abc "${arg}" WORKING_DIRECTORY "${WORK}/elsewhere"
        RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE err)
    if(NOT "${rc}" STREQUAL "${status}" OR NOT "${out}" STREQUAL "${trace}" OR
       NOT "${err}" MATCHES "${reason}")
        message(FATAL_ERROR "${name} ${arg}: got ${rc}, [${out}], [${err}], expected ${status}, [${trace}], /${reason}/")
    endif()
endfunction()
foreach(key publisher other)
    file(REMOVE "${WORK}/${key}.takey" "${WORK}/${key}.tasec")
    run("${TA}" keygen --pub "${key}.takey" --sec "${key}.tasec")
endforeach()
run("${CC}" -O2 -shared -fPIC -nostdlib -fno-stack-protector -fno-asynchronous-unwind-tables
    -Wl,-z,norelro,--hash-style=sysv,--build-id=none "${fix}/library.c" -o library.so)
set(pack "${TA}" pack --in library.so --embed-export --export-name v1 --abi std)
run(${pack} --id org.ta.counter --out counter.tadyn --fn tick --external-export counter.taexp
    --init counter_init --fini counter_fini --sec publisher.tasec)
file(SHA256 "${WORK}/counter.taexp" hash)
set(branch ${pack} --fn forward --pub-error oops --error-slot own:0:oops:0)
run(${branch} --id org.ta.left --out left.tadyn --external-export left.taexp
    --init left_init --fini left_fini --import "dep:v1:${hash}:0:tick:0" --sec publisher.tasec)
function(right init fini key)
    run(${branch} --id org.ta.right --out right.tadyn --init "${init}" --fini "${fini}"
        --import "other:v1:${hash}:0:tick:0" --sec "${key}.tasec" ${ARGN})
endfunction()
right(right_init right_fini publisher)
file(SHA256 "${WORK}/left.taexp" api)
execute_process(COMMAND "${META}" "${api}" INPUT_FILE "${WORK}/publisher.takey"
    OUTPUT_FILE "${WORK}/metadata.h" COMMAND_ERROR_IS_FATAL ANY)
set(link "${CC}" -static -no-pie -O2 -Wl,--gc-sections "-I${SRC}/include"
    "-I${SRC}/runtime/include" "-I${SRC}/runtime/boot" "-I${WORK}" "${fix}/program.c")
run(${link} "${BOOT}" -o app)
find_program(READELF readelf REQUIRED)
execute_process(COMMAND "${READELF}" -W -l "${WORK}/app" OUTPUT_VARIABLE elf COMMAND_ERROR_IS_FATAL ANY)
if(elf MATCHES "INTERP|DYNAMIC")
    message(FATAL_ERROR "C bootstrap must be static")
endif()
check(app 0 0 CLR12rlc "^$")
check(app 7 7 CLR12rlc "^$")
check(app s 16 CLR12rlc "error: local \\(app\\)")
check(app e 16 CLR12rlc "error: oops \\(org.ta.left\\)")
check(app r 1 CLR12rlc "invalid or reserved")
check(app w "Segmentation fault" CLR12 "^$")

if(COMPILER)
    file(WRITE "${WORK}/main.ta" [=[
import left::v1 as left
import right::v1 as right
import kit::v1 as k
fn main(args : view(view(u8))) : variant(i32, error) {
    if args.len != 3 || args[1].len != 3 || args[1][2] != 99 { return 3 }
    if ta::error_module(k::unavailable) != "kit_source" { return 4 }
    if ta::error_owner(k::unavailable) != "kit" { return 5 }
    if ta::error_str(k::unavailable) != "unavailable" { return 6 }
    left::forward()
    right::forward()
    return 42
}
]=])
    file(WRITE "${WORK}/kit.ta" "module kit_source\nexport v1 { error unavailable }\n")
    run("${TA}" compile kit.ta -o kit.taobj --emit-exp v1=kit.taexp)
    run("${TA}" lib-pack --in kit.taobj --out kit.talib --id kit --sec publisher.tasec)
    run("${TA}" compile --exe main.ta -o main.taobj --import-exp kit::v1=kit.taexp
        --import-exp left::v1=left.taexp --import-exp right::v1=left.taexp)
    run("${TA}" link --exe --in main.taobj --in-lib kit.talib --provider-exp kit=kit.taexp:kit:v1 --bind main:k=kit --out real --root publisher.takey --boot-archive "${BOOT}"
        --provider-dyn left=left.tadyn --provider-dyn right=right.tadyn
        --provider-dyn dep=counter.tadyn --provider-dyn other=counter.tadyn)
    check(real 0 42 CLR12rlc "^$")
endif()

right(fail_init right_fini publisher)
check(app 0 125 "CL!lc" "right.tadyn: library init.*81")
right(right_init fail_fini publisher)
check(app 0 1 "CLR12?lc" "fini.*82")
check(app 7 7 "CLR12?lc" "fini.*82")
right(right_init right_fini other)
check(app 0 125 "" "right.tadyn: signer")
right(right_init right_fini publisher --role builder)
check(app 0 125 "" "right.tadyn:")
right(right_init right_fini publisher --cpu-features unknown-feature)
check(app 0 125 "" "right.tadyn: unsupported target")
file(REMOVE "${WORK}/right.tadyn")
check(app 0 125 "" "right.tadyn: I/O")
# Leave the runnable examples intact after a successful test.
right(right_init right_fini publisher)
file(REMOVE "${WORK}/publisher.tasec" "${WORK}/other.tasec")
