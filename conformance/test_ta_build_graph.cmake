# SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
# SPDX-License-Identifier: Apache-2.0

foreach(jobs 1 2)
  set(out "${WORK}/jobs-${jobs}")
  execute_process(COMMAND "${TA}" build --file "${PROJECT}/build.tavl" --out "${out}" -j "${jobs}"
                  COMMAND_ERROR_IS_FATAL ANY)
  set(profile "${out}/release")
  set(bin "${profile}/bin/linux-x86_64-v1")
  set(lib "${profile}/lib/linux-x86_64-v1")
  set(exp "${profile}/exp/linux-x86_64-v1")
  execute_process(COMMAND "${bin}/app" COMMAND_ERROR_IS_FATAL ANY)
  execute_process(COMMAND "${TA}" run "${lib}/service.tadyn" v1 entry 7
                  OUTPUT_VARIABLE result COMMAND_ERROR_IS_FATAL ANY)
  if(NOT result STREQUAL "15\n")
    message(FATAL_ERROR "expected service result 15, got [${result}]")
  endif()
  foreach(target numbers codec)
    execute_process(COMMAND "${TA}" inspect "${lib}/${target}.talib" COMMAND_ERROR_IS_FATAL ANY)
    execute_process(COMMAND "${TA}" inspect "${exp}/${target}/v1.taexp" COMMAND_ERROR_IS_FATAL ANY)
  endforeach()
  file(SHA256 "${bin}/app" app_hash_${jobs})
  file(SHA256 "${lib}/service.tadyn" service_hash_${jobs})
endforeach()
if(NOT app_hash_1 STREQUAL app_hash_2 OR NOT service_hash_1 STREQUAL service_hash_2)
  message(FATAL_ERROR "parallel and serial links produced different artifacts")
endif()

file(MAKE_DIRECTORY "${WORK}/cycle")
file(COPY "${PROJECT}/codec.ta" DESTINATION "${WORK}/cycle")
file(WRITE "${WORK}/cycle/build.tavl" [=[
project = cycle
build_format = 1
profiles = { debug = {} }
targets = {
  a = { kind = lib, sources = ["codec.ta"], exports = [v1], deps = [b] }
  b = { kind = lib, sources = ["codec.ta"], exports = [v1], deps = [a] }
}
]=])
execute_process(COMMAND "${TA}" build -j 2 WORKING_DIRECTORY "${WORK}/cycle"
                RESULT_VARIABLE status ERROR_VARIABLE diagnostic)
if(NOT status STREQUAL "1" OR NOT diagnostic MATCHES "dependency cycle")
  message(FATAL_ERROR "expected dependency cycle rejection, got exit ${status}, stderr [${diagnostic}]")
endif()
