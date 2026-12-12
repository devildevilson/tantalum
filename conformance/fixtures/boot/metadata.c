/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 */
/* Stand in for the linker, using the normal TAIM/TAER encoders. */
#include "ta_runtime/format.h"
#include <stdio.h>
#include <string.h>

static void emit(const char *name, const uint8_t *p, size_t n) {
    printf("static const uint8_t %s[] = {", name);
    for (size_t i = 0; i < n; ++i) printf("%u,", p[i]);
    puts("};");
}

int main(int argc, char **argv) {
    if (argc != 2 || strlen(argv[1]) != TA_HASH_SIZE * 2) return 1;
    uint8_t raw[TA_WIRE_PUBKEY_FILE_SIZE], pk[TA_PUBKEY_SIZE];
    if (fread(raw, 1, sizeof(raw), stdin) != sizeof(raw) ||
        ta_decode_pubkey_file(raw, sizeof(raw), pk) != TA_OK) return 1;
    emit("publisher", pk, sizeof(pk));
    ta_import_sym_spec_t syms[] = {{0, "forward", 0}, {0, "forward", 1}};
    ta_import_lib_spec_t libs[2] = {0};
    for (size_t i = 0; i < 2; ++i) {
        libs[i].alias = i ? "right" : "left";
        libs[i].block = "v1";
        libs[i].required_lib_id = i ? "org.ta.right" : "org.ta.left";
        libs[i].policy_kind = TA_POLICY_PUBLISHER_ONLY;
        libs[i].syms = &syms[i];
        libs[i].sym_count = 1;
        for (size_t j = 0; j < TA_HASH_SIZE; ++j)
            if (sscanf(argv[1] + j * 2, "%2hhx", &libs[i].expected_api_hash[j]) != 1) return 1;
    }
    ta_buf_t buf = {0};
    if (ta_build_imports(libs, 2, &buf) != TA_OK) return 1;
    emit("imports", buf.data, buf.len);
    ta_buf_free(&buf);
    ta_error_key_spec_t err = {TA_ERR_IMPORTED_API, 0, "oops", 0, NULL};
    if (ta_build_errors(&err, 1, &buf) != TA_OK) return 1;
    emit("errors", buf.data, buf.len);
    ta_buf_free(&buf);
    return 0;
}
