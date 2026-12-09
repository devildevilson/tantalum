/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Stage 2B fixture: static sub-dependency library C (org.tantalum.libc_sub)
 *   - intentionally defines global `internal_helper()` (same name as in lib_b!)
 *     to verify .talib seals internal symbols without global namespace collisions
 *   - uses bound service import `sys_alloc` (__ta_imp_sys_alloc_alloc/free)
 *   - requests link-time IDs in domain "ecs.component" for "Transform" & "Velocity"
 */

#include <stddef.h>
#include <stdint.h>

extern void *__ta_imp_sys_alloc_alloc(size_t size);
extern uint32_t __ta_imp_sys_alloc_free(void *ptr, size_t size);

/* Sentinel non-zero initializers keep cells in .data (SHT_PROGBITS);
   volatile prevents compile-time constant folding so patched values are read. */
volatile uint64_t lid_transform = UINT64_MAX;
volatile uint64_t lid_velocity  = UINT64_MAX;

/* Intentionally non-static: must be localized by `ta lib-pack` when sealing .talib */
uint64_t internal_helper(void) {
    return 30;
}

uint64_t c_get_helper(void) {
    return internal_helper();
}

uint32_t c_alloc_probe(uint64_t size) {
    uint8_t *p = (uint8_t *)__ta_imp_sys_alloc_alloc((size_t)size);
    if (!p) {
        return 1; /* OOM */
    }
    if (size > 0) {
        p[0] = 0x5Au;
        p[size - 1] = 0xA5u;
    }
    return __ta_imp_sys_alloc_free(p, (size_t)size);
}

uint64_t c_id_transform(void) { return lid_transform; }
uint64_t c_id_velocity(void)  { return lid_velocity; }
