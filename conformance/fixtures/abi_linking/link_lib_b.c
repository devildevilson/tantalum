/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Stage 2B fixture: static library B (org.tantalum.libb), depends on org.tantalum.libc_sub
 *   - intentionally defines its own global `internal_helper()` returning 20
 *   - requests link-time IDs:
 *       ("ecs.component", "Velocity") -> MUST deduplicate with lib_c's ID!
 *       ("ecs.component", "Mesh")     -> unique 3rd ID in {0, 1, 2}
 *       ("ecs.component", count)      -> MUST equal 3!
 *       ("render.pass",   "Shadow")   -> independent domain, MUST equal 0!
 */

#include <stddef.h>
#include <stdint.h>

extern void *__ta_imp_sys_alloc_alloc(size_t size);
extern uint32_t __ta_imp_sys_alloc_free(void *ptr, size_t size);

extern uint32_t c_alloc_probe(uint64_t size);
extern uint64_t c_get_helper(void);

volatile uint64_t lid_velocity = UINT64_MAX;
volatile uint64_t lid_mesh     = UINT64_MAX;
volatile uint64_t lid_ecs_cnt  = UINT64_MAX;
volatile uint64_t lid_shadow   = UINT64_MAX;

/* Intentionally same symbol name as in lib_c! */
uint64_t internal_helper(void) {
    return 20;
}

uint64_t b_get_helper(void) {
    return internal_helper();
}

uint64_t b_get_c_helper(void) {
    return c_get_helper();
}

uint32_t b_alloc_probe(uint64_t size) {
    uint8_t *p = (uint8_t *)__ta_imp_sys_alloc_alloc((size_t)size);
    if (!p) return 1;
    if (size > 0) p[0] = 0x33u;
    return __ta_imp_sys_alloc_free(p, (size_t)size);
}

uint32_t b_call_c_alloc(uint64_t size) {
    return c_alloc_probe(size);
}

uint64_t b_id_velocity(void) { return lid_velocity; }
uint64_t b_id_mesh(void)     { return lid_mesh; }
uint64_t b_ecs_count(void)   { return lid_ecs_cnt; }
uint64_t b_id_shadow(void)   { return lid_shadow; }
