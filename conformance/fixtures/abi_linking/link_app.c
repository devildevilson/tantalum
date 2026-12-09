/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Stage 2B fixture: host/app module providing two distinct static allocator
 * implementations (default 64 KiB vs sandbox 2 KiB) and using default_alloc
 * for itself while redirecting lib_b + its sub-dependency lib_c to sandbox_alloc.
 */

#include <stddef.h>
#include <stdint.h>

extern void *__ta_imp_sys_alloc_alloc(size_t size);
extern uint32_t __ta_imp_sys_alloc_free(void *ptr, size_t size);

/* Freestanding static arenas (no libc needed) */
static uint8_t  g_default_arena[65536];
static size_t   g_default_used = 0;
static uint64_t g_default_calls = 0;

static uint8_t  g_sandbox_arena[2048];
static size_t   g_sandbox_used = 0;
static uint64_t g_sandbox_calls = 0;

void *default_alloc_alloc(size_t size) {
    g_default_calls++;
    if (size > sizeof(g_default_arena) || g_default_used > sizeof(g_default_arena) - size) {
        return NULL;
    }
    void *p = &g_default_arena[g_default_used];
    g_default_used += size;
    return p;
}

uint32_t default_alloc_free(void *ptr, size_t size) {
    (void)ptr;
    if (g_default_used >= size) g_default_used -= size;
    return 0;
}

void *sandbox_alloc_alloc(size_t size) {
    g_sandbox_calls++;
    if (size > sizeof(g_sandbox_arena) || g_sandbox_used > sizeof(g_sandbox_arena) - size) {
        return NULL;
    }
    void *p = &g_sandbox_arena[g_sandbox_used];
    g_sandbox_used += size;
    return p;
}

uint32_t sandbox_alloc_free(void *ptr, size_t size) {
    (void)ptr;
    if (g_sandbox_used >= size) g_sandbox_used -= size;
    return 0;
}

uint32_t app_alloc_probe(uint64_t size) {
    uint8_t *p = (uint8_t *)__ta_imp_sys_alloc_alloc((size_t)size);
    if (!p) return 1;
    if (size > 0) p[0] = 0x11u;
    return __ta_imp_sys_alloc_free(p, (size_t)size);
}

uint64_t app_default_calls(void) { return g_default_calls; }
uint64_t app_sandbox_calls(void) { return g_sandbox_calls; }
