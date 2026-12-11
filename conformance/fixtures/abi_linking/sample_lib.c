/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 *
 * Freestanding PIC native library fixture for Stage 1 end-to-end verification:
 *   - zero libc / DT_INIT / DT_FINI / IFUNC dependencies
 *   - page-isolated .ta.import_slots and .ta.error_slots (sealed RELRO by loader)
 *   - per-instance static state (g_counter, g_initialized)
 *   - uses host-provided allocator exclusively through .ta.import_slots
 *   - returns interned 32-bit error IDs from .ta.error_slots
 */

#include <stddef.h>
#include <stdint.h>

typedef void *(*ta_alloc_fn_t)(size_t size);
typedef uint32_t (*ta_free_fn_t)(void *ptr, size_t size);

/* Page-isolated RELRO slot tables filled by ta_lib_read and sealed PROT_READ */
__attribute__((section(".ta.import_slots"), aligned(4096), used))
static uint64_t g_import_slots[512] = {0};

__attribute__((section(".ta.error_slots"), aligned(4096), used))
static uint32_t g_error_slots[1024] = {0};

/* Per-instance mutable static state */
static uint64_t g_counter = 0;
static uint32_t g_initialized = 0;

__attribute__((visibility("default")))
uint32_t sample_init(void) {
    if (g_initialized != 0) {
        return g_error_slots[1];
    }
    g_initialized = 1;
    g_counter = 100;
    return 0;
}

__attribute__((visibility("default")))
uint32_t sample_fini(void) {
    if (!g_initialized) return 1u;
    g_initialized = 0;
    return 0;
}

__attribute__((visibility("default")))
uint32_t sample_failing_init(void) {
    return 81u;
}

/* A second artifact uses slot zero to bind the counter of a shared dependency. */
__attribute__((visibility("default")))
uint64_t sample_tick_with_dependency(void) {
    uint64_t (*dep_tick)(void) = (uint64_t (*)(void))(uintptr_t)g_import_slots[0];
    return (++g_counter) * 1000u + dep_tick();
}

__attribute__((visibility("default")))
uint64_t sample_inc_and_get(void) {
    g_counter += 1;
    return g_counter;
}

__attribute__((visibility("default")))
uint32_t sample_alloc_and_sum(uint64_t size, uint64_t *out_sum) {
    if (!g_initialized || !out_sum) {
        return g_error_slots[1];
    }

    ta_alloc_fn_t alloc_fn = (ta_alloc_fn_t)(uintptr_t)g_import_slots[0];
    ta_free_fn_t  free_fn  = (ta_free_fn_t)(uintptr_t)g_import_slots[1];

    uint8_t *buf = (uint8_t *)alloc_fn((size_t)size);
    if (!buf) {
        return g_error_slots[0]; /* pub sample::oom */
    }

    uint64_t sum = 0;
    for (uint64_t i = 0; i < size; ++i) {
        buf[i] = (uint8_t)(i & 0xFFu);
        sum += buf[i];
    }

    uint32_t ferr = free_fn(buf, (size_t)size);
    if (ferr != 0) {
        return ferr;
    }

    *out_sum = sum;
    return 0;
}

__attribute__((visibility("default")))
uint32_t sample_trigger_internal_err(void) {
    return g_error_slots[1]; /* internal::bad_state */
}
