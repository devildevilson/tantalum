// SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
// SPDX-License-Identifier: Apache-2.0

/*
 * Freestanding PIC budgeted allocator library for Stage 3 ownership conformance tests.
 * Exports the Tantalum std-ABI allocator contract:
 *   allocate(size : usize, align : usize) : variant(pointer, error)
 *   free(ptr : pointer, size : usize, align : usize) : error
 * plus diagnostic controls (set_budget, get_live_allocs, get_total_allocs, get_total_frees, reset).
 * Zero libc dependencies.
 */

#include <stddef.h>
#include <stdint.h>

#define POOL_SLOTS 64u
#define SLOT_SIZE  256u

typedef struct {
  uint8_t tag;
  uint8_t pad[7];
  union {
    void *ptr;
    uint32_t err;
  } payload;
} ta_alloc_res_t;

static _Alignas(64) uint8_t g_pool[POOL_SLOTS][SLOT_SIZE];
static uint8_t g_used[POOL_SLOTS];
static uint64_t g_budget = POOL_SLOTS;
static uint64_t g_live_allocs = 0;
static uint64_t g_total_allocs = 0;
static uint64_t g_total_frees = 0;

ta_alloc_res_t budget_allocate(uint64_t size, uint64_t align) {
  ta_alloc_res_t res;
  res.pad[0] = res.pad[1] = res.pad[2] = res.pad[3] = 0;
  res.pad[4] = res.pad[5] = res.pad[6] = 0;

  if (size == 0 || size > SLOT_SIZE || align == 0 || align > 64 || (align & (align - 1u)) != 0) {
    res.tag = 1;
    res.payload.err = 9001u;
    return res;
  }
  if (g_live_allocs >= g_budget) {
    res.tag = 1;
    res.payload.err = 9002u; /* OOM / budget exceeded */
    return res;
  }
  for (uint32_t i = 0; i < POOL_SLOTS; ++i) {
    if (!g_used[i]) {
      g_used[i] = 1;
      g_live_allocs++;
      g_total_allocs++;
      res.tag = 0;
      res.payload.ptr = (void *)&g_pool[i][0];
      return res;
    }
  }
  res.tag = 1;
  res.payload.err = 9002u;
  return res;
}

uint32_t budget_free(void *ptr, uint64_t size, uint64_t align) {
  (void)size;
  (void)align;
  if (!ptr) return 9003u;
  uintptr_t base = (uintptr_t)&g_pool[0][0];
  uintptr_t addr = (uintptr_t)ptr;
  if (addr < base) return 9003u;
  uintptr_t diff = addr - base;
  if (diff >= (uintptr_t)(POOL_SLOTS * SLOT_SIZE) || (diff % SLOT_SIZE) != 0) {
    return 9003u; /* foreign pointer */
  }
  uint32_t slot = (uint32_t)(diff / SLOT_SIZE);
  if (!g_used[slot]) {
    return 9004u; /* double free! */
  }
  g_used[slot] = 0;
  g_live_allocs--;
  g_total_frees++;
  return 0u;
}

void budget_set_budget(uint64_t limit) {
  g_budget = limit;
}

uint64_t budget_get_live_allocs(void) {
  return g_live_allocs;
}

uint64_t budget_get_total_allocs(void) {
  return g_total_allocs;
}

uint64_t budget_get_total_frees(void) {
  return g_total_frees;
}

void budget_reset(void) {
  for (uint32_t i = 0; i < POOL_SLOTS; ++i) {
    g_used[i] = 0;
  }
  g_budget = POOL_SLOTS;
  g_live_allocs = 0;
  g_total_allocs = 0;
  g_total_frees = 0;
}
