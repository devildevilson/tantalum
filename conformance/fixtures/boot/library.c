/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 */
#include <stdint.h>

__attribute__((section(".ta.import_slots"), aligned(4096), used))
static volatile uintptr_t slots[512];
__attribute__((section(".ta.error_slots"), aligned(4096), used))
static volatile uint32_t errors[1024];

static void mark(char c) {
    long result;
    __asm__ volatile("syscall" : "=a"(result) : "a"(1L), "D"(1L), "S"(&c), "d"(1L)
                     : "rcx", "r11", "memory");
}

static char counter;
uint32_t counter_init(void) { mark('C'); counter = '0'; return 0; }
uint32_t left_init(void) { mark('L'); return 0; }
uint32_t right_init(void) { mark('R'); return 0; }
uint32_t fail_init(void) { mark('!'); return 81; }
uint32_t counter_fini(void) { mark('c'); return 0; }
uint32_t left_fini(void) { mark('l'); return 0; }
uint32_t right_fini(void) { mark('r'); return 0; }
uint32_t fail_fini(void) { mark('?'); return 82; }
void tick(void) { mark(++counter); }
void forward(void) { ((void (*)(void))slots[0])(); }
