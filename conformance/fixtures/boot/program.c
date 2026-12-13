/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: Apache-2.0
 */
#include "boot.h"
#include "metadata.h"
#include <string.h>

static const ta_context_edge_t left[] = {{"dep", "v1", 0}};
static const ta_context_edge_t right[] = {{"other", "v1", 0}};
static const ta_context_edge_t edges[] = {{"left", "v1", 1}, {"right", "v1", 2}};
static const ta_context_image_t images[] = {
    {"counter.tadyn", "org.ta.counter", NULL, NULL, 0},
    {"left.tadyn", "org.ta.left", NULL, left, 1},
    {"right.tadyn", "org.ta.right", NULL, right, 1},
};
static const ta_static_error_t seed[] = {{"app local", "app", "local", "app"}};
_Alignas(4096) uint64_t slots[512];
_Alignas(4096) static uint32_t ids[1024];
_Alignas(4096) static uint64_t hooks[512];

const ta_boot_plan_t __ta_boot_plan = {
    .images = images, .image_count = 3,
    .roots = &publisher, .root_count = 1,
    .program = {
        .edges = edges, .edge_count = 2,
        .imports = imports, .imports_size = sizeof(imports),
        .errors = errors, .errors_size = sizeof(errors),
        .import_slots = slots, .import_bytes = sizeof(slots),
        .error_slots = ids, .error_bytes = sizeof(ids),
        .hooks = hooks, .hook_bytes = sizeof(hooks),
        .static_errors = seed, .static_error_count = 1
    }
};

uint32_t __ta_exe_entry_v0(const ta_arg_view_t *args, uint64_t argc, uint32_t *payload) {
    *payload = 99;
    if (argc != 3 || args[1].len != 3 || memcmp(args[1].ptr, "abc", 3) ||
        args[2].len != 1 || ids[0] != 2 || !hooks[0] || !hooks[1] || !hooks[2]) return 0;
    ((void (*)(void))slots[0])();
    ((void (*)(void))slots[1])();
    switch (args[2].ptr[0]) {
    case 'e': *payload = ids[0]; return 1;
    case 's': *payload = 1; return 1;
    case 'r': *payload = 16; return 0;
    case 'w': *(volatile uint64_t *)slots = 0; break;
    default: *payload = args[2].ptr[0] - '0'; break;
    }
    return 0;
}
