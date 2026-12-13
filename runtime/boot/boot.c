/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */
#include "boot.h"

#include <limits.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static ta_status_t prepare(const ta_boot_plan_t *plan, ta_context_t **ctx, uint32_t *failed) {
    char path[PATH_MAX + 1];
    ssize_t n = readlink("/proc/self/exe", path, sizeof(path));
    if (n <= 0 || (size_t)n >= sizeof(path)) return TA_ERR_IO;
    path[n] = 0;
    char *slash = strrchr(path, '/');
    if (!slash) return TA_ERR_IO;
    slash[slash == path ? 1 : 0] = 0;

    if (!plan->root_count || !plan->roots) return TA_ERR_TRUST_UNAUTHORIZED;
    struct timespec now;
    if (clock_gettime(CLOCK_REALTIME, &now) != 0 || now.tv_sec <= 0) return TA_ERR_IO;
    ta_trust_store_t *store = ta_trust_store_create();
    if (!store) return TA_ERR_OUT_OF_MEMORY;
    ta_status_t st = TA_OK;
    for (size_t i = 0; i < plan->root_count && st == TA_OK; ++i)
        st = ta_trust_store_add_root(store, plan->roots[i]);
    if (st == TA_OK && plan->document_count)
        st = ta_trust_store_add_docs(store, plan->documents, plan->document_sizes,
                                     plan->document_count, now.tv_sec, NULL);
    if (st == TA_OK) {
        ta_elf_verify_opts_t verify = {.trust_store = store, .required_role = TA_SIG_ROLE_PUBLISHER,
                                      .now_unix = now.tv_sec};
        st = ta_context_prepare(path, plan->images, plan->image_count, &plan->program,
                                &verify, ctx, failed);
    }
    ta_trust_store_destroy(store);
    return st;
}

static int program_status(ta_context_t *ctx, uint32_t tag, uint32_t value) {
    if (tag) {
        ta_error_registry_t *reg = ta_context_errors(ctx);
        const char *path = ta_error_lookup_path(reg, value);
        const char *owner = ta_error_lookup_module(reg, value);
        fprintf(stderr, "error: %s (%s)\n", path ? path : "unknown", owner ? owner : "unknown");
        return TA_EXE_ERROR_STATUS;
    }
    if (value > 255 || value == TA_EXE_ERROR_STATUS) {
        fputs("error: invalid or reserved exit status\n", stderr);
        return 1;
    }
    return (int)value;
}

int main(int argc, char **argv) {
    const ta_boot_plan_t *plan = &__ta_boot_plan;
    ta_arg_view_t *args = calloc(argc ? (size_t)argc : 1, sizeof(*args));
    if (!args) {
        fputs("error: cannot prepare program arguments\n", stderr);
        return 125;
    }
    for (int i = 0; i < argc; ++i)
        args[i] = (ta_arg_view_t){(const uint8_t *)argv[i], strlen(argv[i])};

    ta_context_t *ctx = NULL;
    uint32_t failed = plan->image_count, init_error = 0;
    ta_status_t st = prepare(plan, &ctx, &failed);
    if (st == TA_OK) st = ta_context_activate(&ctx, &failed, &init_error);
    if (st != TA_OK) {
        const char *name = failed < plan->image_count ? plan->images[failed].path : "program";
        signal(SIGPIPE, SIG_IGN);
        fprintf(stderr, "startup: %s: %s", name, ta_status_str(st));
        if (init_error) fprintf(stderr, " (%u)", init_error);
        fputc('\n', stderr);
        free(args);
        return 125;
    }

    uint32_t payload = 0;
    uint32_t tag = __ta_exe_entry_v0(args, (uint64_t)argc, &payload);
    free(args);
    void (*previous)(int) = signal(SIGPIPE, SIG_IGN);
    int result = program_status(ctx, tag, payload);
    if (previous != SIG_ERR) signal(SIGPIPE, previous);
    uint32_t fini_error = ta_context_close(ctx);
    if (fini_error) {
        signal(SIGPIPE, SIG_IGN);
        fprintf(stderr, "error: library fini() returned error (%u)\n", fini_error);
        if (!result) result = 1;
    }
    return result;
}
