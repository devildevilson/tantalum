/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */
#include "loader_internal.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct ta_context_s {
    ta_error_registry_t *errors;
    uint32_t count;
    bool active;
    ta_lib_handle_t *handles[];
};

static ta_status_t providers_for(const ta_context_t *ctx, const ta_context_edge_t *edges,
                                 uint32_t count, ta_lib_read_opts_t *opts) {
    if (!count) return TA_OK;
    if (!edges) return TA_ERR_INVALID_ARG;
    ta_import_provider_t *providers = calloc(count, sizeof(*providers));
    if (!providers) return TA_ERR_OUT_OF_MEMORY;
    for (uint32_t i = 0; i < count; ++i) {
        const ta_context_edge_t *e = &edges[i];
        if (e->provider >= ctx->count) {
            free(providers);
            return TA_ERR_UNRESOLVED_IMPORT;
        }
        ta_status_t st = ta_import_provider_from_handle(ctx->handles[e->provider], e->alias,
                                                        e->block, &providers[i]);
        if (st != TA_OK) {
            free(providers);
            return st;
        }
    }
    opts->providers = providers;
    opts->provider_count = count;
    return TA_OK;
}

static ta_status_t seed_errors(ta_error_registry_t *reg, const ta_program_image_t *p) {
    if (p->static_error_count && !p->static_errors) return TA_ERR_INVALID_ARG;
    for (uint32_t i = 0; i < p->static_error_count; ++i) {
        const ta_static_error_t *e = &p->static_errors[i];
        if (!e->owner || !e->path) return TA_ERR_INVALID_ARG;
        uint32_t id;
        const char *module = e->module ? e->module : e->owner;
        ta_status_t st = ta_error_intern_origin(reg, e->key, e->owner, strlen(e->owner),
                                               module, strlen(module), e->path, strlen(e->path), &id);
        if (st != TA_OK) return st;
        if (id != i + 1) return TA_ERR_INVALID_INDEX;
    }
    return TA_OK;
}

ta_status_t ta_context_prepare(const char *directory, const ta_context_image_t *images,
                               uint32_t count, const ta_program_image_t *p,
                               const ta_elf_verify_opts_t *verify, ta_context_t **out,
                               uint32_t *failed_image) {
    if (!out) return TA_ERR_INVALID_ARG;
    *out = NULL;
    if (failed_image) *failed_image = count;
    if (!directory || !*directory || (count && !images)) return TA_ERR_INVALID_ARG;
    ta_context_t *ctx = calloc(1, sizeof(*ctx) + (size_t)count * sizeof(*ctx->handles));
    if (!ctx) return TA_ERR_OUT_OF_MEMORY;
    ctx->errors = ta_error_registry_create();
    if (!ctx->errors) { free(ctx); return TA_ERR_OUT_OF_MEMORY; }
    ta_status_t st = p ? seed_errors(ctx->errors, p) : TA_OK;
    if (st != TA_OK) goto fail;

    for (uint32_t i = 0; i < count; ++i) {
        const ta_context_image_t *im = &images[i];
        if (failed_image) *failed_image = i;
        if (!im->path || !*im->path || *im->path == '/' || !im->library_id || !*im->library_id) {
            st = TA_ERR_INVALID_ARG; goto fail;
        }
        for (uint32_t j = 0; j < i; ++j) {
            if (!strcmp(images[j].library_id, im->library_id) || !strcmp(images[j].path, im->path)) {
                st = TA_ERR_INVALID_ARG; goto fail;
            }
        }
        size_t len = strlen(directory) + 1 + strlen(im->path) + 1;
        char *path = malloc(len);
        if (!path) { st = TA_ERR_OUT_OF_MEMORY; goto fail; }
        snprintf(path, len, "%s/%s", directory, im->path);
        ta_lib_read_opts_t opts = {.verify_opts = verify, .error_registry = ctx->errors};
        st = providers_for(ctx, im->edges, im->edge_count, &opts);
        if (st == TA_OK) st = ta_lib_prepare_file(path, &opts, &ctx->handles[i]);
        free((void *)opts.providers);
        free(path);
        if (st != TA_OK) goto fail;
        ++ctx->count;
        st = ta_lib_check_image(ctx->handles[i], im);
        if (st != TA_OK) goto fail;
    }

    if (failed_image) *failed_image = count;
    if (p) {
        ta_lib_read_opts_t opts = {.error_registry = ctx->errors};
        st = providers_for(ctx, p->edges, p->edge_count, &opts);
        if (st == TA_OK) st = ta_image_bind_self(p, &opts);
        free((void *)opts.providers);
        if (st != TA_OK) goto fail;
    }
    *out = ctx;
    return TA_OK;
fail:
    ta_context_close(ctx);
    return st;
}

ta_status_t ta_context_activate(ta_context_t **ctx, uint32_t *failed_image, uint32_t *init_error) {
    if (!ctx || !*ctx) return TA_ERR_INVALID_ARG;
    ta_context_t *c = *ctx;
    if (c->active) return TA_ERR_INVALID_STATE;
    if (init_error) *init_error = 0;
    for (uint32_t i = 0; i < c->count; ++i) {
        ta_status_t st = ta_lib_activate(c->handles[i], init_error);
        if (st != TA_OK) {
            if (failed_image) *failed_image = i;
            *ctx = NULL;
            ta_context_close(c);
            return st;
        }
    }
    c->active = true;
    return TA_OK;
}

void *ta_context_get_fn(const ta_context_t *ctx, uint32_t image, const char *block, uint32_t fn) {
    if (!ctx || !ctx->active || image >= ctx->count) return NULL;
    return ta_lib_get_fn(ctx->handles[image], block, fn);
}

ta_error_registry_t *ta_context_errors(ta_context_t *ctx) {
    return ctx ? ctx->errors : NULL;
}

uint32_t ta_context_close(ta_context_t *ctx) {
    if (!ctx) return 0;
    uint32_t first_error = 0;
    while (ctx->count) {
        uint32_t err = 0;
        ta_lib_close(ctx->handles[--ctx->count], &err);
        if (!first_error) first_error = err;
    }
    ta_error_registry_destroy(ctx->errors);
    free(ctx);
    return first_error;
}
