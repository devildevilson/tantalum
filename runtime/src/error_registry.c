/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#include "ta_runtime/error_registry.h"
#include "ta_runtime/crypto.h"

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct ta_error_registry_s {
    pthread_mutex_t mu;
    char          **keys;   /* index (id - 1) -> heap-owned NUL-terminated canonical key */
    char          **paths;  /* index (id - 1) -> technical path (e.g. "abc::def::err1") */
    char          **owners; /* index (id - 1) -> technical owner library/module ID */
    uint32_t        count;
    uint32_t        cap;
};

ta_error_registry_t *ta_error_registry_create(void) {
    ta_error_registry_t *reg = calloc(1, sizeof(*reg));
    if (!reg) return NULL;
    if (pthread_mutex_init(&reg->mu, NULL) != 0) {
        free(reg);
        return NULL;
    }
    return reg;
}

void ta_error_registry_destroy(ta_error_registry_t *reg) {
    if (!reg) return;
    pthread_mutex_lock(&reg->mu);
    for (uint32_t i = 0; i < reg->count; ++i) {
        free(reg->keys[i]);
        free(reg->paths[i]);
        free(reg->owners[i]);
    }
    free(reg->keys);
    free(reg->paths);
    free(reg->owners);
    reg->keys = NULL;
    reg->paths = NULL;
    reg->owners = NULL;
    reg->count = 0;
    reg->cap = 0;
    pthread_mutex_unlock(&reg->mu);
    pthread_mutex_destroy(&reg->mu);
    free(reg);
}

static char *dup_slice(const char *s, size_t n) {
    char *p = malloc(n + 1u);
    if (!p) return NULL;
    if (n > 0 && s) memcpy(p, s, n);
    p[n] = '\0';
    return p;
}

ta_status_t ta_error_intern_with_meta(ta_error_registry_t *reg,
                                      const char *canonical_key,
                                      const char *owner, size_t owner_len,
                                      const char *path, size_t path_len,
                                      uint32_t *out_error_id) {
    if (!reg || !canonical_key || !canonical_key[0] || !out_error_id) {
        return TA_ERR_INVALID_ARG;
    }

    pthread_mutex_lock(&reg->mu);
    for (uint32_t i = 0; i < reg->count; ++i) {
        if (strcmp(reg->keys[i], canonical_key) == 0) {
            *out_error_id = i + 1u;
            pthread_mutex_unlock(&reg->mu);
            return TA_OK;
        }
    }

    if (reg->count == UINT32_MAX - 1u) {
        pthread_mutex_unlock(&reg->mu);
        return TA_ERR_OUT_OF_MEMORY;
    }

    if (reg->count == reg->cap) {
        uint32_t ncap = reg->cap ? reg->cap * 2u : 32u;
        char **nkeys   = realloc(reg->keys,   (size_t)ncap * sizeof(char *));
        char **npaths  = realloc(reg->paths,  (size_t)ncap * sizeof(char *));
        char **nowners = realloc(reg->owners, (size_t)ncap * sizeof(char *));
        if (!nkeys || !npaths || !nowners) {
            if (nkeys)   reg->keys = nkeys;
            if (npaths)  reg->paths = npaths;
            if (nowners) reg->owners = nowners;
            pthread_mutex_unlock(&reg->mu);
            return TA_ERR_OUT_OF_MEMORY;
        }
        reg->keys = nkeys;
        reg->paths = npaths;
        reg->owners = nowners;
        reg->cap = ncap;
    }

    size_t klen = strlen(canonical_key);
    char *kcopy = dup_slice(canonical_key, klen);
    char *pcopy = dup_slice(path, path_len);
    char *ocopy = dup_slice(owner, owner_len);
    if (!kcopy || !pcopy || !ocopy) {
        free(kcopy);
        free(pcopy);
        free(ocopy);
        pthread_mutex_unlock(&reg->mu);
        return TA_ERR_OUT_OF_MEMORY;
    }
    uint32_t idx = reg->count++;
    reg->keys[idx]   = kcopy;
    reg->paths[idx]  = pcopy;
    reg->owners[idx] = ocopy;
    *out_error_id = idx + 1u;

    pthread_mutex_unlock(&reg->mu);
    return TA_OK;
}

ta_status_t ta_error_intern(ta_error_registry_t *reg,
                            const char *canonical_key,
                            uint32_t *out_error_id) {
    if (!canonical_key) return TA_ERR_INVALID_ARG;
    /* Fallback path extraction from canonical key ("pub:blk:hex:path" or "int:hex:path") */
    const char *p = canonical_key;
    int colons = (strncmp(canonical_key, "pub:", 4) == 0) ? 3 :
                 (strncmp(canonical_key, "int:", 4) == 0) ? 2 : 0;
    while (colons > 0 && *p) {
        if (*p == ':') --colons;
        ++p;
    }
    return ta_error_intern_with_meta(reg, canonical_key, "", 0, p, strlen(p), out_error_id);
}

const char *ta_error_lookup(ta_error_registry_t *reg, uint32_t error_id) {
    if (!reg || error_id == 0) {
        return NULL;
    }
    pthread_mutex_lock(&reg->mu);
    const char *res = (error_id <= reg->count) ? reg->keys[error_id - 1u] : NULL;
    pthread_mutex_unlock(&reg->mu);
    return res;
}

const char *ta_error_lookup_path(ta_error_registry_t *reg, uint32_t error_id) {
    if (!reg || error_id == 0) return NULL;
    pthread_mutex_lock(&reg->mu);
    const char *res = (error_id <= reg->count) ? reg->paths[error_id - 1u] : NULL;
    pthread_mutex_unlock(&reg->mu);
    return res;
}

const char *ta_error_lookup_owner(ta_error_registry_t *reg, uint32_t error_id) {
    if (!reg || error_id == 0) return NULL;
    pthread_mutex_lock(&reg->mu);
    const char *res = (error_id <= reg->count) ? reg->owners[error_id - 1u] : NULL;
    pthread_mutex_unlock(&reg->mu);
    return res;
}

ta_status_t ta_error_format_public_key(const char *block_name, size_t block_len,
                                       const uint8_t api_hash[TA_HASH_SIZE],
                                       const char *path, size_t path_len,
                                       char *out_buf, size_t out_cap) {
    if (!block_name || !api_hash || !path || !out_buf) {
        return TA_ERR_INVALID_ARG;
    }
    char hex[TA_HASH_SIZE * 2 + 1];
    ta_hex_encode(api_hash, TA_HASH_SIZE, hex);
    int n = snprintf(out_buf, out_cap, "pub:%.*s:%s:%.*s",
                     (int)block_len, block_name, hex, (int)path_len, path);
    if (n < 0 || (size_t)n >= out_cap) {
        return TA_ERR_TRUNCATED;
    }
    return TA_OK;
}

ta_status_t ta_error_format_internal_key(const uint8_t payload_hash[TA_HASH_SIZE],
                                         const char *path, size_t path_len,
                                         char *out_buf, size_t out_cap) {
    if (!payload_hash || !path || !out_buf) {
        return TA_ERR_INVALID_ARG;
    }
    char hex[TA_HASH_SIZE * 2 + 1];
    ta_hex_encode(payload_hash, TA_HASH_SIZE, hex);
    int n = snprintf(out_buf, out_cap, "int:%s:%.*s",
                     hex, (int)path_len, path);
    if (n < 0 || (size_t)n >= out_cap) {
        return TA_ERR_TRUNCATED;
    }
    return TA_OK;
}
