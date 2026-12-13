/*
 * SPDX-FileCopyrightText: 2026 Tantalum Project Contributors
 * SPDX-License-Identifier: MPL-2.0
 */

#include "ta_runtime/error_registry.h"
#include "ta_runtime/crypto.h"

#include <pthread.h>
#include <sodium.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct ta_error_registry_s {
    pthread_mutex_t mu;
    uint64_t        hash_seed;  /* per-registry random seed against collision DoS */
    char          **keys;       /* index (id - 1) -> heap-owned NUL-terminated canonical key */
    char          **paths;      /* index (id - 1) -> technical path (e.g. "abc::def::err1") */
    char          **modules;
    char          **owners;     /* index (id - 1) -> technical owner library/module ID */
    uint32_t       *buckets;    /* open-addressing hash table storing error_id (0 = empty) */
    uint32_t        bucket_cap; /* always power of 2 (or 0 before first insert) */
    uint32_t        count;
    uint32_t        cap;
};

static uint64_t fnv1a_str(uint64_t seed, const char *s) {
    uint64_t h = 14695981039346656037ULL ^ seed;
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        h ^= (uint64_t)(*p);
        h *= 1099511628211ULL;
    }
    return h;
}

static int registry_rehash(ta_error_registry_t *reg, uint32_t new_bcap) {
    uint32_t *nb = calloc(new_bcap, sizeof(uint32_t));
    if (!nb) return 0;
    uint32_t mask = new_bcap - 1u;
    for (uint32_t i = 0; i < reg->count; ++i) {
        uint32_t slot = (uint32_t)(fnv1a_str(reg->hash_seed, reg->keys[i]) & (uint64_t)mask);
        while (nb[slot] != 0u) {
            slot = (slot + 1u) & mask;
        }
        nb[slot] = i + 1u;
    }
    free(reg->buckets);
    reg->buckets = nb;
    reg->bucket_cap = new_bcap;
    return 1;
}

ta_error_registry_t *ta_error_registry_create(void) {
    ta_error_registry_t *reg = calloc(1, sizeof(*reg));
    if (!reg) return NULL;
    if (ta_crypto_init() == TA_OK) {
        randombytes_buf(&reg->hash_seed, sizeof(reg->hash_seed));
    }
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
        free(reg->modules[i]);
    }
    free(reg->keys);
    free(reg->paths);
    free(reg->owners);
    free(reg->modules);
    free(reg->buckets);
    reg->keys = NULL;
    reg->paths = NULL;
    reg->owners = NULL;
    reg->buckets = NULL;
    reg->bucket_cap = 0;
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
    return ta_error_intern_origin(reg, canonical_key, owner, owner_len, owner, owner_len,
                                  path, path_len, out_error_id);
}

ta_status_t ta_error_intern_origin(ta_error_registry_t *reg, const char *canonical_key,
                                   const char *owner, size_t owner_len,
                                   const char *module, size_t module_len,
                                   const char *path, size_t path_len,
                                   uint32_t *out_error_id) {
    if (!reg || !canonical_key || !canonical_key[0] || !out_error_id) {
        return TA_ERR_INVALID_ARG;
    }

    pthread_mutex_lock(&reg->mu);
    uint64_t h = fnv1a_str(reg->hash_seed, canonical_key);
    if (reg->bucket_cap > 0u) {
        uint32_t mask = reg->bucket_cap - 1u;
        uint32_t slot = (uint32_t)(h & (uint64_t)mask);
        while (reg->buckets[slot] != 0u) {
            uint32_t id = reg->buckets[slot];
            if (strcmp(reg->keys[id - 1u], canonical_key) == 0) {
                *out_error_id = id;
                pthread_mutex_unlock(&reg->mu);
                return TA_OK;
            }
            slot = (slot + 1u) & mask;
        }
    }

    if (reg->count == UINT32_MAX - 1u) {
        pthread_mutex_unlock(&reg->mu);
        return TA_ERR_OUT_OF_MEMORY;
    }

    if (reg->bucket_cap == 0u || (uint64_t)(reg->count + 1u) * 10u >= (uint64_t)reg->bucket_cap * 7u) {
        uint32_t nbc = reg->bucket_cap ? reg->bucket_cap * 2u : 64u;
        if (nbc < reg->bucket_cap || !registry_rehash(reg, nbc)) {
            pthread_mutex_unlock(&reg->mu);
            return TA_ERR_OUT_OF_MEMORY;
        }
    }

    if (reg->count == reg->cap) {
        uint32_t ncap = reg->cap ? reg->cap * 2u : 32u;
        if (ncap < reg->cap) {
            pthread_mutex_unlock(&reg->mu);
            return TA_ERR_OUT_OF_MEMORY;
        }
        char **nkeys   = realloc(reg->keys,   (size_t)ncap * sizeof(char *));
        char **npaths  = realloc(reg->paths,  (size_t)ncap * sizeof(char *));
        char **nowners = realloc(reg->owners, (size_t)ncap * sizeof(char *));
        char **nmodules = realloc(reg->modules, (size_t)ncap * sizeof(char *));
        if (!nkeys || !npaths || !nowners || !nmodules) {
            if (nmodules) reg->modules = nmodules;
            if (nkeys)   reg->keys = nkeys;
            if (npaths)  reg->paths = npaths;
            if (nowners) reg->owners = nowners;
            pthread_mutex_unlock(&reg->mu);
            return TA_ERR_OUT_OF_MEMORY;
        }
        reg->keys = nkeys;
        reg->paths = npaths;
        reg->owners = nowners;
        reg->modules = nmodules;
        reg->cap = ncap;
    }

    size_t klen = strlen(canonical_key);
    char *kcopy = dup_slice(canonical_key, klen);
    char *pcopy = dup_slice(path, path_len);
    char *ocopy = dup_slice(owner, owner_len);
    char *mcopy = dup_slice(module, module_len);
    if (!kcopy || !pcopy || !ocopy || !mcopy) {
        free(mcopy);
        free(kcopy);
        free(pcopy);
        free(ocopy);
        pthread_mutex_unlock(&reg->mu);
        return TA_ERR_OUT_OF_MEMORY;
    }
    uint32_t idx = reg->count++;
    uint32_t new_id = idx + 1u;
    reg->keys[idx]   = kcopy;
    reg->paths[idx]  = pcopy;
    reg->owners[idx] = ocopy;
    reg->modules[idx] = mcopy;

    uint32_t mask = reg->bucket_cap - 1u;
    uint32_t slot = (uint32_t)(h & (uint64_t)mask);
    while (reg->buckets[slot] != 0u) {
        slot = (slot + 1u) & mask;
    }
    reg->buckets[slot] = new_id;
    *out_error_id = new_id;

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

const char *ta_error_lookup_module(ta_error_registry_t *reg, uint32_t error_id) {
    if (!reg || error_id == 0) return NULL;
    pthread_mutex_lock(&reg->mu);
    const char *res = (error_id <= reg->count) ? reg->modules[error_id - 1u] : NULL;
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
