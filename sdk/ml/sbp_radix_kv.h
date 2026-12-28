/*
 * sbp_radix_kv.h — Standalone Radix Prefix KV Cache (pure 32-bit int, SBP16/Polar16)
 * Extracted from PTLF (logllama/ggml/src/ptlf/ptlf_radix_kv.h) with zero external
 * dependencies, zero ggml, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_RADIX_KV_H
#define SBP_RADIX_KV_H

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SBP_RADIX_KV_MAX_DIM 128u

typedef struct {
    uint16_t k[SBP_RADIX_KV_MAX_DIM];
    uint16_t v[SBP_RADIX_KV_MAX_DIM];
    uint16_t dim;
    int16_t  beta;
} sbp_radix_kv_entry_t;

typedef struct sbp_radix_node {
    int32_t                 tok;
    int32_t                 has_val;
    sbp_radix_kv_entry_t    val;
    struct sbp_radix_node **children;
    size_t                  n_children;
    size_t                  cap_children;
} sbp_radix_node_t;

static inline sbp_radix_node_t *sbp_radix_new(void) {
    return (sbp_radix_node_t *)calloc(1, sizeof(sbp_radix_node_t));
}

static inline void sbp_radix_free(sbp_radix_node_t *node) {
    if (!node) return;
    for (size_t i = 0; i < node->n_children; i++) {
        sbp_radix_free(node->children[i]);
        free(node->children[i]);
    }
    free(node->children);
    node->children = NULL;
    node->n_children = 0;
    node->cap_children = 0;
}

static inline sbp_radix_node_t *sbp_radix_find_child(sbp_radix_node_t *node, int32_t tok) {
    for (size_t i = 0; i < node->n_children; i++) {
        if (node->children[i]->tok == tok) return node->children[i];
    }
    return NULL;
}

static inline sbp_radix_node_t *sbp_radix_get_or_add_child(sbp_radix_node_t *node, int32_t tok) {
    sbp_radix_node_t *found = sbp_radix_find_child(node, tok);
    if (found) return found;
    if (node->n_children == node->cap_children) {
        size_t new_cap = node->cap_children ? node->cap_children * 2u : 4u;
        sbp_radix_node_t **grown = (sbp_radix_node_t **)realloc(
            node->children, new_cap * sizeof(sbp_radix_node_t *));
        if (!grown) return NULL;
        node->children = grown;
        node->cap_children = new_cap;
    }
    sbp_radix_node_t *c = sbp_radix_new();
    if (!c) return NULL;
    c->tok = tok;
    node->children[node->n_children++] = c;
    return c;
}

static inline void sbp_radix_insert(sbp_radix_node_t *root,
                                    const int32_t *toks,
                                    const sbp_radix_kv_entry_t *kvs,
                                    size_t len) {
    sbp_radix_node_t *cur = root;
    for (size_t i = 0; i < len && cur != NULL; i++) {
        cur = sbp_radix_get_or_add_child(cur, toks[i]);
        if (cur) {
            cur->has_val = 1;
            cur->val = kvs[i];
        }
    }
}

static inline size_t sbp_radix_lookup_prefix(sbp_radix_node_t *root,
                                             const int32_t *toks,
                                             size_t len,
                                             sbp_radix_kv_entry_t *out_kvs) {
    sbp_radix_node_t *cur = root;
    size_t matched = 0;
    for (size_t i = 0; i < len && cur != NULL; i++) {
        cur = sbp_radix_find_child(cur, toks[i]);
        if (!cur || !cur->has_val) break;
        if (out_kvs) out_kvs[matched] = cur->val;
        matched++;
    }
    return matched;
}

/* Roll back values along a sequence beyond keep_len tokens */
static inline void sbp_radix_rollback(sbp_radix_node_t *root,
                                      const int32_t *toks,
                                      size_t len,
                                      size_t keep_len) {
    sbp_radix_node_t *cur = root;
    for (size_t i = 0; i < len && cur != NULL; i++) {
        cur = sbp_radix_find_child(cur, toks[i]);
        if (cur && i >= keep_len) cur->has_val = 0;
    }
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_RADIX_KV_H */
