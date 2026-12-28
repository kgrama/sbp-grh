/*
 * sbp_radix_kv.h — Standalone Radix Prefix KV Cache & Activation Dedup (pure 32-bit int)
 * Zero external dependencies, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_RADIX_KV_H
#define SBP_RADIX_KV_H

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SBP_RADIX_KV_MAX_DIM    128u
#define SBP_RADIX_DEDUP_SLOTS   8u

/* Shared activation tags (unified weight/activation SBP word format) */
#define SBP_ACT_TAG_QKV         1u
#define SBP_ACT_TAG_GATE_UP     2u

typedef struct {
    uint16_t k[SBP_RADIX_KV_MAX_DIM];
    uint16_t v[SBP_RADIX_KV_MAX_DIM];
    uint16_t dim;
    int16_t  beta;
} sbp_radix_kv_entry_t;

/* Activation-dedup slot: shares one encoded SBP word vector across q/k/v or gate/up */
typedef struct {
    uint32_t valid;
    uint32_t layer_id;
    uint32_t src_tag;
    uint16_t dim;
    int16_t  beta;
    uint16_t data[SBP_RADIX_KV_MAX_DIM];
} sbp_radix_act_slot_t;

typedef struct {
    sbp_radix_act_slot_t slots[SBP_RADIX_DEDUP_SLOTS];
    uint32_t next_evict;
    uint32_t hits;
    uint32_t misses;
} sbp_radix_act_dedup_t;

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

/* ---- Unified Activation Dedup Cache (SBP weight format == activation format) ---- */

static inline void sbp_radix_act_dedup_init(sbp_radix_act_dedup_t *d) {
    memset(d, 0, sizeof(*d));
}

static inline void sbp_radix_act_dedup_reset(sbp_radix_act_dedup_t *d) {
    if (!d) return;
    for (uint32_t i = 0u; i < SBP_RADIX_DEDUP_SLOTS; i++) d->slots[i].valid = 0u;
    d->next_evict = 0u;
}

static inline const uint16_t *sbp_radix_act_dedup_lookup(sbp_radix_act_dedup_t *d,
                                                         uint32_t layer_id,
                                                         uint32_t src_tag,
                                                         uint16_t dim,
                                                         int16_t *out_beta) {
    if (!d) return NULL;
    for (uint32_t i = 0u; i < SBP_RADIX_DEDUP_SLOTS; i++) {
        sbp_radix_act_slot_t *s = &d->slots[i];
        if (s->valid && s->layer_id == layer_id && s->src_tag == src_tag && s->dim == dim) {
            d->hits++;
            if (out_beta) *out_beta = s->beta;
            return s->data;
        }
    }
    d->misses++;
    return NULL;
}

static inline const uint16_t *sbp_radix_act_dedup_store(sbp_radix_act_dedup_t *d,
                                                        uint32_t layer_id,
                                                        uint32_t src_tag,
                                                        const uint16_t *src,
                                                        uint16_t dim,
                                                        int16_t beta) {
    if (!d || !src || dim == 0u || dim > SBP_RADIX_KV_MAX_DIM) return NULL;
    uint32_t idx = d->next_evict;
    for (uint32_t i = 0u; i < SBP_RADIX_DEDUP_SLOTS; i++) {
        if (!d->slots[i].valid ||
            (d->slots[i].layer_id == layer_id && d->slots[i].src_tag == src_tag)) {
            idx = i;
            break;
        }
    }
    sbp_radix_act_slot_t *s = &d->slots[idx];
    s->valid    = 1u;
    s->layer_id = layer_id;
    s->src_tag  = src_tag;
    s->dim      = dim;
    s->beta     = beta;
    memcpy(s->data, src, (size_t)dim * sizeof(uint16_t));
    if (idx == d->next_evict) d->next_evict = (d->next_evict + 1u) % SBP_RADIX_DEDUP_SLOTS;
    return s->data;
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_RADIX_KV_H */
