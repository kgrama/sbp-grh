/*
 * sbp_diffusion.h — Standalone causal block-diffusion & lookahead verification cache
 * Extracted from PTLF (logllama/ggml/src/ptlf/ptlf_diffusion.h) with zero external
 * dependencies, zero ggml, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_DIFFUSION_H
#define SBP_DIFFUSION_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SBP_DIFF_MAX_BLK     64u
#define SBP_DIFF_DEFAULT_BLK 8

typedef struct {
    int32_t block_len;
    int32_t max_steps;
    int32_t cur_step;
    int32_t n_committed;
    int32_t draft_tokens[SBP_DIFF_MAX_BLK];
    uint8_t committed[SBP_DIFF_MAX_BLK];
} sbp_diff_block_state_t;

typedef struct {
    int32_t   block_len;
    int32_t   base_pos;
    int32_t   n_valid;
    int32_t   cursor;
    int32_t   n_vocab;
    int32_t   draft_tokens[SBP_DIFF_MAX_BLK];
    uint16_t *cached_logits; /* [block_len * n_vocab] generic 16-bit codes (SBP16/Polar16) */
    int32_t   hits;
    int32_t   misses;
    int32_t   rollbacks;
} sbp_diff_causal_cache_t;

static inline int32_t sbp_diff_clamp_block_len(int32_t n) {
    if (n < 0) return 0;
    if (n > (int32_t)SBP_DIFF_MAX_BLK) return (int32_t)SBP_DIFF_MAX_BLK;
    return n;
}

static inline int32_t sbp_diff_rem_budget(int32_t block_len, int32_t base, int32_t n_pred) {
    int32_t rem = block_len - base;
    if (rem <= 0 || n_pred <= 0) return 0;
    return (rem < n_pred) ? rem : n_pred;
}

static inline int32_t sbp_diff_verify_tok(int32_t draft, int32_t exact) {
    return (draft == exact) ? 1 : 0;
}

static inline void sbp_diff_block_init(sbp_diff_block_state_t *st, int32_t block_len, int32_t init_tok) {
    block_len = sbp_diff_clamp_block_len(block_len);
    st->block_len   = block_len;
    st->max_steps   = block_len;
    st->cur_step    = 0;
    st->n_committed = 0;
    for (int32_t i = 0; i < block_len; i++) {
        st->draft_tokens[i] = init_tok;
        st->committed[i]    = 0u;
    }
}

/* Verify parallel predictions pred_tokens[0..n_pred-1] against draft slots.
   Commits the exact verified prefix (>= 1 guaranteed) and updates tail slots. */
static inline int32_t sbp_diff_block_step_verify(sbp_diff_block_state_t *st,
                                                 const int32_t *pred_tokens,
                                                 int32_t n_pred) {
    int32_t base = st->n_committed;
    int32_t rem  = sbp_diff_rem_budget(st->block_len, base, n_pred);
    if (rem <= 0) return 0;

    int32_t old_draft = st->draft_tokens[base];
    st->draft_tokens[base] = pred_tokens[0];
    st->committed[base]    = 1u;
    int32_t newly = 1;

    for (int32_t i = 1; i < rem; i++) {
        if (sbp_diff_verify_tok(old_draft, pred_tokens[i - 1])) {
            old_draft = st->draft_tokens[base + i];
            st->draft_tokens[base + i] = pred_tokens[i];
            st->committed[base + i]    = 1u;
            newly++;
        } else {
            for (int32_t j = i; j < rem; j++) st->draft_tokens[base + j] = pred_tokens[j];
            break;
        }
    }

    st->n_committed += newly;
    st->cur_step += 1;
    return newly;
}

static inline void sbp_diff_causal_cache_init(sbp_diff_causal_cache_t *c, int32_t block_len, int32_t n_vocab) {
    memset(c, 0, sizeof(*c));
    c->block_len = sbp_diff_clamp_block_len(block_len);
    c->n_vocab   = n_vocab;
    if (c->block_len > 0 && n_vocab > 0) {
        c->cached_logits = (uint16_t *)calloc((size_t)c->block_len * (size_t)n_vocab, sizeof(uint16_t));
    }
}

static inline void sbp_diff_causal_cache_reset(sbp_diff_causal_cache_t *c) {
    if (!c) return;
    c->n_valid = 0;
    c->cursor  = 0;
}

static inline void sbp_diff_causal_cache_free(sbp_diff_causal_cache_t *c) {
    if (!c) return;
    free(c->cached_logits);
    memset(c, 0, sizeof(*c));
}

static inline bool sbp_diff_causal_cache_try_hit(sbp_diff_causal_cache_t *c,
                                                 int32_t pos, int32_t tok,
                                                 uint16_t *out_logits) {
    if (!c || c->block_len <= 0 || c->cursor >= c->n_valid || !c->cached_logits) {
        if (c && c->block_len > 0) c->misses += 1;
        return false;
    }
    int32_t exp_pos = c->base_pos + c->cursor;
    int32_t exp_tok = c->draft_tokens[c->cursor];
    if (pos == exp_pos && tok == exp_tok) {
        if (out_logits) {
            memcpy(out_logits,
                   c->cached_logits + (size_t)c->cursor * (size_t)c->n_vocab,
                   (size_t)c->n_vocab * sizeof(uint16_t));
        }
        c->cursor += 1;
        c->hits += 1;
        return true;
    }
    c->n_valid = 0;
    c->cursor  = 0;
    c->rollbacks += 1;
    c->misses += 1;
    return false;
}

static inline void sbp_diff_causal_cache_store(sbp_diff_causal_cache_t *c,
                                               int32_t base_pos,
                                               const int32_t *tokens,
                                               const uint16_t *logits,
                                               int32_t count) {
    if (!c || !c->cached_logits || count <= 0) return;
    if (count > c->block_len) count = c->block_len;
    c->base_pos = base_pos;
    c->n_valid  = count;
    c->cursor   = 0;
    for (int32_t i = 0; i < count; i++) c->draft_tokens[i] = tokens[i];
    if (logits) {
        memcpy(c->cached_logits, logits, (size_t)count * (size_t)c->n_vocab * sizeof(uint16_t));
    }
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_DIFFUSION_H */
