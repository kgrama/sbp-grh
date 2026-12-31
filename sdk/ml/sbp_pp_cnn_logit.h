/*
 * sbp_pp_cnn_logit.h — Pure-Integer SBP PP-Observing 1D Dilated CNN -> TG Logit Generator
 *
 * Unifies the embedding, token, and logit pipeline across prompt processing (pp)
 * and token generation (tg) in pure integer SBP arithmetic:
 *   - Embedding tool : SBP4/SBP32 block energy & signed projection extraction
 *   - Token tool     : Causal multi-scale dilated 1D SBP CNN (dilations 1, 2, 4, 8)
 *                      reusing sdk/ml/sbp_ftok_cnn.h + rolling 16-token ring buffer
 *   - PP observer    : Observes (tok, emb, hn) trajectories during pp and trains
 *                      1D temporal dilated CNN weights, 3-tap cross-block channel CNN
 *                      weights, per-block logit salience, and multi-scale token-context
 *                      transitions via pure-integer odd-symmetric shift SGD
 *   - TG logit gen   : Applies the learned CNN at tg phase to generate full-vocab logits
 *                      via contiguous block-major SBP4 scanning over CNN-selected active
 *                      blocks + learned multi-scale context residual + optional Top-K
 *                      exact verification & sbp_guardrail margin check.
 *
 * Strictly ZERO float, ZERO double, ZERO <math.h>, ZERO LUTs, ZERO malloc in hot loops.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_PP_CNN_LOGIT_H
#define SBP_PP_CNN_LOGIT_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "sbp_ftok_cnn.h"
#include "sbp_guardrail.h"
#include "sbp_radix_kv.h"
#include "sbp_oracle.h"

#if defined(__AVX2__)
#include <immintrin.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define SBP_PPCNN_WIN       16u   /* causal ring window (covers dilations 1, 2, 4, 8) */
#define SBP_PPCNN_TAPS      5u    /* d in {0, 1, 2, 4, 8} */
#define SBP_PPCNN_MAX_BLK   64u   /* up to 64 * 32 = 2048 hidden dims */
#define SBP_PPCNN_CTX_BITS  11u
#define SBP_PPCNN_CTX_TAB   (1u << SBP_PPCNN_CTX_BITS) /* 2048 slots */
#define SBP_PPCNN_CTX_MASK  (SBP_PPCNN_CTX_TAB - 1u)
#define SBP_PPCNN_MAX_CTX   16u   /* max context token boosts emitted per tg step */

/* Multi-scale dilated token-context entry learned during pp & tg */
typedef struct {
    uint32_t key_tag;
    uint32_t next_tok;
    int32_t  score_q8;
    uint16_t hits;
    uint16_t scale;
} sbp_ppcnn_ctx_slot_t;

/* Candidate (token_id, cnn_score) pair for top-K shortlist */
typedef struct {
    uint32_t tok_id;
    int64_t  score;
} sbp_ppcnn_cand_t;

/* Full state of the PP-observing CNN -> TG logit generator */
typedef struct {
    uint32_t hidden_dim;
    uint32_t n_blocks;       /* hidden_dim / 32, <= SBP_PPCNN_MAX_BLK */
    uint32_t vocab_size;
    uint32_t k_active_blks;  /* min CNN-selected active blocks scored across full vocab at tg */
    uint32_t shortlist_k;    /* configured shortlist cap (0 = raw Oracle/CNN without refinement) */
    uint32_t shortlist_min;  /* min adaptive sampled tokens refined at tg */
    uint32_t shortlist_max;  /* max adaptive sampled tokens refined at tg */
    uint32_t cut_q8;         /* learned Q8 score-margin cut controlling adaptive token count */
    uint32_t last_k_blk;     /* diagnostic: active blocks used on last tg step */
    uint32_t last_k_sample;  /* diagnostic: sampled tokens refined on last tg step */

    /* Rolling causal ring buffer of pp + tg steps */
    uint32_t   seq_len;
    uint32_t   tok_hist[SBP_PPCNN_WIN];
    sbp_ftok_t ftok_in[SBP_PPCNN_WIN];
    sbp_ftok_t ftok_out[SBP_PPCNN_WIN];
    int32_t    e_blk_hist[SBP_PPCNN_WIN][SBP_PPCNN_MAX_BLK]; /* signed block embedding summary */
    int32_t    h_blk_hist[SBP_PPCNN_WIN][SBP_PPCNN_MAX_BLK]; /* signed block hidden summary */
    int32_t    h_abs_hist[SBP_PPCNN_WIN][SBP_PPCNN_MAX_BLK]; /* L1 block hidden energy */

    /* Learnable 1D dilated SBP CNN weights (Q8 integer, zero float) */
    int32_t w_time[SBP_PPCNN_TAPS];            /* temporal dilated hidden conv (d=0,1,2,4,8) */
    int32_t w_emb[SBP_PPCNN_TAPS];             /* temporal dilated embed->hidden conv */
    int32_t w_ch3[SBP_PPCNN_MAX_BLK][3];       /* 3-tap cross-block 1D channel CNN (k=-1,0,+1) */

    /* Learned per-block logit salience & active block ranking */
    int64_t  blk_salience[SBP_PPCNN_MAX_BLK];  /* accumulated alignment from pp observations */
    uint32_t active_blks[SBP_PPCNN_MAX_BLK];   /* block indices sorted descending by CNN score */
    int32_t  blk_gain_q8[SBP_PPCNN_MAX_BLK];   /* per-block CNN gain for tg scoring */

    /* Multi-scale dilated token-context CNN table */
    sbp_ppcnn_ctx_slot_t ctx_tab[SBP_PPCNN_CTX_TAB];

    /* Online learning & inference diagnostics */
    uint32_t pp_steps;
    uint32_t pp_updates;
    uint32_t tg_steps;
    int64_t  pp_loss_first;
    int64_t  pp_loss_last;
} sbp_ppcnn_t;

/* Odd-symmetric integer shift (zero negative bias, matches P09N_SBP8TrainFinite.v) */
static inline int32_t sbp_ppcnn_sym_shr(int32_t x, uint32_t sh) {
    return (x < 0) ? -((-x) >> sh) : (x >> sh);
}

static inline int32_t sbp_ppcnn_clamp_i32(int32_t x, int32_t lo, int32_t hi) {
    return (x < lo) ? lo : ((x > hi) ? hi : x);
}

/* Initialize PP-observing CNN logit state (zero heap allocation) */
static inline void sbp_ppcnn_init(sbp_ppcnn_t *st, uint32_t hidden_dim,
                                  uint32_t vocab_size, uint32_t k_active_blks,
                                  uint32_t shortlist_k) {
    memset(st, 0, sizeof(*st));
    st->hidden_dim = hidden_dim;
    st->n_blocks   = hidden_dim / 32u;
    if (st->n_blocks > SBP_PPCNN_MAX_BLK) st->n_blocks = SBP_PPCNN_MAX_BLK;
    st->vocab_size = vocab_size;
    st->k_active_blks = (k_active_blks == 0u || k_active_blks > st->n_blocks)
                      ? st->n_blocks : k_active_blks;
    st->shortlist_k   = shortlist_k;
    st->shortlist_min = (shortlist_k == 0u) ? 0u : ((shortlist_k < 128u) ? shortlist_k : 128u);
    st->shortlist_max = shortlist_k;
    st->cut_q8        = 136u; /* initial nucleus cut; closed-loop adapts on boundary tail_max */
    st->last_k_blk    = st->k_active_blks;
    st->last_k_sample = shortlist_k;

    /* Identity-centered Q8 initialization for causal 1D dilated & 3-tap channel CNN */
    st->w_time[0] = 224; st->w_time[1] = 16; st->w_time[2] = 8; st->w_time[3] = 4; st->w_time[4] = 4;
    st->w_emb[0]  = 32;  st->w_emb[1]  = 8;  st->w_emb[2]  = 4; st->w_emb[3]  = 0; st->w_emb[4]  = 0;
    for (uint32_t b = 0u; b < st->n_blocks; ++b) {
        st->w_ch3[b][0]   = 16;
        st->w_ch3[b][1]   = 224;
        st->w_ch3[b][2]   = 16;
        st->active_blks[b] = b;
        st->blk_gain_q8[b] = 256;
    }
}

/* ========================================================================= */
/* 1. Embedding & Token Tools: Vectorized Block Feature Extraction           */
/* ========================================================================= */

/* Extract per-block signed mean & L1 energy from an int32 vector x[n_blocks * 32]
 * (pure integer, AVX2 8-lane vectorized, zero stack spills). */
static inline void sbp_ppcnn_extract_blocks_i32(const int32_t *x, uint32_t n_blocks,
                                                int32_t *blk_mean_out, int32_t *blk_abs_out) {
    for (uint32_t b = 0u; b < n_blocks; ++b) {
        const int32_t *xb = x + (size_t)b * 32u;
        int32_t s_sum = 0, a_sum = 0;
        uint32_t i = 0u;
#if defined(__AVX2__)
        __m256i vs = _mm256_setzero_si256();
        __m256i va = _mm256_setzero_si256();
        for (; i < 32u; i += 8u) {
            __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(xb + i));
            /* Shift down by 5 before summing 32 lanes to guarantee zero int32 overflow */
            __m256i vr = _mm256_srai_epi32(v, 5);
            vs = _mm256_add_epi32(vs, vr);
            va = _mm256_add_epi32(va, _mm256_abs_epi32(vr));
        }
        s_sum = sbp_hsum_i32(vs);
        a_sum = sbp_hsum_i32(va);
#else
        for (; i < 32u; ++i) {
            int32_t vr = xb[i] >> 5;
            s_sum += vr;
            a_sum += (vr < 0) ? -vr : vr;
        }
#endif
        blk_mean_out[b] = s_sum;
        blk_abs_out[b]  = a_sum;
    }
}

/* Encode a token ID + embedding energy into a finite SBP8 fractal token (sbp_ftok_t) */
static inline sbp_ftok_t sbp_ppcnn_make_ftok(uint32_t tok_id, int32_t emb_mean, uint32_t pos) {
    sbp_ftok_t t;
    t.depth   = 4u; /* byte/token leaf inside active span (d_cut = 2 < 4) */
    t.phase   = (uint8_t)((tok_id * 37u + pos * 13u) & 0xFFu);
    t.content = sbp8_tr_from_disp(sbp_ppcnn_clamp_i32(emb_mean >> 8, -125, 125));
    t.scale   = (int8_t)((tok_id >> 12) & 0x7Fu);
    t.path    = tok_id;
    return t;
}

/* Multi-scale dilated token hash (scales 0..4 -> dilations 0, 1, 2, 4, 8).
 * Each scale sc depends strictly on tokens within its own receptive field so
 * short-scale keys match identically across pp and tg regardless of prefix length. */
static inline uint32_t sbp_ppcnn_ctx_hash(const sbp_ppcnn_t *st, uint32_t scale, uint32_t *tag_out) {
    static const uint32_t dils[SBP_PPCNN_TAPS] = { 0u, 1u, 2u, 4u, 8u };
    uint32_t cur_idx = (st->seq_len - 1u) & (SBP_PPCNN_WIN - 1u);
    uint8_t  cur_c   = (scale >= 4u) ? st->ftok_out[cur_idx].content : st->ftok_in[cur_idx].content;
    uint32_t h   = (st->tok_hist[cur_idx] * 2654435761u) ^ (scale * 0x9E3779B9u) ^ ((uint32_t)cur_c << 16);
    uint32_t tag = (st->tok_hist[cur_idx] * 131u) ^ (uint32_t)cur_c ^ (scale << 24);
    for (uint32_t s = 1u; s <= scale && s < SBP_PPCNN_TAPS; ++s) {
        uint32_t d = dils[s];
        if (st->seq_len <= d) break;
        uint32_t pidx = (st->seq_len - 1u - d) & (SBP_PPCNN_WIN - 1u);
        uint32_t pt = st->tok_hist[pidx];
        uint8_t  pc = st->ftok_in[pidx].content;
        h   = (h * 16777619u) ^ (pt + (d << 16)) ^ ((uint32_t)pc << 8);
        tag = (tag * 131u) ^ pt ^ (d << 7);
    }
    if (tag_out) *tag_out = tag ? tag : 1u;
    return h & SBP_PPCNN_CTX_MASK;
}

/* ========================================================================= */
/* 2. Forward 1D Causal Dilated + 3-Tap Cross-Block SBP CNN                  */
/* ========================================================================= */

/* Run the causal 1D dilated temporal CNN (d = 0,1,2,4,8) + 3-tap channel CNN
 * on the current rolling history, producing predicted block activations pred_blk[NB]. */
static inline void sbp_ppcnn_forward_blocks(const sbp_ppcnn_t *st, int32_t *pred_blk) {
    static const uint32_t dils[SBP_PPCNN_TAPS] = { 0u, 1u, 2u, 4u, 8u };
    const uint32_t nb = st->n_blocks;
    int32_t tmp[SBP_PPCNN_MAX_BLK];

    uint32_t idx_t[SBP_PPCNN_TAPS];
    int32_t  wt[SBP_PPCNN_TAPS], we[SBP_PPCNN_TAPS];
    uint32_t n_valid = 0u;
    for (uint32_t s = 0u; s < SBP_PPCNN_TAPS; ++s) {
        if (st->seq_len > dils[s]) {
            idx_t[n_valid] = (st->seq_len - 1u - dils[s]) & (SBP_PPCNN_WIN - 1u);
            wt[n_valid]    = st->w_time[s];
            we[n_valid]    = st->w_emb[s];
            n_valid++;
        }
    }

    /* Stage A: 1D causal dilated temporal convolution across (h_blk, e_blk) */
    uint32_t b = 0u;
#if defined(__AVX2__)
    for (; b + 8u <= nb; b += 8u) {
        __m256i vacc = _mm256_setzero_si256();
        for (uint32_t s = 0u; s < n_valid; ++s) {
            __m256i vh = _mm256_loadu_si256((const __m256i *)(const void *)(st->h_blk_hist[idx_t[s]] + b));
            __m256i ve = _mm256_loadu_si256((const __m256i *)(const void *)(st->e_blk_hist[idx_t[s]] + b));
            /* Keep products within int32 by shifting inputs >> 4 before Q8 weight mul */
            vh = _mm256_srai_epi32(vh, 4);
            ve = _mm256_srai_epi32(ve, 4);
            vacc = _mm256_add_epi32(vacc, _mm256_mullo_epi32(vh, _mm256_set1_epi32(wt[s])));
            vacc = _mm256_add_epi32(vacc, _mm256_mullo_epi32(ve, _mm256_set1_epi32(we[s])));
        }
        /* Divide by 256 (Q8) and restore >> 4 => net >> 4 */
        _mm256_storeu_si256((__m256i *)(void *)(tmp + b), _mm256_srai_epi32(vacc, 4));
    }
#endif
    for (; b < nb; ++b) {
        int32_t acc = 0;
        for (uint32_t s = 0u; s < n_valid; ++s) {
            acc += (st->h_blk_hist[idx_t[s]][b] >> 4) * wt[s]
                 + (st->e_blk_hist[idx_t[s]][b] >> 4) * we[s];
        }
        tmp[b] = acc >> 4;
    }

    /* Stage B: 3-tap cross-block 1D channel CNN (kernel size 3 over block axis) */
    for (uint32_t j = 0u; j < nb; ++j) {
        int32_t xm = (j > 0u)      ? (tmp[j - 1u] >> 4) : 0;
        int32_t x0 = tmp[j] >> 4;
        int32_t xp = (j + 1u < nb) ? (tmp[j + 1u] >> 4) : 0;
        int32_t y  = xm * st->w_ch3[j][0] + x0 * st->w_ch3[j][1] + xp * st->w_ch3[j][2];
        pred_blk[j] = y >> 4;
    }
}

/* Push a new observed step (tok_id, e_blk, h_blk, h_abs) into the causal ring buffer
 * and run the dilated fractal 1D SBP CNN (sbp_fcnn_forward) across the window. */
static inline void sbp_ppcnn_push_step(sbp_ppcnn_t *st, uint32_t tok_id,
                                       const int32_t *e_blk, const int32_t *h_blk,
                                       const int32_t *h_abs) {
    uint32_t slot = st->seq_len & (SBP_PPCNN_WIN - 1u);
    st->tok_hist[slot] = tok_id;
    int32_t e_sum = 0;
    for (uint32_t b = 0u; b < st->n_blocks; ++b) {
        st->e_blk_hist[slot][b] = e_blk[b];
        st->h_blk_hist[slot][b] = h_blk[b];
        st->h_abs_hist[slot][b] = h_abs[b];
        e_sum += e_blk[b] >> 4;
    }
    st->ftok_in[slot] = sbp_ppcnn_make_ftok(tok_id, e_sum, st->seq_len);
    st->seq_len++;

    /* Run multi-scale dilated boundary-masked 1D SBP CNN on ordered window */
    uint32_t wlen = (st->seq_len < SBP_PPCNN_WIN) ? st->seq_len : SBP_PPCNN_WIN;
    sbp_ftok_t ordered_in[SBP_PPCNN_WIN], ordered_out[SBP_PPCNN_WIN];
    uint32_t start = (st->seq_len >= SBP_PPCNN_WIN) ? (st->seq_len & (SBP_PPCNN_WIN - 1u)) : 0u;
    for (uint32_t k = 0u; k < wlen; ++k) {
        ordered_in[k] = st->ftok_in[(start + k) & (SBP_PPCNN_WIN - 1u)];
    }
    sbp_fcnn_forward(ordered_in, ordered_out, wlen, 2u, 4u);
    for (uint32_t k = 0u; k < wlen; ++k) {
        st->ftok_out[(start + k) & (SBP_PPCNN_WIN - 1u)] = ordered_out[k];
    }
}

/* ========================================================================= */
/* 3. PP Observer & Online Integer CNN Learner                               */
/* ========================================================================= */

/* Observe one pp step and learn from (current state -> next_tok / next_e_blk / next_blk_dot).
 *   - blk_dot_next[b] (optional, NULL if unavailable): exact per-block dot product
 *     <h[pos]_b, W_lm[next_tok]_b> observed during pp — directly trains block salience!
 *   - next_e_blk[b]   (optional): block embedding summary of next_tok (target for 1D CNN)
 */
static inline void sbp_ppcnn_observe_and_learn(sbp_ppcnn_t *st,
                                               uint32_t tok_id,
                                               const int32_t *e_blk,
                                               const int32_t *h_blk,
                                               const int32_t *h_abs,
                                               int has_next,
                                               uint32_t next_tok_id,
                                               const int32_t *next_e_blk,
                                               const int64_t *blk_dot_next,
                                               int is_pp) {
    sbp_ppcnn_push_step(st, tok_id, e_blk, h_blk, h_abs);
    if (is_pp) st->pp_steps++;

    int32_t pred[SBP_PPCNN_MAX_BLK];
    sbp_ppcnn_forward_blocks(st, pred);

    /* Accumulate baseline L1 block energy + CNN response into block salience */
    for (uint32_t b = 0u; b < st->n_blocks; ++b) {
        int64_t pa = (pred[b] < 0) ? -(int64_t)pred[b] : (int64_t)pred[b];
        int64_t ha = (int64_t)h_abs[b];
        st->blk_salience[b] += ha + (pa >> 2);
    }

    if (!has_next) return;

    /* Online pure-integer SGD update of 1D dilated temporal + 3-tap channel CNN */
    static const uint32_t dils[SBP_PPCNN_TAPS] = { 0u, 1u, 2u, 4u, 8u };
    const uint32_t nb = st->n_blocks;
    int64_t loss = 0;

    if (next_e_blk) {
        /* 1. Compute prediction error vs target next-token block embedding & update w_ch3 */
        int32_t err[SBP_PPCNN_MAX_BLK];
        for (uint32_t b = 0u; b < nb; ++b) {
            int32_t e = pred[b] - next_e_blk[b];
            err[b] = e;
            int64_t ae = (e < 0) ? -(int64_t)e : (int64_t)e;
            loss += ae;
            /* Sign-normalized gradient step on 3-tap channel weights (pure integer, zero float) */
            int32_t sgn_e = (e > 0) ? 1 : ((e < 0) ? -1 : 0);
            uint32_t cur = (st->seq_len - 1u) & (SBP_PPCNN_WIN - 1u);
            int32_t xm = (b > 0u)      ? st->h_blk_hist[cur][b - 1u] : 0;
            int32_t x0 = st->h_blk_hist[cur][b];
            int32_t xp = (b + 1u < nb) ? st->h_blk_hist[cur][b + 1u] : 0;
            int32_t gm = sgn_e * ((xm > 0) ? 1 : ((xm < 0) ? -1 : 0));
            int32_t g0 = sgn_e * ((x0 > 0) ? 1 : ((x0 < 0) ? -1 : 0));
            int32_t gp = sgn_e * ((xp > 0) ? 1 : ((xp < 0) ? -1 : 0));
            st->w_ch3[b][0] = sbp_ppcnn_clamp_i32(st->w_ch3[b][0] - (gm << 2), -128, 384);
            st->w_ch3[b][1] = sbp_ppcnn_clamp_i32(st->w_ch3[b][1] - (g0 << 2),   32, 512);
            st->w_ch3[b][2] = sbp_ppcnn_clamp_i32(st->w_ch3[b][2] - (gp << 2), -128, 384);
        }

        /* 2. Update 5-tap causal dilated temporal CNN weights w_time[s], w_emb[s] */
        for (uint32_t s = 0u; s < SBP_PPCNN_TAPS; ++s) {
            if (st->seq_len <= dils[s]) continue;
            uint32_t pidx = (st->seq_len - 1u - dils[s]) & (SBP_PPCNN_WIN - 1u);
            int32_t gt = 0, ge = 0;
            for (uint32_t b = 0u; b < nb; ++b) {
                int32_t sgn_e = (err[b] > 0) ? 1 : ((err[b] < 0) ? -1 : 0);
                int32_t sh = (st->h_blk_hist[pidx][b] > 0) ? 1 : ((st->h_blk_hist[pidx][b] < 0) ? -1 : 0);
                int32_t se = (st->e_blk_hist[pidx][b] > 0) ? 1 : ((st->e_blk_hist[pidx][b] < 0) ? -1 : 0);
                gt += sgn_e * sh;
                ge += sgn_e * se;
            }
            st->w_time[s] = sbp_ppcnn_clamp_i32(st->w_time[s] - sbp_ppcnn_sym_shr(gt, 2u), -128, 384);
            st->w_emb[s]  = sbp_ppcnn_clamp_i32(st->w_emb[s]  - sbp_ppcnn_sym_shr(ge, 2u), -128, 256);
        }
    }

    /* 3. Reinforce per-block salience from exact pp next-token logit alignment */
    if (blk_dot_next) {
        for (uint32_t b = 0u; b < nb; ++b) {
            int64_t ad = (blk_dot_next[b] < 0) ? -blk_dot_next[b] : blk_dot_next[b];
            /* Positive alignment to the true next token gets 2x salience weight */
            int64_t bonus = (blk_dot_next[b] > 0) ? (ad << 1) : (ad >> 1);
            st->blk_salience[b] += bonus;
            int32_t gain_step = (blk_dot_next[b] > 0) ? 8 : -2;
            st->blk_gain_q8[b] = sbp_ppcnn_clamp_i32(st->blk_gain_q8[b] + gain_step, 128, 512);
        }
    }

    /* 4. Record multi-scale dilated token-context transitions (scales 0..4) */
    for (uint32_t sc = 0u; sc < SBP_PPCNN_TAPS; ++sc) {
        if (sc > 0u && st->seq_len <= dils[sc]) break;
        uint32_t tag = 0u;
        uint32_t idx = sbp_ppcnn_ctx_hash(st, sc, &tag);
        sbp_ppcnn_ctx_slot_t *sl = &st->ctx_tab[idx];
        int32_t step_boost = (int32_t)(32u << sc); /* longer dilated matches carry stronger boost */
        if (sl->key_tag == tag && sl->next_tok == next_tok_id) {
            sl->score_q8 = sbp_ppcnn_clamp_i32(sl->score_q8 + step_boost, 0, 4096);
            if (sl->hits < 65535u) sl->hits++;
        } else if (sl->hits == 0u || sl->scale <= sc) {
            sl->key_tag  = tag;
            sl->next_tok = next_tok_id;
            sl->score_q8 = step_boost;
            sl->hits     = 1u;
            sl->scale    = (uint16_t)sc;
        }
    }

    if (st->pp_updates == 0u) st->pp_loss_first = loss;
    st->pp_loss_last = loss;
    st->pp_updates++;
}

/* ========================================================================= */
/* 4. TG Phase: Rank CNN Active Blocks & Emit Context Logit Boosts           */
/* ========================================================================= */

/* Combine PP-learned CNN block salience with live tg block energy h_abs[NB]
 * to select the top active_blks[0..k_active_blks-1] for tg logit generation. */
static inline void sbp_ppcnn_select_tg_blocks(sbp_ppcnn_t *st, const int32_t *live_h_abs,
                                              uint32_t *blks_out) {
    const uint32_t nb = st->n_blocks;
    int64_t score[SBP_PPCNN_MAX_BLK];

    /* Normalize max PP salience & max live energy so both contribute cleanly */
    int64_t max_sal = 1, max_live = 1;
    for (uint32_t b = 0u; b < nb; ++b) {
        if (st->blk_salience[b] > max_sal) max_sal = st->blk_salience[b];
        if (live_h_abs && (int64_t)live_h_abs[b] > max_live) max_live = (int64_t)live_h_abs[b];
    }

    for (uint32_t b = 0u; b < nb; ++b) {
        /* 65% live tg block energy (scaled by learned CNN gain) + 35% PP learned salience */
        int64_t s_pp = (st->blk_salience[b] * 1024LL) / max_sal;
        int64_t s_lv = live_h_abs
            ? ((((int64_t)live_h_abs[b] * (int64_t)st->blk_gain_q8[b]) >> 8) * 1024LL) / max_live
            : s_pp;
        score[b] = (s_lv * 65LL + s_pp * 35LL) / 100LL;
        st->active_blks[b] = b;
    }

    /* Insertion sort descending (nb <= 64, branch-light & deterministic) */
    for (uint32_t i = 1u; i < nb; ++i) {
        uint32_t bi = st->active_blks[i];
        int64_t  si = score[bi];
        uint32_t j  = i;
        while (j > 0u && score[st->active_blks[j - 1u]] < si) {
            st->active_blks[j] = st->active_blks[j - 1u];
            j--;
        }
        st->active_blks[j] = bi;
    }
    if (blks_out) {
        for (uint32_t i = 0u; i < nb; ++i) blks_out[i] = st->active_blks[i];
    }
}

/* CNN adaptive active-block planner: picks the smallest k_blk in [k_active_blks..nb]
 * whose weighted live energy captures >= 80% of total hidden-state energy. */
static inline uint32_t sbp_ppcnn_plan_tg_kblk(sbp_ppcnn_t *st, const int32_t *live_h_abs,
                                              uint32_t *blks_out) {
    sbp_ppcnn_select_tg_blocks(st, live_h_abs, blks_out);
    const uint32_t nb = st->n_blocks;
    uint32_t k_min = st->k_active_blks;
    if (!live_h_abs || k_min >= nb) {
        st->last_k_blk = k_min;
        return k_min;
    }
    int64_t e_tot = 0;
    int64_t e_blk[SBP_PPCNN_MAX_BLK];
    for (uint32_t b = 0u; b < nb; ++b) {
        int64_t e = ((int64_t)live_h_abs[b] * (int64_t)st->blk_gain_q8[b]) >> 8;
        if (e < 0) e = 0;
        e_blk[b] = e;
        e_tot += e;
    }
    if (e_tot <= 0) {
        st->last_k_blk = k_min;
        return k_min;
    }
    int64_t e_cum = 0;
    uint32_t k_pick = nb;
    for (uint32_t i = 0u; i < nb; ++i) {
        e_cum += e_blk[st->active_blks[i]];
        if (i + 1u >= k_min && (e_cum * 100LL) >= (e_tot * 80LL)) {
            k_pick = i + 1u;
            break;
        }
    }
    st->last_k_blk = k_pick;
    return k_pick;
}

/* CNN adaptive token-count planner: counts how many vocab tokens sit within the
 * CNN-learned nucleus margin cut_q8 below max_score, and clamps to [shortlist_min..shortlist_max].
 * Pure integer, single linear pass, zero float. */
static inline uint32_t sbp_ppcnn_plan_tg_sample_k(sbp_ppcnn_t *st, const int64_t *scores,
                                                  uint32_t vocab_size) {
    if (!st || !scores || vocab_size == 0u || st->shortlist_max == 0u) return 1u;
    if (st->shortlist_min >= st->shortlist_max) {
        st->last_k_sample = st->shortlist_max;
        return st->shortlist_max;
    }
    int64_t mx = scores[0];
    int64_t sum_hi = 0;
    for (uint32_t v = 0u; v < vocab_size; ++v) {
        int64_t s = scores[v];
        if (s > mx) mx = s;
        sum_hi += (s >> 12);
    }
    int64_t mean_sc = (sum_hi / (int64_t)vocab_size) << 12;
    int64_t spread  = mx - mean_sc;
    if (spread <= 0) {
        st->last_k_sample = st->shortlist_max;
        return st->shortlist_max;
    }
    int64_t thr = mx - ((spread >> 8) * (int64_t)st->cut_q8);
    uint32_t n_above = 0u;
    for (uint32_t v = 0u; v < vocab_size; ++v) {
        if (scores[v] >= thr) n_above++;
    }
    if (n_above < st->shortlist_min) n_above = st->shortlist_min;
    if (n_above > st->shortlist_max) n_above = st->shortlist_max;
    if (n_above > vocab_size)        n_above = vocab_size;
    st->last_k_sample = n_above;
    return n_above;
}

/* Closed-loop CNN controller: tracks the HOTTEST exact logit at the shortlist boundary
 * (tail_max_q23 = max exact logit among the bottom-32 Oracle candidates, immune to low
 * false-positive outliers!). Expands cut_q8 whenever plausible tokens are still crossing
 * the boundary (< 9 nats below top-1); only tightens when the boundary is cold (> 12 nats). */
static inline void sbp_ppcnn_adapt_cut_q8(sbp_ppcnn_t *st, int32_t best_q23,
                                          int32_t tail_max_q23, uint32_t k_used) {
    if (!st || st->shortlist_max <= st->shortlist_min) return;
    int64_t gap = (int64_t)best_q23 - (int64_t)tail_max_q23;
    const int64_t lo_gap = (int64_t)9  << 23; /* boundary still hot: real tokens within 9 nats */
    const int64_t hi_gap = (int64_t)12 << 23; /* boundary cold: all edge tokens > 12 nats down */
    if (gap < lo_gap && k_used < st->shortlist_max) {
        st->cut_q8 = (st->cut_q8 + 6u <= 240u) ? (st->cut_q8 + 6u) : 240u;
    } else if (gap > hi_gap && k_used > st->shortlist_min) {
        st->cut_q8 = (st->cut_q8 >= 52u) ? (st->cut_q8 - 2u) : 48u;
    }
}

/* Query multi-scale dilated token-context CNN boosts for the current tg step.
 * Returns number of distinct candidate token boosts emitted (<= max_out). */
static inline uint32_t sbp_ppcnn_query_ctx_boosts(const sbp_ppcnn_t *st,
                                                  uint32_t *tok_out,
                                                  int32_t *boost_q8_out,
                                                  uint32_t max_out) {
    static const uint32_t dils[SBP_PPCNN_TAPS] = { 0u, 1u, 2u, 4u, 8u };
    if (st->seq_len == 0u || max_out == 0u) return 0u;
    uint32_t n = 0u;
    for (uint32_t sc = 0u; sc < SBP_PPCNN_TAPS; ++sc) {
        if (sc > 0u && st->seq_len <= dils[sc]) break;
        uint32_t tag = 0u;
        uint32_t idx = sbp_ppcnn_ctx_hash(st, sc, &tag);
        const sbp_ppcnn_ctx_slot_t *sl = &st->ctx_tab[idx];
        if (sl->hits == 0u || sl->key_tag != tag || sl->next_tok >= st->vocab_size) continue;
        /* Merge if token already in output list */
        int found = 0;
        for (uint32_t k = 0u; k < n; ++k) {
            if (tok_out[k] == sl->next_tok) {
                boost_q8_out[k] += sl->score_q8;
                found = 1;
                break;
            }
        }
        if (!found && n < max_out) {
            tok_out[n]      = sl->next_tok;
            boost_q8_out[n] = sl->score_q8;
            n++;
        }
    }
    return n;
}

/* Deterministic candidate comparison: returns 1 if a is strictly better than b
 * (higher score, or equal score with smaller tok_id -> 0-LSB deterministic across SIMD/scalar). */
static inline int sbp_ppcnn_cand_better(sbp_ppcnn_cand_t a, sbp_ppcnn_cand_t b) {
    return (a.score > b.score) || (a.score == b.score && a.tok_id < b.tok_id);
}

/* Simple scalar insertion helper (retained for small-K callers & reference parity tests) */
static inline void sbp_ppcnn_shortlist_push(sbp_ppcnn_cand_t *top, uint32_t *count,
                                            uint32_t cap, uint32_t tok_id, int64_t score) {
    sbp_ppcnn_cand_t c = { tok_id, score };
    uint32_t n = *count;
    if (n == cap && !sbp_ppcnn_cand_better(c, top[cap - 1u])) return;
    uint32_t pos = (n < cap) ? n : (cap - 1u);
    if (n < cap) *count = n + 1u;
    while (pos > 0u && sbp_ppcnn_cand_better(c, top[pos - 1u])) {
        top[pos] = top[pos - 1u];
        pos--;
    }
    top[pos] = c;
}

static inline void sbp_ppcnn_heap_sift_down(sbp_ppcnn_cand_t *h, uint32_t n, uint32_t i) {
    sbp_ppcnn_cand_t cur = h[i];
    for (;;) {
        uint32_t l = (i << 1) + 1u;
        if (l >= n) break;
        uint32_t r = l + 1u;
        /* Min-heap: pick the WORSE child (smaller score, or larger tok_id on tie) */
        uint32_t w = (r < n && sbp_ppcnn_cand_better(h[l], h[r])) ? r : l;
        if (!sbp_ppcnn_cand_better(cur, h[w])) break;
        h[i] = h[w];
        i = w;
    }
    h[i] = cur;
}

static inline void sbp_ppcnn_heap_push(sbp_ppcnn_cand_t *h, uint32_t *count,
                                       uint32_t cap, uint32_t tok_id, int64_t score) {
    sbp_ppcnn_cand_t c = { tok_id, score };
    uint32_t n = *count;
    if (n < cap) {
        uint32_t i = n;
        *count = n + 1u;
        while (i > 0u) {
            uint32_t p = (i - 1u) >> 1;
            if (!sbp_ppcnn_cand_better(h[p], c)) break;
            h[i] = h[p];
            i = p;
        }
        h[i] = c;
    } else if (sbp_ppcnn_cand_better(c, h[0])) {
        h[0] = c;
        sbp_ppcnn_heap_sift_down(h, cap, 0u);
    }
}

/* Pure-integer O(V + M log K) top-K selection over scores[vocab_size] using an
 * AVX2 4x int64 fast-skip min-heap (handles K up to 8192 in <0.2 ms, 0-LSB deterministic). */
static inline uint32_t sbp_ppcnn_select_top_k(const int64_t *scores, uint32_t vocab_size,
                                              sbp_ppcnn_cand_t *top_out, uint32_t k_cap) {
    if (!scores || !top_out || vocab_size == 0u || k_cap == 0u) return 0u;
    if (k_cap > vocab_size) k_cap = vocab_size;
    uint32_t count = 0u;
    uint32_t v = 0u;
    for (; v < vocab_size && count < k_cap; ++v) {
        sbp_ppcnn_heap_push(top_out, &count, k_cap, v, scores[v]);
    }
#if defined(__AVX2__)
    for (; v + 4u <= vocab_size; v += 4u) {
        __m256i vs = _mm256_loadu_si256((const __m256i *)(const void *)(scores + v));
        __m256i vf = _mm256_set1_epi64x(top_out[0].score);
        /* Note: scores[v] == top_out[0].score cannot beat top_out[0] since v > top_out[0].tok_id */
        __m256i gt = _mm256_cmpgt_epi64(vs, vf);
        int mask = _mm256_movemask_pd(_mm256_castsi256_pd(gt));
        if (mask == 0) continue;
        while (mask) {
            uint32_t lane = (uint32_t)__builtin_ctz((unsigned)mask);
            sbp_ppcnn_heap_push(top_out, &count, k_cap, v + lane, scores[v + lane]);
            mask &= mask - 1;
        }
    }
#endif
    for (; v < vocab_size; ++v) {
        sbp_ppcnn_heap_push(top_out, &count, k_cap, v, scores[v]);
    }
    /* Heapsort min-heap in-place into strictly descending order */
    for (uint32_t end = count; end > 1u; --end) {
        sbp_ppcnn_cand_t worst = top_out[0];
        top_out[0] = top_out[end - 1u];
        top_out[end - 1u] = worst;
        sbp_ppcnn_heap_sift_down(top_out, end - 1u, 0u);
    }
    return count;
}

/* ========================================================================= */
/* 5. Radix KV Session Persistence for Learned PP-CNN Config                 */
/* ========================================================================= */

/* Export learned session CNN config into a compact Radix KV cache payload.
 * Normalizes 64-bit blk_salience into pure 32-bit range [0, 1<<20] so
 * sbp_radix_kv.h stays strictly 32-bit integer. */
static inline void sbp_ppcnn_export_cfg(const sbp_ppcnn_t *st, uint32_t session_id,
                                        sbp_radix_cnn_cfg_t *out) {
    memset(out, 0, sizeof(*out));
    out->valid         = 1u;
    out->session_id    = session_id;
    out->hidden_dim    = (uint16_t)st->hidden_dim;
    out->n_blocks      = (uint16_t)st->n_blocks;
    out->k_active_blks = (uint16_t)st->k_active_blks;
    out->shortlist_k   = (uint16_t)st->shortlist_k;
    out->shortlist_max = (uint16_t)st->shortlist_max;
    out->cut_q8        = (uint16_t)st->cut_q8;
    out->pp_steps      = st->pp_steps;
    out->pp_updates    = st->pp_updates;
    for (uint32_t s = 0u; s < SBP_PPCNN_TAPS && s < SBP_RADIX_CNN_TAPS; ++s) {
        out->w_time[s] = (int16_t)sbp_ppcnn_clamp_i32(st->w_time[s], -32767, 32767);
        out->w_emb[s]  = (int16_t)sbp_ppcnn_clamp_i32(st->w_emb[s],  -32767, 32767);
    }
    int64_t max_sal = 1;
    uint32_t nb = (st->n_blocks < SBP_RADIX_CNN_MAX_BLK) ? st->n_blocks : SBP_RADIX_CNN_MAX_BLK;
    for (uint32_t b = 0u; b < nb; ++b) {
        if (st->blk_salience[b] > max_sal) max_sal = st->blk_salience[b];
    }
    for (uint32_t b = 0u; b < nb; ++b) {
        out->w_ch3[b][0]    = (int16_t)sbp_ppcnn_clamp_i32(st->w_ch3[b][0], -32767, 32767);
        out->w_ch3[b][1]    = (int16_t)sbp_ppcnn_clamp_i32(st->w_ch3[b][1], -32767, 32767);
        out->w_ch3[b][2]    = (int16_t)sbp_ppcnn_clamp_i32(st->w_ch3[b][2], -32767, 32767);
        int64_t sal_n       = (st->blk_salience[b] > 0) ? ((st->blk_salience[b] << 20) / max_sal) : 0;
        out->blk_salience[b]= (int32_t)sal_n;
        out->blk_gain_q8[b] = (int16_t)sbp_ppcnn_clamp_i32(st->blk_gain_q8[b], -32767, 32767);
        out->active_blks[b] = (uint8_t)st->active_blks[b];
    }
}

/* Import a cached session CNN config from a Radix KV node into st. */
static inline int32_t sbp_ppcnn_import_cfg(sbp_ppcnn_t *st, const sbp_radix_cnn_cfg_t *cfg) {
    if (!st || !cfg || !cfg->valid || cfg->n_blocks == 0u || cfg->n_blocks > SBP_PPCNN_MAX_BLK)
        return 0;
    st->hidden_dim    = (uint32_t)cfg->hidden_dim;
    st->n_blocks      = (uint32_t)cfg->n_blocks;
    st->k_active_blks = (cfg->k_active_blks > 0u && cfg->k_active_blks <= cfg->n_blocks)
                      ? (uint32_t)cfg->k_active_blks : st->n_blocks;
    st->shortlist_k   = (uint32_t)cfg->shortlist_k;
    st->shortlist_max = (cfg->shortlist_max > 0u) ? (uint32_t)cfg->shortlist_max : (uint32_t)cfg->shortlist_k;
    st->shortlist_min = (st->shortlist_max == 0u) ? 0u : ((st->shortlist_max < 128u) ? st->shortlist_max : 128u);
    st->cut_q8        = (cfg->cut_q8 > 0u) ? (uint32_t)cfg->cut_q8 : 136u;
    st->pp_steps      = cfg->pp_steps;
    st->pp_updates    = cfg->pp_updates;
    for (uint32_t s = 0u; s < SBP_PPCNN_TAPS && s < SBP_RADIX_CNN_TAPS; ++s) {
        st->w_time[s] = (int32_t)cfg->w_time[s];
        st->w_emb[s]  = (int32_t)cfg->w_emb[s];
    }
    for (uint32_t b = 0u; b < st->n_blocks; ++b) {
        st->w_ch3[b][0]    = (int32_t)cfg->w_ch3[b][0];
        st->w_ch3[b][1]    = (int32_t)cfg->w_ch3[b][1];
        st->w_ch3[b][2]    = (int32_t)cfg->w_ch3[b][2];
        st->blk_salience[b]= (int64_t)cfg->blk_salience[b];
        st->blk_gain_q8[b] = (int32_t)cfg->blk_gain_q8[b];
        st->active_blks[b] = (uint32_t)cfg->active_blks[b];
    }
    return 1;
}

/* Encode raw prompt text with the Fractal CNN Tokenizer (sbp_fractal_tok.h + sbp_ftok_cnn.h)
 * and fold its byte-level dilated 1D SBP CNN features into per-token sbp_ftok_t descriptors
 * aligned to the n_prompt model tokens. Pure integer, zero malloc, zero float. */
static inline size_t sbp_ppcnn_tokenize_prompt(const char *prompt_text,
                                               const uint32_t *prompt_ids,
                                               size_t n_prompt,
                                               sbp_ftok_t *ftok_raw_buf,
                                               sbp_ftok_t *ftok_cnn_buf,
                                               size_t byte_cap,
                                               sbp_ftok_t *tok_ftok_out,
                                               uint8_t *tok_polar8_out) {
    if (!prompt_text || !ftok_raw_buf || !ftok_cnn_buf || byte_cap == 0u) return 0u;
    size_t text_len = strlen(prompt_text);
    size_t nf = sbp_ftok_encode_text(prompt_text, text_len, ftok_raw_buf, byte_cap);
    if (nf == 0u) return 0u;
    sbp_fcnn_forward(ftok_raw_buf, ftok_cnn_buf, nf, 2u, 4u);

    /* Align byte-level dilated CNN outputs onto the n_prompt model token spans */
    if (tok_ftok_out && n_prompt > 0u) {
        for (size_t p = 0u; p < n_prompt; ++p) {
            size_t b0 = (p * nf) / n_prompt;
            size_t b1 = ((p + 1u) * nf) / n_prompt;
            if (b1 <= b0) b1 = (b0 + 1u <= nf) ? (b0 + 1u) : nf;
            /* Representative token sits at the end of its causal span (sees full word context) */
            sbp_ftok_t rep = ftok_cnn_buf[b1 - 1u];
            if (prompt_ids) rep.path = prompt_ids[p];
            tok_ftok_out[p] = rep;
            if (tok_polar8_out) tok_polar8_out[p] = sbp_fcnn_pack_polar8(rep);
        }
    }
    return nf;
}

/* Override the most recently pushed ring slot's fractal token with the real
 * CNN-tokenizer feature from sbp_ppcnn_tokenize_prompt (preserving role phase & content). */
static inline void sbp_ppcnn_attach_ftok(sbp_ppcnn_t *st, sbp_ftok_t ftok_from_cnn) {
    if (!st || st->seq_len == 0u) return;
    uint32_t slot = (st->seq_len - 1u) & (SBP_PPCNN_WIN - 1u);
    st->ftok_in[slot]  = ftok_from_cnn;
    st->ftok_out[slot] = ftok_from_cnn;
}

/* Pack one 32-element SBP4 block into a 12-byte ternary-peel sbp_oracle_blk_t.
 *   - nib_disp[i] in [-7, +7] scaled x18 -> [-126, +126]
 *   - thresh_nib in [1..7] peels |d| < thresh_nib to 0
 *   - scale_r stores exact SBP16 block scale displacement (bs - 0x8000 <= 32765) */
static inline sbp_oracle_blk_t sbp_ppcnn_pack_sbp4_oracle(const uint8_t qs[16],
                                                          int16_t sbp16_hdr,
                                                          int32_t thresh_nib) {
    sbp_oracle_blk_t ob;
    memset(&ob, 0, sizeof(ob));
    uint16_t bs = (uint16_t)sbp16_hdr;
    if (bs <= 0x8000u || bs >= 0xFFFEu) return ob;
    int8_t w8[32];
    int32_t kept_sum = 0, kept_cnt = 0;
    for (uint32_t i = 0u; i < 16u; ++i) {
        uint8_t byte = qs[i];
        uint8_t n0 = (uint8_t)(byte & 0x0Fu);
        uint8_t n1 = (uint8_t)(byte >> 4);
        int32_t d0 = (n0 >= 8u) ? (int32_t)(n0 - 8u) : -(int32_t)(7u - n0);
        int32_t d1 = (n1 >= 8u) ? (int32_t)(n1 - 8u) : -(int32_t)(7u - n1);
        w8[i * 2u]      = (int8_t)(d0 * 18);
        w8[i * 2u + 1u] = (int8_t)(d1 * 18);
        int32_t a0 = (d0 < 0) ? -d0 : d0;
        int32_t a1 = (d1 < 0) ? -d1 : d1;
        if (a0 >= thresh_nib) { kept_sum += a0 * 18; kept_cnt++; }
        if (a1 >= thresh_nib) { kept_sum += a1 * 18; kept_cnt++; }
    }
    ob = sbp_oracle_pack_i8_blk(w8, 32u, thresh_nib * 18);
    ob.scale_r = (int16_t)(bs - 0x8000u);
    ob.c255 = (uint8_t)sbp_oracle_c255_clamp(
        (kept_cnt > 0) ? ((kept_sum * 255) / (kept_cnt * 126)) : 0);
    return ob;
}

/* Pack one 32-element P09L-rebased SBP4 block (hdr_pack(base_id, s_off)) into
 * a 12-byte ternary-peel sbp_oracle_blk_t, preserving the exact 16-bit P09L
 * rebased header (4-bit N06 base_id + 12-bit s_off) inside ob.scale_r. */
static inline sbp_oracle_blk_t sbp_ppcnn_pack_sbp4_p09l_oracle(const uint8_t qs[16],
                                                               int16_t p09l_hdr,
                                                               int32_t thresh_nib) {
    sbp_oracle_blk_t ob;
    memset(&ob, 0, sizeof(ob));
    uint32_t soff = (uint32_t)(uint16_t)p09l_hdr & 0x0FFFu;
    if (soff == 0u) return ob;
    int8_t w8[32];
    int32_t kept_sum = 0, kept_cnt = 0;
    for (uint32_t i = 0u; i < 16u; ++i) {
        uint8_t byte = qs[i];
        uint8_t n0 = (uint8_t)(byte & 0x0Fu);
        uint8_t n1 = (uint8_t)(byte >> 4);
        int32_t d0 = (n0 >= 8u) ? (int32_t)(n0 - 8u) : -(int32_t)(7u - n0);
        int32_t d1 = (n1 >= 8u) ? (int32_t)(n1 - 8u) : -(int32_t)(7u - n1);
        w8[i * 2u]      = (int8_t)(d0 * 18);
        w8[i * 2u + 1u] = (int8_t)(d1 * 18);
        int32_t a0 = (d0 < 0) ? -d0 : d0;
        int32_t a1 = (d1 < 0) ? -d1 : d1;
        if (a0 >= thresh_nib) { kept_sum += a0 * 18; kept_cnt++; }
        if (a1 >= thresh_nib) { kept_sum += a1 * 18; kept_cnt++; }
    }
    ob = sbp_oracle_pack_i8_blk(w8, 32u, thresh_nib * 18);
    ob.scale_r = p09l_hdr;
    ob.c255 = (uint8_t)sbp_oracle_c255_clamp(
        (kept_cnt > 0) ? ((kept_sum * 255) / (kept_cnt * 126)) : 0);
    return ob;
}

/* Quantize 32 int32 displacements into 32 int8 activations + per-block scale shift
 * for exact pure-integer feeding into sbp_oracle_dot_blk_i8 (zero float). */
static inline int32_t sbp_ppcnn_quant_blk_i8(const int32_t *x32, int8_t *out_i8) {
    int32_t max_abs = 0;
    for (uint32_t i = 0u; i < 32u; ++i) {
        int32_t av = (x32[i] < 0) ? -x32[i] : x32[i];
        if (av > max_abs) max_abs = av;
    }
    if (max_abs == 0) {
        memset(out_i8, 0, 32u);
        return 0;
    }
    int32_t div = (max_abs + 126) / 127;
    if (div < 1) div = 1;
    int32_t half = div >> 1;
    for (uint32_t i = 0u; i < 32u; ++i) {
        int32_t v = x32[i];
        int32_t q = (v >= 0) ? ((v + half) / div) : -((-v + half) / div);
        out_i8[i] = (int8_t)sbp_ppcnn_clamp_i32(q, -127, 127);
    }
    return div;
}

/* Save current session CNN config onto Radix KV prefix node toks[0..len-1]. */
static inline int32_t sbp_ppcnn_save_to_radix(const sbp_ppcnn_t *st,
                                              sbp_radix_node_t *root,
                                              const int32_t *toks,
                                              size_t len,
                                              uint32_t session_id) {
    sbp_radix_cnn_cfg_t cfg;
    sbp_ppcnn_export_cfg(st, session_id, &cfg);
    return sbp_radix_store_cnn_cfg(root, toks, len, &cfg);
}

/* Restore deepest matching session CNN config from Radix KV cache along toks[0..len-1]. */
static inline int32_t sbp_ppcnn_load_from_radix(sbp_ppcnn_t *st,
                                                sbp_radix_node_t *root,
                                                const int32_t *toks,
                                                size_t len,
                                                size_t *matched_len_out,
                                                uint32_t *session_id_out) {
    sbp_radix_cnn_cfg_t cfg;
    if (!sbp_radix_lookup_cnn_cfg(root, toks, len, &cfg, matched_len_out)) return 0;
    if (session_id_out) *session_id_out = cfg.session_id;
    return sbp_ppcnn_import_cfg(st, &cfg);
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_PP_CNN_LOGIT_H */
