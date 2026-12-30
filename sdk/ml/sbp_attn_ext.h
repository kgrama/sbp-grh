/*
 * sbp_attn_ext.h — Attention sinks, clamped SwiGLU, partial RoPE & top-K slots
 * Pure 32-bit int / SBP16, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_ATTN_EXT_H
#define SBP_ATTN_EXT_H

#include <stdint.h>
#include "sbp_ml.h"
#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

/* 1. Attention-sink softmax (SBP16, verified P07B mirror-safe accumulation, 0 exp()) */
static inline void sbp_softmax_sink_sbp16(const uint16_t *scores, uint16_t sink_score,
                                          uint16_t *probs, uint32_t n, int32_t *beta) {
    if (n == 0u) return;
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t max_w = (uint32_t)sink_score;
    for (uint32_t i = 0u; i < n; i++) if (scores[i] > max_w) max_w = scores[i];
    uint32_t sd = sbp_ai_softmax_shift(&f, (uint32_t)sink_score, max_w);
    uint32_t sg = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sd);
    if (sg < f.msb || sg > f.top) sg = 0u;
    uint32_t sum_off = sbp_ai_softmax_accum(&f, f.msb, sg, beta);
    for (uint32_t i = 0u; i < n; i++) {
        uint32_t d = sbp_ai_softmax_shift(&f, (uint32_t)scores[i], max_w);
        uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)d);
        if (g < f.msb || g > f.top) g = 0u;
        probs[i] = (uint16_t)g;
        sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
    }
    uint32_t sum_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sum_off);
    for (uint32_t i = 0u; i < n; i++) {
        probs[i] = (uint16_t)sbp_ai_softmax_norm(&f, (uint32_t)probs[i], sum_geo, beta);
    }
}

/* 2. Clamped SwiGLU with mirror-safe +1 offset residual gate in SBP16 */
static inline uint16_t sbp_clamp_sbp16(uint16_t x, uint16_t lo, uint16_t hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}
static inline uint16_t sbp_clamped_swiglu_sbp16(uint16_t x, uint16_t g,
                                                uint16_t g_lo, uint16_t g_hi,
                                                uint16_t x_lo, uint16_t x_hi,
                                                int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint16_t gc = sbp_clamp_sbp16(g, g_lo, g_hi);
    uint16_t xc = sbp_clamp_sbp16(x, x_lo, x_hi);
    uint16_t sg = sbp_ml_silu_sbp16(gc, beta);
    if (sbp_ai_is_sentinel(&f, (uint32_t)sg) || sg == f.msb) return (uint16_t)f.msb;
    uint32_t xp1 = sbp_ai_lin_add(&f, (uint32_t)xc, f.msb + 1u, beta);
    uint32_t sg_mag = (sg < f.msb) ? (f.mask - sg) : sg;
    if (sg_mag > f.top - f.gap) sg_mag = f.top - f.gap;
    uint32_t sg_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sg_mag);
    uint32_t res = sbp_k_scale_signed_geo(&f, xp1, sg_geo, beta);
    if (res == f.msb || sbp_ai_is_sentinel(&f, res)) return (uint16_t)res;
    return (uint16_t)((sg < f.msb) ? (f.mask - res) : res);
}

/* 3. Partial RoPE pairing helpers (split-half NEOX/MROPE vs adjacent NORM) */
static inline int32_t sbp_rope_split_half_partner(int32_t n_rot, int32_t j) {
    return j + (n_rot >> 1);
}
static inline int32_t sbp_rope_is_tail(int32_t n_rot, int32_t idx) {
    return (idx >= n_rot) ? 1 : 0;
}

/* 4. m3 Top-K residual correction slot indexing (K=4 for <=3 bpw, K=1 otherwise) */
static inline int32_t sbp_corr_k_for_bpw(int32_t bpw) { return (bpw <= 3) ? 4 : 1; }
static inline int32_t sbp_corr_slot_idx(int32_t k, int32_t row, int32_t j) { return row * k + j; }

#ifdef __cplusplus
}
#endif
#endif /* SBP_ATTN_EXT_H */
