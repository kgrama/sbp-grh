/*
 * sbp_attn_ext.h — Attention sinks, clamped SwiGLU, partial RoPE & m3 top-K slots
 * Extracted from PTLF (ptlf_attn_sinks_glu.v, ptlf_rope_partial.v, ptlf_m3_top4.v).
 * Pure 32-bit int / SBP16, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_ATTN_EXT_H
#define SBP_ATTN_EXT_H

#include <stdint.h>
#include "sbp_ml.h"

#ifdef __cplusplus
extern "C" {
#endif

/* 1. Attention-sink softmax (SBP16, P00F direct dual-reading, 0 exp()) */
static inline void sbp_softmax_sink_sbp16(const uint16_t *scores, uint16_t sink_score,
                                          uint16_t *probs, uint32_t n, int32_t *beta) {
    if (n == 0u) return;
    uint16_t max_w = sink_score;
    for (uint32_t i = 0u; i < n; i++) if (scores[i] > max_w) max_w = scores[i];
    uint16_t sd = sbp_ml_sbp16_sub(sink_score, max_w, beta);
    uint32_t sum_off = sbp_ml_switch_off_to_geo(SBP_ML_SBP16_MSB, SBP_ML_SBP16_ONE,
                                                SBP_ML_SBP16_MSB, SBP_ML_SBP16_MASK,
                                                SBP_ML_SBP16_Q, sd, beta);
    for (uint32_t i = 0u; i < n; i++) {
        uint16_t d = sbp_ml_sbp16_sub(scores[i], max_w, beta);
        uint32_t g = sbp_ml_switch_off_to_geo(SBP_ML_SBP16_MSB, SBP_ML_SBP16_ONE,
                                              SBP_ML_SBP16_MSB, SBP_ML_SBP16_MASK,
                                              SBP_ML_SBP16_Q, d, beta);
        probs[i] = (uint16_t)g;
        sum_off = sbp_ml_sbp16_add((uint16_t)sum_off, (uint16_t)g, beta);
    }
    uint32_t sum_geo = sbp_ml_switch_off_to_geo(SBP_ML_SBP16_MSB, SBP_ML_SBP16_ONE,
                                                SBP_ML_SBP16_MSB, SBP_ML_SBP16_MASK,
                                                SBP_ML_SBP16_Q, sum_off, beta);
    for (uint32_t i = 0u; i < n; i++) {
        probs[i] = sbp_ml_sbp16_div(probs[i], (uint16_t)sum_geo, beta);
    }
}

/* 2. Clamped SwiGLU with +1 residual gate in SBP16 */
static inline uint16_t sbp_clamp_sbp16(uint16_t x, uint16_t lo, uint16_t hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}
static inline uint16_t sbp_clamped_swiglu_sbp16(uint16_t x, uint16_t g,
                                                uint16_t g_lo, uint16_t g_hi,
                                                uint16_t x_lo, uint16_t x_hi,
                                                int32_t *beta) {
    uint16_t gc = sbp_clamp_sbp16(g, g_lo, g_hi);
    uint16_t xc = sbp_clamp_sbp16(x, x_lo, x_hi);
    uint16_t sg = sbp_ml_silu_sbp16(gc, beta);
    uint16_t xp1 = sbp_ml_sbp16_add(xc, (uint16_t)SBP_ML_SBP16_ONE, beta);
    return sbp_ml_sbp16_mul(sg, xp1, beta);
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
