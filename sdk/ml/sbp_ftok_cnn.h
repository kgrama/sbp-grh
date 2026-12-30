/*
 * sbp_ftok_cnn.h — C translation of extracted P07Q_FractalCNNTokenizer.ml
 *
 * Exact 1:1 mirror of engine/P07Q_FractalCNNTokenizer.v:
 *   - fcnn_vadd        -> P00F_TwoReadings.vadd (reuses sbp_vadd)
 *   - fcnn_same_span   -> d_cut < nbr.depth
 *   - fcnn_masked_tap  -> boundary-masked vadd (0 across breaks)
 *   - fcnn_apply_disp  -> finite SBP8 [2, 253] update, preserves structure
 *   - fcnn_rf          -> 1 + (k - 1) * (2^n - 1)  (rf(4,2) = 16)
 *   - fcnn_turn        -> uniform wrap-free phase rotation mod 256
 *
 * Zero float, zero double, zero libm, zero malloc.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_FTOK_CNN_H
#define SBP_FTOK_CNN_H

#include "sbp_ai_kernel.h"
#include "sbp_fractal_tok.h"

#ifdef __cplusplus
extern "C" {
#endif

static inline int32_t sbp_fcnn_vadd(int32_t mp_pos, int32_t a, int32_t b_eff, int32_t cin) {
    return sbp_vadd(mp_pos, a, b_eff, cin);
}

static inline int sbp_fcnn_same_span(uint8_t d_cut, sbp_ftok_t nbr) {
    return d_cut < nbr.depth;
}

static inline int32_t sbp_fcnn_masked_tap(int32_t mp_pos, uint8_t d_cut,
                                          sbp_ftok_t center, sbp_ftok_t nbr, int32_t cin) {
    if (sbp_fcnn_same_span(d_cut, nbr)) {
        return sbp_vadd(mp_pos, (int32_t)center.content, (int32_t)nbr.content, cin);
    }
    return 0;
}

static inline sbp_ftok_t sbp_fcnn_apply_disp(sbp_ftok_t t, int32_t disp) {
    sbp_ftok_t out = t;
    out.content = sbp8_tr_from_disp(disp);
    return out;
}

static inline int32_t sbp_fcnn_rf(uint32_t n_layers, int32_t k) {
    return 1 + (k - 1) * ((1 << n_layers) - 1);
}

static inline sbp_ftok_t sbp_fcnn_turn(uint8_t dth, sbp_ftok_t t) {
    t.phase = (uint8_t)((t.phase + dth) & 0xFFu);
    return t;
}

/* Multi-scale dilated boundary-masked 1D SBP CNN pass (dilations 1, 2, 4, 8).
 * Strictly uses sbp_fcnn_masked_tap (P00F vadd) and keeps every output word
 * in finite SBP8 [2, 253] with all structure fields preserved verbatim. */
static inline void sbp_fcnn_forward(const sbp_ftok_t *in, sbp_ftok_t *out,
                                    size_t n, uint8_t d_cut, uint32_t n_layers) {
    const int32_t mp = 128; /* SBP8 msb */
    for (size_t i = 0u; i < n; ++i) {
        int32_t acc = (int32_t)in[i].content - 192; /* center disp from ONE */
        int32_t taps = 1;
        for (uint32_t l = 0u; l < n_layers; ++l) {
            size_t d = (size_t)1u << l;
            if (i >= d && sbp_fcnn_same_span(d_cut, in[i - d])) {
                int32_t a = (int32_t)in[i].content, b = (int32_t)in[i - d].content;
                int32_t cin = (int32_t)((~(a | b) & mp) != 0) |
                              ((int32_t)(((a ^ b) & mp) != 0) & (int32_t)((a + b) >= (mp << 1)));
                int32_t w = sbp_fcnn_masked_tap(mp, d_cut, in[i], in[i - d], cin);
                acc += (w - mp);
                taps++;
            }
        }
        out[i] = sbp_fcnn_apply_disp(in[i], acc / taps);
    }
}

/* Boundary-masked multi-scale fractal key at dilation scale s (0=unigram, 1=d=1, 2=d=2, 3=d=4, 4=d=8).
 * Strictly respects fcnn_same_span so bytes behind a word/section break never pollute the key. */
static inline uint32_t sbp_fcnn_scale_key(const sbp_ftok_t *in, size_t pos,
                                          uint8_t d_cut, uint32_t scale, uint32_t tab_mask) {
    uint32_t h = ((uint32_t)in[pos].content * 131u) ^ ((uint32_t)in[pos].phase * 17u);
    if (scale > 0u) {
        size_t d_max = (size_t)1u << (scale - 1u);
        for (size_t d = 1u; d <= d_max && pos >= d; ++d) {
            if (!sbp_fcnn_same_span(d_cut, in[pos - d])) break;
            h = (h * 131u) ^ (uint32_t)in[pos - d].content ^ ((uint32_t)d << 5);
        }
    }
    return h & tab_mask;
}

/* Pack a fractal token into one Polar8 byte: (4-bit radial content << 4) | (4-bit role phase). */
static inline uint8_t sbp_fcnn_pack_polar8(sbp_ftok_t t) {
    uint8_t rho   = (uint8_t)((t.content >> 4) & 0x0Fu);
    uint8_t theta = (uint8_t)((t.phase >> 4) & 0x0Fu);
    return (uint8_t)((rho << 4) | theta);
}

/* Boundary-masked multi-scale Polar8 fractal key (1 byte/token carries both rho & theta). */
static inline uint32_t sbp_fcnn_polar8_key(const sbp_ftok_t *in, size_t pos,
                                           uint8_t d_cut, uint32_t scale, uint32_t tab_mask) {
    uint32_t h = (uint32_t)sbp_fcnn_pack_polar8(in[pos]) * 131u;
    if (scale > 0u) {
        size_t d_max = (size_t)1u << (scale - 1u);
        for (size_t d = 1u; d <= d_max && pos >= d; ++d) {
            if (!sbp_fcnn_same_span(d_cut, in[pos - d])) break;
            h = (h * 131u) ^ (uint32_t)sbp_fcnn_pack_polar8(in[pos - d]) ^ ((uint32_t)d << 5);
        }
    }
    return h & tab_mask;
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_FTOK_CNN_H */
