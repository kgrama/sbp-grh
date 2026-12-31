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
    size_t i = 0u;
#if defined(__AVX2__)
    if (in != out && n_layers <= 6u) {
        size_t max_d = (n_layers > 0u) ? ((size_t)1u << (n_layers - 1u)) : 0u;
        size_t pre   = (max_d < n) ? max_d : n;
        for (; i < pre; ++i) {
            int32_t acc = (int32_t)in[i].content - 192;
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
        const __m256i v_mp      = _mm256_set1_epi32(128);
        const __m256i v_one     = _mm256_set1_epi32(192);
        const __m256i v_2mp_m1  = _mm256_set1_epi32(255);
        const __m256i v_ff      = _mm256_set1_epi32(0xFF);
        const __m256i v_dcut    = _mm256_set1_epi32((int32_t)d_cut);
        const __m256i v_zero    = _mm256_setzero_si256();
        const __m256i v_ones    = _mm256_set1_epi32(1);
        const __m256i v_lo_d    = _mm256_set1_epi32(-125);
        const __m256i v_hi_d    = _mm256_set1_epi32(125);
        /* Exact Barrett/magic multipliers ceil(2^16 / t) for t = 1..7 (|acc| <= 1728) */
        const __m256i v_rcp     = _mm256_setr_epi32(0, 65536, 32768, 21846, 16384, 13108, 10923, 9363);
        const __m256i v_clear_c = _mm256_setr_epi32((int)0xFF00FFFFu, -1, (int)0xFF00FFFFu, -1,
                                                    (int)0xFF00FFFFu, -1, (int)0xFF00FFFFu, -1);
        for (; i + 8u <= n; i += 8u) {
            __m256i t0 = _mm256_loadu_si256((const __m256i *)(const void *)(in + i));
            __m256i t1 = _mm256_loadu_si256((const __m256i *)(const void *)(in + i + 4u));
            __m256i cw = _mm256_permute4x64_epi64(
                _mm256_castps_si256(_mm256_shuffle_ps(_mm256_castsi256_ps(t0),
                                                      _mm256_castsi256_ps(t1), 0x88)), 0xD8);
            __m256i va    = _mm256_and_si256(_mm256_srli_epi32(cw, 16), v_ff);
            __m256i v_acc = _mm256_sub_epi32(va, v_one);
            __m256i v_tap = v_ones;
            for (uint32_t l = 0u; l < n_layers; ++l) {
                size_t d = (size_t)1u << l;
                __m256i n0 = _mm256_loadu_si256((const __m256i *)(const void *)(in + i - d));
                __m256i n1 = _mm256_loadu_si256((const __m256i *)(const void *)(in + i - d + 4u));
                __m256i nw = _mm256_permute4x64_epi64(
                    _mm256_castps_si256(_mm256_shuffle_ps(_mm256_castsi256_ps(n0),
                                                          _mm256_castsi256_ps(n1), 0x88)), 0xD8);
                __m256i ndepth = _mm256_and_si256(nw, v_ff);
                __m256i vmask  = _mm256_cmpgt_epi32(ndepth, v_dcut);
                __m256i vb     = _mm256_and_si256(_mm256_srli_epi32(nw, 16), v_ff);
                __m256i sneg   = _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_or_si256(va, vb), v_mp), v_zero);
                __m256i mixed  = _mm256_cmpgt_epi32(_mm256_and_si256(_mm256_xor_si256(va, vb), v_mp), v_zero);
                __m256i carry  = _mm256_cmpgt_epi32(_mm256_add_epi32(va, vb), v_2mp_m1);
                __m256i vcin   = _mm256_srli_epi32(_mm256_or_si256(sneg, _mm256_and_si256(mixed, carry)), 31);
                /* w - mp = (a + b - mp + cin) - mp = a + b - 2*mp + cin */
                __m256i vterm  = _mm256_and_si256(
                    _mm256_add_epi32(_mm256_sub_epi32(_mm256_add_epi32(va, vb), _mm256_slli_epi32(v_mp, 1)), vcin),
                    vmask);
                v_acc = _mm256_add_epi32(v_acc, vterm);
                v_tap = _mm256_sub_epi32(v_tap, vmask);
            }
            /* Exact signed truncating division acc / taps via multiply-shift */
            __m256i vmul  = _mm256_permutevar8x32_epi32(v_rcp, v_tap);
            __m256i vqabs = _mm256_srli_epi32(_mm256_mullo_epi32(_mm256_abs_epi32(v_acc), vmul), 16);
            __m256i vdisp = _mm256_sign_epi32(vqabs, v_acc);
            vdisp = _mm256_max_epi32(v_lo_d, _mm256_min_epi32(v_hi_d, vdisp));
            __m256i vneg  = _mm256_cmpgt_epi32(v_zero, vdisp);
            __m256i vnewc = _mm256_slli_epi32(_mm256_add_epi32(_mm256_add_epi32(vdisp, v_mp), vneg), 16);
            __m256i vcp   = _mm256_permute4x64_epi64(vnewc, 0xD8);
            __m256i out0  = _mm256_or_si256(_mm256_and_si256(t0, v_clear_c), _mm256_unpacklo_epi32(vcp, v_zero));
            __m256i out1  = _mm256_or_si256(_mm256_and_si256(t1, v_clear_c), _mm256_unpackhi_epi32(vcp, v_zero));
            _mm256_storeu_si256((__m256i *)(void *)(out + i), out0);
            _mm256_storeu_si256((__m256i *)(void *)(out + i + 4u), out1);
        }
    }
#endif
    for (; i < n; ++i) {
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
