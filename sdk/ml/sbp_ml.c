/*
 * sbp_ml.c — SBP-ML SDK: Pure uint32_t / int32_t AI & ML Implementation
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Strictly zero uint64_t, zero int64_t, zero float, zero double, zero LUTs.
 */
#include "sbp_ml.h"
#include "sbp_ai_cylinders.h"

#if defined(__AVX2__)
#include <immintrin.h>
static inline int32_t sbp_ml_hsum_i32_avx2(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s  = _mm_add_epi32(lo, hi);
    s = _mm_add_epi32(s, _mm_shuffle_epi32(s, _MM_SHUFFLE(1, 0, 3, 2)));
    s = _mm_add_epi32(s, _mm_shuffle_epi32(s, _MM_SHUFFLE(2, 3, 0, 1)));
    return _mm_cvtsi128_si32(s);
}
static inline uint8_t sbp_ml_hmax_u8_avx2(__m256i v) {
    __m128i m = _mm_max_epu8(_mm256_castsi256_si128(v), _mm256_extracti128_si256(v, 1));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 8));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 4));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 2));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 1));
    return (uint8_t)_mm_cvtsi128_si32(m);
}
static inline uint16_t sbp_ml_hmax_u16_avx2(__m256i v) {
    __m128i m = _mm_max_epu16(_mm256_castsi256_si128(v), _mm256_extracti128_si256(v, 1));
    m = _mm_max_epu16(m, _mm_srli_si128(m, 8));
    m = _mm_max_epu16(m, _mm_srli_si128(m, 4));
    m = _mm_max_epu16(m, _mm_srli_si128(m, 2));
    return (uint16_t)_mm_cvtsi128_si32(m);
}
#elif defined(__wasm_simd128__)
#include <wasm_simd128.h>
#endif

/* ========================================================================= */
/* Internal helpers                                                          */
/* ========================================================================= */

static inline uint32_t sbp_ml_gate_sig8(uint8_t x) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    uint32_t off_w = SBP_ML_SBP8_MSB + ((uint32_t)x >> 2);
    return sbp_ai_off_to_geo(&f, off_w);
}
static inline uint32_t sbp_ml_gate_sig16(uint16_t x) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t off_w = SBP_ML_SBP16_MSB + ((uint32_t)x >> 2);
    return sbp_ai_off_to_geo(&f, off_w);
}

/* ========================================================================= */
/* 2. Per-Format Scalar Ops                                                  */
/* ========================================================================= */

/* Polar8 (4:4) */
uint8_t sbp_ml_p8_44_mul(uint8_t a, uint8_t b, int32_t *beta) {
    sbp_ml_res_t rr = sbp_ml_geo_mul(SBP_ML_P8_44_R_MID, 0u, SBP_ML_P8_44_R_MAX,
                                     SBP_ML_P8_44_R_HALF,
                                     sbp_ml_p8_44_rho(a), sbp_ml_p8_44_rho(b));
    if (beta) *beta += rr.beta;
    uint32_t t = sbp_ml_ang_add(SBP_ML_P8_44_T_MASK,
                                sbp_ml_p8_44_theta(a), sbp_ml_p8_44_theta(b));
    return sbp_ml_p8_44_pack(rr.word, t);
}

uint8_t sbp_ml_p8_44_div(uint8_t a, uint8_t b, int32_t *beta) {
    sbp_ml_res_t rr = sbp_ml_geo_div(SBP_ML_P8_44_R_MID, 0u, SBP_ML_P8_44_R_MAX,
                                     SBP_ML_P8_44_R_HALF,
                                     sbp_ml_p8_44_rho(a), sbp_ml_p8_44_rho(b));
    if (beta) *beta += rr.beta;
    uint32_t t = sbp_ml_ang_sub(SBP_ML_P8_44_T_MASK,
                                sbp_ml_p8_44_theta(a), sbp_ml_p8_44_theta(b));
    return sbp_ml_p8_44_pack(rr.word, t);
}

uint8_t sbp_ml_p8_44_conj(uint8_t a) {
    return sbp_ml_p8_44_pack(sbp_ml_p8_44_rho(a),
                             sbp_ml_ang_conj(SBP_ML_P8_44_T_MASK, sbp_ml_p8_44_theta(a)));
}

uint8_t sbp_ml_p8_44_neg(uint8_t a) {
    return (uint8_t)(a ^ 0x08u);
}

uint8_t sbp_ml_p8_44_rot90(uint8_t a) {
    return sbp_ml_p8_44_pack(sbp_ml_p8_44_rho(a),
                             sbp_ml_ang_add(SBP_ML_P8_44_T_MASK, sbp_ml_p8_44_theta(a), 4u));
}

uint8_t sbp_ml_p8_44_sqrt(uint8_t a) {
    uint32_t r = sbp_ml_geo_sqrt(SBP_ML_P8_44_R_MID, sbp_ml_p8_44_rho(a));
    uint32_t t = sbp_ml_p8_44_theta(a) >> 1;
    return sbp_ml_p8_44_pack(r, t);
}

/* Polar8 (7:1 theta0 = k*pi) */
uint8_t sbp_ml_p8_71_mul(uint8_t a, uint8_t b, int32_t *beta) {
    if (a == 0u || b == 0u) return 0u;
    sbp_ml_res_t rr = sbp_ml_geo_mul(SBP_ML_P8_71_R_MID, 1u, SBP_ML_P8_71_R_MAX,
                                     SBP_ML_P8_71_R_HALF,
                                     sbp_ml_p8_71_rho(a), sbp_ml_p8_71_rho(b));
    if (beta) *beta += rr.beta;
    uint32_t s = sbp_ml_p8_71_sign(a) ^ sbp_ml_p8_71_sign(b);
    return sbp_ml_p8_71_pack(s, rr.word);
}

uint8_t sbp_ml_p8_71_div(uint8_t a, uint8_t b, int32_t *beta) {
    if (a == 0u || b == 0u) return 0u;
    sbp_ml_res_t rr = sbp_ml_geo_div(SBP_ML_P8_71_R_MID, 1u, SBP_ML_P8_71_R_MAX,
                                     SBP_ML_P8_71_R_HALF,
                                     sbp_ml_p8_71_rho(a), sbp_ml_p8_71_rho(b));
    if (beta) *beta += rr.beta;
    uint32_t s = sbp_ml_p8_71_sign(a) ^ sbp_ml_p8_71_sign(b);
    return sbp_ml_p8_71_pack(s, rr.word);
}

uint8_t sbp_ml_p8_71_add(uint8_t a, uint8_t b, int32_t *beta) {
    if (a == 0u) return b;
    if (b == 0u) return a;
    int32_t da = (int32_t)sbp_ml_p8_71_rho(a) - (int32_t)SBP_ML_P8_71_R_MID;
    int32_t db = (int32_t)sbp_ml_p8_71_rho(b) - (int32_t)SBP_ML_P8_71_R_MID;
    if (sbp_ml_p8_71_sign(a)) da = -da;
    if (sbp_ml_p8_71_sign(b)) db = -db;
    int32_t sum = da + db;
    uint32_t s = (sum < 0) ? 1u : 0u;
    int32_t mag = (sum < 0) ? -sum : sum;
    sbp_ml_res_t rr = sbp_ml_rebase_i32((int32_t)SBP_ML_P8_71_R_MID + mag,
                                        1, (int32_t)SBP_ML_P8_71_R_MAX,
                                        (int32_t)SBP_ML_P8_71_R_HALF);
    if (beta) *beta += rr.beta;
    return sbp_ml_p8_71_pack(s, rr.word);
}

uint8_t sbp_ml_p8_71_sub(uint8_t a, uint8_t b, int32_t *beta) {
    return sbp_ml_p8_71_add(a, sbp_ml_p8_71_neg(b), beta);
}

uint8_t sbp_ml_p8_71_neg(uint8_t a) {
    if (a == 0u) return 0u;
    return (uint8_t)(a ^ 0x80u);
}

uint8_t sbp_ml_p8_71_sqrt(uint8_t a) {
    if (a == 0u) return 0u;
    uint32_t r = sbp_ml_geo_sqrt(SBP_ML_P8_71_R_MID, sbp_ml_p8_71_rho(a));
    if (r == 0u) r = 1u;
    return sbp_ml_p8_71_pack(0u, r);
}

/* SBP8 (msb=0x80, one=0xC0, q=0x40) — delegates to verified P07B sbp_ai_cylinders.h */
uint8_t sbp_ml_sbp8_mul(uint8_t a, uint8_t b, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    return (uint8_t)sbp_ai_geo_mul(&f, (uint32_t)a, (uint32_t)b, beta);
}

uint8_t sbp_ml_sbp8_div(uint8_t a, uint8_t b, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    return (uint8_t)sbp_ai_geo_div(&f, (uint32_t)a, (uint32_t)b, beta);
}

uint8_t sbp_ml_sbp8_add(uint8_t a, uint8_t b, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    return (uint8_t)sbp_ai_lin_add(&f, (uint32_t)a, (uint32_t)b, beta);
}

uint8_t sbp_ml_sbp8_sub(uint8_t a, uint8_t b, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    return (uint8_t)sbp_ai_lin_sub(&f, (uint32_t)a, (uint32_t)b, beta);
}

uint8_t sbp_ml_sbp8_neg(uint8_t a) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    return (uint8_t)sbp_ai_lin_neg(&f, (uint32_t)a);
}

uint8_t sbp_ml_sbp8_sqrt(uint8_t a) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    return (uint8_t)sbp_ai_geo_sqrt(&f, (uint32_t)a);
}

/* Polar16 (8:8) */
uint16_t sbp_ml_p16_88_mul(uint16_t a, uint16_t b, int32_t *beta) {
    sbp_ml_res_t rr = sbp_ml_geo_mul(SBP_ML_P16_88_R_MID, 0u, SBP_ML_P16_88_R_MAX,
                                     SBP_ML_P16_88_R_HALF,
                                     sbp_ml_p16_88_rho(a), sbp_ml_p16_88_rho(b));
    if (beta) *beta += rr.beta;
    uint32_t t = sbp_ml_ang_add(SBP_ML_P16_88_T_MASK,
                                sbp_ml_p16_88_theta(a), sbp_ml_p16_88_theta(b));
    return sbp_ml_p16_88_pack(rr.word, t);
}

uint16_t sbp_ml_p16_88_div(uint16_t a, uint16_t b, int32_t *beta) {
    sbp_ml_res_t rr = sbp_ml_geo_div(SBP_ML_P16_88_R_MID, 0u, SBP_ML_P16_88_R_MAX,
                                     SBP_ML_P16_88_R_HALF,
                                     sbp_ml_p16_88_rho(a), sbp_ml_p16_88_rho(b));
    if (beta) *beta += rr.beta;
    uint32_t t = sbp_ml_ang_sub(SBP_ML_P16_88_T_MASK,
                                sbp_ml_p16_88_theta(a), sbp_ml_p16_88_theta(b));
    return sbp_ml_p16_88_pack(rr.word, t);
}

uint16_t sbp_ml_p16_88_conj(uint16_t a) {
    return sbp_ml_p16_88_pack(sbp_ml_p16_88_rho(a),
                              sbp_ml_ang_conj(SBP_ML_P16_88_T_MASK, sbp_ml_p16_88_theta(a)));
}

uint16_t sbp_ml_p16_88_neg(uint16_t a) {
    return (uint16_t)(a ^ 0x0080u);
}

uint16_t sbp_ml_p16_88_rot90(uint16_t a) {
    return sbp_ml_p16_88_pack(sbp_ml_p16_88_rho(a),
                              sbp_ml_ang_add(SBP_ML_P16_88_T_MASK, sbp_ml_p16_88_theta(a), 64u));
}

uint16_t sbp_ml_p16_88_sqrt(uint16_t a) {
    uint32_t r = sbp_ml_geo_sqrt(SBP_ML_P16_88_R_MID, sbp_ml_p16_88_rho(a));
    uint32_t t = sbp_ml_p16_88_theta(a) >> 1;
    return sbp_ml_p16_88_pack(r, t);
}

/* SBP16 (msb=0x8000, one=0xC000, q=0x4000) — delegates to verified P07B sbp_ai_cylinders.h */
uint16_t sbp_ml_sbp16_mul(uint16_t a, uint16_t b, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    return (uint16_t)sbp_ai_geo_mul(&f, (uint32_t)a, (uint32_t)b, beta);
}

uint16_t sbp_ml_sbp16_div(uint16_t a, uint16_t b, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    return (uint16_t)sbp_ai_geo_div(&f, (uint32_t)a, (uint32_t)b, beta);
}

uint16_t sbp_ml_sbp16_add(uint16_t a, uint16_t b, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    return (uint16_t)sbp_ai_lin_add(&f, (uint32_t)a, (uint32_t)b, beta);
}

uint16_t sbp_ml_sbp16_sub(uint16_t a, uint16_t b, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    return (uint16_t)sbp_ai_lin_sub(&f, (uint32_t)a, (uint32_t)b, beta);
}

uint16_t sbp_ml_sbp16_neg(uint16_t a) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    return (uint16_t)sbp_ai_lin_neg(&f, (uint32_t)a);
}

uint16_t sbp_ml_sbp16_sqrt(uint16_t a) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    return (uint16_t)sbp_ai_geo_sqrt(&f, (uint32_t)a);
}

/* ========================================================================= */
/* 3. Format Conversions                                                     */
/* ========================================================================= */

uint8_t sbp_ml_conv_p8_44_to_p8_71(uint8_t w) {
    int32_t rho = (int32_t)sbp_ml_p8_44_rho(w) - (int32_t)SBP_ML_P8_44_R_MID;
    uint32_t s = ((sbp_ml_p8_44_theta(w) + 4u) >> 3) & 1u;
    int32_t r = (rho << 3) + (int32_t)SBP_ML_P8_71_R_MID;
    if (r < 1) r = 1;
    if (r > (int32_t)SBP_ML_P8_71_R_MAX) r = (int32_t)SBP_ML_P8_71_R_MAX;
    return sbp_ml_p8_71_pack(s, (uint32_t)r);
}

uint8_t sbp_ml_conv_p8_71_to_p8_44(uint8_t w) {
    if (w == 0u) return sbp_ml_p8_44_pack(0u, 0u);
    int32_t rho = ((int32_t)sbp_ml_p8_71_rho(w) - (int32_t)SBP_ML_P8_71_R_MID) >> 3;
    int32_t r = rho + (int32_t)SBP_ML_P8_44_R_MID;
    if (r < 0) r = 0;
    if (r > (int32_t)SBP_ML_P8_44_R_MAX) r = (int32_t)SBP_ML_P8_44_R_MAX;
    return sbp_ml_p8_44_pack((uint32_t)r, sbp_ml_p8_71_sign(w) << 3);
}

uint16_t sbp_ml_conv_p8_44_to_p16_88(uint8_t w) {
    return sbp_ml_p16_88_pack(sbp_ml_p8_44_rho(w) << 4, sbp_ml_p8_44_theta(w) << 4);
}

uint8_t sbp_ml_conv_p16_88_to_p8_44(uint16_t w) {
    return sbp_ml_p8_44_pack(sbp_ml_p16_88_rho(w) >> 4, sbp_ml_p16_88_theta(w) >> 4);
}

uint16_t sbp_ml_conv_p8_71_to_sbp16(uint8_t w) {
    if (w == 0u) return (uint16_t)SBP_ML_SBP16_MSB;
    int32_t d = (int32_t)sbp_ml_p8_71_rho(w) - (int32_t)SBP_ML_P8_71_R_MID;
    int32_t raw = sbp_ml_p8_71_sign(w) ? ((int32_t)(SBP_ML_SBP16_MSB - 1u) - (d << 6))
                                       : ((int32_t)SBP_ML_SBP16_MSB + (d << 6));
    if (raw < 0) raw = 0;
    if (raw > (int32_t)SBP_ML_SBP16_MASK) raw = (int32_t)SBP_ML_SBP16_MASK;
    return (uint16_t)raw;
}

uint8_t sbp_ml_conv_sbp16_to_p8_71(uint16_t w) {
    int32_t s = (w >= SBP_ML_SBP16_MSB) ? 0 : 1;
    int32_t d = (s == 0) ? (int32_t)(w - SBP_ML_SBP16_MSB)
                         : (int32_t)((SBP_ML_SBP16_MSB - 1u) - w);
    int32_t r = (int32_t)SBP_ML_P8_71_R_MID + (d >> 6);
    if (r < 1) r = 1;
    if (r > (int32_t)SBP_ML_P8_71_R_MAX) r = (int32_t)SBP_ML_P8_71_R_MAX;
    return sbp_ml_p8_71_pack((uint32_t)s, (uint32_t)r);
}

uint16_t sbp_ml_conv_sbp8_to_sbp16(uint8_t w) {
    return (uint16_t)((uint32_t)w << 8);
}

uint8_t sbp_ml_conv_sbp16_to_sbp8(uint16_t w) {
    return (uint8_t)((uint32_t)w >> 8);
}

uint8_t sbp_ml_conv_sbp8_to_p8_71(uint8_t w) {
    uint32_t s = (w >= SBP_ML_SBP8_MSB) ? 0u : 1u;
    int32_t d = (s == 0u) ? (int32_t)(w - SBP_ML_SBP8_MSB)
                          : (int32_t)((SBP_ML_SBP8_MSB - 1u) - w);
    int32_t r = (int32_t)SBP_ML_P8_71_R_MID + (d >> 1);
    if (r < 1) r = 1;
    if (r > (int32_t)SBP_ML_P8_71_R_MAX) r = (int32_t)SBP_ML_P8_71_R_MAX;
    return sbp_ml_p8_71_pack(s, (uint32_t)r);
}

uint8_t sbp_ml_conv_p8_71_to_sbp8(uint8_t w) {
    if (w == 0u) return (uint8_t)SBP_ML_SBP8_MSB;
    int32_t d = (int32_t)sbp_ml_p8_71_rho(w) - (int32_t)SBP_ML_P8_71_R_MID;
    int32_t raw = sbp_ml_p8_71_sign(w) ? ((int32_t)(SBP_ML_SBP8_MSB - 1u) - (d << 1))
                                       : ((int32_t)SBP_ML_SBP8_MSB + (d << 1));
    if (raw < 0) raw = 0;
    if (raw > (int32_t)SBP_ML_SBP8_MASK) raw = (int32_t)SBP_ML_SBP8_MASK;
    return (uint8_t)raw;
}

uint16_t sbp_ml_conv_p16_88_to_sbp16(uint16_t w) {
    uint32_t s = ((sbp_ml_p16_88_theta(w) + 64u) >> 7) & 1u;
    int32_t d = ((int32_t)sbp_ml_p16_88_rho(w) - (int32_t)SBP_ML_P16_88_R_MID) << 5;
    int32_t raw = s ? ((int32_t)(SBP_ML_SBP16_MSB - 1u) - d)
                    : ((int32_t)SBP_ML_SBP16_MSB + d);
    if (raw < 0) raw = 0;
    if (raw > (int32_t)SBP_ML_SBP16_MASK) raw = (int32_t)SBP_ML_SBP16_MASK;
    return (uint16_t)raw;
}

uint16_t sbp_ml_conv_sbp16_to_p16_88(uint16_t w) {
    uint32_t s = (w >= SBP_ML_SBP16_MSB) ? 0u : 1u;
    int32_t d = (s == 0u) ? (int32_t)(w - SBP_ML_SBP16_MSB)
                          : (int32_t)((SBP_ML_SBP16_MSB - 1u) - w);
    int32_t r = (int32_t)SBP_ML_P16_88_R_MID + (d >> 5);
    if (r < 0) r = 0;
    if (r > (int32_t)SBP_ML_P16_88_R_MAX) r = (int32_t)SBP_ML_P16_88_R_MAX;
    return sbp_ml_p16_88_pack((uint32_t)r, s << 7);
}

/* ========================================================================= */
/* 4. Linear & Spatial Ops: GEMV, Tiled GEMM, Conv2D                         */
/* ========================================================================= */

void sbp_ml_gemv_p8_71(const uint8_t *W, const uint8_t *x, uint8_t *y,
                       uint32_t M, uint32_t K, int32_t *beta) {
    for (uint32_t i = 0u; i < M; i++) {
        uint8_t acc = 0u;
        for (uint32_t j = 0u; j < K; j++) {
            uint8_t prod = sbp_ml_p8_71_mul(W[i * K + j], x[j], beta);
            acc = sbp_ml_p8_71_add(acc, prod, beta);
        }
        y[i] = acc;
    }
}

static inline uint32_t sbp_ml_geo_to_off_word(const sbp_ai_fmt_t *f, uint32_t prod_geo) {
    if (sbp_ai_is_sentinel(f, prod_geo)) return (uint32_t)f->msb;
    return (prod_geo < f->msb)
        ? (f->mask - (uint32_t)sbp_ai_geo_to_off(f, (int32_t)(f->mask - prod_geo)))
        : (uint32_t)sbp_ai_geo_to_off(f, (int32_t)prod_geo);
}

void sbp_ml_gemv_sbp8(const uint8_t *W, const uint8_t *x, uint8_t *y,
                      uint32_t M, uint32_t K, int32_t *beta) {
    const sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)f.msb);
    const __m256i v_one  = _mm256_set1_epi32((int32_t)f.one);
    const __m256i v_mask = _mm256_set1_epi32((int32_t)f.mask);
    const __m256i v_top  = _mm256_set1_epi32((int32_t)f.top);
    const __m256i v_lo   = _mm256_set1_epi32(2);
    const __m256i v_zero = _mm256_setzero_si256();
#endif
    for (uint32_t i = 0u; i < M; i++) {
        const uint8_t *wr = W + i * K;
        uint8_t acc = (uint8_t)SBP_ML_SBP8_MSB;
        uint32_t j = 0u;
#if defined(__AVX2__)
        for (; j + 8u <= K; j += 8u) {
            __m256i vw = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(wr + j)));
            __m256i vx = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(x + j)));
            __m256i sent = _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vw), _mm256_cmpgt_epi32(vw, v_top)),
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vx), _mm256_cmpgt_epi32(vx, v_top)));
            __m256i sw = _mm256_cmpgt_epi32(v_msb, vw);
            __m256i sx = _mm256_cmpgt_epi32(v_msb, vx);
            __m256i mw = _mm256_blendv_epi8(vw, _mm256_sub_epi32(v_mask, vw), sw);
            __m256i mx = _mm256_blendv_epi8(vx, _mm256_sub_epi32(v_mask, vx), sx);
            __m256i rg = _mm256_sub_epi32(_mm256_add_epi32(mw, mx), v_one);
            __m256i oob = _mm256_or_si256(_mm256_cmpgt_epi32(rg, v_top), _mm256_cmpgt_epi32(v_msb, rg));
            if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0 && !sbp_ai_is_sentinel(&f, acc)) {
                __m256i neg  = _mm256_xor_si256(sw, sx);
                __m256i dmag = _mm256_sub_epi32(rg, v_one);
                __m256i d    = _mm256_blendv_epi8(dmag, _mm256_sub_epi32(v_zero, dmag), neg);
                int32_t blk  = sbp_ml_hsum_i32_avx2(d);
                int32_t acc_d = (acc < f.msb) ? ((int32_t)acc + 1 - (int32_t)f.msb)
                                              : ((int32_t)acc - (int32_t)f.msb);
                int32_t dn = acc_d + blk;
                int32_t raw = (dn < 0) ? ((int32_t)f.msb - 1 + dn) : ((int32_t)f.msb + dn);
                if (raw >= 2 && raw <= (int32_t)f.top) { acc = (uint8_t)raw; continue; }
            }
            for (uint32_t k = 0u; k < 8u; ++k) {
                uint8_t prod = (uint8_t)sbp_ml_geo_to_off_word(&f, (uint32_t)sbp_ml_sbp8_mul(wr[j + k], x[j + k], beta));
                acc = sbp_ml_sbp8_add(acc, prod, beta);
            }
        }
#endif
        for (; j < K; j++) {
            uint8_t prod = (uint8_t)sbp_ml_geo_to_off_word(&f, (uint32_t)sbp_ml_sbp8_mul(wr[j], x[j], beta));
            acc = sbp_ml_sbp8_add(acc, prod, beta);
        }
        y[i] = acc;
    }
}

void sbp_ml_gemv_sbp16(const uint16_t *W, const uint16_t *x, uint16_t *y,
                       uint32_t M, uint32_t K, int32_t *beta) {
    const sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)f.msb);
    const __m256i v_one  = _mm256_set1_epi32((int32_t)f.one);
    const __m256i v_mask = _mm256_set1_epi32((int32_t)f.mask);
    const __m256i v_top  = _mm256_set1_epi32((int32_t)f.top);
    const __m256i v_lo   = _mm256_set1_epi32(2);
    const __m256i v_zero = _mm256_setzero_si256();
#endif
    for (uint32_t i = 0u; i < M; i++) {
        const uint16_t *wr = W + i * K;
        uint16_t acc = (uint16_t)SBP_ML_SBP16_MSB;
        uint32_t j = 0u;
#if defined(__AVX2__)
        for (; j + 8u <= K; j += 8u) {
            __m256i vw = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(wr + j)));
            __m256i vx = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(x + j)));
            __m256i sent = _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vw), _mm256_cmpgt_epi32(vw, v_top)),
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vx), _mm256_cmpgt_epi32(vx, v_top)));
            __m256i sw = _mm256_cmpgt_epi32(v_msb, vw);
            __m256i sx = _mm256_cmpgt_epi32(v_msb, vx);
            __m256i mw = _mm256_blendv_epi8(vw, _mm256_sub_epi32(v_mask, vw), sw);
            __m256i mx = _mm256_blendv_epi8(vx, _mm256_sub_epi32(v_mask, vx), sx);
            __m256i rg = _mm256_sub_epi32(_mm256_add_epi32(mw, mx), v_one);
            __m256i oob = _mm256_or_si256(_mm256_cmpgt_epi32(rg, v_top), _mm256_cmpgt_epi32(v_msb, rg));
            if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0 && !sbp_ai_is_sentinel(&f, acc)) {
                __m256i neg  = _mm256_xor_si256(sw, sx);
                __m256i dmag = _mm256_sub_epi32(rg, v_one);
                __m256i d    = _mm256_blendv_epi8(dmag, _mm256_sub_epi32(v_zero, dmag), neg);
                int32_t blk  = sbp_ml_hsum_i32_avx2(d);
                int32_t acc_d = (acc < f.msb) ? ((int32_t)acc + 1 - (int32_t)f.msb)
                                              : ((int32_t)acc - (int32_t)f.msb);
                int32_t dn = acc_d + blk;
                int32_t raw = (dn < 0) ? ((int32_t)f.msb - 1 + dn) : ((int32_t)f.msb + dn);
                if (raw >= 2 && raw <= (int32_t)f.top) { acc = (uint16_t)raw; continue; }
            }
            for (uint32_t k = 0u; k < 8u; ++k) {
                uint16_t prod = (uint16_t)sbp_ml_geo_to_off_word(&f, (uint32_t)sbp_ml_sbp16_mul(wr[j + k], x[j + k], beta));
                acc = sbp_ml_sbp16_add(acc, prod, beta);
            }
        }
#endif
        for (; j < K; j++) {
            uint16_t prod = (uint16_t)sbp_ml_geo_to_off_word(&f, (uint32_t)sbp_ml_sbp16_mul(wr[j], x[j], beta));
            acc = sbp_ml_sbp16_add(acc, prod, beta);
        }
        y[i] = acc;
    }
}

void sbp_ml_gemv_p8_71_to_sbp16(const uint8_t *W, const uint8_t *x, uint16_t *y,
                                uint32_t M, uint32_t K, int32_t *beta) {
    for (uint32_t i = 0u; i < M; i++) {
        uint16_t acc = (uint16_t)SBP_ML_SBP16_MSB;
        for (uint32_t j = 0u; j < K; j++) {
            uint8_t prod8 = sbp_ml_p8_71_mul(W[i * K + j], x[j], beta);
            acc = sbp_ml_sbp16_add(acc, sbp_ml_conv_p8_71_to_sbp16(prod8), beta);
        }
        y[i] = acc;
    }
}

void sbp_ml_gemv_sbp8_to_sbp16(const uint8_t *W, const uint8_t *x, uint16_t *y,
                               uint32_t M, uint32_t K, int32_t *beta) {
    const sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    for (uint32_t i = 0u; i < M; i++) {
        uint16_t acc = (uint16_t)SBP_ML_SBP16_MSB;
        for (uint32_t j = 0u; j < K; j++) {
            uint8_t prod8 = (uint8_t)sbp_ml_geo_to_off_word(&f, (uint32_t)sbp_ml_sbp8_mul(W[i * K + j], x[j], beta));
            acc = sbp_ml_sbp16_add(acc, sbp_ml_conv_sbp8_to_sbp16(prod8), beta);
        }
        y[i] = acc;
    }
}

void sbp_ml_gemm_p8_71(const uint8_t *A, const uint8_t *B, uint8_t *C,
                       uint32_t M, uint32_t N, uint32_t K, int32_t *beta) {
    const uint32_t T = 16u;
    for (uint32_t i = 0u; i < M * N; i++) C[i] = 0u;
    for (uint32_t i0 = 0u; i0 < M; i0 += T) {
        uint32_t im = (i0 + T < M) ? (i0 + T) : M;
        for (uint32_t j0 = 0u; j0 < N; j0 += T) {
            uint32_t jm = (j0 + T < N) ? (j0 + T) : N;
            for (uint32_t k0 = 0u; k0 < K; k0 += T) {
                uint32_t km = (k0 + T < K) ? (k0 + T) : K;
                for (uint32_t i = i0; i < im; i++) {
                    for (uint32_t k = k0; k < km; k++) {
                        uint8_t aik = A[i * K + k];
                        for (uint32_t j = j0; j < jm; j++) {
                            uint8_t p = sbp_ml_p8_71_mul(aik, B[k * N + j], beta);
                            C[i * N + j] = sbp_ml_p8_71_add(C[i * N + j], p, beta);
                        }
                    }
                }
            }
        }
    }
}

void sbp_ml_gemm_sbp16(const uint16_t *A, const uint16_t *B, uint16_t *C,
                       uint32_t M, uint32_t N, uint32_t K, int32_t *beta) {
    const uint32_t T = 16u;
    for (uint32_t i = 0u; i < M * N; i++) C[i] = (uint16_t)SBP_ML_SBP16_MSB;
    for (uint32_t i0 = 0u; i0 < M; i0 += T) {
        uint32_t im = (i0 + T < M) ? (i0 + T) : M;
        for (uint32_t j0 = 0u; j0 < N; j0 += T) {
            uint32_t jm = (j0 + T < N) ? (j0 + T) : N;
            for (uint32_t k0 = 0u; k0 < K; k0 += T) {
                uint32_t km = (k0 + T < K) ? (k0 + T) : K;
                for (uint32_t i = i0; i < im; i++) {
                    for (uint32_t k = k0; k < km; k++) {
                        uint16_t aik = A[i * K + k];
                        for (uint32_t j = j0; j < jm; j++) {
                            uint16_t p = sbp_ml_sbp16_mul(aik, B[k * N + j], beta);
                            C[i * N + j] = sbp_ml_sbp16_add(C[i * N + j], p, beta);
                        }
                    }
                }
            }
        }
    }
}

void sbp_ml_gemm_p8_71_to_sbp16(const uint8_t *A, const uint8_t *B, uint16_t *C,
                                uint32_t M, uint32_t N, uint32_t K, int32_t *beta) {
    const uint32_t T = 16u;
    for (uint32_t i = 0u; i < M * N; i++) C[i] = (uint16_t)SBP_ML_SBP16_MSB;
    for (uint32_t i0 = 0u; i0 < M; i0 += T) {
        uint32_t im = (i0 + T < M) ? (i0 + T) : M;
        for (uint32_t j0 = 0u; j0 < N; j0 += T) {
            uint32_t jm = (j0 + T < N) ? (j0 + T) : N;
            for (uint32_t k0 = 0u; k0 < K; k0 += T) {
                uint32_t km = (k0 + T < K) ? (k0 + T) : K;
                for (uint32_t i = i0; i < im; i++) {
                    for (uint32_t k = k0; k < km; k++) {
                        uint8_t aik = A[i * K + k];
                        for (uint32_t j = j0; j < jm; j++) {
                            uint8_t p8 = sbp_ml_p8_71_mul(aik, B[k * N + j], beta);
                            C[i * N + j] = sbp_ml_sbp16_add(C[i * N + j],
                                                            sbp_ml_conv_p8_71_to_sbp16(p8), beta);
                        }
                    }
                }
            }
        }
    }
}

void sbp_ml_conv2d_3x3_p8_71(const uint8_t *img, const uint8_t *kern, uint8_t *out,
                             uint32_t H, uint32_t W, int32_t *beta) {
    for (uint32_t y = 0u; y < H; y++) {
        for (uint32_t x = 0u; x < W; x++) {
            uint8_t acc = 0u;
            for (uint32_t ky = 0u; ky < 3u; ky++) {
                uint32_t iy = (y + ky + H - 1u) % H;
                for (uint32_t kx = 0u; kx < 3u; kx++) {
                    uint32_t ix = (x + kx + W - 1u) % W;
                    uint8_t p = sbp_ml_p8_71_mul(img[iy * W + ix], kern[ky * 3u + kx], beta);
                    acc = sbp_ml_p8_71_add(acc, p, beta);
                }
            }
            out[y * W + x] = acc;
        }
    }
}

void sbp_ml_conv2d_3x3_sbp16(const uint16_t *img, const uint16_t *kern, uint16_t *out,
                             uint32_t H, uint32_t W, int32_t *beta) {
    for (uint32_t y = 0u; y < H; y++) {
        for (uint32_t x = 0u; x < W; x++) {
            uint16_t acc = (uint16_t)SBP_ML_SBP16_MSB;
            for (uint32_t ky = 0u; ky < 3u; ky++) {
                uint32_t iy = (y + ky + H - 1u) % H;
                for (uint32_t kx = 0u; kx < 3u; kx++) {
                    uint32_t ix = (x + kx + W - 1u) % W;
                    uint16_t p = sbp_ml_sbp16_mul(img[iy * W + ix], kern[ky * 3u + kx], beta);
                    acc = sbp_ml_sbp16_add(acc, p, beta);
                }
            }
            out[y * W + x] = acc;
        }
    }
}

void sbp_ml_conv2d_3x3_p8_71_to_sbp16(const uint8_t *img, const uint8_t *kern, uint16_t *out,
                                      uint32_t H, uint32_t W, int32_t *beta) {
    for (uint32_t y = 0u; y < H; y++) {
        for (uint32_t x = 0u; x < W; x++) {
            uint16_t acc = (uint16_t)SBP_ML_SBP16_MSB;
            for (uint32_t ky = 0u; ky < 3u; ky++) {
                uint32_t iy = (y + ky + H - 1u) % H;
                for (uint32_t kx = 0u; kx < 3u; kx++) {
                    uint32_t ix = (x + kx + W - 1u) % W;
                    uint8_t p8 = sbp_ml_p8_71_mul(img[iy * W + ix], kern[ky * 3u + kx], beta);
                    acc = sbp_ml_sbp16_add(acc, sbp_ml_conv_p8_71_to_sbp16(p8), beta);
                }
            }
            out[y * W + x] = acc;
        }
    }
}

/* ========================================================================= */
/* 5. Sequence & Attention: RoPE, KV-Dot, Softmax, FWHT, SSM                 */
/* ========================================================================= */

void sbp_ml_rope_p8_44(const uint8_t *x, const uint8_t *freq, uint8_t *out,
                       uint32_t n, uint32_t pos, int32_t *beta) {
    uint32_t i = 0u;
    const uint8_t p8 = (uint8_t)(pos & 0x0Fu);
#if defined(__AVX2__)
    const __m256i v_hi  = _mm256_set1_epi8((char)0xF0u);
    const __m256i v_lo  = _mm256_set1_epi8((char)0x0Fu);
    const __m256i v_pos = _mm256_set1_epi16((short)p8);
    for (; i + 32u <= n; i += 32u) {
        __m256i vx = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));
        __m256i vf = _mm256_loadu_si256((const __m256i *)(const void *)(freq + i));
        /* Multiply low & high byte lanes by pos (mod 16): even in low byte, odd in high byte */
        __m256i f_even = _mm256_and_si256(vf, _mm256_set1_epi16(0x00FF));
        __m256i f_odd  = _mm256_srli_epi16(vf, 8);
        __m256i d_even = _mm256_and_si256(_mm256_mullo_epi16(f_even, v_pos), _mm256_set1_epi16(0x000F));
        __m256i d_odd  = _mm256_slli_epi16(_mm256_and_si256(_mm256_mullo_epi16(f_odd, v_pos), _mm256_set1_epi16(0x000F)), 8);
        __m256i dth    = _mm256_or_si256(d_even, d_odd);
        __m256i th     = _mm256_and_si256(_mm256_add_epi8(_mm256_and_si256(vx, v_lo), dth), v_lo);
        _mm256_storeu_si256((__m256i *)(void *)(out + i), _mm256_or_si256(_mm256_and_si256(vx, v_hi), th));
    }
#elif defined(__wasm_simd128__)
    const v128_t v_hi  = wasm_i8x16_splat((char)0xF0u);
    const v128_t v_lo  = wasm_i8x16_splat((char)0x0Fu);
    const v128_t v_pos = wasm_i16x8_splat((int16_t)p8);
    const v128_t v_mff = wasm_i16x8_splat(0x00FF);
    const v128_t v_m0f = wasm_i16x8_splat(0x000F);
    for (; i + 16u <= n; i += 16u) {
        v128_t vx = wasm_v128_load(x + i);
        v128_t vf = wasm_v128_load(freq + i);
        v128_t d_ev = wasm_v128_and(wasm_i16x8_mul(wasm_v128_and(vf, v_mff), v_pos), v_m0f);
        v128_t d_od = wasm_i16x8_shl(wasm_v128_and(wasm_i16x8_mul(wasm_u16x8_shr(vf, 8), v_pos), v_m0f), 8);
        v128_t dth  = wasm_v128_or(d_ev, d_od);
        v128_t th   = wasm_v128_and(wasm_i8x16_add(wasm_v128_and(vx, v_lo), dth), v_lo);
        wasm_v128_store(out + i, wasm_v128_or(wasm_v128_and(vx, v_hi), th));
    }
#endif
    (void)p8;
    for (; i < n; i++) {
        uint8_t rot = sbp_ml_p8_44_pack(SBP_ML_P8_44_R_MID, (pos * (uint32_t)freq[i]) & SBP_ML_P8_44_T_MASK);
        out[i] = sbp_ml_p8_44_mul(x[i], rot, beta);
    }
}

void sbp_ml_rope_p16_88(const uint16_t *x, const uint16_t *freq, uint16_t *out,
                        uint32_t n, uint32_t pos, int32_t *beta) {
    uint32_t i = 0u;
    const uint16_t p16 = (uint16_t)(pos & 0xFFu);
#if defined(__AVX2__)
    const __m256i v_hi  = _mm256_set1_epi16((short)0xFF00u);
    const __m256i v_lo  = _mm256_set1_epi16((short)0x00FFu);
    const __m256i v_pos = _mm256_set1_epi16((short)p16);
    for (; i + 16u <= n; i += 16u) {
        __m256i vx  = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));
        __m256i vf  = _mm256_loadu_si256((const __m256i *)(const void *)(freq + i));
        __m256i dth = _mm256_and_si256(_mm256_mullo_epi16(vf, v_pos), v_lo);
        __m256i th  = _mm256_and_si256(_mm256_add_epi16(_mm256_and_si256(vx, v_lo), dth), v_lo);
        _mm256_storeu_si256((__m256i *)(void *)(out + i), _mm256_or_si256(_mm256_and_si256(vx, v_hi), th));
    }
#elif defined(__wasm_simd128__)
    const v128_t v_hi  = wasm_i16x8_splat((int16_t)0xFF00u);
    const v128_t v_lo  = wasm_i16x8_splat((int16_t)0x00FFu);
    const v128_t v_pos = wasm_i16x8_splat((int16_t)p16);
    for (; i + 8u <= n; i += 8u) {
        v128_t vx  = wasm_v128_load(x + i);
        v128_t vf  = wasm_v128_load(freq + i);
        v128_t dth = wasm_v128_and(wasm_i16x8_mul(vf, v_pos), v_lo);
        v128_t th  = wasm_v128_and(wasm_i16x8_add(wasm_v128_and(vx, v_lo), dth), v_lo);
        wasm_v128_store(out + i, wasm_v128_or(wasm_v128_and(vx, v_hi), th));
    }
#endif
    (void)p16;
    for (; i < n; i++) {
        uint16_t rot = sbp_ml_p16_88_pack(SBP_ML_P16_88_R_MID, (pos * (uint32_t)freq[i]) & SBP_ML_P16_88_T_MASK);
        out[i] = sbp_ml_p16_88_mul(x[i], rot, beta);
    }
}

uint8_t sbp_ml_kv_dot_p8_44(const uint8_t *q, const uint8_t *k, uint32_t n, int32_t *beta) {
    uint32_t acc_r = SBP_ML_P8_44_R_MID;
    uint32_t acc_t = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        uint8_t prod = sbp_ml_p8_44_mul(q[i], sbp_ml_p8_44_conj(k[i]), beta);
        int32_t dr = (int32_t)sbp_ml_p8_44_rho(prod) - (int32_t)SBP_ML_P8_44_R_MID;
        sbp_ml_res_t rr = sbp_ml_rebase_i32((int32_t)acc_r + dr, 0,
                                            (int32_t)SBP_ML_P8_44_R_MAX,
                                            (int32_t)SBP_ML_P8_44_R_HALF);
        acc_r = rr.word;
        if (beta) *beta += rr.beta;
        acc_t = sbp_ml_ang_add(SBP_ML_P8_44_T_MASK, acc_t, sbp_ml_p8_44_theta(prod));
    }
    return sbp_ml_p8_44_pack(acc_r, acc_t);
}

uint16_t sbp_ml_kv_dot_p16_88(const uint16_t *q, const uint16_t *k, uint32_t n, int32_t *beta) {
    uint32_t acc_r = SBP_ML_P16_88_R_MID;
    uint32_t acc_t = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        uint16_t prod = sbp_ml_p16_88_mul(q[i], sbp_ml_p16_88_conj(k[i]), beta);
        int32_t dr = (int32_t)sbp_ml_p16_88_rho(prod) - (int32_t)SBP_ML_P16_88_R_MID;
        sbp_ml_res_t rr = sbp_ml_rebase_i32((int32_t)acc_r + dr, 0,
                                            (int32_t)SBP_ML_P16_88_R_MAX,
                                            (int32_t)SBP_ML_P16_88_R_HALF);
        acc_r = rr.word;
        if (beta) *beta += rr.beta;
        acc_t = sbp_ml_ang_add(SBP_ML_P16_88_T_MASK, acc_t, sbp_ml_p16_88_theta(prod));
    }
    return sbp_ml_p16_88_pack(acc_r, acc_t);
}

uint16_t sbp_ml_kv_dot_p8_44_to_p16_88(const uint8_t *q, const uint8_t *k, uint32_t n, int32_t *beta) {
    uint32_t acc_r = SBP_ML_P16_88_R_MID;
    uint32_t acc_t = 0u;
    for (uint32_t i = 0u; i < n; i++) {
        uint8_t prod8 = sbp_ml_p8_44_mul(q[i], sbp_ml_p8_44_conj(k[i]), beta);
        uint16_t prod16 = sbp_ml_conv_p8_44_to_p16_88(prod8);
        int32_t dr = (int32_t)sbp_ml_p16_88_rho(prod16) - (int32_t)SBP_ML_P16_88_R_MID;
        sbp_ml_res_t rr = sbp_ml_rebase_i32((int32_t)acc_r + dr, 0,
                                            (int32_t)SBP_ML_P16_88_R_MAX,
                                            (int32_t)SBP_ML_P16_88_R_HALF);
        acc_r = rr.word;
        if (beta) *beta += rr.beta;
        acc_t = sbp_ml_ang_add(SBP_ML_P16_88_T_MASK, acc_t, sbp_ml_p16_88_theta(prod16));
    }
    return sbp_ml_p16_88_pack(acc_r, acc_t);
}

void sbp_ml_softmax_sbp8(const uint8_t *logits, uint8_t *probs, uint32_t n, int32_t *beta) {
    if (n == 0u) return;
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    uint32_t max_w = (uint32_t)logits[0];
    uint32_t mi = 1u;
#if defined(__AVX2__)
    if (n >= 32u) {
        __m256i vmax = _mm256_loadu_si256((const __m256i *)(const void *)logits);
        for (mi = 32u; mi + 32u <= n; mi += 32u)
            vmax = _mm256_max_epu8(vmax, _mm256_loadu_si256((const __m256i *)(const void *)(logits + mi)));
        max_w = (uint32_t)sbp_ml_hmax_u8_avx2(vmax);
    }
#endif
    for (; mi < n; mi++) if (logits[mi] > max_w) max_w = logits[mi];
    uint32_t sum_off = f.msb;
    for (uint32_t i = 0u; i < n; i++) {
        uint32_t d = sbp_ai_softmax_shift(&f, (uint32_t)logits[i], max_w);
        uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)d);
        probs[i] = (uint8_t)g;
        sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
    }
    uint32_t sum_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sum_off);
    for (uint32_t i = 0u; i < n; i++) {
        probs[i] = (uint8_t)sbp_ai_softmax_norm(&f, (uint32_t)probs[i], sum_geo, beta);
    }
}

void sbp_ml_softmax_sbp16(const uint16_t *logits, uint16_t *probs, uint32_t n, int32_t *beta) {
    if (n == 0u) return;
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t max_w = (uint32_t)logits[0];
    uint32_t mi = 1u;
#if defined(__AVX2__)
    if (n >= 16u) {
        __m256i vmax = _mm256_loadu_si256((const __m256i *)(const void *)logits);
        for (mi = 16u; mi + 16u <= n; mi += 16u)
            vmax = _mm256_max_epu16(vmax, _mm256_loadu_si256((const __m256i *)(const void *)(logits + mi)));
        max_w = (uint32_t)sbp_ml_hmax_u16_avx2(vmax);
    }
#endif
    for (; mi < n; mi++) if (logits[mi] > max_w) max_w = logits[mi];
    uint32_t sum_off = f.msb;
    for (uint32_t i = 0u; i < n; i++) {
        uint32_t d = sbp_ai_softmax_shift(&f, (uint32_t)logits[i], max_w);
        uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)d);
        probs[i] = (uint16_t)g;
        sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
    }
    uint32_t sum_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sum_off);
    for (uint32_t i = 0u; i < n; i++) {
        probs[i] = (uint16_t)sbp_ai_softmax_norm(&f, (uint32_t)probs[i], sum_geo, beta);
    }
}

void sbp_ml_softmax_sbp8_to_sbp16(const uint8_t *logits, uint16_t *probs, uint32_t n, int32_t *beta) {
    if (n == 0u) return;
    uint16_t max_w = sbp_ml_conv_sbp8_to_sbp16(logits[0]);
    for (uint32_t i = 1u; i < n; i++) {
        uint16_t w = sbp_ml_conv_sbp8_to_sbp16(logits[i]);
        if (w > max_w) max_w = w;
    }
    uint16_t sum_off = (uint16_t)SBP_ML_SBP16_MSB;
    for (uint32_t i = 0u; i < n; i++) {
        uint16_t w = sbp_ml_conv_sbp8_to_sbp16(logits[i]);
        uint16_t d = sbp_ml_sbp16_sub(w, max_w, beta);
        uint32_t g = sbp_ml_switch_off_to_geo(SBP_ML_SBP16_MSB, SBP_ML_SBP16_ONE,
                                              SBP_ML_SBP16_MSB, SBP_ML_SBP16_MASK,
                                              SBP_ML_SBP16_Q, d, beta);
        probs[i] = (uint16_t)g;
        sum_off = sbp_ml_sbp16_add(sum_off, (uint16_t)g, beta);
    }
    uint32_t sum_geo = sbp_ml_switch_off_to_geo(SBP_ML_SBP16_MSB, SBP_ML_SBP16_ONE,
                                                SBP_ML_SBP16_MSB, SBP_ML_SBP16_MASK,
                                                SBP_ML_SBP16_Q, sum_off, beta);
    for (uint32_t i = 0u; i < n; i++) {
        probs[i] = sbp_ml_sbp16_div(probs[i], (uint16_t)sum_geo, beta);
    }
}

void sbp_ml_fwht_sbp8(uint8_t *buf, uint32_t n, int32_t *beta) {
    for (uint32_t len = 1u; len < n; len <<= 1) {
        for (uint32_t i = 0u; i < n; i += (len << 1)) {
            for (uint32_t j = 0u; j < len; j++) {
                uint8_t a = buf[i + j];
                uint8_t b = buf[i + j + len];
                buf[i + j]       = sbp_ml_sbp8_add(a, b, beta);
                buf[i + j + len] = sbp_ml_sbp8_sub(a, b, beta);
            }
        }
    }
}

void sbp_ml_fwht_sbp16(uint16_t *buf, uint32_t n, int32_t *beta) {
    for (uint32_t len = 1u; len < n; len <<= 1) {
        for (uint32_t i = 0u; i < n; i += (len << 1)) {
            for (uint32_t j = 0u; j < len; j++) {
                uint16_t a = buf[i + j];
                uint16_t b = buf[i + j + len];
                buf[i + j]       = sbp_ml_sbp16_add(a, b, beta);
                buf[i + j + len] = sbp_ml_sbp16_sub(a, b, beta);
            }
        }
    }
}

uint8_t sbp_ml_ssm_step_p8_44(uint8_t h, uint8_t A, uint8_t B, uint8_t x, int32_t *beta) {
    uint8_t ah = sbp_ml_p8_44_mul(A, h, beta);
    uint8_t bx = sbp_ml_p8_44_mul(B, x, beta);
    /* Direct offset combine on parallel rho line, angular blend preserves unit circle */
    uint32_t r = sbp_ml_p8_44_rho(ah);
    int32_t dr = (int32_t)sbp_ml_p8_44_rho(bx) - (int32_t)SBP_ML_P8_44_R_MID;
    sbp_ml_res_t rr = sbp_ml_rebase_i32((int32_t)r + dr, 0,
                                        (int32_t)SBP_ML_P8_44_R_MAX,
                                        (int32_t)SBP_ML_P8_44_R_HALF);
    if (beta) *beta += rr.beta;
    uint32_t t = sbp_ml_ang_add(SBP_ML_P8_44_T_MASK,
                                sbp_ml_p8_44_theta(ah), sbp_ml_p8_44_theta(bx));
    return sbp_ml_p8_44_pack(rr.word, t);
}

uint16_t sbp_ml_ssm_step_p16_88(uint16_t h, uint16_t A, uint16_t B, uint16_t x, int32_t *beta) {
    uint16_t ah = sbp_ml_p16_88_mul(A, h, beta);
    uint16_t bx = sbp_ml_p16_88_mul(B, x, beta);
    uint32_t r = sbp_ml_p16_88_rho(ah);
    int32_t dr = (int32_t)sbp_ml_p16_88_rho(bx) - (int32_t)SBP_ML_P16_88_R_MID;
    sbp_ml_res_t rr = sbp_ml_rebase_i32((int32_t)r + dr, 0,
                                        (int32_t)SBP_ML_P16_88_R_MAX,
                                        (int32_t)SBP_ML_P16_88_R_HALF);
    if (beta) *beta += rr.beta;
    uint32_t t = sbp_ml_ang_add(SBP_ML_P16_88_T_MASK,
                                sbp_ml_p16_88_theta(ah), sbp_ml_p16_88_theta(bx));
    return sbp_ml_p16_88_pack(rr.word, t);
}

/* ========================================================================= */
/* 6. Activations & Gating                                                   */
/* ========================================================================= */

uint8_t sbp_ml_relu_sbp8(uint8_t x) { return (x >= SBP_ML_SBP8_MSB) ? x : (uint8_t)SBP_ML_SBP8_MSB; }
uint8_t sbp_ml_abs_sbp8(uint8_t x)  { return (x >= SBP_ML_SBP8_MSB) ? x : sbp_ml_sbp8_neg(x); }
uint8_t sbp_ml_leaky_relu_sbp8(uint8_t x, uint8_t alpha, int32_t *beta) {
    return (x >= SBP_ML_SBP8_MSB) ? x : sbp_ml_sbp8_mul(x, alpha, beta);
}
uint8_t sbp_ml_silu_sbp8(uint8_t x, int32_t *beta) {
    return sbp_ml_sbp8_mul(x, (uint8_t)sbp_ml_gate_sig8(x), beta);
}
uint8_t sbp_ml_glu_sbp8(uint8_t x, uint8_t g, int32_t *beta) {
    return sbp_ml_sbp8_mul(x, (uint8_t)sbp_ml_gate_sig8(g), beta);
}
uint8_t sbp_ml_swiglu_sbp8(uint8_t x, uint8_t g, int32_t *beta) {
    uint8_t sg = sbp_ml_sbp8_mul(g, (uint8_t)sbp_ml_gate_sig8(g), beta);
    return sbp_ml_sbp8_mul(sg, x, beta);
}
uint8_t sbp_ml_geglu_sbp8(uint8_t x, uint8_t g, int32_t *beta) {
    return sbp_ml_sbp8_mul(x, (uint8_t)sbp_ml_gate_sig8(g), beta);
}

uint16_t sbp_ml_relu_sbp16(uint16_t x) { return (x >= SBP_ML_SBP16_MSB) ? x : (uint16_t)SBP_ML_SBP16_MSB; }
uint16_t sbp_ml_abs_sbp16(uint16_t x)  { return (x >= SBP_ML_SBP16_MSB) ? x : sbp_ml_sbp16_neg(x); }
uint16_t sbp_ml_leaky_relu_sbp16(uint16_t x, uint16_t alpha, int32_t *beta) {
    return (x >= SBP_ML_SBP16_MSB) ? x : sbp_ml_sbp16_mul(x, alpha, beta);
}
uint16_t sbp_ml_silu_sbp16(uint16_t x, int32_t *beta) {
    return sbp_ml_sbp16_mul(x, (uint16_t)sbp_ml_gate_sig16(x), beta);
}
uint16_t sbp_ml_glu_sbp16(uint16_t x, uint16_t g, int32_t *beta) {
    return sbp_ml_sbp16_mul(x, (uint16_t)sbp_ml_gate_sig16(g), beta);
}
uint16_t sbp_ml_swiglu_sbp16(uint16_t x, uint16_t g, int32_t *beta) {
    uint16_t sg = sbp_ml_sbp16_mul(g, (uint16_t)sbp_ml_gate_sig16(g), beta);
    return sbp_ml_sbp16_mul(sg, x, beta);
}
uint16_t sbp_ml_geglu_sbp16(uint16_t x, uint16_t g, int32_t *beta) {
    return sbp_ml_sbp16_mul(x, (uint16_t)sbp_ml_gate_sig16(g), beta);
}

/* ========================================================================= */
/* 7. Optimizers: AdamW, SGD+Momentum, GD (zero float, zero uint64_t)        */
/* ========================================================================= */

void sbp_ml_adamw_step_p8_44(sbp_ml_adamw_state_p8_44_t *st, uint8_t g,
                             uint8_t b1, uint8_t one_m_b1,
                             uint8_t b2, uint8_t one_m_b2,
                             uint8_t lr, uint8_t decay, uint8_t eps) {
    uint8_t g2 = sbp_ml_p8_44_mul(g, g, &st->beta_v);
    uint8_t m1 = sbp_ml_p8_44_mul(b1, st->m, &st->beta_m);
    uint8_t m2 = sbp_ml_p8_44_mul(one_m_b1, g, &st->beta_m);
    uint8_t m8 = sbp_ml_p8_71_add(sbp_ml_conv_p8_44_to_p8_71(m1),
                                  sbp_ml_conv_p8_44_to_p8_71(m2), &st->beta_m);
    st->m = sbp_ml_conv_p8_71_to_p8_44(m8);

    uint8_t v1 = sbp_ml_p8_44_mul(b2, st->v, &st->beta_v);
    uint8_t v2 = sbp_ml_p8_44_mul(one_m_b2, g2, &st->beta_v);
    uint8_t v8 = sbp_ml_p8_71_add(sbp_ml_conv_p8_44_to_p8_71(v1),
                                  sbp_ml_conv_p8_44_to_p8_71(v2), &st->beta_v);
    st->v = sbp_ml_conv_p8_71_to_p8_44(v8);

    uint8_t sv = sbp_ml_p8_44_sqrt(st->v);
    uint8_t den = sbp_ml_conv_p8_71_to_p8_44(
        sbp_ml_p8_71_add(sbp_ml_conv_p8_44_to_p8_71(sv),
                         sbp_ml_conv_p8_44_to_p8_71(eps), &st->beta_v));
    uint8_t step = sbp_ml_p8_44_div(st->m, den, &st->beta_w);
    uint8_t wd = sbp_ml_p8_44_mul(decay, st->w, &st->beta_w);
    uint8_t upd = sbp_ml_p8_44_mul(lr, step, &st->beta_w);
    st->w = sbp_ml_conv_p8_71_to_p8_44(
        sbp_ml_p8_71_sub(sbp_ml_conv_p8_44_to_p8_71(wd),
                         sbp_ml_conv_p8_44_to_p8_71(upd), &st->beta_w));
}

void sbp_ml_adamw_step_p8_71(sbp_ml_adamw_state_p8_71_t *st, uint8_t g,
                             uint8_t b1, uint8_t one_m_b1,
                             uint8_t b2, uint8_t one_m_b2,
                             uint8_t lr, uint8_t decay, uint8_t eps) {
    uint8_t g2 = sbp_ml_p8_71_mul(g, g, &st->beta_v);
    uint8_t m1 = sbp_ml_p8_71_mul(b1, st->m, &st->beta_m);
    uint8_t m2 = sbp_ml_p8_71_mul(one_m_b1, g, &st->beta_m);
    st->m = sbp_ml_p8_71_add(m1, m2, &st->beta_m);

    uint8_t v1 = sbp_ml_p8_71_mul(b2, st->v, &st->beta_v);
    uint8_t v2 = sbp_ml_p8_71_mul(one_m_b2, g2, &st->beta_v);
    st->v = sbp_ml_p8_71_add(v1, v2, &st->beta_v);

    uint8_t sv = sbp_ml_p8_71_sqrt(st->v);
    uint8_t den = sbp_ml_p8_71_add(sv, eps, &st->beta_v);
    uint8_t step = sbp_ml_p8_71_div(st->m, den, &st->beta_w);
    uint8_t wd = sbp_ml_p8_71_mul(decay, st->w, &st->beta_w);
    uint8_t upd = sbp_ml_p8_71_mul(lr, step, &st->beta_w);
    st->w = sbp_ml_p8_71_sub(wd, upd, &st->beta_w);
}

void sbp_ml_adamw_step_p16_88(sbp_ml_adamw_state_p16_88_t *st, uint16_t g,
                              uint16_t b1, uint16_t one_m_b1,
                              uint16_t b2, uint16_t one_m_b2,
                              uint16_t lr, uint16_t decay, uint16_t eps) {
    uint16_t g2 = sbp_ml_p16_88_mul(g, g, &st->beta_v);
    uint16_t m1 = sbp_ml_p16_88_mul(b1, st->m, &st->beta_m);
    uint16_t m2 = sbp_ml_p16_88_mul(one_m_b1, g, &st->beta_m);
    uint16_t m16 = sbp_ml_sbp16_add(sbp_ml_conv_p16_88_to_sbp16(m1),
                                    sbp_ml_conv_p16_88_to_sbp16(m2), &st->beta_m);
    st->m = sbp_ml_conv_sbp16_to_p16_88(m16);

    uint16_t v1 = sbp_ml_p16_88_mul(b2, st->v, &st->beta_v);
    uint16_t v2 = sbp_ml_p16_88_mul(one_m_b2, g2, &st->beta_v);
    uint16_t v16 = sbp_ml_sbp16_add(sbp_ml_conv_p16_88_to_sbp16(v1),
                                    sbp_ml_conv_p16_88_to_sbp16(v2), &st->beta_v);
    st->v = sbp_ml_conv_sbp16_to_p16_88(v16);

    uint16_t sv = sbp_ml_p16_88_sqrt(st->v);
    uint16_t den = sbp_ml_conv_sbp16_to_p16_88(
        sbp_ml_sbp16_add(sbp_ml_conv_p16_88_to_sbp16(sv),
                         sbp_ml_conv_p16_88_to_sbp16(eps), &st->beta_v));
    uint16_t step = sbp_ml_p16_88_div(st->m, den, &st->beta_w);
    uint16_t wd = sbp_ml_p16_88_mul(decay, st->w, &st->beta_w);
    uint16_t upd = sbp_ml_p16_88_mul(lr, step, &st->beta_w);
    st->w = sbp_ml_conv_sbp16_to_p16_88(
        sbp_ml_sbp16_sub(sbp_ml_conv_p16_88_to_sbp16(wd),
                         sbp_ml_conv_p16_88_to_sbp16(upd), &st->beta_w));
}

void sbp_ml_adamw_step_sbp16(sbp_ml_adamw_state_sbp16_t *st, uint16_t g,
                             uint16_t b1, uint16_t one_m_b1,
                             uint16_t b2, uint16_t one_m_b2,
                             uint16_t lr, uint16_t decay, uint16_t eps) {
    uint16_t g2 = sbp_ml_sbp16_mul(g, g, &st->beta_v);
    uint16_t m1 = sbp_ml_sbp16_mul(b1, st->m, &st->beta_m);
    uint16_t m2 = sbp_ml_sbp16_mul(one_m_b1, g, &st->beta_m);
    st->m = sbp_ml_sbp16_add(m1, m2, &st->beta_m);

    uint16_t v1 = sbp_ml_sbp16_mul(b2, st->v, &st->beta_v);
    uint16_t v2 = sbp_ml_sbp16_mul(one_m_b2, g2, &st->beta_v);
    st->v = sbp_ml_sbp16_add(v1, v2, &st->beta_v);

    uint16_t sv = sbp_ml_sbp16_sqrt(st->v);
    uint16_t den = sbp_ml_sbp16_add(sv, eps, &st->beta_v);
    uint16_t step = sbp_ml_sbp16_div(st->m, den, &st->beta_w);
    uint16_t wd = sbp_ml_sbp16_mul(decay, st->w, &st->beta_w);
    uint16_t upd = sbp_ml_sbp16_mul(lr, step, &st->beta_w);
    st->w = sbp_ml_sbp16_sub(wd, upd, &st->beta_w);
}

void sbp_ml_sgd_mom_step_p8_71(uint8_t *w, uint8_t *v, uint8_t g,
                               uint8_t lr, uint8_t mom, int32_t *beta) {
    *v = sbp_ml_p8_71_add(sbp_ml_p8_71_mul(mom, *v, beta), g, beta);
    *w = sbp_ml_p8_71_sub(*w, sbp_ml_p8_71_mul(lr, *v, beta), beta);
}

void sbp_ml_sgd_mom_step_sbp16(uint16_t *w, uint16_t *v, uint16_t g,
                               uint16_t lr, uint16_t mom, int32_t *beta) {
    *v = sbp_ml_sbp16_add(sbp_ml_sbp16_mul(mom, *v, beta), g, beta);
    *w = sbp_ml_sbp16_sub(*w, sbp_ml_sbp16_mul(lr, *v, beta), beta);
}

void sbp_ml_gd_step_p8_71(uint8_t *w, uint8_t g, uint8_t lr, int32_t *beta) {
    *w = sbp_ml_p8_71_sub(*w, sbp_ml_p8_71_mul(lr, g, beta), beta);
}

void sbp_ml_gd_step_sbp16(uint16_t *w, uint16_t g, uint16_t lr, int32_t *beta) {
    *w = sbp_ml_sbp16_sub(*w, sbp_ml_sbp16_mul(lr, g, beta), beta);
}
