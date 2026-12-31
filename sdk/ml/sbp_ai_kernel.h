/*
 * sbp_ai_kernel.h — Single Unified AI Operator Kernel on SBP
 *
 * Routes ALL AI operations through ONE unified SBP primitive layer
 * (engine/P09B_AICylinders.v + engine/P09J_SuperblockScale.v):
 *   - Format dispatch : sbp_uop_sbp16() / sbp_uop_sbp8() /
 *                       sbp_uop_polar16() / sbp_uop_polar8()
 *   - GEMM / GEMV     : sbp_uop_gemm_nt (uint16_t 16-lane AVX2) &
 *                       sbp_uop_gemm_u8_nt (uint8_t 32-lane AVX2)
 *   - RoPE / SSM turn : sbp_uop_turn_n (uint16_t) & sbp_uop_turn_u8_n (uint8_t)
 *   - Softmax         : sbp_ai_softmax_shift / accum / norm (mirror-safe)
 *   - FlashAttention  : sbp_flash_attn / sbp_flash_attn_polar8/16_row
 *   - RMSNorm         : sbp_ai_geo_sqrt / sbp_ai_rmsnorm_scale
 *   - GatedAct / ReLU : sbp_ai_relu / sbp_ai_gate_comp
 *   - GRU Blend       : sbp_ai_gru_blend (pure P00F Two Readings)
 *   - Optimizer       : sbp_ai_opt_update (mirror-safe SGD/AdamW)
 *
 * Zero float, zero double, zero libm, zero FMA.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_AI_KERNEL_H
#define SBP_AI_KERNEL_H

#include "sbp_ai_cylinders_simd.h"
#include "sbp_flash_attn.h"

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__AVX2__)
typedef __m256i sbp_vec_t;
#define SBP_VEC_LANES 8u
static inline sbp_vec_t sbp_v_splat(int32_t x)               { return _mm256_set1_epi32(x); }
static inline sbp_vec_t sbp_v_load(const uint32_t *p)        { return _mm256_loadu_si256((const __m256i *)(const void *)p); }
static inline void      sbp_v_store(uint32_t *p, sbp_vec_t v){ _mm256_storeu_si256((__m256i *)(void *)p, v); }
static inline sbp_vec_t sbp_v_add(sbp_vec_t a, sbp_vec_t b)  { return _mm256_add_epi32(a, b); }
static inline sbp_vec_t sbp_v_sub(sbp_vec_t a, sbp_vec_t b)  { return _mm256_sub_epi32(a, b); }
static inline sbp_vec_t sbp_v_min(sbp_vec_t a, sbp_vec_t b)  { return _mm256_min_epi32(a, b); }
static inline sbp_vec_t sbp_v_max(sbp_vec_t a, sbp_vec_t b)  { return _mm256_max_epi32(a, b); }
static inline sbp_vec_t sbp_v_shr1(sbp_vec_t a)              { return _mm256_srai_epi32(a, 1); }
static inline sbp_vec_t sbp_v_shl1(sbp_vec_t a)              { return _mm256_slli_epi32(a, 1); }
static inline sbp_vec_t sbp_v_and(sbp_vec_t a, sbp_vec_t b)  { return _mm256_and_si256(a, b); }
static inline sbp_vec_t sbp_v_or(sbp_vec_t a, sbp_vec_t b)   { return _mm256_or_si256(a, b); }
static inline sbp_vec_t sbp_v_xor(sbp_vec_t a, sbp_vec_t b)  { return _mm256_xor_si256(a, b); }
static inline sbp_vec_t sbp_v_gt(sbp_vec_t a, sbp_vec_t b)   { return _mm256_cmpgt_epi32(a, b); }
static inline sbp_vec_t sbp_v_eq(sbp_vec_t a, sbp_vec_t b)   { return _mm256_cmpeq_epi32(a, b); }
static inline sbp_vec_t sbp_v_sel(sbp_vec_t t, sbp_vec_t f, sbp_vec_t m) { return _mm256_blendv_epi8(f, t, m); }
#elif defined(__wasm_simd128__)
typedef v128_t sbp_vec_t;
#define SBP_VEC_LANES 4u
static inline sbp_vec_t sbp_v_splat(int32_t x)               { return wasm_i32x4_splat(x); }
static inline sbp_vec_t sbp_v_load(const uint32_t *p)        { return wasm_v128_load(p); }
static inline void      sbp_v_store(uint32_t *p, sbp_vec_t v){ wasm_v128_store(p, v); }
static inline sbp_vec_t sbp_v_add(sbp_vec_t a, sbp_vec_t b)  { return wasm_i32x4_add(a, b); }
static inline sbp_vec_t sbp_v_sub(sbp_vec_t a, sbp_vec_t b)  { return wasm_i32x4_sub(a, b); }
static inline sbp_vec_t sbp_v_min(sbp_vec_t a, sbp_vec_t b)  { return wasm_i32x4_min(a, b); }
static inline sbp_vec_t sbp_v_max(sbp_vec_t a, sbp_vec_t b)  { return wasm_i32x4_max(a, b); }
static inline sbp_vec_t sbp_v_shr1(sbp_vec_t a)              { return wasm_i32x4_shr(a, 1); }
static inline sbp_vec_t sbp_v_shl1(sbp_vec_t a)              { return wasm_i32x4_shl(a, 1); }
static inline sbp_vec_t sbp_v_and(sbp_vec_t a, sbp_vec_t b)  { return wasm_v128_and(a, b); }
static inline sbp_vec_t sbp_v_or(sbp_vec_t a, sbp_vec_t b)   { return wasm_v128_or(a, b); }
static inline sbp_vec_t sbp_v_xor(sbp_vec_t a, sbp_vec_t b)  { return wasm_v128_xor(a, b); }
static inline sbp_vec_t sbp_v_gt(sbp_vec_t a, sbp_vec_t b)   { return wasm_i32x4_gt(a, b); }
static inline sbp_vec_t sbp_v_eq(sbp_vec_t a, sbp_vec_t b)   { return wasm_i32x4_eq(a, b); }
static inline sbp_vec_t sbp_v_sel(sbp_vec_t t, sbp_vec_t f, sbp_vec_t m) { return wasm_v128_bitselect(t, f, m); }
#endif

static inline sbp_ai_fmt_t sbp_ai_fmt_sbp4(void) {
    /* field order: { msb, one, q, gap, mask, top } */
    sbp_ai_fmt_t f = { 0x0008u, 0x000Cu, 0x0004u, 0x0004u, 0x000Fu, 0x000Du };
    return f;
}

static inline sbp_ai_fmt_t sbp_ai_kernel_fmt(const sbp_uop_cfg_t *c) {
    if (c->msb == 0x8000u) return sbp_ai_fmt_sbp16();
    if (c->msb == 0x0008u) return sbp_ai_fmt_sbp4();
    return sbp_ai_fmt_sbp8();
}

/* 1. GEMM & GEMV (native uint16_t for SBP16/Polar16, native uint8_t for SBP8/Polar8) */
static inline void sbp_k_gemm_u16(const sbp_uop_cfg_t *c, const uint16_t *W, const uint16_t *B_T,
                                  int32_t *Y, size_t M, size_t K, size_t N) {
    sbp_uop_gemm_nt(c, W, B_T, Y, M, K, N);
}

static inline void sbp_k_gemv_u16(const sbp_uop_cfg_t *c, const uint16_t *W, const uint16_t *x,
                                  int32_t *y, size_t M, size_t K) {
    sbp_uop_gemm_nt(c, W, x, y, M, K, 1u);
}

static inline void sbp_k_gemm_u8(const sbp_uop_cfg_t *c, const uint8_t *W, const uint8_t *B_T,
                                 int32_t *Y, size_t M, size_t K, size_t N) {
    sbp_uop_gemm_u8_nt(c, W, B_T, Y, M, K, N);
}

static inline void sbp_k_gemv_u8(const sbp_uop_cfg_t *c, const uint8_t *W, const uint8_t *x,
                                 int32_t *y, size_t M, size_t K) {
    sbp_uop_gemm_u8_nt(c, W, x, y, M, K, 1u);
}

/* 2. Softmax (mirror-safe SIMD shift -> ONE->MSB accum -> SIMD geo div norm) */
static inline void sbp_k_softmax(const sbp_uop_cfg_t *c, const uint32_t *logits,
                                 uint32_t *probs, size_t n, int32_t *beta) {
    if (n == 0u) return;
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    uint32_t max_w = logits[0];
    size_t i = 1u;
#if defined(__AVX2__)
    if (n >= 8u) {
        __m256i vmax = _mm256_loadu_si256((const __m256i *)(const void *)logits);
        for (i = 8u; i + 8u <= n; i += 8u) {
            vmax = _mm256_max_epu32(vmax, _mm256_loadu_si256((const __m256i *)(const void *)(logits + i)));
        }
        uint32_t vmax_s = sbp_hmax_u32(vmax);
        if (vmax_s > max_w) max_w = vmax_s;
    }
#elif defined(__wasm_simd128__)
    if (n >= 4u) {
        v128_t vmax = wasm_v128_load(logits);
        for (i = 4u; i + 4u <= n; i += 4u)
            vmax = wasm_u32x4_max(vmax, wasm_v128_load(logits + i));
        uint32_t m0 = wasm_u32x4_extract_lane(vmax, 0), m1 = wasm_u32x4_extract_lane(vmax, 1);
        uint32_t m2 = wasm_u32x4_extract_lane(vmax, 2), m3 = wasm_u32x4_extract_lane(vmax, 3);
        if (m0 > max_w) max_w = m0;
        if (m1 > max_w) max_w = m1;
        if (m2 > max_w) max_w = m2;
        if (m3 > max_w) max_w = m3;
    }
#endif
    for (; i < n; ++i) if (logits[i] > max_w) max_w = logits[i];

    /* Vectorized mirror-safe shift (AVX2 / WASM SIMD128 / scalar fallback) */
    sbp_ai_softmax_shift_n(&f, logits, max_w, probs, n);

    uint32_t sum_off = f.msb;
    size_t j = 0u;
#if defined(__AVX2__)
    const __m256i v_gap = _mm256_set1_epi32((int32_t)f.gap);
    const __m256i v_msb = _mm256_set1_epi32((int32_t)f.msb);
    const __m256i v_top = _mm256_set1_epi32((int32_t)f.top);
    const __m256i v_one = _mm256_set1_epi32((int32_t)f.one);
    const __m256i v_zero = _mm256_setzero_si256();
    const __m256i v_top1 = _mm256_add_epi32(v_top, _mm256_set1_epi32(1));
    __m256i vdisp = v_zero;
    for (; j + 8u <= n; j += 8u) {
        __m256i vd = _mm256_loadu_si256((const __m256i *)(const void *)(probs + j));
        __m256i vg = _mm256_add_epi32(vd, v_gap);
        __m256i ok = _mm256_andnot_si256(_mm256_cmpgt_epi32(v_msb, vg),
                                         _mm256_cmpgt_epi32(v_top1, vg));
        vg = _mm256_and_si256(vg, ok);
        _mm256_storeu_si256((__m256i *)(void *)(probs + j), vg);
        /* Accumulate valid geometric weights (g - msb >= 0) in vector register (0 stack spills) */
        __m256i dg = _mm256_and_si256(_mm256_sub_epi32(vg, v_msb), ok);
        __m256i pos = _mm256_cmpgt_epi32(dg, v_zero);
        vdisp = _mm256_add_epi32(vdisp, _mm256_and_si256(dg, pos));
    }
    int32_t disp_acc = sbp_hsum_i32(vdisp);
    if (disp_acc != 0) {
        int32_t sw = (int32_t)f.msb + disp_acc;
        if (sw > (int32_t)f.top) sw = (int32_t)f.top;
        sum_off = sbp_ai_lin_add(&f, sum_off, (uint32_t)sw, beta);
    }
    (void)v_one;
#elif defined(__wasm_simd128__)
    const v128_t v_gap = wasm_i32x4_splat((int32_t)f.gap);
    const v128_t v_msb = wasm_i32x4_splat((int32_t)f.msb);
    const v128_t v_top1 = wasm_i32x4_splat((int32_t)f.top + 1);
    const v128_t v_one = wasm_i32x4_splat((int32_t)f.one);
    const v128_t v_zero = wasm_i32x4_splat(0);
    v128_t vdisp = v_zero;
    for (; j + 4u <= n; j += 4u) {
        v128_t vd = wasm_v128_load(probs + j);
        v128_t vg = wasm_i32x4_add(vd, v_gap);
        v128_t ok = wasm_v128_andnot(wasm_i32x4_gt(v_top1, vg), wasm_i32x4_gt(v_msb, vg));
        vg = wasm_v128_and(vg, ok);
        wasm_v128_store(probs + j, vg);
        v128_t dg = wasm_v128_and(wasm_i32x4_sub(vg, v_msb), ok);
        vdisp = wasm_i32x4_add(vdisp, wasm_v128_and(dg, wasm_i32x4_gt(dg, v_zero)));
    }
    int32_t disp_acc = wasm_i32x4_extract_lane(vdisp, 0) + wasm_i32x4_extract_lane(vdisp, 1)
                     + wasm_i32x4_extract_lane(vdisp, 2) + wasm_i32x4_extract_lane(vdisp, 3);
    if (disp_acc != 0) {
        int32_t sw = (int32_t)f.msb + disp_acc;
        if (sw > (int32_t)f.top) sw = (int32_t)f.top;
        sum_off = sbp_ai_lin_add(&f, sum_off, (uint32_t)sw, beta);
    }
    (void)v_one;
#endif
    for (; j < n; ++j) {
        uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)probs[j]);
        if (g < f.msb || g > f.top) g = 0u;
        probs[j] = g;
        sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
    }

    uint32_t sum_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sum_off);
    size_t m = 0u;
#if defined(__AVX2__)
    const __m256i v_sg = _mm256_set1_epi32((int32_t)sum_geo);
    const __m256i v_min2 = _mm256_set1_epi32(2);
    const __m256i v_hi = _mm256_set1_epi32((int32_t)f.top);
    const __m256i v_msk = _mm256_set1_epi32((int32_t)f.mask);
    for (; m + 8u <= n; m += 8u) {
        __m256i vp = _mm256_loadu_si256((const __m256i *)(const void *)(probs + m));
        __m256i sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(vp, _mm256_setzero_si256()),
                            _mm256_cmpeq_epi32(vp, _mm256_set1_epi32(1))),
            _mm256_or_si256(_mm256_cmpeq_epi32(vp, _mm256_set1_epi32((int32_t)(f.mask - 1u))),
                            _mm256_cmpeq_epi32(vp, v_msk)));
        __m256i raw = _mm256_add_epi32(_mm256_sub_epi32(vp, v_sg), v_one);
        __m256i oob = _mm256_or_si256(_mm256_cmpgt_epi32(v_min2, raw),
                                      _mm256_cmpgt_epi32(raw, v_hi));
        if (_mm256_movemask_epi8(_mm256_andnot_si256(sent, oob)) == 0) {
            raw = _mm256_blendv_epi8(raw, vp, sent);
            _mm256_storeu_si256((__m256i *)(void *)(probs + m), raw);
        } else {
            for (size_t k = 0u; k < 8u; ++k)
                probs[m + k] = sbp_ai_softmax_norm(&f, probs[m + k], sum_geo, beta);
        }
    }
#elif defined(__wasm_simd128__)
    const v128_t v_sg = wasm_i32x4_splat((int32_t)sum_geo);
    const v128_t v_min2 = wasm_i32x4_splat(2);
    const v128_t v_hi = wasm_i32x4_splat((int32_t)f.top);
    const v128_t v_msk = wasm_i32x4_splat((int32_t)f.mask);
    const v128_t v_z0 = wasm_i32x4_splat(0);
    for (; m + 4u <= n; m += 4u) {
        v128_t vp = wasm_v128_load(probs + m);
        v128_t sent = wasm_v128_or(
            wasm_v128_or(wasm_i32x4_eq(vp, v_z0), wasm_i32x4_eq(vp, wasm_i32x4_splat(1))),
            wasm_v128_or(wasm_i32x4_eq(vp, wasm_i32x4_splat((int32_t)(f.mask - 1u))),
                         wasm_i32x4_eq(vp, v_msk)));
        v128_t raw = wasm_i32x4_add(wasm_i32x4_sub(vp, v_sg), v_one);
        v128_t oob = wasm_v128_or(wasm_i32x4_gt(v_min2, raw), wasm_i32x4_gt(raw, v_hi));
        if (!wasm_v128_any_true(wasm_v128_andnot(oob, sent))) {
            wasm_v128_store(probs + m, wasm_v128_bitselect(vp, raw, sent));
        } else {
            for (size_t k = 0u; k < 4u; ++k)
                probs[m + k] = sbp_ai_softmax_norm(&f, probs[m + k], sum_geo, beta);
        }
    }
#endif
    for (; m < n; ++m)
        probs[m] = sbp_ai_softmax_norm(&f, probs[m], sum_geo, beta);
}

/* 3. FlashAttention (SBP8/SBP16 & Polar8/Polar16) */
static inline void sbp_k_flash_attn(const sbp_uop_cfg_t *c, const uint32_t *Q,
                                    const uint32_t *K, const uint32_t *V,
                                    uint32_t n_q, uint32_t n_kv, uint32_t d,
                                    uint32_t tile_k, uint32_t *O, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    sbp_flash_attn(&f, Q, K, V, n_q, n_kv, d, tile_k, O, beta);
}

static inline void sbp_k_flash_attn_polar_row(const sbp_uop_cfg_t *c, const uint64_t *q,
                                              const uint64_t *K, const uint64_t *V,
                                              uint32_t pos_q, uint32_t n_kv, uint32_t d,
                                              uint32_t tile_k, uint64_t *o_out) {
    uint8_t w = (c->phase_mask == 0x00FFu) ? 8u : 4u;
    sbp_flash_attn_polar_row(w, w, q, K, V, pos_q, n_kv, d, tile_k, o_out);
}

/* 4. RMSNorm scale (exact log-domain halving sqrt + geo mul) */
static inline void sbp_k_rmsnorm_scale(const sbp_uop_cfg_t *c, const uint32_t *x,
                                       uint32_t mean_sq_geo, uint32_t gamma_geo,
                                       uint32_t *out, size_t n, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    uint32_t rms = sbp_ai_geo_sqrt(&f, mean_sq_geo);
    uint32_t inv_rms = sbp_ai_geo_div(&f, f.one, rms, beta);
    uint32_t sg = sbp_ai_geo_mul(&f, inv_rms, gamma_geo, beta);
    (void)sg;
    size_t i = 0u;
#if defined(__AVX2__)
    if (!sbp_ai_is_sentinel(&f, sg)) {
        const __m256i v_d    = _mm256_set1_epi32((int32_t)sg - (int32_t)f.one);
        const __m256i v_lo   = _mm256_set1_epi32(2);
        const __m256i v_hi   = _mm256_set1_epi32((int32_t)f.top);
        const __m256i v_zero = _mm256_setzero_si256();
        const __m256i v_msk  = _mm256_set1_epi32((int32_t)f.mask);
        for (; i + 8u <= n; i += 8u) {
            __m256i vx   = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));
            __m256i sent = _mm256_or_si256(_mm256_cmpeq_epi32(vx, v_zero),
                                           _mm256_cmpeq_epi32(vx, v_msk));
            __m256i raw  = _mm256_add_epi32(vx, v_d);
            __m256i oob  = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, raw),
                                           _mm256_cmpgt_epi32(raw, v_hi));
            if (_mm256_movemask_epi8(_mm256_andnot_si256(sent, oob)) == 0) {
                raw = _mm256_blendv_epi8(raw, vx, sent);
                _mm256_storeu_si256((__m256i *)(void *)(out + i), raw);
            } else {
                for (size_t k = 0u; k < 8u; ++k)
                    out[i + k] = sbp_ai_rmsnorm_scale(&f, x[i + k], inv_rms, gamma_geo, beta);
            }
        }
    }
#elif defined(__wasm_simd128__)
    if (!sbp_ai_is_sentinel(&f, sg)) {
        const v128_t v_d    = wasm_i32x4_splat((int32_t)sg - (int32_t)f.one);
        const v128_t v_lo   = wasm_i32x4_splat(2);
        const v128_t v_hi   = wasm_i32x4_splat((int32_t)f.top);
        const v128_t v_zero = wasm_i32x4_splat(0);
        const v128_t v_msk  = wasm_i32x4_splat((int32_t)f.mask);
        for (; i + 4u <= n; i += 4u) {
            v128_t vx   = wasm_v128_load(x + i);
            v128_t sent = wasm_v128_or(wasm_i32x4_eq(vx, v_zero), wasm_i32x4_eq(vx, v_msk));
            v128_t raw  = wasm_i32x4_add(vx, v_d);
            v128_t oob  = wasm_v128_or(wasm_i32x4_gt(v_lo, raw), wasm_i32x4_gt(raw, v_hi));
            if (!wasm_v128_any_true(wasm_v128_andnot(oob, sent))) {
                wasm_v128_store(out + i, wasm_v128_bitselect(vx, raw, sent));
            } else {
                for (size_t k = 0u; k < 4u; ++k)
                    out[i + k] = sbp_ai_rmsnorm_scale(&f, x[i + k], inv_rms, gamma_geo, beta);
            }
        }
    }
#endif
    for (; i < n; ++i)
        out[i] = sbp_ai_rmsnorm_scale(&f, x[i], inv_rms, gamma_geo, beta);
}

/* 5. ReLU & Gate complement (sign-mirror) */
static inline void sbp_k_relu(const sbp_uop_cfg_t *c, const uint32_t *x, uint32_t *out, size_t n) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    sbp_ai_relu_n(&f, x, out, n);
}

static inline void sbp_k_gate_comp(const sbp_uop_cfg_t *c, uint32_t unit_off,
                                   const uint32_t *z, uint32_t *out, size_t n) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    sbp_ai_gate_comp_n(&f, unit_off, z, out, n);
}

/* 6. GRU blend (AVX2 fast path; pure P00F vadd on raw SBP numberline codes) */
static inline void sbp_k_gru_blend(const sbp_uop_cfg_t *c, const uint32_t *h,
                                   const uint32_t *h_tilde, const uint32_t *z_geo,
                                   uint32_t *out, size_t n, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    size_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_msb    = _mm256_set1_epi32((int32_t)f.msb);
    const __m256i v_one    = _mm256_set1_epi32((int32_t)f.one);
    const __m256i v_gap    = _mm256_set1_epi32((int32_t)f.gap);
    const __m256i v_mask   = _mm256_set1_epi32((int32_t)f.mask);
    const __m256i v_2mp_m2 = _mm256_set1_epi32((int32_t)(f.mask - 1u));
    const __m256i v_top    = _mm256_set1_epi32((int32_t)f.top);
    const __m256i v_lo     = _mm256_set1_epi32(2);
    const __m256i v_mmax   = _mm256_set1_epi32((int32_t)(f.top - f.gap));
    for (; i + 8u <= n; i += 8u) {
        __m256i vh = _mm256_loadu_si256((const __m256i *)(const void *)(h + i));
        __m256i vt = _mm256_loadu_si256((const __m256i *)(const void *)(h_tilde + i));
        __m256i vz = _mm256_loadu_si256((const __m256i *)(const void *)(z_geo + i));
        __m256i bad = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vh), _mm256_cmpgt_epi32(vh, v_top)),
            _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vt), _mm256_cmpgt_epi32(vt, v_top)),
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vz), _mm256_cmpgt_epi32(vz, v_top))));
        if (_mm256_movemask_epi8(bad) == 0) {
            __m256i dh_w    = sbp_vadd_i32_avx2(v_msb, v_2mp_m2, vt, _mm256_sub_epi32(v_mask, vh));
            __m256i oob1    = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, dh_w), _mm256_cmpgt_epi32(dh_w, v_top));
            __m256i is_eq   = _mm256_cmpeq_epi32(dh_w, v_msb);
            __m256i dneg    = _mm256_cmpgt_epi32(v_msb, dh_w);
            __m256i mag_off = _mm256_min_epi32(v_mmax, _mm256_blendv_epi8(dh_w, _mm256_sub_epi32(v_mask, dh_w), dneg));
            __m256i dh_geo  = _mm256_add_epi32(mag_off, v_gap);
            __m256i sz      = _mm256_cmpgt_epi32(v_msb, vz);
            __m256i mz      = _mm256_blendv_epi8(vz, _mm256_sub_epi32(v_mask, vz), sz);
            __m256i rg      = _mm256_sub_epi32(_mm256_add_epi32(mz, dh_geo), v_one);
            __m256i oob2    = _mm256_andnot_si256(is_eq, _mm256_or_si256(_mm256_cmpgt_epi32(v_msb, rg), _mm256_cmpgt_epi32(rg, v_top)));
            __m256i sm_off  = _mm256_min_epi32(v_top, _mm256_max_epi32(v_msb, _mm256_sub_epi32(rg, v_gap)));
            __m256i sc_off  = _mm256_blendv_epi8(sm_off, _mm256_sub_epi32(v_mask, sm_off), _mm256_xor_si256(dneg, sz));
            __m256i raw     = sbp_vadd_i32_avx2(v_msb, v_2mp_m2, vh, sc_off);
            __m256i oob3    = _mm256_andnot_si256(is_eq, _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, raw), _mm256_cmpgt_epi32(raw, v_top)));
            if (_mm256_movemask_epi8(_mm256_or_si256(_mm256_or_si256(oob1, oob2), oob3)) == 0) {
                _mm256_storeu_si256((__m256i *)(void *)(out + i), _mm256_blendv_epi8(raw, vh, is_eq));
                continue;
            }
        }
        for (size_t k = 0u; k < 8u; ++k)
            out[i + k] = sbp_ai_gru_blend(&f, h[i + k], h_tilde[i + k], z_geo[i + k], beta);
    }
#endif
    for (; i < n; ++i)
        out[i] = sbp_ai_gru_blend(&f, h[i], h_tilde[i], z_geo[i], beta);
}

/* 7. RoPE / PolarSSM wrap-free phase turn (native uint16_t & uint8_t AVX2) */
static inline void sbp_k_rope_u16(const sbp_uop_cfg_t *c, const uint16_t *in,
                                  uint16_t dth, uint16_t *out, size_t n) {
    sbp_uop_turn_n(c, in, dth, out, n);
}

static inline void sbp_k_rope_u8(const sbp_uop_cfg_t *c, const uint8_t *in,
                                 uint8_t dth, uint8_t *out, size_t n) {
    sbp_uop_turn_u8_n(c, in, dth, out, n);
}

/* 8. Optimizer update (mirror-safe SGD / Momentum / AdamW) */
static inline void sbp_k_opt_update(const sbp_uop_cfg_t *c, const uint32_t *w,
                                    const uint32_t *decay_off, const uint32_t *step_off,
                                    uint32_t *out, size_t n, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    size_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)f.msb);
    const __m256i v_lo   = _mm256_set1_epi32(2);
    const __m256i v_hi   = _mm256_set1_epi32((int32_t)f.top);
    const __m256i v_1    = _mm256_set1_epi32(1);
    const __m256i v_zero = _mm256_setzero_si256();
    for (; i + 8u <= n; i += 8u) {
        __m256i vw  = _mm256_loadu_si256((const __m256i *)(const void *)(w + i));
        __m256i vd  = _mm256_loadu_si256((const __m256i *)(const void *)(decay_off + i));
        __m256i vs  = _mm256_loadu_si256((const __m256i *)(const void *)(step_off + i));
        __m256i sw  = _mm256_cmpgt_epi32(v_msb, vw);
        __m256i sd  = _mm256_cmpgt_epi32(v_msb, vd);
        __m256i ss  = _mm256_cmpgt_epi32(v_msb, vs);
        __m256i dw  = _mm256_sub_epi32(_mm256_add_epi32(vw, _mm256_and_si256(sw, v_1)), v_msb);
        __m256i dd  = _mm256_sub_epi32(_mm256_add_epi32(vd, _mm256_and_si256(sd, v_1)), v_msb);
        __m256i ds  = _mm256_sub_epi32(_mm256_add_epi32(vs, _mm256_and_si256(ss, v_1)), v_msb);
        __m256i net = _mm256_sub_epi32(_mm256_sub_epi32(dw, dd), ds);
        __m256i neg = _mm256_cmpgt_epi32(v_zero, net);
        __m256i raw = _mm256_add_epi32(_mm256_sub_epi32(v_msb, _mm256_and_si256(neg, v_1)), net);
        __m256i oob = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, raw),
                                      _mm256_cmpgt_epi32(raw, v_hi));
        if (_mm256_movemask_epi8(oob) == 0) {
            _mm256_storeu_si256((__m256i *)(void *)(out + i), raw);
        } else {
            for (size_t k = 0u; k < 8u; ++k)
                out[i + k] = sbp_ai_opt_update(&f, w[i + k], decay_off[i + k], step_off[i + k], beta);
        }
    }
#elif defined(__wasm_simd128__)
    const v128_t v_msb  = wasm_i32x4_splat((int32_t)f.msb);
    const v128_t v_lo   = wasm_i32x4_splat(2);
    const v128_t v_hi   = wasm_i32x4_splat((int32_t)f.top);
    const v128_t v_1    = wasm_i32x4_splat(1);
    const v128_t v_zero = wasm_i32x4_splat(0);
    for (; i + 4u <= n; i += 4u) {
        v128_t vw  = wasm_v128_load(w + i);
        v128_t vd  = wasm_v128_load(decay_off + i);
        v128_t vs  = wasm_v128_load(step_off + i);
        v128_t sw  = wasm_i32x4_gt(v_msb, vw);
        v128_t sd  = wasm_i32x4_gt(v_msb, vd);
        v128_t ss  = wasm_i32x4_gt(v_msb, vs);
        v128_t dw  = wasm_i32x4_sub(wasm_i32x4_add(vw, wasm_v128_and(sw, v_1)), v_msb);
        v128_t dd  = wasm_i32x4_sub(wasm_i32x4_add(vd, wasm_v128_and(sd, v_1)), v_msb);
        v128_t ds  = wasm_i32x4_sub(wasm_i32x4_add(vs, wasm_v128_and(ss, v_1)), v_msb);
        v128_t net = wasm_i32x4_sub(wasm_i32x4_sub(dw, dd), ds);
        v128_t neg = wasm_i32x4_gt(v_zero, net);
        v128_t raw = wasm_i32x4_add(wasm_i32x4_sub(v_msb, wasm_v128_and(neg, v_1)), net);
        v128_t oob = wasm_v128_or(wasm_i32x4_gt(v_lo, raw), wasm_i32x4_gt(raw, v_hi));
        if (!wasm_v128_any_true(oob)) {
            wasm_v128_store(out + i, raw);
        } else {
            for (size_t k = 0u; k < 4u; ++k)
                out[i + k] = sbp_ai_opt_update(&f, w[i + k], decay_off[i + k], step_off[i + k], beta);
        }
    }
#endif
    for (; i < n; ++i)
        out[i] = sbp_ai_opt_update(&f, w[i], decay_off[i], step_off[i], beta);
}

/* 9. Sigmoid & Nonlinears — native exact SBP integer forms (zero exp(), zero float!)
 *    - sigmoid(x): exact odd-symmetric rational SBP curve 0.5 + 0.5*d/(|d| + half_step)
 *    - tanh(x):    signed odd-mirror curve centered on MSB (tanh(0) = MSB)
 *    - silu(x):    x * sigmoid(x) (sigmoid mapped onto <= ONE log-factor)
 *    - swiglu(x,g): silu(g) * x
 *    - leaky_relu(x, alpha): x if x >= MSB else sign-preserving scale by alpha
 *    - gelu(x):    x * sigmoid(2*x) (pure log-space add, zero float 1.702 const) */
static inline uint32_t sbp_k_sigmoid_one(const sbp_ai_fmt_t *f, uint32_t x_off,
                                         uint32_t half_step, int32_t *beta) {
    (void)beta;
    if (sbp_ai_is_sentinel(f, x_off)) return x_off;
    if (half_step == 0u) return f->msb;
    int32_t d = (x_off < f->msb)
        ? ((int32_t)x_off + 1 - (int32_t)f->msb)
        : ((int32_t)x_off - (int32_t)f->msb);
    /* Exact branchless shift-linear odd-symmetric curve (matches AVX2 bit-for-bit!) */
    int32_t frac = d >> 1;
    if (frac < -(int32_t)half_step) frac = -(int32_t)half_step;
    if (frac >  (int32_t)half_step) frac =  (int32_t)half_step;
    int32_t raw = (int32_t)f->msb + (int32_t)half_step + frac;
    if (raw > (int32_t)f->top) raw = (int32_t)f->top;
    return (uint32_t)raw;
}

#if defined(SBP_VEC_LANES)
static inline sbp_vec_t sbp_v_keep_mask(const sbp_ai_fmt_t *f, sbp_vec_t vx) {
    return sbp_v_or(sbp_v_eq(vx, sbp_v_splat((int32_t)f->msb)),
           sbp_v_or(sbp_v_eq(vx, sbp_v_splat(0)),
                    sbp_v_eq(vx, sbp_v_splat((int32_t)f->mask))));
}
static inline sbp_vec_t sbp_v_disp(const sbp_ai_fmt_t *f, sbp_vec_t vx) {
    sbp_vec_t v_msb = sbp_v_splat((int32_t)f->msb);
    sbp_vec_t neg   = sbp_v_gt(v_msb, vx);
    return sbp_v_sub(sbp_v_add(vx, sbp_v_and(neg, sbp_v_splat(1))), v_msb);
}
static inline sbp_vec_t sbp_v_from_disp(const sbp_ai_fmt_t *f, sbp_vec_t d) {
    sbp_vec_t v_msb = sbp_v_splat((int32_t)f->msb);
    sbp_vec_t neg   = sbp_v_gt(sbp_v_splat(0), d);
    sbp_vec_t raw   = sbp_v_add(sbp_v_sub(v_msb, sbp_v_and(neg, sbp_v_splat(1))), d);
    return sbp_v_max(sbp_v_splat(2), sbp_v_min(sbp_v_splat((int32_t)f->top), raw));
}
static inline sbp_vec_t sbp_v_sig_att(const sbp_ai_fmt_t *f, sbp_vec_t d, uint32_t half_step) {
    sbp_vec_t hs   = sbp_v_splat((int32_t)half_step);
    sbp_vec_t frac = sbp_v_max(sbp_v_splat(-(int32_t)half_step), sbp_v_min(hs, sbp_v_shr1(d)));
    sbp_vec_t sig  = sbp_v_min(sbp_v_splat((int32_t)f->top),
                               sbp_v_add(sbp_v_add(sbp_v_splat((int32_t)f->msb), hs), frac));
    return sbp_v_sub(sig, sbp_v_splat((int32_t)(f->msb + 2u * half_step)));
}
static inline sbp_vec_t sbp_v_scale_signed(const sbp_ai_fmt_t *f, sbp_vec_t vx, sbp_vec_t delta) {
    sbp_vec_t v_msb  = sbp_v_splat((int32_t)f->msb);
    sbp_vec_t v_mask = sbp_v_splat((int32_t)f->mask);
    sbp_vec_t neg    = sbp_v_gt(v_msb, vx);
    sbp_vec_t mag    = sbp_v_sel(sbp_v_sub(v_mask, vx), vx, neg);
    sbp_vec_t sc     = sbp_v_max(v_msb, sbp_v_min(sbp_v_splat((int32_t)f->top), sbp_v_add(mag, delta)));
    return sbp_v_sel(sbp_v_sub(v_mask, sc), sc, neg);
}
#endif

static inline void sbp_k_sigmoid(const sbp_uop_cfg_t *c, const uint32_t *x,
                                 uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    size_t i = 0u;
#if defined(SBP_VEC_LANES)
    if (half_step > 0u) {
        sbp_vec_t v_msb  = sbp_v_splat((int32_t)f.msb);
        sbp_vec_t v_hs   = sbp_v_splat((int32_t)half_step);
        sbp_vec_t v_nhs  = sbp_v_splat(-(int32_t)half_step);
        sbp_vec_t v_top  = sbp_v_splat((int32_t)f.top);
        sbp_vec_t v_mask = sbp_v_splat((int32_t)f.mask);
        sbp_vec_t v_zero = sbp_v_splat(0);
        for (; i + SBP_VEC_LANES <= n; i += SBP_VEC_LANES) {
            sbp_vec_t vx   = sbp_v_load(x + i);
            sbp_vec_t sent = sbp_v_or(sbp_v_eq(vx, v_zero), sbp_v_eq(vx, v_mask));
            sbp_vec_t frac = sbp_v_max(v_nhs, sbp_v_min(v_hs, sbp_v_shr1(sbp_v_disp(&f, vx))));
            sbp_vec_t raw  = sbp_v_min(v_top, sbp_v_add(sbp_v_add(v_msb, v_hs), frac));
            sbp_v_store(out + i, sbp_v_sel(vx, raw, sent));
        }
    }
#endif
    for (; i < n; ++i) out[i] = sbp_k_sigmoid_one(&f, x[i], half_step, beta);
}

static inline uint32_t sbp_k_tanh_one(const sbp_ai_fmt_t *f, uint32_t x_off,
                                      uint32_t half_step, int32_t *beta) {
    uint32_t sig = sbp_k_sigmoid_one(f, x_off, half_step, beta);
    /* Centered odd-symmetric tanh: maps sigmoid in [msb, msb+2*half_step] onto [-2*hs, +2*hs] */
    int32_t d = 2 * ((int32_t)sig - (int32_t)(f->msb + half_step));
    return sbp_ai_lin_clamp_rebase(f, (d < 0) ? ((int32_t)f->msb - 1 + d) : ((int32_t)f->msb + d), beta);
}

static inline void sbp_k_tanh(const sbp_uop_cfg_t *c, const uint32_t *x,
                              uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    size_t i = 0u;
#if defined(SBP_VEC_LANES)
    if (half_step > 0u) {
        sbp_vec_t v_hs  = sbp_v_splat((int32_t)half_step);
        sbp_vec_t v_nhs = sbp_v_splat(-(int32_t)half_step);
        for (; i + SBP_VEC_LANES <= n; i += SBP_VEC_LANES) {
            sbp_vec_t vx   = sbp_v_load(x + i);
            sbp_vec_t sent = sbp_v_or(
                sbp_v_or(sbp_v_eq(vx, sbp_v_splat(0)),
                         sbp_v_eq(vx, sbp_v_splat(1))),
                sbp_v_or(sbp_v_eq(vx, sbp_v_splat((int32_t)(f.mask - 1u))),
                         sbp_v_eq(vx, sbp_v_splat((int32_t)f.mask))));
            sbp_vec_t frac = sbp_v_max(v_nhs, sbp_v_min(v_hs, sbp_v_shr1(sbp_v_disp(&f, vx))));
            sbp_vec_t raw  = sbp_v_from_disp(&f, sbp_v_shl1(frac));
            sbp_v_store(out + i, sbp_v_sel(vx, raw, sent));
        }
    }
#endif
    for (; i < n; ++i) out[i] = sbp_k_tanh_one(&f, x[i], half_step, beta);
}

/* Sign-preserving conversion of linear offset word -> geometric word around ONE */
static inline uint32_t sbp_k_sig_to_geo_att(const sbp_ai_fmt_t *f, uint32_t sig_off, uint32_t half_step) {
    /* sigmoid=1.0 (msb+2*half_step) maps to ONE; smaller sigmoid maps strictly < ONE */
    int32_t att = (int32_t)sig_off - (int32_t)(f->msb + 2u * half_step);
    int32_t g = (int32_t)f->one + att;
    return (g < (int32_t)f->msb) ? f->msb : (uint32_t)g;
}

static inline uint32_t sbp_k_scale_signed_geo(const sbp_ai_fmt_t *f, uint32_t x_off,
                                              uint32_t factor_geo, int32_t *beta) {
    if (sbp_ai_is_sentinel(f, x_off) || x_off == f->msb) return x_off;
    uint8_t neg = (uint8_t)(x_off < f->msb);
    uint32_t mag_off = neg ? (f->mask - x_off) : x_off;
    uint32_t mag_geo = (uint32_t)sbp_ai_off_to_geo(f, (int32_t)mag_off);
    uint32_t scaled_geo = sbp_ai_geo_mul(f, mag_geo, factor_geo, beta);
    int32_t scaled_off_s = sbp_ai_geo_to_off(f, (int32_t)scaled_geo);
    if (scaled_off_s < (int32_t)f->msb) return f->msb; /* underflowed magnitude clamps to 0 */
    uint32_t scaled_off = (uint32_t)scaled_off_s;
    return neg ? (f->mask - scaled_off) : scaled_off;
}

static inline void sbp_k_silu(const sbp_uop_cfg_t *c, const uint32_t *x,
                              uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    size_t i = 0u;
#if defined(SBP_VEC_LANES)
    if (half_step > 0u) {
        for (; i + SBP_VEC_LANES <= n; i += SBP_VEC_LANES) {
            sbp_vec_t vx  = sbp_v_load(x + i);
            sbp_vec_t att = sbp_v_sig_att(&f, sbp_v_disp(&f, vx), half_step);
            sbp_vec_t res = sbp_v_scale_signed(&f, vx, att);
            sbp_v_store(out + i, sbp_v_sel(vx, res, sbp_v_keep_mask(&f, vx)));
        }
    }
#endif
    for (; i < n; ++i) {
        uint32_t sig_g = sbp_k_sig_to_geo_att(&f, sbp_k_sigmoid_one(&f, x[i], half_step, beta), half_step);
        out[i] = sbp_k_scale_signed_geo(&f, x[i], sig_g, beta);
    }
}

static inline void sbp_k_swiglu(const sbp_uop_cfg_t *c, const uint32_t *x, const uint32_t *g,
                                uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    size_t i = 0u;
#if defined(SBP_VEC_LANES)
    if (half_step > 0u) {
        sbp_vec_t v_msb  = sbp_v_splat((int32_t)f.msb);
        sbp_vec_t v_mask = sbp_v_splat((int32_t)f.mask);
        sbp_vec_t v_off  = sbp_v_splat((int32_t)f.gap - (int32_t)f.one);
        for (; i + SBP_VEC_LANES <= n; i += SBP_VEC_LANES) {
            sbp_vec_t vx   = sbp_v_load(x + i);
            sbp_vec_t vg   = sbp_v_load(g + i);
            sbp_vec_t att  = sbp_v_sig_att(&f, sbp_v_disp(&f, vg), half_step);
            sbp_vec_t ng   = sbp_v_gt(v_msb, vg);
            sbp_vec_t gmag = sbp_v_sel(sbp_v_sub(v_mask, vg), vg, ng);
            sbp_vec_t sg   = sbp_v_max(v_msb, sbp_v_min(sbp_v_splat((int32_t)f.top), sbp_v_add(gmag, att)));
            sbp_vec_t res  = sbp_v_scale_signed(&f, vx, sbp_v_add(sg, v_off));
            res = sbp_v_sel(sbp_v_sub(v_mask, res), res, ng);
            sbp_v_store(out + i, sbp_v_sel(vx, res, sbp_v_keep_mask(&f, vx)));
        }
    }
#endif
    for (; i < n; ++i) {
        uint32_t sig_g = sbp_k_sig_to_geo_att(&f, sbp_k_sigmoid_one(&f, g[i], half_step, beta), half_step);
        uint32_t sg = sbp_k_scale_signed_geo(&f, g[i], sig_g, beta);
        uint32_t sg_mag = (sg < f.msb) ? (f.mask - sg) : sg;
        uint32_t sg_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sg_mag);
        uint32_t res = sbp_k_scale_signed_geo(&f, x[i], sg_geo, beta);
        out[i] = (sg < f.msb && !sbp_ai_is_sentinel(&f, res)) ? (f.mask - res) : res;
    }
}

static inline void sbp_k_gelu(const sbp_uop_cfg_t *c, const uint32_t *x,
                              uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    size_t i = 0u;
#if defined(SBP_VEC_LANES)
    if (half_step > 0u) {
        for (; i + SBP_VEC_LANES <= n; i += SBP_VEC_LANES) {
            sbp_vec_t vx  = sbp_v_load(x + i);
            sbp_vec_t att = sbp_v_sig_att(&f, sbp_v_shl1(sbp_v_disp(&f, vx)), half_step);
            sbp_vec_t res = sbp_v_scale_signed(&f, vx, att);
            sbp_v_store(out + i, sbp_v_sel(vx, res, sbp_v_keep_mask(&f, vx)));
        }
    }
#endif
    for (; i < n; ++i) {
        uint32_t x2 = sbp_ai_lin_add(&f, x[i], x[i], beta); /* 2*x in linear domain */
        uint32_t sig_g = sbp_k_sig_to_geo_att(&f, sbp_k_sigmoid_one(&f, x2, half_step, beta), half_step);
        out[i] = sbp_k_scale_signed_geo(&f, x[i], sig_g, beta);
    }
}

static inline void sbp_k_leaky_relu(const sbp_uop_cfg_t *c, const uint32_t *x,
                                    uint32_t alpha_geo, uint32_t *out, size_t n, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    size_t i = 0u;
#if defined(SBP_VEC_LANES)
    if (!sbp_ai_is_sentinel(&f, alpha_geo)) {
        sbp_vec_t v_da  = sbp_v_splat((int32_t)alpha_geo - (int32_t)f.one);
        sbp_vec_t v_m1  = sbp_v_splat((int32_t)f.msb - 1);
        for (; i + SBP_VEC_LANES <= n; i += SBP_VEC_LANES) {
            sbp_vec_t vx   = sbp_v_load(x + i);
            sbp_vec_t keep = sbp_v_or(sbp_v_gt(vx, v_m1), sbp_v_keep_mask(&f, vx));
            sbp_v_store(out + i, sbp_v_sel(vx, sbp_v_scale_signed(&f, vx, v_da), keep));
        }
    }
#endif
    for (; i < n; ++i) {
        out[i] = (x[i] >= f.msb) ? x[i] : sbp_k_scale_signed_geo(&f, x[i], alpha_geo, beta);
    }
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_AI_KERNEL_H */
