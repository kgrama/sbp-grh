/*
 * sbp_cnn_rnn.h — Pure 32-bit CNN, RNN, and Tensor primitives for SBP-ML.
 *
 * Formats supported across all three families:
 *   - SBP8  (idx=3, lin=5)
 *   - SBP16 (idx=4, lin=12, default)
 *   - Polar8  (4:4 & 7:1)
 *   - Polar16 (8:8)
 *
 * Strictly zero float, zero double, zero uint64_t, zero int64_t, zero LUTs.
 * Builds directly on sdk/ml/sbp_ml.h.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_CNN_RNN_H
#define SBP_CNN_RNN_H

#include <stdint.h>
#include <stddef.h>
#include "sbp_ml.h"
#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================= */
/* 1. Tensor Primitives (up to 4D strided view, pure uint32_t indexing)      */
/* ========================================================================= */

typedef struct {
    uint32_t ndim;
    uint32_t shape[4];
    uint32_t stride[4];
    uint8_t  bits;   /* 8 or 16 */
    uint8_t  polar;  /* 0 = SBP, 1 = Polar */
} sbp_tensor_desc_t;

static inline uint32_t sbp_tensor_numel(const sbp_tensor_desc_t *t) {
    uint32_t n = 1u;
    for (uint32_t i = 0u; i < t->ndim && i < 4u; i++) n *= t->shape[i];
    return n;
}

static inline sbp_tensor_desc_t sbp_tensor_make_contig(
    uint32_t ndim, const uint32_t *shape, uint8_t bits, uint8_t polar) {
    sbp_tensor_desc_t d;
    d.ndim = (ndim > 4u) ? 4u : ndim;
    d.bits = (bits == 8u) ? 8u : 16u;
    d.polar = polar ? 1u : 0u;
    for (uint32_t i = 0u; i < 4u; i++) {
        d.shape[i] = (i < d.ndim) ? shape[i] : 1u;
        d.stride[i] = 1u;
    }
    for (int32_t i = (int32_t)d.ndim - 2; i >= 0; i--) {
        d.stride[i] = d.stride[i + 1] * d.shape[i + 1];
    }
    return d;
}

static inline uint32_t sbp_tensor_offset(const sbp_tensor_desc_t *t, const uint32_t *idx) {
    uint32_t off = 0u;
    for (uint32_t i = 0u; i < t->ndim && i < 4u; i++) off += idx[i] * t->stride[i];
    return off;
}

static inline void sbp_tensor_transpose2d_sbp8(
    const uint8_t *src, uint8_t *dst, uint32_t rows, uint32_t cols) {
    for (uint32_t r = 0u; r < rows; r++)
        for (uint32_t c = 0u; c < cols; c++)
            dst[c * rows + r] = src[r * cols + c];
}

static inline void sbp_tensor_transpose2d_sbp16(
    const uint16_t *src, uint16_t *dst, uint32_t rows, uint32_t cols) {
    for (uint32_t r = 0u; r < rows; r++)
        for (uint32_t c = 0u; c < cols; c++)
            dst[c * rows + r] = src[r * cols + c];
}

static inline void sbp_tensor_broadcast_add_sbp8(
    const uint8_t *x, const uint8_t *bias, uint8_t *out,
    uint32_t rows, uint32_t cols, int32_t *beta) {
#if defined(__AVX2__)
    const __m256i v_msb    = _mm256_set1_epi32((int32_t)SBP_ML_SBP8_MSB);
    const __m256i v_2mp_m2 = _mm256_set1_epi32((int32_t)(SBP_ML_SBP8_MASK - 1u));
    const __m256i v_lo     = _mm256_set1_epi32(2);
    const __m256i v_hi     = _mm256_set1_epi32(0xFD);
#endif
    for (uint32_t r = 0u; r < rows; r++) {
        const uint8_t *xr = x + r * cols;
        uint8_t *orow = out + r * cols;
        uint32_t c = 0u;
#if defined(__AVX2__)
        for (; c + 8u <= cols; c += 8u) {
            __m256i va   = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(xr + c)));
            __m256i vb   = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(bias + c)));
            __m256i sent = _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, va), _mm256_cmpgt_epi32(va, v_hi)),
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vb), _mm256_cmpgt_epi32(vb, v_hi)));
            __m256i raw  = sbp_vadd_i32_avx2(v_msb, v_2mp_m2, va, vb);
            __m256i oob  = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, raw), _mm256_cmpgt_epi32(raw, v_hi));
            if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
                __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(raw), _mm256_extracti128_si256(raw, 1));
                _mm_storel_epi64((__m128i *)(void *)(orow + c), _mm_packus_epi16(p16, p16));
            } else {
                for (uint32_t k = 0u; k < 8u; ++k) orow[c + k] = sbp_ml_sbp8_add(xr[c + k], bias[c + k], beta);
            }
        }
#endif
        for (; c < cols; c++) orow[c] = sbp_ml_sbp8_add(xr[c], bias[c], beta);
    }
}

static inline void sbp_tensor_broadcast_add_sbp16(
    const uint16_t *x, const uint16_t *bias, uint16_t *out,
    uint32_t rows, uint32_t cols, int32_t *beta) {
#if defined(__AVX2__)
    const __m256i v_msb    = _mm256_set1_epi32((int32_t)SBP_ML_SBP16_MSB);
    const __m256i v_2mp_m2 = _mm256_set1_epi32((int32_t)(SBP_ML_SBP16_MASK - 1u));
    const __m256i v_lo     = _mm256_set1_epi32(2);
    const __m256i v_hi     = _mm256_set1_epi32(0xFFFD);
#endif
    for (uint32_t r = 0u; r < rows; r++) {
        const uint16_t *xr = x + r * cols;
        uint16_t *orow = out + r * cols;
        uint32_t c = 0u;
#if defined(__AVX2__)
        for (; c + 8u <= cols; c += 8u) {
            __m256i va   = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(xr + c)));
            __m256i vb   = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(bias + c)));
            __m256i sent = _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, va), _mm256_cmpgt_epi32(va, v_hi)),
                _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vb), _mm256_cmpgt_epi32(vb, v_hi)));
            __m256i raw  = sbp_vadd_i32_avx2(v_msb, v_2mp_m2, va, vb);
            __m256i oob  = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, raw), _mm256_cmpgt_epi32(raw, v_hi));
            if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
                __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(raw), _mm256_extracti128_si256(raw, 1));
                _mm_storeu_si128((__m128i *)(void *)(orow + c), p16);
            } else {
                for (uint32_t k = 0u; k < 8u; ++k) orow[c + k] = sbp_ml_sbp16_add(xr[c + k], bias[c + k], beta);
            }
        }
#endif
        for (; c < cols; c++) orow[c] = sbp_ml_sbp16_add(xr[c], bias[c], beta);
    }
}

static inline void sbp_tensor_hadamard_sbp8(
    const uint8_t *a, const uint8_t *b, uint8_t *out, uint32_t n, int32_t *beta) {
    uint32_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)SBP_ML_SBP8_MSB);
    const __m256i v_one  = _mm256_set1_epi32((int32_t)SBP_ML_SBP8_ONE);
    const __m256i v_mask = _mm256_set1_epi32((int32_t)SBP_ML_SBP8_MASK);
    const __m256i v_lo   = _mm256_set1_epi32(2);
    const __m256i v_hi   = _mm256_set1_epi32(0xFD);
    for (; i + 8u <= n; i += 8u) {
        __m256i va = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(a + i)));
        __m256i vb = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(b + i)));
        __m256i sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, va), _mm256_cmpgt_epi32(va, v_hi)),
            _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vb), _mm256_cmpgt_epi32(vb, v_hi)));
        __m256i sa  = _mm256_cmpgt_epi32(v_msb, va);
        __m256i sb  = _mm256_cmpgt_epi32(v_msb, vb);
        __m256i ma  = _mm256_blendv_epi8(va, _mm256_sub_epi32(v_mask, va), sa);
        __m256i mb  = _mm256_blendv_epi8(vb, _mm256_sub_epi32(v_mask, vb), sb);
        __m256i rg  = _mm256_sub_epi32(_mm256_add_epi32(ma, mb), v_one);
        __m256i oob = _mm256_or_si256(_mm256_cmpgt_epi32(v_msb, rg), _mm256_cmpgt_epi32(rg, v_hi));
        if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
            __m256i res = _mm256_blendv_epi8(rg, _mm256_sub_epi32(v_mask, rg), _mm256_xor_si256(sa, sb));
            __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(res), _mm256_extracti128_si256(res, 1));
            _mm_storel_epi64((__m128i *)(void *)(out + i), _mm_packus_epi16(p16, p16));
        } else {
            for (uint32_t k = 0u; k < 8u; ++k) out[i + k] = sbp_ml_sbp8_mul(a[i + k], b[i + k], beta);
        }
    }
#endif
    for (; i < n; i++) out[i] = sbp_ml_sbp8_mul(a[i], b[i], beta);
}

static inline void sbp_tensor_hadamard_sbp16(
    const uint16_t *a, const uint16_t *b, uint16_t *out, uint32_t n, int32_t *beta) {
    uint32_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)SBP_ML_SBP16_MSB);
    const __m256i v_one  = _mm256_set1_epi32((int32_t)SBP_ML_SBP16_ONE);
    const __m256i v_mask = _mm256_set1_epi32((int32_t)SBP_ML_SBP16_MASK);
    const __m256i v_lo   = _mm256_set1_epi32(2);
    const __m256i v_hi   = _mm256_set1_epi32(0xFFFD);
    for (; i + 8u <= n; i += 8u) {
        __m256i va = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(a + i)));
        __m256i vb = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(b + i)));
        __m256i sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, va), _mm256_cmpgt_epi32(va, v_hi)),
            _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vb), _mm256_cmpgt_epi32(vb, v_hi)));
        __m256i sa  = _mm256_cmpgt_epi32(v_msb, va);
        __m256i sb  = _mm256_cmpgt_epi32(v_msb, vb);
        __m256i ma  = _mm256_blendv_epi8(va, _mm256_sub_epi32(v_mask, va), sa);
        __m256i mb  = _mm256_blendv_epi8(vb, _mm256_sub_epi32(v_mask, vb), sb);
        __m256i rg  = _mm256_sub_epi32(_mm256_add_epi32(ma, mb), v_one);
        __m256i oob = _mm256_or_si256(_mm256_cmpgt_epi32(v_msb, rg), _mm256_cmpgt_epi32(rg, v_hi));
        if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
            __m256i res = _mm256_blendv_epi8(rg, _mm256_sub_epi32(v_mask, rg), _mm256_xor_si256(sa, sb));
            __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(res), _mm256_extracti128_si256(res, 1));
            _mm_storeu_si128((__m128i *)(void *)(out + i), p16);
        } else {
            for (uint32_t k = 0u; k < 8u; ++k) out[i + k] = sbp_ml_sbp16_mul(a[i + k], b[i + k], beta);
        }
    }
#endif
    for (; i < n; i++) out[i] = sbp_ml_sbp16_mul(a[i], b[i], beta);
}

static inline void sbp_tensor_hadamard_p8_44(
    const uint8_t *a, const uint8_t *b, uint8_t *out, uint32_t n, int32_t *beta) {
    for (uint32_t i = 0u; i < n; i++) out[i] = sbp_ml_p8_44_mul(a[i], b[i], beta);
}

static inline void sbp_tensor_hadamard_p16_88(
    const uint16_t *a, const uint16_t *b, uint16_t *out, uint32_t n, int32_t *beta) {
    for (uint32_t i = 0u; i < n; i++) out[i] = sbp_ml_p16_88_mul(a[i], b[i], beta);
}

static inline uint8_t sbp_tensor_reduce_sum_sbp8(const uint8_t *x, uint32_t n, int32_t *beta) {
    uint8_t acc = (uint8_t)SBP_ML_SBP8_MSB;
    for (uint32_t i = 0u; i < n; i++) acc = sbp_ml_sbp8_add(acc, x[i], beta);
    return acc;
}

static inline uint16_t sbp_tensor_reduce_sum_sbp16(const uint16_t *x, uint32_t n, int32_t *beta) {
    uint16_t acc = (uint16_t)SBP_ML_SBP16_MSB;
    for (uint32_t i = 0u; i < n; i++) acc = sbp_ml_sbp16_add(acc, x[i], beta);
    return acc;
}

static inline uint8_t sbp_tensor_reduce_max_sbp8(const uint8_t *x, uint32_t n) {
    if (n == 0u) return (uint8_t)SBP_ML_SBP8_MSB;
    uint8_t m = x[0];
    uint32_t i = 1u;
#if defined(__AVX2__)
    if (n >= 32u) {
        __m256i vmax = _mm256_loadu_si256((const __m256i *)(const void *)x);
        for (i = 32u; i + 32u <= n; i += 32u)
            vmax = _mm256_max_epu8(vmax, _mm256_loadu_si256((const __m256i *)(const void *)(x + i)));
        __m128i r = _mm_max_epu8(_mm256_castsi256_si128(vmax), _mm256_extracti128_si256(vmax, 1));
        r = _mm_max_epu8(r, _mm_srli_si128(r, 8));
        r = _mm_max_epu8(r, _mm_srli_si128(r, 4));
        r = _mm_max_epu8(r, _mm_srli_si128(r, 2));
        r = _mm_max_epu8(r, _mm_srli_si128(r, 1));
        m = (uint8_t)_mm_cvtsi128_si32(r);
    }
#endif
    for (; i < n; i++) if (x[i] > m) m = x[i];
    return m;
}

static inline uint16_t sbp_tensor_reduce_max_sbp16(const uint16_t *x, uint32_t n) {
    if (n == 0u) return (uint16_t)SBP_ML_SBP16_MSB;
    uint16_t m = x[0];
    uint32_t i = 1u;
#if defined(__AVX2__)
    if (n >= 16u) {
        __m256i vmax = _mm256_loadu_si256((const __m256i *)(const void *)x);
        for (i = 16u; i + 16u <= n; i += 16u)
            vmax = _mm256_max_epu16(vmax, _mm256_loadu_si256((const __m256i *)(const void *)(x + i)));
        __m128i r = _mm_max_epu16(_mm256_castsi256_si128(vmax), _mm256_extracti128_si256(vmax, 1));
        r = _mm_max_epu16(r, _mm_srli_si128(r, 8));
        r = _mm_max_epu16(r, _mm_srli_si128(r, 4));
        r = _mm_max_epu16(r, _mm_srli_si128(r, 2));
        m = (uint16_t)_mm_cvtsi128_si32(r);
    }
#endif
    for (; i < n; i++) if (x[i] > m) m = x[i];
    return m;
}

/* ========================================================================= */
/* 2. CNN Primitives (Conv2D & MaxPool2D across SBP/Polar 8 & 16)            */
/* ========================================================================= */

/* Exact P00F_TwoReadings.v sign-aware geo->off switch for SBP8/SBP16 products */
static inline uint32_t sbp_cr_geo_to_off(const sbp_ai_fmt_t *f, uint32_t prod_geo) {
    if (sbp_ai_is_sentinel(f, prod_geo)) return (uint32_t)f->msb;
    return (prod_geo < f->msb)
        ? (f->mask - (uint32_t)sbp_ai_geo_to_off(f, (int32_t)(f->mask - prod_geo)))
        : (uint32_t)sbp_ai_geo_to_off(f, (int32_t)prod_geo);
}

static inline void sbp_cnn_conv2d_sbp8(
    const uint8_t *img, uint32_t H, uint32_t W,
    const uint8_t *kern, uint32_t kH, uint32_t kW,
    uint8_t *out, uint32_t stride, int32_t *beta) {
    const sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    uint32_t oH = (H >= kH) ? ((H - kH) / stride + 1u) : 0u;
    uint32_t oW = (W >= kW) ? ((W - kW) / stride + 1u) : 0u;
    for (uint32_t y = 0u; y < oH; y++) {
        for (uint32_t x = 0u; x < oW; x++) {
            uint8_t acc = (uint8_t)SBP_ML_SBP8_MSB;
            for (uint32_t ky = 0u; ky < kH; ky++) {
                for (uint32_t kx = 0u; kx < kW; kx++) {
                    uint8_t prod = (uint8_t)sbp_cr_geo_to_off(&f, (uint32_t)sbp_ml_sbp8_mul(
                        img[(y * stride + ky) * W + (x * stride + kx)],
                        kern[ky * kW + kx], beta));
                    acc = sbp_ml_sbp8_add(acc, prod, beta);
                }
            }
            out[y * oW + x] = acc;
        }
    }
}

static inline void sbp_cnn_conv2d_sbp16(
    const uint16_t *img, uint32_t H, uint32_t W,
    const uint16_t *kern, uint32_t kH, uint32_t kW,
    uint16_t *out, uint32_t stride, int32_t *beta) {
    const sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t oH = (H >= kH) ? ((H - kH) / stride + 1u) : 0u;
    uint32_t oW = (W >= kW) ? ((W - kW) / stride + 1u) : 0u;
    for (uint32_t y = 0u; y < oH; y++) {
        for (uint32_t x = 0u; x < oW; x++) {
            uint16_t acc = (uint16_t)SBP_ML_SBP16_MSB;
            for (uint32_t ky = 0u; ky < kH; ky++) {
                for (uint32_t kx = 0u; kx < kW; kx++) {
                    uint16_t prod = (uint16_t)sbp_cr_geo_to_off(&f, (uint32_t)sbp_ml_sbp16_mul(
                        img[(y * stride + ky) * W + (x * stride + kx)],
                        kern[ky * kW + kx], beta));
                    acc = sbp_ml_sbp16_add(acc, prod, beta);
                }
            }
            out[y * oW + x] = acc;
        }
    }
}

static inline void sbp_cnn_conv2d_p8_71(
    const uint8_t *img, uint32_t H, uint32_t W,
    const uint8_t *kern, uint32_t kH, uint32_t kW,
    uint8_t *out, uint32_t stride, int32_t *beta) {
    uint32_t oH = (H >= kH) ? ((H - kH) / stride + 1u) : 0u;
    uint32_t oW = (W >= kW) ? ((W - kW) / stride + 1u) : 0u;
    for (uint32_t y = 0u; y < oH; y++) {
        for (uint32_t x = 0u; x < oW; x++) {
            uint8_t acc = 0u;
            for (uint32_t ky = 0u; ky < kH; ky++) {
                for (uint32_t kx = 0u; kx < kW; kx++) {
                    uint8_t prod = sbp_ml_p8_71_mul(
                        img[(y * stride + ky) * W + (x * stride + kx)],
                        kern[ky * kW + kx], beta);
                    acc = sbp_ml_p8_71_add(acc, prod, beta);
                }
            }
            out[y * oW + x] = acc;
        }
    }
}

static inline void sbp_cnn_conv2d_p16_88(
    const uint16_t *img, uint32_t H, uint32_t W,
    const uint16_t *kern, uint32_t kH, uint32_t kW,
    uint16_t *out, uint32_t stride, int32_t *beta) {
    uint32_t oH = (H >= kH) ? ((H - kH) / stride + 1u) : 0u;
    uint32_t oW = (W >= kW) ? ((W - kW) / stride + 1u) : 0u;
    for (uint32_t y = 0u; y < oH; y++) {
        for (uint32_t x = 0u; x < oW; x++) {
            uint16_t acc = (uint16_t)SBP_ML_SBP16_MSB;
            for (uint32_t ky = 0u; ky < kH; ky++) {
                for (uint32_t kx = 0u; kx < kW; kx++) {
                    uint16_t prod = sbp_ml_p16_88_mul(
                        img[(y * stride + ky) * W + (x * stride + kx)],
                        kern[ky * kW + kx], beta);
                    acc = sbp_ml_sbp16_add(acc, sbp_ml_conv_p16_88_to_sbp16(prod), beta);
                }
            }
            out[y * oW + x] = sbp_ml_conv_sbp16_to_p16_88(acc);
        }
    }
}

static inline void sbp_cnn_maxpool2d_sbp8(
    const uint8_t *img, uint32_t H, uint32_t W, uint32_t pool, uint8_t *out) {
    uint32_t oH = H / pool, oW = W / pool;
    for (uint32_t y = 0u; y < oH; y++) {
        for (uint32_t x = 0u; x < oW; x++) {
            uint8_t best = img[(y * pool) * W + (x * pool)];
            for (uint32_t dy = 0u; dy < pool; dy++)
                for (uint32_t dx = 0u; dx < pool; dx++) {
                    uint8_t v = img[(y * pool + dy) * W + (x * pool + dx)];
                    if (v > best) best = v;
                }
            out[y * oW + x] = best;
        }
    }
}

static inline void sbp_cnn_maxpool2d_sbp16(
    const uint16_t *img, uint32_t H, uint32_t W, uint32_t pool, uint16_t *out) {
    uint32_t oH = H / pool, oW = W / pool;
    for (uint32_t y = 0u; y < oH; y++) {
        for (uint32_t x = 0u; x < oW; x++) {
            uint16_t best = img[(y * pool) * W + (x * pool)];
            for (uint32_t dy = 0u; dy < pool; dy++)
                for (uint32_t dx = 0u; dx < pool; dx++) {
                    uint16_t v = img[(y * pool + dy) * W + (x * pool + dx)];
                    if (v > best) best = v;
                }
            out[y * oW + x] = best;
        }
    }
}

/* ========================================================================= */
/* 3. RNN / GRU / LSTM Step Primitives (SBP8, SBP16, Polar8, Polar16)        */
/* ========================================================================= */

static inline uint8_t sbp_rnn_step_sbp8(
    uint8_t h, uint8_t x, uint8_t wx, uint8_t wh, uint8_t b, int32_t *beta) {
    const sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    uint8_t ix = (uint8_t)sbp_cr_geo_to_off(&f, (uint32_t)sbp_ml_sbp8_mul(wx, x, beta));
    uint8_t hh = (uint8_t)sbp_cr_geo_to_off(&f, (uint32_t)sbp_ml_sbp8_mul(wh, h, beta));
    uint8_t s  = sbp_ml_sbp8_add(sbp_ml_sbp8_add(ix, hh, beta), b, beta);
    return sbp_ml_relu_sbp8(s);
}

static inline uint16_t sbp_rnn_step_sbp16(
    uint16_t h, uint16_t x, uint16_t wx, uint16_t wh, uint16_t b, int32_t *beta) {
    const sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint16_t ix = (uint16_t)sbp_cr_geo_to_off(&f, (uint32_t)sbp_ml_sbp16_mul(wx, x, beta));
    uint16_t hh = (uint16_t)sbp_cr_geo_to_off(&f, (uint32_t)sbp_ml_sbp16_mul(wh, h, beta));
    uint16_t s  = sbp_ml_sbp16_add(sbp_ml_sbp16_add(ix, hh, beta), b, beta);
    return sbp_ml_relu_sbp16(s);
}

static inline uint8_t sbp_rnn_step_p8_44(
    uint8_t h, uint8_t x, uint8_t wx, uint8_t wh, uint8_t b, int32_t *beta) {
    uint8_t ix = sbp_ml_conv_p8_44_to_p8_71(sbp_ml_p8_44_mul(wx, x, beta));
    uint8_t hh = sbp_ml_conv_p8_44_to_p8_71(sbp_ml_p8_44_mul(wh, h, beta));
    uint8_t sum = sbp_ml_p8_71_add(sbp_ml_p8_71_add(ix, hh, beta),
                                   sbp_ml_conv_p8_44_to_p8_71(b), beta);
    return sbp_ml_conv_p8_71_to_p8_44(sum);
}

static inline uint16_t sbp_rnn_step_p16_88(
    uint16_t h, uint16_t x, uint16_t wx, uint16_t wh, uint16_t b, int32_t *beta) {
    uint16_t ix = sbp_ml_conv_p16_88_to_sbp16(sbp_ml_p16_88_mul(wx, x, beta));
    uint16_t hh = sbp_ml_conv_p16_88_to_sbp16(sbp_ml_p16_88_mul(wh, h, beta));
    uint16_t sum = sbp_ml_sbp16_add(sbp_ml_sbp16_add(ix, hh, beta),
                                    sbp_ml_conv_p16_88_to_sbp16(b), beta);
    return sbp_ml_conv_sbp16_to_p16_88(sum);
}

static inline uint16_t sbp_gru_step_sbp16(
    uint16_t h, uint16_t x, uint16_t wz, uint16_t wr, uint16_t wh, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t z_geo = sbp_ai_geo_mul(&f, (uint32_t)wz, (uint32_t)x, beta);
    uint32_t r_geo = sbp_ai_geo_mul(&f, (uint32_t)wr, (uint32_t)h, beta);
    uint32_t cand  = sbp_ai_dense_mac(&f, (uint32_t)x, (uint32_t)wh, r_geo, beta);
    return (uint16_t)sbp_ai_gru_blend(&f, (uint32_t)h, cand, z_geo, beta);
}

static inline void sbp_lstm_step_sbp16(
    uint16_t *c, uint16_t *h, uint16_t x,
    uint16_t wf, uint16_t wi, uint16_t wc, uint16_t wo, int32_t *beta) {
    uint16_t f = sbp_ml_relu_sbp16(sbp_ml_sbp16_mul(wf, *h, beta));
    uint16_t i = sbp_ml_relu_sbp16(sbp_ml_sbp16_mul(wi, x, beta));
    uint16_t g = sbp_ml_sbp16_mul(wc, x, beta);
    uint16_t o = sbp_ml_relu_sbp16(sbp_ml_sbp16_mul(wo, sbp_ml_sbp16_add(*h, x, beta), beta));
    *c = sbp_ml_sbp16_add(sbp_ml_sbp16_mul(f, *c, beta), sbp_ml_sbp16_mul(i, g, beta), beta);
    *h = sbp_ml_sbp16_mul(o, *c, beta);
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_CNN_RNN_H */
