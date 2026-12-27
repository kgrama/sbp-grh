/*
 * sbp_polar8_kernels.h — Multi-ISA SIMD Kernels for SBP Polar8 (4:4 & 7:1 theta0=k*pi)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Pure integer, zero-float, zero-trig, zero-LUT batch kernels covering:
 *   - Polar8 4:4 (4-bit rho centered at 8, 4-bit theta 0..15):
 *       mul_n, div_n, conj_n, neg_n, rot90_n
 *   - Polar8 7:1 theta0=k*pi (1-bit sign s, 7-bit rho centered at 64, r=0 sentinel):
 *       mul_n, dot_n, conv_44_to_71_n, conv_71_to_44_n
 *
 * Backends (auto-selected via compiler flags):
 *   - AVX2            (-mavx2)                      32 lanes / op
 *   - AVX-512BW       (-mavx512bw)                  64 lanes / op
 *   - AVX-VNNI        (-mavxvnni / -mavx512vnni)    vpdpbusd dot-product
 *   - Intel AMX       (-mamx-int8)                  16x64 tdpbusd tile
 *   - ARM NEON + I8MM (-march=armv8.2-a+i8mm)       16 lanes + vmmlaq_s32
 *   - WebAssembly SIMD(-msimd128)                   16 lanes (v128_t)
 *   - Portable scalar C11 fallback                  exact bit-for-bit reference
 */
#ifndef SBP_POLAR8_KERNELS_H
#define SBP_POLAR8_KERNELS_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define P8_44_R_MID  8
#define P8_71_R_MID  64

/* ========================================================================= */
/* Portable Scalar C11 Reference (always defined, bit-exact ground truth)    */
/* ========================================================================= */

static inline uint8_t p8_44_mul_scalar(uint8_t a, uint8_t b) {
    int r = (((a >> 4) & 0xF) + ((b >> 4) & 0xF) - P8_44_R_MID) & 0xF;
    int t = ((a & 0xF) + (b & 0xF)) & 0xF;
    return (uint8_t)((r << 4) | t);
}

static inline uint8_t p8_44_div_scalar(uint8_t a, uint8_t b) {
    int r = (((a >> 4) & 0xF) - ((b >> 4) & 0xF) + P8_44_R_MID) & 0xF;
    int t = ((a & 0xF) - (b & 0xF)) & 0xF;
    return (uint8_t)((r << 4) | t);
}

static inline uint8_t p8_44_conj_scalar(uint8_t a) {
    return (uint8_t)((a & 0xF0u) | (((16u - (a & 0x0Fu)) & 0x0Fu)));
}

static inline uint8_t p8_44_neg_scalar(uint8_t a) {
    return (uint8_t)(a ^ 0x08u);
}

static inline uint8_t p8_44_rot90_scalar(uint8_t a) {
    return (uint8_t)((a & 0xF0u) | (((a & 0x0Fu) + 4u) & 0x0Fu));
}

static inline uint8_t p8_71_mul_scalar(uint8_t a, uint8_t b) {
    if (a == 0u || b == 0u) return 0u;
    int r = ((int)(a & 0x7Fu) + (int)(b & 0x7Fu) - P8_71_R_MID) & 0x7F;
    uint8_t s = (uint8_t)((a ^ b) & 0x80u);
    return (uint8_t)(s | (uint8_t)r);
}

static inline uint8_t p8_conv_44_to_71_scalar(uint8_t a) {
    int rho = (a >> 4) & 0xF;
    int theta = a & 0xF;
    int s = ((theta + 4) >> 3) & 1;
    int r = (((rho - P8_44_R_MID) << 4) + P8_71_R_MID) & 0x7F;
    if (r == 0) r = 1;
    return (uint8_t)((s << 7) | r);
}

static inline uint8_t p8_conv_71_to_44_scalar(uint8_t a) {
    int s = (a >> 7) & 1;
    int r = a & 0x7F;
    int rho = (((r - P8_71_R_MID) >> 4) + P8_44_R_MID) & 0xF;
    return (uint8_t)((rho << 4) | (s << 3));
}

static inline void p8_44_mul_scalar_n(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = p8_44_mul_scalar(a[i], b[i]);
}
static inline void p8_44_div_scalar_n(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = p8_44_div_scalar(a[i], b[i]);
}
static inline void p8_44_conj_scalar_n(const uint8_t *a, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = p8_44_conj_scalar(a[i]);
}
static inline void p8_44_neg_scalar_n(const uint8_t *a, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = p8_44_neg_scalar(a[i]);
}
static inline void p8_44_rot90_scalar_n(const uint8_t *a, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = p8_44_rot90_scalar(a[i]);
}
static inline void p8_71_mul_scalar_n(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = p8_71_mul_scalar(a[i], b[i]);
}
static inline void p8_conv_44_to_71_scalar_n(const uint8_t *a, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = p8_conv_44_to_71_scalar(a[i]);
}
static inline void p8_conv_71_to_44_scalar_n(const uint8_t *a, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = p8_conv_71_to_44_scalar(a[i]);
}
static inline int32_t p8_71_dot_scalar_n(const uint8_t *a, const uint8_t *b, size_t n) {
    int32_t acc = 0;
    for (size_t i = 0; i < n; i++) {
        int r = (int)(a[i] & 0x7Fu) + (int)(b[i] & 0x7Fu) - P8_71_R_MID;
        acc += ((a[i] ^ b[i]) & 0x80u) ? -r : r;
    }
    return acc;
}

/* ========================================================================= */
/* 1. AVX2 Backend (32 x Polar8 lanes per instruction)                       */
/* ========================================================================= */
#if defined(__AVX2__)
#include <immintrin.h>

static inline void p8_44_mul_avx2_n(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n) {
    const __m256i mask_lo = _mm256_set1_epi8(0x0F);
    const __m256i mid_r   = _mm256_set1_epi8(P8_44_R_MID);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
        __m256i vb = _mm256_loadu_si256((const __m256i *)(b + i));
        __m256i ra = _mm256_and_si256(_mm256_srli_epi16(va, 4), mask_lo);
        __m256i rb = _mm256_and_si256(_mm256_srli_epi16(vb, 4), mask_lo);
        __m256i ro = _mm256_and_si256(_mm256_sub_epi8(_mm256_add_epi8(ra, rb), mid_r), mask_lo);
        __m256i to = _mm256_and_si256(_mm256_add_epi8(va, vb), mask_lo);
        __m256i rsh = _mm256_and_si256(_mm256_slli_epi16(ro, 4), _mm256_set1_epi8((char)0xF0));
        _mm256_storeu_si256((__m256i *)(out + i), _mm256_or_si256(rsh, to));
    }
    for (; i < n; i++) out[i] = p8_44_mul_scalar(a[i], b[i]);
}

static inline void p8_44_div_avx2_n(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n) {
    const __m256i mask_lo = _mm256_set1_epi8(0x0F);
    const __m256i mid_r   = _mm256_set1_epi8(P8_44_R_MID);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
        __m256i vb = _mm256_loadu_si256((const __m256i *)(b + i));
        __m256i ra = _mm256_and_si256(_mm256_srli_epi16(va, 4), mask_lo);
        __m256i rb = _mm256_and_si256(_mm256_srli_epi16(vb, 4), mask_lo);
        __m256i ro = _mm256_and_si256(_mm256_add_epi8(_mm256_sub_epi8(ra, rb), mid_r), mask_lo);
        __m256i to = _mm256_and_si256(_mm256_sub_epi8(va, vb), mask_lo);
        __m256i rsh = _mm256_and_si256(_mm256_slli_epi16(ro, 4), _mm256_set1_epi8((char)0xF0));
        _mm256_storeu_si256((__m256i *)(out + i), _mm256_or_si256(rsh, to));
    }
    for (; i < n; i++) out[i] = p8_44_div_scalar(a[i], b[i]);
}

static inline void p8_44_conj_avx2_n(const uint8_t *a, uint8_t *out, size_t n) {
    const __m256i mask_lo = _mm256_set1_epi8(0x0F);
    const __m256i mask_hi = _mm256_set1_epi8((char)0xF0);
    const __m256i sixteen = _mm256_set1_epi8(16);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
        __m256i th = _mm256_and_si256(_mm256_sub_epi8(sixteen, _mm256_and_si256(va, mask_lo)), mask_lo);
        _mm256_storeu_si256((__m256i *)(out + i), _mm256_or_si256(_mm256_and_si256(va, mask_hi), th));
    }
    for (; i < n; i++) out[i] = p8_44_conj_scalar(a[i]);
}

static inline void p8_44_neg_avx2_n(const uint8_t *a, uint8_t *out, size_t n) {
    const __m256i flip = _mm256_set1_epi8(0x08);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
        _mm256_storeu_si256((__m256i *)(out + i), _mm256_xor_si256(va, flip));
    }
    for (; i < n; i++) out[i] = p8_44_neg_scalar(a[i]);
}

static inline void p8_44_rot90_avx2_n(const uint8_t *a, uint8_t *out, size_t n) {
    const __m256i mask_lo = _mm256_set1_epi8(0x0F);
    const __m256i mask_hi = _mm256_set1_epi8((char)0xF0);
    const __m256i qturn   = _mm256_set1_epi8(4);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
        __m256i th = _mm256_and_si256(_mm256_add_epi8(va, qturn), mask_lo);
        _mm256_storeu_si256((__m256i *)(out + i), _mm256_or_si256(_mm256_and_si256(va, mask_hi), th));
    }
    for (; i < n; i++) out[i] = p8_44_rot90_scalar(a[i]);
}

static inline void p8_71_mul_avx2_n(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n) {
    const __m256i mask_7f = _mm256_set1_epi8(0x7F);
    const __m256i mask_80 = _mm256_set1_epi8((char)0x80);
    const __m256i mid_r   = _mm256_set1_epi8(P8_71_R_MID);
    const __m256i z       = _mm256_setzero_si256();
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
        __m256i vb = _mm256_loadu_si256((const __m256i *)(b + i));
        __m256i ra = _mm256_and_si256(va, mask_7f);
        __m256i rb = _mm256_and_si256(vb, mask_7f);
        __m256i ro = _mm256_and_si256(_mm256_sub_epi8(_mm256_add_epi8(ra, rb), mid_r), mask_7f);
        __m256i so = _mm256_and_si256(_mm256_xor_si256(va, vb), mask_80);
        __m256i res = _mm256_or_si256(so, ro);
        __m256i isz = _mm256_or_si256(_mm256_cmpeq_epi8(va, z), _mm256_cmpeq_epi8(vb, z));
        _mm256_storeu_si256((__m256i *)(out + i), _mm256_andnot_si256(isz, res));
    }
    for (; i < n; i++) out[i] = p8_71_mul_scalar(a[i], b[i]);
}

static inline void p8_conv_44_to_71_avx2_n(const uint8_t *a, uint8_t *out, size_t n) {
    const __m256i mask_lo = _mm256_set1_epi8(0x0F);
    const __m256i mask_7f = _mm256_set1_epi8(0x7F);
    const __m256i mid4    = _mm256_set1_epi8(P8_44_R_MID);
    const __m256i mid7    = _mm256_set1_epi8(P8_71_R_MID);
    const __m256i four    = _mm256_set1_epi8(4);
    const __m256i one     = _mm256_set1_epi8(1);
    const __m256i z       = _mm256_setzero_si256();
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
        __m256i rho = _mm256_and_si256(_mm256_srli_epi16(va, 4), mask_lo);
        __m256i th  = _mm256_and_si256(va, mask_lo);
        /* s = ((theta + 4) >> 3) & 1 -> bit 7 */
        __m256i s7  = _mm256_and_si256(_mm256_slli_epi16(_mm256_add_epi8(th, four), 4), _mm256_set1_epi8((char)0x80));
        /* r = (((rho - 8) << 4) + 64) & 0x7F, r==0 -> 1 */
        __m256i sh  = _mm256_and_si256(_mm256_slli_epi16(_mm256_sub_epi8(rho, mid4), 4), _mm256_set1_epi8((char)0xF0));
        __m256i r   = _mm256_and_si256(_mm256_add_epi8(sh, mid7), mask_7f);
        __m256i rz  = _mm256_cmpeq_epi8(r, z);
        r = _mm256_blendv_epi8(r, one, rz);
        _mm256_storeu_si256((__m256i *)(out + i), _mm256_or_si256(s7, r));
    }
    for (; i < n; i++) out[i] = p8_conv_44_to_71_scalar(a[i]);
}
#endif /* __AVX2__ */

/* ========================================================================= */
/* 2. AVX-512BW Backend (64 x Polar8 lanes per instruction)                  */
/* ========================================================================= */
#if defined(__AVX512BW__)
#include <immintrin.h>

static inline void p8_44_mul_avx512_n(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n) {
    const __m512i mask_lo = _mm512_set1_epi8(0x0F);
    const __m512i mask_hi = _mm512_set1_epi8((char)0xF0);
    const __m512i mid_r   = _mm512_set1_epi8(P8_44_R_MID);
    size_t i = 0;
    for (; i + 64 <= n; i += 64) {
        __m512i va = _mm512_loadu_si512(a + i);
        __m512i vb = _mm512_loadu_si512(b + i);
        __m512i ra = _mm512_and_si512(_mm512_srli_epi16(va, 4), mask_lo);
        __m512i rb = _mm512_and_si512(_mm512_srli_epi16(vb, 4), mask_lo);
        __m512i ro = _mm512_and_si512(_mm512_sub_epi8(_mm512_add_epi8(ra, rb), mid_r), mask_lo);
        __m512i to = _mm512_and_si512(_mm512_add_epi8(va, vb), mask_lo);
        __m512i rsh = _mm512_and_si512(_mm512_slli_epi16(ro, 4), mask_hi);
        _mm512_storeu_si512(out + i, _mm512_or_si512(rsh, to));
    }
    for (; i < n; i++) out[i] = p8_44_mul_scalar(a[i], b[i]);
}
#endif /* __AVX512BW__ */

/* ========================================================================= */
/* 3. AVX-VNNI / AVX-512 VNNI Backend (vpdpbusd 4-byte dot product)          */
/* ========================================================================= */
#if defined(__AVXVNNI__) || defined(__AVX512VNNI__)
#include <immintrin.h>

static inline int32_t p8_71_dot_vnni_n(const uint8_t *r_u8, const int8_t *sgn_i8, size_t n) {
    /* Accumulates sum(r_u8[i] * sgn_i8[i]) via hardware vpdpbusd (sgn_i8 in {-1, +1}) */
    __m256i acc = _mm256_setzero_si256();
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        __m256i vr = _mm256_loadu_si256((const __m256i *)(r_u8 + i));
        __m256i vs = _mm256_loadu_si256((const __m256i *)(sgn_i8 + i));
#if defined(__AVX512VNNI__) && defined(__AVX512VL__)
        acc = _mm256_dpbusd_epi32(acc, vr, vs);
#else
        acc = _mm256_dpbusd_avx_epi32(acc, vr, vs);
#endif
    }
    int32_t tmp[8];
    _mm256_storeu_si256((__m256i *)tmp, acc);
    int32_t sum = 0;
    for (int k = 0; k < 8; k++) sum += tmp[k];
    for (; i < n; i++) sum += (int32_t)r_u8[i] * (int32_t)sgn_i8[i];
    return sum;
}
#endif /* __AVXVNNI__ || __AVX512VNNI__ */

/* ========================================================================= */
/* 4. Intel AMX Backend (tdpbusd 16x64 matrix tile)                          */
/* ========================================================================= */
#if defined(__AMX_INT8__)
#include <immintrin.h>

static inline void p8_71_gemm_amx_16x16(
    const uint8_t *a_tile_u8, /* 16 x 64 unsigned rho sums */
    const int8_t  *b_tile_i8, /* 64 x 16 signed VNNI-packed {-1,+1} signs */
    int32_t       *c_tile_i32 /* 16 x 16 output accumulator */
) {
    _tile_loadd(0, c_tile_i32, 64);
    _tile_loadd(1, a_tile_u8,  64);
    _tile_loadd(2, b_tile_i8,  64);
    _tile_dpbusd(0, 1, 2);
    _tile_stored(0, c_tile_i32, 64);
}
#endif /* __AMX_INT8__ */

/* ========================================================================= */
/* 5. ARM NEON + I8MM Backend (16 lanes + vmmlaq_s32 2x8x2 matmul)           */
/* ========================================================================= */
#if defined(__ARM_NEON)
#include <arm_neon.h>

static inline void p8_44_mul_neon_n(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n) {
    const uint8x16_t mask_lo = vdupq_n_u8(0x0F);
    const uint8x16_t mid_r   = vdupq_n_u8(P8_44_R_MID);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        uint8x16_t va = vld1q_u8(a + i);
        uint8x16_t vb = vld1q_u8(b + i);
        uint8x16_t ra = vshrq_n_u8(va, 4);
        uint8x16_t rb = vshrq_n_u8(vb, 4);
        uint8x16_t ro = vandq_u8(vsubq_u8(vaddq_u8(ra, rb), mid_r), mask_lo);
        uint8x16_t to = vandq_u8(vaddq_u8(va, vb), mask_lo);
        vst1q_u8(out + i, vorrq_u8(vshlq_n_u8(ro, 4), to));
    }
    for (; i < n; i++) out[i] = p8_44_mul_scalar(a[i], b[i]);
}

#if defined(__ARM_FEATURE_MATMUL_INT8)
static inline int32x4_t p8_71_matmul_i8mm_2x8x2(int32x4_t acc, int8x16_t a_rho, int8x16_t b_sgn) {
    /* ARMv8.6-A I8MM hardware 2x8 * 8x2 matrix multiply-accumulate */
    return vmmlaq_s32(acc, a_rho, b_sgn);
}
#endif
#endif /* __ARM_NEON */

/* ========================================================================= */
/* 6. WebAssembly SIMD128 Backend (16 x Polar8 lanes per op)                 */
/* ========================================================================= */
#if defined(__wasm_simd128__)
#include <wasm_simd128.h>

static inline void p8_44_mul_wasm_n(const uint8_t *a, const uint8_t *b, uint8_t *out, size_t n) {
    const v128_t mask_lo = wasm_i8x16_splat(0x0F);
    const v128_t mid_r   = wasm_i8x16_splat(P8_44_R_MID);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        v128_t va = wasm_v128_load(a + i);
        v128_t vb = wasm_v128_load(b + i);
        v128_t ra = wasm_u8x16_shr(va, 4);
        v128_t rb = wasm_u8x16_shr(vb, 4);
        v128_t ro = wasm_v128_and(wasm_i8x16_sub(wasm_i8x16_add(ra, rb), mid_r), mask_lo);
        v128_t to = wasm_v128_and(wasm_i8x16_add(va, vb), mask_lo);
        wasm_v128_store(out + i, wasm_v128_or(wasm_i8x16_shl(ro, 4), to));
    }
    for (; i < n; i++) out[i] = p8_44_mul_scalar(a[i], b[i]);
}
#endif /* __wasm_simd128__ */

#ifdef __cplusplus
}
#endif

#endif /* SBP_POLAR8_KERNELS_H */
