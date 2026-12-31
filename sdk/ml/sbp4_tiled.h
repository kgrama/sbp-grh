/*
 * sbp4_tiled.h — Tiled AoS & SoA Kernels for SBP4 and Polar4 (2:2) Block 4
 *
 * Reuses sdk/ml/sbp4_block.h (exact 4.50 bpe = 18 bytes / 32 elements):
 *   - AoS: sbp4_blk32_t[n_blocks] (interleaved { int16_t s; uint8_t qs[16]; })
 *   - SoA: separate contiguous hdrs[n_blocks] and qs[n_blocks * 16] arrays
 *          (eliminates stride-18 gaps for pure sequential SIMD streaming).
 *
 * Tiled super-block size: SBP4_TILE_BLOCKS = 8 (256 elements, 128 packed bytes).
 * Zero float, zero double, zero libm, zero multiply inside the hot loop.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP4_TILED_H
#define SBP4_TILED_H

#if !defined(__wasm__)
#include <string.h>
#endif
#include "sbp4_block.h"

#ifdef __cplusplus
extern "C" {
#endif

#ifndef SBP4_TILE_BLOCKS
#define SBP4_TILE_BLOCKS 8u /* 8 * 32 = 256 elements = 128 packed bytes/tile */
#endif

/* ========================================================================= */
/* 1. SoA View & Lossless AoS <-> SoA Conversion                             */
/* ========================================================================= */
typedef struct {
    int16_t *hdrs;     /* contiguous block headers (4-bit base_id | 12-bit s) */
    uint8_t *qs;       /* contiguous packed nibbles (16 bytes per block)      */
    size_t   n_blocks;
} sbp4_soa_t;

static inline void sbp4_aos_to_soa(const sbp4_blk32_t *aos, sbp4_soa_t *soa, size_t n_blocks) {
    soa->n_blocks = n_blocks;
    for (size_t i = 0u; i < n_blocks; ++i) {
        soa->hdrs[i] = aos[i].s;
        memcpy(soa->qs + i * SBP4_BYTES, aos[i].qs, SBP4_BYTES);
    }
}

static inline void sbp4_soa_to_aos(const sbp4_soa_t *soa, sbp4_blk32_t *aos) {
    for (size_t i = 0u; i < soa->n_blocks; ++i) {
        aos[i].s = soa->hdrs[i];
        memcpy(aos[i].qs, soa->qs + i * SBP4_BYTES, SBP4_BYTES);
    }
}

/* Vectorized int16 header sum helper (16 headers/iter AVX2, 8 headers/iter WASM SIMD128, 0 spill) */
static inline int32_t sbp4_hdr_sum_i16(const int16_t *hdrs, size_t n) {
    int32_t s = 0;
    size_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_ones = _mm256_set1_epi16(1);
    __m256i acc = _mm256_setzero_si256();
    for (; i + 16u <= n; i += 16u) {
        __m256i h = _mm256_loadu_si256((const __m256i *)(const void *)(hdrs + i));
        acc = _mm256_add_epi32(acc, _mm256_madd_epi16(h, v_ones));
    }
    s = sbp_hsum_i32(acc);
#elif defined(__wasm_simd128__)
    v128_t acc = wasm_i32x4_splat(0);
    for (; i + 8u <= n; i += 8u) {
        v128_t h = wasm_v128_load(hdrs + i);
        acc = wasm_i32x4_add(acc, wasm_i32x4_extadd_pairwise_i16x8(h));
    }
    s = wasm_i32x4_extract_lane(acc, 0) + wasm_i32x4_extract_lane(acc, 1)
      + wasm_i32x4_extract_lane(acc, 2) + wasm_i32x4_extract_lane(acc, 3);
#endif
    for (; i < n; ++i) s += (int32_t)hdrs[i];
    return s;
}

/* ========================================================================= */
/* 2. Core Nibble-Stream Delta Helpers (16 contiguous bytes = 32 nibbles)    */
/* ========================================================================= */
static inline int32_t sbp4_qs_dot_delta(const uint8_t *aq, const uint8_t *bq) {
#if defined(__AVX2__)
    const __m128i va16 = _mm_loadu_si128((const __m128i *)(const void *)aq);
    const __m128i vb16 = _mm_loadu_si128((const __m128i *)(const void *)bq);
    const __m128i lo_mask = _mm_set1_epi8(0x0F);
    __m256i aw = _mm256_set_m128i(_mm_and_si128(_mm_srli_epi16(va16, 4), lo_mask),
                                  _mm_and_si128(va16, lo_mask));
    __m256i bw = _mm256_set_m128i(_mm_and_si128(_mm_srli_epi16(vb16, 4), lo_mask),
                                  _mm_and_si128(vb16, lo_mask));
    const __m256i v_msb  = _mm256_set1_epi8((char)SBP4_MSB);
    const __m256i v_one  = _mm256_set1_epi8((char)SBP4_ONE);
    const __m256i v_mask = _mm256_set1_epi8((char)SBP4_MASK);
    __m256i sa = _mm256_cmpgt_epi8(v_msb, aw);
    __m256i sb = _mm256_cmpgt_epi8(v_msb, bw);
    __m256i ma = _mm256_blendv_epi8(aw, _mm256_sub_epi8(v_mask, aw), sa);
    __m256i mb = _mm256_blendv_epi8(bw, _mm256_sub_epi8(v_mask, bw), sb);
    __m256i dp = _mm256_add_epi8(_mm256_sub_epi8(ma, v_one), _mm256_sub_epi8(mb, v_one));
    __m256i sm = _mm256_xor_si256(sa, sb);
    __m256i sd = _mm256_sub_epi8(_mm256_xor_si256(dp, sm), sm);
    __m256i s16 = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(sd)),
                                   _mm256_cvtepi8_epi16(_mm256_extracti128_si256(sd, 1)));
    __m256i s32 = _mm256_madd_epi16(s16, _mm256_set1_epi16(1));
    return sbp_hsum_i32(s32);
#elif defined(__wasm_simd128__)
    const v128_t va16 = wasm_v128_load(aq);
    const v128_t vb16 = wasm_v128_load(bq);
    const v128_t lo_m   = wasm_i8x16_splat(0x0F);
    const v128_t v_msb  = wasm_i8x16_splat((int8_t)SBP4_MSB);
    const v128_t v_one  = wasm_i8x16_splat((int8_t)SBP4_ONE);
    const v128_t v_mask = wasm_i8x16_splat((int8_t)SBP4_MASK);
    v128_t aw0 = wasm_v128_and(va16, lo_m);
    v128_t bw0 = wasm_v128_and(vb16, lo_m);
    v128_t aw1 = wasm_v128_and(wasm_u16x8_shr(va16, 4), lo_m);
    v128_t bw1 = wasm_v128_and(wasm_u16x8_shr(vb16, 4), lo_m);
    v128_t sa0 = wasm_i8x16_gt(v_msb, aw0);
    v128_t sb0 = wasm_i8x16_gt(v_msb, bw0);
    v128_t ma0 = wasm_v128_bitselect(wasm_i8x16_sub(v_mask, aw0), aw0, sa0);
    v128_t mb0 = wasm_v128_bitselect(wasm_i8x16_sub(v_mask, bw0), bw0, sb0);
    v128_t dp0 = wasm_i8x16_add(wasm_i8x16_sub(ma0, v_one), wasm_i8x16_sub(mb0, v_one));
    v128_t sm0 = wasm_v128_xor(sa0, sb0);
    v128_t sd0 = wasm_i8x16_sub(wasm_v128_xor(dp0, sm0), sm0);
    v128_t sa1 = wasm_i8x16_gt(v_msb, aw1);
    v128_t sb1 = wasm_i8x16_gt(v_msb, bw1);
    v128_t ma1 = wasm_v128_bitselect(wasm_i8x16_sub(v_mask, aw1), aw1, sa1);
    v128_t mb1 = wasm_v128_bitselect(wasm_i8x16_sub(v_mask, bw1), bw1, sb1);
    v128_t dp1 = wasm_i8x16_add(wasm_i8x16_sub(ma1, v_one), wasm_i8x16_sub(mb1, v_one));
    v128_t sm1 = wasm_v128_xor(sa1, sb1);
    v128_t sd1 = wasm_i8x16_sub(wasm_v128_xor(dp1, sm1), sm1);
    v128_t s16 = wasm_i16x8_extadd_pairwise_i8x16(wasm_i8x16_add(sd0, sd1));
    v128_t s32 = wasm_i32x4_extadd_pairwise_i16x8(s16);
    return wasm_i32x4_extract_lane(s32, 0) + wasm_i32x4_extract_lane(s32, 1)
         + wasm_i32x4_extract_lane(s32, 2) + wasm_i32x4_extract_lane(s32, 3);
#else
    int32_t sum = 0;
    for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
        uint8_t a0 = (uint8_t)(aq[i] & 0x0Fu), a1 = (uint8_t)(aq[i] >> 4);
        uint8_t b0 = (uint8_t)(bq[i] & 0x0Fu), b1 = (uint8_t)(bq[i] >> 4);
        sum += sbp4_delta_uop(a0, b0) + sbp4_delta_uop(a1, b1);
    }
    return sum;
#endif
}

/* Polar4 (2:2) single-block radial delta sum + wrap-free phase align (zero trig) */
static inline int32_t polar4_qs_dot_delta(const uint8_t *aq, const uint8_t *bq) {
#if defined(__AVX2__)
    const __m128i va16 = _mm_loadu_si128((const __m128i *)(const void *)aq);
    const __m128i vb16 = _mm_loadu_si128((const __m128i *)(const void *)bq);
    const __m128i lo_mask = _mm_set1_epi8(0x0F);
    __m256i aw = _mm256_set_m128i(_mm_and_si128(_mm_srli_epi16(va16, 4), lo_mask),
                                  _mm_and_si128(va16, lo_mask));
    __m256i bw = _mm256_set_m128i(_mm_and_si128(_mm_srli_epi16(vb16, 4), lo_mask),
                                  _mm_and_si128(vb16, lo_mask));
    const __m256i m3 = _mm256_set1_epi8(0x03);
    const __m256i r_mid = _mm256_set1_epi8((char)POLAR4_R_MID);
    /* rho delta around R_MID=2 */
    __m256i ra = _mm256_sub_epi8(_mm256_and_si256(_mm256_srli_epi16(aw, 2), m3), r_mid);
    __m256i rb = _mm256_sub_epi8(_mm256_and_si256(_mm256_srli_epi16(bw, 2), m3), r_mid);
    __m256i dr = _mm256_add_epi8(ra, rb);
    /* wrap-free phase align mod 4: dth in {0,1,2,3} -> align in {+2,0,-2,0} */
    __m256i ta = _mm256_and_si256(aw, m3);
    __m256i tb = _mm256_and_si256(bw, m3);
    __m256i dt = _mm256_and_si256(_mm256_sub_epi8(ta, tb), m3);
    __m256i dist = _mm256_min_epu8(dt, _mm256_sub_epi8(_mm256_set1_epi8(4), dt));
    __m256i align = _mm256_sub_epi8(_mm256_set1_epi8(2), _mm256_slli_epi16(dist, 1));
    __m256i tot = _mm256_add_epi8(dr, align);
    __m256i s16 = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(tot)),
                                   _mm256_cvtepi8_epi16(_mm256_extracti128_si256(tot, 1)));
    __m256i s32 = _mm256_madd_epi16(s16, _mm256_set1_epi16(1));
    return sbp_hsum_i32(s32);
#elif defined(__wasm_simd128__)
    const v128_t va16 = wasm_v128_load(aq);
    const v128_t vb16 = wasm_v128_load(bq);
    const v128_t lo_m = wasm_i8x16_splat(0x0F);
    const v128_t m3   = wasm_i8x16_splat(0x03);
    const v128_t v_rlut = wasm_i8x16_make(-2, -2, -2, -2, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1);
    const v128_t v_alut = wasm_i8x16_make( 2,  0, -2,  0,  0,  0,  0,  0, 0, 0, 0, 0, 0, 0, 0, 0);
    v128_t a0 = wasm_v128_and(va16, lo_m), b0 = wasm_v128_and(vb16, lo_m);
    v128_t a1 = wasm_v128_and(wasm_u16x8_shr(va16, 4), lo_m), b1 = wasm_v128_and(wasm_u16x8_shr(vb16, 4), lo_m);
    v128_t r0 = wasm_i8x16_add(wasm_i8x16_swizzle(v_rlut, a0), wasm_i8x16_swizzle(v_rlut, b0));
    v128_t t0 = wasm_i8x16_swizzle(v_alut, wasm_v128_and(wasm_i8x16_sub(a0, b0), m3));
    v128_t r1 = wasm_i8x16_add(wasm_i8x16_swizzle(v_rlut, a1), wasm_i8x16_swizzle(v_rlut, b1));
    v128_t t1 = wasm_i8x16_swizzle(v_alut, wasm_v128_and(wasm_i8x16_sub(a1, b1), m3));
    v128_t tot = wasm_i8x16_add(wasm_i8x16_add(r0, t0), wasm_i8x16_add(r1, t1));
    v128_t s32 = wasm_i32x4_extadd_pairwise_i16x8(wasm_i16x8_extadd_pairwise_i8x16(tot));
    return wasm_i32x4_extract_lane(s32, 0) + wasm_i32x4_extract_lane(s32, 1)
         + wasm_i32x4_extract_lane(s32, 2) + wasm_i32x4_extract_lane(s32, 3);
#else
    int32_t sum = 0;
    for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
        uint8_t a_lo = (uint8_t)(aq[i] & 0x0Fu), a_hi = (uint8_t)(aq[i] >> 4);
        uint8_t b_lo = (uint8_t)(bq[i] & 0x0Fu), b_hi = (uint8_t)(bq[i] >> 4);
        uint8_t ws[2][2] = { { a_lo, b_lo }, { a_hi, b_hi } };
        for (int p = 0; p < 2; ++p) {
            int32_t dr = ((int32_t)polar4_rho(ws[p][0]) - (int32_t)POLAR4_R_MID)
                       + ((int32_t)polar4_rho(ws[p][1]) - (int32_t)POLAR4_R_MID);
            uint8_t dt = (uint8_t)((polar4_theta(ws[p][0]) - polar4_theta(ws[p][1])) & 3u);
            uint8_t dist = (dt <= 2u) ? dt : (uint8_t)(4u - dt);
            int32_t align = 2 - 2 * (int32_t)dist;
            sum += dr + align;
        }
    }
    return sum;
#endif
}

/* ========================================================================= */
/* 3. Tiled AoS Kernels (SBP4 & Polar4)                                      */
/* ========================================================================= */
static inline sbp4_dot_res_t sbp4_dot_aos_tiled(const sbp4_blk32_t *A,
                                                const sbp4_blk32_t *B,
                                                size_t n_blocks) {
    sbp4_dot_res_t res = { 0, 0 };
    for (size_t base = 0u; base < n_blocks; base += SBP4_TILE_BLOCKS) {
        size_t end = base + SBP4_TILE_BLOCKS;
        if (end > n_blocks) end = n_blocks;
        int32_t tile_d = 0, tile_s = 0;
        for (size_t i = base; i < end; ++i) {
            tile_d += sbp4_qs_dot_delta(A[i].qs, B[i].qs);
            tile_s += (int32_t)A[i].s + (int32_t)B[i].s;
        }
        res.delta_sum += tile_d;
        res.scale_sum += tile_s;
    }
    return res;
}

static inline sbp4_dot_res_t polar4_dot_aos_tiled(const sbp4_blk32_t *A,
                                                  const sbp4_blk32_t *B,
                                                  size_t n_blocks) {
    sbp4_dot_res_t res = { 0, 0 };
    for (size_t base = 0u; base < n_blocks; base += SBP4_TILE_BLOCKS) {
        size_t end = base + SBP4_TILE_BLOCKS;
        if (end > n_blocks) end = n_blocks;
        int32_t tile_d = 0, tile_s = 0;
        for (size_t i = base; i < end; ++i) {
            tile_d += polar4_qs_dot_delta(A[i].qs, B[i].qs);
            tile_s += (int32_t)A[i].s + (int32_t)B[i].s;
        }
        res.delta_sum += tile_d;
        res.scale_sum += tile_s;
    }
    return res;
}

/* ========================================================================= */
/* 4. Tiled SoA Kernels (SBP4 & Polar4 — pure contiguous streaming)          */
/* ========================================================================= */
static inline sbp4_dot_res_t sbp4_dot_soa_tiled(const sbp4_soa_t *A,
                                                const sbp4_soa_t *B) {
    sbp4_dot_res_t res = { 0, 0 };
    const size_t n = A->n_blocks;
    const size_t total_bytes = n * SBP4_BYTES;
    size_t off = 0u;
#if defined(__AVX2__)
    /* Full 256-bit vpshufb streaming: 1 instruction maps nibble -> signed mag delta,
     * 64 nibbles/iter, accumulator stays in int8 for 7 iters ([-112, +84], zero overflow). */
    const __m256i lo_mask = _mm256_set1_epi8(0x0F);
    const __m256i v_sev   = _mm256_set1_epi8(7);
    const __m256i v_ones  = _mm256_set1_epi16(1);
    const __m256i v_lut   = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(3, 2, 1, 0, -1, -2, -3, -4, -4, -3, -2, -1, 0, 1, 2, 3));
    __m256i vacc32 = _mm256_setzero_si256();
    while (off + 32u <= total_bytes) {
        size_t chunk_end = off + 32u * 7u;
        if (chunk_end > total_bytes) chunk_end = total_bytes;
        __m256i vacc8 = _mm256_setzero_si256();
        for (; off + 32u <= chunk_end; off += 32u) {
            __m256i va = _mm256_loadu_si256((const __m256i *)(const void *)(A->qs + off));
            __m256i vb = _mm256_loadu_si256((const __m256i *)(const void *)(B->qs + off));
            __m256i a0 = _mm256_and_si256(va, lo_mask);
            __m256i b0 = _mm256_and_si256(vb, lo_mask);
            __m256i dp0 = _mm256_add_epi8(_mm256_shuffle_epi8(v_lut, a0), _mm256_shuffle_epi8(v_lut, b0));
            __m256i sm0 = _mm256_cmpgt_epi8(_mm256_xor_si256(a0, b0), v_sev);
            __m256i sd0 = _mm256_sub_epi8(_mm256_xor_si256(dp0, sm0), sm0);

            __m256i a1 = _mm256_and_si256(_mm256_srli_epi16(va, 4), lo_mask);
            __m256i b1 = _mm256_and_si256(_mm256_srli_epi16(vb, 4), lo_mask);
            __m256i dp1 = _mm256_add_epi8(_mm256_shuffle_epi8(v_lut, a1), _mm256_shuffle_epi8(v_lut, b1));
            __m256i sm1 = _mm256_cmpgt_epi8(_mm256_xor_si256(a1, b1), v_sev);
            __m256i sd1 = _mm256_sub_epi8(_mm256_xor_si256(dp1, sm1), sm1);

            vacc8 = _mm256_add_epi8(vacc8, _mm256_add_epi8(sd0, sd1));
        }
        __m256i s16 = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(vacc8)),
                                       _mm256_cvtepi8_epi16(_mm256_extracti128_si256(vacc8, 1)));
        vacc32 = _mm256_add_epi32(vacc32, _mm256_madd_epi16(s16, v_ones));
    }
    res.delta_sum += sbp_hsum_i32(vacc32);
    /* Vectorized header scale pass (16 int16 headers/iter, 0 stack spill) */
    __m256i hs32 = _mm256_setzero_si256();
    size_t hi = 0u;
    for (; hi + 16u <= n; hi += 16u) {
        __m256i ha = _mm256_loadu_si256((const __m256i *)(const void *)(A->hdrs + hi));
        __m256i hb = _mm256_loadu_si256((const __m256i *)(const void *)(B->hdrs + hi));
        hs32 = _mm256_add_epi32(hs32, _mm256_madd_epi16(_mm256_add_epi16(ha, hb), v_ones));
    }
    res.scale_sum += sbp_hsum_i32(hs32);
    for (; hi < n; ++hi) res.scale_sum += (int32_t)A->hdrs[hi] + (int32_t)B->hdrs[hi];
#elif defined(__wasm_simd128__)
    const v128_t lo_m  = wasm_i8x16_splat(0x0F);
    const v128_t v_sev = wasm_i8x16_splat(7);
    const v128_t v_lut = wasm_i8x16_make(3, 2, 1, 0, -1, -2, -3, -4, -4, -3, -2, -1, 0, 1, 2, 3);
    v128_t vacc32 = wasm_i32x4_splat(0);
    while (off + 16u <= total_bytes) {
        size_t chunk_end = off + 16u * 7u;
        if (chunk_end > total_bytes) chunk_end = total_bytes;
        v128_t vacc8 = wasm_i8x16_splat(0);
        for (; off + 16u <= chunk_end; off += 16u) {
            v128_t va = wasm_v128_load(A->qs + off);
            v128_t vb = wasm_v128_load(B->qs + off);
            v128_t a0 = wasm_v128_and(va, lo_m), b0 = wasm_v128_and(vb, lo_m);
            v128_t dp0 = wasm_i8x16_add(wasm_i8x16_swizzle(v_lut, a0), wasm_i8x16_swizzle(v_lut, b0));
            v128_t sm0 = wasm_i8x16_gt(wasm_v128_xor(a0, b0), v_sev);
            v128_t sd0 = wasm_i8x16_sub(wasm_v128_xor(dp0, sm0), sm0);
            v128_t a1 = wasm_v128_and(wasm_u16x8_shr(va, 4), lo_m), b1 = wasm_v128_and(wasm_u16x8_shr(vb, 4), lo_m);
            v128_t dp1 = wasm_i8x16_add(wasm_i8x16_swizzle(v_lut, a1), wasm_i8x16_swizzle(v_lut, b1));
            v128_t sm1 = wasm_i8x16_gt(wasm_v128_xor(a1, b1), v_sev);
            v128_t sd1 = wasm_i8x16_sub(wasm_v128_xor(dp1, sm1), sm1);
            vacc8 = wasm_i8x16_add(vacc8, wasm_i8x16_add(sd0, sd1));
        }
        vacc32 = wasm_i32x4_add(vacc32, wasm_i32x4_extadd_pairwise_i16x8(wasm_i16x8_extadd_pairwise_i8x16(vacc8)));
    }
    res.delta_sum += wasm_i32x4_extract_lane(vacc32, 0) + wasm_i32x4_extract_lane(vacc32, 1)
                   + wasm_i32x4_extract_lane(vacc32, 2) + wasm_i32x4_extract_lane(vacc32, 3);
    res.scale_sum += sbp4_hdr_sum_i16(A->hdrs, n) + sbp4_hdr_sum_i16(B->hdrs, n);
#else
    res.scale_sum += sbp4_hdr_sum_i16(A->hdrs, n) + sbp4_hdr_sum_i16(B->hdrs, n);
#endif
    for (; off + SBP4_BYTES <= total_bytes; off += SBP4_BYTES) {
        res.delta_sum += sbp4_qs_dot_delta(A->qs + off, B->qs + off);
    }
    return res;
}

static inline sbp4_dot_res_t polar4_dot_soa_tiled(const sbp4_soa_t *A,
                                                  const sbp4_soa_t *B) {
    sbp4_dot_res_t res = { 0, 0 };
    const size_t n = A->n_blocks;
    const size_t total_bytes = n * SBP4_BYTES;
    size_t off = 0u;
#if defined(__AVX2__)
    /* Full 256-bit Polar4 streaming: 64 nibbles/iter, 1 vpshufb for rho + 1 for align! */
    const __m256i lo_mask = _mm256_set1_epi8(0x0F);
    const __m256i m3      = _mm256_set1_epi8(0x03);
    const __m256i v_ones  = _mm256_set1_epi16(1);
    const __m256i v_rlut  = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(-2, -2, -2, -2, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1));
    const __m256i v_alut  = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0));
    __m256i vacc32 = _mm256_setzero_si256();
    while (off + 32u <= total_bytes) {
        size_t chunk_end = off + 32u * 7u;
        if (chunk_end > total_bytes) chunk_end = total_bytes;
        __m256i vacc8 = _mm256_setzero_si256();
        for (; off + 32u <= chunk_end; off += 32u) {
            __m256i va = _mm256_loadu_si256((const __m256i *)(const void *)(A->qs + off));
            __m256i vb = _mm256_loadu_si256((const __m256i *)(const void *)(B->qs + off));
            __m256i a0 = _mm256_and_si256(va, lo_mask);
            __m256i b0 = _mm256_and_si256(vb, lo_mask);
            __m256i r0 = _mm256_add_epi8(_mm256_shuffle_epi8(v_rlut, a0), _mm256_shuffle_epi8(v_rlut, b0));
            __m256i t0 = _mm256_shuffle_epi8(v_alut, _mm256_and_si256(_mm256_sub_epi8(a0, b0), m3));

            __m256i a1 = _mm256_and_si256(_mm256_srli_epi16(va, 4), lo_mask);
            __m256i b1 = _mm256_and_si256(_mm256_srli_epi16(vb, 4), lo_mask);
            __m256i r1 = _mm256_add_epi8(_mm256_shuffle_epi8(v_rlut, a1), _mm256_shuffle_epi8(v_rlut, b1));
            __m256i t1 = _mm256_shuffle_epi8(v_alut, _mm256_and_si256(_mm256_sub_epi8(a1, b1), m3));

            vacc8 = _mm256_add_epi8(vacc8, _mm256_add_epi8(_mm256_add_epi8(r0, t0), _mm256_add_epi8(r1, t1)));
        }
        __m256i s16 = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(vacc8)),
                                       _mm256_cvtepi8_epi16(_mm256_extracti128_si256(vacc8, 1)));
        vacc32 = _mm256_add_epi32(vacc32, _mm256_madd_epi16(s16, v_ones));
    }
    res.delta_sum += sbp_hsum_i32(vacc32);
    __m256i hs32 = _mm256_setzero_si256();
    size_t hi = 0u;
    for (; hi + 16u <= n; hi += 16u) {
        __m256i ha = _mm256_loadu_si256((const __m256i *)(const void *)(A->hdrs + hi));
        __m256i hb = _mm256_loadu_si256((const __m256i *)(const void *)(B->hdrs + hi));
        hs32 = _mm256_add_epi32(hs32, _mm256_madd_epi16(_mm256_add_epi16(ha, hb), v_ones));
    }
    res.scale_sum += sbp_hsum_i32(hs32);
    for (; hi < n; ++hi) res.scale_sum += (int32_t)A->hdrs[hi] + (int32_t)B->hdrs[hi];
#elif defined(__wasm_simd128__)
    const v128_t lo_m   = wasm_i8x16_splat(0x0F);
    const v128_t m3     = wasm_i8x16_splat(0x03);
    const v128_t v_rlut = wasm_i8x16_make(-2, -2, -2, -2, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1);
    const v128_t v_alut = wasm_i8x16_make( 2,  0, -2,  0,  0,  0,  0,  0, 0, 0, 0, 0, 0, 0, 0, 0);
    v128_t vacc32 = wasm_i32x4_splat(0);
    while (off + 16u <= total_bytes) {
        size_t chunk_end = off + 16u * 7u;
        if (chunk_end > total_bytes) chunk_end = total_bytes;
        v128_t vacc8 = wasm_i8x16_splat(0);
        for (; off + 16u <= chunk_end; off += 16u) {
            v128_t va = wasm_v128_load(A->qs + off);
            v128_t vb = wasm_v128_load(B->qs + off);
            v128_t a0 = wasm_v128_and(va, lo_m), b0 = wasm_v128_and(vb, lo_m);
            v128_t r0 = wasm_i8x16_add(wasm_i8x16_swizzle(v_rlut, a0), wasm_i8x16_swizzle(v_rlut, b0));
            v128_t t0 = wasm_i8x16_swizzle(v_alut, wasm_v128_and(wasm_i8x16_sub(a0, b0), m3));
            v128_t a1 = wasm_v128_and(wasm_u16x8_shr(va, 4), lo_m), b1 = wasm_v128_and(wasm_u16x8_shr(vb, 4), lo_m);
            v128_t r1 = wasm_i8x16_add(wasm_i8x16_swizzle(v_rlut, a1), wasm_i8x16_swizzle(v_rlut, b1));
            v128_t t1 = wasm_i8x16_swizzle(v_alut, wasm_v128_and(wasm_i8x16_sub(a1, b1), m3));
            vacc8 = wasm_i8x16_add(vacc8, wasm_i8x16_add(wasm_i8x16_add(r0, t0), wasm_i8x16_add(r1, t1)));
        }
        vacc32 = wasm_i32x4_add(vacc32, wasm_i32x4_extadd_pairwise_i16x8(wasm_i16x8_extadd_pairwise_i8x16(vacc8)));
    }
    res.delta_sum += wasm_i32x4_extract_lane(vacc32, 0) + wasm_i32x4_extract_lane(vacc32, 1)
                   + wasm_i32x4_extract_lane(vacc32, 2) + wasm_i32x4_extract_lane(vacc32, 3);
    res.scale_sum += sbp4_hdr_sum_i16(A->hdrs, n) + sbp4_hdr_sum_i16(B->hdrs, n);
#else
    res.scale_sum += sbp4_hdr_sum_i16(A->hdrs, n) + sbp4_hdr_sum_i16(B->hdrs, n);
#endif
    for (; off + SBP4_BYTES <= total_bytes; off += SBP4_BYTES) {
        res.delta_sum += polar4_qs_dot_delta(A->qs + off, B->qs + off);
    }
    return res;
}

/* Tiled SoA Polar4 wrap-free phase turn (zero header touch inside hot loop!) */
static inline void polar4_turn_soa_tiled(const sbp4_soa_t *in, uint8_t dth, sbp4_soa_t *out) {
    const uint8_t dt = (uint8_t)(dth & 0x03u);
    const uint8_t dt_pair = (uint8_t)(dt | (dt << 4));
    const size_t total_bytes = in->n_blocks * SBP4_BYTES;
    size_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_rm = _mm256_set1_epi8((char)0xCCu);
    const __m256i v_pm = _mm256_set1_epi8((char)0x33u);
    const __m256i v_dt = _mm256_set1_epi8((char)dt_pair);
    for (; i + 32u <= total_bytes; i += 32u) {
        __m256i v  = _mm256_loadu_si256((const __m256i *)(const void *)(in->qs + i));
        __m256i rh = _mm256_and_si256(v, v_rm);
        __m256i th = _mm256_and_si256(_mm256_add_epi8(_mm256_and_si256(v, v_pm), v_dt), v_pm);
        _mm256_storeu_si256((__m256i *)(void *)(out->qs + i), _mm256_or_si256(rh, th));
    }
#elif defined(__wasm_simd128__)
    const v128_t v_rm = wasm_i8x16_splat((char)0xCCu);
    const v128_t v_pm = wasm_i8x16_splat((char)0x33u);
    const v128_t v_dt = wasm_i8x16_splat((char)dt_pair);
    for (; i + 16u <= total_bytes; i += 16u) {
        v128_t v  = wasm_v128_load(in->qs + i);
        v128_t rh = wasm_v128_and(v, v_rm);
        v128_t th = wasm_v128_and(wasm_i8x16_add(wasm_v128_and(v, v_pm), v_dt), v_pm);
        wasm_v128_store(out->qs + i, wasm_v128_or(rh, th));
    }
#endif
    for (; i < total_bytes; ++i) {
        uint8_t b = in->qs[i];
        out->qs[i] = (uint8_t)((b & 0xCCu) | (((b & 0x33u) + dt_pair) & 0x33u));
    }
    memcpy(out->hdrs, in->hdrs, in->n_blocks * sizeof(int16_t));
    out->n_blocks = in->n_blocks;
}

/* ========================================================================= */
/* 5. 4x4 Weight & Cache-Reuse SBP4 SoA GEMM                                 */
/*    Loads 4 weight rows + 4 input rows (8 loads) per 64 nibbles and        */
/*    computes 16 output tiles = 4.0x fewer RAM loads & 4.0x vpshufb reuse.  */
/* ========================================================================= */
static inline void sbp4_gemm_soa_4x4(const sbp4_soa_t *W_rows, size_t M,
                                     const sbp4_soa_t *B_rows, size_t N,
                                     sbp4_dot_res_t *Y) {
    const size_t n_blocks = W_rows[0].n_blocks;
    const size_t total_bytes = n_blocks * SBP4_BYTES;
    (void)total_bytes;
    size_t m = 0u;
#if defined(__AVX2__)
    const __m256i lo_mask = _mm256_set1_epi8(0x0F);
    const __m256i v_sev   = _mm256_set1_epi8(7);
    const __m256i v_ones  = _mm256_set1_epi16(1);
    const __m256i v_lut   = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(3, 2, 1, 0, -1, -2, -3, -4, -4, -3, -2, -1, 0, 1, 2, 3));
    for (; m + 4u <= M; m += 4u) {
        size_t n = 0u;
        for (; n + 4u <= N; n += 4u) {
            __m256i acc32[4][4];
            for (int r = 0; r < 4; ++r)
                for (int c = 0; c < 4; ++c)
                    acc32[r][c] = _mm256_setzero_si256();
            size_t off = 0u;
            while (off + 32u <= total_bytes) {
                size_t chunk_end = off + 32u * 7u;
                if (chunk_end > total_bytes) chunk_end = total_bytes;
                __m256i acc8[4][4];
                for (int r = 0; r < 4; ++r)
                    for (int c = 0; c < 4; ++c)
                        acc8[r][c] = _mm256_setzero_si256();
                for (; off + 32u <= chunk_end; off += 32u) {
                    /* Load & decode 4 W rows ONCE (reused across all 4 B rows) */
                    __m256i wa0[4], wa1[4], wla0[4], wla1[4];
                    __m256i wb0[4], wb1[4], wlb0[4], wlb1[4];
                    for (int r = 0; r < 4; ++r) {
                        __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(W_rows[m + (size_t)r].qs + off));
                        wa0[r]  = _mm256_and_si256(v, lo_mask);
                        wa1[r]  = _mm256_and_si256(_mm256_srli_epi16(v, 4), lo_mask);
                        wla0[r] = _mm256_shuffle_epi8(v_lut, wa0[r]);
                        wla1[r] = _mm256_shuffle_epi8(v_lut, wa1[r]);
                    }
                    /* Load & decode 4 B rows ONCE (reused across all 4 W rows) */
                    for (int c = 0; c < 4; ++c) {
                        __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(B_rows[n + (size_t)c].qs + off));
                        wb0[c]  = _mm256_and_si256(v, lo_mask);
                        wb1[c]  = _mm256_and_si256(_mm256_srli_epi16(v, 4), lo_mask);
                        wlb0[c] = _mm256_shuffle_epi8(v_lut, wb0[c]);
                        wlb1[c] = _mm256_shuffle_epi8(v_lut, wb1[c]);
                    }
                    /* 16 output tiles from only 8 loads (4x RAM reuse!) */
                    for (int r = 0; r < 4; ++r) {
                        for (int c = 0; c < 4; ++c) {
                            __m256i dp0 = _mm256_add_epi8(wla0[r], wlb0[c]);
                            __m256i sm0 = _mm256_cmpgt_epi8(_mm256_xor_si256(wa0[r], wb0[c]), v_sev);
                            __m256i sd0 = _mm256_sub_epi8(_mm256_xor_si256(dp0, sm0), sm0);
                            __m256i dp1 = _mm256_add_epi8(wla1[r], wlb1[c]);
                            __m256i sm1 = _mm256_cmpgt_epi8(_mm256_xor_si256(wa1[r], wb1[c]), v_sev);
                            __m256i sd1 = _mm256_sub_epi8(_mm256_xor_si256(dp1, sm1), sm1);
                            acc8[r][c] = _mm256_add_epi8(acc8[r][c], _mm256_add_epi8(sd0, sd1));
                        }
                    }
                }
                for (int r = 0; r < 4; ++r)
                    for (int c = 0; c < 4; ++c) {
                        __m256i s16 = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(acc8[r][c])),
                                                       _mm256_cvtepi8_epi16(_mm256_extracti128_si256(acc8[r][c], 1)));
                        acc32[r][c] = _mm256_add_epi32(acc32[r][c], _mm256_madd_epi16(s16, v_ones));
                    }
            }
            /* Epilogue: register-only reduction & vectorized header sums */
            int32_t w_hsum[4], b_hsum[4];
            for (int r = 0; r < 4; ++r) w_hsum[r] = sbp4_hdr_sum_i16(W_rows[m + (size_t)r].hdrs, n_blocks);
            for (int c = 0; c < 4; ++c) b_hsum[c] = sbp4_hdr_sum_i16(B_rows[n + (size_t)c].hdrs, n_blocks);
            for (int r = 0; r < 4; ++r) {
                for (int c = 0; c < 4; ++c) {
                    int32_t dsum = sbp_hsum_i32(acc32[r][c]);
                    for (size_t to = off; to + SBP4_BYTES <= total_bytes; to += SBP4_BYTES)
                        dsum += sbp4_qs_dot_delta(W_rows[m + (size_t)r].qs + to, B_rows[n + (size_t)c].qs + to);
                    Y[(m + (size_t)r) * N + (n + (size_t)c)].delta_sum = dsum;
                    Y[(m + (size_t)r) * N + (n + (size_t)c)].scale_sum = w_hsum[r] + b_hsum[c];
                }
            }
        }
        for (; n < N; ++n)
            for (size_t r = 0u; r < 4u; ++r)
                Y[(m + r) * N + n] = sbp4_dot_soa_tiled(&W_rows[m + r], &B_rows[n]);
    }
#endif
    for (; m < M; ++m)
        for (size_t n = 0u; n < N; ++n)
            Y[m * N + n] = sbp4_dot_soa_tiled(&W_rows[m], &B_rows[n]);
}

/* ========================================================================= */
/* 6. Tiled SBP4 & Polar4 SoA GEMV (4x1 input reuse) + Polar4 4x4 GEMM       */
/* ========================================================================= */
static inline void sbp4_gemv_soa_tiled(const sbp4_soa_t *W_rows, size_t M,
                                       const sbp4_soa_t *x,
                                       sbp4_dot_res_t *y) {
    const size_t n_blocks = x->n_blocks;
    const size_t total_bytes = n_blocks * SBP4_BYTES;
    int32_t x_hsum = sbp4_hdr_sum_i16(x->hdrs, n_blocks);
    size_t m = 0u;
    (void)total_bytes;
#if defined(__AVX2__)
    const __m256i lo_mask = _mm256_set1_epi8(0x0F);
    const __m256i v_sev   = _mm256_set1_epi8(7);
    const __m256i v_ones  = _mm256_set1_epi16(1);
    const __m256i v_lut   = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(3, 2, 1, 0, -1, -2, -3, -4, -4, -3, -2, -1, 0, 1, 2, 3));
    for (; m + 4u <= M; m += 4u) {
        __m256i acc32[4] = {
            _mm256_setzero_si256(), _mm256_setzero_si256(),
            _mm256_setzero_si256(), _mm256_setzero_si256()
        };
        size_t off = 0u;
        while (off + 32u <= total_bytes) {
            size_t chunk_end = off + 32u * 7u;
            if (chunk_end > total_bytes) chunk_end = total_bytes;
            __m256i acc8[4] = {
                _mm256_setzero_si256(), _mm256_setzero_si256(),
                _mm256_setzero_si256(), _mm256_setzero_si256()
            };
            for (; off + 32u <= chunk_end; off += 32u) {
                __m256i vx  = _mm256_loadu_si256((const __m256i *)(const void *)(x->qs + off));
                __m256i x0  = _mm256_and_si256(vx, lo_mask);
                __m256i x1  = _mm256_and_si256(_mm256_srli_epi16(vx, 4), lo_mask);
                __m256i xl0 = _mm256_shuffle_epi8(v_lut, x0);
                __m256i xl1 = _mm256_shuffle_epi8(v_lut, x1);
                for (int r = 0; r < 4; ++r) {
                    __m256i vw  = _mm256_loadu_si256((const __m256i *)(const void *)(W_rows[m + (size_t)r].qs + off));
                    __m256i a0  = _mm256_and_si256(vw, lo_mask);
                    __m256i a1  = _mm256_and_si256(_mm256_srli_epi16(vw, 4), lo_mask);
                    __m256i dp0 = _mm256_add_epi8(_mm256_shuffle_epi8(v_lut, a0), xl0);
                    __m256i sm0 = _mm256_cmpgt_epi8(_mm256_xor_si256(a0, x0), v_sev);
                    __m256i sd0 = _mm256_sub_epi8(_mm256_xor_si256(dp0, sm0), sm0);
                    __m256i dp1 = _mm256_add_epi8(_mm256_shuffle_epi8(v_lut, a1), xl1);
                    __m256i sm1 = _mm256_cmpgt_epi8(_mm256_xor_si256(a1, x1), v_sev);
                    __m256i sd1 = _mm256_sub_epi8(_mm256_xor_si256(dp1, sm1), sm1);
                    acc8[r] = _mm256_add_epi8(acc8[r], _mm256_add_epi8(sd0, sd1));
                }
            }
            for (int r = 0; r < 4; ++r) {
                __m256i s16 = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(acc8[r])),
                                               _mm256_cvtepi8_epi16(_mm256_extracti128_si256(acc8[r], 1)));
                acc32[r] = _mm256_add_epi32(acc32[r], _mm256_madd_epi16(s16, v_ones));
            }
        }
        for (int r = 0; r < 4; ++r) {
            int32_t dsum = sbp_hsum_i32(acc32[r]);
            for (size_t to = off; to + SBP4_BYTES <= total_bytes; to += SBP4_BYTES)
                dsum += sbp4_qs_dot_delta(W_rows[m + (size_t)r].qs + to, x->qs + to);
            int32_t w_hsum = sbp4_hdr_sum_i16(W_rows[m + (size_t)r].hdrs, n_blocks);
            y[m + (size_t)r].delta_sum = dsum;
            y[m + (size_t)r].scale_sum = w_hsum + x_hsum;
        }
    }
#endif
    (void)x_hsum;
    for (; m < M; ++m)
        y[m] = sbp4_dot_soa_tiled(&W_rows[m], x);
}

static inline void polar4_gemv_soa_tiled(const sbp4_soa_t *W_rows, size_t M,
                                         const sbp4_soa_t *x,
                                         sbp4_dot_res_t *y) {
    const size_t n_blocks = x->n_blocks;
    const size_t total_bytes = n_blocks * SBP4_BYTES;
    int32_t x_hsum = sbp4_hdr_sum_i16(x->hdrs, n_blocks);
    size_t m = 0u;
    (void)total_bytes;
#if defined(__AVX2__)
    const __m256i lo_mask = _mm256_set1_epi8(0x0F);
    const __m256i m3      = _mm256_set1_epi8(0x03);
    const __m256i v_ones  = _mm256_set1_epi16(1);
    const __m256i v_rlut  = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(-2, -2, -2, -2, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1));
    const __m256i v_alut  = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0));
    for (; m + 4u <= M; m += 4u) {
        __m256i acc32[4] = {
            _mm256_setzero_si256(), _mm256_setzero_si256(),
            _mm256_setzero_si256(), _mm256_setzero_si256()
        };
        size_t off = 0u;
        while (off + 32u <= total_bytes) {
            size_t chunk_end = off + 32u * 7u;
            if (chunk_end > total_bytes) chunk_end = total_bytes;
            __m256i acc8[4] = {
                _mm256_setzero_si256(), _mm256_setzero_si256(),
                _mm256_setzero_si256(), _mm256_setzero_si256()
            };
            for (; off + 32u <= chunk_end; off += 32u) {
                __m256i vx  = _mm256_loadu_si256((const __m256i *)(const void *)(x->qs + off));
                __m256i x0  = _mm256_and_si256(vx, lo_mask);
                __m256i x1  = _mm256_and_si256(_mm256_srli_epi16(vx, 4), lo_mask);
                __m256i xr0 = _mm256_shuffle_epi8(v_rlut, x0);
                __m256i xr1 = _mm256_shuffle_epi8(v_rlut, x1);
                for (int r = 0; r < 4; ++r) {
                    __m256i vw = _mm256_loadu_si256((const __m256i *)(const void *)(W_rows[m + (size_t)r].qs + off));
                    __m256i a0 = _mm256_and_si256(vw, lo_mask);
                    __m256i a1 = _mm256_and_si256(_mm256_srli_epi16(vw, 4), lo_mask);
                    __m256i r0 = _mm256_add_epi8(_mm256_shuffle_epi8(v_rlut, a0), xr0);
                    __m256i t0 = _mm256_shuffle_epi8(v_alut, _mm256_and_si256(_mm256_sub_epi8(a0, x0), m3));
                    __m256i r1 = _mm256_add_epi8(_mm256_shuffle_epi8(v_rlut, a1), xr1);
                    __m256i t1 = _mm256_shuffle_epi8(v_alut, _mm256_and_si256(_mm256_sub_epi8(a1, x1), m3));
                    acc8[r] = _mm256_add_epi8(acc8[r], _mm256_add_epi8(_mm256_add_epi8(r0, t0), _mm256_add_epi8(r1, t1)));
                }
            }
            for (int r = 0; r < 4; ++r) {
                __m256i s16 = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(acc8[r])),
                                               _mm256_cvtepi8_epi16(_mm256_extracti128_si256(acc8[r], 1)));
                acc32[r] = _mm256_add_epi32(acc32[r], _mm256_madd_epi16(s16, v_ones));
            }
        }
        for (int r = 0; r < 4; ++r) {
            int32_t dsum = sbp_hsum_i32(acc32[r]);
            for (size_t to = off; to + SBP4_BYTES <= total_bytes; to += SBP4_BYTES)
                dsum += polar4_qs_dot_delta(W_rows[m + (size_t)r].qs + to, x->qs + to);
            int32_t w_hsum = sbp4_hdr_sum_i16(W_rows[m + (size_t)r].hdrs, n_blocks);
            y[m + (size_t)r].delta_sum = dsum;
            y[m + (size_t)r].scale_sum = w_hsum + x_hsum;
        }
    }
#endif
    (void)x_hsum;
    for (; m < M; ++m)
        y[m] = polar4_dot_soa_tiled(&W_rows[m], x);
}

static inline void polar4_gemm_soa_4x4(const sbp4_soa_t *W_rows, size_t M,
                                       const sbp4_soa_t *B_rows, size_t N,
                                       sbp4_dot_res_t *Y) {
    const size_t n_blocks = W_rows[0].n_blocks;
    const size_t total_bytes = n_blocks * SBP4_BYTES;
    size_t m = 0u;
    (void)total_bytes;
#if defined(__AVX2__)
    const __m256i lo_mask = _mm256_set1_epi8(0x0F);
    const __m256i m3      = _mm256_set1_epi8(0x03);
    const __m256i v_ones  = _mm256_set1_epi16(1);
    const __m256i v_rlut  = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(-2, -2, -2, -2, -1, -1, -1, -1, 0, 0, 0, 0, 1, 1, 1, 1));
    const __m256i v_alut  = _mm256_broadcastsi128_si256(
        _mm_setr_epi8(2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0));
    for (; m + 4u <= M; m += 4u) {
        size_t n = 0u;
        for (; n + 4u <= N; n += 4u) {
            __m256i acc32[4][4];
            for (int r = 0; r < 4; ++r)
                for (int c = 0; c < 4; ++c)
                    acc32[r][c] = _mm256_setzero_si256();
            size_t off = 0u;
            while (off + 32u <= total_bytes) {
                size_t chunk_end = off + 32u * 7u;
                if (chunk_end > total_bytes) chunk_end = total_bytes;
                __m256i acc8[4][4];
                for (int r = 0; r < 4; ++r)
                    for (int c = 0; c < 4; ++c)
                        acc8[r][c] = _mm256_setzero_si256();
                for (; off + 32u <= chunk_end; off += 32u) {
                    __m256i wa0[4], wa1[4], wra0[4], wra1[4];
                    __m256i wb0[4], wb1[4], wrb0[4], wrb1[4];
                    for (int r = 0; r < 4; ++r) {
                        __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(W_rows[m + (size_t)r].qs + off));
                        wa0[r]  = _mm256_and_si256(v, lo_mask);
                        wa1[r]  = _mm256_and_si256(_mm256_srli_epi16(v, 4), lo_mask);
                        wra0[r] = _mm256_shuffle_epi8(v_rlut, wa0[r]);
                        wra1[r] = _mm256_shuffle_epi8(v_rlut, wa1[r]);
                    }
                    for (int c = 0; c < 4; ++c) {
                        __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(B_rows[n + (size_t)c].qs + off));
                        wb0[c]  = _mm256_and_si256(v, lo_mask);
                        wb1[c]  = _mm256_and_si256(_mm256_srli_epi16(v, 4), lo_mask);
                        wrb0[c] = _mm256_shuffle_epi8(v_rlut, wb0[c]);
                        wrb1[c] = _mm256_shuffle_epi8(v_rlut, wb1[c]);
                    }
                    for (int r = 0; r < 4; ++r) {
                        for (int c = 0; c < 4; ++c) {
                            __m256i r0 = _mm256_add_epi8(wra0[r], wrb0[c]);
                            __m256i t0 = _mm256_shuffle_epi8(v_alut, _mm256_and_si256(_mm256_sub_epi8(wa0[r], wb0[c]), m3));
                            __m256i r1 = _mm256_add_epi8(wra1[r], wrb1[c]);
                            __m256i t1 = _mm256_shuffle_epi8(v_alut, _mm256_and_si256(_mm256_sub_epi8(wa1[r], wb1[c]), m3));
                            acc8[r][c] = _mm256_add_epi8(acc8[r][c], _mm256_add_epi8(_mm256_add_epi8(r0, t0), _mm256_add_epi8(r1, t1)));
                        }
                    }
                }
                for (int r = 0; r < 4; ++r)
                    for (int c = 0; c < 4; ++c) {
                        __m256i s16 = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(acc8[r][c])),
                                                       _mm256_cvtepi8_epi16(_mm256_extracti128_si256(acc8[r][c], 1)));
                        acc32[r][c] = _mm256_add_epi32(acc32[r][c], _mm256_madd_epi16(s16, v_ones));
                    }
            }
            int32_t w_hsum[4], b_hsum[4];
            for (int r = 0; r < 4; ++r) w_hsum[r] = sbp4_hdr_sum_i16(W_rows[m + (size_t)r].hdrs, n_blocks);
            for (int c = 0; c < 4; ++c) b_hsum[c] = sbp4_hdr_sum_i16(B_rows[n + (size_t)c].hdrs, n_blocks);
            for (int r = 0; r < 4; ++r) {
                for (int c = 0; c < 4; ++c) {
                    int32_t dsum = sbp_hsum_i32(acc32[r][c]);
                    for (size_t to = off; to + SBP4_BYTES <= total_bytes; to += SBP4_BYTES)
                        dsum += polar4_qs_dot_delta(W_rows[m + (size_t)r].qs + to, B_rows[n + (size_t)c].qs + to);
                    Y[(m + (size_t)r) * N + (n + (size_t)c)].delta_sum = dsum;
                    Y[(m + (size_t)r) * N + (n + (size_t)c)].scale_sum = w_hsum[r] + b_hsum[c];
                }
            }
        }
        for (; n < N; ++n)
            for (size_t r = 0u; r < 4u; ++r)
                Y[(m + r) * N + n] = polar4_dot_soa_tiled(&W_rows[m + r], &B_rows[n]);
    }
#endif
    for (; m < M; ++m)
        for (size_t n = 0u; n < N; ++n)
            Y[m * N + n] = polar4_dot_soa_tiled(&W_rows[m], &B_rows[n]);
}

#ifdef __cplusplus
}
#endif

#endif /* SBP4_TILED_H */
