/*
 * sbp_ml.c — Clean Rocq-Verified, AVX2-Vectorized, OpenMP-Parallel C11 ML Library
 *
 * Composes sdk/c/ (sbp.h, sbp_two_readings.h, sbp_micro.h) and Coq-extracted
 * sdk/ml/sbp_ml_extracted.h directly.
 *
 * Exact 4-Role Format Hierarchy:
 *   - Weights (Inference)  : Geometric 4-bit SBP4  (sbp4_blk32_t)
 *   - Activations / Acc /
 *     Training State       : Geometric 8-bit SBP8  (sbp8_blk32_t)
 *   - KV Cache             : Dynamic-Scale Polar8  (polar8_blk32_t)
 *   - ALL Non-Linear Ops   : Polar16               (sbp_polar16_t)
 *
 * ZERO float, ZERO double, ZERO <math.h>, ZERO -lm, ZERO LUTs.
 * ZERO int64_t, ZERO uint64_t, ZERO __int128.
 * Bit-exact parity across AVX2 (-mavx2) == Scalar (-mno-avx2) == Rocq 9.1.1 Oracle.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#include "sbp_ml.h"
#include "sbp.h"

#include <stdlib.h>
#include <string.h>

#if defined(__AVX2__)
#include <immintrin.h>
#endif

#if defined(_OPENMP)
#include <omp.h>
#endif

const char *sbp_ml_isa_name(void) {
#if defined(__AVX2__)
    return "AVX2";
#else
    return "SCALAR";
#endif
}

/* ========================================================================= */
/* Internal Helpers (Pure 32-bit Integer + AVX2 8-Lane Vector Primitives)    */
/* ========================================================================= */

static inline int8_t sbpml_clamp_beta(int32_t b) {
    if (b < -127) return -127;
    if (b > 127)  return 127;
    return (int8_t)b;
}

static inline uint8_t sbpml_align_s8_to_beta(uint8_t w, int32_t cur_b, int32_t tgt_b) {
    if (sbpml_s8_is_sentinel((int32_t)w) || cur_b == tgt_b) return w;
    int32_t raw = sbpml_s8_abs((int32_t)w) + sbpml_shl(cur_b - tgt_b, 5);
    if (raw < SBPML_S8_HALF) return 0u;
    int32_t m = sbpml_clamp(raw, SBPML_S8_HALF, SBPML_S8_TOP);
    return (uint8_t)(sbpml_s8_is_pos((int32_t)w) ? m : sbpml_s8_neg(m));
}

#if defined(__AVX2__)

/* 8-lane clamp [lo, hi] in int32_t */
static inline __m256i avx2_clamp_i32(__m256i x, __m256i lo, __m256i hi) {
    return _mm256_min_epi32(_mm256_max_epi32(x, lo), hi);
}

/* 8-lane sbpml_s8_neg: (w==0 || w==255) ? w : (255 - w) */
static inline __m256i avx2_s8_neg(__m256i w) {
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v255 = _mm256_set1_epi32(255);
    __m256i keep = _mm256_or_si256(_mm256_cmpeq_epi32(w, v0), _mm256_cmpeq_epi32(w, v255));
    __m256i neg  = _mm256_sub_epi32(v255, w);
    return _mm256_blendv_epi8(neg, w, keep);
}

/* 8-lane sbpml_s8_abs: (w >= 128) ? w : s8_neg(w) */
static inline __m256i avx2_s8_abs(__m256i w) {
    const __m256i v127 = _mm256_set1_epi32(127);
    __m256i is_pos = _mm256_cmpgt_epi32(w, v127);
    return _mm256_blendv_epi8(avx2_s8_neg(w), w, is_pos);
}

/* 8-lane sbpml_s8_rebase_geo (exact 4-step dynamic N06 rebase, matches Coq bit-for-bit) */
static inline void avx2_s8_rebase_geo(__m256i raw, __m256i beta, __m256i *out_w, __m256i *out_b) {
    const __m256i vtop  = _mm256_set1_epi32(SBPML_S8_TOP);
    const __m256i vhalf = _mm256_set1_epi32(SBPML_S8_HALF);
    const __m256i vq    = _mm256_set1_epi32(SBPML_S8_Q);
    const __m256i v1    = _mm256_set1_epi32(1);
    for (int step = 0; step < 4; ++step) {
        __m256i hi = _mm256_cmpgt_epi32(raw, vtop);
        __m256i lo = _mm256_andnot_si256(hi, _mm256_cmpgt_epi32(vhalf, raw));
        raw  = _mm256_sub_epi32(raw, _mm256_and_si256(hi, vq));
        beta = _mm256_add_epi32(beta, _mm256_and_si256(hi, v1));
        raw  = _mm256_add_epi32(raw, _mm256_and_si256(lo, vq));
        beta = _mm256_sub_epi32(beta, _mm256_and_si256(lo, v1));
    }
    *out_w = raw;
    *out_b = beta;
}

/* 8-lane sbpml_p16_rebase_rho (exact 4-step dynamic N06 rebase, matches Coq bit-for-bit) */
static inline void avx2_p16_rebase_rho(__m256i r, __m256i *out_r, __m256i *out_db) {
    const __m256i v253 = _mm256_set1_epi32(253);
    const __m256i v2   = _mm256_set1_epi32(2);
    const __m256i v64  = _mm256_set1_epi32(64);
    const __m256i v1   = _mm256_set1_epi32(1);
    __m256i db = _mm256_setzero_si256();
    for (int step = 0; step < 4; ++step) {
        __m256i hi = _mm256_cmpgt_epi32(r, v253);
        __m256i lo = _mm256_andnot_si256(hi, _mm256_cmpgt_epi32(v2, r));
        r  = _mm256_sub_epi32(r, _mm256_and_si256(hi, v64));
        db = _mm256_add_epi32(db, _mm256_and_si256(hi, v1));
        r  = _mm256_add_epi32(r, _mm256_and_si256(lo, v64));
        db = _mm256_sub_epi32(db, _mm256_and_si256(lo, v1));
    }
    *out_r  = r;
    *out_db = db;
}

/* 8-lane sbpml_s4_to_s8 */
static inline __m256i avx2_s4_to_s8(__m256i w) {
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v2   = _mm256_set1_epi32(2);
    const __m256i v7   = _mm256_set1_epi32(7);
    const __m256i v12  = _mm256_set1_epi32(SBPML_S4_ONE);
    const __m256i v14  = _mm256_set1_epi32(14);
    const __m256i v15  = _mm256_set1_epi32(15);
    const __m256i v192 = _mm256_set1_epi32(SBPML_S8_ONE);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);

    __m256i is_pos = _mm256_cmpgt_epi32(w, v7);
    __m256i neg4   = _mm256_sub_epi32(v15, w);
    __m256i abs4   = _mm256_blendv_epi8(neg4, w, is_pos);
    __m256i disp4  = _mm256_sub_epi32(abs4, v12);
    __m256i m8     = _mm256_add_epi32(v192, _mm256_slli_epi32(disp4, 3));
    __m256i m8_neg = avx2_s8_neg(m8);
    __m256i ge2    = _mm256_cmpgt_epi32(w, v1);
    __m256i res    = _mm256_blendv_epi8(_mm256_and_si256(ge2, m8_neg), m8, is_pos);

    res = _mm256_blendv_epi8(res, v0,   _mm256_cmpeq_epi32(w, v0));
    res = _mm256_blendv_epi8(res, v1,   _mm256_cmpeq_epi32(w, v1));
    res = _mm256_blendv_epi8(res, v254, _mm256_cmpeq_epi32(w, v14));
    res = _mm256_blendv_epi8(res, v255, _mm256_cmpeq_epi32(w, v15));
    (void)v2;
    return res;
}

/* 8-lane sbpml_s8_geo_mul_rebased (exact parity with Coq) */
static inline void avx2_s8_geo_mul_rebased(__m256i a, __m256i b, __m256i *out_w, __m256i *out_db) {
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v127 = _mm256_set1_epi32(127);
    const __m256i v192 = _mm256_set1_epi32(SBPML_S8_ONE);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);

    __m256i pa   = _mm256_cmpgt_epi32(a, v127);
    __m256i pb   = _mm256_cmpgt_epi32(b, v127);
    __m256i same = _mm256_cmpeq_epi32(pa, pb);

    __m256i ma   = avx2_s8_abs(a);
    __m256i mb   = avx2_s8_abs(b);
    __m256i raw  = _mm256_sub_epi32(_mm256_add_epi32(ma, mb), v192);
    __m256i rw, rdb;
    avx2_s8_rebase_geo(raw, v0, &rw, &rdb);
    __m256i fin_w = _mm256_blendv_epi8(avx2_s8_neg(rw), rw, same);

    __m256i is_inf  = _mm256_or_si256(
        _mm256_or_si256(_mm256_cmpeq_epi32(a, v1), _mm256_cmpeq_epi32(a, v254)),
        _mm256_or_si256(_mm256_cmpeq_epi32(b, v1), _mm256_cmpeq_epi32(b, v254)));
    __m256i is_zero = _mm256_or_si256(_mm256_cmpeq_epi32(a, v0), _mm256_cmpeq_epi32(b, v0));
    __m256i is_nan  = _mm256_or_si256(_mm256_cmpeq_epi32(a, v255), _mm256_cmpeq_epi32(b, v255));

    __m256i inf_w = _mm256_blendv_epi8(v1, v254, same);
    __m256i w = _mm256_blendv_epi8(fin_w, inf_w, is_inf);
    __m256i d = _mm256_andnot_si256(is_inf, rdb);
    w = _mm256_blendv_epi8(w, v0,   is_zero);
    d = _mm256_andnot_si256(is_zero, d);
    w = _mm256_blendv_epi8(w, v255, is_nan);
    d = _mm256_andnot_si256(is_nan, d);
    *out_w  = w;
    *out_db = d;
}

/* 8-lane sbpml_s8_sadd_hs (exact parity with Coq P00F halve-and-square) */
static inline void avx2_s8_sadd_hs(__m256i a, __m256i b, int32_t k, __m256i *out_w, __m256i *out_db) {
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v127 = _mm256_set1_epi32(127);
    const __m256i v192 = _mm256_set1_epi32(SBPML_S8_ONE);
    const __m256i v255 = _mm256_set1_epi32(255);
    int32_t sk = (k < 0) ? 0 : ((k > 30) ? 30 : k);

    __m256i pa   = _mm256_cmpgt_epi32(a, v127);
    __m256i pb   = _mm256_cmpgt_epi32(b, v127);
    __m256i same = _mm256_cmpeq_epi32(pa, pb);

    __m256i ma = avx2_s8_abs(a);
    __m256i mb = avx2_s8_abs(b);

    /* Same sign: halve -> madd -> square -> rebase */
    __m256i dah   = _mm256_srai_epi32(_mm256_sub_epi32(ma, v192), sk);
    __m256i dbh   = _mm256_srai_epi32(_mm256_sub_epi32(mb, v192), sk);
    __m256i dsum  = _mm256_slli_epi32(_mm256_add_epi32(dah, dbh), sk);
    __m256i s_raw = _mm256_add_epi32(v192, dsum);
    __m256i sw, sdb;
    avx2_s8_rebase_geo(s_raw, v0, &sw, &sdb);
    __m256i same_w = _mm256_blendv_epi8(avx2_s8_neg(sw), sw, pa);

    /* Opposite sign: msub(max, min) -> rebase -> sign of larger */
    __m256i a_gt_b = _mm256_cmpgt_epi32(ma, mb);
    __m256i eq_m   = _mm256_cmpeq_epi32(ma, mb);
    __m256i hi_m   = _mm256_blendv_epi8(mb, ma, a_gt_b);
    __m256i lo_m   = _mm256_blendv_epi8(ma, mb, a_gt_b);
    __m256i d_raw  = _mm256_add_epi32(_mm256_sub_epi32(hi_m, lo_m), v192);
    __m256i dw, ddb;
    avx2_s8_rebase_geo(d_raw, v0, &dw, &ddb);
    __m256i win_p  = _mm256_blendv_epi8(pb, pa, a_gt_b);
    __m256i opp_w  = _mm256_blendv_epi8(avx2_s8_neg(dw), dw, win_p);
    opp_w = _mm256_andnot_si256(eq_m, opp_w);
    ddb   = _mm256_andnot_si256(eq_m, ddb);

    __m256i w = _mm256_blendv_epi8(opp_w, same_w, same);
    __m256i d = _mm256_blendv_epi8(ddb,   sdb,    same);

    __m256i b_zero = _mm256_cmpeq_epi32(b, v0);
    __m256i a_zero = _mm256_cmpeq_epi32(a, v0);
    __m256i is_nan = _mm256_or_si256(_mm256_cmpeq_epi32(a, v255), _mm256_cmpeq_epi32(b, v255));

    w = _mm256_blendv_epi8(w, a,    b_zero);
    d = _mm256_andnot_si256(b_zero, d);
    w = _mm256_blendv_epi8(w, b,    a_zero);
    d = _mm256_andnot_si256(a_zero, d);
    w = _mm256_blendv_epi8(w, v255, is_nan);
    d = _mm256_andnot_si256(is_nan, d);
    *out_w  = w;
    *out_db = d;
}

/* 8-lane sbpml_p16_mul_rebased (exact parity with Coq) */
static inline void avx2_p16_mul_rebased(__m256i a, __m256i b, __m256i *out_w, __m256i *out_db) {
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v128 = _mm256_set1_epi32(SBPML_P16_HR);
    const __m256i v255 = _mm256_set1_epi32(255);

    __m256i ra = _mm256_and_si256(_mm256_srli_epi32(a, 8), v255);
    __m256i rb = _mm256_and_si256(_mm256_srli_epi32(b, 8), v255);
    __m256i ta = _mm256_and_si256(a, v255);
    __m256i tb = _mm256_and_si256(b, v255);

    __m256i is_z = _mm256_or_si256(_mm256_cmpeq_epi32(ra, v0), _mm256_cmpeq_epi32(rb, v0));
    __m256i rr, rdb;
    avx2_p16_rebase_rho(_mm256_sub_epi32(_mm256_add_epi32(ra, rb), v128), &rr, &rdb);
    __m256i rt = _mm256_and_si256(_mm256_add_epi32(ta, tb), v255);
    __m256i pk = _mm256_or_si256(_mm256_slli_epi32(_mm256_and_si256(rr, v255), 8), rt);
    *out_w  = _mm256_andnot_si256(is_z, pk);
    *out_db = _mm256_andnot_si256(is_z, rdb);
}

/* 8-lane sbpml_p16_sigmoid (exact parity with Coq) */
static inline __m256i avx2_p16_sigmoid(__m256i w) {
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v31  = _mm256_set1_epi32(31);
    const __m256i v63  = _mm256_set1_epi32(SBPML_P16_QT - 1);
    const __m256i v96  = _mm256_set1_epi32(SBPML_P16_HR - 32);
    const __m256i v192 = _mm256_set1_epi32(SBPML_P16_QT + SBPML_P16_HT);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);

    __m256i r = _mm256_and_si256(_mm256_srli_epi32(w, 8), v255);
    __m256i t = _mm256_and_si256(w, v255);
    __m256i sat = avx2_clamp_i32(_mm256_srai_epi32(r, 3), v0, v31);
    __m256i is_neg = _mm256_and_si256(_mm256_cmpgt_epi32(t, v63), _mm256_cmpgt_epi32(v192, t));
    __m256i r_pos = _mm256_add_epi32(v96, sat);
    __m256i r_neg = _mm256_sub_epi32(v96, sat);
    __m256i r_out = _mm256_blendv_epi8(r_pos, r_neg, is_neg);
    __m256i fin   = _mm256_slli_epi32(_mm256_and_si256(r_out, v255), 8);

    __m256i is_sent = _mm256_or_si256(
        _mm256_or_si256(_mm256_cmpeq_epi32(r, v0), _mm256_cmpeq_epi32(r, v1)),
        _mm256_or_si256(_mm256_cmpeq_epi32(r, v254), _mm256_cmpeq_epi32(r, v255)));
    __m256i sent_out = _mm256_blendv_epi8(w, _mm256_slli_epi32(v96, 8), _mm256_cmpeq_epi32(r, v0));
    return _mm256_blendv_epi8(fin, sent_out, is_sent);
}

/* 8-lane sbpml_s8_geo_lr_shift */
static inline __m256i avx2_s8_geo_lr_shift(__m256i g, int32_t lr_sh) {
    const __m256i v0    = _mm256_setzero_si256();
    const __m256i v1    = _mm256_set1_epi32(1);
    const __m256i v127  = _mm256_set1_epi32(127);
    const __m256i v128  = _mm256_set1_epi32(SBPML_S8_HALF);
    const __m256i v253  = _mm256_set1_epi32(SBPML_S8_TOP);
    const __m256i v254  = _mm256_set1_epi32(254);
    const __m256i v255  = _mm256_set1_epi32(255);
    const __m256i vsh   = _mm256_set1_epi32(sbpml_shl(lr_sh, 3));

    __m256i is_sent = _mm256_or_si256(
        _mm256_or_si256(_mm256_cmpeq_epi32(g, v0), _mm256_cmpeq_epi32(g, v1)),
        _mm256_or_si256(_mm256_cmpeq_epi32(g, v254), _mm256_cmpeq_epi32(g, v255)));
    __m256i is_pos = _mm256_cmpgt_epi32(g, v127);
    __m256i raw    = _mm256_sub_epi32(avx2_s8_abs(g), vsh);
    __m256i under  = _mm256_cmpgt_epi32(v128, raw);
    __m256i m      = avx2_clamp_i32(raw, v128, v253);
    __m256i out    = _mm256_blendv_epi8(avx2_s8_neg(m), m, is_pos);
    return _mm256_andnot_si256(_mm256_or_si256(is_sent, under), out);
}

static inline __m256i avx2_load_u8x8_to_i32(const uint8_t *p) {
    __m128i lo = _mm_loadl_epi64((const __m128i *)p);
    return _mm256_cvtepu8_epi32(lo);
}

static inline void avx2_store_i32x8_to_u8(uint8_t *dst, __m256i v) {
    __m128i lo  = _mm256_castsi256_si128(v);
    __m128i hi  = _mm256_extracti128_si256(v, 1);
    __m128i p16 = _mm_packus_epi32(lo, hi);
    __m128i p8  = _mm_packus_epi16(p16, p16);
    _mm_storel_epi64((__m128i *)dst, p8);
}

static inline __m256i avx2_load_u16x8_to_i32(const uint16_t *p) {
    __m128i v16 = _mm_loadu_si128((const __m128i *)p);
    return _mm256_cvtepu16_epi32(v16);
}

static inline void avx2_store_i32x8_to_u16(uint16_t *dst, __m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i pk = _mm_packus_epi32(lo, hi);
    _mm_storeu_si128((__m128i *)dst, pk);
}

/* 8-lane sbpml_p8_rebase_rho (exact 4-step dynamic Polar8 rebase) */
static inline void avx2_p8_rebase_rho(__m256i r, __m256i b, __m256i *out_r, __m256i *out_b) {
    const __m256i v13 = _mm256_set1_epi32(13);
    const __m256i v2  = _mm256_set1_epi32(2);
    const __m256i v4  = _mm256_set1_epi32(4);
    const __m256i v1  = _mm256_set1_epi32(1);
    for (int step = 0; step < 4; ++step) {
        __m256i hi = _mm256_cmpgt_epi32(r, v13);
        __m256i lo = _mm256_andnot_si256(hi, _mm256_cmpgt_epi32(v2, r));
        r = _mm256_sub_epi32(r, _mm256_and_si256(hi, v4));
        b = _mm256_add_epi32(b, _mm256_and_si256(hi, v1));
        r = _mm256_add_epi32(r, _mm256_and_si256(lo, v4));
        b = _mm256_sub_epi32(b, _mm256_and_si256(lo, v1));
    }
    *out_r = r;
    *out_b = b;
}

/* 8-lane sbpml_p16_div_rebased (exact parity with Coq) */
static inline void avx2_p16_div_rebased(__m256i a, __m256i b, __m256i *out_w, __m256i *out_db) {
    const __m256i v0    = _mm256_setzero_si256();
    const __m256i v128  = _mm256_set1_epi32(SBPML_P16_HR);
    const __m256i v255  = _mm256_set1_epi32(255);
    const __m256i vnan  = _mm256_set1_epi32(255 << 8);

    __m256i ra = _mm256_and_si256(_mm256_srli_epi32(a, 8), v255);
    __m256i rb = _mm256_and_si256(_mm256_srli_epi32(b, 8), v255);
    __m256i ta = _mm256_and_si256(a, v255);
    __m256i tb = _mm256_and_si256(b, v255);

    __m256i rr, rdb;
    avx2_p16_rebase_rho(_mm256_add_epi32(_mm256_sub_epi32(ra, rb), v128), &rr, &rdb);
    __m256i rt = _mm256_and_si256(_mm256_sub_epi32(ta, tb), v255);
    __m256i pk = _mm256_or_si256(_mm256_slli_epi32(_mm256_and_si256(rr, v255), 8), rt);

    __m256i ra_z = _mm256_cmpeq_epi32(ra, v0);
    __m256i rb_z = _mm256_cmpeq_epi32(rb, v0);
    __m256i w = _mm256_andnot_si256(ra_z, pk);
    __m256i d = _mm256_andnot_si256(ra_z, rdb);
    w = _mm256_blendv_epi8(w, vnan, rb_z);
    d = _mm256_andnot_si256(rb_z, d);
    *out_w  = w;
    *out_db = d;
}

/* 8-lane sbpml_p16_tanh */
static inline __m256i avx2_p16_tanh(__m256i w) {
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v63  = _mm256_set1_epi32(SBPML_P16_QT - 1);
    const __m256i v128 = _mm256_set1_epi32(SBPML_P16_HR);
    const __m256i v192 = _mm256_set1_epi32(SBPML_P16_QT + SBPML_P16_HT);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);
    __m256i r   = _mm256_and_si256(_mm256_srli_epi32(w, 8), v255);
    __m256i t   = _mm256_and_si256(w, v255);
    __m256i sat = avx2_clamp_i32(_mm256_srai_epi32(r, 2), v0, v63);
    __m256i ro  = _mm256_sub_epi32(v128, _mm256_sub_epi32(v63, sat));
    __m256i neg = _mm256_and_si256(_mm256_cmpgt_epi32(t, v63), _mm256_cmpgt_epi32(v192, t));
    __m256i fin = _mm256_or_si256(_mm256_slli_epi32(_mm256_and_si256(ro, v255), 8), _mm256_and_si256(neg, v128));
    __m256i is_sent = _mm256_or_si256(
        _mm256_or_si256(_mm256_cmpeq_epi32(r, v0), _mm256_cmpeq_epi32(r, v1)),
        _mm256_or_si256(_mm256_cmpeq_epi32(r, v254), _mm256_cmpeq_epi32(r, v255)));
    return _mm256_blendv_epi8(fin, w, is_sent);
}

/* 8-lane sbpml_p16_layernorm_center */
static inline __m256i avx2_p16_layernorm_center(__m256i x, __m256i mean) {
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v2   = _mm256_set1_epi32(2);
    const __m256i v128 = _mm256_set1_epi32(SBPML_P16_HR);
    const __m256i v253 = _mm256_set1_epi32(SBPML_P16_RTOP);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);
    __m256i rx = _mm256_and_si256(_mm256_srli_epi32(x, 8), v255);
    __m256i rm = _mm256_and_si256(_mm256_srli_epi32(mean, 8), v255);
    __m256i tx = _mm256_and_si256(x, v255);
    __m256i ro = avx2_clamp_i32(_mm256_add_epi32(_mm256_sub_epi32(rx, rm), v128), v2, v253);
    __m256i fin = _mm256_or_si256(_mm256_slli_epi32(ro, 8), tx);
    __m256i is_sent = _mm256_or_si256(
        _mm256_or_si256(_mm256_cmpeq_epi32(rx, v0), _mm256_cmpeq_epi32(rx, v1)),
        _mm256_or_si256(_mm256_cmpeq_epi32(rx, v254), _mm256_cmpeq_epi32(rx, v255)));
    return _mm256_blendv_epi8(fin, x, is_sent);
}

/* 8-lane sbpml_s8_to_s4_with_off */
static inline __m256i avx2_s8_to_s4_with_off(__m256i w, __m256i vsoff) {
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v8   = _mm256_set1_epi32(SBPML_S4_HALF);
    const __m256i v12  = _mm256_set1_epi32(SBPML_S4_ONE);
    const __m256i v13  = _mm256_set1_epi32(SBPML_S4_TOP);
    const __m256i v14  = _mm256_set1_epi32(14);
    const __m256i v15  = _mm256_set1_epi32(15);
    const __m256i v127 = _mm256_set1_epi32(127);
    const __m256i v192 = _mm256_set1_epi32(SBPML_S8_ONE);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);

    __m256i is_pos = _mm256_cmpgt_epi32(w, v127);
    __m256i disp   = _mm256_sub_epi32(avx2_s8_abs(w), v192);
    __m256i raw    = _mm256_add_epi32(v12, _mm256_srai_epi32(_mm256_sub_epi32(disp, vsoff), 3));
    __m256i m      = avx2_clamp_i32(raw, v8, v13);
    __m256i res    = _mm256_blendv_epi8(_mm256_sub_epi32(v15, m), m, is_pos);
    res = _mm256_blendv_epi8(res, v0,  _mm256_cmpeq_epi32(w, v0));
    res = _mm256_blendv_epi8(res, v1,  _mm256_cmpeq_epi32(w, v1));
    res = _mm256_blendv_epi8(res, v14, _mm256_cmpeq_epi32(w, v254));
    res = _mm256_blendv_epi8(res, v15, _mm256_cmpeq_epi32(w, v255));
    return res;
}

#endif /* __AVX2__ */

/* ========================================================================= */
/* 2. Block & Vector Converters (SBP4 <-> SBP8 <-> Polar16 <-> Polar8)       */
/* ========================================================================= */

void sbp_ml_s4_blk_to_s8_blk(const sbp4_blk32_t *src, sbp8_blk32_t *dst, size_t n_blks) {
    /* Link-verify core sdk/c/sbp.c format descriptor usage */
    (void)sbp_make_format(SBP_8, SBP_BASE_E);
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        uint8_t nibs[32];
        for (size_t i = 0; i < 16; ++i) {
            uint8_t byte = src[b].qs[i];
            nibs[2u * i]      = (uint8_t)(byte & 0x0Fu);
            nibs[2u * i + 1u] = (uint8_t)((byte >> 4) & 0x0Fu);
        }
#if defined(__AVX2__)
        for (size_t i = 0; i < 32; i += 8) {
            __m256i vw = avx2_load_u8x8_to_i32(nibs + i);
            avx2_store_i32x8_to_u8(dst[b].ws + i, avx2_s4_to_s8(vw));
        }
#else
        for (size_t i = 0; i < 32; ++i) {
            dst[b].ws[i] = sbpml_s4_to_s8(nibs[i]);
        }
#endif
        dst[b].beta = sbpml_clamp_beta(sbpml_ashr(sbpml_hdr_s_off(src[b].hdr), 5));
    }
}

void sbp_ml_s8_blk_to_s4_blk(const sbp8_blk32_t *src, sbp4_blk32_t *dst, size_t n_blks) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        int32_t max_disp = 0;
        for (size_t i = 0; i < 32; ++i) {
            uint8_t w = src[b].ws[i];
            if (!sbpml_s8_is_sentinel((int32_t)w)) {
                int32_t d = sbpml_s8_geo_disp((int32_t)w);
                if (d > max_disp) max_disp = d;
            }
        }
        int32_t soff = max_disp - 8;
        if (soff < 0) soff = 0;
        int32_t hdr_off = (soff + sbpml_shl((int32_t)src[b].beta, 5)) & 4095;
        dst[b].hdr = sbpml_hdr_pack(0, hdr_off);
        uint8_t q4[32];
#if defined(__AVX2__)
        const __m256i vsoff = _mm256_set1_epi32(soff);
        for (size_t i = 0; i < 32; i += 8) {
            __m256i vw = avx2_load_u8x8_to_i32(src[b].ws + i);
            avx2_store_i32x8_to_u8(q4 + i, avx2_s8_to_s4_with_off(vw, vsoff));
        }
#else
        for (size_t i = 0; i < 32; ++i) {
            q4[i] = sbpml_s8_to_s4_with_off(src[b].ws[i], soff) & 0x0Fu;
        }
#endif
        for (size_t i = 0; i < 16; ++i) {
            dst[b].qs[i] = (uint8_t)((q4[2u * i] & 0x0Fu) | (uint8_t)((q4[2u * i + 1u] & 0x0Fu) << 4));
        }
    }
}

void sbp_ml_s8_to_p16_n(const uint8_t *src, sbp_polar16_t *dst, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v64  = _mm256_set1_epi32(SBPML_S8_GAP);
    const __m256i v127 = _mm256_set1_epi32(127);
    const __m256i v128 = _mm256_set1_epi32(SBPML_P16_HT);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);
    for (; i + 8 <= n; i += 8) {
        __m256i w      = avx2_load_u8x8_to_i32(src + i);
        __m256i is_pos = _mm256_cmpgt_epi32(w, v127);
        __m256i abs_w  = _mm256_blendv_epi8(avx2_s8_neg(w), w, is_pos);
        __m256i rho    = _mm256_and_si256(_mm256_sub_epi32(abs_w, v64), v255);
        __m256i theta  = _mm256_andnot_si256(is_pos, v128);
        __m256i fin    = _mm256_or_si256(_mm256_slli_epi32(rho, 8), theta);
        __m256i is_sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(w, v0), _mm256_cmpeq_epi32(w, v1)),
            _mm256_or_si256(_mm256_cmpeq_epi32(w, v254), _mm256_cmpeq_epi32(w, v255)));
        __m256i out = _mm256_blendv_epi8(fin, _mm256_slli_epi32(w, 8), is_sent);
        avx2_store_i32x8_to_u16(dst + i, out);
    }
#endif
    for (; i < n; ++i) dst[i] = sbpml_s8_to_p16(src[i]);
}

void sbp_ml_p16_to_s8_n(const sbp_polar16_t *src, uint8_t *dst, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v63  = _mm256_set1_epi32(SBPML_P16_QT - 1);
    const __m256i v64  = _mm256_set1_epi32(SBPML_S8_GAP);
    const __m256i v128 = _mm256_set1_epi32(SBPML_S8_HALF);
    const __m256i v192 = _mm256_set1_epi32(SBPML_P16_QT + SBPML_P16_HT);
    const __m256i v253 = _mm256_set1_epi32(SBPML_S8_TOP);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);
    for (; i + 8 <= n; i += 8) {
        __m256i w = avx2_load_u16x8_to_i32(src + i);
        __m256i r = _mm256_and_si256(_mm256_srli_epi32(w, 8), v255);
        __m256i t = _mm256_and_si256(w, v255);
        __m256i pos_w  = avx2_clamp_i32(_mm256_add_epi32(r, v64), v128, v253);
        __m256i is_neg = _mm256_and_si256(_mm256_cmpgt_epi32(t, v63), _mm256_cmpgt_epi32(v192, t));
        __m256i fin    = _mm256_blendv_epi8(pos_w, avx2_s8_neg(pos_w), is_neg);
        __m256i is_sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v0), _mm256_cmpeq_epi32(r, v1)),
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v254), _mm256_cmpeq_epi32(r, v255)));
        __m256i out = _mm256_blendv_epi8(fin, r, is_sent);
        avx2_store_i32x8_to_u8(dst + i, out);
    }
#endif
    for (; i < n; ++i) dst[i] = sbpml_p16_to_s8(src[i]);
}

void sbp_ml_p16_to_p8_blk(const sbp_polar16_t *src, polar8_blk32_t *dst, size_t n_blks) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        const sbp_polar16_t *in = src + b * 32u;
        int32_t sum_b = 0, cnt = 0;
        sbpml_p8_rcyl_t tmp[32];
        for (size_t i = 0; i < 32; ++i) {
            tmp[i] = sbpml_p16_to_p8_rcyl(in[i], 0);
            if (!sbpml_p16_is_sentinel(in[i])) { sum_b += tmp[i].beta; cnt++; }
        }
        int32_t blk_b = (cnt > 0) ? sbpml_ashr(sum_b, 5) : 0;
        dst[b].beta = sbpml_clamp_beta(blk_b);
        for (size_t i = 0; i < 32; ++i) {
            if (sbpml_p16_is_sentinel(in[i])) {
                dst[b].ks[i] = sbpml_p8_pack(tmp[i].rho, 0);
            } else {
                int32_t r4 = sbpml_clamp(tmp[i].rho + sbpml_shl(tmp[i].beta - blk_b, 2), 2, SBPML_P8_RTOP);
                dst[b].ks[i] = sbpml_p8_pack(r4, tmp[i].theta);
            }
        }
    }
}

void sbp_ml_p8_blk_to_p16(const polar8_blk32_t *src, sbp_polar16_t *dst, size_t n_blks) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        sbp_polar16_t *out = dst + b * 32u;
        int32_t beta = (int32_t)src[b].beta;
#if defined(__AVX2__)
        const __m256i v0    = _mm256_setzero_si256();
        const __m256i v1    = _mm256_set1_epi32(1);
        const __m256i v8    = _mm256_set1_epi32(SBPML_P8_HR);
        const __m256i v14   = _mm256_set1_epi32(14);
        const __m256i v15   = _mm256_set1_epi32(15);
        const __m256i v128  = _mm256_set1_epi32(SBPML_P16_HR);
        const __m256i v254  = _mm256_set1_epi32(254);
        const __m256i v255  = _mm256_set1_epi32(255);
        const __m256i vb6   = _mm256_set1_epi32(sbpml_shl(beta, 6));
        for (size_t i = 0; i < 32; i += 8) {
            __m256i w = avx2_load_u8x8_to_i32(src[b].ks + i);
            __m256i r = _mm256_and_si256(_mm256_srli_epi32(w, 4), v15);
            __m256i t = _mm256_and_si256(w, v15);
            __m256i r8_raw = _mm256_add_epi32(_mm256_add_epi32(v128, _mm256_slli_epi32(_mm256_sub_epi32(r, v8), 4)), vb6);
            __m256i r8, rdb;
            avx2_p16_rebase_rho(r8_raw, &r8, &rdb);
            __m256i fin = _mm256_or_si256(_mm256_slli_epi32(_mm256_and_si256(r8, v255), 8), _mm256_slli_epi32(t, 4));
            fin = _mm256_blendv_epi8(fin, v0,                     _mm256_cmpeq_epi32(r, v0));
            fin = _mm256_blendv_epi8(fin, _mm256_slli_epi32(v1,8), _mm256_cmpeq_epi32(r, v1));
            fin = _mm256_blendv_epi8(fin, _mm256_slli_epi32(v254,8), _mm256_cmpeq_epi32(r, v14));
            fin = _mm256_blendv_epi8(fin, _mm256_slli_epi32(v255,8), _mm256_cmpeq_epi32(r, v15));
            avx2_store_i32x8_to_u16(out + i, fin);
        }
#else
        for (size_t i = 0; i < 32; ++i) {
            uint8_t k = src[b].ks[i];
            sbpml_p8_rcyl_t q = { sbpml_p8_rho(k), sbpml_p8_theta(k), beta };
            out[i] = sbpml_p8_rcyl_to_p16(q);
        }
#endif
    }
}

/* Pure-integer IEEE-754 bit-pattern ingest (ZERO float/double types) */
static inline sbpml_rebased_t f32bits_to_s8_elem(uint32_t bits) {
    uint32_t sign = (bits >> 31) & 1u;
    uint32_t ex   = (bits >> 23) & 0xFFu;
    uint32_t frac = bits & 0x7FFFFFu;
    if (ex == 0u) { sbpml_rebased_t z = { 0, 0 }; return z; }
    if (ex == 255u) {
        sbpml_rebased_t s = { (frac != 0u) ? 255 : (sign ? 1 : 254), 0 };
        return s;
    }
    int32_t raw = SBPML_S8_ONE + sbpml_shl((int32_t)ex - 127, 5) + (int32_t)(frac >> 18);
    sbpml_rebased_t rb = sbpml_s8_rebase_geo(raw, 0);
    int32_t m = sbpml_clamp(rb.w, SBPML_S8_HALF, SBPML_S8_TOP);
    sbpml_rebased_t out = { sign ? sbpml_s8_neg(m) : m, rb.db };
    return out;
}

void sbp_ml_f32bits_to_sbp8_blk(const uint32_t *bits, sbp8_blk32_t *dst, size_t n_blks) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        sbpml_rebased_t tmp[32];
        int32_t max_b = -127, any = 0;
        for (size_t i = 0; i < 32; ++i) {
            tmp[i] = f32bits_to_s8_elem(bits[b * 32u + i]);
            if (!sbpml_s8_is_sentinel(tmp[i].w)) {
                if (!any || tmp[i].db > max_b) { max_b = tmp[i].db; any = 1; }
            }
        }
        if (!any) max_b = 0;
        dst[b].beta = sbpml_clamp_beta(max_b);
        for (size_t i = 0; i < 32; ++i) {
            dst[b].ws[i] = sbpml_align_s8_to_beta((uint8_t)tmp[i].w, tmp[i].db, (int32_t)dst[b].beta);
        }
    }
}

void sbp_ml_f32bits_to_sbp4_blk(const uint32_t *bits, sbp4_blk32_t *dst, size_t n_blks) {
    sbp8_blk32_t *tmp = (sbp8_blk32_t *)malloc(n_blks * sizeof(sbp8_blk32_t));
    if (!tmp) return;
    sbp_ml_f32bits_to_sbp8_blk(bits, tmp, n_blks);
    sbp_ml_s8_blk_to_s4_blk(tmp, dst, n_blks);
    free(tmp);
}

void sbp_ml_bf16bits_to_sbp8_blk(const uint16_t *bits, sbp8_blk32_t *dst, size_t n_blks) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        uint32_t u32[32];
        for (size_t i = 0; i < 32; ++i) u32[i] = ((uint32_t)bits[b * 32u + i]) << 16;
        sbp_ml_f32bits_to_sbp8_blk(u32, dst + b, 1u);
    }
}

void sbp_ml_f16bits_to_sbp8_blk(const uint16_t *bits, sbp8_blk32_t *dst, size_t n_blks) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        uint32_t u32[32];
        for (size_t i = 0; i < 32; ++i) {
            uint32_t h    = (uint32_t)bits[b * 32u + i];
            uint32_t sign = (h >> 15) & 1u;
            uint32_t ex   = (h >> 10) & 0x1Fu;
            uint32_t frac = h & 0x3FFu;
            if (ex == 0u) u32[i] = (sign << 31);
            else if (ex == 31u) u32[i] = (sign << 31) | (255u << 23) | (frac << 13);
            else u32[i] = (sign << 31) | ((ex + 112u) << 23) | (frac << 13);
        }
        sbp_ml_f32bits_to_sbp8_blk(u32, dst + b, 1u);
    }
}

/* ========================================================================= */
/* 3. Linear Family (SBP4 x SBP8 -> Geometric SBP8 + P00F Halve-and-Square)  */
/* ========================================================================= */

static inline sbpml_rebased_t sbp_ml_dot_s4_s8_blk(const sbp4_blk32_t *wblk,
                                                   const sbp8_blk32_t *xblk,
                                                   int32_t hs_k) {
    int32_t pw[32], pb[32];
    uint8_t nibs[32];
    for (size_t i = 0; i < 16; ++i) {
        uint8_t byte = wblk->qs[i];
        nibs[2u * i]      = (uint8_t)(byte & 0x0Fu);
        nibs[2u * i + 1u] = (uint8_t)((byte >> 4) & 0x0Fu);
    }
#if defined(__AVX2__)
    for (size_t i = 0; i < 32; i += 8) {
        __m256i vw4 = avx2_load_u8x8_to_i32(nibs + i);
        __m256i vw8 = avx2_s4_to_s8(vw4);
        __m256i vx8 = avx2_load_u8x8_to_i32(xblk->ws + i);
        __m256i vpw, vpb;
        avx2_s8_geo_mul_rebased(vw8, vx8, &vpw, &vpb);
        _mm256_storeu_si256((__m256i *)(pw + i), vpw);
        _mm256_storeu_si256((__m256i *)(pb + i), vpb);
    }
#else
    for (size_t i = 0; i < 32; ++i) {
        sbpml_rebased_t p = sbpml_s4_s8_mul_rebased(nibs[i], xblk->ws[i]);
        pw[i] = p.w;
        pb[i] = p.db;
    }
#endif
    sbpml_rebased_t acc = { 0, 0 };
    for (size_t i = 0; i < 32; ++i) {
        acc = sbpml_s8_acc_step(acc.w, acc.db, pw[i], pb[i], hs_k);
    }
    acc.db += (int32_t)xblk->beta + sbpml_ashr(sbpml_hdr_s_off(wblk->hdr), 5);
    return acc;
}

void sbp_ml_gemv(const sbp4_blk32_t *W, const sbp8_blk32_t *x, sbp8_blk32_t *y,
                 size_t M, size_t K_blks, int32_t hs_k) {
    size_t M_blks = (M + 31u) >> 5;
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t ob = 0; ob < M_blks; ++ob) {
        sbpml_rebased_t rows[32];
        int32_t max_b = -127, any = 0;
        for (size_t r = 0; r < 32; ++r) {
            size_t m = (ob << 5) + r;
            if (m >= M) { rows[r].w = 0; rows[r].db = 0; continue; }
            sbpml_rebased_t acc = { 0, 0 };
            const sbp4_blk32_t *wrow = W + m * K_blks;
            for (size_t kb = 0; kb < K_blks; ++kb) {
                sbpml_rebased_t bd = sbp_ml_dot_s4_s8_blk(wrow + kb, x + kb, hs_k);
                acc = sbpml_s8_acc_step(acc.w, acc.db, bd.w, bd.db, hs_k);
            }
            rows[r] = acc;
            if (!sbpml_s8_is_sentinel(acc.w)) {
                if (!any || acc.db > max_b) { max_b = acc.db; any = 1; }
            }
        }
        if (!any) max_b = 0;
        y[ob].beta = sbpml_clamp_beta(max_b);
        for (size_t r = 0; r < 32; ++r) {
            y[ob].ws[r] = sbpml_align_s8_to_beta((uint8_t)rows[r].w, rows[r].db, (int32_t)y[ob].beta);
        }
    }
}

void sbp_ml_gemm(const sbp4_blk32_t *W, const sbp8_blk32_t *X, sbp8_blk32_t *Y,
                 size_t B, size_t M, size_t K_blks, int32_t hs_k) {
    size_t M_blks = (M + 31u) >> 5;
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < B; ++b) {
        sbp_ml_gemv(W, X + b * K_blks, Y + b * M_blks, M, K_blks, hs_k);
    }
}

void sbp_ml_linear_backward(const sbp8_blk32_t *W_master, const sbp8_blk32_t *X,
                            const sbp8_blk32_t *dY, sbp8_blk32_t *dX, sbp8_blk32_t *dW,
                            size_t M, size_t K_blks, int32_t hs_k) {
    /* dW[m, k] = dY[m] * X[k] in geometric SBP8 */
    if (dW) {
#if defined(_OPENMP)
        #pragma omp parallel for schedule(static)
#endif
        for (size_t m = 0; m < M; ++m) {
            uint8_t dym = dY[m >> 5].ws[m & 31u];
            int32_t dyb = (int32_t)dY[m >> 5].beta;
            for (size_t kb = 0; kb < K_blks; ++kb) {
                sbp8_blk32_t *dw_blk = dW + m * K_blks + kb;
                int32_t pw[32], pb[32];
                int32_t max_b = -127, any = 0;
#if defined(__AVX2__)
                __m256i vdy = _mm256_set1_epi32((int32_t)dym);
                for (size_t i = 0; i < 32; i += 8) {
                    __m256i vx = avx2_load_u8x8_to_i32(X[kb].ws + i);
                    __m256i vw, vb;
                    avx2_s8_geo_mul_rebased(vdy, vx, &vw, &vb);
                    _mm256_storeu_si256((__m256i *)(pw + i), vw);
                    _mm256_storeu_si256((__m256i *)(pb + i), vb);
                }
#else
                for (size_t i = 0; i < 32; ++i) {
                    sbpml_rebased_t p = sbpml_s8_geo_mul_rebased(dym, X[kb].ws[i]);
                    pw[i] = p.w; pb[i] = p.db;
                }
#endif
                for (size_t i = 0; i < 32; ++i) {
                    pb[i] += dyb + (int32_t)X[kb].beta;
                    if (!sbpml_s8_is_sentinel(pw[i]) && (!any || pb[i] > max_b)) {
                        max_b = pb[i]; any = 1;
                    }
                }
                if (!any) max_b = 0;
                dw_blk->beta = sbpml_clamp_beta(max_b);
                for (size_t i = 0; i < 32; ++i) {
                    dw_blk->ws[i] = sbpml_align_s8_to_beta((uint8_t)pw[i], pb[i], (int32_t)dw_blk->beta);
                }
            }
        }
    }
    /* dX[k] = sum_m W_master[m, k] * dY[m] in geometric SBP8 */
    if (dX) {
#if defined(_OPENMP)
        #pragma omp parallel for schedule(static)
#endif
        for (size_t kb = 0; kb < K_blks; ++kb) {
            sbpml_rebased_t acc[32];
            for (size_t i = 0; i < 32; ++i) { acc[i].w = 0; acc[i].db = 0; }
            for (size_t m = 0; m < M; ++m) {
                uint8_t dym = dY[m >> 5].ws[m & 31u];
                int32_t dyb = (int32_t)dY[m >> 5].beta;
                const sbp8_blk32_t *wblk = W_master + m * K_blks + kb;
                int32_t pw[32], pb[32];
#if defined(__AVX2__)
                __m256i vdy = _mm256_set1_epi32((int32_t)dym);
                for (size_t i = 0; i < 32; i += 8) {
                    __m256i vw = avx2_load_u8x8_to_i32(wblk->ws + i);
                    __m256i vpw, vpb;
                    avx2_s8_geo_mul_rebased(vw, vdy, &vpw, &vpb);
                    _mm256_storeu_si256((__m256i *)(pw + i), vpw);
                    _mm256_storeu_si256((__m256i *)(pb + i), vpb);
                }
#else
                for (size_t i = 0; i < 32; ++i) {
                    sbpml_rebased_t p = sbpml_s8_geo_mul_rebased(wblk->ws[i], dym);
                    pw[i] = p.w; pb[i] = p.db;
                }
#endif
                for (size_t i = 0; i < 32; ++i) {
                    acc[i] = sbpml_s8_acc_step(acc[i].w, acc[i].db, pw[i], pb[i] + dyb + (int32_t)wblk->beta, hs_k);
                }
            }
            int32_t max_b = -127, any = 0;
            for (size_t i = 0; i < 32; ++i) {
                if (!sbpml_s8_is_sentinel(acc[i].w) && (!any || acc[i].db > max_b)) {
                    max_b = acc[i].db; any = 1;
                }
            }
            if (!any) max_b = 0;
            dX[kb].beta = sbpml_clamp_beta(max_b);
            for (size_t i = 0; i < 32; ++i) {
                dX[kb].ws[i] = sbpml_align_s8_to_beta((uint8_t)acc[i].w, acc[i].db, (int32_t)dX[kb].beta);
            }
        }
    }
}

void sbp_ml_vec_add_s8(const sbp8_blk32_t *a, const sbp8_blk32_t *b, sbp8_blk32_t *out,
                       size_t n_blks, int32_t hs_k) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t blk = 0; blk < n_blks; ++blk) {
        int32_t tgt_b = ((int32_t)a[blk].beta >= (int32_t)b[blk].beta)
                        ? (int32_t)a[blk].beta : (int32_t)b[blk].beta;
        uint8_t al_a[32], al_b[32];
        for (size_t i = 0; i < 32; ++i) {
            al_a[i] = sbpml_align_s8_to_beta(a[blk].ws[i], (int32_t)a[blk].beta, tgt_b);
            al_b[i] = sbpml_align_s8_to_beta(b[blk].ws[i], (int32_t)b[blk].beta, tgt_b);
        }
        int32_t sw[32], sb[32];
        int32_t max_b = tgt_b;
#if defined(__AVX2__)
        for (size_t i = 0; i < 32; i += 8) {
            __m256i va = avx2_load_u8x8_to_i32(al_a + i);
            __m256i vb = avx2_load_u8x8_to_i32(al_b + i);
            __m256i vw, vdb;
            avx2_s8_sadd_hs(va, vb, hs_k, &vw, &vdb);
            _mm256_storeu_si256((__m256i *)(sw + i), vw);
            _mm256_storeu_si256((__m256i *)(sb + i), vdb);
        }
#else
        for (size_t i = 0; i < 32; ++i) {
            sbpml_rebased_t s = sbpml_s8_sadd_hs(al_a[i], al_b[i], hs_k);
            sw[i] = s.w; sb[i] = s.db;
        }
#endif
        for (size_t i = 0; i < 32; ++i) {
            if (!sbpml_s8_is_sentinel(sw[i]) && tgt_b + sb[i] > max_b) max_b = tgt_b + sb[i];
        }
        out[blk].beta = sbpml_clamp_beta(max_b);
        for (size_t i = 0; i < 32; ++i) {
            out[blk].ws[i] = sbpml_align_s8_to_beta((uint8_t)sw[i], tgt_b + sb[i], (int32_t)out[blk].beta);
        }
    }
}

/* ========================================================================= */
/* 4. Non-Linear Family (ALL Strictly in Polar16: AVX2 + OpenMP)             */
/* ========================================================================= */

void sbp_ml_rope_p16(sbp_polar16_t *x, const int32_t *dtheta, size_t n_heads, size_t head_dim) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t h = 0; h < n_heads; ++h) {
        sbp_polar16_t *xh = x + h * head_dim;
        size_t i = 0;
#if defined(__AVX2__)
        const __m256i v255 = _mm256_set1_epi32(255);
        const __m256i vhi  = _mm256_set1_epi32(0xFF00);
        for (; i + 8 <= head_dim; i += 8) {
            __m256i vw  = avx2_load_u16x8_to_i32(xh + i);
            __m256i vdt = _mm256_loadu_si256((const __m256i *)(dtheta + i));
            __m256i nt  = _mm256_and_si256(_mm256_add_epi32(_mm256_and_si256(vw, v255), vdt), v255);
            __m256i out = _mm256_or_si256(_mm256_and_si256(vw, vhi), nt);
            avx2_store_i32x8_to_u16(xh + i, out);
        }
#endif
        for (; i < head_dim; ++i) xh[i] = sbpml_p16_turn(xh[i], dtheta[i]);
    }
}

void sbp_ml_softmax_p16(const sbp_polar16_t *in, sbp_polar16_t *out,
                        size_t rows, size_t cols, int32_t hs_k) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t r = 0; r < rows; ++r) {
        const sbp_polar16_t *xr = in + r * cols;
        sbp_polar16_t *yr = out + r * cols;
        int32_t max_rho = 2;
        for (size_t c = 0; c < cols; ++c) {
            int32_t rho = sbpml_p16_rho(xr[c]);
            if (!sbpml_p16_is_sentinel(xr[c]) && rho > max_rho) max_rho = rho;
        }
        uint16_t xmax = sbpml_p16_pack(max_rho, 0);
        size_t c = 0;
#if defined(__AVX2__)
        const __m256i v0    = _mm256_setzero_si256();
        const __m256i v1    = _mm256_set1_epi32(1);
        const __m256i v2    = _mm256_set1_epi32(2);
        const __m256i v128  = _mm256_set1_epi32(SBPML_P16_HR);
        const __m256i v254  = _mm256_set1_epi32(254);
        const __m256i v255  = _mm256_set1_epi32(255);
        const __m256i vmx   = _mm256_set1_epi32(max_rho);
        for (; c + 8 <= cols; c += 8) {
            __m256i vw = avx2_load_u16x8_to_i32(xr + c);
            __m256i vr = _mm256_and_si256(_mm256_srli_epi32(vw, 8), v255);
            __m256i sh = avx2_clamp_i32(_mm256_add_epi32(_mm256_sub_epi32(vr, vmx), v128), v2, v128);
            __m256i is_sent = _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpeq_epi32(vr, v0), _mm256_cmpeq_epi32(vr, v1)),
                _mm256_or_si256(_mm256_cmpeq_epi32(vr, v254), _mm256_cmpeq_epi32(vr, v255)));
            __m256i res = _mm256_blendv_epi8(_mm256_slli_epi32(sh, 8), vw, is_sent);
            avx2_store_i32x8_to_u16(yr + c, res);
        }
#endif
        for (; c < cols; ++c) yr[c] = sbpml_p16_softmax_shift(xr[c], xmax);

        uint16_t sum_w = 0u;
        for (size_t j = 0; j < cols; ++j) {
            if (!sbpml_p16_is_sentinel(yr[j])) {
                sbpml_rebased_t s = sbpml_p16_softmax_accum_hs(sum_w, yr[j], hs_k);
                sum_w = (uint16_t)s.w;
            }
        }
        if (sbpml_p16_rho(sum_w) == 0) sum_w = sbpml_p16_pack(SBPML_P16_HR, 0);
        size_t j = 0;
#if defined(__AVX2__)
        const __m256i vsum = _mm256_set1_epi32((int32_t)sum_w);
        for (; j + 8 <= cols; j += 8) {
            __m256i vw = avx2_load_u16x8_to_i32(yr + j);
            __m256i vr = _mm256_and_si256(_mm256_srli_epi32(vw, 8), v255);
            __m256i is_sent = _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpeq_epi32(vr, v0), _mm256_cmpeq_epi32(vr, v1)),
                _mm256_or_si256(_mm256_cmpeq_epi32(vr, v254), _mm256_cmpeq_epi32(vr, v255)));
            __m256i dw, ddb;
            avx2_p16_div_rebased(vw, vsum, &dw, &ddb);
            avx2_store_i32x8_to_u16(yr + j, _mm256_blendv_epi8(dw, vw, is_sent));
        }
#endif
        for (; j < cols; ++j) {
            if (!sbpml_p16_is_sentinel(yr[j])) {
                yr[j] = (uint16_t)sbpml_p16_softmax_norm(yr[j], sum_w).w;
            }
        }
    }
}

void sbp_ml_rmsnorm_s8(const sbp8_blk32_t *x, const sbp_polar16_t *gamma, sbp8_blk32_t *out,
                       size_t rows, size_t n_blks, int32_t hs_k) {
    size_t dim = n_blks * 32u;
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t r = 0; r < rows; ++r) {
        const sbp8_blk32_t *xr = x + r * n_blks;
        sbp8_blk32_t *yr = out + r * n_blks;
        sbp_polar16_t pbuf[32];
        uint16_t sum_sq = 0u;
        for (size_t b = 0; b < n_blks; ++b) {
            sbp_ml_s8_to_p16_n(xr[b].ws, pbuf, 32u);
            for (size_t i = 0; i < 32; ++i) {
                if (!sbpml_p16_is_sentinel(pbuf[i])) {
                    uint16_t sq = (uint16_t)sbpml_p16_rad_sq(pbuf[i]).w;
                    sum_sq = (uint16_t)sbpml_p16_softmax_accum_hs(sum_sq, sq, hs_k).w;
                }
            }
        }
        /* Divide radial sum by dim via log-shift (bit-length of dim) */
        int32_t log_d = 0;
        for (size_t t = dim; t > 1u; t >>= 1) log_d++;
        int32_t mean_r = sbpml_clamp(sbpml_p16_rho(sum_sq) - sbpml_shl(log_d, 2), 2, SBPML_P16_RTOP);
        uint16_t inv_rms = sbpml_p16_rmsnorm_inv_rms(sbpml_p16_pack(mean_r, 0));

        for (size_t b = 0; b < n_blks; ++b) {
            sbp_ml_s8_to_p16_n(xr[b].ws, pbuf, 32u);
            int32_t db_acc = 0;
#if defined(__AVX2__)
            const __m256i vinv = _mm256_set1_epi32((int32_t)inv_rms);
            const __m256i vone = _mm256_set1_epi32((int32_t)sbpml_p16_pack(SBPML_P16_HR, 0));
            for (size_t i = 0; i < 32; i += 8) {
                __m256i vx = avx2_load_u16x8_to_i32(pbuf + i);
                __m256i vg = gamma ? avx2_load_u16x8_to_i32(gamma + b * 32u + i) : vone;
                __m256i vt, vdb1, vy, vdb2;
                avx2_p16_mul_rebased(vx, vinv, &vt, &vdb1);
                avx2_p16_mul_rebased(vt, vg, &vy, &vdb2);
                avx2_store_i32x8_to_u16(pbuf + i, vy);
                int32_t dtmp[8];
                _mm256_storeu_si256((__m256i *)dtmp, _mm256_add_epi32(vdb1, vdb2));
                for (int lane = 0; lane < 8; ++lane) db_acc += dtmp[lane];
            }
#else
            for (size_t i = 0; i < 32; ++i) {
                uint16_t g = gamma ? gamma[b * 32u + i] : sbpml_p16_pack(SBPML_P16_HR, 0);
                sbpml_rebased_t sc = sbpml_p16_rmsnorm_scale(pbuf[i], inv_rms, g);
                pbuf[i] = (uint16_t)sc.w;
                db_acc += sc.db;
            }
#endif
            sbp_ml_p16_to_s8_n(pbuf, yr[b].ws, 32u);
            yr[b].beta = sbpml_clamp_beta((int32_t)xr[b].beta + sbpml_ashr(db_acc, 5));
        }
    }
}

void sbp_ml_layernorm_s8(const sbp8_blk32_t *x, const sbp_polar16_t *gamma,
                         const sbp_polar16_t *beta_bias, sbp8_blk32_t *out,
                         size_t rows, size_t n_blks, int32_t hs_k) {
    size_t dim = n_blks * 32u;
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t r = 0; r < rows; ++r) {
        const sbp8_blk32_t *xr = x + r * n_blks;
        sbp8_blk32_t *yr = out + r * n_blks;
        sbp_polar16_t pbuf[32];
        int32_t sum_rho = 0, cnt = 0;
        for (size_t b = 0; b < n_blks; ++b) {
            sbp_ml_s8_to_p16_n(xr[b].ws, pbuf, 32u);
            for (size_t i = 0; i < 32; ++i) {
                if (!sbpml_p16_is_sentinel(pbuf[i])) { sum_rho += sbpml_p16_rho(pbuf[i]); cnt++; }
            }
        }
        int32_t log_d = 0;
        for (size_t t = dim; t > 1u; t >>= 1) log_d++;
        int32_t mean_r = (cnt > 0) ? sbpml_clamp(sbpml_ashr(sum_rho, log_d), 2, SBPML_P16_RTOP) : SBPML_P16_HR;
        uint16_t mean_p = sbpml_p16_pack(mean_r, 0);

        uint16_t sum_sq = 0u;
        for (size_t b = 0; b < n_blks; ++b) {
            sbp_ml_s8_to_p16_n(xr[b].ws, pbuf, 32u);
            for (size_t i = 0; i < 32; ++i) {
                uint16_t c = sbpml_p16_layernorm_center(pbuf[i], mean_p);
                if (!sbpml_p16_is_sentinel(c)) {
                    uint16_t sq = (uint16_t)sbpml_p16_rad_sq(c).w;
                    sum_sq = (uint16_t)sbpml_p16_softmax_accum_hs(sum_sq, sq, hs_k).w;
                }
            }
        }
        int32_t var_r = sbpml_clamp(sbpml_p16_rho(sum_sq) - sbpml_shl(log_d, 2), 2, SBPML_P16_RTOP);
        uint16_t inv_std = sbpml_p16_rmsnorm_inv_rms(sbpml_p16_pack(var_r, 0));

        for (size_t b = 0; b < n_blks; ++b) {
            sbp_ml_s8_to_p16_n(xr[b].ws, pbuf, 32u);
            for (size_t i = 0; i < 32; ++i) {
                uint16_t c = sbpml_p16_layernorm_center(pbuf[i], mean_p);
                uint16_t g = gamma ? gamma[b * 32u + i] : sbpml_p16_pack(SBPML_P16_HR, 0);
                uint16_t y = (uint16_t)sbpml_p16_rmsnorm_scale(c, inv_std, g).w;
                if (beta_bias) {
                    uint8_t ys = sbpml_p16_to_s8(y);
                    uint8_t bs = sbpml_p16_to_s8(beta_bias[b * 32u + i]);
                    yr[b].ws[i] = (uint8_t)sbpml_s8_sadd_hs(ys, bs, hs_k).w;
                } else {
                    yr[b].ws[i] = sbpml_p16_to_s8(y);
                }
            }
            yr[b].beta = xr[b].beta;
        }
    }
}

void sbp_ml_tanh_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    for (; i + 8 <= n; i += 8) {
        avx2_store_i32x8_to_u16(out + i, avx2_p16_tanh(avx2_load_u16x8_to_i32(in + i)));
    }
#endif
    for (; i < n; ++i) out[i] = sbpml_p16_tanh(in[i]);
}

void sbp_ml_softcap_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n, int32_t cap_rho) {
    int32_t cap = sbpml_clamp(cap_rho, 66, SBPML_P16_RTOP);
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v63  = _mm256_set1_epi32(SBPML_P16_QT - 1);
    const __m256i v128 = _mm256_set1_epi32(SBPML_P16_HT);
    const __m256i v192 = _mm256_set1_epi32(SBPML_P16_QT + SBPML_P16_HT);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);
    const __m256i vcap = _mm256_set1_epi32(cap);
    for (; i + 8 <= n; i += 8) {
        __m256i w   = avx2_load_u16x8_to_i32(in + i);
        __m256i r   = _mm256_and_si256(_mm256_srli_epi32(w, 8), v255);
        __m256i t   = _mm256_and_si256(w, v255);
        __m256i sat = avx2_clamp_i32(_mm256_srai_epi32(r, 2), v0, v63);
        __m256i ro  = _mm256_sub_epi32(vcap, _mm256_sub_epi32(v63, sat));
        __m256i neg = _mm256_and_si256(_mm256_cmpgt_epi32(t, v63), _mm256_cmpgt_epi32(v192, t));
        __m256i fin = _mm256_or_si256(_mm256_slli_epi32(_mm256_and_si256(ro, v255), 8), _mm256_and_si256(neg, v128));
        __m256i is_sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v0), _mm256_cmpeq_epi32(r, v1)),
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v254), _mm256_cmpeq_epi32(r, v255)));
        avx2_store_i32x8_to_u16(out + i, _mm256_blendv_epi8(fin, w, is_sent));
    }
#endif
    for (; i < n; ++i) out[i] = sbpml_p16_softcap(in[i], cap);
}

void sbp_ml_sigmoid_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    for (; i + 8 <= n; i += 8) {
        avx2_store_i32x8_to_u16(out + i, avx2_p16_sigmoid(avx2_load_u16x8_to_i32(in + i)));
    }
#endif
    for (; i < n; ++i) out[i] = sbpml_p16_sigmoid(in[i]);
}

void sbp_ml_silu_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    for (; i + 8 <= n; i += 8) {
        __m256i w = avx2_load_u16x8_to_i32(in + i);
        __m256i y, db;
        avx2_p16_mul_rebased(w, avx2_p16_sigmoid(w), &y, &db);
        avx2_store_i32x8_to_u16(out + i, y);
    }
#endif
    for (; i < n; ++i) out[i] = (uint16_t)sbpml_p16_silu(in[i]).w;
}

void sbp_ml_swiglu_p16(const sbp_polar16_t *gate, const sbp_polar16_t *up,
                       sbp_polar16_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    for (; i + 8 <= n; i += 8) {
        __m256i g = avx2_load_u16x8_to_i32(gate + i);
        __m256i u = avx2_load_u16x8_to_i32(up + i);
        __m256i sg, db1, y, db2;
        avx2_p16_mul_rebased(g, avx2_p16_sigmoid(g), &sg, &db1);
        avx2_p16_mul_rebased(sg, u, &y, &db2);
        avx2_store_i32x8_to_u16(out + i, y);
    }
#endif
    for (; i < n; ++i) out[i] = (uint16_t)sbpml_p16_swiglu(gate[i], up[i]).w;
}

void sbp_ml_gelu_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v2   = _mm256_set1_epi32(2);
    const __m256i v16  = _mm256_set1_epi32(16);
    const __m256i v253 = _mm256_set1_epi32(SBPML_P16_RTOP);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);
    for (; i + 8 <= n; i += 8) {
        __m256i w = avx2_load_u16x8_to_i32(in + i);
        __m256i r = _mm256_and_si256(_mm256_srli_epi32(w, 8), v255);
        __m256i t = _mm256_and_si256(w, v255);
        __m256i rs = avx2_clamp_i32(_mm256_add_epi32(r, v16), v2, v253);
        __m256i is_sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v0), _mm256_cmpeq_epi32(r, v1)),
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v254), _mm256_cmpeq_epi32(r, v255)));
        __m256i ws = _mm256_blendv_epi8(_mm256_or_si256(_mm256_slli_epi32(rs, 8), t), w, is_sent);
        __m256i y, db;
        avx2_p16_mul_rebased(w, avx2_p16_sigmoid(ws), &y, &db);
        avx2_store_i32x8_to_u16(out + i, y);
    }
#endif
    for (; i < n; ++i) out[i] = (uint16_t)sbpml_p16_gelu(in[i]).w;
}

void sbp_ml_geglu_p16(const sbp_polar16_t *gate, const sbp_polar16_t *up,
                      sbp_polar16_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v2   = _mm256_set1_epi32(2);
    const __m256i v16  = _mm256_set1_epi32(16);
    const __m256i v253 = _mm256_set1_epi32(SBPML_P16_RTOP);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);
    for (; i + 8 <= n; i += 8) {
        __m256i g = avx2_load_u16x8_to_i32(gate + i);
        __m256i u = avx2_load_u16x8_to_i32(up + i);
        __m256i r = _mm256_and_si256(_mm256_srli_epi32(g, 8), v255);
        __m256i t = _mm256_and_si256(g, v255);
        __m256i rs = avx2_clamp_i32(_mm256_add_epi32(r, v16), v2, v253);
        __m256i is_sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v0), _mm256_cmpeq_epi32(r, v1)),
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v254), _mm256_cmpeq_epi32(r, v255)));
        __m256i gs = _mm256_blendv_epi8(_mm256_or_si256(_mm256_slli_epi32(rs, 8), t), g, is_sent);
        __m256i gg, db1, y, db2;
        avx2_p16_mul_rebased(g, avx2_p16_sigmoid(gs), &gg, &db1);
        avx2_p16_mul_rebased(gg, u, &y, &db2);
        avx2_store_i32x8_to_u16(out + i, y);
    }
#endif
    for (; i < n; ++i) out[i] = (uint16_t)sbpml_p16_geglu(gate[i], up[i]).w;
}

void sbp_ml_relu_p16(const sbp_polar16_t *in, sbp_polar16_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v0   = _mm256_setzero_si256();
    const __m256i v1   = _mm256_set1_epi32(1);
    const __m256i v63  = _mm256_set1_epi32(SBPML_P16_QT - 1);
    const __m256i v192 = _mm256_set1_epi32(SBPML_P16_QT + SBPML_P16_HT);
    const __m256i v254 = _mm256_set1_epi32(254);
    const __m256i v255 = _mm256_set1_epi32(255);
    for (; i + 8 <= n; i += 8) {
        __m256i w   = avx2_load_u16x8_to_i32(in + i);
        __m256i r   = _mm256_and_si256(_mm256_srli_epi32(w, 8), v255);
        __m256i t   = _mm256_and_si256(w, v255);
        __m256i neg = _mm256_and_si256(_mm256_cmpgt_epi32(t, v63), _mm256_cmpgt_epi32(v192, t));
        __m256i fin = _mm256_andnot_si256(neg, w);
        __m256i is_sent  = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v0), _mm256_cmpeq_epi32(r, v1)),
            _mm256_or_si256(_mm256_cmpeq_epi32(r, v254), _mm256_cmpeq_epi32(r, v255)));
        __m256i sent_out = _mm256_andnot_si256(_mm256_cmpeq_epi32(r, v1), w);
        avx2_store_i32x8_to_u16(out + i, _mm256_blendv_epi8(fin, sent_out, is_sent));
    }
#endif
    for (; i < n; ++i) out[i] = sbpml_p16_relu(in[i]);
}

void sbp_ml_act_backward_p16(const sbp_polar16_t *x, const sbp_polar16_t *dy,
                             sbp_polar16_t *dx, size_t n, int32_t act_kind) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v2   = _mm256_set1_epi32(2);
    const __m256i v63  = _mm256_set1_epi32(SBPML_P16_QT - 1);
    const __m256i v64  = _mm256_set1_epi32(64);
    const __m256i v128 = _mm256_set1_epi32(SBPML_P16_HR);
    const __m256i v192 = _mm256_set1_epi32(SBPML_P16_QT + SBPML_P16_HT);
    const __m256i v255 = _mm256_set1_epi32(255);
    for (; i + 8 <= n; i += 8) {
        __m256i vx  = avx2_load_u16x8_to_i32(x + i);
        __m256i vdy = avx2_load_u16x8_to_i32(dy + i);
        __m256i out;
        if (act_kind == SBP_ML_ACT_RELU) {
            __m256i t   = _mm256_and_si256(vx, v255);
            __m256i neg = _mm256_and_si256(_mm256_cmpgt_epi32(t, v63), _mm256_cmpgt_epi32(v192, t));
            out = _mm256_andnot_si256(neg, vdy);
        } else if (act_kind == SBP_ML_ACT_TANH) {
            __m256i th = avx2_p16_tanh(vx);
            __m256i rt = _mm256_and_si256(_mm256_srli_epi32(th, 8), v255);
            __m256i rs = avx2_clamp_i32(_mm256_sub_epi32(v128, _mm256_srai_epi32(_mm256_sub_epi32(rt, v64), 1)), v2, v128);
            __m256i db;
            avx2_p16_mul_rebased(vdy, _mm256_slli_epi32(rs, 8), &out, &db);
        } else {
            __m256i sg = avx2_p16_sigmoid(vx);
            __m256i db;
            avx2_p16_mul_rebased(vdy, sg, &out, &db);
        }
        avx2_store_i32x8_to_u16(dx + i, out);
    }
#endif
    for (; i < n; ++i) {
        uint16_t xi = x[i], dyi = dy[i];
        if (act_kind == SBP_ML_ACT_RELU) {
            dx[i] = sbpml_p16_is_neg_half(sbpml_p16_theta(xi)) ? 0u : dyi;
        } else if (act_kind == SBP_ML_ACT_TANH) {
            uint16_t th = sbpml_p16_tanh(xi);
            int32_t r_slope = sbpml_clamp(SBPML_P16_HR - sbpml_ashr(sbpml_p16_rho(th) - 64, 1), 2, SBPML_P16_HR);
            dx[i] = (uint16_t)sbpml_p16_mul_rebased(dyi, sbpml_p16_pack(r_slope, 0)).w;
        } else {
            uint16_t sg = sbpml_p16_sigmoid(xi);
            dx[i] = (uint16_t)sbpml_p16_mul_rebased(dyi, sg).w;
        }
    }
}

/* ========================================================================= */
/* 5. Attention & Dynamic-Scale Polar8 KV Cache Family                       */
/* ========================================================================= */

void sbp_ml_kv_cache_append(const sbp8_blk32_t *k_s8, const sbp8_blk32_t *v_s8,
                            const int32_t *rope_dtheta,
                            polar8_blk32_t *k_cache_pos, polar8_blk32_t *v_cache_pos,
                            size_t n_kv_heads, size_t head_blks) {
    size_t head_dim = head_blks * 32u;
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t h = 0; h < n_kv_heads; ++h) {
        sbp_polar16_t *kp = (sbp_polar16_t *)malloc(head_dim * sizeof(sbp_polar16_t));
        sbp_polar16_t *vp = (sbp_polar16_t *)malloc(head_dim * sizeof(sbp_polar16_t));
        if (!kp || !vp) { free(kp); free(vp); continue; }
        for (size_t b = 0; b < head_blks; ++b) {
            sbp_ml_s8_to_p16_n(k_s8[h * head_blks + b].ws, kp + b * 32u, 32u);
            sbp_ml_s8_to_p16_n(v_s8[h * head_blks + b].ws, vp + b * 32u, 32u);
        }
        if (rope_dtheta) sbp_ml_rope_p16(kp, rope_dtheta, 1u, head_dim);
        sbp_ml_p16_to_p8_blk(kp, k_cache_pos + h * head_blks, head_blks);
        sbp_ml_p16_to_p8_blk(vp, v_cache_pos + h * head_blks, head_blks);
        free(kp);
        free(vp);
    }
}

void sbp_ml_gqa_attn(const sbp8_blk32_t *q_s8, const int32_t *rope_dtheta,
                     const polar8_blk32_t *k_cache, const polar8_blk32_t *v_cache,
                     sbp8_blk32_t *out_s8,
                     size_t n_q_heads, size_t n_kv_heads, size_t head_blks,
                     size_t seq_len, size_t q_pos, int32_t swa_win, int32_t causal,
                     int32_t hs_k) {
    size_t head_dim = head_blks * 32u;
    size_t kv_stride = n_kv_heads * head_blks;
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t qh = 0; qh < n_q_heads; ++qh) {
        size_t kvh = (n_kv_heads > 0u) ? ((qh * n_kv_heads) / n_q_heads) : 0u;
        sbp_polar16_t *qp     = (sbp_polar16_t *)malloc(head_dim * sizeof(sbp_polar16_t));
        sbp_polar16_t *kp     = (sbp_polar16_t *)malloc(head_dim * sizeof(sbp_polar16_t));
        sbp_polar16_t *vp     = (sbp_polar16_t *)malloc(head_dim * sizeof(sbp_polar16_t));
        sbp_polar16_t *scores = (sbp_polar16_t *)malloc(seq_len * sizeof(sbp_polar16_t));
        sbp_polar16_t *probs  = (sbp_polar16_t *)malloc(seq_len * sizeof(sbp_polar16_t));
        sbpml_rebased_t *oacc = (sbpml_rebased_t *)calloc(head_dim, sizeof(sbpml_rebased_t));
        if (!qp || !kp || !vp || !scores || !probs || !oacc) {
            free(qp); free(kp); free(vp); free(scores); free(probs); free(oacc);
            continue;
        }
        for (size_t b = 0; b < head_blks; ++b) {
            sbp_ml_s8_to_p16_n(q_s8[qh * head_blks + b].ws, qp + b * 32u, 32u);
        }
        if (rope_dtheta) sbp_ml_rope_p16(qp, rope_dtheta, 1u, head_dim);

        for (size_t pos = 0; pos < seq_len; ++pos) {
            int allowed = 1;
            if (causal && pos > q_pos) allowed = 0;
            if (swa_win > 0 && ((int32_t)q_pos - swa_win >= (int32_t)pos)) allowed = 0;
            if (!allowed) {
                scores[pos] = sbpml_p16_pack(1, 0); /* -INF sentinel */
                continue;
            }
            sbp_ml_p8_blk_to_p16(k_cache + pos * kv_stride + kvh * head_blks, kp, head_blks);
            uint16_t dot_w = 0u;
#if defined(__AVX2__)
            const __m256i vconj = _mm256_set1_epi32(0x00FF);
            for (size_t d = 0; d < head_dim; d += 8) {
                __m256i vq = avx2_load_u16x8_to_i32(qp + d);
                __m256i vk = _mm256_xor_si256(avx2_load_u16x8_to_i32(kp + d), vconj);
                __m256i vhp, vdb;
                avx2_p16_mul_rebased(vq, vk, &vhp, &vdb);
                int32_t hbuf[8];
                _mm256_storeu_si256((__m256i *)hbuf, vhp);
                for (int lane = 0; lane < 8; ++lane) {
                    uint16_t hw = (uint16_t)hbuf[lane];
                    if (!sbpml_p16_is_sentinel(hw)) {
                        dot_w = (uint16_t)sbpml_p16_softmax_accum_hs(dot_w, hw, hs_k).w;
                    }
                }
            }
#else
            for (size_t d = 0; d < head_dim; ++d) {
                sbpml_rebased_t hp = sbpml_p16_hermitian_prod(qp[d], kp[d]);
                if (!sbpml_p16_is_sentinel((uint16_t)hp.w)) {
                    dot_w = (uint16_t)sbpml_p16_softmax_accum_hs(dot_w, (uint16_t)hp.w, hs_k).w;
                }
            }
#endif
            scores[pos] = dot_w;
        }
        sbp_ml_softmax_p16(scores, probs, 1u, seq_len, hs_k);

        for (size_t pos = 0; pos < seq_len; ++pos) {
            if (sbpml_p16_is_sentinel(probs[pos])) continue;
            sbp_ml_p8_blk_to_p16(v_cache + pos * kv_stride + kvh * head_blks, vp, head_blks);
#if defined(__AVX2__)
            const __m256i vpr  = _mm256_set1_epi32((int32_t)probs[pos]);
            const __m256i v0   = _mm256_setzero_si256();
            const __m256i v1   = _mm256_set1_epi32(1);
            const __m256i v63  = _mm256_set1_epi32(SBPML_P16_QT - 1);
            const __m256i v64  = _mm256_set1_epi32(SBPML_S8_GAP);
            const __m256i v128 = _mm256_set1_epi32(SBPML_S8_HALF);
            const __m256i v192 = _mm256_set1_epi32(SBPML_P16_QT + SBPML_P16_HT);
            const __m256i v253 = _mm256_set1_epi32(SBPML_S8_TOP);
            const __m256i v254 = _mm256_set1_epi32(254);
            const __m256i v255 = _mm256_set1_epi32(255);
            for (size_t d = 0; d < head_dim; d += 8) {
                __m256i vv = avx2_load_u16x8_to_i32(vp + d);
                __m256i vwv, vdb;
                avx2_p16_mul_rebased(vpr, vv, &vwv, &vdb);
                __m256i vr = _mm256_and_si256(_mm256_srli_epi32(vwv, 8), v255);
                __m256i vt = _mm256_and_si256(vwv, v255);
                __m256i pos_w  = avx2_clamp_i32(_mm256_add_epi32(vr, v64), v128, v253);
                __m256i is_neg = _mm256_and_si256(_mm256_cmpgt_epi32(vt, v63), _mm256_cmpgt_epi32(v192, vt));
                __m256i fin    = _mm256_blendv_epi8(pos_w, avx2_s8_neg(pos_w), is_neg);
                __m256i is_sent = _mm256_or_si256(
                    _mm256_or_si256(_mm256_cmpeq_epi32(vr, v0), _mm256_cmpeq_epi32(vr, v1)),
                    _mm256_or_si256(_mm256_cmpeq_epi32(vr, v254), _mm256_cmpeq_epi32(vr, v255)));
                __m256i vs8 = _mm256_blendv_epi8(fin, vr, is_sent);
                int32_t s8tmp[8], dbtmp[8];
                _mm256_storeu_si256((__m256i *)s8tmp, vs8);
                _mm256_storeu_si256((__m256i *)dbtmp, vdb);
                for (int lane = 0; lane < 8; ++lane) {
                    oacc[d + (size_t)lane] = sbpml_s8_acc_step(
                        oacc[d + (size_t)lane].w, oacc[d + (size_t)lane].db,
                        s8tmp[lane], dbtmp[lane], hs_k);
                }
            }
#else
            for (size_t d = 0; d < head_dim; ++d) {
                sbpml_rebased_t wv = sbpml_p16_mul_rebased(probs[pos], vp[d]);
                uint8_t vs8 = sbpml_p16_to_s8((uint16_t)wv.w);
                oacc[d] = sbpml_s8_acc_step(oacc[d].w, oacc[d].db, (int32_t)vs8, wv.db, hs_k);
            }
#endif
        }
        for (size_t b = 0; b < head_blks; ++b) {
            int32_t max_b = -127, any = 0;
            for (size_t i = 0; i < 32; ++i) {
                sbpml_rebased_t a = oacc[b * 32u + i];
                if (!sbpml_s8_is_sentinel(a.w) && (!any || a.db > max_b)) { max_b = a.db; any = 1; }
            }
            if (!any) max_b = 0;
            sbp8_blk32_t *ob = out_s8 + qh * head_blks + b;
            ob->beta = sbpml_clamp_beta(max_b);
            for (size_t i = 0; i < 32; ++i) {
                sbpml_rebased_t a = oacc[b * 32u + i];
                ob->ws[i] = sbpml_align_s8_to_beta((uint8_t)a.w, a.db, (int32_t)ob->beta);
            }
        }
        free(qp); free(kp); free(vp); free(scores); free(probs); free(oacc);
    }
}

/* ========================================================================= */
/* 6. Unified Geometric SBP8 Training & Dynamic SBP8 -> SBP4 Sync            */
/* ========================================================================= */

void sbp_ml_sgd_step(sbp8_blk32_t *W, const sbp8_blk32_t *G, size_t n_blks,
                     int32_t lr_sh, int32_t hs_k) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        int32_t nw[32], ndb[32];
        int32_t base_b = (int32_t)W[b].beta;
        int32_t max_b  = base_b;
#if defined(__AVX2__)
        const __m256i v0 = _mm256_setzero_si256();
        for (size_t i = 0; i < 32; i += 8) {
            __m256i vw    = avx2_load_u8x8_to_i32(W[b].ws + i);
            __m256i vg    = avx2_load_u8x8_to_i32(G[b].ws + i);
            __m256i vstep = avx2_s8_geo_lr_shift(vg, lr_sh);
            __m256i vupd, vdb;
            avx2_s8_sadd_hs(vw, avx2_s8_neg(vstep), hs_k, &vupd, &vdb);
            __m256i is_z  = _mm256_cmpeq_epi32(vstep, v0);
            vupd = _mm256_blendv_epi8(vupd, vw, is_z);
            vdb  = _mm256_andnot_si256(is_z, vdb);
            _mm256_storeu_si256((__m256i *)(nw + i), vupd);
            _mm256_storeu_si256((__m256i *)(ndb + i), vdb);
        }
#else
        for (size_t i = 0; i < 32; ++i) {
            sbpml_rebased_t r = sbpml_s8_sgd_step(W[b].ws[i], G[b].ws[i], lr_sh, hs_k);
            nw[i] = r.w; ndb[i] = r.db;
        }
#endif
        for (size_t i = 0; i < 32; ++i) {
            if (!sbpml_s8_is_sentinel(nw[i]) && base_b + ndb[i] > max_b) max_b = base_b + ndb[i];
        }
        W[b].beta = sbpml_clamp_beta(max_b);
        for (size_t i = 0; i < 32; ++i) {
            W[b].ws[i] = sbpml_align_s8_to_beta((uint8_t)nw[i], base_b + ndb[i], (int32_t)W[b].beta);
        }
    }
}

void sbp_ml_sgd_mom_step(sbp8_blk32_t *W, sbp8_blk32_t *V, const sbp8_blk32_t *G,
                         size_t n_blks, int32_t beta_sh, int32_t lr_sh, int32_t hs_k) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        int32_t nw[32], ndb[32];
        int32_t base_b = (int32_t)W[b].beta;
        int32_t max_b  = base_b;
#if defined(__AVX2__)
        const __m256i v0 = _mm256_setzero_si256();
        for (size_t i = 0; i < 32; i += 8) {
            __m256i vw    = avx2_load_u8x8_to_i32(W[b].ws + i);
            __m256i vv    = avx2_load_u8x8_to_i32(V[b].ws + i);
            __m256i vg    = avx2_load_u8x8_to_i32(G[b].ws + i);
            __m256i vdec  = avx2_s8_geo_lr_shift(vv, beta_sh);
            __m256i vnew, vvdb;
            avx2_s8_sadd_hs(vdec, vg, hs_k, &vnew, &vvdb);
            avx2_store_i32x8_to_u8(V[b].ws + i, vnew);
            __m256i vstep = avx2_s8_geo_lr_shift(vnew, lr_sh);
            __m256i vupd, vdb;
            avx2_s8_sadd_hs(vw, avx2_s8_neg(vstep), hs_k, &vupd, &vdb);
            __m256i is_z  = _mm256_cmpeq_epi32(vstep, v0);
            vupd = _mm256_blendv_epi8(vupd, vw, is_z);
            vdb  = _mm256_andnot_si256(is_z, vdb);
            _mm256_storeu_si256((__m256i *)(nw + i), vupd);
            _mm256_storeu_si256((__m256i *)(ndb + i), vdb);
        }
#else
        for (size_t i = 0; i < 32; ++i) {
            sbpml_mom_out_t r = sbpml_s8_mom_step(W[b].ws[i], V[b].ws[i], G[b].ws[i], beta_sh, lr_sh, hs_k);
            nw[i] = (int32_t)r.w; V[b].ws[i] = r.v; ndb[i] = r.db;
        }
#endif
        for (size_t i = 0; i < 32; ++i) {
            if (!sbpml_s8_is_sentinel(nw[i]) && base_b + ndb[i] > max_b) max_b = base_b + ndb[i];
        }
        W[b].beta = sbpml_clamp_beta(max_b);
        for (size_t i = 0; i < 32; ++i) {
            W[b].ws[i] = sbpml_align_s8_to_beta((uint8_t)nw[i], base_b + ndb[i], (int32_t)W[b].beta);
        }
    }
}

void sbp_ml_adamw_step(sbp8_blk32_t *W, sbp8_blk32_t *M, sbp8_blk32_t *V,
                       const sbp8_blk32_t *G, size_t n_blks,
                       int32_t wd_sh, int32_t lr_sh, int32_t hs_k) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        int32_t nw[32], ndb[32];
        int32_t base_b = (int32_t)W[b].beta;
        int32_t max_b  = base_b;
#if defined(__AVX2__)
        const __m256i v0   = _mm256_setzero_si256();
        const __m256i v1   = _mm256_set1_epi32(1);
        const __m256i v127 = _mm256_set1_epi32(127);
        const __m256i v192 = _mm256_set1_epi32(SBPML_S8_ONE);
        const __m256i v254 = _mm256_set1_epi32(254);
        const __m256i v255 = _mm256_set1_epi32(255);
        for (size_t i = 0; i < 32; i += 8) {
            __m256i vw = avx2_load_u8x8_to_i32(W[b].ws + i);
            __m256i vm = avx2_load_u8x8_to_i32(M[b].ws + i);
            __m256i vv = avx2_load_u8x8_to_i32(V[b].ws + i);
            __m256i vg = avx2_load_u8x8_to_i32(G[b].ws + i);

            __m256i mn, mdb, g2, g2db, vn, vdb;
            avx2_s8_sadd_hs(avx2_s8_geo_lr_shift(vm, 1), vg, hs_k, &mn, &mdb);
            avx2_s8_geo_mul_rebased(vg, vg, &g2, &g2db);
            avx2_s8_sadd_hs(avx2_s8_geo_lr_shift(vv, 1), g2, hs_k, &vn, &vdb);
            avx2_store_i32x8_to_u8(M[b].ws + i, mn);
            avx2_store_i32x8_to_u8(V[b].ws + i, vn);

            __m256i v_sent = _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpeq_epi32(vn, v0), _mm256_cmpeq_epi32(vn, v1)),
                _mm256_or_si256(_mm256_cmpeq_epi32(vn, v254), _mm256_cmpeq_epi32(vn, v255)));
            __m256i denom = _mm256_blendv_epi8(
                _mm256_add_epi32(v192, _mm256_srai_epi32(_mm256_sub_epi32(avx2_s8_abs(vn), v192), 1)),
                v192, v_sent);

            __m256i m_sent = _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpeq_epi32(mn, v0), _mm256_cmpeq_epi32(mn, v1)),
                _mm256_or_si256(_mm256_cmpeq_epi32(mn, v254), _mm256_cmpeq_epi32(mn, v255)));
            __m256i rm, rmdb;
            avx2_s8_rebase_geo(_mm256_add_epi32(_mm256_sub_epi32(avx2_s8_abs(mn), denom), v192), v0, &rm, &rmdb);
            __m256i m_pos = _mm256_cmpgt_epi32(mn, v127);
            __m256i ratio = _mm256_andnot_si256(m_sent, _mm256_blendv_epi8(avx2_s8_neg(rm), rm, m_pos));

            __m256i vwd = avx2_s8_geo_lr_shift(vw, wd_sh);
            __m256i wdec, db1;
            avx2_s8_sadd_hs(vw, avx2_s8_neg(vwd), hs_k, &wdec, &db1);
            __m256i wd_z = _mm256_cmpeq_epi32(vwd, v0);
            wdec = _mm256_blendv_epi8(wdec, vw, wd_z);
            db1  = _mm256_andnot_si256(wd_z, db1);

            __m256i vstep = avx2_s8_geo_lr_shift(ratio, lr_sh);
            __m256i wnew, db2;
            avx2_s8_sadd_hs(wdec, avx2_s8_neg(vstep), hs_k, &wnew, &db2);
            __m256i st_z = _mm256_cmpeq_epi32(vstep, v0);
            wnew = _mm256_blendv_epi8(wnew, wdec, st_z);
            db2  = _mm256_andnot_si256(st_z, db2);

            _mm256_storeu_si256((__m256i *)(nw + i), wnew);
            _mm256_storeu_si256((__m256i *)(ndb + i), _mm256_add_epi32(db1, db2));
        }
#else
        for (size_t i = 0; i < 32; ++i) {
            sbpml_adamw_out_t r = sbpml_s8_adamw_step(W[b].ws[i], M[b].ws[i], V[b].ws[i], G[b].ws[i], wd_sh, lr_sh, hs_k);
            nw[i] = (int32_t)r.w; M[b].ws[i] = r.m; V[b].ws[i] = r.v; ndb[i] = r.db;
        }
#endif
        for (size_t i = 0; i < 32; ++i) {
            if (!sbpml_s8_is_sentinel(nw[i]) && base_b + ndb[i] > max_b) max_b = base_b + ndb[i];
        }
        W[b].beta = sbpml_clamp_beta(max_b);
        for (size_t i = 0; i < 32; ++i) {
            W[b].ws[i] = sbpml_align_s8_to_beta((uint8_t)nw[i], base_b + ndb[i], (int32_t)W[b].beta);
        }
    }
}

void sbp_ml_sync_sbp8_to_sbp4(const sbp8_blk32_t *W_master, sbp4_blk32_t *W_infer, size_t n_blks) {
    sbp_ml_s8_blk_to_s4_blk(W_master, W_infer, n_blks);
}

/* ========================================================================= */
/* 7. Extra Layers (Conv2D, GRU, Polar16 SSM, MoE, PLE)                      */
/* ========================================================================= */

void sbp_ml_conv2d(const sbp4_blk32_t *W, const sbp8_blk32_t *X, sbp8_blk32_t *Y,
                   size_t out_ch, size_t in_ch_blks, size_t H, size_t W_in,
                   size_t kh, size_t kw, int32_t hs_k) {
    if (H < kh || W_in < kw) return;
    size_t oh = H - kh + 1u, ow = W_in - kw + 1u;
    size_t out_blks = (out_ch + 31u) >> 5;
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t pix = 0; pix < oh * ow; ++pix) {
        size_t y = pix / ow, x = pix % ow;
        for (size_t ob = 0; ob < out_blks; ++ob) {
            sbpml_rebased_t rows[32];
            int32_t max_b = -127, any = 0;
            for (size_t r = 0; r < 32; ++r) {
                size_t oc = (ob << 5) + r;
                if (oc >= out_ch) { rows[r].w = 0; rows[r].db = 0; continue; }
                sbpml_rebased_t acc = { 0, 0 };
                for (size_t ky = 0; ky < kh; ++ky) {
                    for (size_t kx = 0; kx < kw; ++kx) {
                        const sbp4_blk32_t *wk = W + ((oc * kh + ky) * kw + kx) * in_ch_blks;
                        const sbp8_blk32_t *xp = X + ((y + ky) * W_in + (x + kx)) * in_ch_blks;
                        for (size_t cb = 0; cb < in_ch_blks; ++cb) {
                            sbpml_rebased_t bd = sbp_ml_dot_s4_s8_blk(wk + cb, xp + cb, hs_k);
                            acc = sbpml_s8_acc_step(acc.w, acc.db, bd.w, bd.db, hs_k);
                        }
                    }
                }
                rows[r] = acc;
                if (!sbpml_s8_is_sentinel(acc.w) && (!any || acc.db > max_b)) { max_b = acc.db; any = 1; }
            }
            if (!any) max_b = 0;
            sbp8_blk32_t *yb = Y + pix * out_blks + ob;
            yb->beta = sbpml_clamp_beta(max_b);
            for (size_t r = 0; r < 32; ++r) {
                yb->ws[r] = sbpml_align_s8_to_beta((uint8_t)rows[r].w, rows[r].db, (int32_t)yb->beta);
            }
        }
    }
}

void sbp_ml_gru_step(const sbp8_blk32_t *h_prev, const sbp8_blk32_t *h_tilde,
                     const sbp_polar16_t *z_gate, sbp8_blk32_t *h_out,
                     size_t n_blks, int32_t hs_k) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        int32_t base_b = (int32_t)h_prev[b].beta;
        int32_t nw[32], ndb[32], max_b = base_b;
#if defined(__AVX2__)
        sbp_polar16_t hp[32], htp[32], gdp[32];
        uint8_t gds[32];
        sbp_ml_s8_to_p16_n(h_prev[b].ws, hp, 32u);
        sbp_ml_s8_to_p16_n(h_tilde[b].ws, htp, 32u);
        for (size_t i = 0; i < 32; i += 8) {
            __m256i vhp  = avx2_load_u16x8_to_i32(hp + i);
            __m256i vhtp = avx2_load_u16x8_to_i32(htp + i);
            __m256i vz   = avx2_load_u16x8_to_i32(z_gate + b * 32u + i);
            __m256i vdif = avx2_p16_layernorm_center(vhtp, vhp);
            __m256i vgd, vdb;
            avx2_p16_mul_rebased(vz, vdif, &vgd, &vdb);
            avx2_store_i32x8_to_u16(gdp + i, vgd);
        }
        sbp_ml_p16_to_s8_n(gdp, gds, 32u);
        for (size_t i = 0; i < 32; i += 8) {
            __m256i vh = avx2_load_u8x8_to_i32(h_prev[b].ws + i);
            __m256i vg = avx2_load_u8x8_to_i32(gds + i);
            __m256i vw, vdb;
            avx2_s8_sadd_hs(vh, vg, hs_k, &vw, &vdb);
            _mm256_storeu_si256((__m256i *)(nw + i), vw);
            _mm256_storeu_si256((__m256i *)(ndb + i), vdb);
        }
#else
        for (size_t i = 0; i < 32; ++i) {
            sbpml_rebased_t r = sbpml_gru_polar16_blend(h_prev[b].ws[i], h_tilde[b].ws[i], z_gate[b * 32u + i], hs_k);
            nw[i] = r.w; ndb[i] = r.db;
        }
#endif
        for (size_t i = 0; i < 32; ++i) {
            if (!sbpml_s8_is_sentinel(nw[i]) && base_b + ndb[i] > max_b) max_b = base_b + ndb[i];
        }
        h_out[b].beta = sbpml_clamp_beta(max_b);
        for (size_t i = 0; i < 32; ++i) {
            h_out[b].ws[i] = sbpml_align_s8_to_beta((uint8_t)nw[i], base_b + ndb[i], (int32_t)h_out[b].beta);
        }
    }
}

void sbp_ml_ssm_step(sbp_polar16_t *state, const int32_t *omega,
                     const int32_t *decay_rho, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v255 = _mm256_set1_epi32(255);
    const __m256i vhi  = _mm256_set1_epi32(0xFF00);
    for (; i + 8 <= n; i += 8) {
        __m256i vw  = avx2_load_u16x8_to_i32(state + i);
        __m256i vom = _mm256_loadu_si256((const __m256i *)(omega + i));
        __m256i vdr = _mm256_loadu_si256((const __m256i *)(decay_rho + i));
        __m256i rot = _mm256_or_si256(_mm256_and_si256(vw, vhi),
                                      _mm256_and_si256(_mm256_add_epi32(_mm256_and_si256(vw, v255), vom), v255));
        __m256i dec = _mm256_slli_epi32(_mm256_and_si256(vdr, v255), 8);
        __m256i y, db;
        avx2_p16_mul_rebased(rot, dec, &y, &db);
        avx2_store_i32x8_to_u16(state + i, y);
    }
#endif
    for (; i < n; ++i) state[i] = (uint16_t)sbpml_ssm_polar16_step(state[i], omega[i], decay_rho[i]).w;
}

void sbp_ml_moe_route_topk(const sbp8_blk32_t *logits, size_t n_experts, size_t topk,
                           int32_t *expert_ids, sbp_polar16_t *weights, int32_t hs_k) {
    if (topk > n_experts) topk = n_experts;
    sbp_polar16_t *p16 = (sbp_polar16_t *)malloc(n_experts * sizeof(sbp_polar16_t));
    sbp_polar16_t *top_in = (sbp_polar16_t *)malloc(topk * sizeof(sbp_polar16_t));
    uint8_t *used = (uint8_t *)calloc(n_experts, 1u);
    if (!p16 || !top_in || !used) { free(p16); free(top_in); free(used); return; }

    for (size_t e = 0; e < n_experts; ++e) {
        p16[e] = sbpml_s8_to_p16(logits[e >> 5].ws[e & 31u]);
    }
    for (size_t k = 0; k < topk; ++k) {
        size_t best = 0;
        int32_t best_val = -1000;
        for (size_t e = 0; e < n_experts; ++e) {
            if (used[e]) continue;
            uint8_t w = logits[e >> 5].ws[e & 31u];
            int32_t score = (int32_t)w;
            if (score > best_val) { best_val = score; best = e; }
        }
        used[best] = 1u;
        expert_ids[k] = (int32_t)best;
        top_in[k] = p16[best];
    }
    sbp_ml_softmax_p16(top_in, weights, 1u, topk, hs_k);
    free(p16); free(top_in); free(used);
}

void sbp_ml_ple_apply(const sbp8_blk32_t *x, const sbp8_blk32_t *emb,
                      const sbp_polar16_t *gate, sbp8_blk32_t *out,
                      size_t n_blks, int32_t hs_k) {
#if defined(_OPENMP)
    #pragma omp parallel for schedule(static)
#endif
    for (size_t b = 0; b < n_blks; ++b) {
        int32_t base_b = (int32_t)x[b].beta;
        int32_t nw[32], ndb[32], max_b = base_b;
#if defined(__AVX2__)
        sbp_polar16_t ep[32], gp[32];
        uint8_t gs[32];
        sbp_ml_s8_to_p16_n(emb[b].ws, ep, 32u);
        for (size_t i = 0; i < 32; i += 8) {
            __m256i ve = avx2_load_u16x8_to_i32(ep + i);
            __m256i vg = avx2_p16_sigmoid(avx2_load_u16x8_to_i32(gate + b * 32u + i));
            __m256i vy, vdb;
            avx2_p16_mul_rebased(ve, vg, &vy, &vdb);
            avx2_store_i32x8_to_u16(gp + i, vy);
        }
        sbp_ml_p16_to_s8_n(gp, gs, 32u);
        for (size_t i = 0; i < 32; i += 8) {
            __m256i vx = avx2_load_u8x8_to_i32(x[b].ws + i);
            __m256i vg = avx2_load_u8x8_to_i32(gs + i);
            __m256i vw, vdb;
            avx2_s8_sadd_hs(vx, vg, hs_k, &vw, &vdb);
            _mm256_storeu_si256((__m256i *)(nw + i), vw);
            _mm256_storeu_si256((__m256i *)(ndb + i), vdb);
        }
#else
        for (size_t i = 0; i < 32; ++i) {
            sbpml_rebased_t r = sbpml_ple_inject_s8(x[b].ws[i], emb[b].ws[i], gate[b * 32u + i], hs_k);
            nw[i] = r.w; ndb[i] = r.db;
        }
#endif
        for (size_t i = 0; i < 32; ++i) {
            if (!sbpml_s8_is_sentinel(nw[i]) && base_b + ndb[i] > max_b) max_b = base_b + ndb[i];
        }
        out[b].beta = sbpml_clamp_beta(max_b);
        for (size_t i = 0; i < 32; ++i) {
            out[b].ws[i] = sbpml_align_s8_to_beta((uint8_t)nw[i], base_b + ndb[i], (int32_t)out[b].beta);
        }
    }
}
