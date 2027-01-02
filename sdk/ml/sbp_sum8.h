/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* A row's sum (acc_in of P12K): an SBP16 word about the sign mirror whose base
   doubles. Eight rows at once with AVX2, else one. */
#ifndef SBP_SUM8_H
#define SBP_SUM8_H
#include <stdlib.h>

#include "sbp_line8.h"

#if defined(__AVX2__)
/* Farther down fall leaves nothing: more than 41 halvings. */
#define FAINT (-60000)

static inline __m256i load8(const int32_t *v) { return _mm256_loadu_si256((const __m256i *)v); }
static inline void store8(int32_t *v, __m256i a) { _mm256_storeu_si256((__m256i *)v, a); }
/* rdiv by 2 ^ k on eight lanes, k from 0 to 31. */
static inline __m256i halved8(__m256i a, __m256i k) {
    __m256i half = _mm256_srli_epi32(_mm256_sllv_epi32(_mm256_set1_epi32(1), k), 1);
    return _mm256_srav_epi32(_mm256_add_epi32(a, half), k);
}

/* ---- a row's sum ---- */

/* Eight sums: the distance of each from the mirror, and how often its base,
   grain at first, doubled; the position the sums are taken from, and what is
   added to it at the end. */
typedef struct { __m256i m, k, top; int64_t grain; int up; } sums8;

/* The lanes that are no distance of a finite code. */
static inline __m256i past8(__m256i m) { return _mm256_cmpgt_epi32(_mm256_abs_epi32(m), _mm256_set1_epi32((int)sx_dmax(sx_sbp16()))); }

/* rise for the lanes past the line. q is the sum rounded down on its present
   base: the base doubles s times more, and s is the least that serves or one
   less. */
static inline void rise8(sums8 *a, __m256i q, __m256i past) {
    __m256i x = _mm256_abs_epi32(q);
    x = _mm256_andnot_si256(_mm256_srli_epi32(x, 8), x); /* so that the float does not round up */
    __m256i bits = _mm256_sub_epi32(_mm256_srli_epi32(_mm256_castps_si256(_mm256_cvtepi32_ps(x)), 23), _mm256_set1_epi32(126));
    __m256i s = _mm256_max_epi32(_mm256_sub_epi32(bits, _mm256_set1_epi32(15)), _mm256_set1_epi32(1));
    s = _mm256_sub_epi32(s, past8(halved8(q, s)));
    a->m = _mm256_blendv_epi8(a->m, halved8(q, s), past);
    a->k = _mm256_add_epi32(a->k, _mm256_and_si256(s, past));
}

/* acc_in on eight lanes. */
static inline void acc_in8(sums8 *a, __m256i v) {
    __m256i q = _mm256_add_epi32(a->m, _mm256_srav_epi32(v, a->k));
    a->m = _mm256_add_epi32(a->m, halved8(v, a->k));
    __m256i past = past8(a->m);
    if (!_mm256_testz_si256(past, past)) rise8(a, q, past);
}

/* The highest positions t so far, those of the starting words, or SBP_EMPTY. */
static inline __m256i log8(const sbp_pos *out) {
    int32_t t[SBP_LANES];
    for (int i = 0; i < SBP_LANES; i++) t[i] = sbp_is_zero(out[i]) ? SBP_EMPTY : sbp_log(out[i]);
    return load8(t);
}

/* The 16 steps of switch_back on eight m. Once a step gives what the one before
   the last gave, the steps only go back and forth. */
static inline __m256i steps8(__m256i m) {
    const __m256i hi = _mm256_set1_epi32((int)sx_reach()), lo = _mm256_sub_epi32(_mm256_setzero_si256(), hi);
    const __m256i from = _mm256_sub_epi32(m, _mm256_set1_epi32((int)sx_gap()));
    __m256i old = _mm256_set1_epi32(INT32_MIN), at = _mm256_setzero_si256();
    for (int i = 1; i <= 16; i++) {
        __m256i to = _mm256_add_epi32(from, _mm256_sub_epi32(at, risen8(at)));
        to = _mm256_max_epi32(lo, _mm256_min_epi32(hi, to));
        if (_mm256_movemask_epi8(_mm256_cmpeq_epi32(to, old)) == -1) return i & 1 ? at : to;
        old = at;
        at = to;
    }
    return at;
}

/* The sums as words. */
static inline void finish8(const sums8 *s, sbp_pos *out) {
    int32_t top[SBP_LANES], m[SBP_LANES], k[SBP_LANES], at[SBP_LANES];
    sbp_brought b[SBP_LANES];
    store8(top, s->top);
    store8(m, s->m);
    store8(k, s->k);
    for (int i = 0; i < SBP_LANES; i++) {
        b[i] = sbp_bring((int64_t)abs(m[i]) * s->grain << k[i]);
        at[i] = m[i] ? (int32_t)b[i].m : 0;
    }
    store8(at, steps8(load8(at)));
    for (int i = 0; i < SBP_LANES; i++) out[i] = sbp_settle_back(&b[i], top[i] + s->up, (sbp_back){m[i] > 0, at[i]});
}

/* No sum yet; t are the rows' tops, or SBP_EMPTY. */
static inline sums8 start8(int64_t grain, int up, __m256i t) {
    __m256i zero = _mm256_setzero_si256();
    return (sums8){zero, zero, _mm256_andnot_si256(_mm256_cmpeq_epi32(t, _mm256_set1_epi32(SBP_EMPTY)), t), grain, up};
}
#else
/* acc_in: v more steps of g on the row's sum, whose base doubles until it is a code. */
static inline sbp_word acc_in(int64_t g, sbp_word a, int64_t v) {
    sbp_fmt f = sx_sbp16();
    int64_t n = sx_anum(f, a) + g * v, b = a.on ? a.b : g;
    for (int i = 0; i < 64 && z_abs(sx_rdiv(n, b)) > sx_dmax(f); i++) b *= 2;
    return sx_store(f, n, b);
}
#endif
#endif
