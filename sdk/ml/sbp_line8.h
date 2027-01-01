/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Shared by the row loops: codes as they are stored, the way back from a sum
   about the sign mirror, and the delta line (P12F1) on eight lanes. */
#ifndef SBP_LINE8_H
#define SBP_LINE8_H
#include <string.h>

#include "sbp_ops.h"

/* Bytes of one column of eight codes. */
static inline size_t sbp_col_bytes(const sbp_mat *m) { return m->bits == 4 ? 4 : 8; }
/* The code of one lane of a column. */
static inline int sbp_code(const uint8_t *col, int bits, int lane) {
    return bits == 8 ? col[lane] : col[lane / 2] >> (lane & 1 ? 4 : 0) & 15;
}

/* switch and switch_back (P12I); top is the position the distances are from. */
static inline sbp_word sbp_switched(int up, int64_t d) { return sx_mput(up, sx_halvings(d), sx_swell(d)); }
sbp_pos sbp_switch_back(int64_t top, sbp_word a);
/* csum of the eight rows of group g; out holds the starting words. */
void sbp_group_csum(const sbp_product *p, size_t g, sbp_pos *out);

#if defined(__AVX2__)
#include <immintrin.h>

/* a * a / 2 ^ 26 for the even and the odd lanes: the square in sx_grow. */
static inline __m256i square8(__m256i a) {
    __m256i odd = _mm256_srli_epi64(a, 32);
    __m256i e = _mm256_srli_epi64(_mm256_mul_epi32(a, a), 26), o = _mm256_srli_epi64(_mm256_mul_epi32(odd, odd), 26);
    return _mm256_blend_epi32(e, _mm256_slli_epi64(o, 32), 0xAA);
}

/* x / (2 sx_ln2) for 0 <= x < 2^22, by the reciprocal in 2^40 rounded up. */
static inline __m256i by_ln2(__m256i x) {
    const __m256i m = _mm256_set1_epi64x(((int64_t)1 << 40) / (2 * sx_ln2()) + 1);
    __m256i e = _mm256_srli_epi64(_mm256_mul_epu32(x, m), 40);
    __m256i o = _mm256_srli_epi64(_mm256_mul_epu32(_mm256_srli_epi64(x, 32), m), 40);
    return _mm256_or_si256(e, _mm256_slli_epi64(o, 32));
}

/* halvings of eight positions, into k, and swell. d is -60000 to 8160; LIFT
   keeps the dividend above 0. The steps are sx_near, sx_seed, the six squares
   of sx_grow3 twice, and the division by sx_part. */
static inline __m256i swell8(__m256i d, __m256i *k) {
    enum { LIFT = 7 };
    const int ln2 = (int)sx_ln2();
    __m256i x = _mm256_sub_epi32(_mm256_set1_epi32(ln2 + LIFT * 2 * ln2), _mm256_slli_epi32(d, 6));
    *k = _mm256_sub_epi32(by_ln2(x), _mm256_set1_epi32(LIFT));
    __m256i n = _mm256_add_epi32(_mm256_slli_epi32(d, 5), _mm256_mullo_epi32(*k, _mm256_set1_epi32(ln2)));
    n = _mm256_srai_epi32(_mm256_add_epi32(n, _mm256_set1_epi32(2)), 2);
    __m256i h = _mm256_add_epi32(_mm256_slli_epi32(n, 6), _mm256_srli_epi32(_mm256_mullo_epi32(n, n), 15));
    for (int i = 0; i < 6; i++) h = _mm256_add_epi32(_mm256_slli_epi32(h, 1), square8(h));
    h = _mm256_srai_epi32(_mm256_add_epi32(h, _mm256_set1_epi32(2048)), 12);
    return _mm256_add_epi32(h, _mm256_set1_epi32((int)sx_gap()));
}

/* fall of eight distances m. A shift by 32 or more, as a negative count is
   read, gives 0. */
static inline __m256i fall8(__m256i m, __m256i e) {
    const __m256i one = _mm256_set1_epi32(1), zero = _mm256_setzero_si256();
    __m256i dn = _mm256_srlv_epi32(_mm256_add_epi32(_mm256_slli_epi32(m, 1), _mm256_sllv_epi32(one, e)), _mm256_add_epi32(e, one));
    __m256i up = _mm256_sllv_epi32(m, _mm256_sub_epi32(zero, e));
    return _mm256_blendv_epi8(dn, up, _mm256_cmpgt_epi32(zero, e));
}

/* sx_bscale of eight base codes: the delta line at eight positions. */
static inline __m256i bscale8(const uint8_t *beta) {
    __m256i c = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)beta)), k;
    __m256i d = _mm256_slli_epi32(_mm256_sub_epi32(_mm256_slli_epi32(c, 1), _mm256_set1_epi32(255)), 5);
    __m256i m = swell8(d, &k);
    return fall8(m, _mm256_add_epi32(k, _mm256_set1_epi32(3)));
}

/* One column of eight SBP4 codes. */
static inline __m256i codes8(const uint8_t *c) {
    int32_t v;
    memcpy(&v, c, 4);
    __m256i n = _mm256_srlv_epi32(_mm256_set1_epi32(v), _mm256_setr_epi32(0, 4, 8, 12, 16, 20, 24, 28));
    return _mm256_and_si256(n, _mm256_set1_epi32(15));
}

/* shift_at of eight blocks, r the scales of their rows. */
static inline __m256i shifts8(const uint16_t *c, __m256i r) {
    __m256i k = _mm256_sub_epi32(_mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)c)), _mm256_set1_epi32(49152));
    return _mm256_srai_epi32(_mm256_add_epi32(_mm256_mullo_epi32(k, r), _mm256_set1_epi32(1024)), 11);
}

#endif
#endif
