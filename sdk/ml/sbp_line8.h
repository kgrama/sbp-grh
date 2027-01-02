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
/* The same in three steps: what a sum is brought to, the position of that, and
   the word. */
typedef struct { int64_t n, j, m; } sbp_brought;
static inline sbp_brought sbp_bring(int64_t n) {
    int64_t j = sx_doublings(n);
    return (sbp_brought){n, j, sx_brought(n, j)};
}
typedef struct { int up; int64_t at; } sbp_back; /* the side, and the position of m */
sbp_pos sbp_settle_back(const sbp_brought *b, int64_t top, sbp_back k);
/* csum of the eight rows of group g; out holds the starting words. */
void sbp_group_csum(const sbp_product *p, size_t g, sbp_pos *out);

/* The most operands of one call. */
#define SBP_TILE 16
/* pdot of the eight rows of group g with n operands from x on; out holds eight
   starting words for the first, then eight for the next. */
void sbp_group_pairs(const sbp_product *p, size_t g, int n, sbp_pos *out);
/* The scale of a block, and its length. */
typedef struct { int64_t b; int blk; } sbp_scale;
/* pfar of a block's codes. */
void sbp_pair_fars(const uint8_t *code, sbp_scale s, int16_t *out);

/* sbp_group_times with n operands, as sbp_group_pairs. */
void sbp_group_tile(const sbp_product *p, size_t g, int n, sbp_pos *out);
/* The eight rows of group g times x; out holds the starting words. */
void sbp_group_times(const sbp_product *p, size_t g, sbp_pos *out);

#define SBP_WIDE 16
/* With AVX-512BW a pack holds twice as many: one register of 16-bit sums. */
#if defined(__AVX512F__) && defined(__AVX512BW__)
#define SBP_WIDE_MAX 32
#else
#define SBP_WIDE_MAX SBP_WIDE
#endif
/* wide operands side by side, SBP_WIDE or SBP_WIDE_MAX: for each column their
   far, for each block their top. */
typedef struct { int16_t *far; int32_t *top; int nblk, wide; } sbp_wide;
/* What a group's eight rows have for one block: shifts, whether any code is not
   zero, and the two ratios of its base's scales. */
typedef struct { int32_t shift[SBP_LANES], live[SBP_LANES], step[SBP_LANES], half[SBP_LANES]; } sbp_head;
/* A row of SBP4 and the heads of its group. */
typedef struct { const sbp_mat *m; const sbp_head *head; int row; } sbp_row4;

#if defined(__AVX2__)
#include <immintrin.h>

/* The heads of group g's blocks. */
void sbp_heads(const sbp_mat *m, size_t g, sbp_head *h);
/* One row of SBP4 with the operands of a pack; out holds the starting words. */
void sbp_row_wide(const sbp_row4 *r, const sbp_wide *x, sbp_pos *out);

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

/* n + sx_delta(n) of eight n from -6700 to 6700: sx_seed, the six squares of
   sx_grow3 twice, and the division by sx_part. */
static inline __m256i risen8(__m256i n) {
    __m256i h = _mm256_add_epi32(_mm256_slli_epi32(n, 6), _mm256_srli_epi32(_mm256_mullo_epi32(n, n), 15));
    for (int i = 0; i < 6; i++) h = _mm256_add_epi32(_mm256_slli_epi32(h, 1), square8(h));
    return _mm256_srai_epi32(_mm256_add_epi32(h, _mm256_set1_epi32(2048)), 12);
}

/* halvings of eight positions, into k, and near. d is -60000 to 8160; LIFT
   keeps the dividend above 0. */
static inline __m256i near8(__m256i d, __m256i *k) {
    enum { LIFT = 7 };
    const int ln2 = (int)sx_ln2();
    __m256i x = _mm256_sub_epi32(_mm256_set1_epi32(ln2 + LIFT * 2 * ln2), _mm256_slli_epi32(d, 6));
    *k = _mm256_sub_epi32(by_ln2(x), _mm256_set1_epi32(LIFT));
    __m256i n = _mm256_add_epi32(_mm256_slli_epi32(d, 5), _mm256_mullo_epi32(*k, _mm256_set1_epi32(ln2)));
    return _mm256_srai_epi32(_mm256_add_epi32(n, _mm256_set1_epi32(2)), 2);
}
/* swell on eight lanes, and the halvings k. */
static inline __m256i swell8(__m256i d, __m256i *k) {
    return _mm256_add_epi32(risen8(near8(d, k)), _mm256_set1_epi32((int)sx_gap()));
}
/* offs on eight lanes, and the halvings k. */
static inline __m256i offs8(__m256i d, __m256i *k) {
    return _mm256_add_epi32(near8(d, k), _mm256_set1_epi32((int)sx_gap()));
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

#if defined(__AVX512F__)
/* The same steps on sixteen lanes: two groups of eight rows side by side,
   lanes 0 to 7 the first group and 8 to 15 the next, or sixteen operands. */
#define SBP_PAIRS 1

/* Sixteen bytes, eight from each of two places. */
static inline __m128i bytes16(const uint8_t *a, const uint8_t *b) {
    return _mm_unpacklo_epi64(_mm_loadl_epi64((const __m128i *)a), _mm_loadl_epi64((const __m128i *)b));
}

static inline __m512i square16(__m512i a) {
    __m512i odd = _mm512_srli_epi64(a, 32);
    __m512i e = _mm512_srli_epi64(_mm512_mul_epi32(a, a), 26), o = _mm512_srli_epi64(_mm512_mul_epi32(odd, odd), 26);
    return _mm512_mask_blend_epi32(0xAAAA, e, _mm512_slli_epi64(o, 32));
}

static inline __m512i by_ln2_16(__m512i x) {
    const __m512i m = _mm512_set1_epi64(((int64_t)1 << 40) / (2 * sx_ln2()) + 1);
    __m512i e = _mm512_srli_epi64(_mm512_mul_epu32(x, m), 40);
    __m512i o = _mm512_srli_epi64(_mm512_mul_epu32(_mm512_srli_epi64(x, 32), m), 40);
    return _mm512_or_si512(e, _mm512_slli_epi64(o, 32));
}

static inline __m512i risen16(__m512i n) {
    __m512i h = _mm512_add_epi32(_mm512_slli_epi32(n, 6), _mm512_srli_epi32(_mm512_mullo_epi32(n, n), 15));
    for (int i = 0; i < 6; i++) h = _mm512_add_epi32(_mm512_slli_epi32(h, 1), square16(h));
    return _mm512_srai_epi32(_mm512_add_epi32(h, _mm512_set1_epi32(2048)), 12);
}

static inline __m512i near16(__m512i d, __m512i *k) {
    enum { LIFT = 7 };
    const int ln2 = (int)sx_ln2();
    __m512i x = _mm512_sub_epi32(_mm512_set1_epi32(ln2 + LIFT * 2 * ln2), _mm512_slli_epi32(d, 6));
    *k = _mm512_sub_epi32(by_ln2_16(x), _mm512_set1_epi32(LIFT));
    __m512i n = _mm512_add_epi32(_mm512_slli_epi32(d, 5), _mm512_mullo_epi32(*k, _mm512_set1_epi32(ln2)));
    return _mm512_srai_epi32(_mm512_add_epi32(n, _mm512_set1_epi32(2)), 2);
}
static inline __m512i swell16(__m512i d, __m512i *k) {
    return _mm512_add_epi32(risen16(near16(d, k)), _mm512_set1_epi32((int)sx_gap()));
}
static inline __m512i offs16(__m512i d, __m512i *k) {
    return _mm512_add_epi32(near16(d, k), _mm512_set1_epi32((int)sx_gap()));
}

static inline __m512i fall16(__m512i m, __m512i e) {
    const __m512i one = _mm512_set1_epi32(1), zero = _mm512_setzero_si512();
    __m512i dn = _mm512_srlv_epi32(_mm512_add_epi32(_mm512_slli_epi32(m, 1), _mm512_sllv_epi32(one, e)), _mm512_add_epi32(e, one));
    __m512i up = _mm512_sllv_epi32(m, _mm512_sub_epi32(zero, e));
    return _mm512_mask_blend_epi32(_mm512_cmpgt_epi32_mask(zero, e), dn, up);
}

/* bscale8 of the eight base codes at a and the eight at b. */
static inline __m512i bscale16(const uint8_t *a, const uint8_t *b) {
    __m512i c = _mm512_cvtepu8_epi32(bytes16(a, b)), k;
    __m512i d = _mm512_slli_epi32(_mm512_sub_epi32(_mm512_slli_epi32(c, 1), _mm512_set1_epi32(255)), 5);
    __m512i m = swell16(d, &k);
    return fall16(m, _mm512_add_epi32(k, _mm512_set1_epi32(3)));
}

/* A column of eight SBP4 codes at a and one at b. */
static inline __m512i codes16(const uint8_t *a, const uint8_t *b) {
    int32_t u, v;
    memcpy(&u, a, 4);
    memcpy(&v, b, 4);
    __m512i n = _mm512_mask_blend_epi32(0xFF00, _mm512_set1_epi32(u), _mm512_set1_epi32(v));
    n = _mm512_srlv_epi32(n, _mm512_setr_epi32(0, 4, 8, 12, 16, 20, 24, 28, 0, 4, 8, 12, 16, 20, 24, 28));
    return _mm512_and_si512(n, _mm512_set1_epi32(15));
}

/* shifts8 of the eight blocks at a and the eight at b. */
static inline __m512i shifts16(const uint16_t *a, const uint16_t *b, __m512i r) {
    __m256i c = _mm256_inserti128_si256(_mm256_castsi128_si256(_mm_loadu_si128((const __m128i *)a)),
                                        _mm_loadu_si128((const __m128i *)b), 1);
    __m512i k = _mm512_sub_epi32(_mm512_cvtepu16_epi32(c), _mm512_set1_epi32(49152));
    return _mm512_srai_epi32(_mm512_add_epi32(_mm512_mullo_epi32(k, r), _mm512_set1_epi32(1024)), 11);
}

/* csum of groups g and g + 1; out holds their sixteen starting words. */
void sbp_pair_csum(const sbp_product *p, size_t g, sbp_pos *out);
#endif

#endif
#endif
