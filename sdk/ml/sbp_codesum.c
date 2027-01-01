/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* csum (P12K): SBP4 rows times a vector. A weight's code picks the sum its x
   joins, and the side of the code the side of x; no weight is decoded. */
#include "sbp_line8.h"

/* A row's blocks n, held at base 1, and the starting word, back as a word. */
static sbp_pos finish(int64_t top, int64_t n, sbp_pos a0) {
    sbp_fmt f = sx_sbp16();
    if (!sbp_is_zero(a0)) n += sx_anum(f, sbp_switched(sbp_up(a0), sbp_log(a0) - top));
    return sbp_switch_back(top, n ? sx_store(f, n, 1) : sx_zero());
}

#if defined(__AVX2__)
/* Added before a shift and taken off after it, so that a shift without sign
   serves for numbers of either side. */
#define BIAS ((int64_t)1 << 62)
/* Farther down fall leaves nothing: more than 41 halvings. */
#define FAINT (-60000)

/* rated on eight lanes. */
static inline __m256i rated8(__m256i u, __m256i r) {
    const __m256i half = _mm256_set1_epi64x(BIAS + (1 << 19));
    __m256i e = _mm256_mul_epi32(u, r), o = _mm256_mul_epi32(_mm256_srli_epi64(u, 32), _mm256_srli_epi64(r, 32));
    e = _mm256_srli_epi64(_mm256_add_epi64(e, half), 20);
    o = _mm256_srli_epi64(_mm256_add_epi64(o, half), 20);
    return _mm256_blend_epi32(e, _mm256_slli_epi64(o, 32), 0xAA);
}

/* far on eight lanes. */
static inline __m256i far8(__m256i d) {
    __m256i k, m = swell8(d, &k);
    return fall8(m, _mm256_sub_epi32(k, _mm256_set1_epi32(6)));
}

/* The lanes with a code that is not zero, 32 columns of 4 bytes. */
static inline __m256i live8(const uint8_t *c) {
    __m256i a = _mm256_or_si256(_mm256_loadu_si256((const __m256i *)c), _mm256_loadu_si256((const __m256i *)(c + 32)));
    __m256i b = _mm256_or_si256(_mm256_loadu_si256((const __m256i *)(c + 64)), _mm256_loadu_si256((const __m256i *)(c + 96)));
    a = _mm256_or_si256(a, b);
    uint64_t v[4];
    _mm256_storeu_si256((__m256i *)v, a);
    v[0] |= v[1] | v[2] | v[3];
    uint32_t w = (uint32_t)(v[0] | v[0] >> 32);
    return _mm256_cmpgt_epi32(codes8((const uint8_t *)&w), _mm256_setzero_si256());
}

/* blk_sum of eight rows; b the scales of their bases. */
static inline __m256i block_sum(const uint8_t *c, __m256i b, const int32_t *far) {
    const __m256i msb = _mm256_set1_epi32(8);
    __m256i s[7];
    for (int q = 0; q < 7; q++) s[q] = _mm256_setzero_si256();
    for (int i = 0; i < SBP_BLK; i++) {
        __m256i w = codes8(c + i * 4), neg = _mm256_cmpgt_epi32(msb, w);
        __m256i x = _mm256_sub_epi32(_mm256_xor_si256(_mm256_set1_epi32(far[i]), neg), neg);
        w = _mm256_xor_si256(w, _mm256_and_si256(neg, _mm256_set1_epi32(15))); /* NOT */
        for (int q = 0; q < 7; q++)
            s[q] = _mm256_add_epi32(s[q], _mm256_and_si256(x, _mm256_cmpeq_epi32(w, _mm256_set1_epi32(8 + q))));
    }
    __m256i down = _mm256_sub_epi32(_mm256_setzero_si256(), b), u = s[0];
    __m256i step = far8(_mm256_srai_epi32(_mm256_add_epi32(down, _mm256_set1_epi32(2)), 2));
    __m256i half = far8(_mm256_srai_epi32(_mm256_add_epi32(down, _mm256_set1_epi32(4)), 3));
    for (int q = 1; q < 6; q++) u = _mm256_add_epi32(rated8(u, step), s[q]);
    return _mm256_add_epi32(rated8(u, half), s[6]);
}

/* fall of the products t * m in the even lanes. */
static inline __m256i fall64(__m256i t, __m256i m, __m256i e) {
    const __m256i bias = _mm256_set1_epi64x(BIAS), one = _mm256_set1_epi64x(1);
    e = _mm256_and_si256(e, _mm256_set1_epi64x(0xFFFFFFFF));
    __m256i p = _mm256_add_epi64(_mm256_slli_epi64(_mm256_mul_epi32(t, m), 1), _mm256_sllv_epi64(one, e));
    __m256i e1 = _mm256_add_epi64(e, one);
    p = _mm256_sub_epi64(_mm256_srlv_epi64(_mm256_add_epi64(p, bias), e1), _mm256_srlv_epi64(bias, e1));
    return _mm256_andnot_si256(_mm256_cmpgt_epi64(e, _mm256_set1_epi64x(40)), p);
}

/* The eight rows of a group: their codes, shifts and the scales of these. */
typedef struct { const uint8_t *code, *base; const uint16_t *shift; __m256i scale; } rows8;

/* Where the tops of block j are, x's top code included. */
static inline __m256i tops8(const rows8 *w, const sbp_vec *x, int j) {
    return _mm256_add_epi32(shifts8(w->shift + j * SBP_LANES, w->scale), _mm256_set1_epi32(x->top[j]));
}

/* row_top of eight rows; t holds the positions of the starting words. */
static __m256i row_tops(const rows8 *w, const sbp_vec *x, __m256i t) {
    const __m256i none = _mm256_set1_epi32(SBP_EMPTY);
    for (int j = 0; j < x->nblk; j++) {
        if (x->top[j] == SBP_EMPTY) continue;
        t = _mm256_max_epi32(t, _mm256_blendv_epi8(none, tops8(w, x, j), live8(w->code + j * SBP_BLK * 4)));
    }
    return _mm256_andnot_si256(_mm256_cmpeq_epi32(t, none), t);
}

void sbp_group_csum(const sbp_product *p, size_t g, sbp_pos *out) {
    const sbp_mat *m = p->m;
    const sbp_vec *x = p->x;
    const size_t blk = g * m->nblk;
    const rows8 w = {m->codes + blk * SBP_BLK * 4, m->base + blk * SBP_LANES, m->shift + blk * SBP_LANES,
                     bscale8(m->row + g * SBP_LANES)};
    __m256i even = _mm256_setzero_si256(), odd = even, k;
    int32_t top[SBP_LANES];
    int64_t n[2][SBP_LANES / 2];
    for (int i = 0; i < SBP_LANES; i++) top[i] = sbp_is_zero(out[i]) ? SBP_EMPTY : sbp_log(out[i]);
    __m256i t = row_tops(&w, x, _mm256_loadu_si256((__m256i *)top));
    for (int j = 0; j < m->nblk; j++) {
        if (x->top[j] == SBP_EMPTY) continue;
        __m256i s = block_sum(w.code + j * SBP_BLK * 4, bscale8(w.base + j * SBP_LANES), x->far + j * SBP_BLK);
        /* Above 0 only where every code is zero. */
        __m256i d = _mm256_min_epi32(_mm256_sub_epi32(tops8(&w, x, j), t), _mm256_setzero_si256());
        __m256i h = swell8(_mm256_max_epi32(d, _mm256_set1_epi32(FAINT)), &k);
        even = _mm256_add_epi64(even, fall64(s, h, k));
        odd = _mm256_add_epi64(odd, fall64(_mm256_srli_epi64(s, 32), _mm256_srli_epi64(h, 32), _mm256_srli_epi64(k, 32)));
    }
    _mm256_storeu_si256((__m256i *)top, t);
    _mm256_storeu_si256((__m256i *)n[0], even);
    _mm256_storeu_si256((__m256i *)n[1], odd);
    for (int i = 0; i < SBP_LANES; i++) out[i] = finish(top[i], n[i & 1][i / 2], out[i]);
}
#else
/* One row of a group. */
typedef struct { const sbp_product *p; size_t g; int lane; } one_row;

static const uint8_t *block_at(const one_row *r, int j) {
    return r->p->m->codes + (r->g * r->p->m->nblk + j) * SBP_BLK * 4;
}

/* Where the top of block j is, x's top code included. */
static int64_t top_at(const one_row *r, int j) {
    const sbp_mat *m = r->p->m;
    return sx_shift_at(sx_bscale(m->row[r->g * SBP_LANES + r->lane]), m->shift[(r->g * m->nblk + j) * SBP_LANES + r->lane])
           + r->p->x->top[j];
}

static int live(const one_row *r, int j) {
    int any = 0;
    for (int i = 0; i < SBP_BLK; i++) any |= sbp_code(block_at(r, j) + i * 4, 4, r->lane);
    return any && r->p->x->top[j] != SBP_EMPTY;
}

/* blk_sum of block j: one add for each weight, at its code. */
static int64_t block_sum(const one_row *r, int j) {
    const sbp_mat *m = r->p->m;
    const int32_t *far = r->p->x->far + j * SBP_BLK;
    int64_t s[16] = {0}, u = 0, b = sx_bscale(m->base[(r->g * m->nblk + j) * SBP_LANES + r->lane]);
    for (int i = 0; i < SBP_BLK; i++) s[sbp_code(block_at(r, j) + i * 4, 4, r->lane)] += far[i];
    for (int q = 8; q < 14; q++) u = sx_rated(u, sx_far(sx_rdiv(-b, 4))) + s[q] - s[15 - q];
    return sx_rated(u, sx_far(sx_rdiv(-b, 8))) + s[14] - s[1];
}

static sbp_pos row_csum(const one_row *r, sbp_pos a0) {
    int64_t top = sbp_is_zero(a0) ? SBP_EMPTY : sbp_log(a0), n = 0;
    for (int j = 0; j < r->p->m->nblk; j++)
        if (live(r, j)) top = z_max(top, top_at(r, j));
    if (top == SBP_EMPTY) top = 0;
    for (int j = 0; j < r->p->m->nblk; j++) {
        if (!live(r, j)) continue;
        int64_t d = top_at(r, j) - top;
        n += sx_fall(block_sum(r, j) * sx_swell(d), sx_halvings(d));
    }
    return finish(top, n, a0);
}

void sbp_group_csum(const sbp_product *p, size_t g, sbp_pos *out) {
    for (int lane = 0; lane < SBP_LANES; lane++) out[lane] = row_csum(&(one_row){p, g, lane}, out[lane]);
}
#endif
