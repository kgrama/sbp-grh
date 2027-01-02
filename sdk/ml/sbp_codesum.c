/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* csum (P12K): SBP4 rows times a vector. A weight's code picks the sum its x
   joins, and the side of the code the side of x; no weight is decoded. Every
   sum is an SBP16 word about the sign mirror: a block's on one base, where it
   cannot pass the line's codes (blk_fits), a row's on a base that doubles. */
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

/* Eight sums over blocks of blk: the distance of each from the mirror, and how often its base
   doubled; and the position the sums are taken from. */
typedef struct { __m256i m, k, top; int blk; } sums8;

/* The lanes that are no distance of a finite code. */
static inline __m256i past8(__m256i m) { return _mm256_cmpgt_epi32(_mm256_abs_epi32(m), _mm256_set1_epi32((int)sx_dmax(sx_sbp16()))); }

/* rise for the lanes past the line. q is the sum rounded down on its present
   base: the base doubles s times more, and s is the least that serves or one
   less. */
static void rise8(sums8 *a, __m256i q, __m256i past) {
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

/* fall of u * offs d, for u within a code of SBP16 and d up to 0. */
static inline __m256i moved8(__m256i u, __m256i d) {
    __m256i k, h = offs8(_mm256_max_epi32(d, _mm256_set1_epi32(FAINT)), &k);
    return _mm256_andnot_si256(_mm256_cmpgt_epi32(k, _mm256_set1_epi32(31)), halved8(_mm256_mullo_epi32(u, h), k));
}

/* The highest positions t so far, those of the starting words, or SBP_EMPTY. */
static inline __m256i log8(const sbp_pos *out) {
    int32_t t[SBP_LANES];
    for (int i = 0; i < SBP_LANES; i++) t[i] = sbp_is_zero(out[i]) ? SBP_EMPTY : sbp_log(out[i]);
    return load8(t);
}

/* lead on eight lanes; t are the rows' tops, or SBP_EMPTY. */
static sums8 lead8(int blk, __m256i t, const sbp_pos *out) {
    const __m256i none = _mm256_set1_epi32(SBP_EMPTY), zero = _mm256_setzero_si256();
    sums8 a = {zero, zero, _mm256_andnot_si256(_mm256_cmpeq_epi32(t, none), t), blk};
    __m256i p = log8(out), off = _mm256_cmpeq_epi32(p, none);
    if (_mm256_movemask_epi8(off) == -1) return a;
    __m256i v = moved8(_mm256_set1_epi32((int)sx_xtop(blk)), _mm256_sub_epi32(_mm256_andnot_si256(off, p), _mm256_andnot_si256(off, a.top)));
    __m256i below = _mm256_srai_epi32(load8((const int32_t *)out), 31);
    acc_in8(&a, _mm256_andnot_si256(off, _mm256_sub_epi32(_mm256_xor_si256(v, below), below)));
    return a;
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
static void finish8(const sums8 *s, sbp_pos *out) {
    int32_t top[SBP_LANES], m[SBP_LANES], k[SBP_LANES], at[SBP_LANES];
    sbp_brought b[SBP_LANES];
    store8(top, s->top);
    store8(m, s->m);
    store8(k, s->k);
    for (int i = 0; i < SBP_LANES; i++) {
        b[i] = sbp_bring((int64_t)abs(m[i]) * sx_grain(s->blk) << k[i]);
        at[i] = m[i] ? (int32_t)b[i].m : 0;
    }
    store8(at, steps8(load8(at)));
    for (int i = 0; i < SBP_LANES; i++) out[i] = sbp_settle_back(&b[i], top[i] + s->blk / 16, (sbp_back){m[i] > 0, at[i]});
}

/* ---- a block's sums ---- */

/* rated on eight lanes. */
static inline __m256i rated8(__m256i u, __m256i r) {
    return _mm256_srai_epi32(_mm256_add_epi32(_mm256_mullo_epi32(u, r), _mm256_set1_epi32(1 << 14)), 15);
}

/* far on eight lanes. */
static inline __m256i far8(__m256i d) {
    __m256i k, m = swell8(d, &k);
    return fall8(m, _mm256_sub_epi32(k, _mm256_set1_epi32(6)));
}

/* ratio on eight lanes. */
static inline __m256i ratio8(__m256i d) {
    __m256i r = _mm256_srai_epi32(_mm256_add_epi32(far8(d), _mm256_set1_epi32(16)), 5);
    return _mm256_max_epi32(_mm256_setzero_si256(), _mm256_min_epi32(_mm256_set1_epi32(32767), r));
}

/* rdiv of - b by 2 ^ by. */
static inline __m256i quarter8(__m256i b, int by) { return halved8(_mm256_sub_epi32(_mm256_setzero_si256(), b), _mm256_set1_epi32(by)); }

/* The lanes with a code that is not zero, n columns of 4 bytes. */
static inline __m256i live8(const uint8_t *c, int n) {
    __m256i a = _mm256_setzero_si256();
    for (int i = 0; i < n * 4; i += 32) a = _mm256_or_si256(a, _mm256_loadu_si256((const __m256i *)(c + i)));
    uint64_t v[4];
    _mm256_storeu_si256((__m256i *)v, a);
    v[0] |= v[1] | v[2] | v[3];
    uint32_t w = (uint32_t)(v[0] | v[0] >> 32);
    return _mm256_cmpgt_epi32(codes8((const uint8_t *)&w), _mm256_setzero_si256());
}

/* Distances of x that meet a block. */
typedef struct { const int16_t *far; int n; } far_part;

/* blk_sum of eight rows; b the scales of their bases. */
static inline __m256i block_sum(const uint8_t *c, __m256i b, far_part x8) {
    const __m256i msb = _mm256_set1_epi32(8);
    __m256i s[7];
    for (int q = 0; q < 7; q++) s[q] = _mm256_setzero_si256();
    for (int i = 0; i < x8.n; i++) {
        __m256i w = codes8(c + i * 4), neg = _mm256_cmpgt_epi32(msb, w);
        __m256i x = _mm256_sub_epi32(_mm256_xor_si256(_mm256_set1_epi32(x8.far[i]), neg), neg);
        w = _mm256_xor_si256(w, _mm256_and_si256(neg, _mm256_set1_epi32(15))); /* NOT */
        for (int q = 0; q < 7; q++)
            s[q] = _mm256_add_epi32(s[q], _mm256_and_si256(x, _mm256_cmpeq_epi32(w, _mm256_set1_epi32(8 + q))));
    }
    __m256i step = ratio8(quarter8(b, 2)), u = s[0];
    for (int q = 1; q < 6; q++) u = _mm256_add_epi32(rated8(u, step), s[q]);
    return _mm256_add_epi32(rated8(u, ratio8(quarter8(b, 3))), s[6]);
}

/* ---- eight rows, one operand ---- */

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
        t = _mm256_max_epi32(t, _mm256_blendv_epi8(none, tops8(w, x, j), live8(w->code + j * x->blk * 4, x->blk)));
    }
    return _mm256_andnot_si256(_mm256_cmpeq_epi32(t, none), t);
}

void sbp_group_csum(const sbp_product *p, size_t g, sbp_pos *out) {
    const sbp_mat *m = p->m;
    const sbp_vec *x = p->x;
    const size_t blk = g * m->nblk;
    const rows8 w = {m->codes + blk * m->blk * 4, m->base + blk * SBP_LANES, m->shift + blk * SBP_LANES,
                     bscale8(m->row + g * SBP_LANES)};
    sums8 a = lead8(m->blk, row_tops(&w, x, log8(out)), out);
    for (int j = 0; j < m->nblk; j++) {
        if (x->top[j] == SBP_EMPTY) continue;
        __m256i s = block_sum(w.code + j * m->blk * 4, bscale8(w.base + j * SBP_LANES), (far_part){x->far + j * m->blk, m->blk});
        /* Above 0 only where every code is zero. */
        acc_in8(&a, moved8(s, _mm256_min_epi32(_mm256_sub_epi32(tops8(&w, x, j), a.top), _mm256_setzero_si256())));
    }
    finish8(&a, out);
}

/* ---- one row, sixteen operands ---- */

void sbp_heads(const sbp_mat *m, size_t g, sbp_head *h) {
    __m256i r = bscale8(m->row + g * SBP_LANES);
    for (int j = 0; j < m->nblk; j++) {
        size_t blk = g * m->nblk + j;
        __m256i b = bscale8(m->base + blk * SBP_LANES);
        store8(h[j].shift, shifts8(m->shift + blk * SBP_LANES, r));
        store8(h[j].live, live8(m->codes + blk * m->blk * 4, m->blk));
        store8(h[j].step, ratio8(quarter8(b, 2)));
        store8(h[j].half, ratio8(quarter8(b, 3)));
    }
}

/* blk_sum of one row's block: each weight's code picks the sixteen sums its
   sixteen x join. */
static inline __m256i row_sum(const uint8_t *c, const sbp_head *h, int lane, far_part x) {
    __m256i s[16], step = _mm256_set1_epi16((int16_t)h->step[lane]);
    for (int q = 0; q < 16; q++) s[q] = _mm256_setzero_si256();
    for (int i = 0; i < x.n; i++) {
        uint32_t w;
        memcpy(&w, c + i * 4, 4);
        __m256i *to = &s[w >> lane * 4 & 15];
        *to = _mm256_add_epi16(*to, _mm256_loadu_si256((const __m256i *)(x.far + i * SBP_WIDE)));
    }
    /* mulhrs is rated. */
    __m256i u = _mm256_sub_epi16(s[8], s[7]);
    for (int q = 9; q < 14; q++) u = _mm256_add_epi16(_mm256_mulhrs_epi16(u, step), _mm256_sub_epi16(s[q], s[15 - q]));
    return _mm256_add_epi16(_mm256_mulhrs_epi16(u, _mm256_set1_epi16((int16_t)h->half[lane])), _mm256_sub_epi16(s[14], s[1]));
}

/* The row's tops with half a pack: operands k to k + 7. */
static __m256i wide_tops(const sbp_row4 *r, const sbp_wide *x, int k, __m256i t) {
    const __m256i none = _mm256_set1_epi32(SBP_EMPTY);
    for (int j = 0; j < x->nblk; j++) {
        const sbp_head *h = &r->head[j];
        if (!h->live[r->row % SBP_LANES]) continue;
        __m256i a = load8(x->top + j * SBP_WIDE + k), at = _mm256_add_epi32(a, _mm256_set1_epi32(h->shift[r->row % SBP_LANES]));
        t = _mm256_max_epi32(t, _mm256_blendv_epi8(at, none, _mm256_cmpeq_epi32(a, none)));
    }
    return t;
}

void sbp_row_wide(const sbp_row4 *r, const sbp_wide *x, sbp_pos *out) {
    const int lane = r->row % SBP_LANES, blk = r->m->blk;
    const uint8_t *code = r->m->codes + (size_t)(r->row / SBP_LANES) * r->m->nblk * blk * 4;
    sums8 a[2];
    for (int k = 0; k < 2; k++) a[k] = lead8(r->m->blk, wide_tops(r, x, k * SBP_LANES, log8(out + k * SBP_LANES)), out + k * SBP_LANES);
    for (int j = 0; j < x->nblk; j++) {
        if (!r->head[j].live[lane]) continue;
        __m256i u = row_sum(code + j * blk * 4, &r->head[j], lane, (far_part){x->far + j * blk * SBP_WIDE, blk});
        __m256i half[2] = {_mm256_cvtepi16_epi32(_mm256_castsi256_si128(u)), _mm256_cvtepi16_epi32(_mm256_extracti128_si256(u, 1))};
        for (int k = 0; k < 2; k++) {
            /* Where x's codes are all zero d says nothing, and the sum is 0. */
            __m256i d = _mm256_add_epi32(load8(x->top + j * SBP_WIDE + k * SBP_LANES), _mm256_set1_epi32(r->head[j].shift[lane]));
            acc_in8(&a[k], moved8(half[k], _mm256_min_epi32(_mm256_sub_epi32(d, a[k].top), _mm256_setzero_si256())));
        }
    }
    for (int k = 0; k < 2; k++) finish8(&a[k], out + k * SBP_LANES);
}
#else
/* One row of a group. */
typedef struct { const sbp_product *p; size_t g; int lane; } one_row;

static const uint8_t *block_at(const one_row *r, int j) {
    return r->p->m->codes + (r->g * r->p->m->nblk + j) * r->p->m->blk * 4;
}

/* Where the top of block j is, x's top code included. */
static int64_t top_at(const one_row *r, int j) {
    const sbp_mat *m = r->p->m;
    return sx_shift_at(sx_bscale(m->row[r->g * SBP_LANES + r->lane]), m->shift[(r->g * m->nblk + j) * SBP_LANES + r->lane])
           + r->p->x->top[j];
}

static int live(const one_row *r, int j) {
    int any = 0;
    for (int i = 0; i < r->p->m->blk; i++) any |= sbp_code(block_at(r, j) + i * 4, 4, r->lane);
    return any && r->p->x->top[j] != SBP_EMPTY;
}

/* blk_sum of block j: one add for each weight, at its code. */
static int64_t block_sum(const one_row *r, int j) {
    const sbp_mat *m = r->p->m;
    const int16_t *far = r->p->x->far + j * m->blk;
    int64_t s[16] = {0}, u = 0, b = sx_bscale(m->base[(r->g * m->nblk + j) * SBP_LANES + r->lane]);
    for (int i = 0; i < m->blk; i++) s[sbp_code(block_at(r, j) + i * 4, 4, r->lane)] += far[i];
    for (int q = 8; q < 14; q++) u = sx_rated(u, sx_ratio(sx_rdiv(-b, 4))) + s[q] - s[15 - q];
    return sx_rated(u, sx_ratio(sx_rdiv(-b, 8))) + s[14] - s[1];
}

/* acc_in: v more steps of g on the row's sum, whose base doubles until it is a code. */
static sbp_word acc_in(int64_t g, sbp_word a, int64_t v) {
    sbp_fmt f = sx_sbp16();
    int64_t n = sx_anum(f, a) + g * v, b = a.on ? a.b : g;
    for (int i = 0; i < 64 && z_abs(sx_rdiv(n, b)) > sx_dmax(f); i++) b *= 2;
    return sx_store(f, n, b);
}

static sbp_word lead(int blk, int64_t top, sbp_pos a0) {
    if (sbp_is_zero(a0)) return sx_zero();
    int64_t d = sbp_log(a0) - top, m = sx_fall(sx_xtop(blk) * sx_offs(d), sx_halvings(d));
    return acc_in(sx_grain(blk), sx_zero(), sbp_up(a0) ? m : -m);
}

static sbp_pos row_csum(const one_row *r, sbp_pos a0) {
    const int blk = r->p->m->blk;
    int64_t top = sbp_is_zero(a0) ? SBP_EMPTY : sbp_log(a0);
    for (int j = 0; j < r->p->m->nblk; j++)
        if (live(r, j)) top = z_max(top, top_at(r, j));
    if (top == SBP_EMPTY) top = 0;
    sbp_word a = lead(blk, top, a0);
    for (int j = 0; j < r->p->m->nblk; j++) {
        if (!live(r, j)) continue;
        int64_t d = top_at(r, j) - top;
        a = acc_in(sx_grain(blk), a, sx_fall(block_sum(r, j) * sx_offs(d), sx_halvings(d)));
    }
    return sbp_switch_back(top + blk / 16, a);
}

void sbp_group_csum(const sbp_product *p, size_t g, sbp_pos *out) {
    for (int lane = 0; lane < SBP_LANES; lane++) out[lane] = row_csum(&(one_row){p, g, lane}, out[lane]);
}
#endif
