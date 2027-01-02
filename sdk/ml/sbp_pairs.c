/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* pdot (P12K): SBP8 rows times vectors in packed words of 32 bits. A word holds
   two distances from the sign mirror. Two of x, rebased by two of the weights,
   are added at once, and a block's sum is exact. */
#include "sbp_sum8.h"

#if defined(__AVX2__)
/* A block's base on eight lanes, and how its distances are read. */
typedef struct { __m256i scale, top, most, cut; } line8;

static inline line8 line_of(__m256i scale, int blk) {
    __m256i top = _mm256_mullo_epi32(scale, _mm256_set1_epi32((int)sx_k_hi(sx_sbp8())));
    return (line8){scale, _mm256_srai_epi32(_mm256_add_epi32(top, _mm256_set1_epi32(16)), 5),
                   _mm256_set1_epi32((int)sx_ptop(blk)), _mm256_set1_epi32(__builtin_ctz((unsigned)blk) + 2)};
}

/* pfar of eight codes. */
static inline __m256i pfar8(const uint8_t *code, const line8 *l) {
    __m256i c = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)code)), k;
    __m256i down = _mm256_cmpgt_epi32(_mm256_set1_epi32(128), c);
    __m256i mag = _mm256_xor_si256(c, _mm256_and_si256(down, _mm256_set1_epi32(255))); /* NOT */
    __m256i d = _mm256_mullo_epi32(_mm256_sub_epi32(mag, _mm256_set1_epi32(192)), l->scale);
    d = _mm256_sub_epi32(_mm256_srai_epi32(_mm256_add_epi32(d, _mm256_set1_epi32(16)), 5), l->top);
    __m256i m = swell8(_mm256_max_epi32(d, _mm256_set1_epi32(FAINT)), &k);
    m = _mm256_srlv_epi32(fall8(m, _mm256_sub_epi32(k, _mm256_set1_epi32(6))), l->cut);
    m = _mm256_min_epi32(_mm256_or_si256(m, _mm256_set1_epi32(1)), l->most);
    m = _mm256_sub_epi32(_mm256_xor_si256(m, down), down);
    return _mm256_andnot_si256(_mm256_cmpeq_epi32(c, _mm256_setzero_si256()), m);
}

void sbp_pair_fars(const uint8_t *code, sbp_scale s, int16_t *out) {
    line8 l = line_of(_mm256_set1_epi32((int)s.b), s.blk);
    for (int i = 0; i < s.blk; i += 8) {
        __m256i m = pfar8(code + i, &l);
        m = _mm256_permute4x64_epi64(_mm256_packs_epi32(m, m), 8);
        _mm_storeu_si128((__m128i *)(out + i), _mm256_castsi256_si128(m));
    }
}

/* moved on eight lanes: d is at most 0 where u is not. */
static inline __m256i moved_far8(__m256i u, __m256i d) {
    const __m256i lift = _mm256_set1_epi64x((int64_t)1 << 62), low = _mm256_set1_epi64x(0xffffffff);
    d = _mm256_max_epi32(_mm256_min_epi32(d, _mm256_setzero_si256()), _mm256_set1_epi32(FAINT));
    __m256i k, h = swell8(d, &k), e = _mm256_add_epi32(k, _mm256_set1_epi32(15));
    __m256i e0 = _mm256_and_si256(e, low), e1 = _mm256_srli_epi64(e, 32);
    __m256i p0 = _mm256_mul_epi32(u, h), p1 = _mm256_mul_epi32(_mm256_srli_epi64(u, 32), _mm256_srli_epi64(h, 32));
    /* lift keeps the shift above 0, so that it rounds down. */
    p0 = _mm256_sub_epi64(_mm256_srlv_epi64(_mm256_add_epi64(p0, lift), e0), _mm256_srlv_epi64(lift, e0));
    p1 = _mm256_sub_epi64(_mm256_srlv_epi64(_mm256_add_epi64(p1, lift), e1), _mm256_srlv_epi64(lift, e1));
    p0 = _mm256_blend_epi32(p0, _mm256_slli_epi64(p1, 32), 0xAA);
    return _mm256_andnot_si256(_mm256_cmpgt_epi32(k, _mm256_set1_epi32(40)), p0);
}

/* The eight rows of a group, and the vectors they meet. */
typedef struct { const sbp_mat *m; const sbp_vec *x; size_t blk; __m256i scale; int n; } rows8;

static inline const uint8_t *codes_at(const rows8 *w, int j) { return w->m->codes + (w->blk + j) * w->m->blk * SBP_LANES; }
static inline line8 line_at(const rows8 *w, int j) { return line_of(bscale8(w->m->base + (w->blk + j) * SBP_LANES), w->m->blk); }
/* The position of the top codes of block j. */
static inline __m256i tops_at(const rows8 *w, int j, const line8 *l) {
    return _mm256_add_epi32(shifts8(w->m->shift + (w->blk + j) * SBP_LANES, w->scale), l->top);
}

/* The lanes of a block with a code that is not zero. */
static inline __m256i live8(const uint8_t *c, int n) {
    __m256i a = _mm256_setzero_si256();
    for (int i = 0; i < n * 8; i += 32) a = _mm256_or_si256(a, _mm256_loadu_si256((const __m256i *)(c + i)));
    __m128i b = _mm_or_si128(_mm256_castsi256_si128(a), _mm256_extracti128_si256(a, 1));
    return _mm256_cmpgt_epi32(_mm256_cvtepu8_epi32(_mm_or_si128(b, _mm_unpackhi_epi64(b, b))), _mm256_setzero_si256());
}

/* row_top of the eight rows with each vector; t holds the starting words'. */
static void row_tops(const rows8 *w, __m256i *t) {
    const __m256i none = _mm256_set1_epi32(SBP_EMPTY);
    for (int j = 0; j < w->m->nblk; j++) {
        line8 l = line_at(w, j);
        __m256i on = live8(codes_at(w, j), w->m->blk), at = tops_at(w, j, &l);
        for (int i = 0; i < w->n; i++) {
            if (w->x[i].top[j] == SBP_EMPTY) continue;
            t[i] = _mm256_max_epi32(t[i], _mm256_blendv_epi8(none, _mm256_add_epi32(at, _mm256_set1_epi32(w->x[i].top[j])), on));
        }
    }
}

/* plead */
static sums8 lead8(int blk, __m256i t, const sbp_pos *out) {
    sums8 a = start8(sx_pgrain(blk), 0, t);
    __m256i p = log8(out), off = _mm256_cmpeq_epi32(p, _mm256_set1_epi32(SBP_EMPTY));
    if (_mm256_movemask_epi8(off) == -1) return a;
    __m256i down = _mm256_srai_epi32(load8((const int32_t *)out), 31), one = _mm256_set1_epi32((int)sx_pone(blk));
    one = _mm256_andnot_si256(off, _mm256_sub_epi32(_mm256_xor_si256(one, down), down));
    acc_in8(&a, moved_far8(one, _mm256_sub_epi32(_mm256_andnot_si256(off, p), a.top)));
    return a;
}

/* A block of weights, two columns of eight rows to a register. */
typedef struct { __m256i w[SBP_BLK_MAX / 2]; int n; } pairs8;

static inline void pairs_of(const uint8_t *c, const line8 *l, pairs8 *p) {
    for (int i = 0; i < p->n; i++) {
        __m256i a = pfar8(c + i * 16, l), b = pfar8(c + i * 16 + 8, l);
        p->w[i] = _mm256_blend_epi16(a, _mm256_slli_epi32(b, 16), 0xAA);
    }
}

static inline __m256i two(const int16_t *x) {
    int32_t v;
    memcpy(&v, x, sizeof v);
    return _mm256_set1_epi32(v);
}

/* pack_sum with n vectors, 1 or 4, from block column from on. */
static inline __attribute__((always_inline)) void pack_sums(const pairs8 *p, const sbp_vec *x, size_t from, const int n, __m256i *s) {
    __m256i a[4];
    for (int t = 0; t < n; t++) a[t] = _mm256_setzero_si256();
    for (int i = 0; i < p->n; i++)
#pragma GCC unroll 4
        for (int t = 0; t < n; t++) a[t] = _mm256_add_epi32(a[t], _mm256_madd_epi16(p->w[i], two(x[t].pair + from + i * 2)));
    for (int t = 0; t < n; t++) s[t] = a[t];
}

/* Block j on the sums. */
static void add_block(const rows8 *w, int j, sums8 *a) {
    line8 l = line_at(w, j);
    __m256i at = tops_at(w, j, &l), s[SBP_TILE];
    size_t from = (size_t)j * w->m->blk;
    pairs8 p;
    int i = 0;
    p.n = w->m->blk / 2;
    pairs_of(codes_at(w, j), &l, &p);
    for (; i + 4 <= w->n; i += 4) pack_sums(&p, w->x + i, from, 4, s + i);
    for (; i < w->n; i++) pack_sums(&p, w->x + i, from, 1, s + i);
    for (i = 0; i < w->n; i++) {
        if (w->x[i].top[j] == SBP_EMPTY) continue;
        acc_in8(&a[i], moved_far8(s[i], _mm256_sub_epi32(_mm256_add_epi32(at, _mm256_set1_epi32(w->x[i].top[j])), a[i].top)));
    }
}

void sbp_group_pairs(const sbp_product *p, size_t g, int n, sbp_pos *out) {
    const rows8 w = {p->m, p->x, g * p->m->nblk, bscale8(p->m->row + g * SBP_LANES), n};
    __m256i t[SBP_TILE];
    sums8 a[SBP_TILE];
    for (int i = 0; i < n; i++) t[i] = log8(out + i * SBP_LANES);
    row_tops(&w, t);
    for (int i = 0; i < n; i++) a[i] = lead8(p->m->blk, t[i], out + i * SBP_LANES);
    for (int j = 0; j < p->m->nblk; j++) add_block(&w, j, a);
    for (int i = 0; i < n; i++) finish8(&a[i], out + i * SBP_LANES);
}
#else
void sbp_pair_fars(const uint8_t *code, sbp_scale s, int16_t *out) {
    for (int i = 0; i < s.blk; i++) out[i] = (int16_t)sx_pfar(s.blk, s.b, code[i]);
}

/* One row, and one vector. */
typedef struct { const sbp_mat *m; const sbp_vec *x; size_t blk; int lane; int64_t scale; } one_row;
/* Its block: the codes eight bytes apart, the scale and the place of its top. */
typedef struct { const uint8_t *code; int64_t b, top; int live; } one_block;

static one_block block_at(const one_row *r, int j) {
    size_t h = (r->blk + j) * SBP_LANES + r->lane;
    one_block w = {r->m->codes + (r->blk + j) * r->m->blk * SBP_LANES + r->lane, sx_bscale(r->m->base[h]), 0, 0};
    w.top = sx_top_of(sx_sbp8(), sx_shift_at(r->scale, r->m->shift[h]), w.b) + r->x->top[j];
    for (int i = 0; i < r->m->blk; i++) w.live |= w.code[i * SBP_LANES];
    w.live = w.live && r->x->top[j] != SBP_EMPTY;
    return w;
}

static sbp_pos row_pdot(const one_row *r, sbp_pos a0) {
    const int blk = r->m->blk;
    const int64_t g = sx_pgrain(blk), one = sbp_up(a0) ? sx_pone(blk) : -sx_pone(blk);
    int64_t top = sbp_is_zero(a0) ? INT64_MIN : sbp_log(a0);
    for (int j = 0; j < r->m->nblk; j++) {
        one_block w = block_at(r, j);
        if (w.live) top = z_max(top, w.top);
    }
    if (top == INT64_MIN) top = 0;
    sbp_word a = sbp_is_zero(a0) ? sx_zero() : acc_in(g, sx_zero(), sx_moved(one, sbp_log(a0) - top));
    for (int j = 0; j < r->m->nblk; j++) {
        one_block w = block_at(r, j);
        int32_t s = 0;
        if (!w.live) continue;
        for (int i = 0; i < blk; i++) s += (int32_t)sx_pfar(blk, w.b, w.code[i * SBP_LANES]) * r->x->pair[j * blk + i];
        a = acc_in(g, a, sx_moved(s, w.top - top));
    }
    return sbp_switch_back(top, a);
}

void sbp_group_pairs(const sbp_product *p, size_t g, int n, sbp_pos *out) {
    for (int i = 0; i < n * SBP_LANES; i++) {
        int lane = i % SBP_LANES;
        out[i] = row_pdot(&(one_row){p->m, p->x + i / SBP_LANES, g * p->m->nblk, lane, sx_bscale(p->m->row[g * SBP_LANES + lane])}, out[i]);
    }
}
#endif
