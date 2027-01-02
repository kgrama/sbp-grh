/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_ops.h"

#include <stdlib.h>
#include <string.h>

#include "sbp_line8.h"
#include "sbp_util.h"

/* sx_sum16 and sx_dif16 at every gap; both are 0 from 11 nepers on. The
   second half is dif16, and its gap 0 sends the sum to zero. Filled from the
   extracted functions when the program starts. */
#define GAPS (11 * 2048 + 1)
static int32_t corr[2 * GAPS];
static int32_t room;

void sbp_ops_init(void) {
    room = (int32_t)sx_room();
    for (int g = 0; g < GAPS; g++) {
        corr[g] = (int32_t)sx_sum16(g);
        corr[GAPS + g] = g ? (int32_t)sx_dif16(g) : -2 * SBP_ONE;
    }
}

/* ---- storage ---- */

static sbp_fmt format_of(const sbp_mat *m) { return m->bits == 4 ? sx_sbp4() : sx_sbp8(); }

size_t sbp_mat_bytes(const sbp_mat *m) {
    return (size_t)m->groups * m->nblk * m->blk * sbp_col_bytes(m);
}

int sbp_mat_alloc(sbp_mat *m, sbp_shape s) {
    *m = (sbp_mat){.bits = s.bits, .rows = s.rows, .cols = s.cols, .blk = s.blk ? s.blk : SBP_BLK};
    if (s.rows < 1 || s.cols < 1 || s.rows > SBP_DIM_MAX || s.cols > SBP_DIM_MAX) return -1;
    if (m->blk != SBP_BLK && m->blk != SBP_BLK_MAX) return -1;
    m->nblk = (s.cols + m->blk - 1) / m->blk;
    m->groups = (s.rows + SBP_LANES - 1) / SBP_LANES;
    size_t blocks = (size_t)m->groups * m->nblk * SBP_LANES;
    m->codes = sbp_grab(sbp_mat_bytes(m), 1);
    m->base = sbp_grab(blocks, sizeof *m->base);
    m->shift = sbp_grab(blocks, sizeof *m->shift);
    m->row = sbp_grab((size_t)m->groups * SBP_LANES, 1);
    if (m->codes && m->base && m->shift && m->row) return 0;
    sbp_mat_free(m);
    return -1;
}

void sbp_mat_free(sbp_mat *m) {
    free(m->codes); free(m->base); free(m->shift); free(m->row);
    *m = (sbp_mat){0};
}

int sbp_vec_alloc(sbp_vec *v, int n) { return sbp_vec_for(v, &(sbp_mat){.cols = n, .blk = SBP_BLK}); }

int sbp_vec_for(sbp_vec *v, const sbp_mat *m) {
    int n = m->cols;
    *v = (sbp_vec){0};
    if (n < 1 || n > SBP_DIM_MAX) return -1;
    size_t nblk = ((size_t)n + m->blk - 1) / m->blk, all = nblk * m->blk;
    *v = (sbp_vec){.n = n, .blk = m->blk, .nblk = (int32_t)nblk,
                   .at = sbp_grab(all, sizeof *v->at), .shift = sbp_grab(nblk, sizeof *v->shift),
                   .far = sbp_grab(all, sizeof *v->far), .top = sbp_grab(nblk, sizeof *v->top),
                   .code = sbp_grab(all, 1), .base = sbp_grab(nblk, 1)};
    if (v->at && v->shift && v->far && v->top && v->code && v->base) return 0;
    sbp_vec_free(v);
    return -1;
}

void sbp_vec_free(sbp_vec *v) {
    free(v->at); free(v->code); free(v->shift); free(v->base); free(v->far); free(v->top);
    *v = (sbp_vec){0};
}

/* ---- one word ---- */

/* The word at p as its codes read back: past the room its base is raised and
   p is rounded. */
static inline sbp_pos settled(int up, int64_t p) {
    if (p < -SBP_SPAN) return SBP_ZERO_WORD;
    if (p > SBP_SPAN) p = SBP_SPAN;
    if (p <= room && p >= -room) return sbp_put(up, p);
    sbp_word w = sx_wput(true, p);
    return sbp_put(up, sx_disp16(w.c, w.b));
}

/* The sum is on the side of the word farther from the mirror. */
sbp_pos sbp_add(sbp_pos a, sbp_pos b) {
    if (sbp_is_zero(a)) return b;
    if (sbp_is_zero(b)) return a;
    int32_t p = sbp_log(a), q = sbp_log(b), g = abs(p - q);
    if (g >= GAPS) g = GAPS - 1;
    int same = (a.at ^ b.at) >= 0;
    return settled(sbp_up(p >= q ? a : b), (int64_t)(p >= q ? p : q) + corr[same ? g : GAPS + g]);
}

/* Two words on one side of the mirror multiply to above it. */
sbp_pos sbp_mul(sbp_pos a, sbp_pos b) {
    if (sbp_is_zero(a) || sbp_is_zero(b)) return SBP_ZERO_WORD;
    return settled((a.at ^ b.at) >= 0, (int64_t)sbp_log(a) + sbp_log(b));
}

sbp_pos sbp_shift(sbp_pos a, int32_t by) {
    return sbp_is_zero(a) ? SBP_ZERO_WORD : settled(sbp_up(a), (int64_t)sbp_log(a) + by);
}

/* wnum */
static int64_t wnum(sbp_pos a) {
    if (sbp_is_zero(a)) return 0;
    return sbp_up(a) ? sx_unlog(sbp_log(a)) : -sx_unlog(sbp_log(a));
}

/* ---- blocks ---- */

typedef struct { int32_t base, shift; } blk_head;
/* The words of a block and the position of the largest. */
typedef struct { const sbp_pos *w; int n; int64_t top; } blk_words;

/* The lowest base code from 2 to 253 that holds k, as seek finds it. */
static int seek(int (*holds)(const void *k, int beta), const void *k) {
    int a = 1;
    for (int step = 128; step; step /= 2)
        if (a + step <= 252 && !holds(k, a + step)) a += step;
    return a + 1;
}

static int block_fits(const void *k, int beta) {
    const blk_words *q = k;
    sbp_fmt f = sx_sbp8();
    int64_t b = sx_bscale(beta), s = sx_shift_of(f, b, q->top);
    for (int i = 0; i < q->n; i++)
        if (!sbp_is_zero(q->w[i]) && sx_outside(f, b, sbp_log(q->w[i]) - s)) return 0;
    return 1;
}

/* quant: the lowest base that holds every word. */
static blk_head block_all(const blk_words *q, uint8_t *code) {
    sbp_fmt f = sx_sbp8();
    int beta = seek(block_fits, q);
    int64_t b = sx_bscale(beta), s = sx_shift_of(f, b, q->top);
    for (int i = 0; i < q->n; i++)
        code[i] = sbp_is_zero(q->w[i]) ? 0 : (uint8_t)sx_enc_code(f, b, sbp_up(q->w[i]), sbp_log(q->w[i]) - s);
    return (blk_head){beta, (int32_t)s};
}

/* A word divided by the block's largest: its position d and its span at. */
typedef struct { int64_t d, at; sbp_pos w; } blk_part;
typedef struct { blk_part part[SBP_BLK_MAX]; int n; uint8_t *code; } blk_near;

/* SBP4 codes of a divided block at a base by ncode. Returns near_err, or
   stops once it is no less than most. */
static int64_t near_codes(const blk_near *k, int beta, int64_t most) {
    sbp_fmt f = sx_sbp4();
    int64_t b = sx_bscale(beta), stand[16], err = 0;
    for (int q = 8; q < 15; q++) stand[q] = stand[15 - q] = sx_span(sx_line_disp(f, q, b));
    for (int i = 0; i < k->n && err < most; i++) {
        const blk_part *p = &k->part[i];
        if (sbp_is_zero(p->w)) { k->code[i] = 0; continue; }
        int64_t q = sx_rim_code(f, b, sbp_up(p->w), p->d);
        int zero = 2 * p->at < stand[q];
        int64_t r = p->at - (zero ? 0 : stand[q]);
        k->code[i] = zero ? 0 : (uint8_t)q;
        err += r * r;
    }
    return err;
}

/* quant_near: divide by the largest word, then the base of least error. */
static blk_head block_near(const blk_words *q, uint8_t *code) {
    blk_near k = {.n = q->n, .code = code};
    int64_t best = INT64_MAX;
    int beta = 2;
    for (int i = 0; i < q->n; i++) {
        int64_t d = sx_divide(q->top, sbp_log(q->w[i]));
        k.part[i] = (blk_part){d, sbp_is_zero(q->w[i]) ? 0 : sx_span(d), q->w[i]};
    }
    for (int c = 2; c <= 253; c++) {
        int64_t e = near_codes(&k, c, best);
        if (e < best) { best = e; beta = c; }
    }
    near_codes(&k, beta, INT64_MAX);
    return (blk_head){beta, (int32_t)q->top};
}

typedef blk_head (*blk_quant)(const blk_words *q, uint8_t *code);

/* One block; code holds zeros. */
static blk_head quant_block(blk_quant how, blk_words q, uint8_t *code) {
    q.top = INT64_MIN;
    for (int i = 0; i < q.n; i++)
        if (!sbp_is_zero(q.w[i])) q.top = z_max(q.top, sbp_log(q.w[i]));
    return q.top == INT64_MIN ? (blk_head){128, 0} : how(&q, code);
}

typedef struct { const int32_t *s; int n; } shift_list;

static int shifts_fit(const void *k, int beta) {
    const shift_list *l = k;
    int64_t b = sx_bscale(beta);
    for (int i = 0; i < l->n; i++)
        if (sx_outside(sx_sbp16(), b, l->s[i])) return 0;
    return 1;
}

/* keep_row: the shifts of a row as words in the lowest base that holds them. */
static void keep_shifts(sbp_mat *m, int row, const int32_t *s) {
    int beta = seek(shifts_fit, &(shift_list){s, m->nblk});
    uint16_t *to = m->shift + (size_t)(row / SBP_LANES) * m->nblk * SBP_LANES + row % SBP_LANES;
    m->row[row] = (uint8_t)beta;
    for (int j = 0; j < m->nblk; j++) to[j * SBP_LANES] = (uint16_t)sx_shift_code(sx_bscale(beta), s[j]);
}

/* A row's place in the bytes of a column. */
typedef struct { int bits, lane; } row_place;

static void put_code(uint8_t *col, row_place r, uint8_t code) {
    if (r.bits == 8) { col[r.lane] = code; return; }
    int at = r.lane & 1 ? 4 : 0;
    col[r.lane / 2] = (uint8_t)((col[r.lane / 2] & ~(15 << at)) | code << at);
}

int sbp_mat_set_row(sbp_mat *m, int row, const sbp_pos *w) {
    int32_t *shift = sbp_grab(m->nblk, sizeof *shift);
    if (!shift) return -1;
    size_t cb = sbp_col_bytes(m), group = (size_t)(row / SBP_LANES) * m->nblk;
    int lane = row % SBP_LANES;
    for (int j = 0; j < m->nblk; j++) {
        uint8_t code[SBP_BLK_MAX] = {0};
        int from = j * m->blk, n = m->cols - from < m->blk ? m->cols - from : m->blk;
        blk_head h = quant_block(m->bits == 4 ? block_near : block_all, (blk_words){w + from, n, 0}, code);
        m->base[(group + j) * SBP_LANES + lane] = (uint8_t)h.base;
        shift[j] = h.shift;
        uint8_t *col = m->codes + (group + j) * m->blk * cb;
        for (int i = 0; i < m->blk; i++) put_code(col + i * cb, (row_place){m->bits, lane}, code[i]);
    }
    keep_shifts(m, row, shift);
    free(shift);
    return 0;
}

void sbp_mat_get_row(const sbp_mat *m, int row, sbp_pos *out) {
    sbp_fmt f = format_of(m);
    int lane = row % SBP_LANES;
    int64_t r = sx_bscale(m->row[row]), b = 0, s = 0;
    for (int i = 0; i < m->cols; i++) {
        size_t blk = (size_t)(row / SBP_LANES) * m->nblk + i / m->blk, h = blk * SBP_LANES + lane;
        if (i % m->blk == 0) { b = sx_bscale(m->base[h]); s = sx_shift_at(r, m->shift[h]); }
        int c = sbp_code(m->codes + (blk * m->blk + i % m->blk) * sbp_col_bytes(m), m->bits, lane);
        out[i] = sbp_from_word(sx_lift_at(f, s, b, c));
    }
}

void sbp_quant8(sbp_vec *v, const sbp_pos *x, int n) {
    sbp_fmt f = sx_sbp8();
    v->n = n;
    v->nblk = (n + v->blk - 1) / v->blk;
    memset(v->code, 0, (size_t)v->nblk * v->blk);
    for (int j = 0; j < v->nblk; j++) {
        int from = j * v->blk, len = n - from < v->blk ? n - from : v->blk, any = 0;
        uint8_t *code = v->code + from;
        blk_head h = quant_block(block_all, (blk_words){x + from, len, 0}, code);
        int64_t b = sx_bscale(h.base);
        v->base[j] = (uint8_t)h.base;
        v->shift[j] = h.shift;
        for (int i = 0; i < v->blk; i++) {
            v->at[from + i] = sbp_from_word(sx_lift(f, b, code[i]));
            v->far[from + i] = (int16_t)sx_x_far(v->blk, b, code[i]);
            any |= code[i];
        }
        v->top[j] = any ? (int32_t)sx_top_of(f, h.shift, b) : SBP_EMPTY;
    }
}

void sbp_unquant8(const sbp_vec *v, sbp_pos *out) {
    for (int i = 0; i < v->n; i++) {
        int j = i / v->blk;
        out[i] = sbp_from_word(sx_lift_at(sx_sbp8(), v->shift[j], sx_bscale(v->base[j]), v->code[i]));
    }
}

/* ---- SBP8 rows by the word add: dot (P12G) ---- */

#if defined(__AVX2__)
/* Eight words are eight positions about the sign mirror. */
static inline __m256i mag8(__m256i w) { return _mm256_xor_si256(w, _mm256_srai_epi32(w, 31)); }
/* The lanes whose distance from the mirror is not that of the zero sentinel. */
static inline __m256i on8(__m256i mag) { return _mm256_cmpgt_epi32(mag, _mm256_set1_epi32(SBP_ONE - SBP_SPAN - 1)); }

/* settled on eight distances from the mirror, in the live lanes. */
static inline __m256i settle8(__m256i m, __m256i live) {
    __m256i far = _mm256_abs_epi32(_mm256_sub_epi32(m, _mm256_set1_epi32(SBP_ONE)));
    far = _mm256_and_si256(_mm256_cmpgt_epi32(far, _mm256_set1_epi32(room)), live);
    if (__builtin_expect(_mm256_testz_si256(far, far), 1)) return m;
    int32_t v[SBP_LANES];
    _mm256_storeu_si256((__m256i *)v, m);
    int lanes = _mm256_movemask_ps(_mm256_castsi256_ps(far));
    for (int i = 0; i < SBP_LANES; i++)
        if (lanes >> i & 1) v[i] = sbp_mag(settled(1, (int64_t)v[i] - SBP_ONE));
    return _mm256_loadu_si256((__m256i *)v);
}

/* Distances from the mirror as words; side is all ones below the mirror. */
static inline __m256i words8(__m256i m, __m256i side) { return _mm256_and_si256(_mm256_xor_si256(m, side), on8(m)); }

/* sbp_add on eight pairs. */
static inline __m256i add8(__m256i a, __m256i b) {
    __m256i ma = mag8(a), mb = mag8(b), hi = _mm256_max_epi32(ma, mb);
    __m256i g = _mm256_abs_epi32(_mm256_sub_epi32(ma, mb));
    g = _mm256_min_epi32(g, _mm256_set1_epi32(GAPS - 1));
    __m256i opp = _mm256_and_si256(_mm256_srai_epi32(_mm256_xor_si256(a, b), 31), _mm256_set1_epi32(GAPS));
    __m256i c = _mm256_i32gather_epi32(corr, _mm256_add_epi32(g, opp), 4);
    __m256i m = _mm256_max_epi32(_mm256_add_epi32(hi, c), _mm256_setzero_si256());
    __m256i far = _mm256_blendv_epi8(a, b, _mm256_cmpgt_epi32(mb, ma));
    return words8(settle8(m, on8(_mm256_min_epi32(ma, mb))), _mm256_srai_epi32(far, 31));
}

/* Eight words moved by positions by, and across the mirror where side is all ones. */
static inline __m256i move8(__m256i a, __m256i by, __m256i side) {
    __m256i mag = mag8(a), live = on8(mag);
    __m256i m = _mm256_and_si256(_mm256_max_epi32(_mm256_add_epi32(mag, by), _mm256_setzero_si256()), live);
    return words8(settle8(m, live), _mm256_xor_si256(_mm256_srai_epi32(a, 31), side));
}

/* sbp_mul of eight words with one. */
static inline __m256i mul8(__m256i a, sbp_pos x) {
    if (sbp_is_zero(x)) return _mm256_setzero_si256();
    return move8(a, _mm256_set1_epi32(sbp_log(x)), _mm256_set1_epi32(x.at >> 31));
}

/* sbp_shift of eight words. */
static inline __m256i shift8(__m256i a, __m256i by) { return move8(a, by, _mm256_setzero_si256()); }

/* lift on eight codes of SBP8. */
static inline __m256i lift8(__m256i c, __m256i b) {
    __m256i s = _mm256_cmpgt_epi32(_mm256_set1_epi32(128), c);
    __m256i mag = _mm256_blendv_epi8(c, _mm256_sub_epi32(_mm256_set1_epi32(255), c), s);
    __m256i d = _mm256_mullo_epi32(_mm256_sub_epi32(mag, _mm256_set1_epi32(192)), b);
    d = _mm256_srai_epi32(_mm256_add_epi32(_mm256_slli_epi32(d, 1), _mm256_set1_epi32(32)), 6);
    d = _mm256_xor_si256(_mm256_add_epi32(d, _mm256_set1_epi32(SBP_ONE)), s);
    return _mm256_andnot_si256(_mm256_cmpeq_epi32(c, _mm256_setzero_si256()), d);
}

/* Entries of x that meet a block. */
typedef struct { const sbp_pos *at; int n; } x_part;

/* blk_dot of one block with eight rows. */
static inline __m256i block8(const uint8_t *c, __m256i b, x_part x) {
    __m256i a = _mm256_setzero_si256();
    /* A code is at most two scales from 1.0; past room its word is settled. */
    int wide = _mm256_movemask_epi8(_mm256_cmpgt_epi32(b, _mm256_set1_epi32(room / 2)));
    for (int i = 0; i < x.n; i++) {
        __m256i w = lift8(_mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(c + i * 8))), b);
        if (wide) w = shift8(w, _mm256_setzero_si256());
        a = add8(a, mul8(w, x.at[i]));
    }
    return a;
}

static inline __m256i load8(const sbp_pos *x) { return _mm256_loadu_si256((const __m256i *)x); }

/* dot of the eight rows of group g; out holds the starting words. */
static void group_dot(const sbp_product *p, size_t g, sbp_pos *out) {
    const sbp_mat *m = p->m;
    __m256i a = load8(out), r = bscale8(m->row + g * SBP_LANES);
    for (int j = 0; j < m->nblk; j++) {
        size_t blk = g * m->nblk + j;
        __m256i b = bscale8(m->base + blk * SBP_LANES), sh = shifts8(m->shift + blk * SBP_LANES, r);
        __m256i d = block8(m->codes + blk * m->blk * SBP_LANES, b, (x_part){p->x->at + j * m->blk, m->blk});
        a = add8(a, shift8(d, _mm256_add_epi32(sh, _mm256_set1_epi32(p->x->shift[j]))));
    }
    _mm256_storeu_si256((__m256i *)out, a);
}

/* Eight columns of a blend, from column i. */
static void mix8(const sbp_blend *b, int i, sbp_pos *out) {
    __m256i a = _mm256_setzero_si256();
    for (int t = 0; t < b->n; t++) a = add8(a, mul8(load8(b->v + (size_t)t * b->d + i), b->weight[t]));
    _mm256_storeu_si256((__m256i *)out, a);
}

#if defined(SBP_PAIRS)
/* The steps above on sixteen lanes. */
static inline __m512i mag16(__m512i w) { return _mm512_xor_si512(w, _mm512_srai_epi32(w, 31)); }
static inline __mmask16 on16(__m512i mag) { return _mm512_cmpgt_epi32_mask(mag, _mm512_set1_epi32(SBP_ONE - SBP_SPAN - 1)); }

static inline __m512i settle16(__m512i m, __mmask16 live) {
    __m512i far = _mm512_abs_epi32(_mm512_sub_epi32(m, _mm512_set1_epi32(SBP_ONE)));
    __mmask16 lanes = _mm512_mask_cmpgt_epi32_mask(live, far, _mm512_set1_epi32(room));
    if (__builtin_expect(!lanes, 1)) return m;
    int32_t v[2 * SBP_LANES];
    _mm512_storeu_si512((void *)v, m);
    for (int i = 0; i < 2 * SBP_LANES; i++)
        if (lanes >> i & 1) v[i] = sbp_mag(settled(1, (int64_t)v[i] - SBP_ONE));
    return _mm512_loadu_si512((const void *)v);
}

static inline __m512i words16(__m512i m, __m512i side) { return _mm512_maskz_mov_epi32(on16(m), _mm512_xor_si512(m, side)); }

static inline __m512i add16(__m512i a, __m512i b) {
    __m512i ma = mag16(a), mb = mag16(b), hi = _mm512_max_epi32(ma, mb);
    __m512i g = _mm512_abs_epi32(_mm512_sub_epi32(ma, mb));
    g = _mm512_min_epi32(g, _mm512_set1_epi32(GAPS - 1));
    __m512i opp = _mm512_and_si512(_mm512_srai_epi32(_mm512_xor_si512(a, b), 31), _mm512_set1_epi32(GAPS));
    __m512i c = _mm512_i32gather_epi32(_mm512_add_epi32(g, opp), corr, 4);
    __m512i m = _mm512_max_epi32(_mm512_add_epi32(hi, c), _mm512_setzero_si512());
    __m512i far = _mm512_mask_blend_epi32(_mm512_cmpgt_epi32_mask(mb, ma), a, b);
    return words16(settle16(m, on16(_mm512_min_epi32(ma, mb))), _mm512_srai_epi32(far, 31));
}

static inline __m512i move16(__m512i a, __m512i by, __m512i side) {
    __m512i mag = mag16(a);
    __mmask16 live = on16(mag);
    __m512i m = _mm512_maskz_mov_epi32(live, _mm512_max_epi32(_mm512_add_epi32(mag, by), _mm512_setzero_si512()));
    return words16(settle16(m, live), _mm512_xor_si512(_mm512_srai_epi32(a, 31), side));
}

static inline __m512i mul16(__m512i a, sbp_pos x) {
    if (sbp_is_zero(x)) return _mm512_setzero_si512();
    return move16(a, _mm512_set1_epi32(sbp_log(x)), _mm512_set1_epi32(x.at >> 31));
}

static inline __m512i shift16(__m512i a, __m512i by) { return move16(a, by, _mm512_setzero_si512()); }

static inline __m512i lift16(__m512i c, __m512i b) {
    __mmask16 s = _mm512_cmpgt_epi32_mask(_mm512_set1_epi32(128), c);
    __m512i mag = _mm512_mask_sub_epi32(c, s, _mm512_set1_epi32(255), c);
    __m512i d = _mm512_mullo_epi32(_mm512_sub_epi32(mag, _mm512_set1_epi32(192)), b);
    d = _mm512_srai_epi32(_mm512_add_epi32(_mm512_slli_epi32(d, 1), _mm512_set1_epi32(32)), 6);
    d = _mm512_add_epi32(d, _mm512_set1_epi32(SBP_ONE));
    d = _mm512_mask_xor_epi32(d, s, d, _mm512_set1_epi32(-1));
    return _mm512_maskz_mov_epi32(_mm512_test_epi32_mask(c, c), d);
}

/* blk_dot of one block with the rows of two groups, codes at c and at e. */
static inline __m512i block16(const uint8_t *c, const uint8_t *e, __m512i b, x_part x) {
    __m512i a = _mm512_setzero_si512();
    __mmask16 wide = _mm512_cmpgt_epi32_mask(b, _mm512_set1_epi32(room / 2));
    for (int i = 0; i < x.n; i++) {
        __m512i w = lift16(_mm512_cvtepu8_epi32(bytes16(c + i * 8, e + i * 8)), b);
        if (wide) w = shift16(w, _mm512_setzero_si512());
        a = add16(a, mul16(w, x.at[i]));
    }
    return a;
}

/* dot of groups g and g + 1; out holds their sixteen starting words. */
static void pair_dot(const sbp_product *p, size_t g, sbp_pos *out) {
    const sbp_mat *m = p->m;
    const size_t next = (size_t)m->nblk;
    __m512i a = _mm512_loadu_si512((const void *)out);
    __m512i r = bscale16(m->row + g * SBP_LANES, m->row + (g + 1) * SBP_LANES);
    for (int j = 0; j < m->nblk; j++) {
        size_t blk = g * m->nblk + j;
        const uint8_t *base = m->base + blk * SBP_LANES, *code = m->codes + blk * m->blk * SBP_LANES;
        const uint16_t *shift = m->shift + blk * SBP_LANES;
        __m512i b = bscale16(base, base + next * SBP_LANES);
        __m512i sh = shifts16(shift, shift + next * SBP_LANES, r);
        __m512i d = block16(code, code + next * m->blk * SBP_LANES, b, (x_part){p->x->at + j * m->blk, m->blk});
        a = add16(a, shift16(d, _mm512_add_epi32(sh, _mm512_set1_epi32(p->x->shift[j]))));
    }
    _mm512_storeu_si512((void *)out, a);
}

/* Sixteen columns of a blend, from column i. */
static void mix16(const sbp_blend *b, int i, sbp_pos *out) {
    __m512i a = _mm512_setzero_si512();
    for (int t = 0; t < b->n; t++)
        a = add16(a, mul16(_mm512_loadu_si512((const void *)(b->v + (size_t)t * b->d + i)), b->weight[t]));
    _mm512_storeu_si512((void *)out, a);
}
#endif
#else
/* dot of the eight rows of group g, one at a time. */
static void group_dot(const sbp_product *p, size_t g, sbp_pos *out) {
    const sbp_mat *m = p->m;
    for (int k = 0; k < SBP_LANES * m->nblk; k++) {
        int lane = k / m->nblk, j = k % m->nblk;
        size_t blk = g * m->nblk + j, h = blk * SBP_LANES + lane;
        int64_t b = sx_bscale(m->base[h]), s = sx_shift_at(sx_bscale(m->row[g * SBP_LANES + lane]), m->shift[h]);
        sbp_pos a = SBP_ZERO_WORD;
        for (int i = 0; i < m->blk; i++) {
            sbp_pos w = sbp_from_word(sx_lift(sx_sbp8(), b, m->codes[(blk * m->blk + i) * SBP_LANES + lane]));
            a = sbp_add(a, sbp_mul(w, p->x->at[j * m->blk + i]));
        }
        out[lane] = sbp_add(out[lane], sbp_shift(a, (int32_t)s + p->x->shift[j]));
    }
}
#endif

/* One column of a blend. */
static sbp_pos mix1(const sbp_blend *b, int i) {
    sbp_pos a = SBP_ZERO_WORD;
    for (int t = 0; t < b->n; t++) a = sbp_add(a, sbp_mul(b->weight[t], b->v[(size_t)t * b->d + i]));
    return a;
}

void sbp_mix(const sbp_blend *b, sbp_pos *out) {
    int i = 0;
#if defined(SBP_PAIRS)
    for (; i + 2 * SBP_LANES <= b->d; i += 2 * SBP_LANES) mix16(b, i, out + i);
#endif
#if defined(__AVX2__)
    for (; i + SBP_LANES <= b->d; i += SBP_LANES) mix8(b, i, out + i);
#endif
    for (; i < b->d; i++) out[i] = mix1(b, i);
}

/* ---- SBP8 rows by the sum about the sign mirror: mdot (P12I) ---- */

sbp_pos sbp_settle_back(const sbp_brought *b, int64_t top, sbp_back k) {
    return b->n ? settled(k.up, sx_back_pos(top, k.at, b->j)) : SBP_ZERO_WORD;
}

sbp_pos sbp_switch_back(int64_t top, sbp_word a) {
    sbp_brought b = sbp_bring(a.on ? z_abs(sx_anum(sx_sbp16(), a)) : 0);
    int64_t at = 0;
    for (int i = 0; i < 16 && b.n; i++) at = z_max(-sx_reach(), z_min(sx_reach(), b.m - sx_gap() - sx_delta(at)));
    return sbp_settle_back(&b, top, (sbp_back){sx_up16(a.c), at});
}

/* One row of an SBP8 product. */
typedef struct { const sbp_product *p; size_t g; int lane; } one_row;
/* A block of it: codes eight bytes apart, and the row's shift and scale there. */
typedef struct { const uint8_t *code; int64_t shift, b; } one_block;

static one_block block_of(const one_row *r, int j) {
    const sbp_mat *m = r->p->m;
    size_t blk = r->g * m->nblk + j, h = blk * SBP_LANES + r->lane;
    int64_t s = sx_shift_at(sx_bscale(m->row[r->g * SBP_LANES + r->lane]), m->shift[h]);
    return (one_block){m->codes + blk * m->blk * SBP_LANES + r->lane, s, sx_bscale(m->base[h])};
}

/* row_top: the highest position a product, or the starting word, can have. */
static int64_t row_top(const one_row *r, sbp_pos a0) {
    int64_t top = sbp_is_zero(a0) ? INT64_MIN : sbp_log(a0);
    for (int j = 0; j < r->p->m->nblk; j++) {
        one_block w = block_of(r, j);
        int any = 0;
        for (int i = 0; i < r->p->m->blk; i++) any |= w.code[i * SBP_LANES];
        if (any && r->p->x->top[j] != SBP_EMPTY) top = z_max(top, sx_top_of(sx_sbp8(), w.shift, w.b) + r->p->x->top[j]);
    }
    return top == INT64_MIN ? 0 : top;
}

static sbp_pos row_mdot(const one_row *r, sbp_pos a0) {
    int64_t top = row_top(r, a0);
    sbp_word a = sbp_is_zero(a0) ? sx_zero() : sbp_switched(sbp_up(a0), sbp_log(a0) - top);
    for (int j = 0; j < r->p->m->nblk; j++) {
        one_block w = block_of(r, j);
        int64_t from = top - (w.shift + r->p->x->shift[j]);
        for (int i = 0; i < r->p->m->blk; i++) {
            sbp_pos p = sbp_mul(sbp_from_word(sx_lift(sx_sbp8(), w.b, w.code[i * SBP_LANES])), r->p->x->at[j * r->p->m->blk + i]);
            if (!sbp_is_zero(p)) a = sx_acc_add(sx_sbp16(), a, sbp_switched(sbp_up(p), sbp_log(p) - from));
        }
    }
    return sbp_switch_back(top, a);
}

static void group_mdot(const sbp_product *p, size_t g, sbp_pos *out) {
    for (int lane = 0; lane < SBP_LANES; lane++) out[lane] = row_mdot(&(one_row){p, g, lane}, out[lane]);
}

/* The rows of group g; out is the product's, and holds the starting words. */
typedef void (*group_fn)(const sbp_product *, size_t, sbp_pos *);

/* Two groups at a time on sixteen lanes, where there is a way to; or NULL. */
static group_fn pair_of(const sbp_product *p) {
#if defined(SBP_PAIRS)
    return p->m->bits == 4 ? sbp_pair_csum : p->sum == SBP_SUM_MIRROR ? NULL : pair_dot;
#else
    (void)p;
    return NULL;
#endif
}

/* Groups in one piece of work: 2 with a pair, else 1. */
static int step_of(const sbp_product *p) { return pair_of(p) ? 2 : 1; }

/* The rows of piece q, groups q * step on; out is the product's, and holds
   the starting words. A last group alone takes eight lanes. */
static void group_gemv(const sbp_product *p, int q, int step, sbp_pos *out) {
    const sbp_mat *m = p->m;
    sbp_pos r[2 * SBP_LANES] = {{0}};
    int g = q * step, two = step == 2 && g + 1 < m->groups, from = g * SBP_LANES, most = two ? 2 * SBP_LANES : SBP_LANES;
    int n = m->rows - from < most ? m->rows - from : most;
    memcpy(r, out + from, (size_t)n * sizeof *r);
    (two ? pair_of(p) : m->bits == 4 ? sbp_group_csum : p->sum == SBP_SUM_MIRROR ? group_mdot : group_dot)(p, (size_t)g, r);
    memcpy(out + from, r, (size_t)n * sizeof *r);
}

void sbp_gemv(const sbp_product *p, sbp_pos *out) {
    const int step = step_of(p), pieces = (p->m->groups + step - 1) / step;
#pragma omp parallel for schedule(static) if ((int64_t)p->m->rows * p->m->cols > 65536)
    for (int q = 0; q < pieces; q++) group_gemv(p, q, step, out);
}

/* ---- many vectors ---- */

/* Vectors packed side by side, n packs of them for the first upto. Every pack
   but the last holds wide vectors. */
typedef struct { sbp_wide *by; int n, upto, wide; } packs;

static void drop_packs(packs *t) {
    for (int k = 0; t->by && k < t->n; k++) { free(t->by[k].far); free(t->by[k].top); }
    free(t->by);
    *t = (packs){0};
}

#if defined(__AVX2__)
/* SBP4's vectors, in packs of SBP_WIDE_MAX. A last pack of four or more is
   filled up with zeros, in a pack of SBP_WIDE where they fit one; fewer than
   four stay as they are. */
static int pack(packs *t, const sbp_many *p) {
    size_t nblk = (size_t)p->m->nblk, cols = nblk * p->m->blk;
    const int wide = SBP_WIDE_MAX;
    int full = p->m->bits == 4 ? p->n / wide : 0, rest = p->m->bits == 4 ? p->n - full * wide : 0;
    int last = rest < 4 ? 0 : rest > SBP_WIDE ? wide : SBP_WIDE, n = full + (last > 0), all = full * wide + last;
    *t = (packs){NULL, n, all < p->n ? all : p->n, wide};
    int bad = n && !(t->by = sbp_grab((size_t)n, sizeof *t->by));
    for (int k = 0; k < n && !bad; k++) {
        int w = k < full ? wide : last;
        t->by[k] = (sbp_wide){sbp_grab(cols * w, sizeof(int16_t)), sbp_grab(nblk * w, sizeof(int32_t)), (int)nblk, w};
        bad = !t->by[k].far || !t->by[k].top;
    }
    if (bad) { drop_packs(t); return -1; }
#pragma omp parallel for schedule(static)
    for (int i = 0; i < all; i++) {
        const sbp_wide *to = &t->by[i / wide];
        int at = i % wide, w = to->wide;
        for (size_t c = 0; c < cols && i < p->n; c++) to->far[c * w + at] = p->x[i].far[c];
        for (size_t j = 0; j < nblk; j++) to->top[j * w + at] = i < p->n ? p->x[i].top[j] : SBP_EMPTY;
    }
    return 0;
}

/* One row with n vectors of a pack, whose outputs start at out. */
static void row_pack(const sbp_row4 *r, const sbp_wide *x, sbp_pos *out, int n) {
    size_t d = (size_t)r->m->rows;
    sbp_pos y[SBP_WIDE_MAX] = {{0}};
    for (int i = 0; i < n; i++) y[i] = out[i * d + r->row];
    sbp_row_wide(r, x, y);
    for (int i = 0; i < n; i++) out[i * d + r->row] = y[i];
}

static void group_packs(const sbp_row4 *r, const packs *t, sbp_pos *out) {
    if (t->n) sbp_heads(r->m, (size_t)(r->row / SBP_LANES), (sbp_head *)r->head);
    for (int k = 0; k < t->n * SBP_LANES; k++) {
        int p = k / SBP_LANES, row = r->row + k % SBP_LANES, first = p * t->wide, n = t->upto - first;
        if (row < r->m->rows)
            row_pack(&(sbp_row4){r->m, r->head, row}, &t->by[p], out + (size_t)first * r->m->rows, n < t->by[p].wide ? n : t->by[p].wide);
    }
}
#else
static int pack(packs *t, const sbp_many *p) { (void)p; *t = (packs){0}; return 0; }
static void group_packs(const sbp_row4 *r, const packs *t, sbp_pos *out) { (void)r; (void)t; (void)out; }
#endif

int sbp_gemm(const sbp_many *p, sbp_pos *out) {
    const sbp_mat *m = p->m;
    packs t;
    int bad = pack(&t, p);
    if (bad) return -1;
#pragma omp parallel reduction(| : bad)
    {
        sbp_head *head = sbp_grab((size_t)m->nblk, sizeof *head);
        bad |= !head;
        const int step = step_of(&(sbp_product){m, p->x, p->sum}), pieces = (m->groups + step - 1) / step;
#pragma omp for schedule(static)
        for (int q = 0; q < pieces; q++) {
            if (!head) continue;
            for (int g = q * step; g < (q + 1) * step && g < m->groups; g++) group_packs(&(sbp_row4){m, head, g * SBP_LANES}, &t, out);
            for (int i = t.upto; i < p->n; i++) group_gemv(&(sbp_product){m, &p->x[i], p->sum}, q, step, out + (size_t)i * m->rows);
        }
        free(head);
    }
    drop_packs(&t);
    return bad ? -1 : 0;
}

/* ---- nonlinears ---- */

/* total: positions add in pairs until one is left. */
static int64_t total(int64_t *l, int n) {
    while (n > 1) {
        int m = 0;
        for (int i = 0; i + 1 < n; i += 2) {
            int64_t g = z_abs(l[i] - l[i + 1]);
            l[m++] = z_max(l[i], l[i + 1]) + z_max(0, corr[g < GAPS ? g : GAPS - 1]);
        }
        if (n & 1) l[m++] = l[n - 1];
        n = m;
    }
    return n ? l[0] : 0;
}

int sbp_norm(sbp_pos *x, int n) {
    int64_t *l = sbp_grab(n, sizeof *l);
    int k = 0;
    if (!l) return -1;
    for (int i = 0; i < n; i++)
        if (!sbp_is_zero(x[i])) l[k++] = 2 * (int64_t)sbp_log(x[i]);
    if (k) {
        int32_t h = (int32_t)sx_rms_pos(total(l, k), n);
        for (int i = 0; i < n; i++) x[i] = sbp_shift(x[i], -h);
    }
    free(l);
    return 0;
}

/* A word above the mirror at position p. */
static sbp_pos above(int64_t p) { return settled(1, p); }

/* logp at 1 / 1 is minus the distance from the largest, less the total. */
int sbp_logsoft(sbp_pos temp, sbp_pos *x, int n) {
    int64_t top = INT64_MIN, *l = sbp_grab(n, 2 * sizeof *l), *sum = l + n;
    if (!l) return -1;
    for (int i = 0; i < n; i++) {
        l[i] = wnum(sbp_mul(temp, x[i]));
        top = z_max(top, l[i]);
    }
    for (int i = 0; i < n; i++) sum[i] = l[i] = -sx_rdiv(top - l[i], 1);
    int64_t t = total(sum, n);
    for (int i = 0; i < n; i++) x[i] = above(l[i] - t);
    free(l);
    return 0;
}

/* The numbers of up to most words, the one farthest up the line first. */
typedef struct { int *at, n, most; } front;

/* A step of top_k: word i of x goes after its equals. Farther up is a larger at. */
static void offer(front *f, const sbp_pos *x, int i) {
    int j = f->n;
    while (j > 0 && x[i].at > x[f->at[j - 1]].at) j--;
    if (j >= f->most) return;
    if (f->n < f->most) f->n++;
    memmove(f->at + j + 1, f->at + j, (size_t)(f->n - j - 1) * sizeof *f->at);
    f->at[j] = i;
}

int sbp_route(sbp_choice c, sbp_pos *x, int n) {
    front f = {sbp_grab(c.k, sizeof *f.at), 0, c.k};
    sbp_pos *p = sbp_grab(n, sizeof *p), one = sbp_put(1, 0);
    int bad = !f.at || !p;
    for (int i = 0; i < n && !bad; i++) offer(&f, x, i);
    for (int i = 0; i < f.n && c.own; i++) p[i] = x[f.at[i]];
    if (!bad) bad = c.own ? sbp_logsoft(one, p, f.n) : sbp_logsoft(one, x, n);
    for (int i = 0; i < f.n && !c.own; i++) p[i] = x[f.at[i]];
    for (int i = 0; i < n && !bad; i++) x[i] = SBP_ZERO_WORD;
    for (int i = 0; i < f.n && !bad; i++) x[f.at[i]] = p[i];
    free(f.at);
    free(p);
    return bad ? -1 : 0;
}

sbp_pos sbp_silu(sbp_pos a) { return sbp_shift(a, (int32_t)sx_logsig16(wnum(a))); }
sbp_pos sbp_gelu(sbp_pos a) { return sbp_shift(a, (int32_t)sx_gelu_pos(wnum(a))); }
sbp_pos sbp_gelu_tanh(sbp_pos a) { return sbp_shift(a, (int32_t)sx_gelut_pos(wnum(a))); }
sbp_pos sbp_tanh(sbp_pos a) {
    return sbp_is_zero(a) ? SBP_ZERO_WORD : settled(sbp_up(a), sx_tanh_pos(sbp_log(a)));
}
sbp_pos sbp_sigmoid(sbp_pos a) { return above(sx_logsig16(wnum(a))); }
sbp_pos sbp_relu(sbp_pos a) { return sbp_up(a) ? a : SBP_ZERO_WORD; }
sbp_pos sbp_exp(sbp_pos a) { return above(wnum(a)); }
sbp_pos sbp_softplus(sbp_pos a) { return above(sx_soft_pos(wnum(a))); }

int sbp_center(sbp_pos *x, int n) {
    if (n < 1) return 0;
    sbp_pos *t = sbp_grab(n, sizeof *t);
    if (!t) return -1;
    memcpy(t, x, (size_t)n * sizeof *t);
    for (int k = n; k > 1; k = (k + 1) / 2) {
        for (int i = 0; i + 1 < k; i += 2) t[i / 2] = sbp_add(t[i], t[i + 1]);
        if (k & 1) t[k / 2] = t[k - 1];
    }
    sbp_pos mean = sbp_neg(sbp_shift(t[0], -(int32_t)sx_ln16(n * sx_q11())));
    for (int i = 0; i < n; i++) x[i] = sbp_add(x[i], mean);
    free(t);
    return 0;
}

sbp_pos sbp_state_step(const sbp_drive *k, sbp_pos s) {
    sbp_pos decay = sbp_exp(sbp_neg(sbp_mul(k->a, k->dt)));
    return sbp_add(sbp_mul(decay, s), sbp_mul(sbp_mul(k->dt, k->b), k->x));
}

sbp_pos sbp_axpby(const sbp_pos k[2], sbp_pos x, sbp_pos e) {
    return sbp_add(sbp_mul(k[0], x), sbp_mul(k[1], e));
}
