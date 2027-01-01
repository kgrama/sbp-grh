/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_ops.h"
#include "sbp_line8.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__AVX2__)
#include <immintrin.h>
#endif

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

static void *grab(size_t n, size_t size) {
    void *p = calloc(n ? n : 1, size);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(1); }
    return p;
}

/* ---- storage ---- */

static size_t col_bytes(const sbp_mat *m) { return m->bits == 4 ? 4 : 8; }

size_t sbp_mat_bytes(const sbp_mat *m) {
    return (size_t)m->groups * m->nblk * SBP_BLK * col_bytes(m);
}

void sbp_mat_alloc(sbp_mat *m, int bits, int rows, int cols) {
    *m = (sbp_mat){.bits = bits, .rows = rows, .cols = cols};
    m->nblk = (cols + SBP_BLK - 1) / SBP_BLK;
    m->groups = (rows + SBP_LANES - 1) / SBP_LANES;
    size_t blocks = (size_t)m->groups * m->nblk * SBP_LANES;
    m->codes = grab(sbp_mat_bytes(m), 1);
    m->base = grab(blocks, sizeof *m->base);
    m->shift = grab(blocks, sizeof *m->shift);
    m->row = grab((size_t)m->groups * SBP_LANES, 1);
}

void sbp_mat_free(sbp_mat *m) {
    free(m->codes); free(m->base); free(m->shift); free(m->row);
    *m = (sbp_mat){0};
}

void sbp_vec_alloc(sbp_vec *v, int n) {
    *v = (sbp_vec){.n = n, .nblk = (n + SBP_BLK - 1) / SBP_BLK};
    v->at = grab((size_t)v->nblk * SBP_BLK, sizeof *v->at);
    v->code = grab((size_t)v->nblk * SBP_BLK, 1);
    v->shift = grab(v->nblk, sizeof *v->shift);
    v->far = grab((size_t)v->nblk * SBP_BLK, sizeof *v->far);
    v->top = grab(v->nblk, sizeof *v->top);
    v->base = grab(v->nblk, sizeof *v->base);
}

void sbp_vec_free(sbp_vec *v) {
    free(v->at); free(v->code); free(v->shift); free(v->base); free(v->far); free(v->top);
    *v = (sbp_vec){0};
}

/* ---- one word ---- */

/* The displacement a word at p reads back: past the room its base is raised
   and p is rounded. */
static int32_t reread(int32_t p) {
    if (p < -SBP_ONE / 2) return p;
    sbp_word w = sx_wput(true, p);
    return (int32_t)sx_disp16(w.c, w.b);
}
static inline int32_t settle(int32_t p) { return p > room || p < -room ? reread(p) : p; }
static inline sbp_pos settled(int up, int64_t p) { return sbp_put(up, p < -SBP_ONE ? -SBP_ONE : settle((int32_t)p)); }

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
    return settled((a.at ^ b.at) >= 0, sbp_log(a) + sbp_log(b));
}

sbp_pos sbp_shift(sbp_pos a, int32_t by) {
    return sbp_is_zero(a) ? a : settled(sbp_up(a), sbp_log(a) + by);
}

/* wnum */
static int64_t wnum(sbp_pos a) {
    if (sbp_is_zero(a)) return 0;
    return sbp_up(a) ? sx_unlog(sbp_log(a)) : -sx_unlog(sbp_log(a));
}

sbp_pos sbp_silu(sbp_pos a) { return sbp_shift(a, (int32_t)sx_logsig16(wnum(a))); }

/* ---- blocks ---- */

typedef struct { int32_t base, shift; } blk_head;

static int holds(sbp_fmt f, int64_t top, const sbp_pos *w, int n, int beta) {
    int64_t b = sx_bscale(beta), s = sx_shift_of(f, b, top);
    for (int i = 0; i < n; i++)
        if (!sbp_is_zero(w[i]) && sx_outside(f, b, sbp_log(w[i]) - s)) return 0;
    return 1;
}

/* seek: the lowest base that holds every entry. */
static int base_all(sbp_fmt f, int64_t top, const sbp_pos *w, int n) {
    int a = 1;
    for (int step = 128; step; step /= 2)
        if (a + step <= 252 && !holds(f, top, w, n, a + step)) a += step;
    return a + 1;
}

/* An entry w divided by the block's largest: its position d and its span at. */
typedef struct { int64_t d, at; sbp_pos w; } blk_part;

/* SBP4 codes of a divided block at a base by ncode. Returns near_err, or
   stops once it is no less than most. */
static int64_t near_codes(int beta, const blk_part *w, int n, int64_t most, uint8_t *code) {
    sbp_fmt f = sx_sbp4();
    int64_t b = sx_bscale(beta), stand[16], err = 0;
    for (int q = 8; q < 15; q++) stand[q] = stand[15 - q] = sx_span(sx_line_disp(f, q, b));
    for (int i = 0; i < n && err < most; i++) {
        if (sbp_is_zero(w[i].w)) { code[i] = 0; continue; }
        int64_t q = sx_rim_code(f, b, sbp_up(w[i].w), w[i].d);
        int zero = 2 * w[i].at < stand[q];
        int64_t r = w[i].at - (zero ? 0 : stand[q]);
        code[i] = zero ? 0 : (uint8_t)q;
        err += r * r;
    }
    return err;
}

/* quant_near: divide by the largest entry, at top, then the least base. */
static blk_head block_near(int64_t top, const sbp_pos *w, int n, uint8_t *code) {
    blk_part part[SBP_BLK];
    int64_t best = INT64_MAX;
    int beta = 2;
    for (int i = 0; i < n; i++) {
        int64_t d = sx_divide(top, sbp_log(w[i]));
        part[i] = (blk_part){d, sbp_is_zero(w[i]) ? 0 : sx_span(d), w[i]};
    }
    for (int c = 2; c <= 253; c++) {
        int64_t e = near_codes(c, part, n, best, code);
        if (e < best) { best = e; beta = c; }
    }
    near_codes(beta, part, n, INT64_MAX, code);
    return (blk_head){beta, (int32_t)top};
}

/* One block of up to SBP_BLK words: quant_near for SBP4, quant for SBP8. */
static blk_head quant_block(sbp_fmt f, const sbp_pos *w, int n, uint8_t *code) {
    int64_t top = INT64_MIN;
    for (int i = 0; i < n; i++)
        if (!sbp_is_zero(w[i])) top = z_max(top, sbp_log(w[i]));
    if (top == INT64_MIN) {
        memset(code, 0, n);
        return (blk_head){128, 0};
    }
    if (f.i + f.l == 4) return block_near(top, w, n, code);
    int beta = base_all(f, top, w, n);
    int64_t b = sx_bscale(beta), s = sx_shift_of(f, b, top);
    for (int i = 0; i < n; i++)
        code[i] = sbp_is_zero(w[i]) ? 0 : (uint8_t)sx_enc_code(f, b, sbp_up(w[i]), sbp_log(w[i]) - s);
    return (blk_head){beta, (int32_t)s};
}

static int shifts_fit(const int32_t *s, int n, int beta) {
    int64_t b = sx_bscale(beta);
    for (int i = 0; i < n; i++)
        if (sx_outside(sx_sbp16(), b, s[i])) return 0;
    return 1;
}

/* keep_row: the shifts of a row as words in the lowest base that holds them. */
static void keep_shifts(sbp_mat *m, int row, const int32_t *s) {
    int a = 1;
    for (int step = 128; step; step /= 2)
        if (a + step <= 252 && !shifts_fit(s, m->nblk, a + step)) a += step;
    m->row[row] = (uint8_t)(a + 1);
    uint16_t *to = m->shift + (size_t)(row / SBP_LANES) * m->nblk * SBP_LANES + row % SBP_LANES;
    for (int j = 0; j < m->nblk; j++) to[j * SBP_LANES] = (uint16_t)sx_shift_code(sx_bscale(a + 1), s[j]);
}

void sbp_mat_set_row(sbp_mat *m, int row, const sbp_pos *w) {
    int32_t *shift = grab(m->nblk, sizeof *shift);
    sbp_fmt f = m->bits == 4 ? sx_sbp4() : sx_sbp8();
    size_t cb = col_bytes(m), g = row / SBP_LANES, lane = row % SBP_LANES;
    for (int j = 0; j < m->nblk; j++) {
        uint8_t code[SBP_BLK] = {0};
        int from = j * SBP_BLK, n = m->cols - from < SBP_BLK ? m->cols - from : SBP_BLK;
        size_t blk = g * m->nblk + j;
        blk_head h = quant_block(f, w + from, n, code);
        m->base[blk * SBP_LANES + lane] = (uint8_t)h.base;
        shift[j] = h.shift;
        uint8_t *dst = m->codes + blk * SBP_BLK * cb;
        for (int i = 0; i < SBP_BLK; i++, dst += cb) {
            if (m->bits == 8) dst[lane] = code[i];
            else dst[lane / 2] = lane & 1 ? (dst[lane / 2] & 0x0F) | code[i] << 4
                                          : (dst[lane / 2] & 0xF0) | code[i];
        }
    }
    keep_shifts(m, row, shift);
    free(shift);
}

static inline int code_at(const sbp_mat *m, size_t blk, int i, int lane) {
    const uint8_t *c = m->codes + (blk * SBP_BLK + i) * col_bytes(m);
    return m->bits == 8 ? c[lane] : c[lane / 2] >> (lane & 1 ? 4 : 0) & 15;
}

void sbp_mat_get_row(const sbp_mat *m, int row, sbp_pos *out) {
    sbp_fmt f = m->bits == 4 ? sx_sbp4() : sx_sbp8();
    int lane = row % SBP_LANES;
    int64_t r = sx_bscale(m->row[row]);
    for (int i = 0; i < m->cols; i++) {
        size_t blk = (size_t)(row / SBP_LANES) * m->nblk + i / SBP_BLK, h = blk * SBP_LANES + lane;
        out[i] = sbp_from_word(sx_lift_at(f, sx_shift_at(r, m->shift[h]), sx_bscale(m->base[h]), code_at(m, blk, i % SBP_BLK, lane)));
    }
}

void sbp_quant8(sbp_vec *v, const sbp_pos *x, int n) {
    sbp_fmt f = sx_sbp8();
    v->n = n;
    v->nblk = (n + SBP_BLK - 1) / SBP_BLK;
    for (int j = 0; j < v->nblk; j++) {
        int from = j * SBP_BLK, len = n - from < SBP_BLK ? n - from : SBP_BLK;
        uint8_t *code = v->code + from;
        memset(code, 0, SBP_BLK);
        blk_head h = quant_block(f, x + from, len, code);
        v->base[j] = (uint8_t)h.base;
        v->shift[j] = h.shift;
        int64_t b = sx_bscale(h.base);
        int any = 0;
        for (int i = 0; i < SBP_BLK; i++) {
            v->at[from + i] = sbp_from_word(sx_lift(f, b, code[i]));
            v->far[from + i] = (int32_t)sx_x_far(b, code[i]);
            any |= code[i];
        }
        v->top[j] = any ? (int32_t)sx_top_of(f, h.shift, b) : SBP_EMPTY;
    }
}

void sbp_unquant8(const sbp_vec *v, sbp_pos *out) {
    for (int i = 0; i < v->n; i++) {
        int j = i / SBP_BLK;
        out[i] = sbp_from_word(sx_lift_at(sx_sbp8(), v->shift[j], sx_bscale(v->base[j]), v->code[i]));
    }
}

/* ---- rows times a vector ---- */

#if defined(__AVX2__)
/* Eight words are eight positions about the sign mirror. */
static inline __m256i mag8(__m256i w) { return _mm256_xor_si256(w, _mm256_srai_epi32(w, 31)); }

/* settle on eight distances from the mirror, in the lanes that are not zero. */
static inline __m256i settle8(__m256i m, __m256i live) {
    __m256i far = _mm256_abs_epi32(_mm256_sub_epi32(m, _mm256_set1_epi32(SBP_ONE)));
    far = _mm256_cmpgt_epi32(far, _mm256_set1_epi32(room));
    far = _mm256_and_si256(far, _mm256_cmpgt_epi32(live, _mm256_set1_epi32(SBP_ONE / 2)));
    if (__builtin_expect(_mm256_testz_si256(far, far), 1)) return m;
    int32_t v[8];
    _mm256_storeu_si256((__m256i *)v, m);
    int lanes = _mm256_movemask_ps(_mm256_castsi256_ps(far));
    for (int i = 0; i < 8; i++)
        if (lanes >> i & 1) v[i] = sbp_mag(settled(1, (int64_t)v[i] - SBP_ONE));
    return _mm256_loadu_si256((__m256i *)v);
}

/* sbp_add on eight pairs. */
static inline __m256i add8(__m256i a, __m256i b) {
    __m256i ma = mag8(a), mb = mag8(b), hi = _mm256_max_epi32(ma, mb);
    __m256i g = _mm256_abs_epi32(_mm256_sub_epi32(ma, mb));
    g = _mm256_min_epi32(g, _mm256_set1_epi32(GAPS - 1));
    __m256i opp = _mm256_and_si256(_mm256_srai_epi32(_mm256_xor_si256(a, b), 31), _mm256_set1_epi32(GAPS));
    __m256i c = _mm256_i32gather_epi32(corr, _mm256_add_epi32(g, opp), 4);
    __m256i m = _mm256_max_epi32(_mm256_add_epi32(hi, c), _mm256_setzero_si256());
    __m256i far = _mm256_blendv_epi8(a, b, _mm256_cmpgt_epi32(mb, ma));
    return _mm256_xor_si256(settle8(m, _mm256_min_epi32(ma, mb)), _mm256_srai_epi32(far, 31));
}

/* sbp_mul of eight words with one. */
static inline __m256i mul8(__m256i a, sbp_pos x) {
    __m256i m = _mm256_add_epi32(mag8(a), _mm256_set1_epi32(sbp_log(x)));
    m = _mm256_max_epi32(m, _mm256_setzero_si256());
    __m256i side = _mm256_srai_epi32(_mm256_xor_si256(a, _mm256_set1_epi32(x.at)), 31);
    return _mm256_xor_si256(settle8(m, m), side);
}

/* sbp_shift of eight words. */
static inline __m256i shift8(__m256i a, __m256i by) {
    __m256i m = _mm256_max_epi32(_mm256_add_epi32(mag8(a), by), _mm256_setzero_si256());
    return _mm256_xor_si256(settle8(m, m), _mm256_srai_epi32(a, 31));
}

/* lift on eight codes of SBP8. */
static inline __m256i lift8(__m256i c, __m256i b) {
    __m256i s = _mm256_cmpgt_epi32(_mm256_set1_epi32(128), c);
    __m256i mag = _mm256_blendv_epi8(c, _mm256_sub_epi32(_mm256_set1_epi32(255), c), s);
    __m256i d = _mm256_mullo_epi32(_mm256_sub_epi32(mag, _mm256_set1_epi32(192)), b);
    d = _mm256_srai_epi32(_mm256_add_epi32(_mm256_slli_epi32(d, 1), _mm256_set1_epi32(32)), 6);
    d = _mm256_xor_si256(_mm256_add_epi32(d, _mm256_set1_epi32(SBP_ONE)), s);
    return _mm256_andnot_si256(_mm256_cmpeq_epi32(c, _mm256_setzero_si256()), d);
}

/* blk_dot of one block with eight rows. */
static inline __m256i block8(const uint8_t *c, __m256i b, const sbp_pos *x) {
    __m256i a = _mm256_setzero_si256();
    /* A code is at most two scales from 1.0; past room its word is settled. */
    int wide = _mm256_movemask_epi8(_mm256_cmpgt_epi32(b, _mm256_set1_epi32(room / 2)));
    for (int i = 0; i < SBP_BLK; i++) {
        __m256i w = lift8(_mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(c + i * 8))), b);
        if (wide) w = shift8(w, _mm256_setzero_si256());
        a = add8(a, mul8(w, x[i]));
    }
    return a;
}

static inline __m256i load8(const sbp_pos *x) { return _mm256_loadu_si256((const __m256i *)x); }

/* dot of eight rows; out holds the starting words. */
static void group_dot(const sbp_mat *m, size_t g, const sbp_vec *x, sbp_pos *out) {
    __m256i a = load8(out), r = bscale8(m->row + g * SBP_LANES);
    size_t step = SBP_BLK * col_bytes(m);
    for (int j = 0; j < m->nblk; j++) {
        size_t blk = g * m->nblk + j;
        __m256i b = bscale8(m->base + blk * SBP_LANES);
        __m256i sh = shifts8(m->shift + blk * SBP_LANES, r);
        __m256i d = block8(m->codes + blk * step, b, x->at + j * SBP_BLK);
        a = add8(a, shift8(d, _mm256_add_epi32(sh, _mm256_set1_epi32(x->shift[j]))));
    }
    _mm256_storeu_si256((__m256i *)out, a);
}

static void mix8(const sbp_pos *pr, const sbp_pos *v, int n, int d, sbp_pos *out) {
    __m256i a = _mm256_setzero_si256();
    for (int t = 0; t < n; t++) a = add8(a, mul8(load8(v + (size_t)t * d), pr[t]));
    _mm256_storeu_si256((__m256i *)out, a);
}
#else
/* dot of eight rows, one at a time. */
static void group_dot(const sbp_mat *m, size_t g, const sbp_vec *x, sbp_pos *out) {
    for (int k = 0; k < SBP_LANES * m->nblk; k++) {
        int lane = k / m->nblk, j = k % m->nblk;
        size_t blk = g * m->nblk + j, h = blk * SBP_LANES + lane;
        sbp_pos a = SBP_ZERO_WORD;
        int64_t b = sx_bscale(m->base[h]);
        for (int i = 0; i < SBP_BLK; i++) {
            sbp_pos w = sbp_from_word(sx_lift(sx_sbp8(), b, code_at(m, blk, i, lane)));
            a = sbp_add(a, sbp_mul(w, x->at[j * SBP_BLK + i]));
        }
        out[lane] = sbp_add(out[lane], sbp_shift(a, (int32_t)sx_shift_at(sx_bscale(m->row[g * SBP_LANES + lane]), m->shift[h]) + x->shift[j]));
    }
}

static void mix8(const sbp_pos *pr, const sbp_pos *v, int n, int d, sbp_pos *out) {
    for (int i = 0; i < 8; i++) {
        sbp_pos a = SBP_ZERO_WORD;
        for (int t = 0; t < n; t++) a = sbp_add(a, sbp_mul(pr[t], v[(size_t)t * d + i]));
        out[i] = a;
    }
}
#endif

/* ---- the sum about the sign mirror (P12I) ---- */

sbp_pos sbp_switch_back(int64_t top, sbp_word a) {
    int64_t n = a.on ? z_abs(sx_anum(sx_sbp16(), a)) : 0, j = sx_doublings(n), m = sx_brought(n, j), at = 0;
    if (!n) return SBP_ZERO_WORD;
    for (int i = 0; i < 16; i++) at = z_max(-sx_rEACH(), z_min(sx_rEACH(), m - sx_gAP() - sx_delta(at)));
    return settled(sx_up16(a.c), sx_back_pos(top, at, j));
}

/* Blocks with a code that is not zero, and the highest position of the row. */
static int64_t row_top(const sbp_mat *m, size_t g, int lane, const sbp_vec *x, sbp_pos a0) {
    sbp_fmt f = sx_sbp8();
    int64_t top = sbp_is_zero(a0) ? INT64_MIN : sbp_log(a0), r = sx_bscale(m->row[g * SBP_LANES + lane]);
    for (int j = 0; j < m->nblk; j++) {
        size_t blk = g * m->nblk + j, h = blk * SBP_LANES + lane;
        int w = 0, v = 0;
        for (int i = 0; i < SBP_BLK; i++) { w |= code_at(m, blk, i, lane); v |= x->code[j * SBP_BLK + i]; }
        if (w && v) top = z_max(top, sx_top_of(f, sx_shift_at(r, m->shift[h]), sx_bscale(m->base[h]))
                                  + sx_top_of(f, x->shift[j], sx_bscale(x->base[j])));
    }
    return top == INT64_MIN ? 0 : top;
}

/* mdot of one row. */
static sbp_pos row_mdot(const sbp_mat *m, size_t g, int lane, const sbp_vec *x, sbp_pos a0) {
    sbp_fmt f = sx_sbp8(), f16 = sx_sbp16();
    int64_t top = row_top(m, g, lane, x, a0), r = sx_bscale(m->row[g * SBP_LANES + lane]);
    sbp_word a = sbp_is_zero(a0) ? sx_zero() : sbp_switched(sbp_up(a0), sbp_log(a0) - top);
    for (int j = 0; j < m->nblk; j++) {
        size_t blk = g * m->nblk + j, h = blk * SBP_LANES + lane;
        int64_t from = top - (sx_shift_at(r, m->shift[h]) + x->shift[j]), b = sx_bscale(m->base[h]);
        sbp_pos at[256];
        for (int c = 0; c < 256; c++) at[c] = sbp_from_word(sx_lift(f, b, c));
        for (int i = 0; i < SBP_BLK; i++) {
            sbp_pos p = sbp_mul(at[code_at(m, blk, i, lane)], x->at[j * SBP_BLK + i]);
            if (!sbp_is_zero(p)) a = sx_acc_add(f16, a, sbp_switched(sbp_up(p), sbp_log(p) - from));
        }
    }
    return sbp_switch_back(top, a);
}

static void group_mdot(const sbp_mat *m, size_t g, const sbp_vec *x, sbp_pos *out) {
    for (int lane = 0; lane < SBP_LANES; lane++) out[lane] = row_mdot(m, g, lane, x, out[lane]);
}

void sbp_gemv(const sbp_mat *m, const sbp_vec *x, sbp_pos *out, sbp_sum sum) {
#pragma omp parallel for schedule(static) if ((int64_t)m->rows * m->cols > 65536)
    for (int g = 0; g < m->groups; g++) {
        sbp_pos r[SBP_LANES];
        int from = g * SBP_LANES, n = m->rows - from < SBP_LANES ? m->rows - from : SBP_LANES;
        for (int i = 0; i < SBP_LANES; i++) r[i] = i < n ? out[from + i] : SBP_ZERO_WORD;
        if (m->bits == 4) sbp_group_csum(m, g, x, r);
        else if (sum == SBP_SUM_MIRROR) group_mdot(m, g, x, r);
        else group_dot(m, g, x, r);
        for (int i = 0; i < n; i++) out[from + i] = sbp_is_zero(r[i]) ? SBP_ZERO_WORD : r[i];
    }
}

void sbp_mix(const sbp_pos *pr, const sbp_pos *v, int n, int d, sbp_pos *out) {
    int i = 0;
    for (; i + 8 <= d; i += 8) mix8(pr, v + i, n, d, out + i);
    for (; i < d; i++) {
        sbp_pos a = SBP_ZERO_WORD;
        for (int t = 0; t < n; t++) a = sbp_add(a, sbp_mul(pr[t], v[(size_t)t * d + i]));
        out[i] = a;
    }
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

void sbp_norm(sbp_pos *x, int n) {
    int64_t *l = grab(n, sizeof *l);
    int k = 0;
    for (int i = 0; i < n; i++)
        if (!sbp_is_zero(x[i])) l[k++] = 2 * (int64_t)sbp_log(x[i]);
    if (k) {
        int32_t h = (int32_t)sx_rms_pos(total(l, k), n);
        for (int i = 0; i < n; i++) x[i] = sbp_shift(x[i], -h);
    }
    free(l);
}

/* A word above the mirror at position p. */
static sbp_pos above(int64_t p) { return settled(1, p); }

void sbp_logsoft(sbp_pos temp, sbp_pos *x, int n, int64_t *tmp) {
    int64_t top = INT64_MIN;
    for (int i = 0; i < n; i++) {
        tmp[i] = wnum(sbp_mul(temp, x[i]));
        top = z_max(top, tmp[i]);
    }
    for (int i = 0; i < n; i++) tmp[i] = -sx_rdiv((top - tmp[i]) * 1, 1);
    for (int i = 0; i < n; i++) x[i] = sbp_put(1, tmp[i]);
    int64_t t = total(tmp, n);
    for (int i = 0; i < n; i++) x[i] = above(sbp_log(x[i]) - t);
}

sbp_pos sbp_gelu(sbp_pos a) { return sbp_shift(a, (int32_t)sx_gelu_pos(wnum(a))); }
sbp_pos sbp_sigmoid(sbp_pos a) { return above(sx_logsig16(wnum(a))); }
sbp_pos sbp_relu(sbp_pos a) { return sbp_up(a) ? a : SBP_ZERO_WORD; }
sbp_pos sbp_exp(sbp_pos a) { return above(wnum(a)); }
sbp_pos sbp_softplus(sbp_pos a) { return above(sx_soft_pos(wnum(a))); }

void sbp_center(sbp_pos *x, int n) {
    if (n < 1) return;
    sbp_pos *t = grab(n, sizeof *t);
    memcpy(t, x, (size_t)n * sizeof *t);
    for (int k = n; k > 1; k = (k + 1) / 2) {
        for (int i = 0; i + 1 < k; i += 2) t[i / 2] = sbp_add(t[i], t[i + 1]);
        if (k & 1) t[k / 2] = t[k - 1];
    }
    sbp_pos mean = sbp_neg(sbp_shift(t[0], -(int32_t)sx_ln16(n * sx_q11())));
    for (int i = 0; i < n; i++) x[i] = sbp_add(x[i], mean);
    free(t);
}

sbp_pos sbp_state_step(sbp_pos a, sbp_pos dt, sbp_pos b, sbp_pos x, sbp_pos s) {
    return sbp_add(sbp_mul(sbp_exp(sbp_neg(sbp_mul(a, dt))), s), sbp_mul(sbp_mul(dt, b), x));
}

sbp_pos sbp_axpby(sbp_pos k1, sbp_pos k2, sbp_pos x, sbp_pos e) {
    return sbp_add(sbp_mul(k1, x), sbp_mul(k2, e));
}
