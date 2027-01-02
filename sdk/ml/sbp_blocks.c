/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Matrices and operands as blocks of codes (P12G): room for them, and words to
   codes and back. */
#include <stdlib.h>
#include <string.h>

#include "sbp_line8.h"
#include "sbp_util.h"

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
                   .far = sbp_grab(all, sizeof *v->far), .pair = sbp_grab(all, sizeof *v->pair), .top = sbp_grab(nblk, sizeof *v->top),
                   .code = sbp_grab(all, 1), .base = sbp_grab(nblk, 1)};
    if (v->at && v->shift && v->far && v->pair && v->top && v->code && v->base) return 0;
    sbp_vec_free(v);
    return -1;
}

void sbp_vec_free(sbp_vec *v) {
    free(v->at); free(v->code); free(v->shift); free(v->base); free(v->far); free(v->pair); free(v->top);
    *v = (sbp_vec){0};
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

void sbp_quant8_block(sbp_vec *v, int j, const sbp_pos *w) {
    sbp_fmt f = sx_sbp8();
    int from = j * v->blk, len = v->n - from < v->blk ? v->n - from : v->blk, any = 0;
    uint8_t *code = v->code + from;
    memset(code, 0, (size_t)v->blk);
    blk_head h = quant_block(block_all, (blk_words){w, len, 0}, code);
    int64_t b = sx_bscale(h.base);
    v->base[j] = (uint8_t)h.base;
    v->shift[j] = h.shift;
    for (int i = 0; i < v->blk; i++) {
        v->at[from + i] = sbp_from_word(sx_lift(f, b, code[i]));
        v->far[from + i] = (int16_t)sx_x_far(v->blk, b, code[i]);
        any |= code[i];
    }
    sbp_pair_fars(code, (sbp_scale){b, v->blk}, v->pair + from);
    v->top[j] = any ? (int32_t)sx_top_of(f, h.shift, b) : SBP_EMPTY;
}

void sbp_quant8(sbp_vec *v, const sbp_pos *x, int n) {
    v->n = n;
    v->nblk = (n + v->blk - 1) / v->blk;
    for (int j = 0; j < v->nblk; j++) sbp_quant8_block(v, j, x + (size_t)j * v->blk);
}

void sbp_unquant8(const sbp_vec *v, sbp_pos *out) {
    for (int i = 0; i < v->n; i++) {
        int j = i / v->blk;
        out[i] = sbp_from_word(sx_lift_at(sx_sbp8(), v->shift[j], sx_bscale(v->base[j]), v->code[i]));
    }
}
