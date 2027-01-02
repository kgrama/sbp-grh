/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Rotary positions and attention (P12E). */
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_pass.h"
#include "sbp_util.h"

static const char *rope_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int heads = (int)n->num[0], c = n->in[0]->c;
    if (sbp_rows(n->in[0]) != 1 && !n->in[0]->many) return "rope takes tokens";
    if (heads < 1 || c % heads || c / heads % 2) return "the heads do not divide the register evenly";
    if (!(n->num[1] > 0)) return "theta must be above 0";
    if (n->nnum > 2 && !(n->num[2] >= 0 && n->num[2] <= 1)) return "the part must be from 0 to 1";
    return sbp_keep_rows(n, c);
}

typedef struct { sbp_pos c, s; } turn;

/* rot on entries i and i + half of each head of a row. */
static void rotate(sbp_pos *v, int hd, int heads, turn t) {
    for (int h = 0; h < heads; h++) {
        sbp_pos *at = v + h * hd, x = at[0], y = at[hd / 2];
        at[0] = sbp_add(sbp_mul(x, t.c), sbp_neg(sbp_mul(y, t.s)));
        at[hd / 2] = sbp_add(sbp_mul(x, t.s), sbp_mul(y, t.c));
    }
}

/* Only the first part of the i turn. */
void sbp_rope_row(const sbp_engine *e, sbp_node *const *n, int k, int r) {
    int hd = n[0]->out.c / (int)n[0]->num[0], half = hd / 2;
    int turning = n[0]->nnum > 2 ? (int)(n[0]->num[2] * half) : half;
    for (int j = 0; j < k; j++) {
        size_t c = (size_t)n[j]->out.c;
        if (n[j]->in[0]->v) memcpy(n[j]->out.v + r * c, n[j]->in[0]->v + r * c, c * sizeof(sbp_pos));
    }
    for (int i = 0; i < turning; i++) {
        double a = (e->pos + r) * pow(n[0]->num[1], -2.0 * i / hd);
        turn t = {sbp_to_word(cos(a)), sbp_to_word(sin(a))};
        for (int j = 0; j < k; j++) rotate(n[j]->out.v + (size_t)r * n[j]->out.c + i, hd, (int)n[j]->num[0], t);
    }
}

static int rope_run(const sbp_engine *e, sbp_node *n) {
#pragma omp parallel for schedule(static) if (n->out.h > 1)
    for (int r = 0; r < n->out.h; r++) sbp_rope_row(e, &n, 1, r);
    return 0;
}

/* ---- keys and values ---- */

/* One head's keys as SBP8 rows, and its values as SBP8 words read back. */
typedef struct { sbp_mat key; sbp_pos *value; } memory;
typedef struct { int n; memory *m; } memories;
/* What a memory takes in for one row. */
typedef struct { int row; const sbp_pos *k, *v; } entry;

static void drop_memories(sbp_node *n) {
    memories *s = n->state;
    for (int i = 0; s->m && i < s->n; i++) { sbp_mat_free(&s->m[i].key); free(s->m[i].value); }
    free(s->m);
    free(s);
    n->state = NULL;
}

/* Gives a node n memories of rows by hd; returns what is wrong, or NULL. */
static const char *hold(sbp_node *node, int n, sbp_shape key) {
    memories *s = node->state = sbp_grab(1, sizeof *s);
    int bad = !s || !(s->m = sbp_grab((size_t)n, sizeof *s->m));
    if (s) s->n = n;
    for (int i = 0; i < n && !bad; i++)
        bad = sbp_mat_alloc(&s->m[i].key, key)
              || !(s->m[i].value = sbp_grab((size_t)key.rows * key.cols, sizeof(sbp_pos)));
    return bad ? "no memory for the keys and values" : NULL;
}

static int remember(memory *m, entry in) {
    sbp_vec t;
    int hd = m->key.cols;
    if (sbp_vec_alloc(&t, hd)) return -1;
    sbp_quant8(&t, in.v, hd);
    sbp_unquant8(&t, m->value + (size_t)in.row * hd);
    sbp_vec_free(&t);
    return sbp_mat_set_row(&m->key, in.row, in.k);
}

/* ---- one query ---- */

/* A query of one head over the first n rows of its memory; the scores are
   multiplied by temp. */
typedef struct { const memory *m; const sbp_pos *q; int n; sbp_sum sum; sbp_pos temp; } query;

/* 1 / sqrt(hd): minus half the log of hd. */
static sbp_pos root(int hd) { return sbp_put(1, -sx_rdiv(sx_ln16(hd * sx_q11()), 2)); }

/* The scores become probabilities: SBP8 words of the softmax. */
static int weigh(const query *k, sbp_vec *pv, sbp_pos *score) {
    if (sbp_logsoft(k->temp, score, k->n)) return -1;
    sbp_quant8(pv, score, k->n);
    sbp_unquant8(pv, score);
    return 0;
}

static int attend(const query *k, sbp_pos *out) {
    sbp_vec qv = {0}, pv = {0};
    sbp_mat key = k->m->key;
    key.rows = k->n;
    key.groups = (k->n + SBP_LANES - 1) / SBP_LANES;
    sbp_pos *score = sbp_grab((size_t)k->n, sizeof *score);
    int bad = !score || sbp_vec_alloc(&qv, key.cols) || sbp_vec_alloc(&pv, k->n);
    if (!bad) {
        sbp_quant8(&qv, k->q, key.cols);
        sbp_gemv(&(sbp_product){&key, &qv, k->sum}, score);
        bad = weigh(k, &pv, score);
    }
    if (!bad) sbp_mix(&(sbp_blend){score, k->m->value, k->n, key.cols}, out);
    sbp_vec_free(&qv);
    sbp_vec_free(&pv);
    free(score);
    return bad;
}

/* ---- components ---- */

/* The tokens attend keeps: all, or the last of a window, in turn. */
static int kept(const sbp_engine *e, const sbp_node *n) {
    return n->nnum > 3 && n->num[3] > 0 && n->num[3] < e->cap ? (int)n->num[3] : e->cap;
}

static const char *attend_shape(const sbp_engine *e, sbp_node *n) {
    int heads = (int)n->num[0], kv = (int)n->num[1];
    for (int i = 0; i < 3; i++)
        if (sbp_rows(n->in[i]) != (n->in[0]->many ? n->in[0]->h : 1)) return "attend takes tokens";
    if (heads < 1 || kv < 1 || n->in[0]->c % heads || heads % kv) return "the heads do not divide the register";
    int hd = n->in[0]->c / heads;
    if (n->in[1]->c != hd * kv || n->in[2]->c != hd * kv) return "keys and values do not fit the query";
    if (n->nnum > 3 && n->num[3] < 0) return "the window must be 0 or more tokens";
    const char *why = hold(n, kv, (sbp_shape){8, kept(e, n), hd, 0});
    return why ? why : sbp_keep_rows(n, n->in[0]->c);
}

int sbp_memory_kept(const sbp_engine *e, const sbp_node *n) { return n->comp->shape == attend_shape ? kept(e, n) : 0; }

/* n bytes from ours to at, or from there if back; returns the end of them. */
static uint8_t *move(void *ours, uint8_t *at, size_t n, int back) {
    memcpy(back ? ours : at, back ? at : ours, n);
    return at + n;
}

/* Row r of one head. */
static uint8_t *carry_row(const memory *m, int r, uint8_t *at, int back) {
    const sbp_mat *k = &m->key;
    size_t first = (size_t)(r / SBP_LANES) * k->nblk;
    int lane = r % SBP_LANES;
    for (int i = 0; i < k->nblk * k->blk; i++) at = move(k->codes + (first * k->blk + i) * SBP_LANES + lane, at, 1, back);
    for (int j = 0; j < k->nblk; j++) {
        at = move(k->base + (first + j) * SBP_LANES + lane, at, 1, back);
        at = move(k->shift + (first + j) * SBP_LANES + lane, at, sizeof *k->shift, back);
    }
    at = move(k->row + r, at, 1, back);
    return move(m->value + (size_t)r * k->cols, at, (size_t)k->cols * sizeof *m->value, back);
}

size_t sbp_memory_carry(const sbp_node *n, int r, uint8_t *at, int back) {
    const memories *s = n->state;
    if (n->comp->shape != attend_shape) return 0;
    const sbp_mat *k = &s->m[0].key;
    size_t one = (size_t)k->nblk * (k->blk + 1 + sizeof *k->shift) + 1 + (size_t)k->cols * sizeof(sbp_pos);
    for (int h = 0; h < s->n && at; h++) at = carry_row(&s->m[h], r, at, back);
    return one * (size_t)s->n;
}

/* Tokens from to from + n of a batch. */
typedef struct { int from, n; } stretch;

/* All of the stretch is remembered, then each token looks at those up to its
   own; the memory must not lose one of these to a later token. */
static int attend_rows(const sbp_engine *e, sbp_node *n, stretch t) {
    memories *s = n->state;
    int heads = (int)n->num[0], c = n->out.c, hd = c / heads, d = n->in[1]->c, bad = 0, all = kept(e, n);
    sbp_pos temp = n->nnum > 2 ? sbp_to_word(n->num[2]) : root(hd);
#pragma omp parallel for schedule(static) reduction(| : bad) if (t.n > 1)
    for (int j = 0; j < s->n * t.n; j++) {
        int r = t.from + j % t.n, h = j / t.n;
        size_t at = (size_t)r * d + (size_t)h * hd;
        bad |= remember(&s->m[h], (entry){(e->pos + r) % all, n->in[1]->v + at, n->in[2]->v + at});
    }
    if (bad) return -1;
#pragma omp parallel for schedule(dynamic) reduction(| : bad)
    for (int j = 0; j < heads * t.n; j++) {
        int r = t.from + j / heads, h = j % heads, pos = e->pos + r;
        size_t at = (size_t)r * c + (size_t)h * hd;
        bad |= attend(&(query){&s->m[h / (heads / s->n)], n->in[0]->v + at, pos < all ? pos + 1 : all, e->sum, temp}, n->out.v + at);
    }
    return bad;
}

static int attend_run(const sbp_engine *e, sbp_node *n) {
    int h = n->out.h, bad = e->pos + h > e->cap, all = kept(e, n);
    /* Until the window is full nothing is lost, so the tokens go together. */
    int free_rows = all - e->pos < 0 ? 0 : all - e->pos, first = h < free_rows ? h : free_rows;
    if (!bad && first) bad = attend_rows(e, n, (stretch){0, first});
    for (int r = first; r < h && !bad; r++) bad = attend_rows(e, n, (stretch){r, 1});
    return bad ? -1 : 0;
}

static const char *all_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int heads = (int)n->num[0], c = n->in[0]->c;
    if (heads < 1 || c % heads) return "the heads do not divide the register";
    if (n->in[0]->many && n->in[0]->h > 1) return "attend_all does not take tokens";
    if (n->in[1]->c != c || n->in[2]->c != c || sbp_rows(n->in[1]) != sbp_rows(n->in[2]))
        return "keys and values do not fit the query";
    const char *why = hold(n, heads, (sbp_shape){8, sbp_rows(n->in[1]), c / heads, 0});
    return why ? why : sbp_keep_rows(n, c);
}

static int all_run(const sbp_engine *e, sbp_node *n) {
    memories *s = n->state;
    int c = n->out.c, hd = c / s->n, keys = sbp_rows(n->in[1]), jobs = s->n * sbp_rows(&n->out), bad = 0;
#pragma omp parallel for schedule(static) reduction(| : bad)
    for (int h = 0; h < s->n; h++)
        for (int r = 0; r < keys; r++) {
            size_t at = (size_t)r * c + (size_t)h * hd;
            bad |= remember(&s->m[h], (entry){r, n->in[1]->v + at, n->in[2]->v + at});
        }
    if (bad) return -1;
#pragma omp parallel for schedule(static) reduction(| : bad)
    for (int j = 0; j < jobs; j++) {
        size_t at = (size_t)(j / s->n) * c + (size_t)(j % s->n) * hd;
        bad |= attend(&(query){&s->m[j % s->n], n->in[0]->v + at, keys, e->sum, root(hd)}, n->out.v + at);
    }
    return bad;
}

const sbp_comp SBP_ATTEND[] = {
    {"rope", "rid?d", rope_shape, rope_run, NULL},
    {"attend", "rrrii?di", attend_shape, attend_run, drop_memories},
    {"attend_all", "rrri", all_shape, all_run, drop_memories},
    {NULL, NULL, NULL, NULL, NULL}};
