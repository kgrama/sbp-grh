/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Components for tokens and states, and those any model can use. */
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_engine.h"

static const char *same(sbp_node *n, int c) {
    n->out = (sbp_reg){n->in[0]->h, n->in[0]->w, c, NULL};
    return c > 0 ? NULL : "the result has no channels";
}

static const char *same_shape(const sbp_engine *e, sbp_node *n) { (void)e; return same(n, n->in[0]->c); }

static int64_t count(const sbp_weight *w) { return (int64_t)w->rows * w->cols; }

static void drop_plain(sbp_node *n) { free(n->state); }

/* ---- matrices ---- */

static const char *embed_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    n->out = (sbp_reg){1, 1, n->wt[0]->cols, NULL};
    return NULL;
}

static void embed_run(const sbp_engine *e, sbp_node *n) {
    int id = e->token >= 0 && e->token < n->wt[0]->rows ? e->token : 0;
    sbp_mat_get_row(&n->wt[0]->m, id, n->out.v);
}

static const char *linear_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    if (n->wt[0]->cols != n->in[0]->c) return "the matrix does not fit the register";
    if (n->nwt > 1 && n->wt[1] && count(n->wt[1]) != n->wt[0]->rows) return "the bias does not fit the matrix";
    return same(n, n->wt[0]->rows);
}

static void linear_row(const sbp_engine *e, sbp_node *n, int r, sbp_vec *x) {
    const sbp_pos *b = n->nwt > 1 && n->wt[1] ? n->wt[1]->w : NULL;
    int c = n->in[0]->c, d = n->out.c;
    sbp_pos *y = n->out.v + (size_t)r * d;
    for (int i = 0; i < d; i++) y[i] = b ? b[i] : SBP_ZERO_WORD;
    sbp_quant8(x, n->in[0]->v + (size_t)r * c, c);
    sbp_gemv(&n->wt[0]->m, x, y, e->sum);
}

static void linear_rows(const sbp_engine *e, sbp_node *n) {
#pragma omp parallel
    {
        sbp_vec x;
        sbp_vec_alloc(&x, n->in[0]->c);
#pragma omp for schedule(static)
        for (int r = 0; r < sbp_rows(&n->out); r++) linear_row(e, n, r, &x);
        sbp_vec_free(&x);
    }
}

/* Threads share the rows of the register, or of the matrix if there is one
   row: sbp_gemv starts its own, which must not happen inside a region. */
static void linear_run(const sbp_engine *e, sbp_node *n) {
    if (sbp_rows(&n->out) > 1) { linear_rows(e, n); return; }
    sbp_vec x;
    sbp_vec_alloc(&x, n->in[0]->c);
    linear_row(e, n, 0, &x);
    sbp_vec_free(&x);
}

/* ---- entry by entry ---- */

static const char *pair_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    if (n->in[0]->c != n->in[1]->c) return "the registers have different channels";
    if (sbp_rows(n->in[1]) != 1 && sbp_rows(n->in[1]) != sbp_rows(n->in[0])) return "the registers have different rows";
    return same(n, n->in[0]->c);
}

typedef sbp_pos (*op2)(sbp_pos, sbp_pos);

static void pairwise(sbp_node *n, op2 f) {
    int c = n->out.c, all = sbp_rows(n->in[1]) > 1;
#pragma omp parallel for schedule(static) if (sbp_rows(&n->out) > 16)
    for (int r = 0; r < sbp_rows(&n->out); r++) {
        const sbp_pos *a = n->in[0]->v + (size_t)r * c, *b = n->in[1]->v + (all ? (size_t)r * c : 0);
        for (int i = 0; i < c; i++) n->out.v[(size_t)r * c + i] = f(a[i], b[i]);
    }
}

static void add_run(const sbp_engine *e, sbp_node *n) { (void)e; pairwise(n, sbp_add); }
static void mul_run(const sbp_engine *e, sbp_node *n) { (void)e; pairwise(n, sbp_mul); }

static void scale_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    sbp_pos k = sbp_to_word(n->num[0]);
    for (size_t i = 0; i < (size_t)sbp_rows(&n->out) * n->out.c; i++) n->out.v[i] = sbp_mul(n->in[0]->v[i], k);
}

typedef sbp_pos (*op1)(sbp_pos);

static void each(sbp_node *n, op1 f) {
    int64_t len = (int64_t)sbp_rows(&n->out) * n->out.c;
#pragma omp parallel for schedule(static) if (len > 1024)
    for (int64_t i = 0; i < len; i++) n->out.v[i] = f(n->in[0]->v[i]);
}

#define EACH(name) static void name##_run(const sbp_engine *e, sbp_node *n) { (void)e; each(n, sbp_##name); }
EACH(silu) EACH(gelu) EACH(relu) EACH(sigmoid) EACH(softplus) EACH(exp)

/* ---- norms of rows ---- */

static int parts(const sbp_node *n) { return n->nnum ? (int)n->num[0] : 1; }

static const char *norm_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int p = parts(n), c = n->in[0]->c;
    if (p < 1 || c % p) return "the parts do not divide the register";
    for (int k = 0; k < n->nwt; k++)
        if (n->wt[k] && count(n->wt[k]) != c / p) return "the gains do not fit the register";
    return same(n, c);
}

static void norm_rows(sbp_node *n, int center) {
    int c = n->out.c / parts(n), rows = sbp_rows(&n->out) * parts(n);
    const sbp_pos *g = n->wt[0] ? n->wt[0]->w : NULL, *b = n->nwt > 1 && n->wt[1] ? n->wt[1]->w : NULL;
#pragma omp parallel for schedule(static) if (rows > 8)
    for (int r = 0; r < rows; r++) {
        sbp_pos *y = n->out.v + (size_t)r * c;
        memcpy(y, n->in[0]->v + (size_t)r * c, (size_t)c * sizeof *y);
        if (center) sbp_center(y, c);
        sbp_norm(y, c);
        for (int i = 0; i < c && g; i++) y[i] = sbp_mul(y[i], g[i]);
        for (int i = 0; i < c && b; i++) y[i] = sbp_add(y[i], b[i]);
    }
}

static void rmsnorm_run(const sbp_engine *e, sbp_node *n) { (void)e; norm_rows(n, 0); }
static void layernorm_run(const sbp_engine *e, sbp_node *n) { (void)e; norm_rows(n, 1); }

/* ---- channels ---- */

static const char *slice_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    if (n->num[0] < 0 || n->num[1] < 1 || n->num[0] + n->num[1] > n->in[0]->c) return "past the register's end";
    return same(n, (int)n->num[1]);
}

static void slice_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int from = (int)n->num[0], c = n->out.c;
    for (int r = 0; r < sbp_rows(&n->out); r++)
        memcpy(n->out.v + (size_t)r * c, n->in[0]->v + (size_t)r * n->in[0]->c + from, (size_t)c * sizeof(sbp_pos));
}

static const char *concat_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    if (n->in[0]->h != n->in[1]->h || n->in[0]->w != n->in[1]->w) return "the registers have different rows";
    return same(n, n->in[0]->c + n->in[1]->c);
}

static void concat_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int a = n->in[0]->c, b = n->in[1]->c;
    for (int r = 0; r < sbp_rows(&n->out); r++) {
        sbp_pos *y = n->out.v + (size_t)r * (a + b);
        memcpy(y, n->in[0]->v + (size_t)r * a, (size_t)a * sizeof *y);
        memcpy(y + a, n->in[1]->v + (size_t)r * b, (size_t)b * sizeof *y);
    }
}

/* ---- attention ---- */

static const char *rope_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int heads = (int)n->num[0], c = n->in[0]->c;
    if (heads < 1 || c % heads || c / heads % 2) return "the heads do not divide the register evenly";
    return same(n, c);
}

/* P12E rot on entries i and i + hd / 2 of each head. */
static void rope_run(const sbp_engine *e, sbp_node *n) {
    int heads = (int)n->num[0], hd = n->out.c / heads, half = hd / 2;
    for (int i = 0; i < half; i++) {
        double a = e->pos * pow(n->num[1], -2.0 * i / hd);
        sbp_pos c = sbp_to_word(cos(a)), s = sbp_to_word(sin(a));
        for (int h = 0; h < heads; h++) {
            sbp_pos x = n->in[0]->v[h * hd + i], y = n->in[0]->v[h * hd + half + i];
            n->out.v[h * hd + i] = sbp_add(sbp_mul(x, c), sbp_neg(sbp_mul(y, s)));
            n->out.v[h * hd + half + i] = sbp_add(sbp_mul(x, s), sbp_mul(y, c));
        }
    }
}

/* Keys are SBP8 rows; values are SBP8 words read back. */
typedef struct { sbp_mat key; sbp_pos *value; } memory;
typedef struct { int n; memory *m; } memories;

static memories *hold(int n, int rows, int hd) {
    memories *s = sbp_grab(1, sizeof *s);
    s->n = n;
    s->m = sbp_grab((size_t)n, sizeof *s->m);
    for (int i = 0; i < n; i++) {
        sbp_mat_alloc(&s->m[i].key, 8, rows, hd);
        s->m[i].value = sbp_grab((size_t)rows * hd, sizeof(sbp_pos));
    }
    return s;
}

static void drop_memories(sbp_node *n) {
    memories *s = n->state;
    for (int i = 0; i < s->n; i++) { sbp_mat_free(&s->m[i].key); free(s->m[i].value); }
    free(s->m);
    free(s);
}

static void remember(memory *m, int row, const sbp_pos *k, const sbp_pos *v, int hd) {
    sbp_vec t;
    sbp_vec_alloc(&t, hd);
    sbp_mat_set_row(&m->key, row, k);
    sbp_quant8(&t, v, hd);
    sbp_unquant8(&t, m->value + (size_t)row * hd);
    sbp_vec_free(&t);
}

/* One query of one head over the first n rows. */
static void attend(const memory *m, const sbp_pos *q, int n, int hd, sbp_sum sum, sbp_pos *out) {
    sbp_vec qv, pv;
    sbp_pos *score = sbp_grab((size_t)n, sizeof *score);
    int64_t *tmp = sbp_grab((size_t)n, sizeof *tmp);
    sbp_mat key = m->key;
    key.rows = n;
    key.groups = (n + SBP_LANES - 1) / SBP_LANES;
    sbp_vec_alloc(&qv, hd);
    sbp_vec_alloc(&pv, n);
    sbp_quant8(&qv, q, hd);
    for (int i = 0; i < n; i++) score[i] = SBP_ZERO_WORD;
    sbp_gemv(&key, &qv, score, sum);
    /* 1 / sqrt(hd) is minus half the log of hd. */
    sbp_logsoft(sbp_put(1, -sx_rdiv(sx_ln16(hd * sx_q11()), 2)), score, n, tmp);
    sbp_quant8(&pv, score, n);
    sbp_unquant8(&pv, score);
    sbp_mix(score, m->value, n, hd, out);
    sbp_vec_free(&qv);
    sbp_vec_free(&pv);
    free(score);
    free(tmp);
}

static const char *attend_shape(const sbp_engine *e, sbp_node *n) {
    int heads = (int)n->num[0], kv = (int)n->num[1];
    if (sbp_rows(n->in[0]) != 1) return "attend takes one token at a time";
    if (heads < 1 || kv < 1 || n->in[0]->c % heads || heads % kv) return "the heads do not divide the register";
    int hd = n->in[0]->c / heads;
    if (n->in[1]->c != hd * kv || n->in[2]->c != hd * kv) return "keys and values do not fit the query";
    n->state = hold(kv, e->cap, hd);
    return same(n, n->in[0]->c);
}

static void attend_run(const sbp_engine *e, sbp_node *n) {
    memories *s = n->state;
    int heads = (int)n->num[0], hd = n->out.c / heads, share = heads / s->n;
    for (int h = 0; h < s->n; h++) remember(&s->m[h], e->pos, n->in[1]->v + h * hd, n->in[2]->v + h * hd, hd);
#pragma omp parallel for schedule(static)
    for (int h = 0; h < heads; h++)
        attend(&s->m[h / share], n->in[0]->v + h * hd, e->pos + 1, hd, e->sum, n->out.v + h * hd);
}

static const char *all_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int heads = (int)n->num[0], c = n->in[0]->c;
    if (heads < 1 || c % heads) return "the heads do not divide the register";
    if (n->in[1]->c != c || n->in[2]->c != c || sbp_rows(n->in[1]) != sbp_rows(n->in[2]))
        return "keys and values do not fit the query";
    n->state = hold(heads, sbp_rows(n->in[1]), c / heads);
    return same(n, c);
}

static void all_run(const sbp_engine *e, sbp_node *n) {
    memories *s = n->state;
    int c = n->out.c, hd = c / s->n, keys = sbp_rows(n->in[1]), jobs = s->n * sbp_rows(&n->out);
#pragma omp parallel for schedule(static)
    for (int h = 0; h < s->n; h++)
        for (int r = 0; r < keys; r++)
            remember(&s->m[h], r, n->in[1]->v + (size_t)r * c + h * hd, n->in[2]->v + (size_t)r * c + h * hd, hd);
#pragma omp parallel for schedule(static)
    for (int j = 0; j < jobs; j++) {
        size_t at = (size_t)(j / s->n) * c + (size_t)(j % s->n) * hd;
        attend(&s->m[j % s->n], n->in[0]->v + at, keys, hd, e->sum, n->out.v + at);
    }
}

/* ---- state space ---- */

static const char *shortconv_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int c = n->in[0]->c;
    if (sbp_rows(n->in[0]) != 1) return "shortconv takes one token at a time";
    if (!n->wt[0] || n->wt[0]->rows != c || (n->wt[1] && count(n->wt[1]) != c)) return "the weights do not fit the register";
    sbp_pos *past = sbp_grab((size_t)c * n->wt[0]->cols, sizeof *past);
    for (int i = 0; i < c * n->wt[0]->cols; i++) past[i] = SBP_ZERO_WORD;
    n->state = past;
    return same(n, c);
}

/* state: the last cols inputs of each channel, oldest first. */
static void shortconv_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int k = n->wt[0]->cols;
    for (int i = 0; i < n->out.c; i++) {
        sbp_pos *past = (sbp_pos *)n->state + (size_t)i * k, a = n->wt[1] ? n->wt[1]->w[i] : SBP_ZERO_WORD;
        memmove(past, past + 1, (size_t)(k - 1) * sizeof *past);
        past[k - 1] = n->in[0]->v[i];
        for (int j = 0; j < k; j++) a = sbp_add(a, sbp_mul(n->wt[0]->w[(size_t)i * k + j], past[j]));
        n->out.v[i] = a;
    }
}

static const char *scan_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    const sbp_weight *a = n->wt[0], *d = n->wt[1];
    int c = n->in[0]->c;
    if (sbp_rows(n->in[0]) != 1) return "scan takes one token at a time";
    if (!a || a->rows != c || n->in[1]->c != c || n->in[2]->c != a->cols || n->in[3]->c != a->cols
        || (d && count(d) != c)) return "the arguments do not fit each other";
    size_t len = (size_t)c * a->cols;
    sbp_pos *s = sbp_grab(2 * len, sizeof *s);
    for (size_t i = 0; i < len; i++) { s[i] = SBP_ZERO_WORD; s[len + i] = sbp_exp(a->w[i]); }
    n->state = s;
    return same(n, c);
}

/* sstep and sread of P12H. state: the entries, then the decay rates. */
static void scan_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int k = n->wt[0]->cols, c = n->out.c;
#pragma omp parallel for schedule(static)
    for (int i = 0; i < c; i++) {
        sbp_pos *s = (sbp_pos *)n->state + (size_t)i * k, *a = s + (size_t)c * k;
        sbp_pos x = n->in[0]->v[i], dt = n->in[1]->v[i], y = SBP_ZERO_WORD;
        for (int j = 0; j < k; j++) {
            s[j] = sbp_state_step(a[j], dt, n->in[2]->v[j], x, s[j]);
            y = sbp_add(y, sbp_mul(n->in[3]->v[j], s[j]));
        }
        n->out.v[i] = n->wt[1] ? sbp_add(y, sbp_mul(n->wt[1]->w[i], x)) : y;
    }
}

const sbp_comp SBP_NODES[] = {
    {"embed", "e", embed_shape, embed_run, NULL},
    {"linear", "rm?w", linear_shape, linear_run, NULL},
    {"head", "re?w", linear_shape, linear_run, NULL},
    {"add", "rr", pair_shape, add_run, NULL},
    {"mul", "rr", pair_shape, mul_run, NULL},
    {"scale", "rd", same_shape, scale_run, NULL},
    {"silu", "r", same_shape, silu_run, NULL},
    {"gelu", "r", same_shape, gelu_run, NULL},
    {"relu", "r", same_shape, relu_run, NULL},
    {"sigmoid", "r", same_shape, sigmoid_run, NULL},
    {"softplus", "r", same_shape, softplus_run, NULL},
    {"exp", "r", same_shape, exp_run, NULL},
    {"rmsnorm", "rw?i", norm_shape, rmsnorm_run, NULL},
    {"layernorm", "rw?w", norm_shape, layernorm_run, NULL},
    {"slice", "rii", slice_shape, slice_run, NULL},
    {"concat", "rr", concat_shape, concat_run, NULL},
    {"rope", "rid", rope_shape, rope_run, NULL},
    {"attend", "rrrii", attend_shape, attend_run, drop_memories},
    {"attend_all", "rrri", all_shape, all_run, drop_memories},
    {"shortconv", "rww", shortconv_shape, shortconv_run, drop_plain},
    {"scan", "rrrrww", scan_shape, scan_run, drop_plain},
    {NULL, NULL, NULL, NULL, NULL}};
