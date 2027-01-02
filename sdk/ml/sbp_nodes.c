/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Components for tokens and states, and those any model can use. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_pass.h"
#include "sbp_util.h"

static const char *same_shape(const sbp_engine *e, sbp_node *n) { (void)e; return sbp_keep_rows(n, n->in[0]->c); }

/* Words of an optional weight, or NULL. */
static const sbp_pos *words(const sbp_node *n, int k) { return k < n->nwt && n->wt[k] ? n->wt[k]->w : NULL; }

static void drop_plain(sbp_node *n) { free(n->state); n->state = NULL; }

/* ---- matrices ---- */

static const char *embed_shape(const sbp_engine *e, sbp_node *n) {
    n->out = (sbp_reg){e->batch, 1, n->wt[0]->cols, NULL, 1};
    return NULL;
}

static int embed_run(const sbp_engine *e, sbp_node *n) {
    const int32_t *id = e->ids ? e->ids : &e->token;
    for (int r = 0; r < n->out.h; r++) {
        if (id[r] >= 0 && id[r] < n->wt[0]->rows) continue;
        fprintf(stderr, "token %d is not one of the model's %d\n", id[r], n->wt[0]->rows);
        return -1;
    }
#pragma omp parallel for schedule(static) if (n->out.h > 1)
    for (int r = 0; r < n->out.h; r++) sbp_mat_get_row(&n->wt[0]->m, id[r], n->out.v + (size_t)r * n->out.c);
    return 0;
}

static const char *linear_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    if (n->wt[0]->cols != n->in[0]->c) return "the matrix does not fit the register";
    if (words(n, 1) && sbp_count(n->wt[1]) != n->wt[0]->rows) return "the bias does not fit the matrix";
    return sbp_keep_rows(n, n->wt[0]->rows);
}

enum { AT_ONCE = 64 }; /* rows of a register for one sbp_gemm */

/* Rows from to from + k of the register, as SBP8 in x. */
static int linear_rows(const sbp_engine *e, sbp_node *n, sbp_many p, int from) {
    const sbp_pos *b = words(n, 1);
    int c = n->in[0]->c, d = n->out.c;
    sbp_pos *y = n->out.v + (size_t)from * d;
#pragma omp parallel for schedule(static) if (p.n > 1)
    for (int r = 0; r < p.n; r++) {
        for (int i = 0; i < d; i++) y[(size_t)r * d + i] = b ? b[i] : SBP_ZERO_WORD;
        sbp_quant8((sbp_vec *)&p.x[r], n->in[0]->v + (size_t)(from + r) * c, c);
    }
    if (p.n > 1) return sbp_gemm(&p, y);
    sbp_gemv(&(sbp_product){p.m, p.x, e->sum}, y);
    return 0;
}

static int linear_run(const sbp_engine *e, sbp_node *n) {
    if (sbp_oracle_node(e->oracle) == n) return sbp_oracle_run(e);
    int rows = sbp_rows(&n->out), most = rows < AT_ONCE ? rows : AT_ONCE;
    sbp_vec *x = sbp_grab((size_t)most, sizeof *x);
    int bad = !x;
    for (int r = 0; r < most && !bad; r++) bad = sbp_vec_for(&x[r], &n->wt[0]->m);
    for (int r = 0; r < rows && !bad; r += most)
        bad = linear_rows(e, n, (sbp_many){&n->wt[0]->m, x, rows - r < most ? rows - r : most, e->sum}, r);
    for (int r = 0; x && r < most; r++) sbp_vec_free(&x[r]);
    free(x);
    return bad ? -1 : 0;
}

/* ---- entry by entry ---- */

static const char *pair_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    if (n->in[1]->c != 1 && n->in[0]->c != n->in[1]->c) return "the registers have different channels";
    if (sbp_rows(n->in[1]) != 1 && sbp_rows(n->in[1]) != sbp_rows(n->in[0])) return "the registers have different rows";
    return sbp_keep_rows(n, n->in[0]->c);
}

typedef sbp_pos (*op2)(sbp_pos, sbp_pos);

static int pairwise(sbp_node *n, op2 f) {
    int c = n->out.c, d = n->in[1]->c, all = sbp_rows(n->in[1]) > 1;
#pragma omp parallel for schedule(static) if (sbp_rows(&n->out) > 16)
    for (int r = 0; r < sbp_rows(&n->out); r++) {
        const sbp_pos *a = n->in[0]->v + (size_t)r * c, *b = n->in[1]->v + (all ? (size_t)r * d : 0);
        for (int i = 0; i < c; i++) n->out.v[(size_t)r * c + i] = f(a[i], b[d > 1 ? i : 0]);
    }
    return 0;
}

static int add_run(const sbp_engine *e, sbp_node *n) { (void)e; return pairwise(n, sbp_add); }
static int mul_run(const sbp_engine *e, sbp_node *n) { (void)e; return pairwise(n, sbp_mul); }

static int scale_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    sbp_pos k = sbp_to_word(n->num[0]);
#pragma omp parallel for schedule(static) if (sbp_rows(&n->out) > 1)
    for (int64_t i = 0; i < (int64_t)sbp_rows(&n->out) * n->out.c; i++) n->out.v[i] = sbp_mul(n->in[0]->v[i], k);
    return 0;
}

static const char *gain_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int c = n->in[0]->c;
    if (!words(n, 0)) return "gain needs a weight";
    return sbp_count(n->wt[0]) == 1 || sbp_count(n->wt[0]) == c ? sbp_keep_rows(n, c) : "the gains do not fit the register";
}

static int gain_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    const sbp_pos *g = words(n, 0);
    int c = n->out.c, one = sbp_count(n->wt[0]) == 1;
    for (int r = 0; r < sbp_rows(&n->out); r++)
        for (int i = 0; i < c; i++) n->out.v[(size_t)r * c + i] = sbp_mul(n->in[0]->v[(size_t)r * c + i], g[one ? 0 : i]);
    return 0;
}

typedef sbp_pos (*op1)(sbp_pos);

static int each(sbp_node *n, op1 f) {
    int64_t len = (int64_t)sbp_rows(&n->out) * n->out.c;
#pragma omp parallel for schedule(static) if (len > 1024)
    for (int64_t i = 0; i < len; i++) n->out.v[i] = f(n->in[0]->v[i]);
    return 0;
}

#define EACH(name) static int name##_run(const sbp_engine *e, sbp_node *n) { (void)e; return each(n, sbp_##name); }
EACH(silu) EACH(gelu) EACH(relu) EACH(gelu_tanh) EACH(tanh) EACH(sigmoid) EACH(softplus) EACH(exp)

sbp_bend sbp_bend_of(const sbp_comp *c) {
    static const struct { int (*run)(const sbp_engine *e, sbp_node *n); sbp_bend f; } all[] = {
        {silu_run, sbp_silu}, {gelu_run, sbp_gelu}, {relu_run, sbp_relu}, {gelu_tanh_run, sbp_gelu_tanh},
        {tanh_run, sbp_tanh}, {sigmoid_run, sbp_sigmoid}, {softplus_run, sbp_softplus}, {exp_run, sbp_exp}};
    for (size_t i = 0; i < sizeof all / sizeof *all; i++)
        if (all[i].run == c->run) return all[i].f;
    return NULL;
}

/* ---- norms of rows ---- */

static int parts(const sbp_node *n) { return n->nnum ? (int)n->num[0] : 1; }

static const char *norm_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int p = parts(n), c = n->in[0]->c;
    if (p < 1 || c % p) return "the parts do not divide the register";
    for (int k = 0; k < n->nwt; k++)
        if (n->wt[k] && sbp_count(n->wt[k]) != c / p) return "the gains do not fit the register";
    return sbp_keep_rows(n, c);
}

static int layernorm_run(const sbp_engine *e, sbp_node *n);

int sbp_norm_row(const sbp_node *n, int r, sbp_pos *y) {
    int c = n->out.c / parts(n), bad = 0;
    const sbp_pos *g = words(n, 0), *b = words(n, 1);
    memcpy(y, n->in[0]->v + (size_t)r * c, (size_t)c * sizeof *y);
    if (n->comp->run == layernorm_run) bad |= sbp_center(y, c);
    bad |= sbp_norm(y, c);
    for (int i = 0; i < c && g; i++) y[i] = sbp_mul(y[i], g[i]);
    for (int i = 0; i < c && b; i++) y[i] = sbp_add(y[i], b[i]);
    return bad;
}

static int rmsnorm_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int c = n->out.c / parts(n), rows = sbp_rows(&n->out) * parts(n), bad = 0;
#pragma omp parallel for schedule(static) if (rows > 8) reduction(| : bad)
    for (int r = 0; r < rows; r++) bad |= sbp_norm_row(n, r, n->out.v + (size_t)r * c);
    return bad;
}

static int layernorm_run(const sbp_engine *e, sbp_node *n) { return rmsnorm_run(e, n); }

/* ---- channels ---- */

static const char *slice_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    if (n->num[0] < 0 || n->num[1] < 1 || n->num[0] + n->num[1] > n->in[0]->c) return "past the register's end";
    return sbp_keep_rows(n, (int)n->num[1]);
}

static int slice_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int from = (int)n->num[0], c = n->out.c;
    for (int r = 0; r < sbp_rows(&n->out); r++)
        memcpy(n->out.v + (size_t)r * c, n->in[0]->v + (size_t)r * n->in[0]->c + from, (size_t)c * sizeof(sbp_pos));
    return 0;
}

static const char *concat_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    if (n->in[0]->h != n->in[1]->h || n->in[0]->w != n->in[1]->w) return "the registers have different rows";
    return sbp_keep_rows(n, n->in[0]->c + n->in[1]->c);
}

static int concat_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int a = n->in[0]->c, b = n->in[1]->c;
    for (int r = 0; r < sbp_rows(&n->out); r++) {
        sbp_pos *y = n->out.v + (size_t)r * (a + b);
        memcpy(y, n->in[0]->v + (size_t)r * a, (size_t)a * sizeof *y);
        memcpy(y + a, n->in[1]->v + (size_t)r * b, (size_t)b * sizeof *y);
    }
    return 0;
}

/* ---- state space ---- */

static const char *shortconv_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int c = n->in[0]->c;
    if (sbp_rows(n->in[0]) != 1 && !n->in[0]->many) return "shortconv takes tokens";
    if (!words(n, 0) || n->wt[0]->rows != c || (words(n, 1) && sbp_count(n->wt[1]) != c)) return "the weights do not fit the register";
    n->state = sbp_grab((size_t)c * n->wt[0]->cols, sizeof(sbp_pos));
    return n->state ? sbp_keep_rows(n, c) : "no memory for the past inputs";
}

typedef struct { sbp_pos a; int k; } tap_start;
/* The k products of a channel's weights and inputs, added to a. */
static sbp_pos taps(const sbp_pos *w, const sbp_pos *past, tap_start t) {
    for (int j = 0; j < t.k; j++) t.a = sbp_add(t.a, sbp_mul(w[j], past[j]));
    return t.a;
}

/* state: the last cols inputs of each channel, oldest first. */
static int shortconv_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    const sbp_pos *w = words(n, 0), *b = words(n, 1);
    int k = n->wt[0]->cols, c = n->out.c;
#pragma omp parallel for schedule(static) if (n->out.h > 1)
    for (int i = 0; i < c; i++) {
        sbp_pos *past = (sbp_pos *)n->state + (size_t)i * k;
        for (int r = 0; r < n->out.h; r++) {
            memmove(past, past + 1, (size_t)(k - 1) * sizeof *past);
            past[k - 1] = n->in[0]->v[(size_t)r * c + i];
            n->out.v[(size_t)r * c + i] = taps(w + (size_t)i * k, past, (tap_start){b ? b[i] : SBP_ZERO_WORD, k});
        }
    }
    return 0;
}

static const char *scan_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    const sbp_weight *a = n->wt[0];
    int c = n->in[0]->c;
    for (int i = 0; i < 4; i++)
        if (sbp_rows(n->in[i]) != (n->in[0]->many ? n->in[0]->h : 1)) return "scan takes tokens";
    if (!a || a->rows != c || n->in[1]->c != c || n->in[2]->c != a->cols || n->in[3]->c != a->cols
        || (words(n, 1) && sbp_count(n->wt[1]) != c)) return "the arguments do not fit each other";
    size_t len = (size_t)c * a->cols;
    sbp_pos *s = n->state = sbp_grab(2 * len, sizeof *s);
    for (size_t i = 0; s && i < len; i++) s[len + i] = sbp_exp(a->w[i]);
    return s ? sbp_keep_rows(n, c) : "no memory for the state";
}

/* sstep and sread of P12H for channel i of token r. state: the entries, then
   the decay rates. */
static sbp_pos scan_one(const sbp_node *n, int r, int i) {
    int k = n->wt[0]->cols, c = n->out.c;
    sbp_pos *s = (sbp_pos *)n->state + (size_t)i * k, *a = s + (size_t)c * k, y = SBP_ZERO_WORD;
    const sbp_pos *b = n->in[2]->v + (size_t)r * k, *read = n->in[3]->v + (size_t)r * k;
    sbp_pos x = n->in[0]->v[(size_t)r * c + i], dt = n->in[1]->v[(size_t)r * c + i];
    for (int j = 0; j < k; j++) {
        s[j] = sbp_state_step(&(sbp_drive){a[j], dt, b[j], x}, s[j]);
        y = sbp_add(y, sbp_mul(read[j], s[j]));
    }
    return y;
}

static int scan_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    const sbp_pos *direct = words(n, 1);
    int c = n->out.c;
#pragma omp parallel for schedule(static)
    for (int i = 0; i < c; i++)
        for (int r = 0; r < n->out.h; r++) {
            sbp_pos y = scan_one(n, r, i), x = n->in[0]->v[(size_t)r * c + i];
            n->out.v[(size_t)r * c + i] = direct ? sbp_add(y, sbp_mul(direct[i], x)) : y;
        }
    return 0;
}

int sbp_state_runs(const sbp_node *n) { return n->comp->run == shortconv_run || n->comp->run == scan_run; }

/* A scan's decay rates, after its entries, stay. */
void sbp_state_clear(sbp_node *n) {
    if (sbp_state_runs(n)) memset(n->state, 0, (size_t)n->out.c * n->wt[0]->cols * sizeof(sbp_pos));
}

const sbp_comp SBP_NODES[] = {
    {"embed", "e", embed_shape, embed_run, NULL},
    {"linear", "rm?w", linear_shape, linear_run, NULL},
    {"head", "re?w", linear_shape, linear_run, NULL},
    {"add", "rr", pair_shape, add_run, NULL},
    {"mul", "rr", pair_shape, mul_run, NULL},
    {"gain", "rw", gain_shape, gain_run, NULL},
    {"scale", "rd", same_shape, scale_run, NULL},
    {"silu", "r", same_shape, silu_run, NULL},
    {"gelu", "r", same_shape, gelu_run, NULL},
    {"relu", "r", same_shape, relu_run, NULL},
    {"gelu_tanh", "r", same_shape, gelu_tanh_run, NULL},
    {"tanh", "r", same_shape, tanh_run, NULL},
    {"sigmoid", "r", same_shape, sigmoid_run, NULL},
    {"softplus", "r", same_shape, softplus_run, NULL},
    {"exp", "r", same_shape, exp_run, NULL},
    {"rmsnorm", "rw?i", norm_shape, rmsnorm_run, NULL},
    {"layernorm", "rw?w", norm_shape, layernorm_run, NULL},
    {"slice", "rii", slice_shape, slice_run, NULL},
    {"concat", "rr", concat_shape, concat_run, NULL},
    {"shortconv", "rww", shortconv_shape, shortconv_run, drop_plain},
    {"scan", "rrrrww", scan_shape, scan_run, drop_plain},
    {NULL, NULL, NULL, NULL, NULL}};
