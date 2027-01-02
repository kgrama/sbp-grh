/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Mixture of experts (P12L). */
#include <stdlib.h>
#include <string.h>

#include "sbp_engine.h"
#include "sbp_util.h"

/* ---- route ---- */

static const char *route_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    if (n->num[0] < 1 || n->num[0] > n->in[0]->c) return "k must be from 1 to the number of experts";
    if (n->num[1] != 0 && n->num[1] != 1) return "own must be 0 or 1";
    return sbp_keep_rows(n, n->in[0]->c);
}

static int route_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int c = n->out.c, bad = 0;
    for (int r = 0; r < sbp_rows(&n->out) && !bad; r++) {
        sbp_pos *y = n->out.v + (size_t)r * c;
        memcpy(y, n->in[0]->v + (size_t)r * c, (size_t)c * sizeof *y);
        bad = sbp_route((sbp_choice){(int)n->num[0], (int)n->num[1]}, y, c);
    }
    return bad;
}

/* ---- experts ---- */

/* The weights: down, and gate and up, or both of these in gate. */
enum { DOWN, GATE, UP };

static int has_up(const sbp_node *n) { return n->nwt > UP && n->wt[UP]; }

/* Whether every expert's rows start a group: a weight that does not tell its
   parts has them so if each fills its groups. */
static int apart(const sbp_weight *w, int all) {
    return w->parts ? w->parts == all : w->rows % all == 0 && w->rows / all % SBP_LANES == 0;
}

static const char *experts_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int all = n->in[1]->c, h = n->wt[DOWN]->cols;
    if (sbp_rows(n->in[0]) != sbp_rows(n->in[1])) return "the registers have different rows";
    for (int k = 0; k < n->nwt; k++) {
        const sbp_weight *w = n->wt[k];
        if (!w) continue;
        if (!apart(w, all)) return "the weights are not of as many experts as the logits";
        if (k != DOWN && w->cols != n->in[0]->c) return "the experts do not fit the register";
    }
    int64_t gate = n->wt[GATE]->rows / all;
    if (has_up(n) ? gate != h || n->wt[UP]->rows != n->wt[GATE]->rows : gate != 2 * (int64_t)h)
        return "the experts' matrices do not fit each other";
    if (has_up(n) && n->wt[UP]->m.blk != n->wt[GATE]->m.blk) return "the experts' blocks differ";
    return sbp_keep_rows(n, n->wt[DOWN]->rows / all);
}

/* Expert i of all: whole groups of rows of their matrix, which stays the owner. */
typedef struct { int i, all; } expert;

static sbp_mat part_of(const sbp_weight *w, expert x) {
    const sbp_mat *m = &w->m;
    sbp_mat p = *m;
    p.rows = w->rows / x.all;
    p.groups = m->groups / x.all;
    size_t group = (size_t)x.i * p.groups, blk = group * m->nblk;
    p.codes += sbp_mat_bytes(m) / x.all * x.i;
    p.base += blk * SBP_LANES;
    p.shift += blk * SBP_LANES;
    p.row += group * SBP_LANES;
    return p;
}

/* Room for a row: the experts' activation, the row as SBP8 and what is inside an expert, as words and SBP8;
   the outputs of the experts that run and their weights. */
typedef struct { const sbp_engine *e; const sbp_node *n; sbp_pos (*act)(sbp_pos); sbp_vec x, hv; sbp_pos *h, *y, *s; } room;

static void times(const sbp_product *p, sbp_pos *out) {
    memset(out, 0, (size_t)p->m->rows * sizeof *out);
    sbp_gemv(p, out);
}

static void run_expert(room *m, expert x, sbp_pos *out) {
    const sbp_node *n = m->n;
    int h = n->wt[DOWN]->cols;
    sbp_mat gate = part_of(n->wt[GATE], x), down = part_of(n->wt[DOWN], x);
    times(&(sbp_product){&gate, &m->x, m->e->sum}, m->h);
    if (has_up(n)) {
        sbp_mat up = part_of(n->wt[UP], x);
        times(&(sbp_product){&up, &m->x, m->e->sum}, m->h + h);
    }
    for (int i = 0; i < h; i++) m->h[i] = sbp_mul(m->act(m->h[i]), m->h[h + i]);
    sbp_quant8(&m->hv, m->h, h);
    times(&(sbp_product){&down, &m->hv, m->e->sum}, out);
}

/* wdot_skip: only the experts with a weight run. */
static void experts_row(room *m, int r) {
    const sbp_node *n = m->n;
    int all = n->in[1]->c, c = n->in[0]->c, d = n->out.c, k = 0;
    const sbp_pos *s = n->in[1]->v + (size_t)r * all;
    sbp_quant8(&m->x, n->in[0]->v + (size_t)r * c, c);
    for (int i = 0; i < all; i++) {
        if (sbp_is_zero(s[i])) continue;
        m->s[k] = s[i];
        run_expert(m, (expert){i, all}, m->y + (size_t)k++ * d);
    }
    sbp_mix(&(sbp_blend){m->s, m->y, k, d}, n->out.v + (size_t)r * d);
}

/* The most experts any row runs. */
static int most_used(const sbp_reg *s) {
    int most = 0;
    for (int r = 0; r < sbp_rows(s); r++) {
        int k = 0;
        for (int i = 0; i < s->c; i++) k += !sbp_is_zero(s->v[(size_t)r * s->c + i]);
        if (k > most) most = k;
    }
    return most;
}

static int run_rows(const sbp_engine *e, sbp_node *n, sbp_pos (*act)(sbp_pos)) {
    int h = n->wt[DOWN]->cols, k = most_used(n->in[1]);
    room m = {.e = e, .n = n, .act = act, .h = sbp_grab(2 * (size_t)h, sizeof *m.h),
              .y = sbp_grab((size_t)k * n->out.c, sizeof *m.y), .s = sbp_grab((size_t)k, sizeof *m.s)};
    int bad = !m.h || !m.y || !m.s || sbp_vec_for(&m.x, &n->wt[GATE]->m) || sbp_vec_for(&m.hv, &n->wt[DOWN]->m);
    for (int r = 0; r < sbp_rows(&n->out) && !bad; r++) experts_row(&m, r);
    sbp_vec_free(&m.x);
    sbp_vec_free(&m.hv);
    free(m.h);
    free(m.y);
    free(m.s);
    return bad ? -1 : 0;
}

static int experts_run(const sbp_engine *e, sbp_node *n) { return run_rows(e, n, sbp_silu); }
static int experts_gelu_run(const sbp_engine *e, sbp_node *n) { return run_rows(e, n, sbp_gelu_tanh); }

const sbp_comp SBP_EXPERTS[] = {
    {"route", "rii", route_shape, route_run, NULL},
    {"experts", "rrxx?x", experts_shape, experts_run, NULL},
    {"experts_gelu", "rrxx?x", experts_shape, experts_gelu_run, NULL},
    {NULL, NULL, NULL, NULL, NULL}};
