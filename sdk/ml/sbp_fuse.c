/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Passes: components that follow each other in a program and run together, so
   that their input becomes SBP8 once and what only they read is never stored
   as a whole.

     [norm] linear ..  [rope ..]            matrices of one input: q, k and v
     [norm] linear [scale] [add]            a matrix and the add after it
     [norm] linear linear act mul linear [scale] [add]
                                            a gated feed-forward layer

   Nothing is computed in another way: a pass calls for each word what the
   components call, and only the order of the words differs. */
#include <stdlib.h>
#include <string.h>

#include "sbp_pass.h"
#include "sbp_util.h"

enum { FAN = 8, AT_ONCE = 64 }; /* matrices of one input; rows at once */

/* A matrix, what follows it on each word, and the node the words are for. */
typedef struct { const sbp_node *lin, *scale, *add; sbp_node *to; sbp_pos by; } product;

struct sbp_pass {
    sbp_range at;
    const sbp_node *norm;
    const sbp_reg *from;
    product fan[FAN];
    int nfan;
    sbp_node *rope[FAN];
    int nrope, alike;        /* alike: the ropes turn by the same angles */
    const sbp_node *act;     /* of a gated layer, whose gate is fan[gate] */
    sbp_bend bend;
    int gate;
    product down;
};

/* Operands of a pass: its input's, and those inside a gated layer. */
typedef struct { sbp_batch in, mid; int heads; } workroom;

/* ---- finding ---- */

static int is(const sbp_node *n, const char *name) { return !strcmp(n->comp->name, name); }
int sbp_is_matrix(const sbp_node *n) { return is(n, "linear") || is(n, "head"); }

static int readers(const sbp_engine *e, const sbp_node *n) {
    int k = 0;
    for (int i = 0; i < e->n; i++)
        for (int j = 0; j < e->node[i].nin; j++) k += e->node[i].in[j] == &n->out;
    return k;
}

/* Whether b is the only reader of a, as its input k. */
static int feeds(const sbp_engine *e, const sbp_node *a, const sbp_node *b, int k) {
    return b->nin > k && b->in[k] == &a->out && readers(e, a) == 1;
}

/* A search: nodes from at up to end are still free. */
typedef struct { sbp_engine *e; int at, end; } search;
static sbp_node *next(const search *s) { return s->at < s->end ? &s->e->node[s->at] : NULL; }

/* The scale and the add that only work on p's words. */
static void follow(search *s, product *p) {
    sbp_node *n = next(s);
    if (n && is(n, "scale") && feeds(s->e, p->to, n, 0)) {
        p->scale = p->to = n;
        p->by = sbp_to_word(n->num[0]);
        s->at++;
    }
    n = next(s);
    if (n && is(n, "add") && feeds(s->e, p->to, n, 1) && n->in[1]->c == n->out.c && sbp_rows(n->in[1]) == sbp_rows(&n->out)) {
        p->add = p->to = n;
        s->at++;
    }
}

static void find_ropes(search *s, sbp_pass *p) {
    for (sbp_node *n; (n = next(s)) && is(n, "rope"); s->at++) {
        int k = 0;
        while (k < p->nfan && !feeds(s->e, p->fan[k].to, n, 0)) k++;
        if (k == p->nfan || is(p->fan[k].to, "rope")) break;
        p->fan[k].to = p->rope[p->nrope++] = n;
    }
    p->alike = 1;
    for (int i = 1; i < p->nrope; i++) {
        const sbp_node *a = p->rope[0], *b = p->rope[i];
        p->alike &= a->out.c / (int)a->num[0] == b->out.c / (int)b->num[0] && a->num[1] == b->num[1]
                    && a->nnum == b->nnum && (a->nnum < 3 || a->num[2] == b->num[2]);
    }
}

/* act, mul and the second matrix after gate and up. */
static int find_gated(search *s, sbp_pass *p) {
    sbp_node *n = s->e->node + s->at;
    if (p->nfan != 2 || s->at + 3 > s->end || !(p->bend = sbp_bend_of(n[0].comp))) return 0;
    int g = n[0].in[0] == &p->fan[1].lin->out;
    if (!feeds(s->e, p->fan[g].lin, &n[0], 0) || !is(&n[1], "mul") || !feeds(s->e, &n[0], &n[1], 0)
        || !feeds(s->e, p->fan[!g].lin, &n[1], 1) || n[1].in[1]->c != n[1].out.c
        || !sbp_is_matrix(&n[2]) || !feeds(s->e, &n[1], &n[2], 0)) return 0;
    p->act = &n[0];
    p->gate = g;
    p->down = (product){.lin = &n[2], .to = &n[2]};
    s->at += 3;
    follow(s, &p->down);
    return 1;
}

/* The pass that starts at s, if it has more than one node. */
static int find(search s, sbp_pass *p) {
    sbp_node *n = next(&s);
    *p = (sbp_pass){.at = {s.at, s.at}};
    if ((is(n, "rmsnorm") || is(n, "layernorm")) && !(n->nnum && n->num[0] != 1)) { p->norm = n; s.at++; }
    const sbp_reg *x = p->norm ? &n->out : n->nin ? n->in[0] : NULL;
    for (; (n = next(&s)) && sbp_is_matrix(n) && n->in[0] == x && p->nfan < FAN; s.at++) {
        if (p->nfan && n->wt[0]->m.blk != p->fan[0].lin->wt[0]->m.blk) break;
        p->fan[p->nfan++] = (product){.lin = n, .to = n};
    }
    if (!p->nfan || (p->norm && readers(s.e, p->norm) != p->nfan)) return 0;
    p->from = p->norm ? p->norm->in[0] : x;
    if (!find_gated(&s, p)) {
        find_ropes(&s, p);
        if (p->nfan == 1 && !p->nrope) follow(&s, &p->fan[0]);
    }
    p->at.last = s.at - 1;
    return p->at.last > p->at.first;
}

/* Gives the nodes their pass; those nobody else reads need no room. */
static void claim(sbp_engine *e, const sbp_pass *p) {
    for (int i = p->at.first; i <= p->at.last; i++) e->node[i].pass = p;
    for (int i = p->at.first; i <= p->at.last; i++) {
        sbp_node *n = &e->node[i];
        int kept = p->act ? n == p->down.to : 0;
        for (int k = 0; k < p->nfan && !p->act; k++) kept |= n == p->fan[k].to;
        n->inside = !kept;
    }
}

/* ---- room ---- */

static int most(int a, int b) { return a > b ? a : b; }

static int make_room(sbp_engine *e) {
    workroom *w = e->work = sbp_grab(1, sizeof *w);
    sbp_shape in = {8, 1, 1, 0}, mid = {8, 1, 1, 0};
    if (!w) return -1;
    for (int i = 0; i < e->npass; i++) {
        const sbp_pass *p = &e->pass[i];
        int rows = sbp_rows(p->from) < AT_ONCE ? sbp_rows(p->from) : AT_ONCE;
        in.rows = most(in.rows, rows);
        in.cols = most(in.cols, p->from->c);
        for (int k = 0; k < p->nfan; k++) w->heads = most(w->heads, p->fan[k].lin->wt[0]->m.nblk);
        if (!p->act) continue;
        mid.rows = most(mid.rows, rows);
        mid.cols = most(mid.cols, p->down.lin->wt[0]->cols);
        w->heads = most(w->heads, p->down.lin->wt[0]->m.nblk);
    }
    return sbp_batch_open(&w->in, in) || sbp_batch_open(&w->mid, mid) ? -1 : 0;
}

/* Where a pass from node i on has to end: at the output line, and before the
   matrix that runs by the oracle. */
static int limit(const sbp_engine *e, int i) {
    const sbp_node *o = sbp_oracle_node(e->oracle);
    if (i < e->m->top.tail) return e->m->top.tail;
    return o && &e->node[i] <= o ? (int)(o - e->node) : e->n;
}

int sbp_fuse(sbp_engine *e) {
    if (!(e->pass = sbp_grab((size_t)e->n, sizeof *e->pass))) return -1;
    for (int i = 0; i < e->n;) {
        sbp_pass *p = &e->pass[e->npass];
        if (limit(e, i) == i || !find((search){e, i, limit(e, i)}, p)) { i++; continue; }
        claim(e, p);
        e->npass++;
        i = p->at.last + 1;
    }
    return e->npass ? make_room(e) : 0;
}

void sbp_fuse_close(sbp_engine *e) {
    workroom *w = e->work;
    if (w) { sbp_batch_close(&w->in); sbp_batch_close(&w->mid); }
    free(w);
    free(e->pass);
    e->work = NULL;
    e->pass = NULL;
}

sbp_range sbp_pass_span(const sbp_pass *p) { return p->at; }

/* ---- running ---- */

/* Rows from on, as many as w->in holds, and a thread's room. */
typedef struct { const sbp_engine *e; const sbp_pass *p; workroom *w; int from; } job;
typedef struct { sbp_head *head; sbp_pos *row, *mid[2]; } room;

static int open_room(const job *q, room *s) {
    size_t mid = q->p->act ? AT_ONCE * SBP_BLK_MAX : 1;
    *s = (room){sbp_grab((size_t)q->w->heads, sizeof *s->head), sbp_grab((size_t)q->p->from->c, sizeof *s->row),
                {sbp_grab(mid, sizeof(sbp_pos)), sbp_grab(mid, sizeof(sbp_pos))}};
    return !s->head || !s->row || !s->mid[0] || !s->mid[1];
}

static void close_room(room *s) { free(s->head); free(s->row); free(s->mid[0]); free(s->mid[1]); }

/* Slot i of the input: normed, as SBP8, and in its pack. */
static int take(const job *q, int i, room *s) {
    sbp_batch *b = &q->w->in;
    int bad = 0, c = q->p->from->c;
    if (i < b->n) {
        const sbp_pos *x = q->p->from->v + (size_t)(q->from + i) * c;
        if (q->p->norm) { bad = sbp_norm_row(q->p->norm, q->from + i, s->row); x = s->row; }
        sbp_quant8(&b->x[i], x, c);
    }
    for (int j = 0; j < b->x[0].nblk; j++) sbp_batch_put(b, i, j);
    return bad;
}

/* Group g of a matrix times the operands, from its bias on. */
static void times(const sbp_batch *b, const sbp_node *lin, const sbp_rows8 *r, sbp_head *head) {
    const sbp_pos *bias = lin->nwt > 1 && lin->wt[1] ? lin->wt[1]->w + (size_t)r->g * SBP_LANES : NULL;
    int lanes = r->m->rows - r->g * SBP_LANES < SBP_LANES ? r->m->rows - r->g * SBP_LANES : SBP_LANES;
    for (int i = 0; i < b->n; i++)
        for (int l = 0; l < lanes; l++) r->y[i * r->step + l] = bias ? bias[l] : SBP_ZERO_WORD;
    sbp_batch_times(b, r, head);
}

/* Block j inside a gated layer: its rows of gate and up, bent and multiplied,
   are the operands' entries for the matrix after them. */
static void between(const job *q, int j, room *s) {
    const sbp_pass *p = q->p;
    sbp_batch *b = &q->w->mid;
    int blk = b->x[0].blk, from = j * blk, n = b->x[0].n - from < blk ? b->x[0].n - from : blk;
    for (int k = 0; k < 2; k++) {
        const sbp_node *lin = p->fan[k].lin;
        for (int g = 0; g * SBP_LANES < n; g++)
            times(&q->w->in, lin, &(sbp_rows8){&lin->wt[0]->m, q->e->sum, from / SBP_LANES + g, s->mid[k] + g * SBP_LANES, (size_t)blk}, s->head);
    }
    for (int i = 0; i < b->n; i++) {
        sbp_pos *g = s->mid[p->gate] + i * blk, *u = s->mid[!p->gate] + i * blk;
        for (int l = 0; l < n; l++) g[l] = sbp_mul(p->bend(g[l]), u[l]);
        sbp_quant8_block(&b->x[i], j, g);
    }
    for (int i = 0; i < sbp_batch_slots(b); i++) sbp_batch_put(b, i, j);
}

/* Group g of a product, with its scale and add. */
static void finish(const job *q, const product *o, int g, room *s) {
    const sbp_batch *b = q->p->act ? &q->w->mid : &q->w->in;
    const sbp_mat *m = &o->lin->wt[0]->m;
    int lanes = m->rows - g * SBP_LANES < SBP_LANES ? m->rows - g * SBP_LANES : SBP_LANES;
    size_t d = (size_t)m->rows, at = q->from * d + (size_t)g * SBP_LANES;
    sbp_pos *y = o->to->out.v + at;
    times(b, o->lin, &(sbp_rows8){m, q->e->sum, g, y, d}, s->head);
    for (int k = 0; k < b->n * lanes && o->to != o->lin && !is(o->to, "rope"); k++) {
        size_t i = k / lanes * d + k % lanes;
        if (o->scale) y[i] = sbp_mul(y[i], o->by);
        if (o->add) y[i] = sbp_add(o->add->in[0]->v[at + i], y[i]);
    }
}

/* Group k of all products, one matrix after the other. */
static void finish_one(const job *q, int k, room *s) {
    const product *o = q->p->act ? &q->p->down : q->p->fan;
    while (k >= o->lin->wt[0]->m.groups) k -= o++->lin->wt[0]->m.groups;
    finish(q, o, k, s);
}

static void turn(const job *q, int r) {
    const sbp_pass *p = q->p;
    if (p->alike) { sbp_rope_row(q->e, p->rope, p->nrope, r); return; }
    for (int i = 0; i < p->nrope; i++) sbp_rope_row(q->e, &p->rope[i], 1, r);
}

static int groups_of(const sbp_pass *p) {
    int k = p->act ? p->down.lin->wt[0]->m.groups : 0;
    for (int i = 0; i < p->nfan && !p->act; i++) k += p->fan[i].lin->wt[0]->m.groups;
    return k;
}

static int run_rows(const job *q) {
    const sbp_pass *p = q->p;
    int bad = 0, slots = sbp_batch_slots(&q->w->in), blocks = p->act ? p->down.lin->wt[0]->m.nblk : 0, groups = groups_of(p);
#pragma omp parallel reduction(| : bad) if ((int64_t)groups * SBP_LANES * p->from->c * q->w->in.n > 65536)
    {
        room s;
        int none = open_room(q, &s);
        bad |= none;
#pragma omp for schedule(static)
        for (int i = 0; i < slots; i++) bad |= none || take(q, i, &s);
#pragma omp for schedule(static)
        for (int j = 0; j < blocks; j++) if (!none) between(q, j, &s);
#pragma omp for schedule(static)
        for (int k = 0; k < groups; k++) if (!none) finish_one(q, k, &s);
#pragma omp for schedule(static)
        for (int r = 0; r < (p->nrope ? q->w->in.n : 0); r++) turn(q, q->from + r);
        close_room(&s);
    }
    return bad;
}

/* The matrix that says how the operands of the fan are stored. */
static const sbp_mat *leader(const sbp_pass *p) {
    int k = 0;
    while (k < p->nfan - 1 && p->fan[k].lin->wt[0]->m.bits != 4) k++;
    return &p->fan[k].lin->wt[0]->m;
}

int sbp_pass_run(const sbp_engine *e, const sbp_pass *p) {
    workroom *w = e->work;
    int rows = sbp_rows(p->from), bad = 0;
    for (int r = 0; r < rows && !bad; r += AT_ONCE) {
        int n = rows - r < AT_ONCE ? rows - r : AT_ONCE;
        sbp_batch_start(&w->in, leader(p), n);
        if (p->act) sbp_batch_start(&w->mid, &p->down.lin->wt[0]->m, n);
        bad = run_rows(&(job){e, p, w, r});
    }
    return bad ? -1 : 0;
}
