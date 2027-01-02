/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_pass.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_util.h"

sbp_pos sbp_to_word(double v) {
    int e;
    if (!isfinite(v)) return SBP_ZERO_WORD;
    double m = frexp(fabs(v), &e);
    return sbp_from_word(sx_of_bin(v >= 0, (int64_t)(m * (1 << 24)), e - 24));
}

double sbp_to_double(sbp_pos a) {
    return sbp_is_zero(a) ? 0 : (sbp_up(a) ? 1 : -1) * exp(sbp_log(a) / 2048.0);
}

const sbp_comp *sbp_comp_find(const char *name) {
    const sbp_comp *all[] = {SBP_NODES, SBP_ATTEND, SBP_EXPERTS, SBP_IMAGE};
    for (size_t k = 0; k < sizeof all / sizeof *all; k++)
        for (const sbp_comp *c = all[k]; c->name; c++)
            if (!strcmp(c->name, name)) return c;
    return NULL;
}

const char *sbp_keep_rows(sbp_node *n, int c) {
    n->out = (sbp_reg){n->in[0]->h, n->in[0]->w, c, NULL, n->in[0]->many};
    return NULL;
}

/* ---- building ---- */

static const sbp_weight *weight(const sbp_model *m, const char *names) {
    for (const char *p = names;;) {
        size_t n = strcspn(p, "|");
        const sbp_weight *w = sbp_model_weight(m, p, n);
        if (w || !p[n]) return w;
        p += n + 1;
    }
}

/* One argument: its letter, its text, and the number of its node. */
typedef struct { char kind; const char *text; int at; } argument;

static const char *bind_register(sbp_engine *e, argument a) {
    sbp_node *n = &e->node[a.at];
    int i = a.at - 1;
    while (i >= 0 && strcmp(e->m->top.op[i].out, a.text)) i--;
    if (i < 0) return "no such register before this line";
    n->in[n->nin++] = &e->node[i].out;
    e->node[i].last = a.at;
    return NULL;
}

static const char *bind_weight(sbp_engine *e, argument a) {
    sbp_node *n = &e->node[a.at];
    const sbp_weight *w = strcmp(a.text, "-") ? weight(e->m, a.text) : NULL;
    if (!w && strcmp(a.text, "-")) return "the model has no such weight";
    if (!w && a.kind != 'w') return "a matrix is needed";
    if (w && !(a.kind == 'w' ? w->kind == 16 : w->kind == 8 || (a.kind != 'e' && w->kind == 4)))
        return "the weight has another kind";
    if (w && w->parts && a.kind != 'x') return "the weight is of many experts";
    n->wt[n->nwt++] = w;
    return NULL;
}

static const char *bind_number(sbp_engine *e, argument a) {
    sbp_node *n = &e->node[a.at];
    double v = sbp_top_eval(&e->m->top, a.text);
    if (!isfinite(v) || (a.kind == 'i' && (v != floor(v) || fabs(v) > 1e9))) return "not a number of the right kind";
    n->num[n->nnum++] = v;
    return NULL;
}

/* Puts an argument in its node; returns what is wrong, or NULL. */
static const char *bind(sbp_engine *e, argument a) {
    if (a.kind == 'r') return bind_register(e, a);
    if (a.kind == 'i' || a.kind == 'd') return bind_number(e, a);
    return bind_weight(e, a);
}

static int trouble(const top_op *o, const char *arg, const char *why) {
    fprintf(stderr, "model file, line %d: %s %s: %s\n", o->line + 1, o->arg[0], arg, why);
    return -1;
}

static const char *size_trouble(const sbp_reg *r) {
    if (r->h < 1 || r->w < 1 || r->c < 1) return "the result is empty";
    int64_t rows = (int64_t)r->h * r->w;
    return rows > SBP_REG_MAX || rows * r->c > SBP_REG_MAX ? "the result is too large" : NULL;
}

static int build(sbp_engine *e, int at) {
    const top_op *o = &e->m->top.op[at];
    sbp_node *n = &e->node[at];
    n->comp = sbp_comp_find(o->arg[0]);
    n->line = o->line;
    n->last = at;
    if (!n->comp) return trouble(o, "", "no such component");
    int optional = 0, i = 1;
    for (const char *sig = n->comp->sig; *sig; sig++) {
        if (*sig == '?') { optional = 1; continue; }
        if (i >= o->n && optional) break;
        if (i >= o->n) return trouble(o, "", "too few arguments");
        const char *why = bind(e, (argument){*sig, o->arg[i], at});
        if (why) return trouble(o, o->arg[i], why);
        i++;
    }
    if (i < o->n) return trouble(o, o->arg[i], "one argument too many");
    const char *why = n->comp->shape(e, n);
    if (!why) why = size_trouble(&n->out);
    return why ? trouble(o, "", why) : 0;
}

/* When node i starts and ends: with its pass, if it has one. */
static int starts(const sbp_engine *e, int i) { return e->node[i].pass ? sbp_pass_span(e->node[i].pass).first : i; }
static int ends(const sbp_engine *e, int i) { return i < e->n && e->node[i].pass ? sbp_pass_span(e->node[i].pass).last : i; }

static size_t words_of(const sbp_reg *r) { return (size_t)r->h * r->w * r->c; }

/* Gives every node a buffer number; size gets the words each buffer needs.
   Registers share a buffer once their last reader has run, and an output never
   shares with an input of its own component. */
static int share(sbp_engine *e, size_t *size) {
    int *freeing = sbp_grab((size_t)e->n, sizeof *freeing);
    if (!freeing) return -1;
    e->node[e->n - 1].last = e->n;
    for (int i = 0; i < e->n; i++) {
        sbp_node *n = &e->node[i];
        int b = 0;
        if (n->inside) continue;
        while (b < e->nbuf && freeing[b] > starts(e, i)) b++;
        if (b == e->nbuf) e->nbuf++;
        n->buf = b;
        if (words_of(&n->out) > size[b]) size[b] = words_of(&n->out);
        freeing[b] = ends(e, n->last) + 1;
    }
    free(freeing);
    return 0;
}

static int place(sbp_engine *e) {
    size_t *size = sbp_grab((size_t)e->n, sizeof *size);
    e->buf = sbp_grab((size_t)e->n, sizeof *e->buf);
    int bad = !size || !e->buf || share(e, size);
    for (int b = 0; b < e->nbuf && !bad; b++) bad = !(e->buf[b] = sbp_grab(size[b], sizeof **e->buf));
    for (int i = 0; i < e->n && !bad; i++)
        if (!e->node[i].inside) e->node[i].out.v = e->buf[e->node[i].buf];
    free(size);
    return bad ? -1 : 0;
}

/* There is one current image, so every image line must give it the same size. */
static int one_image(const sbp_engine *e) {
    const sbp_reg *a = sbp_engine_sample(e);
    for (int i = 0; i < e->n; i++) {
        const sbp_reg *b = &e->node[i].out;
        if (strcmp(e->node[i].comp->name, "image") || (a->h == b->h && a->w == b->w && a->c == b->c)) continue;
        return trouble(&e->m->top.op[i], "", "an earlier image line has another size");
    }
    return 0;
}

/* Gives the registers of tokens of the first to nodes h rows. */
static void set_rows(sbp_engine *e, int to, int h) {
    for (int i = 0; i < to; i++)
        if (e->node[i].out.many) e->node[i].out.h = h;
}

static int build_all(sbp_engine *e) {
    int bad = 0;
    for (int i = 0; i < e->n && !bad; i++) {
        if (i == e->m->top.tail) set_rows(e, i, 1);
        bad = build(e, i);
    }
    set_rows(e, e->m->top.tail, e->batch);
    return bad;
}

int sbp_engine_open(sbp_engine *e, const sbp_model *m, sbp_setup s) {
    *e = (sbp_engine){.m = m, .cap = s.cap, .sum = s.sum, .n = m->top.nop, .batch = 1};
    if (s.batch > 1 && m->top.tail > 0) e->batch = s.batch < s.cap ? s.batch : s.cap;
    e->node = sbp_grab((size_t)e->n, sizeof *e->node);
    int bad = !e->node || e->n < 1 || build_all(e);
    if (!bad && !s.whole) bad = sbp_oracle_open(e, s.keep);
    if (!bad && !one_image(e) && !s.apart) bad = sbp_fuse(e);
    if (!bad && !one_image(e) && !place(e)) return 0;
    sbp_engine_close(e);
    return -1;
}

static int run_nodes(sbp_engine *e, int from, int to) {
    for (int i = from; i < to; i++) {
        sbp_node *n = &e->node[i];
        if (n->pass && starts(e, i) != i) continue;
        if (n->pass ? sbp_pass_run(e, n->pass) : n->comp->run(e, n)) return trouble(&e->m->top.op[i], "", "failed");
    }
    return 0;
}

/* Leaves the last token in the registers that are read after the output line. */
static void keep_last(sbp_engine *e) {
    for (int i = 0; i < e->m->top.tail; i++) {
        sbp_reg *r = &e->node[i].out;
        if (r->many && r->h > 1 && e->node[i].last >= e->m->top.tail)
            memcpy(r->v, r->v + (size_t)(r->h - 1) * r->c, (size_t)r->c * sizeof *r->v);
    }
    set_rows(e, e->m->top.tail, 1);
}

/* A batch of h tokens. */
static int run_rows(sbp_engine *e, int h, int want) {
    int tail = e->m->top.tail;
    set_rows(e, tail, h);
    if (run_nodes(e, 0, tail)) return -1;
    if (!want) return 0;
    keep_last(e);
    return run_nodes(e, tail, e->n);
}

int sbp_engine_run(sbp_engine *e, int want) {
    e->ids = NULL;
    return run_rows(e, 1, want);
}

int sbp_engine_feed(sbp_engine *e, sbp_span s) {
    int bad = s.pos < 0 || s.n < 1 || s.pos > e->cap - s.n;
    if (bad) fprintf(stderr, "no room for %d tokens from position %d: the engine holds %d\n", s.n, s.pos, e->cap);
    for (int i = 0; i < s.n && !bad; i += e->batch) {
        int h = s.n - i < e->batch ? s.n - i : e->batch;
        e->ids = s.id + i;
        e->pos = s.pos + i;
        bad = run_rows(e, h, i + h == s.n);
    }
    e->ids = NULL;
    return bad;
}

const sbp_reg *sbp_engine_out(const sbp_engine *e) { return &e->node[e->n - 1].out; }

const sbp_reg *sbp_engine_sample(const sbp_engine *e) {
    for (int i = 0; i < e->n; i++)
        if (!strcmp(e->node[i].comp->name, "image")) return &e->node[i].out;
    return NULL;
}

void sbp_engine_close(sbp_engine *e) {
    for (int i = 0; e->node && i < e->n; i++)
        if (e->node[i].comp && e->node[i].comp->drop && e->node[i].state) e->node[i].comp->drop(&e->node[i]);
    sbp_fuse_close(e);
    sbp_oracle_close(e);
    for (int b = 0; e->buf && b < e->nbuf; b++) free(e->buf[b]);
    free(e->buf);
    free(e->node);
    *e = (sbp_engine){0};
}

void sbp_engine_show(const sbp_engine *e) {
    for (int i = 0; i < e->n; i++) {
        const top_op *o = &e->m->top.op[i];
        const sbp_reg *r = &e->node[i].out;
        if (i == e->m->top.tail && i) printf("output\n");
        printf("%4d  %s [%d %d %d] =", i, o->out, r->h, r->w, r->c);
        for (int k = 0; k < o->n; k++) printf(" %s", o->arg[k]);
        printf("\n");
    }
    printf("%d components, %d buffers, %d passes of several components\n", e->n, e->nbuf, e->npass);
}
