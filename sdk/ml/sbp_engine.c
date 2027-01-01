/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_engine.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void *sbp_grab(size_t n, size_t size) {
    void *p = calloc(n ? n : 1, size);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(1); }
    return p;
}

sbp_pos sbp_to_word(double v) {
    int e;
    double m = frexp(fabs(v), &e);
    return sbp_from_word(sx_of_bin(v >= 0, (int64_t)(m * (1 << 24)), e - 24));
}

double sbp_to_double(sbp_pos a) {
    return sbp_is_zero(a) ? 0 : (sbp_up(a) ? 1 : -1) * exp(sbp_log(a) / 2048.0);
}

const sbp_comp *sbp_comp_find(const char *name) {
    const sbp_comp *all[] = {SBP_NODES, SBP_IMAGE};
    for (int k = 0; k < 2; k++)
        for (const sbp_comp *c = all[k]; c->name; c++)
            if (!strcmp(c->name, name)) return c;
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

/* Gives argument a its place by its letter; returns what is wrong. */
static const char *bind(sbp_engine *e, sbp_node *n, char kind, const char *a, int at) {
    if (kind == 'r') {
        for (int i = at - 1; i >= 0; i--)
            if (!strcmp(e->m->top.op[i].out, a)) {
                n->in[n->nin++] = &e->node[i].out;
                e->node[i].last = at;
                return NULL;
            }
        return "no such register before this line";
    }
    if (kind == 'i' || kind == 'd') {
        double v = sbp_top_eval(&e->m->top, a);
        if (isnan(v) || (kind == 'i' && (v != floor(v) || fabs(v) > 1e9))) return "not a number of the right kind";
        n->num[n->nnum++] = v;
        return NULL;
    }
    const sbp_weight *w = strcmp(a, "-") ? weight(e->m, a) : NULL;
    if (!w && strcmp(a, "-")) return "the model has no such weight";
    if (!w && kind != 'w') return "a matrix is needed";
    if (w && (kind == 'w') != (w->kind == 16)) return "the weight has another kind";
    n->wt[n->nwt++] = w;
    return NULL;
}

static int trouble(const top_op *o, const char *arg, const char *why) {
    fprintf(stderr, "model file, line %d: %s %s: %s\n", o->line + 1, o->arg[0], arg, why);
    return -1;
}

static int build(sbp_engine *e, int at) {
    const top_op *o = &e->m->top.op[at];
    sbp_node *n = &e->node[at];
    n->comp = sbp_comp_find(o->arg[0]);
    n->line = o->line;
    n->last = at;
    if (!n->comp) return trouble(o, "", "no such component");
    const char *sig = n->comp->sig;
    int optional = 0, i = 1;
    for (; *sig; sig++) {
        if (*sig == '?') { optional = 1; continue; }
        if (i >= o->n) {
            if (optional) break;
            return trouble(o, "", "too few arguments");
        }
        const char *why = bind(e, n, *sig, o->arg[i], at);
        if (why) return trouble(o, o->arg[i], why);
        i++;
    }
    if (i < o->n) return trouble(o, o->arg[i], "one argument too many");
    const char *why = n->comp->shape(e, n);
    return why ? trouble(o, "", why) : 0;
}

static size_t words_of(const sbp_reg *r) { return (size_t)r->h * r->w * r->c; }

/* Registers share buffers once their last reader has run. An output never
   shares with an input of its own component. */
static void place(sbp_engine *e) {
    size_t *size = sbp_grab((size_t)e->n, sizeof *size);
    int *freeing = sbp_grab((size_t)e->n, sizeof *freeing);
    e->node[e->n - 1].last = e->n;
    for (int i = 0; i < e->n; i++) {
        sbp_node *n = &e->node[i];
        int b = 0;
        while (b < e->nbuf && freeing[b] > i) b++;
        if (b == e->nbuf) e->nbuf++;
        n->buf = b;
        if (words_of(&n->out) > size[b]) size[b] = words_of(&n->out);
        freeing[b] = n->last + 1;
    }
    e->buf = sbp_grab((size_t)e->nbuf, sizeof *e->buf);
    for (int b = 0; b < e->nbuf; b++) e->buf[b] = sbp_grab(size[b], sizeof **e->buf);
    for (int i = 0; i < e->n; i++) e->node[i].out.v = e->buf[e->node[i].buf];
    free(size);
    free(freeing);
}

int sbp_engine_open(sbp_engine *e, const sbp_model *m, int cap, sbp_sum sum) {
    *e = (sbp_engine){.m = m, .cap = cap, .sum = sum, .n = m->top.nop};
    e->node = sbp_grab((size_t)e->n, sizeof *e->node);
    for (int i = 0; i < e->n; i++)
        if (build(e, i)) { sbp_engine_close(e); return -1; }
    place(e);
    return 0;
}

const sbp_reg *sbp_engine_run(sbp_engine *e, int want) {
    int end = want ? e->n : e->m->top.tail;
    for (int i = 0; i < end; i++) e->node[i].comp->run(e, &e->node[i]);
    return want ? &e->node[e->n - 1].out : NULL;
}

void sbp_engine_close(sbp_engine *e) {
    for (int i = 0; e->node && i < e->n; i++)
        if (e->node[i].comp && e->node[i].comp->drop && e->node[i].state) e->node[i].comp->drop(&e->node[i]);
    for (int b = 0; b < e->nbuf; b++) free(e->buf[b]);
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
    printf("%d components, %d buffers\n", e->n, e->nbuf);
}
