/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* The oracle of the last matrix (masked of P12M). sbp_quant stores the matrix a
   second time, in SBP4. That one is multiplied first, for every token. Only the
   groups of eight rows that hold its largest words are multiplied in SBP8;
   every other row gets the word at the lower end of the line. The largest word
   is the full matrix's whenever its group was chosen. */
#include <stdio.h>
#include <stdlib.h>

#include "sbp_pass.h"
#include "sbp_util.h"

struct sbp_oracle {
    const sbp_node *node;
    const sbp_mat *narrow;
    int keep;       /* groups */
    sbp_vec x;
    sbp_pos *rough; /* the narrow matrix's words */
    int32_t *best;  /* the largest of each group */
    int *pick;
};

const sbp_node *sbp_last_matrix(const sbp_engine *e) {
    for (int i = e->n - 1; i >= e->m->top.tail && e->m->top.tail; i--) {
        const sbp_node *n = &e->node[i];
        if (sbp_is_matrix(n)) return n->wt[0]->m.bits == 8 && sbp_rows(&n->out) == 1 ? n : NULL;
    }
    return NULL;
}

int sbp_oracle_open(sbp_engine *e, int keep) {
    const sbp_node *n = sbp_last_matrix(e);
    if (!n) return 0;
    const sbp_weight *w = sbp_model_oracle(e->m, n->wt[0]);
    if (!w) {
        fprintf(stderr, "the model has no oracle for %s: quantize it again\n", n->wt[0]->name);
        return -1;
    }
    sbp_oracle *o = e->oracle = sbp_grab(1, sizeof *o);
    if (!o) return -1;
    o->node = n;
    o->narrow = &w->m;
    o->keep = keep < 1 ? SBP_ORACLE_KEEP : keep;
    if (o->keep > w->m.groups) o->keep = w->m.groups;
    o->rough = sbp_grab((size_t)w->m.rows, sizeof *o->rough);
    o->best = sbp_grab((size_t)w->m.groups, sizeof *o->best);
    o->pick = sbp_grab((size_t)o->keep, sizeof *o->pick);
    return !o->rough || !o->best || !o->pick || sbp_vec_for(&o->x, &w->m) ? -1 : 0;
}

void sbp_oracle_close(sbp_engine *e) {
    sbp_oracle *o = e->oracle;
    if (!o) return;
    sbp_vec_free(&o->x);
    free(o->rough);
    free(o->best);
    free(o->pick);
    free(o);
    e->oracle = NULL;
}

const sbp_node *sbp_oracle_node(const sbp_oracle *o) { return o ? o->node : NULL; }

/* ---- choosing ---- */

/* Puts heap[i] below the smaller ones under it: the least word is at 0. */
static void sink(const sbp_oracle *o, int i) {
    int *heap = o->pick;
    for (int k; (k = 2 * i + 1) < o->keep; i = k) {
        if (k + 1 < o->keep && o->best[heap[k + 1]] < o->best[heap[k]]) k++;
        if (o->best[heap[i]] <= o->best[heap[k]]) return;
        int h = heap[i];
        heap[i] = heap[k];
        heap[k] = h;
    }
}

/* pick gets the keep groups with the largest words. */
static void choose(const sbp_oracle *o) {
    for (int g = 0; g < o->keep; g++) o->pick[g] = g;
    for (int i = o->keep / 2; i-- > 0;) sink(o, i);
    for (int g = o->keep; g < o->narrow->groups; g++) {
        if (o->best[g] <= o->best[o->pick[0]]) continue;
        o->pick[0] = g;
        sink(o, 0);
    }
}

/* ---- running ---- */

/* The rows of group g, which starts at row from. */
static int lanes_of(const sbp_mat *m, int from) { return m->rows - from < SBP_LANES ? m->rows - from : SBP_LANES; }

/* Group g in SBP8, from the words in rough that the narrow matrix started at. */
static void exact_group(const sbp_oracle *o, sbp_sum sum, int g) {
    const sbp_node *n = o->node;
    int from = g * SBP_LANES, lanes = lanes_of(o->narrow, from);
    const sbp_pos *b = n->nwt > 1 && n->wt[1] ? n->wt[1]->w + from : NULL;
    sbp_pos w[SBP_LANES] = {{0}};
    for (int l = 0; l < lanes && b; l++) w[l] = b[l];
    sbp_group_times(&(sbp_product){&n->wt[0]->m, &o->x, sum}, (size_t)g, w);
    for (int l = 0; l < lanes; l++) n->out.v[from + l] = w[l];
}

int sbp_oracle_run(const sbp_engine *e) {
    sbp_oracle *o = e->oracle;
    const sbp_node *n = o->node;
    const sbp_pos *b = n->nwt > 1 && n->wt[1] ? n->wt[1]->w : NULL, low = sbp_put(0, SBP_SPAN);
    for (int i = 0; i < o->narrow->rows; i++) o->rough[i] = b ? b[i] : SBP_ZERO_WORD;
    sbp_quant8(&o->x, n->in[0]->v, n->in[0]->c);
    sbp_gemv(&(sbp_product){o->narrow, &o->x, e->sum}, o->rough);
    for (int g = 0; g < o->narrow->groups; g++) {
        const sbp_pos *w = o->rough + (size_t)g * SBP_LANES;
        o->best[g] = w[sbp_largest(w, lanes_of(o->narrow, g * SBP_LANES))].at;
    }
    choose(o);
    for (int i = 0; i < n->out.c; i++) n->out.v[i] = low;
#pragma omp parallel for schedule(static)
    for (int k = 0; k < o->keep; k++) exact_group(o, e->sum, o->pick[k]);
    return 0;
}
