/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* sbp_quant — a model's GGUF file or safetensors folder to SBP words.

   The model's top-level file says which weights there are: each weight a
   component names is converted to the kind that component takes. A matrix
   becomes SBP4 or SBP8 codes in blocks (P12G quant_near, quant): of 64
   where 64 divides the length of its rows, else of 32 (P12K blk_for). Each
   block's base is a code of the rebase line. An SBP8 base holds its whole
   block; an SBP4 block is divided by its largest entry and its base has the
   least squared error, so large weights count most. Norm gains, biases and
   other small arrays stay SBP16 words. The matrix of the logits is stored a
   second time in SBP4: its oracle (sbp_oracle.c). */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_pass.h"
#include "sbp_src.h"
#include "sbp_util.h"

/* Squares of the weights and of their errors, for the report. */
typedef struct { double sum, err; } tally;
typedef struct { const src_stack *t; sbp_weight *w; tally *sum; } job;

static int source_row(const src_stack *t, int64_t r, sbp_pos *out) {
    return sbp_src_row(&t->part[r / t->part->rows], r % t->part->rows, out);
}

static void count_error(tally *k, sbp_pos was, sbp_pos is) {
    double a = sbp_to_double(was), d = sbp_to_double(is) - a;
    k->sum += a * a;
    k->err += d * d;
}

/* Rows lane by lane: threads take whole groups of eight, which share bytes.
   -1 if a row holds an infinity or NaN, or there is no memory. */
static int quant_group(const job *j, int g) {
    sbp_mat *m = &j->w->m;
    int n = m->cols;
    tally k = {0, 0};
    sbp_pos *w = sbp_grab((size_t)n, sizeof *w), *back = sbp_grab((size_t)n, sizeof *back);
    int bad = !w || !back;
    for (int r = g * SBP_LANES; r < (g + 1) * SBP_LANES && r < m->rows && !bad; r++) {
        int from = sbp_row_of(j->w, r);
        if (from < 0) continue;
        bad = source_row(j->t, from, w) || sbp_mat_set_row(m, r, w);
        if (bad) break;
        sbp_mat_get_row(m, r, back);
        for (int i = 0; i < n; i++) count_error(&k, w[i], back[i]);
    }
#pragma omp critical
    { j->sum->sum += k.sum; j->sum->err += k.err; }
    free(w);
    free(back);
    return bad ? -1 : 0;
}

/* wide: SBP8 for every matrix. blocks: matrices in blocks of 32 and of 64. */
typedef struct { const sbp_src *s; sbp_model *m; int wide; tally four, eight, oracle; int blocks[2]; } work;

static int fill_words(const src_stack *t, sbp_weight *w) {
    w->w = sbp_grab((size_t)sbp_count(w), sizeof *w->w);
    int bad = !w->w;
    for (int64_t r = 0; r < w->rows && !bad; r++) bad = source_row(t, r, w->w + r * w->cols) != 0;
    return bad;
}

static int fill_codes(work *k, const src_stack *t, sbp_weight *w) {
    w->m.blk = (int32_t)sx_blk_for(w->cols);
    k->blocks[w->m.blk == SBP_BLK_MAX]++;
    if (sbp_weight_alloc(w)) return -1;
    int oracle = !strncmp(w->name, SBP_ORACLE_NAME, strlen(SBP_ORACLE_NAME));
    job j = {t, w, oracle ? &k->oracle : w->kind == 4 ? &k->four : &k->eight};
    int bad = 0;
#pragma omp parallel for schedule(dynamic, 8) reduction(| : bad)
    for (int g = 0; g < w->m.groups; g++) bad |= quant_group(&j, g) != 0;
    return bad;
}

/* A weight to make, and what of. */
typedef struct { const char *name; int kind; src_stack from; } order;

static int convert(work *k, const order *o) {
    sbp_model *m = k->m;
    const src_tensor *t = o->from.part;
    int64_t rows = t->rows * o->from.n;
    if (t->type == SRC_OTHER)
        return fprintf(stderr, "%s is already quantized or not a float type; give an F32, F16 or BF16 model\n", t->name), -1;
    if (rows > SBP_DIM_MAX || t->cols > SBP_DIM_MAX) return fprintf(stderr, "%s is too large\n", t->name), -1;
    sbp_weight *list = sbp_more(m->weight, m->n, sizeof *list);
    if (!list) return -1;
    m->weight = list;
    sbp_weight *w = &list[m->n];
    *w = (sbp_weight){.name = sbp_copy(o->name, strlen(o->name)), .kind = o->kind, .rows = (int32_t)rows, .cols = (int32_t)t->cols, .parts = o->from.all};
    if (!w->name) return -1;
    m->n++;
    int bad = o->kind == 16 ? fill_words(&o->from, w) : fill_codes(k, &o->from, w);
    if (bad) fprintf(stderr, "%s holds an infinity or NaN, or there is no memory for it\n", o->name);
    return bad ? -1 : 0;
}

/* The weight name of a component's argument; 1 if the source has none. */
static int make(work *k, const char *name, char letter) {
    order o = {name, letter == 'w' ? 16 : letter == 'e' || k->wide ? 8 : 4, {NULL, 0, 0}};
    if (letter != 'x') {
        src_tensor one;
        const src_tensor *t = sbp_src_get(k->s, name);
        if (!t) return 1;
        one = *t;
        o.from = (src_stack){&one, 1, 0};
        return convert(k, &o);
    }
    if (sbp_src_experts(k->s, name, &o.from)) return -1;
    int bad = o.from.n ? convert(k, &o) : 1;
    free(o.from.part);
    return bad;
}

/* The first of the names A|B that the source has, converted once. */
static int need(work *k, const char *names, char letter) {
    for (const char *p = names;;) {
        char one[256];
        size_t n = strcspn(p, "|");
        snprintf(one, sizeof one, "%.*s", (int)(n < 255 ? n : 255), p);
        if (sbp_model_weight(k->m, one, strlen(one))) return 0;
        int made = make(k, one, letter);
        if (made <= 0) return made;
        if (!p[n]) break;
        p += n + 1;
    }
    fprintf(stderr, "the model has no tensor %s\n", names);
    return -1;
}

static int op_weights(work *k, const top_op *o) {
    const sbp_comp *c = sbp_comp_find(o->arg[0]);
    int i = 1, bad = !c;
    if (!c) fprintf(stderr, "no component %s\n", o->arg[0]);
    for (const char *s = c ? c->sig : ""; *s && i < o->n && !bad; s++) {
        if (*s == '?') continue;
        if (strchr("mxew", *s) && strcmp(o->arg[i], "-")) bad = need(k, o->arg[i], *s);
        i++;
    }
    if (bad) fprintf(stderr, "model file, line %d\n", o->line + 1);
    return bad;
}

static int arch_ok(const sbp_top *t, const char *arch) {
    size_t n = strlen(arch);
    for (const char *p = t->arch; *p; p += strspn(p, " \t")) {
        size_t k = strcspn(p, " \t");
        if (k == n && !memcmp(p, arch, n)) return 1;
        p += k;
    }
    fprintf(stderr, "the model is a '%s'; this model file is for: %s\n", arch, t->arch);
    return 0;
}

static void report(const char *name, tally k) {
    if (k.sum > 0) fprintf(stderr, "%s rms error over rms weight %.4f\n", name, sqrt(k.err / k.sum));
}

/* Opens the program, which checks every shape, and adds the oracle its last
   matrix needs. */
static int add_oracle(work *k) {
    sbp_engine e;
    if (sbp_engine_open(&e, k->m, (sbp_setup){1, SBP_SUM_WORD, 1, 0, 1, 0})) return -1;
    const sbp_node *n = sbp_last_matrix(&e);
    const src_tensor *t = n ? sbp_src_get(k->s, n->wt[0]->name) : NULL;
    size_t len = strlen(SBP_ORACLE_NAME) + (n ? strlen(n->wt[0]->name) : 0) + 1;
    char *name = sbp_grab(len, 1);
    if (name && n) snprintf(name, len, SBP_ORACLE_NAME "%s", n->wt[0]->name);
    int bad = !name || (n && !t), none = !n;
    sbp_engine_close(&e);
    if (!bad && !none) {
        src_tensor one = *t;
        bad = convert(k, &(order){name, 4, {&one, 1, 0}});
    }
    free(name);
    if (bad || none || sbp_engine_open(&e, k->m, (sbp_setup){1, SBP_SUM_WORD, 1, 0, 0, 0})) return bad || !none ? -1 : 0;
    sbp_engine_close(&e);
    return 0;
}

static int build(work *k, sbp_src *s, const char *text) {
    sbp_model *m = k->m;
    if (sbp_top_parse(&m->top, text, (top_keys){sbp_src_key, s, sbp_src_has})) return -1;
    if (!arch_ok(&m->top, s->arch) || sbp_src_rename(s, &m->top)) return -1;
    if (!strcmp(m->top.family, "tokens") && !s->tok.n) {
        fprintf(stderr, "the model has no BPE tokenizer this program can read\n");
        return -1;
    }
    for (int i = 0; i < m->top.nop; i++)
        if (op_weights(k, &m->top.op[i])) return -1;
    m->tok = s->tok;
    s->tok = (sbp_tok){0};
    if (add_oracle(k)) return -1;
    fprintf(stderr, "%d components, %d weights\n", m->top.nop, m->n);
    fprintf(stderr, "%d matrices in blocks of 64 weights, %d in blocks of 32\n", k->blocks[1], k->blocks[0]);
    report("SBP4", k->four);
    report("SBP8", k->eight);
    report("SBP4 oracle", k->oracle);
    return 0;
}

int main(int argc, char **argv) {
    int wide = 0, bad = argc < 4;
    for (int i = 4; i < argc; i++) {
        if (!strcmp(argv[i], "--sbp8")) wide = 1;
        else bad = 1;
    }
    if (bad) {
        fprintf(stderr, "usage: %s <model.top> <model.gguf | safetensors folder> <out.sbp> [options]\n"
                "  --sbp8  SBP8 codes for every matrix\n", argv[0]);
        return 2;
    }
    sbp_src s = {0};
    sbp_model m = {0};
    work k = {&s, &m, wide, {0, 0}, {0, 0}, {0, 0}, {0, 0}};
    sbp_ops_init();
    char *text = sbp_top_read(argv[1]);
    bad = !text || sbp_src_open(&s, argv[2]) || build(&k, &s, text) || sbp_model_save(&m, argv[3]);
    sbp_src_close(&s);
    sbp_model_free(&m);
    free(text);
    return bad ? 1 : 0;
}
