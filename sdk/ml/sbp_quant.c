/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* sbp_quant — a model's GGUF file or safetensors folder to SBP words.

   The model's top-level file says which weights there are: each weight a
   component names is converted to the kind that component takes. A matrix
   becomes SBP4 or SBP8 codes in blocks of 32 (P12G quant): each block's
   base is a code of the rebase line. An SBP8 base holds its whole block; an
   SBP4 base has the least squared error, so large weights count most. Norm gains,
   biases and other small arrays stay SBP16 words. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_engine.h"
#include "sbp_src.h"

/* Squares of the weights and of their errors, for the report. */
typedef struct { double sum, err; } tally;
typedef struct { const src_tensor *t; sbp_mat *m; tally *sum; } job;

/* Rows lane by lane: threads take whole groups of eight, which share bytes. */
static int quant_group(const job *j, int g) {
    int n = (int)j->t->cols, bad = 0;
    sbp_pos *w = sbp_grab((size_t)n, sizeof *w), *back = sbp_grab((size_t)n, sizeof *back);
    double sum = 0, err = 0;
    for (int r = g * SBP_LANES; r < (g + 1) * SBP_LANES && r < j->m->rows; r++) {
        bad |= sbp_src_row(j->t, r, w);
        if (bad) break;
        sbp_mat_set_row(j->m, r, w);
        sbp_mat_get_row(j->m, r, back);
        for (int i = 0; i < n; i++) {
            double a = sbp_to_double(w[i]), d = sbp_to_double(back[i]) - a;
            sum += a * a;
            err += d * d;
        }
    }
#pragma omp critical
    { j->sum->sum += sum; j->sum->err += err; }
    free(w);
    free(back);
    return bad;
}

typedef struct { const sbp_src *s; sbp_model *m; int wide; tally four, eight; } work;

static int convert(work *k, const src_tensor *t, int kind) {
    sbp_model *m = k->m;
    if (t->type == SRC_OTHER) {
        fprintf(stderr, "%s is already quantized or not a float type; give an F32, F16 or BF16 model\n", t->name);
        return -1;
    }
    sbp_weight *a = realloc(m->weight, (size_t)(m->n + 1) * sizeof *a);
    if (!a) { fprintf(stderr, "out of memory\n"); exit(1); }
    m->weight = a;
    sbp_weight *w = &a[m->n++];
    *w = (sbp_weight){.name = strdup(t->name), .kind = kind, .rows = (int32_t)t->rows, .cols = (int32_t)t->cols};
    int bad = 0;
    if (kind == 16) {
        w->w = sbp_grab((size_t)t->rows * (size_t)t->cols, sizeof *w->w);
        for (int64_t r = 0; r < t->rows; r++) bad |= sbp_src_row(t, r, w->w + r * t->cols);
    } else {
        sbp_mat_alloc(&w->m, kind, w->rows, w->cols);
        job j = {t, &w->m, kind == 4 ? &k->four : &k->eight};
#pragma omp parallel for schedule(dynamic, 8) reduction(| : bad)
        for (int g = 0; g < w->m.groups; g++) bad |= quant_group(&j, g) != 0;
    }
    if (bad) fprintf(stderr, "%s holds an infinity or NaN\n", t->name);
    return bad ? -1 : 0;
}

/* The first of the names A|B that the source has, converted once. */
static int need(work *k, const top_op *o, const char *names, int kind) {
    char one[256];
    for (const char *p = names;;) {
        size_t n = strcspn(p, "|");
        snprintf(one, sizeof one, "%.*s", (int)n, p);
        if (sbp_model_weight(k->m, one, strlen(one))) return 0;
        const src_tensor *t = sbp_src_get(k->s, one);
        if (t) return convert(k, t, kind);
        if (!p[n]) break;
        p += n + 1;
    }
    fprintf(stderr, "model file, line %d: the model has no tensor %s\n", o->line + 1, names);
    return -1;
}

static int op_weights(work *k, const top_op *o) {
    const sbp_comp *c = sbp_comp_find(o->arg[0]);
    if (!c) { fprintf(stderr, "model file, line %d: no component %s\n", o->line + 1, o->arg[0]); return -1; }
    int i = 1;
    for (const char *s = c->sig; *s && i < o->n; s++) {
        if (*s == '?') continue;
        int kind = *s == 'm' ? (k->wide ? 8 : 4) : *s == 'e' ? 8 : *s == 'w' ? 16 : 0;
        if (kind && strcmp(o->arg[i], "-") && need(k, o, o->arg[i], kind)) return -1;
        i++;
    }
    return 0;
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

static int build(work *k, sbp_src *s, const char *text) {
    sbp_model *m = k->m;
    if (sbp_top_parse(&m->top, text, (top_keys){sbp_src_key, s})) return -1;
    if (!arch_ok(&m->top, s->arch) || sbp_src_rename(s, &m->top)) return -1;
    if (!strcmp(m->top.family, "tokens") && !s->tok.n) {
        fprintf(stderr, "the model has no BPE tokenizer this program can read\n");
        return -1;
    }
    for (int i = 0; i < m->top.nop; i++)
        if (op_weights(k, &m->top.op[i])) return -1;
    m->tok = s->tok;
    s->tok = (sbp_tok){0};
    /* Opening it checks every shape. */
    sbp_engine e;
    if (sbp_engine_open(&e, m, 1, SBP_SUM_WORD)) return -1;
    sbp_engine_close(&e);
    fprintf(stderr, "%d components, %d weights\n", m->top.nop, m->n);
    if (k->four.sum > 0) fprintf(stderr, "SBP4 rms error over rms weight %.4f\n", sqrt(k->four.err / k->four.sum));
    if (k->eight.sum > 0) fprintf(stderr, "SBP8 rms error over rms weight %.4f\n", sqrt(k->eight.err / k->eight.sum));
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
    sbp_src s;
    sbp_model m = {0};
    work k = {&s, &m, wide, {0, 0}, {0, 0}};
    sbp_ops_init();
    char *text = sbp_top_read(argv[1]);
    if (!text || sbp_src_open(&s, argv[2])) return 1;
    bad = build(&k, &s, text) || sbp_model_save(&m, argv[3]);
    sbp_src_close(&s);
    sbp_model_free(&m);
    free(text);
    return bad ? 1 : 0;
}
