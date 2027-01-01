/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_model.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* One walk over the model serves both directions, so the file's order is
   written once. */
typedef struct { FILE *f; int save, bad; } port;

static const char MAGIC[9] = "SBPTOP04";

static void move(port *p, void *x, size_t n) {
    if (p->bad || !n) return;
    size_t k = p->save ? fwrite(x, 1, n, p->f) : fread(x, 1, n, p->f);
    if (k != n) p->bad = 1;
}

static void move_mat(port *p, sbp_weight *w) {
    sbp_mat *m = &w->m;
    if (!p->save) sbp_mat_alloc(m, w->kind, w->rows, w->cols);
    size_t blocks = (size_t)m->groups * m->nblk * SBP_LANES;
    move(p, m->codes, sbp_mat_bytes(m));
    move(p, m->base, blocks * sizeof *m->base);
    move(p, m->shift, blocks * sizeof *m->shift);
    move(p, m->row, (size_t)m->groups * SBP_LANES);
}

/* SBP16 words as a code and a base. */
static void move_words(port *p, sbp_weight *w) {
    size_t n = (size_t)w->rows * w->cols;
    uint16_t *code = calloc(n, sizeof *code);
    int32_t *base = calloc(n, sizeof *base);
    if (!p->save) w->w = calloc(n, sizeof *w->w);
    if (!code || !base || !w->w) p->bad = 1;
    for (size_t i = 0; i < n && p->save && !p->bad; i++) {
        if (sbp_is_zero(w->w[i])) continue;
        sbp_word a = sx_wput(sbp_up(w->w[i]), sbp_log(w->w[i]));
        code[i] = (uint16_t)a.c;
        base[i] = (int32_t)a.b;
    }
    move(p, code, n * sizeof *code);
    move(p, base, n * sizeof *base);
    for (size_t i = 0; i < n && !p->save && !p->bad; i++)
        w->w[i] = sbp_from_word((sbp_word){.c = code[i], .b = base[i], .on = base[i] != 0});
    free(code);
    free(base);
}

static void move_str(port *p, char **s) {
    int32_t n = p->save ? (int32_t)strlen(*s) : 0;
    move(p, &n, sizeof n);
    if (p->bad || n < 0 || n > 1 << 24) { p->bad = 1; return; }
    if (!p->save) *s = calloc((size_t)n + 1, 1);
    if (!*s) { p->bad = 1; return; }
    move(p, *s, (size_t)n);
}

static void move_tok(port *p, sbp_tok *t) {
    int32_t h[3] = {t->n, t->nmerge, t->split};
    move(p, h, sizeof h);
    if (p->bad || h[0] < 0 || h[1] < 0 || h[0] > 1 << 22 || h[1] > 1 << 22) { p->bad = 1; return; }
    if (!p->save) sbp_tok_alloc(t, h[0], h[1]);
    t->split = h[2];
    for (int i = 0; i < t->n && !p->bad; i++) move_str(p, &t->str[i]);
    for (int i = 0; i < t->nmerge && !p->bad; i++) move_str(p, &t->merge[i]);
    move(p, t->special, (size_t)t->n);
    if (!p->save && !p->bad) sbp_tok_index(t);
}

static void move_weight(port *p, sbp_weight *w) {
    int32_t h[3] = {w->kind, w->rows, w->cols};
    move_str(p, &w->name);
    move(p, h, sizeof h);
    if (p->bad || (h[0] != 4 && h[0] != 8 && h[0] != 16) || h[1] < 1 || h[2] < 1
        || (int64_t)h[1] * h[2] > (int64_t)1 << 34) {
        p->bad = 1;
        return;
    }
    w->kind = h[0]; w->rows = h[1]; w->cols = h[2];
    if (w->kind == 16) move_words(p, w);
    else move_mat(p, w);
}

typedef struct { top_num *k; int n; } key_list;

static int find_key(void *ctx, const char *key, double *val) {
    const key_list *l = ctx;
    for (int i = 0; i < l->n; i++)
        if (!strcmp(l->k[i].name, key)) { *val = l->k[i].val; return 1; }
    return 0;
}

/* The text and its config keys; reading parses it again. */
static void move_top(port *p, sbp_top *t) {
    char *text = t->text;
    int32_t n = t->nfound;
    move_str(p, &text);
    move(p, &n, sizeof n);
    if (p->bad || n < 0 || n > 1 << 16) { p->bad = 1; return; }
    key_list l = {p->save ? t->found : calloc((size_t)n + 1, sizeof *l.k), n};
    for (int i = 0; i < n && !p->bad; i++) {
        move_str(p, &l.k[i].name);
        move(p, &l.k[i].val, sizeof l.k[i].val);
    }
    if (p->save) return;
    if (!p->bad && sbp_top_parse(t, text, (top_keys){find_key, &l})) p->bad = 1;
    for (int i = 0; i < n; i++) free(l.k[i].name);
    free(l.k);
    free(text);
}

static void move_model(port *p, sbp_model *m) {
    char magic[8];
    memcpy(magic, MAGIC, 8);
    move(p, magic, 8);
    if (p->bad || memcmp(magic, MAGIC, 8)) { p->bad = 1; return; }
    move_top(p, &m->top);
    if (!p->bad) move_tok(p, &m->tok);
    int32_t n = m->n;
    move(p, &n, sizeof n);
    if (p->bad || n < 0 || n > 1 << 20) { p->bad = 1; return; }
    if (!p->save) m->weight = calloc((size_t)n + 1, sizeof *m->weight);
    m->n = n;
    for (int i = 0; i < n && !p->bad; i++) move_weight(p, &m->weight[i]);
}

int sbp_model_save(sbp_model *m, const char *path) {
    port p = {fopen(path, "wb"), 1, 0};
    if (!p.f) { perror(path); return -1; }
    move_model(&p, m);
    if (fclose(p.f)) p.bad = 1;
    if (p.bad) fprintf(stderr, "%s: write failed\n", path);
    return p.bad ? -1 : 0;
}

int sbp_model_load(sbp_model *m, const char *path) {
    *m = (sbp_model){0};
    port p = {fopen(path, "rb"), 0, 0};
    if (!p.f) { perror(path); return -1; }
    move_model(&p, m);
    fclose(p.f);
    if (!p.bad) return 0;
    fprintf(stderr, "%s: not an SBP model of this version, or cut short\n", path);
    sbp_model_free(m);
    return -1;
}

void sbp_model_free(sbp_model *m) {
    for (int i = 0; i < m->n; i++) {
        sbp_mat_free(&m->weight[i].m);
        free(m->weight[i].w);
        free(m->weight[i].name);
    }
    free(m->weight);
    sbp_tok_free(&m->tok);
    sbp_top_free(&m->top);
    *m = (sbp_model){0};
}

sbp_weight *sbp_model_weight(const sbp_model *m, const char *name, size_t n) {
    for (int i = 0; i < m->n; i++)
        if (!strncmp(m->weight[i].name, name, n) && !m->weight[i].name[n]) return &m->weight[i];
    return NULL;
}
