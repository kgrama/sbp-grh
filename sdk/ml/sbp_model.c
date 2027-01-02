/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_model.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_util.h"

/* One walk over the model serves both directions, so the file's order is
   written once. left: bytes of the file not yet read. head: the numbers
   a weight starts with; older files have fewer. */
typedef struct { FILE *f; int save, bad; int64_t left; int head; } port;

static const char MAGIC[9] = "SBPTOP06";
enum { HEAD = 5 };

static void move(port *p, void *x, size_t n) {
    if (p->bad || !n) return;
    size_t k = p->save ? fwrite(x, 1, n, p->f) : fread(x, 1, n, p->f);
    if (k != n) p->bad = 1;
    p->left -= (int64_t)n;
}

/* Marks the file bad if it is read and has fewer than n bytes left. */
static int enough(port *p, int64_t n) {
    if (!p->save && n > p->left) p->bad = 1;
    return !p->bad;
}

int sbp_weight_alloc(sbp_weight *w) {
    int64_t n = w->parts ? w->parts : 1, each = w->rows / n;
    int64_t rows = w->parts ? n * ((each + SBP_LANES - 1) / SBP_LANES * SBP_LANES) : w->rows;
    if (rows > SBP_DIM_MAX) return fprintf(stderr, "%s is too large\n", w->name), -1;
    return sbp_mat_alloc(&w->m, (sbp_shape){w->kind, (int32_t)rows, w->cols, w->m.blk});
}

static void move_mat(port *p, sbp_weight *w) {
    sbp_mat *m = &w->m;
    if (!enough(p, sbp_count(w) * w->kind / 8)) return;
    if (!p->save && sbp_weight_alloc(w)) { p->bad = 1; return; }
    size_t blocks = (size_t)m->groups * m->nblk * SBP_LANES;
    move(p, m->codes, sbp_mat_bytes(m));
    move(p, m->base, blocks * sizeof *m->base);
    move(p, m->shift, blocks * sizeof *m->shift);
    move(p, m->row, (size_t)m->groups * SBP_LANES);
}

/* SBP16 words as a code and a base. */
typedef struct { uint16_t *code; int32_t *base; } word_list;

static void split_words(const sbp_weight *w, word_list l) {
    for (int64_t i = 0; i < sbp_count(w); i++) {
        if (sbp_is_zero(w->w[i])) continue;
        sbp_word a = sx_wput(sbp_up(w->w[i]), sbp_log(w->w[i]));
        l.code[i] = (uint16_t)a.c;
        l.base[i] = (int32_t)a.b;
    }
}

static void move_words(port *p, sbp_weight *w) {
    size_t n = (size_t)sbp_count(w);
    if (!enough(p, (int64_t)n * 6)) return;
    word_list l = {sbp_grab(n, sizeof *l.code), sbp_grab(n, sizeof *l.base)};
    if (!p->save) w->w = sbp_grab(n, sizeof *w->w);
    if (!l.code || !l.base || !w->w) p->bad = 1;
    if (p->save && !p->bad) split_words(w, l);
    move(p, l.code, n * sizeof *l.code);
    move(p, l.base, n * sizeof *l.base);
    for (size_t i = 0; i < n && !p->save && !p->bad; i++)
        if (l.base[i] > 0) w->w[i] = sbp_from_word((sbp_word){.c = l.code[i], .b = l.base[i], .on = true});
    free(l.code);
    free(l.base);
}

static void move_str(port *p, char **s) {
    int32_t n = p->save ? (int32_t)strlen(*s) : 0;
    move(p, &n, sizeof n);
    if (p->bad || n < 0 || !enough(p, n)) { p->bad = 1; return; }
    if (!p->save) *s = sbp_grab((size_t)n + 1, 1);
    if (!*s) { p->bad = 1; return; }
    move(p, *s, (size_t)n);
}

static void move_tok(port *p, sbp_tok *t) {
    int32_t h[3] = {t->n, t->nmerge, t->split};
    move(p, h, sizeof h);
    if (p->bad || h[0] < 0 || h[1] < 0 || !enough(p, ((int64_t)h[0] + h[1]) * 4)) { p->bad = 1; return; }
    if (!p->save && sbp_tok_alloc(t, h[0], h[1])) { p->bad = 1; return; }
    t->split = h[2];
    for (int i = 0; i < t->n && !p->bad; i++) move_str(p, &t->str[i]);
    for (int i = 0; i < t->nmerge && !p->bad; i++) move_str(p, &t->merge[i]);
    move(p, t->special, (size_t)t->n);
    if (!p->save && !p->bad && sbp_tok_index(t)) p->bad = 1;
}

static void move_weight(port *p, sbp_weight *w) {
    int32_t h[HEAD] = {w->kind, w->rows, w->cols, w->parts, w->kind == 16 ? 0 : w->m.blk};
    move_str(p, &w->name);
    move(p, h, (size_t)p->head * sizeof *h);
    if (p->bad || (h[0] != 4 && h[0] != 8 && h[0] != 16) || h[1] < 1 || h[2] < 1
        || h[1] > SBP_DIM_MAX || h[2] > SBP_DIM_MAX
        || h[3] < 0 || (h[3] && (h[0] == 16 || h[1] % h[3]))
        || (h[4] && h[4] != SBP_BLK && h[4] != SBP_BLK_MAX)) { p->bad = 1; return; }
    w->kind = h[0]; w->rows = h[1]; w->cols = h[2]; w->parts = h[3]; w->m.blk = h[4];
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

static int has_key(void *ctx, const sbp_top *t, const char *name) {
    const key_list *l = ctx;
    (void)t;
    for (int i = 0; i < l->n; i++)
        if (!strncmp(l->k[i].name, "has ", 4) && !strcmp(l->k[i].name + 4, name)) return l->k[i].val != 0;
    return -1;
}

static void save_top(port *p, sbp_top *t) {
    int32_t n = t->nfound;
    move_str(p, &t->text);
    move(p, &n, sizeof n);
    for (int i = 0; i < n; i++) {
        move_str(p, &t->found[i].name);
        move(p, &t->found[i].val, sizeof t->found[i].val);
    }
}

/* The text and its config keys; the text is parsed again. */
static void load_top(port *p, sbp_top *t) {
    char *text = NULL;
    int32_t n = 0;
    move_str(p, &text);
    move(p, &n, sizeof n);
    if (n < 0 || !enough(p, (int64_t)n * 12)) p->bad = 1;
    key_list l = {p->bad ? NULL : sbp_grab((size_t)n, sizeof *l.k), n};
    if (!l.k) p->bad = 1;
    for (int i = 0; i < n && !p->bad; i++) {
        move_str(p, &l.k[i].name);
        move(p, &l.k[i].val, sizeof l.k[i].val);
    }
    if (!p->bad && sbp_top_parse(t, text, (top_keys){find_key, &l, has_key})) p->bad = 1;
    for (int i = 0; l.k && i < n; i++) free(l.k[i].name);
    free(l.k);
    free(text);
}

static void move_model(port *p, sbp_model *m) {
    char magic[8];
    memcpy(magic, MAGIC, 8);
    move(p, magic, 8);
    /* 04 has no parts, and up to 05 every block is of SBP_BLK. */
    p->head = HEAD - (MAGIC[7] - magic[7]);
    if (p->bad || memcmp(magic, MAGIC, 7) || p->head < 3 || p->head > HEAD) { p->bad = 1; return; }
    if (p->save) save_top(p, &m->top);
    else load_top(p, &m->top);
    if (!p->bad) move_tok(p, &m->tok);
    int32_t n = m->n;
    move(p, &n, sizeof n);
    if (p->bad || n < 0 || !enough(p, (int64_t)n * 16)) { p->bad = 1; return; }
    if (!p->save && !(m->weight = sbp_grab((size_t)n, sizeof *m->weight))) { p->bad = 1; return; }
    m->n = n;
    for (int i = 0; i < n && !p->bad; i++) move_weight(p, &m->weight[i]);
}

int sbp_model_save(sbp_model *m, const char *path) {
    port p = {fopen(path, "wb"), 1, 0, 0, HEAD};
    if (!p.f) { perror(path); return -1; }
    move_model(&p, m);
    if (fclose(p.f)) p.bad = 1;
    if (p.bad) fprintf(stderr, "%s: write failed\n", path);
    return p.bad ? -1 : 0;
}

/* Bytes of a file, which is left at its start; -1 if that cannot be told. */
static int64_t length_of(FILE *f) {
    int64_t n = fseek(f, 0, SEEK_END) ? -1 : ftell(f);
    return fseek(f, 0, SEEK_SET) ? -1 : n;
}

int sbp_model_load(sbp_model *m, const char *path) {
    *m = (sbp_model){0};
    port p = {fopen(path, "rb"), 0, 0, 0, 0};
    if (!p.f) { perror(path); return -1; }
    p.left = length_of(p.f);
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

const sbp_weight *sbp_model_oracle(const sbp_model *m, const sbp_weight *w) {
    size_t n = strlen(SBP_ORACLE_NAME);
    for (int i = 0; i < m->n; i++) {
        const sbp_weight *o = &m->weight[i];
        if (strncmp(o->name, SBP_ORACLE_NAME, n) || strcmp(o->name + n, w->name)) continue;
        return o->kind == 4 && !o->parts && o->rows == w->rows && o->cols == w->cols && o->m.blk == w->m.blk ? o : NULL;
    }
    return NULL;
}
