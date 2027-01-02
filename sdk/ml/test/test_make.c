/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "test_make.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../sbp_util.h"

static int checks, failures;

int test_expect(int ok, const char *what, const char *file, int line) {
    checks++;
    if (!ok) { failures++; printf("%s:%d: failed: %s\n", file, line, what); }
    return ok;
}

int test_done(const char *name) {
    printf("%s: %d checks, %d failed\n", name, checks, failures);
    return failures != 0 || !checks;
}

void blob_put(blob *o, const void *x, size_t n) {
    if (n > sizeof o->b - o->n) { fprintf(stderr, "the test blob is full\n"); exit(2); }
    memcpy(o->b + o->n, x, n);
    o->n += n;
}

void blob_int(blob *o, uint64_t v, int bytes) { blob_put(o, &v, (size_t)bytes); }

void blob_str(blob *o, const char *s) {
    blob_int(o, strlen(s), 8);
    blob_put(o, s, strlen(s));
}

const char *test_path(const char *dir, const char *name) {
    static char path[4096];
    snprintf(path, sizeof path, "%s/%s", dir, name);
    return path;
}

void test_write(const char *path, const void *x, size_t n) {
    FILE *f = fopen(path, "wb");
    if (!f || fwrite(x, 1, n, f) != n || fclose(f)) { perror(path); exit(2); }
}

double test_random(double from, double to) {
    static uint64_t s = 88172645463325252u;
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    return from + (to - from) * (double)(s >> 11) / 9007199254740992.0;
}

static int no_key(void *ctx, const char *key, double *val) { (void)ctx; (void)key; (void)val; return 0; }

/* The models have the weights whose names start with a y. */
static int is_there(void *ctx, const sbp_top *t, const char *name) { (void)ctx; (void)t; return *name == '?' ? -1 : *name == 'y'; }

int test_model(sbp_model *m, const char *top) {
    *m = (sbp_model){0};
    return sbp_top_parse(&m->top, top, (top_keys){no_key, NULL, is_there});
}

void test_weight(sbp_model *m, sbp_weight like, double *val) {
    sbp_weight *w = sbp_more(m->weight, m->n, sizeof *w);
    size_t n = (size_t)sbp_count(&like);
    sbp_pos *x = sbp_grab(n, sizeof *x);
    if (!w || !x) exit(2);
    m->weight = w;
    w += m->n++;
    *w = like;
    w->m.blk = (int32_t)sx_blk_for(w->cols);
    w->name = sbp_copy(like.name, strlen(like.name));
    for (size_t i = 0; i < n; i++) x[i] = sbp_to_word(test_random(-1, 1));
    if (w->kind == 16) w->w = x;
    else if (sbp_weight_alloc(w)) exit(2);
    for (int r = 0; w->kind != 16 && r < w->m.rows; r++) {
        int of = sbp_row_of(w, r);
        if (of < 0) continue;
        if (sbp_mat_set_row(&w->m, r, x + (size_t)of * w->cols)) exit(2);
        sbp_mat_get_row(&w->m, r, x + (size_t)of * w->cols);
    }
    for (size_t i = 0; i < n && val; i++) val[i] = sbp_to_double(x[i]);
    if (w->kind != 16) free(x);
}
