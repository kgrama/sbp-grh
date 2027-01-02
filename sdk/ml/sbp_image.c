/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Components for images. A register's rows are the pixels, line by line. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_engine.h"
#include "sbp_util.h"

static const char *image_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    n->out = (sbp_reg){(int)n->num[0], (int)n->num[1], (int)n->num[2], NULL, 0};
    return NULL;
}

static int image_run(const sbp_engine *e, sbp_node *n) {
    if (!e->image) { fprintf(stderr, "the program needs an image\n"); return -1; }
    memcpy(n->out.v, e->image, (size_t)sbp_rows(&n->out) * n->out.c * sizeof(sbp_pos));
    return 0;
}

static const char *timestep_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int c = (int)n->num[0];
    n->out = (sbp_reg){1, 1, c, NULL, 0};
    return c > 0 && c % 2 == 0 && c / 2 > n->num[1] ? NULL : "the channel count must be even and above twice the shift";
}

static int timestep_run(const sbp_engine *e, sbp_node *n) {
    int half = n->out.c / 2;
    for (int i = 0; i < half; i++) {
        double a = e->time * exp(-log(10000.0) * i / (half - n->num[1]));
        n->out.v[i] = sbp_to_word(sin(a));
        n->out.v[half + i] = sbp_to_word(cos(a));
    }
    return 0;
}

/* num: size, stride, padding before, padding after. */
static const char *conv_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    const int most = 1 << 15;
    for (int i = 0; i < 4; i++)
        if (n->num[i] < (i < 2) || n->num[i] > most) return "bad size, stride or padding";
    int k = (int)n->num[0], s = (int)n->num[1], pad = (int)(n->num[2] + n->num[3]);
    const sbp_reg *x = n->in[0];
    if (n->wt[0]->cols != (int64_t)x->c * k * k) return "the kernel does not fit the register";
    if (n->wt[1] && sbp_count(n->wt[1]) != n->wt[0]->rows) return "the bias does not fit the kernel";
    if (x->h + pad < k || x->w + pad < k) return "the kernel is larger than the image";
    n->out = (sbp_reg){(x->h + pad - k) / s + 1, (x->w + pad - k) / s + 1, n->wt[0]->rows, NULL, 0};
    return NULL;
}

/* A k x k patch of x with its corner at (i, j). */
typedef struct { const sbp_reg *x; int k, i, j; } patch;

/* Its entries, each channel's together, as a kernel row is stored. Zero
   outside the image. */
static void patch_words(const patch *q, sbp_pos *out) {
    const sbp_reg *x = q->x;
    for (int t = 0; t < q->k * q->k; t++) {
        int a = q->i + t / q->k, b = q->j + t % q->k;
        int in = a >= 0 && b >= 0 && a < x->h && b < x->w;
        const sbp_pos *p = in ? x->v + ((size_t)a * x->w + b) * x->c : NULL;
        for (int c = 0; c < x->c; c++) out[c * q->k * q->k + t] = p ? p[c] : SBP_ZERO_WORD;
    }
}

/* A thread's work on a node: room for one pixel's input, as words and as SBP8. */
typedef struct { const sbp_engine *e; const sbp_node *n; sbp_pos *p; sbp_vec v; } conv_job;

static void conv_pixel(conv_job *q, int r) {
    const sbp_node *n = q->n;
    int s = (int)n->num[1], lo = (int)n->num[2], d = n->out.c, len = n->wt[0]->cols;
    sbp_pos *y = n->out.v + (size_t)r * d;
    for (int i = 0; i < d; i++) y[i] = n->wt[1] ? n->wt[1]->w[i] : SBP_ZERO_WORD;
    patch_words(&(patch){n->in[0], (int)n->num[0], r / n->out.w * s - lo, r % n->out.w * s - lo}, q->p);
    sbp_quant8(&q->v, q->p, len);
    sbp_gemv(&(sbp_product){&n->wt[0]->m, &q->v, q->e->sum}, y);
}

static int conv_run(const sbp_engine *e, sbp_node *n) {
    int len = n->wt[0]->cols, bad = 0;
#pragma omp parallel reduction(| : bad)
    {
        conv_job q = {.e = e, .n = n, .p = sbp_grab((size_t)len, sizeof *q.p)};
        int none = !q.p || sbp_vec_for(&q.v, &n->wt[0]->m);
        bad |= none;
#pragma omp for schedule(static)
        for (int r = 0; r < sbp_rows(&n->out); r++)
            if (!none) conv_pixel(&q, r);
        sbp_vec_free(&q.v);
        free(q.p);
    }
    return bad;
}

static const char *groupnorm_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int g = (int)n->num[0], c = n->in[0]->c;
    if (g < 1 || c % g) return "the groups do not divide the channels";
    for (int k = 0; k < 2; k++)
        if (n->wt[k] && sbp_count(n->wt[k]) != c) return "the gains do not fit the channels";
    return sbp_keep_rows(n, c);
}

/* Group k is normalised over its channels and all pixels. */
static int norm_group(sbp_node *n, int k) {
    int c = n->out.c, m = c / (int)n->num[0], rows = sbp_rows(&n->out), len = rows * m;
    const sbp_pos *g = n->wt[0] ? n->wt[0]->w : NULL, *b = n->wt[1] ? n->wt[1]->w : NULL;
    sbp_pos *t = sbp_grab((size_t)len, sizeof *t);
    if (!t) return -1;
    for (int i = 0; i < len; i++) t[i] = n->in[0]->v[(size_t)(i / m) * c + k * m + i % m];
    int bad = sbp_center(t, len) || sbp_norm(t, len);
    for (int i = 0; i < len; i++) {
        int ch = k * m + i % m;
        sbp_pos y = g ? sbp_mul(t[i], g[ch]) : t[i];
        n->out.v[(size_t)(i / m) * c + ch] = b ? sbp_add(y, b[ch]) : y;
    }
    free(t);
    return bad;
}

static int groupnorm_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int groups = (int)n->num[0], bad = 0;
#pragma omp parallel for schedule(static) reduction(| : bad)
    for (int k = 0; k < groups; k++) bad |= norm_group(n, k);
    return bad;
}

static const char *up2_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    n->out = (sbp_reg){2 * n->in[0]->h, 2 * n->in[0]->w, n->in[0]->c, NULL, 0};
    return NULL;
}

static int up2_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int w = n->out.w, c = n->out.c;
    for (int r = 0; r < sbp_rows(&n->out); r++)
        memcpy(n->out.v + (size_t)r * c,
               n->in[0]->v + ((size_t)(r / w / 2) * n->in[0]->w + r % w / 2) * c, (size_t)c * sizeof(sbp_pos));
    return 0;
}

const sbp_comp SBP_IMAGE[] = {
    {"image", "iii", image_shape, image_run, NULL},
    {"timestep", "ii", timestep_shape, timestep_run, NULL},
    {"conv", "rmwiiii", conv_shape, conv_run, NULL},
    {"groupnorm", "rwwi", groupnorm_shape, groupnorm_run, NULL},
    {"up2", "r", up2_shape, up2_run, NULL},
    {NULL, NULL, NULL, NULL, NULL}};
