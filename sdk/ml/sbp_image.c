/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Components for images. A register's rows are the pixels, line by line. */
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_engine.h"

static const char *image_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    n->out = (sbp_reg){(int)n->num[0], (int)n->num[1], (int)n->num[2], NULL};
    return n->out.h > 0 && n->out.w > 0 && n->out.c > 0 ? NULL : "the image is empty";
}

static void image_run(const sbp_engine *e, sbp_node *n) {
    memcpy(n->out.v, e->image, (size_t)sbp_rows(&n->out) * n->out.c * sizeof(sbp_pos));
}

static const char *timestep_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int c = (int)n->num[0];
    n->out = (sbp_reg){1, 1, c, NULL};
    return c > 0 && c % 2 == 0 && c / 2 > n->num[1] ? NULL : "the channel count must be even and above twice the shift";
}

static void timestep_run(const sbp_engine *e, sbp_node *n) {
    int half = n->out.c / 2;
    for (int i = 0; i < half; i++) {
        double a = e->time * exp(-log(10000.0) * i / (half - n->num[1]));
        n->out.v[i] = sbp_to_word(sin(a));
        n->out.v[half + i] = sbp_to_word(cos(a));
    }
}

/* num: size, stride, padding before, padding after. */
static const char *conv_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int k = (int)n->num[0], s = (int)n->num[1], pad = (int)(n->num[2] + n->num[3]);
    const sbp_reg *x = n->in[0];
    if (k < 1 || s < 1 || n->num[2] < 0 || n->num[3] < 0) return "bad size, stride or padding";
    if (n->wt[0]->cols != x->c * k * k) return "the kernel does not fit the register";
    if (n->wt[1] && n->wt[1]->rows * n->wt[1]->cols != n->wt[0]->rows) return "the bias does not fit the kernel";
    if (x->h + pad < k || x->w + pad < k) return "the kernel is larger than the image";
    n->out = (sbp_reg){(x->h + pad - k) / s + 1, (x->w + pad - k) / s + 1, n->wt[0]->rows, NULL};
    return NULL;
}

/* The k x k patch with its corner at (i, j), each channel's together, as a
   kernel row is stored. Zero outside the image. */
static void patch(const sbp_reg *x, int k, int i, int j, sbp_pos *out) {
    for (int t = 0; t < k * k; t++) {
        int a = i + t / k, b = j + t % k;
        int in = a >= 0 && b >= 0 && a < x->h && b < x->w;
        const sbp_pos *p = in ? x->v + ((size_t)a * x->w + b) * x->c : NULL;
        for (int c = 0; c < x->c; c++) out[c * k * k + t] = p ? p[c] : SBP_ZERO_WORD;
    }
}

static void conv_run(const sbp_engine *e, sbp_node *n) {
    int k = (int)n->num[0], s = (int)n->num[1], lo = (int)n->num[2], d = n->out.c;
    int len = n->wt[0]->cols;
#pragma omp parallel
    {
        sbp_vec v;
        sbp_pos *p = sbp_grab((size_t)len, sizeof *p);
        sbp_vec_alloc(&v, len);
#pragma omp for schedule(static)
        for (int r = 0; r < sbp_rows(&n->out); r++) {
            sbp_pos *y = n->out.v + (size_t)r * d;
            for (int i = 0; i < d; i++) y[i] = n->wt[1] ? n->wt[1]->w[i] : SBP_ZERO_WORD;
            patch(n->in[0], k, r / n->out.w * s - lo, r % n->out.w * s - lo, p);
            sbp_quant8(&v, p, len);
            sbp_gemv(&n->wt[0]->m, &v, y, e->sum);
        }
        sbp_vec_free(&v);
        free(p);
    }
}

static const char *groupnorm_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int g = (int)n->num[0], c = n->in[0]->c;
    if (g < 1 || c % g) return "the groups do not divide the channels";
    for (int k = 0; k < 2; k++)
        if (n->wt[k] && n->wt[k]->rows * n->wt[k]->cols != c) return "the gains do not fit the channels";
    n->out = *n->in[0];
    n->out.v = NULL;
    return NULL;
}

/* Each group is normalised over its channels and all pixels. */
static void groupnorm_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int g = (int)n->num[0], c = n->out.c, m = c / g, rows = sbp_rows(&n->out);
#pragma omp parallel for schedule(static)
    for (int k = 0; k < g; k++) {
        sbp_pos *t = sbp_grab((size_t)rows * m, sizeof *t);
        for (int i = 0; i < rows * m; i++) t[i] = n->in[0]->v[(size_t)(i / m) * c + k * m + i % m];
        sbp_center(t, rows * m);
        sbp_norm(t, rows * m);
        for (int i = 0; i < rows * m; i++) {
            int ch = k * m + i % m;
            sbp_pos y = n->wt[0] ? sbp_mul(t[i], n->wt[0]->w[ch]) : t[i];
            n->out.v[(size_t)(i / m) * c + ch] = n->wt[1] ? sbp_add(y, n->wt[1]->w[ch]) : y;
        }
        free(t);
    }
}

static const char *up2_shape(const sbp_engine *e, sbp_node *n) {
    (void)e;
    n->out = (sbp_reg){2 * n->in[0]->h, 2 * n->in[0]->w, n->in[0]->c, NULL};
    return NULL;
}

static void up2_run(const sbp_engine *e, sbp_node *n) {
    (void)e;
    int w = n->out.w, c = n->out.c;
    for (int r = 0; r < sbp_rows(&n->out); r++)
        memcpy(n->out.v + (size_t)r * c,
               n->in[0]->v + ((size_t)(r / w / 2) * n->in[0]->w + r % w / 2) * c, (size_t)c * sizeof(sbp_pos));
}

const sbp_comp SBP_IMAGE[] = {
    {"image", "iii", image_shape, image_run, NULL},
    {"timestep", "ii", timestep_shape, timestep_run, NULL},
    {"conv", "rmwiiii", conv_shape, conv_run, NULL},
    {"groupnorm", "rwwi", groupnorm_shape, groupnorm_run, NULL},
    {"up2", "r", up2_shape, up2_run, NULL},
    {NULL, NULL, NULL, NULL, NULL}};
