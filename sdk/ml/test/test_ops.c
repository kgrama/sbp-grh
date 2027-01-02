/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Compares the C loops with the Rocq extraction, word for word. Reads the
   cases of cases.ml from stdin; the argument is the number of parts they were
   made in. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../sbp_ops.h"

enum { DOT, MDOT, WDOT, NORM, SOFT, SILU, UNQUANT, OF_BIN, GELU, SIGMOID, RELU, EXP, SOFTPLUS, TANH, GELUT, CENTER, SSTEP, AXPBY, CSUM, ROUTE, GEMM, KINDS };
static const char *const NAME[KINDS] = {"dot", "mdot", "wdot", "wnorm", "wsoft", "wsilu", "unquant", "of_bin", "wgelu",
    "wsigmoid", "wrelu", "wexp", "wsoftplus", "wtanh", "wgelut", "wcenter", "sstep", "axpby", "csum", "route", "gemm"};
static long count[KINDS], wrong[KINDS];

static int num(void) {
    int v;
    if (scanf("%d", &v) != 1) { fprintf(stderr, "the cases end too early\n"); exit(2); }
    return v;
}

static sbp_pos word(void) {
    int64_t c, b;
    int on;
    if (scanf("%" SCNd64 " %" SCNd64 " %d", &c, &b, &on) != 3) { fprintf(stderr, "the cases end too early\n"); exit(2); }
    return sbp_from_word((sbp_word){c, b, on != 0});
}

static void *room(int n, size_t size) {
    void *p = n > 0 ? calloc((size_t)n, size) : NULL;
    if (!p) { fprintf(stderr, "a bad length, or out of memory\n"); exit(2); }
    return p;
}

static sbp_pos *words(int n) {
    sbp_pos *x = room(n, sizeof *x);
    for (int i = 0; i < n; i++) x[i] = word();
    return x;
}

/* A zero must be the sentinel itself, not a word close to it. */
static void check(int k, const sbp_pos *got, int n) {
    for (int i = 0; i < n; i++) {
        count[k]++;
        wrong[k] += word().at != got[i].at;
    }
}

/* Ten vectors made from one, some with blocks of zeros, at once and one by one. */
static void gemm(const sbp_product *p, const sbp_pos *in, const sbp_pos *from) {
    enum { N = 10 };
    int rows = p->m->rows, cols = p->m->cols;
    sbp_vec x[N];
    sbp_pos *w = room(cols, sizeof *w), *y = room(N * rows, sizeof *y), *one = room(rows, sizeof *one);
    for (int k = 0; k < N; k++) {
        for (int i = 0; i < cols; i++) w[i] = (i / SBP_BLK + k) % 4 == 3 ? SBP_ZERO_WORD : sbp_shift(k & 1 ? sbp_neg(in[i]) : in[i], (i * k * 37) % 3001 - 1500);
        if (sbp_vec_for(&x[k], p->m)) exit(2);
        sbp_quant8(&x[k], w, cols);
        memcpy(y + (size_t)k * rows, from, (size_t)rows * sizeof *y);
    }
    if (sbp_gemm(&(sbp_many){p->m, x, N, p->sum}, y)) exit(2);
    for (int k = 0; k < N; k++) {
        memcpy(one, from, (size_t)rows * sizeof *one);
        sbp_gemv(&(sbp_product){p->m, &x[k], p->sum}, one);
        for (int r = 0; r < rows; r++) { count[GEMM]++; wrong[GEMM] += one[r].at != y[(size_t)k * rows + r].at; }
        sbp_vec_free(&x[k]);
    }
    free(w); free(y); free(one);
}

static void gemv(void) {
    int bits = num(), rows = num(), cols = num(), blk = num();
    if (num() != sx_blk_for(cols)) exit(3);
    sbp_mat m;
    sbp_vec x;
    if (sbp_mat_alloc(&m, (sbp_shape){bits, rows, cols, blk}) || sbp_vec_for(&x, &m)) exit(2);
    for (int r = 0; r < rows; r++) {
        sbp_pos *w = words(cols);
        if (sbp_mat_set_row(&m, r, w)) exit(2);
        free(w);
    }
    sbp_pos *in = words(cols), *a = words(rows), *b = room(rows, sizeof *b);
    memcpy(b, a, (size_t)rows * sizeof *b);
    sbp_quant8(&x, in, cols);
    gemm(&(sbp_product){&m, NULL, SBP_SUM_WORD}, in, a);
    if (bits == 8) gemm(&(sbp_product){&m, NULL, SBP_SUM_MIRROR}, in, a);
    sbp_gemv(&(sbp_product){&m, &x, SBP_SUM_WORD}, a);
    check(bits == 4 ? CSUM : DOT, a, rows);
    if (bits == 8) {
        sbp_gemv(&(sbp_product){&m, &x, SBP_SUM_MIRROR}, b);
        check(MDOT, b, rows);
    }
    sbp_mat_free(&m); sbp_vec_free(&x);
    free(in); free(a); free(b);
}

static void mix(void) {
    int n = num(), d = num();
    sbp_pos *p = words(n), *v = words(n * d), *o = room(d, sizeof *o);
    sbp_mix(&(sbp_blend){p, v, n, d}, o);
    check(WDOT, o, d);
    free(p); free(v); free(o);
}

static void steps(const sbp_pos *x, sbp_pos g, int n) {
    sbp_pos *y = words(n), *z = words(n), *o = room(n, sizeof *o);
    for (int i = 0; i < n; i++) o[i] = sbp_state_step(&(sbp_drive){x[i], y[i], y[(i + 1) % n], z[i]}, z[(i + 1) % n]);
    check(SSTEP, o, n);
    for (int i = 0; i < n; i++) o[i] = sbp_axpby((sbp_pos[]){g, y[0]}, x[i], z[i]);
    check(AXPBY, o, n);
    free(y); free(z); free(o);
}

typedef sbp_pos (*op1)(sbp_pos);

static void each(int k, op1 f, const sbp_pos *x, int n) {
    for (int i = 0; i < n; i++) {
        sbp_pos y = f(x[i]);
        check(k, &y, 1);
    }
}

static void rest(void) {
    int n = num();
    sbp_pos *x = words(n), g = word(), *y = room(n, sizeof *y);
    size_t size = (size_t)n * sizeof *y;
    sbp_vec q;
    memcpy(y, x, size);
    if (sbp_norm(y, n)) exit(2);
    check(NORM, y, n);
    memcpy(y, x, size);
    if (sbp_logsoft(g, y, n)) exit(2);
    check(SOFT, y, n);
    each(SILU, sbp_silu, x, n);
    if (sbp_vec_alloc(&q, n)) exit(2);
    sbp_quant8(&q, x, n);
    sbp_unquant8(&q, y);
    check(UNQUANT, y, n);
    sbp_vec_free(&q);
    each(GELU, sbp_gelu, x, n);
    each(SIGMOID, sbp_sigmoid, x, n);
    each(RELU, sbp_relu, x, n);
    each(EXP, sbp_exp, x, n);
    each(SOFTPLUS, sbp_softplus, x, n);
    each(TANH, sbp_tanh, x, n);
    each(GELUT, sbp_gelu_tanh, x, n);
    memcpy(y, x, size);
    if (sbp_center(y, n)) exit(2);
    check(CENTER, y, n);
    steps(x, g, n);
    free(x); free(y);
}

static void route(void) {
    int n = num(), k = num();
    sbp_pos *x = words(n), *y = room(n, sizeof *y);
    for (int own = 1; own >= 0; own--) {
        memcpy(y, x, (size_t)n * sizeof *y);
        if (sbp_route((sbp_choice){k, own}, y, n)) exit(2);
        check(ROUTE, y, n);
    }
    free(x);
    free(y);
}

static void bin(void) {
    int s = num(), m = num(), e = num();
    sbp_pos a = sbp_from_word(sx_of_bin(s, m, e));
    check(OF_BIN, &a, 1);
}

int main(int argc, char **argv) {
    char k;
    long bad = 0, parts = 0, made = argc > 1 ? atol(argv[1]) : 1;
    sbp_ops_init();
    while (scanf(" %c", &k) == 1) {
        if (k == 'E') parts++;
        else if (k == 'G') gemv();
        else if (k == 'M') mix();
        else if (k == 'N') rest();
        else if (k == 'R') route();
        else if (k == 'B') bin();
        else { fprintf(stderr, "no such case: %c\n", k); return 2; }
    }
    for (int i = 0; i < KINDS; i++) {
        printf("%-9s %7ld words, %ld differ\n", NAME[i], count[i], wrong[i]);
        bad += wrong[i] + (count[i] == 0);
    }
    printf("%ld parts of %ld\n", parts, made);
    return bad != 0 || parts != made;
}
