/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Compares sbp_ops.c with the OCaml extracted from the same Rocq file, word
   for word: the position about the sign mirror. Reads the output of cases.ml. */
#include <stdio.h>
#include <stdlib.h>

#include "../sbp_ops.h"

static long count[17], wrong[17];
static const char *const NAME[] = {"dot", "mdot", "wdot", "wnorm", "wsoft", "wsilu", "unquant", "of_bin",
    "wgelu", "wsigmoid", "wrelu", "wexp", "wsoftplus", "wcenter", "sstep", "axpby", "csum"};

static int num(void) {
    int v;
    if (scanf("%d", &v) != 1) { fprintf(stderr, "short input\n"); exit(2); }
    return v;
}
static sbp_word word(void) {
    sbp_word w;
    w.c = num(); w.b = num(); w.on = num();
    return w;
}
static sbp_pos *words(int n) {
    sbp_pos *x = malloc(n * sizeof *x);
    for (int i = 0; i < n; i++) x[i] = sbp_from_word(word());
    return x;
}
static void check(int k, const sbp_pos *got, int n) {
    for (int i = 0; i < n; i++) {
        sbp_pos a = sbp_from_word(word()), b = got[i];
        count[k]++;
        wrong[k] += sbp_is_zero(a) ? !sbp_is_zero(b) : a.at != b.at;
    }
}

static void gemv(void) {
    int bits = num(), rows = num(), cols = num();
    sbp_mat m;
    sbp_vec xq;
    sbp_pos *w = malloc(cols * sizeof *w);
    sbp_mat_alloc(&m, bits, rows, cols);
    for (int r = 0; r < rows; r++) {
        for (int i = 0; i < cols; i++) w[i] = sbp_from_word(word());
        sbp_mat_set_row(&m, r, w);
    }
    sbp_pos *x = words(cols), *a = words(rows), *b = malloc(rows * sizeof *b);
    for (int i = 0; i < rows; i++) b[i] = a[i];
    sbp_vec_alloc(&xq, cols);
    sbp_quant8(&xq, x, cols);
    sbp_gemv(&m, &xq, a, SBP_SUM_WORD);
    check(bits == 4 ? 16 : 0, a, rows);
    if (bits == 8) {
        sbp_gemv(&m, &xq, b, SBP_SUM_MIRROR);
        check(1, b, rows);
    }
    sbp_mat_free(&m); sbp_vec_free(&xq);
    free(w); free(x); free(a); free(b);
}

static void mix(void) {
    int n = num(), d = num();
    sbp_pos *p = words(n), *v = words(n * d), *o = malloc(d * sizeof *o);
    sbp_mix(p, v, n, d, o);
    check(2, o, d);
    free(p); free(v); free(o);
}

static void steps(const sbp_pos *x, sbp_pos g, int n) {
    sbp_pos *y = words(n), *z = words(n), *o = malloc(n * sizeof *o);
    for (int i = 0; i < n; i++) o[i] = sbp_state_step(x[i], y[i], y[(i + 1) % n], z[i], z[(i + 1) % n]);
    check(14, o, n);
    for (int i = 0; i < n; i++) o[i] = sbp_axpby(g, y[0], x[i], z[i]);
    check(15, o, n);
    free(y); free(z); free(o);
}

static void rest(void) {
    int n = num();
    sbp_pos *x = words(n), g = sbp_from_word(word()), *y = malloc(n * sizeof *y);
    int64_t *tmp = malloc(n * sizeof *tmp);
    sbp_vec q;
    for (int i = 0; i < n; i++) y[i] = x[i];
    sbp_norm(y, n);
    check(3, y, n);
    for (int i = 0; i < n; i++) y[i] = x[i];
    sbp_logsoft(g, y, n, tmp);
    check(4, y, n);
    for (int i = 0; i < n; i++) y[i] = sbp_silu(x[i]);
    check(5, y, n);
    sbp_vec_alloc(&q, n);
    sbp_quant8(&q, x, n);
    sbp_unquant8(&q, y);
    check(6, y, n);
    sbp_vec_free(&q);
    sbp_pos (*const f[])(sbp_pos) = {sbp_gelu, sbp_sigmoid, sbp_relu, sbp_exp, sbp_softplus};
    for (int k = 0; k < 5; k++) {
        for (int i = 0; i < n; i++) y[i] = f[k](x[i]);
        check(8 + k, y, n);
    }
    for (int i = 0; i < n; i++) y[i] = x[i];
    sbp_center(y, n);
    check(13, y, n);
    steps(x, g, n);
    free(x); free(y); free(tmp);
}

int main(void) {
    char k;
    long bad = 0, parts = 0;
    sbp_ops_init();
    while (scanf(" %c", &k) == 1) {
        if (k == 'E') parts++;
        else if (k == 'G') gemv();
        else if (k == 'M') mix();
        else if (k == 'N') rest();
        else {
            int s = num(), m = num(), e = num();
            sbp_pos a = sbp_from_word(sx_of_bin(s, m, e));
            check(7, &a, 1);
        }
    }
    for (int i = 0; i < 17; i++) {
        printf("%-9s %7ld words, %ld differ\n", NAME[i], count[i], wrong[i]);
        bad += wrong[i] + (count[i] == 0);
    }
    printf("%ld parts\n", parts);
    return bad != 0 || parts != 8;
}
