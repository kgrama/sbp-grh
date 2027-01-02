/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Each component against the same computation in double precision, on small
   random models, and programs whose shapes do not fit. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../sbp_util.h"
#include "test_make.h"

#define TOP(program) "family image\narch t\nprogram\n" program "end\n"
enum { MOST = 4096 };

/* A model, its engine and the numbers in its input. */
typedef struct { sbp_model m; sbp_engine e; sbp_pos word[MOST]; double x[MOST]; } rig;

static void new_input(rig *r, double size) {
    for (int i = 0; i < MOST; i++) {
        r->word[i] = sbp_to_word(test_random(-size, size));
        r->x[i] = sbp_to_double(r->word[i]);
    }
    r->e.image = r->word;
}

static int start(rig *r, sbp_setup s) {
    int ok = EXPECT(!sbp_engine_open(&r->e, &r->m, s));
    new_input(r, 2);
    return ok;
}

static void stop(rig *r) {
    sbp_engine_close(&r->e);
    sbp_model_free(&r->m);
}

/* Root mean square of the difference over that of what is wanted. */
static double error_of(const sbp_reg *y, const double *want) {
    double d = 0, s = 0;
    for (int i = 0; i < sbp_rows(y) * y->c; i++) {
        double v = sbp_to_double(y->v[i]) - want[i];
        d += v * v;
        s += want[i] * want[i];
    }
    return sqrt(d / s);
}

static void near(const char *name, rig *r, const double *want, double most) {
    if (!EXPECT(!sbp_engine_run(&r->e, 1))) return;
    double err = error_of(sbp_engine_out(&r->e), want);
    printf("%-22s relative error %.5f, at most %.3f\n", name, err, most);
    EXPECT(err <= most);
}

/* ---- matrices, norms and entries ---- */

static void test_linear(int kind, sbp_sum sum) {
    static rig r;
    static double w[11 * 70], b[11], y[6 * 11];
    EXPECT(!test_model(&r.m, TOP("x = image 2 3 70\ny = linear x w b\n")));
    test_weight(&r.m, (sbp_weight){"w", kind, 11, 70, {0}, NULL, 0}, w);
    test_weight(&r.m, (sbp_weight){"b", 16, 11, 1, {0}, NULL, 0}, b);
    if (start(&r, (sbp_setup){1, sum, 1, 0, 1, 0})) {
        for (int i = 0; i < 6 * 11; i++) {
            y[i] = b[i % 11];
            for (int k = 0; k < 70; k++) y[i] += w[i % 11 * 70 + k] * r.x[i / 11 * 70 + k];
        }
        near(kind == 4 ? "linear SBP4" : sum ? "linear SBP8 mirror" : "linear SBP8", &r, y, 0.05);
    }
    stop(&r);
}

static double gelu_tanh(double x) { return x * (1 + tanh(sqrt(M_2_PI) * (x + 0.044715 * x * x * x))) / 2; }
static double silu(double x) { return x / (1 + exp(-x)); }
static double relu(double x) { return x > 0 ? x : 0; }
static double sigmoid(double x) { return 1 / (1 + exp(-x)); }
static double softplus(double x) { return log1p(exp(x)); }

static void test_entries(void) {
    static const struct { const char *name; double (*f)(double); } op[] = {
        {"silu", silu}, {"relu", relu}, {"tanh", tanh}, {"gelu_tanh", gelu_tanh}, {"sigmoid", sigmoid}, {"softplus", softplus}, {"exp", exp}};
    for (size_t k = 0; k < sizeof op / sizeof *op; k++) {
        static rig r;
        static double y[120];
        char top[128];
        snprintf(top, sizeof top, TOP("x = image 4 5 6\ny = %s x\n"), op[k].name);
        EXPECT(!test_model(&r.m, top));
        if (start(&r, (sbp_setup){1, 0, 1, 0, 1, 0})) {
            for (int i = 0; i < 120; i++) y[i] = op[k].f(r.x[i]);
            near(op[k].name, &r, y, 0.002);
        }
        stop(&r);
    }
}

static void normed(double *x, int n, int center) {
    double mean = 0, s = 0;
    for (int i = 0; i < n && center; i++) mean += x[i] / n;
    for (int i = 0; i < n; i++) { x[i] -= mean; s += x[i] * x[i] / n; }
    for (int i = 0; i < n; i++) x[i] /= sqrt(s);
}

static void test_norms(void) {
    static rig r;
    static double g[24], b[24], y[72], t[72];
    EXPECT(!test_model(&r.m, TOP("x = image 1 3 24\na = layernorm x g b\ny = mul a a\nz = slice y 2 20\nq = scale z 0.5\n")));
    test_weight(&r.m, (sbp_weight){"g", 16, 24, 1, {0}, NULL, 0}, g);
    test_weight(&r.m, (sbp_weight){"b", 16, 24, 1, {0}, NULL, 0}, b);
    if (start(&r, (sbp_setup){1, 0, 1, 0, 1, 0})) {
        for (int i = 0; i < 72; i++) t[i] = r.x[i];
        for (int k = 0; k < 3; k++) normed(t + k * 24, 24, 1);
        for (int i = 0; i < 60; i++) {
            int ch = i % 20 + 2;
            double v = t[i / 20 * 24 + ch] * g[ch] + b[ch];
            y[i] = v * v / 2;
        }
        near("layernorm mul slice", &r, y, 0.01);
    }
    stop(&r);
    EXPECT(!test_model(&r.m, TOP("x = image 2 3 24\ny = groupnorm x g b 4\n")));
    test_weight(&r.m, (sbp_weight){"g", 16, 24, 1, {0}, NULL, 0}, g);
    test_weight(&r.m, (sbp_weight){"b", 16, 24, 1, {0}, NULL, 0}, b);
    if (start(&r, (sbp_setup){1, 0, 1, 0, 1, 0})) {
        static double all[144], u[36];
        for (int k = 0; k < 4; k++) {
            for (int i = 0; i < 36; i++) u[i] = r.x[i / 6 * 24 + k * 6 + i % 6];
            normed(u, 36, 1);
            for (int i = 0; i < 36; i++) all[i / 6 * 24 + k * 6 + i % 6] = u[i] * g[k * 6 + i % 6] + b[k * 6 + i % 6];
        }
        near("groupnorm", &r, all, 0.01);
    }
    stop(&r);
}

/* ---- images ---- */

/* One output of a 3 x 3 kernel, stride 2, with a pixel of zeros around. */
static double conv_at(const double *w, const double *x, const int at[3]) {
    double y = 0;
    for (int k = 0; k < 4 * 9; k++) {
        int i = at[1] * 2 - 1 + k % 9 / 3, j = at[2] * 2 - 1 + k % 3;
        if (i >= 0 && j >= 0 && i < 6 && j < 7) y += w[at[0] * 36 + k] * x[(i * 7 + j) * 4 + k / 9];
    }
    return y;
}

static void test_conv(void) {
    static rig r;
    static double w[5 * 36], y[2 * 3 * 4 * 2 * 5];
    EXPECT(!test_model(&r.m, TOP("x = image 6 7 4\na = conv x w - 3 2 1 1\ny = up2 a\n")));
    test_weight(&r.m, (sbp_weight){"w", 8, 5, 36, {0}, NULL, 0}, w);
    if (start(&r, (sbp_setup){1, 0, 1, 0, 1, 0})) {
        const sbp_reg *o = sbp_engine_out(&r.e);
        EXPECT(o->h == 6 && o->w == 8 && o->c == 5);
        for (int i = 0; i < 240; i++) y[i] = conv_at(w, r.x, (int[]){i % 5, i / 40 / 2, i / 5 % 8 / 2});
        near("conv up2", &r, y, 0.03);
    }
    stop(&r);
}

/* ---- tokens and states ---- */

/* Softmax attention of one query over n rows of c numbers. */
typedef struct { const double *q, *k, *v; int n, c; double scale; } ask;

static void attention(ask a, double *out) {
    double p[16], sum = 0;
    for (int i = 0; i < a.n; i++) {
        p[i] = 0;
        for (int j = 0; j < a.c; j++) p[i] += a.q[j] * a.k[i * a.c + j];
        sum += p[i] = exp(p[i] * a.scale);
    }
    for (int j = 0; j < a.c; j++) {
        out[j] = 0;
        for (int i = 0; i < a.n; i++) out[j] += p[i] / sum * a.v[i * a.c + j];
    }
}

/* Two heads of six channels: entry h of every row, rows of 12. */
static void head_of(const double *x, int rows, double *out) {
    for (int i = 0; i < rows * 6; i++) out[i] = x[i / 6 * 12 + i % 6];
}

static void test_attend_all(void) {
    static rig r;
    static double y[5 * 12], h[30], o[6];
    EXPECT(!test_model(&r.m, TOP("x = image 1 5 12\ny = attend_all x x x 2\n")));
    if (start(&r, (sbp_setup){1, 0, 1, 0, 1, 0})) {
        for (int k = 0; k < 10; k++) {
            head_of(r.x + k % 2 * 6, 5, h);
            attention((ask){h + k / 2 * 6, h, h, 5, 6, 1 / sqrt(6)}, o);
            memcpy(y + k / 2 * 12 + k % 2 * 6, o, sizeof o);
        }
        near("attend_all", &r, y, 0.04);
    }
    stop(&r);
}

/* Rotary positions and attention token by token; the last one is checked. */
static void turn(const double *x, int pos, double *out) {
    for (int i = 0; i < 12; i++) {
        int h = i / 6, k = i % 6, half = k >= 3;
        double a = pos * pow(100, -2.0 * (k % 3) / 6), u = x[h * 6 + k % 3], v = x[h * 6 + k % 3 + 3];
        out[i] = half ? u * sin(a) + v * cos(a) : u * cos(a) - v * sin(a);
    }
}

/* scale 0: 1 / sqrt of the head size. */
static void test_attend(double scale) {
    static rig r;
    static double k[7 * 12], v[7 * 12], y[12], hk[42], hv[42];
    char top[160];
    snprintf(top, sizeof top, TOP("x = image 1 1 12\nt = rope x 2 100\ny = attend t t x 2 2%s\n"), scale ? " 0.3" : "");
    EXPECT(!test_model(&r.m, top));
    if (start(&r, (sbp_setup){7, 0, 1, 0, 1, 0})) {
        for (int p = 0; p < 7; p++) {
            new_input(&r, 2);
            r.e.pos = p;
            turn(r.x, p, k + p * 12);
            memcpy(v + p * 12, r.x, 12 * sizeof *v);
            if (p < 6) EXPECT(!sbp_engine_run(&r.e, 1));
        }
        for (int h = 0; h < 2; h++) {
            head_of(k + h * 6, 7, hk);
            head_of(v + h * 6, 7, hv);
            attention((ask){hk + 36, hk, hv, 7, 6, scale ? scale : 1 / sqrt(6)}, y + h * 6);
        }
        near("rope attend", &r, y, 0.06);
        r.e.pos = 7;
        EXPECT(sbp_engine_run(&r.e, 1)); /* no room for an eighth token */
    }
    stop(&r);
}

/* The window: after 7 tokens the last 3 count. Half of each head turns. */
static void test_window(void) {
    static rig r;
    static double k[7 * 12], h[7 * 6], y[12], t[12], g[12];
    EXPECT(!test_model(&r.m, TOP("x = image 1 1 12\nt = rope x 2 100 0.5\na = attend t t x 2 2 0.5 3\ny = gain a g\n")));
    test_weight(&r.m, (sbp_weight){"g", 16, 1, 12, {0}, NULL, 0}, g);
    static double v[7 * 12], hv[7 * 6];
    if (start(&r, (sbp_setup){7, 0, 1, 0, 1, 0})) {
        for (int p = 0; p < 7; p++) {
            new_input(&r, 2);
            r.e.pos = p;
            turn(r.x, p, t);
            for (int i = 0; i < 12; i++) k[p * 12 + i] = i % 3 < 1 ? t[i] : r.x[i];
            memcpy(v + p * 12, r.x, 12 * sizeof *v);
            if (p < 6) EXPECT(!sbp_engine_run(&r.e, 1));
        }
        for (int j = 0; j < 2; j++) {
            head_of(k + j * 6, 7, h);
            head_of(v + j * 6, 7, hv);
            attention((ask){h + 36, h + 24, hv + 24, 3, 6, 0.5}, y + j * 6);
        }
        for (int i = 0; i < 12; i++) y[i] *= g[i];
        near("window, part, gain", &r, y, 0.06);
    }
    stop(&r);
}

static void test_state(void) {
    static rig r;
    static double w[8 * 3], past[8 * 3], a[8 * 4], g[8], s[8 * 4], y[8];
    EXPECT(!test_model(&r.m, TOP("i = image 1 1 24\nx = slice i 0 8\nd = slice i 8 8\nt = sigmoid d\nb = slice i 16 4\nc = slice i 20 4\n"
                                 "k = shortconv x w -\ny = scan k t b c a g\n")));
    test_weight(&r.m, (sbp_weight){"w", 16, 8, 3, {0}, NULL, 0}, w);
    test_weight(&r.m, (sbp_weight){"a", 16, 8, 4, {0}, NULL, 0}, a);
    test_weight(&r.m, (sbp_weight){"g", 16, 8, 1, {0}, NULL, 0}, g);
    int ok = start(&r, (sbp_setup){1, 0, 1, 0, 1, 0});
    for (int step = 0; step < 5 && ok; step++) {
        new_input(&r, 2);
        for (int i = 0; i < 8; i++) {
            double x = 0, dt = sigmoid(r.x[8 + i]);
            memmove(past + i * 3, past + i * 3 + 1, 2 * sizeof *past);
            past[i * 3 + 2] = r.x[i];
            for (int j = 0; j < 3; j++) x += w[i * 3 + j] * past[i * 3 + j];
            y[i] = g[i] * x;
            for (int j = 0; j < 4; j++) {
                s[i * 4 + j] = exp(-exp(a[i * 4 + j]) * dt) * s[i * 4 + j] + dt * r.x[16 + j] * x;
                y[i] += r.x[20 + j] * s[i * 4 + j];
            }
        }
        near("shortconv scan", &r, y, 0.02);
    }
    stop(&r);
}

static void test_embed(void) {
    static rig r;
    static double w[9 * 20];
    EXPECT(!test_model(&r.m, TOP("x = embed w\ny = head x w\n")));
    test_weight(&r.m, (sbp_weight){"w", 8, 9, 20, {0}, NULL, 0}, w);
    if (start(&r, (sbp_setup){1, 0, 1, 0, 1, 0})) {
        static double y[9];
        for (int i = 0; i < 9; i++) for (int k = 0; k < 20; k++) y[i] += w[i * 20 + k] * w[8 * 20 + k];
        r.e.token = 8;
        near("embed head", &r, y, 0.03);
        r.e.token = 9;
        EXPECT(sbp_engine_run(&r.e, 1));
        r.e.token = -1;
        EXPECT(sbp_engine_run(&r.e, 1));
    }
    stop(&r);
}

/* ---- batches of tokens ---- */

enum { TEXT = 29, WIDE = 24, LETTERS = 9 };

/* The program's output after each length of text. Returns how many passes of
   several components ran it. */
static int read_text(const sbp_model *m, sbp_setup how, sbp_pos *y) {
    static const int cut[] = {7, 8, 23, TEXT};
    int32_t id[TEXT];
    sbp_engine e;
    for (int i = 0; i < TEXT; i++) id[i] = i * i % LETTERS;
    if (!EXPECT(!sbp_engine_open(&e, m, how))) return -1;
    int passes = e.npass;
    for (int k = 0, at = 0; k < 4; at = cut[k++]) {
        EXPECT(!sbp_engine_feed(&e, (sbp_span){id + at, cut[k] - at, at}));
        const sbp_reg *r = sbp_engine_out(&e);
        if (EXPECT(sbp_rows(r) == 1 && r->c == LETTERS)) memcpy(y + k * LETTERS, r->v, LETTERS * sizeof *y);
    }
    EXPECT(sbp_engine_feed(&e, (sbp_span){id, 1, TEXT}));
    EXPECT(sbp_engine_feed(&e, (sbp_span){(int32_t[]){1, LETTERS}, 2, 0}));
    sbp_engine_close(&e);
    return passes;
}

/* Batches, and passes of several components, give the words that one token and
   one component at a time give. passes: after the output line there is one more. */
static void test_batch(const char *program, int kind, int passes) {
    static sbp_pos one[4 * LETTERS], y[4 * LETTERS];
    sbp_model m;
    if (!EXPECT(!test_model(&m, program))) return;
    test_weight(&m, (sbp_weight){"e", 8, LETTERS, WIDE, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"w", kind, WIDE, WIDE, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"b", 16, WIDE, 1, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"c", 16, WIDE, 3, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"a", 16, WIDE, 4, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"d", kind, 4 * WIDE, 8, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"u", kind, 4 * 16, WIDE, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"g", kind, 70, WIDE, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"h", 8, 70, WIDE, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"o", kind, WIDE, 70, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"g2", kind, 128, WIDE, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"o2", kind, WIDE, 128, {0}, NULL, 0}, NULL);
    test_weight(&m, (sbp_weight){"b2", 16, 128, 1, {0}, NULL, 0}, NULL);
    EXPECT(!read_text(&m, (sbp_setup){TEXT, 0, 1, 1, 1, 0}, one));
    for (int k = 0; k < 14; k++) {
        static const int batch[] = {1, 2, 4, 7, 11, 17, 32};
        memset(y, 0, sizeof y);
        EXPECT(read_text(&m, (sbp_setup){TEXT, 0, batch[k / 2], k % 2, 1, 0}, y) == (k % 2 ? 0 : passes + 1));
        EXPECT(!memcmp(one, y, sizeof y));
    }
    sbp_model_free(&m);
}

#define TEXT_TOP(program) "family tokens\narch t\nprogram\nx = embed e\n" program "output\nx = rmsnorm x b\ny = head x e\nend\n"

static void test_batches(void) {
    for (int kind = 4; kind <= 8; kind += 4) {
        test_batch(TEXT_TOP("q = linear x w b\nk = rope x 2 100 0.5\nk = slice k 0 12\nv = slice x 12 12\na = attend q k v 4 2\nx = add x a\n"), kind, 0);
        test_batch(TEXT_TOP("k = linear x w\nk = slice k 6 12\na = attend x k k 4 2 1 5\nx = add x a\nx = gain x b\nx = scale x 0.5\nx = tanh x\n"), kind, 0);
        test_batch(TEXT_TOP("t = sigmoid x\nl = slice x 2 4\nh = shortconv x c b\nh = scan h t l l a b\nx = add x h\n"), kind, 0);
        test_batch(TEXT_TOP("l = slice x 2 4\ns = route l 2 1\nh = experts x s d u\nx = mul x h\nx = layernorm x b b\n"), kind, 0);
        /* q, k and v of one input, turned alike or not; a matrix and its add. */
        test_batch(TEXT_TOP("n = rmsnorm x b\nq = linear n w b\nk = linear n w\nv = linear n w b\nq = rope q 4 100\nk = rope k 4 100\na = attend q k v 4 4\na = linear a w b\na = scale a 0.3\nx = add x a\n"), kind, 2);
        test_batch(TEXT_TOP("q = linear x w\nk = linear x w b\nq = rope q 4 100 0.5\nk = rope k 2 100 0.5\nx = mul q k\nn = layernorm x b b\na = linear n w\nx = add x a\n"), kind, 2);
        /* Gated layers: blocks of 32 that are not full, and of 64; the gate second; a mixed pair. */
        test_batch(TEXT_TOP("n = rmsnorm x b\ng = linear n g\nu = linear n h\ng = silu g\nu = mul g u\nu = linear u o b\nx = add x u\n"), kind, 1);
        test_batch(TEXT_TOP("u = linear x g2 b2\ng = linear x g2\ng = gelu_tanh g\nu = mul g u\nu = linear u o2\nu = scale u 0.1\nx = add x u\n"), kind, 1);
        /* What others read too is kept, and what does not fit a pass runs alone. */
        test_batch(TEXT_TOP("n = rmsnorm x b\na = linear n w\nx = add n a\ng = linear x g\nu = linear x h\nz = silu g\nu = mul z u\nu = mul u g\nu = linear u o\nx = add x u\n"), kind, 3);
    }
}

/* ---- mixture of experts ---- */

enum { ALL = 5, IN = 12, MID = 13, OUT = 6 }; /* experts, and the sizes of each */
static double down[ALL * OUT * MID], gate[ALL * MID * IN], up[ALL * MID * IN];

/* Weights of the two largest of five logits. */
static void two_of(const double *x, int own, double *s) {
    int a = 0, b = -1;
    double all = 0, two;
    for (int i = 1; i < ALL; i++) if (x[i] > x[a]) a = i;
    for (int i = 0; i < ALL; i++) if (i != a && (b < 0 || x[i] > x[b])) b = i;
    for (int i = 0; i < ALL; i++) { all += exp(x[i]); s[i] = 0; }
    two = exp(x[a]) + exp(x[b]);
    s[a] = exp(x[a]) / (own ? two : all);
    s[b] = exp(x[b]) / (own ? two : all);
}

static double row_times(const double *w, const double *x, int n) {
    double y = 0;
    for (int i = 0; i < n; i++) y += w[i] * x[i];
    return y;
}

/* Adds s times expert e of x to y. */
static double (*bend)(double) = silu;
static void add_expert(int e, double s, const double *x, double *y) {
    double h[MID];
    for (int i = 0; i < MID; i++) {
        int r = (e * MID + i) * IN;
        h[i] = bend(row_times(gate + r, x, IN)) * row_times(up + r, x, IN);
    }
    for (int i = 0; i < OUT; i++) y[i] += s * row_times(down + (e * OUT + i) * MID, h, MID);
}

static void test_experts(int own) {
    static rig r;
    double y[3 * OUT] = {0}, s[ALL];
    char top[256];
    snprintf(top, sizeof top, TOP("i = image 1 3 17\nx = slice i 0 12\nl = slice i 12 5\ns = route l 2 %d\ny = experts x s d g u\n"), own);
    EXPECT(!test_model(&r.m, top));
    test_weight(&r.m, (sbp_weight){"d", 8, ALL * OUT, MID, {0}, NULL, ALL}, down);
    test_weight(&r.m, (sbp_weight){"g", 8, ALL * MID, IN, {0}, NULL, ALL}, gate);
    test_weight(&r.m, (sbp_weight){"u", 8, ALL * MID, IN, {0}, NULL, ALL}, up);
    if (start(&r, (sbp_setup){1, 0, 1, 0, 1, 0})) {
        for (int k = 0; k < 3 * ALL; k++) {
            two_of(r.x + k / ALL * 17 + IN, own, s);
            add_expert(k % ALL, s[k % ALL], r.x + k / ALL * 17, y + k / ALL * OUT);
        }
        near(own ? "experts, own softmax" : "experts, whole softmax", &r, y, 0.04);
    }
    stop(&r);
}

/* Gate and up in one matrix, all experts running; then one channel for all. */
static void test_experts_joined(int gelu) {
    char top[256];
    bend = gelu ? gelu_tanh : silu;
    static rig r;
    static double both[2 * ALL * MID * IN];
    double y[8 * OUT] = {0};
    snprintf(top, sizeof top, TOP("i = image 1 8 18\nx = slice i 0 12\nl = slice i 12 5\nz = slice i 17 1\ns = route l 5 1\nu = experts%s x s d g\ny = mul u z\n"), gelu ? "_gelu" : "");
    EXPECT(!test_model(&r.m, top));
    test_weight(&r.m, (sbp_weight){"d", 4, ALL * OUT, MID, {0}, NULL, ALL}, down);
    test_weight(&r.m, (sbp_weight){"g", 4, ALL * 2 * MID, IN, {0}, NULL, ALL}, both);
    for (int i = 0; i < ALL * MID * IN; i++) {
        int from = i / (MID * IN) * MID * IN + i;
        gate[i] = both[from];
        up[i] = both[from + MID * IN];
    }
    if (start(&r, (sbp_setup){1, 0, 1, 0, 1, 0})) {
        for (int k = 0; k < 8; k++) {
            const double *x = r.x + k * 18;
            double sum = 0;
            for (int i = 0; i < ALL; i++) sum += exp(x[IN + i]);
            for (int i = 0; i < ALL; i++) add_expert(i, x[17] * exp(x[IN + i]) / sum, x, y + k * OUT);
        }
        near(gelu ? "experts, gelu" : "experts, gate with up", &r, y, 0.04);
    }
    stop(&r);
}

/* ---- programs that must be refused ---- */

static void test_refused(void) {
    static const char *const bad[] = {"y = up2 x\n", "x = what\n", "x = image 1 1\n", "x = image 1 1 1 1\n", "x = image 0 1 1\n", "x = image 1 1 1.5\n",
        "x = image 1000000000 1000000000 1000000000\n", "x = image 2 2 2\nz = image 3 3 3\n", "x = image 1 1 4\ny = linear x none\n", "x = image 1 1 4\ny = linear x w\n",
        "x = image 1 1 4\ny = linear x -\n", "x = image 1 1 5\ny = linear x g\n", "x = image 1 1 5\ny = head x w\n", "x = image 1 1 4\ny = conv x w - 1000000000 1 0 0\n",
        "x = image 1 1 5\ny = conv x w - 1 0 0 0\n", "x = image 1 1 5\ny = conv x w - 1 1 -1 0\n", "x = image 1 1 5\ny = slice x 3 3\n", "x = image 1 1 5\ny = slice x 1000000000 1000000000\n",
        "x = image 1 1 6\ny = rope x 4 100\n", "x = image 1 1 6\ny = rope x 1 0\n", "x = image 1 2 6\ny = rope x 1 100\n", "x = image 1 1 6\ny = attend x x x 0 1\n",
        "x = image 1 2 6\ny = attend x x x 1 1\n", "x = image 1 1 5\ny = groupnorm x - - 2\n", "x = image 1 1 5\nz = image 1 1 5\ny = scale z 1/0\n", "x = timestep 3 0\n",
        "x = image 1 1 5\nz = slice x 0 4\ny = add x z\n", "x = image 1 1 5\ny = route x 6 1\n", "x = image 1 1 5\ny = route x 0 1\n",
        "x = image 1 1 5\ny = route x 2 2\n", "x = image 1 1 5\ny = experts x x w w w\n", "x = image 1 1 5\ns = slice x 0 3\ny = experts x s w w w\n",
        "x = image 1 1 5\ny = linear x p\n", "x = image 1 1 4\ny = gain x g\n", "x = image 1 1 5\ny = gain x -\n", "x = image 1 1 6\ny = rope x 1 100 2\n",
        "x = image 1 1 6\ny = attend x x x 1 1 1 -1\n", "x = image 1 1 5\ns = slice x 0 3\ny = experts x s p p p\n", "x = image 1 1 5\ns = slice x 0 2\ny = experts x s p p p\n"};
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) {
        sbp_model m;
        sbp_engine e;
        char top[512];
        snprintf(top, sizeof top, TOP("%s"), bad[i]);
        int ready = !test_model(&m, top);
        test_weight(&m, (sbp_weight){"w", 4, 3, 5, {0}, NULL, 0}, NULL);
        test_weight(&m, (sbp_weight){"p", 4, 6, 5, {0}, NULL, 2}, NULL);
        test_weight(&m, (sbp_weight){"g", 16, 1, 5, {0}, NULL, 0}, NULL);
        int opened = ready && !sbp_engine_open(&e, &m, (sbp_setup){1, 0, 1, 0, 1, 0});
        if (!EXPECT(!opened)) { printf("  the program was %s", bad[i]); sbp_engine_close(&e); }
        sbp_model_free(&m);
    }
}

/* ---- words at the ends of the line ---- */

static void test_ends(void) {
    sbp_pos top = sbp_put(1, INT64_MAX), low = sbp_put(1, -SBP_SPAN), one = sbp_put(1, 0);
    EXPECT(sbp_log(top) == SBP_SPAN && sbp_log(sbp_mul(top, top)) >= SBP_SPAN - SBP_ONE / 1024);
    EXPECT(sbp_mul(low, low).at == 0 && sbp_shift(low, -100000).at == 0 && sbp_mul(top, SBP_ZERO_WORD).at == 0);
    EXPECT(sbp_add(one, sbp_neg(one)).at == 0 && sbp_add(one, SBP_ZERO_WORD).at == one.at);
    EXPECT(sbp_to_word(NAN).at == 0 && sbp_to_word(INFINITY).at == 0 && sbp_to_word(0).at == 0);
    EXPECT(sbp_exp(sbp_neg(top)).at != 0 && !sbp_is_zero(sbp_exp(top)));
    sbp_mat m;
    sbp_vec v;
    EXPECT(sbp_mat_alloc(&m, (sbp_shape){4, 1, INT32_MAX, 0}) && sbp_mat_alloc(&m, (sbp_shape){4, 0, 5, 0}) && sbp_mat_alloc(&m, (sbp_shape){4, 1, 5, 48}) && sbp_vec_alloc(&v, 0));
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: %s <folder>\n", argv[0]); return 2; }
    if (!freopen(test_path(argv[1], "messages2.txt"), "w", stderr)) return 2;
    sbp_ops_init();
    test_linear(4, SBP_SUM_WORD);
    test_linear(8, SBP_SUM_WORD);
    test_linear(8, SBP_SUM_MIRROR);
    test_entries();
    test_norms();
    test_conv();
    test_attend_all();
    test_attend(0);
    test_attend(0.3);
    test_window();
    test_state();
    test_embed();
    test_batches();
    test_experts(1);
    test_experts(0);
    test_experts_joined(0);
    test_experts_joined(1);
    test_refused();
    test_ends();
    return test_done("nodes");
}
