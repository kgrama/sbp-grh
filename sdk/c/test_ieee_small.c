/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/*
 * IEEE 754 small-float suite (C11): exhaustive over every bit pattern of
 *   binary16 (1:5:10), an 8-bit minifloat (1:4:3), a 6-bit minifloat (1:3:2) and a 4-bit minifloat (1:2:1),
 * converted into each of the 7 SBP presets (SBP4..SBP64, base e).
 */
#include "sbp.h"
#include <assert.h>
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

static long passed = 0;
#define OK(cond) do { assert(cond); passed++; } while (0)

/* Decode an IEEE-style word with eb exponent bits and mb fraction bits. */
static double ieee_decode(uint32_t bits, int eb, int mb) {
    uint32_t frac = bits & ((1u << mb) - 1u);
    uint32_t ex = (bits >> mb) & ((1u << eb) - 1u);
    int neg = (int)((bits >> (eb + mb)) & 1u);
    int bias = (1 << (eb - 1)) - 1;
    double v;
    if (ex == (1u << eb) - 1u) v = frac ? NAN : INFINITY;
    else if (ex == 0) v = ldexp((double)frac, 1 - bias - mb);
    else v = ldexp((double)(frac | (1u << mb)), (int)ex - bias - mb);
    return neg ? -v : v;
}

int main(void) {
    static const struct { const char *name; int eb, mb; } small[] = {
        { "binary16", 5, 10 }, { "minifloat8", 4, 3 }, { "minifloat6", 3, 2 }, { "minifloat4", 2, 1 }
    };
    sbp_format_t fmts[7];
    for (int i = 0; i < 7; i++) fmts[i] = sbp_make_format((sbp_preset_t)i, SBP_BASE_E);
    const sbp_format_t *f64 = &fmts[SBP_64];

    for (size_t si = 0; si < sizeof(small) / sizeof(small[0]); si++) {
        int eb = small[si].eb, mb = small[si].mb;
        uint32_t half = 1u << (eb + mb); /* number of non-negative patterns */
        for (int fi = 0; fi < 7; fi++) {
            const sbp_format_t *f = &fmts[fi];
            double half_step = expm1(0.5 / (double)f->rdx);
            uint64_t step64 = 1ULL << (48 - f->lin_bits);
            uint64_t prev_w = 0; int have_prev = 0;
            for (uint32_t b = 0; b < half; b++) {
                double x = ieee_decode(b, eb, mb);
                uint64_t w = sbp_from_double(f, x, 1.0);
                uint64_t wn = sbp_from_double(f, ieee_decode(b | half, eb, mb), 1.0);
                double y = sbp_to_double(f, w, 1.0);
                if (isnan(x)) { OK(w == f->nan && wn == f->nan && isnan(y)); continue; }
                /* sign mirror: converting -x is the complement of converting x */
                OK(wn == sbp_neg(f, w));
                if (x == 0.0) { OK(w == f->zero && y == 0.0); }
                else if (isinf(x)) { OK(w == f->pos_inf && wn == f->neg_inf && isinf(y)); }
                else {
                    sbp_class_t cls = sbp_classify(f, w);
                    OK(cls == SBP_CLS_FINITE_POS || cls == SBP_CLS_ZERO || cls == SBP_CLS_POS_INF);
                    /* in range: strict half-ULP in both SBP64 code-space (zero floats) and IEEE boundary */
                    if (cls == SBP_CLS_FINITE_POS) {
                        uint64_t w64 = sbp_from_double(f64, x, 1.0);
                        uint64_t w_n = sbp_convert_format(f64, f, w64);
                        if (sbp_classify(f, w_n) == SBP_CLS_FINITE_POS) {
                            uint64_t w_back = sbp_convert_format(f, f64, w_n);
                            uint64_t diff = w_back >= w64 ? (w_back - w64) : (w64 - w_back);
                            OK((sbp_u128)diff * 2U <= (sbp_u128)step64);
                        }
                        OK(fabs(y / x - 1.0) <= half_step * (1.0 + 1e-12) + 2.0 * DBL_EPSILON);
                    }
                    /* order: larger IEEE value never gets a smaller code */
                    if (have_prev) OK(w >= prev_w);
                    prev_w = w; have_prev = 1;
                    /* SBP32/48/64 hold every finite small-float value, and keep distinct values distinct */
                    if (f->width >= 32) OK(cls == SBP_CLS_FINITE_POS);
                }
            }
            if (f->width >= 32) {
                uint64_t pw = 0;
                for (uint32_t b = 1; b < half; b++) {
                    double x = ieee_decode(b, eb, mb);
                    if (!isfinite(x)) break;
                    uint64_t w = sbp_from_double(f, x, 1.0);
                    if (b > 1) OK(w > pw);
                    pw = w;
                }
            }
        }
    }
    printf("IEEE 754 small-float suite (C11): %ld assertions PASSED\n", passed);
    return 0;
}
