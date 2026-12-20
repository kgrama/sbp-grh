/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/*
 * Berkeley TestFloat-style Integer, IEEE 754 Float/Double, and SBP Boundary Suite (C11)
 * Verifies sdk/c/sbp.c across all 7 SBP presets (SBP4..SBP64), all 13 canonical bases, and all 49 mutual format pairs.
 */
#include "sbp.h"
#include <assert.h>
#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdio.h>

static int passed = 0;
#define OK(cond) do { assert(cond); passed++; } while (0)

int main(void) {
    /* 1. Integer boundary suite */
    const int64_t int_bounds[] = {
        0, 1, -1, 2, -2, 127, -128, 255, 32767, -32768, 65535,
        INT32_MAX, INT32_MIN, INT64_MAX, INT64_MIN
    };
    const sbp_i128 mirrors[] = { 0, 12, 192, 0xC000, 0xC0000000LL, (sbp_i128)0xC000000000000000ULL };
    for (size_t mi = 0; mi < sizeof(mirrors)/sizeof(mirrors[0]); mi++) {
        sbp_i128 M = mirrors[mi];
        for (size_t i = 0; i < sizeof(int_bounds)/sizeof(int_bounds[0]); i++) {
            sbp_i128 p = (sbp_i128)int_bounds[i];
            OK(sbp_line_reflect(M, sbp_line_reflect(M, p)) == p);
            OK(sbp_line_add(M, p, M) == p);
            OK(sbp_line_sub(M, p, p) == M);
        }
    }

    const uint64_t gray_bounds[] = {
        0ULL, 1ULL, 2ULL, 0x7FULL, 0x80ULL, 0xFFULL, 0x7FFFULL, 0x8000ULL, 0xFFFFULL,
        0x7FFFFFFFULL, 0x80000000ULL, 0xFFFFFFFFULL,
        0x7FFFFFFFFFFFFFFFULL, 0x8000000000000000ULL, 0xFFFFFFFFFFFFFFFFULL
    };
    for (size_t i = 0; i < sizeof(gray_bounds)/sizeof(gray_bounds[0]); i++) {
        OK(sbp_gray_decode(sbp_gray_encode(gray_bounds[i])) == gray_bounds[i]);
    }

    /* 2. IEEE 754 float (f32) & double (f64) boundary suite across all 13 canonical bases */
    const double ieee_cases[] = {
        0.0, -0.0, INFINITY, -INFINITY, NAN,
        1.0, -1.0, 2.0, -2.0, 0.5, -0.5,
        1.0 + DBL_EPSILON, 1.0 - DBL_EPSILON * 0.5,
        (double)FLT_TRUE_MIN, -(double)FLT_TRUE_MIN,
        (double)FLT_MIN, -(double)FLT_MIN,
        (double)FLT_MAX, -(double)FLT_MAX,
        DBL_TRUE_MIN, -DBL_TRUE_MIN,
        DBL_MIN, -DBL_MIN,
        DBL_MAX, -DBL_MAX
    };

    const sbp_base_t all_bases[13] = {
        SBP_BASE_E, SBP_BASE_2, SBP_BASE_10, SBP_BASE_PI, SBP_BASE_PHI, SBP_BASE_SQRT2,
        SBP_BASE_SILVER, SBP_BASE_PLASTIC, SBP_BASE_TRIBONACCI, SBP_BASE_LIGHT_MS,
        SBP_BASE_AVOGADRO, SBP_BASE_INV_ALPHA, SBP_BASE_ALPHA
    };

    for (size_t bi = 0; bi < 13; bi++) {
        for (int fi = 0; fi < 7; fi++) {
            sbp_format_t f = sbp_make_format((sbp_preset_t)fi, all_bases[bi]);
            for (size_t ci = 0; ci < sizeof(ieee_cases)/sizeof(ieee_cases[0]); ci++) {
                double x = ieee_cases[ci];
                uint64_t w = sbp_from_double(&f, x, f.base.ln_base);
                double y = sbp_to_double(&f, w, f.base.ln_base);
                if (isnan(x)) { OK(w == f.nan && isnan(y)); }
                else if (x == 0.0) { OK(w == f.zero && y == 0.0); }
                else if (isinf(x) && x > 0) { OK(w == f.pos_inf && isinf(y) && y > 0); }
                else if (isinf(x) && x < 0) { OK(w == f.neg_inf && isinf(y) && y < 0); }
                else if (w != f.zero) { OK((x > 0) == (y > 0)); }
            }
        }
    }

    sbp_format_t fmts[7];
    for (int i = 0; i < 7; i++) fmts[i] = sbp_make_format((sbp_preset_t)i, SBP_BASE_E);

    OK(sbp_classify(&fmts[SBP_32], sbp_from_double(&fmts[SBP_32], (double)FLT_TRUE_MIN, 1.0)) == SBP_CLS_FINITE_POS);
    OK(sbp_classify(&fmts[SBP_32], sbp_from_double(&fmts[SBP_32], (double)FLT_MAX, 1.0)) == SBP_CLS_FINITE_POS);
    OK(sbp_classify(&fmts[SBP_64], sbp_from_double(&fmts[SBP_64], DBL_TRUE_MIN, 1.0)) == SBP_CLS_FINITE_POS);
    OK(sbp_classify(&fmts[SBP_64], sbp_from_double(&fmts[SBP_64], DBL_MAX, 1.0)) == SBP_CLS_FINITE_POS);

    /* 3. SBP boundaries, signed overflow recovery, and 49 mutual conversions */
    for (int fi = 0; fi < 7; fi++) {
        const sbp_format_t *f = &fmts[fi];
        OK(f->smallest_neg + 1ULL == f->smallest_pos);
        OK(sbp_neg(f, f->smallest_neg) == f->smallest_pos);
        OK(sbp_neg(f, f->largest_neg) == f->largest_pos);

        sbp_op_result_t mhi = sbp_unit_mul(f, f->largest_pos, f->largest_pos);
        OK(mhi.word >= f->smallest_pos && mhi.word <= f->largest_pos && mhi.rebased);
        sbp_op_result_t mneg = sbp_unit_mul(f, f->largest_neg, f->largest_pos);
        OK(mneg.word >= f->largest_neg && mneg.word <= f->smallest_neg && mneg.rebased);
        sbp_op_result_t ohi = sbp_log_offset_add(f, f->largest_pos, f->largest_pos);
        OK(ohi.word >= f->smallest_pos && ohi.word <= f->largest_pos && ohi.rebased);

        sbp_recover_t rhi = sbp_overflow_recover_add(f, (sbp_i128)f->one, f->largest_pos, f->largest_pos);
        OK(rhi.word >= f->smallest_pos && rhi.word <= f->largest_pos);
        sbp_recover_t rlo = sbp_overflow_recover_add(f, (sbp_i128)f->one, f->smallest_pos, f->smallest_pos);
        OK(rlo.word >= f->smallest_pos && rlo.word <= f->largest_pos);

        for (int ti = 0; ti < 7; ti++) {
            const sbp_format_t *t = &fmts[ti];
            OK(sbp_convert_format(f, t, f->zero) == t->zero);
            OK(sbp_convert_format(f, t, f->neg_inf) == t->neg_inf);
            OK(sbp_convert_format(f, t, f->pos_inf) == t->pos_inf);
            OK(sbp_convert_format(f, t, f->nan) == t->nan);
            OK(sbp_convert_format(f, t, f->one) == t->one);
            OK(sbp_convert_format(f, t, f->neg_one) == t->neg_one);
        }
    }

    printf("Berkeley TestFloat-style Integer/Float/Boundary Suite (C11): %d assertions PASSED\n", passed);
    return 0;
}
