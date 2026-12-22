/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/*
 * Berkeley TestFloat-style Integer, IEEE 754 Float/Double, and SBP Boundary Suite (C11)
 * Verifies the C11 SDK (sdk/c/sbp.c + sdk/c/sbp_ieee.c) across all 7 SBP presets (SBP4..SBP64), all 13 canonical bases, and all 49 mutual format pairs.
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
            double half_step = expm1(0.5 * fabs(f.base.ln_base) / (double)f.rdx);
            for (size_t ci = 0; ci < sizeof(ieee_cases)/sizeof(ieee_cases[0]); ci++) {
                double x = ieee_cases[ci];
                uint64_t w = sbp_from_double(&f, x, f.base.ln_base);
                double y = sbp_to_double(&f, w, f.base.ln_base);
                if (isnan(x)) { OK(w == f.nan && isnan(y)); }
                else if (x == 0.0) { OK(w == f.zero && y == 0.0); }
                else if (isinf(x) && x > 0) { OK(w == f.pos_inf && isinf(y) && y > 0); }
                else if (isinf(x) && x < 0) { OK(w == f.neg_inf && isinf(y) && y < 0); }
                else if (w != f.zero && !sbp_is_sentinel(&f, w)) {
                    OK((x > 0) == (w >= f.msb));
                    if (isfinite(y) && y != 0.0) {
                        if (fabs(x) >= DBL_MIN) {
                            OK(fabs(y / x - 1.0) <= half_step * (1.0 + 1e-12) + 2.0 * DBL_EPSILON);
                        } else {
                            OK(fabs(y - x) <= fabs(x) * half_step * (1.0 + 1e-12) + 2.0 * DBL_TRUE_MIN);
                        }
                    } else if (isinf(y)) {
                        /* Nearest code rounded slightly past DBL_MAX; 1 code inward toward 1.0 must be finite */
                        uint64_t wp = (x > 0) ? w : sbp_neg(&f, w);
                        uint64_t win = wp > f.one ? wp - 1ULL : wp + 1ULL;
                        double yin = fabs(sbp_to_double(&f, win, f.base.ln_base));
                        OK(isfinite(yin) && fabs(yin / fabs(x) - 1.0) <= 2.0 * half_step * (1.0 + 1e-12) + 4.0 * DBL_EPSILON);
                    }
                }
            }
        }
    }

    sbp_format_t fmts[7];
    for (int i = 0; i < 7; i++) fmts[i] = sbp_make_format((sbp_preset_t)i, SBP_BASE_E);

    /* Dense 32-to-64-bit half-ULP sweep (SBP64 code-space + IEEE boundary + pure-integer two-domain exactness) */
    const sbp_format_t *f32 = &fmts[SBP_32];
    const sbp_format_t *f48 = &fmts[SBP_48];
    const sbp_format_t *f64 = &fmts[SBP_64];
    for (int e = -300; e <= 300; e += 12) {
        static const double mants[6] = { 1.0, 1.0000001192092896, 1.23456789012345, 1.4142135623730951, 1.718281828459045, 1.999999999999999 };
        double scale = pow(10.0, (double)e);
        for (int mi = 0; mi < 6; mi++) {
            double x = mants[mi] * scale;
            uint64_t w64 = sbp_from_double(f64, x, 1.0);
            double y64 = sbp_to_double(f64, w64, 1.0);
            double hs64 = expm1(0.5 / (double)f64->rdx);
            OK(sbp_classify(f64, w64) == SBP_CLS_FINITE_POS);
            OK(fabs(y64 / x - 1.0) <= hs64 * (1.0 + 1e-12) + 2.0 * DBL_EPSILON);

            uint64_t w48 = sbp_convert_format(f64, f48, w64);
            uint64_t back48 = sbp_convert_format(f48, f64, w48);
            uint64_t d48 = back48 >= w64 ? (back48 - w64) : (w64 - back48);
            OK((sbp_u128)d48 * 2U <= ((sbp_u128)1U << (48 - f48->lin_bits)));
            double hs48 = expm1(0.5 / (double)f48->rdx);
            OK(fabs(sbp_to_double(f48, w48, 1.0) / x - 1.0) <= hs48 * (1.0 + 1e-12) + 2.0 * DBL_EPSILON);

            if (e >= -42 && e <= 36) {
                uint64_t w32 = sbp_convert_format(f64, f32, w64);
                uint64_t back32 = sbp_convert_format(f32, f64, w32);
                uint64_t d32 = back32 >= w64 ? (back32 - w64) : (w64 - back32);
                OK((sbp_u128)d32 * 2U <= ((sbp_u128)1U << (48 - f32->lin_bits)));
                double hs32 = expm1(0.5 / (double)f32->rdx);
                OK(fabs(sbp_to_double(f32, w32, 1.0) / x - 1.0) <= hs32 * (1.0 + 1e-12) + 2.0 * DBL_EPSILON);
            }
        }
    }
    /* Pure-integer two-domain 0-ULP exactness & zero subnormal cliff across SBP32/48/64 */
    for (int fi = SBP_32; fi <= SBP_64; fi++) {
        const sbp_format_t *f = &fmts[fi];
        OK(sbp_unit_div(f, f->smallest_pos + 1ULL, f->smallest_pos).word == f->one + 1ULL);
        OK(sbp_unit_div(f, f->one + 1ULL, f->one).word == f->one + 1ULL);
        OK(sbp_unit_div(f, f->largest_pos, f->largest_pos - 1ULL).word == f->one + 1ULL);
        uint64_t a = f->one + ((uint64_t)1234567ULL);
        uint64_t b = f->one - ((uint64_t)765432ULL);
        sbp_op_result_t m = sbp_unit_mul(f, a, b);
        OK(!m.rebased && sbp_unit_div(f, m.word, b).word == a);
        uint64_t oa = f->msb + ((uint64_t)1234567ULL);
        uint64_t ob = f->msb + ((uint64_t)765432ULL);
        sbp_op_result_t s = sbp_log_offset_add(f, oa, ob);
        OK(!s.rebased && sbp_log_offset_sub(f, s.word, ob).word == oa);
    }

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
