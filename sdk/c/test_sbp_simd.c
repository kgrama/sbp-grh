/*
 * Exhaustive & randomized bit-exact verification suite for sdk/c/sbp_simd.h.
 * Zero-tolerance check against scalar sbp.h across AVX2, SSE2, and SCALAR tiers.
 */
#include "sbp_simd.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rng_next(void) {
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 2685821657736338717ULL;
}

static void test_sbp8_exhaustive(void) {
    const size_t N = 65536;
    uint8_t *a = (uint8_t *)malloc(N);
    uint8_t *b = (uint8_t *)malloc(N);
    uint8_t *out = (uint8_t *)malloc(N);
    uint8_t *sf = (uint8_t *)malloc(N);
    assert(a && b && out && sf);

    for (size_t i = 0; i < 256; ++i) {
        for (size_t j = 0; j < 256; ++j) {
            a[i * 256 + j] = (uint8_t)i;
            b[i * 256 + j] = (uint8_t)j;
        }
    }

    sbp_format_t fe = sbp_make_format(SBP_8, SBP_BASE_E);
    sbp_format_t fa = sbp_make_format(SBP_8, SBP_BASE_ALPHA);

    sbp8_neg_n(a, out, N);
    for (size_t i = 0; i < N; ++i) assert(out[i] == (uint8_t)sbp_neg(&fe, a[i]));

    sbp8_vadd_sat_n(a, b, out, N);
    for (size_t i = 0; i < N; ++i) assert(out[i] == (uint8_t)sbp_log_offset_add_sat(&fe, a[i], b[i]));

    sbp8_vsub_sat_n(a, b, out, N);
    for (size_t i = 0; i < N; ++i) assert(out[i] == (uint8_t)sbp_log_offset_sub_sat(&fe, a[i], b[i]));

    sbp8_vadd_n(a, b, out, sf, N);
    for (size_t i = 0; i < N; ++i) {
        sbp_op_result_t r = sbp_log_offset_add(&fe, a[i], b[i]);
        assert(out[i] == (uint8_t)r.word && sf[i] == (uint8_t)r.scale_factor);
    }

    sbp8_vsub_n(a, b, out, sf, N);
    for (size_t i = 0; i < N; ++i) {
        sbp_op_result_t r = sbp_log_offset_sub(&fe, a[i], b[i]);
        assert(out[i] == (uint8_t)r.word && sf[i] == (uint8_t)r.scale_factor);
    }

    sbp8_unit_mul_sat_n(a, b, out, N, false);
    for (size_t i = 0; i < N; ++i) assert(out[i] == (uint8_t)sbp_unit_mul_sat(&fe, a[i], b[i]));
    sbp8_unit_mul_sat_n(a, b, out, N, true);
    for (size_t i = 0; i < N; ++i) assert(out[i] == (uint8_t)sbp_unit_mul_sat(&fa, a[i], b[i]));

    sbp8_unit_div_sat_n(a, b, out, N, false);
    for (size_t i = 0; i < N; ++i) assert(out[i] == (uint8_t)sbp_unit_div_sat(&fe, a[i], b[i]));
    sbp8_unit_div_sat_n(a, b, out, N, true);
    for (size_t i = 0; i < N; ++i) assert(out[i] == (uint8_t)sbp_unit_div_sat(&fa, a[i], b[i]));

    sbp8_unit_mul_n(a, b, out, sf, N);
    for (size_t i = 0; i < N; ++i) {
        sbp_op_result_t r = sbp_unit_mul(&fe, a[i], b[i]);
        assert(out[i] == (uint8_t)r.word && sf[i] == (uint8_t)r.scale_factor);
    }

    free(a); free(b); free(out); free(sf);
}

static uint64_t sample_word(const sbp_format_t *f, size_t idx, size_t sent_pos) {
    static const uint64_t sents[4] = { 0, 1, 2, 3 };
    if (idx == sent_pos) {
        uint64_t k = sents[rng_next() & 3];
        if (k == 2) return f->pos_inf;
        if (k == 3) return f->nan;
        return k;
    }
    uint64_t r = rng_next() % 10;
    if (r == 0) return f->smallest_neg;
    if (r == 1) return f->smallest_pos;
    if (r == 2) return f->largest_neg;
    if (r == 3) return f->largest_pos;
    if (r == 4) return f->one;
    return rng_next() & f->mask;
}

static void test_sbp16_32_64_tails(void) {
    static const size_t lens[] = { 0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 1023, 1024, 1025 };
    const size_t MAXN = 1025;

    uint16_t a16[1025], b16[1025], o16[1025], s16[1025];
    uint32_t a32[1025], b32[1025], o32[1025], s32[1025];
    uint64_t a64[1025], b64[1025], o64[1025];

    sbp_format_t f16 = sbp_make_format(SBP_16, SBP_BASE_E);
    sbp_format_t f16a = sbp_make_format(SBP_16, SBP_BASE_ALPHA);
    sbp_format_t f32 = sbp_make_format(SBP_32, SBP_BASE_E);
    sbp_format_t f32a = sbp_make_format(SBP_32, SBP_BASE_ALPHA);
    sbp_format_t f64 = sbp_make_format(SBP_64, SBP_BASE_E);
    sbp_format_t f64a = sbp_make_format(SBP_64, SBP_BASE_ALPHA);

    for (size_t li = 0; li < sizeof(lens) / sizeof(lens[0]); ++li) {
        size_t n = lens[li];
        size_t sp = (n > 0) ? (n / 2) : MAXN;
        for (size_t i = 0; i < n; ++i) {
            a16[i] = (uint16_t)sample_word(&f16, i, sp);
            b16[i] = (uint16_t)sample_word(&f16, i, (n > 1 ? n - 1 : MAXN));
            a32[i] = (uint32_t)sample_word(&f32, i, sp);
            b32[i] = (uint32_t)sample_word(&f32, i, (n > 1 ? n - 1 : MAXN));
            a64[i] = sample_word(&f64, i, sp);
            b64[i] = sample_word(&f64, i, (n > 1 ? n - 1 : MAXN));
        }

        /* SBP16 */
        sbp16_neg_n(a16, o16, n);
        for (size_t i = 0; i < n; ++i) assert(o16[i] == (uint16_t)sbp_neg(&f16, a16[i]));
        sbp16_vadd_sat_n(a16, b16, o16, n);
        for (size_t i = 0; i < n; ++i) assert(o16[i] == (uint16_t)sbp_log_offset_add_sat(&f16, a16[i], b16[i]));
        sbp16_vsub_sat_n(a16, b16, o16, n);
        for (size_t i = 0; i < n; ++i) assert(o16[i] == (uint16_t)sbp_log_offset_sub_sat(&f16, a16[i], b16[i]));
        sbp16_vadd_n(a16, b16, o16, s16, n);
        for (size_t i = 0; i < n; ++i) {
            sbp_op_result_t r = sbp_log_offset_add(&f16, a16[i], b16[i]);
            assert(o16[i] == (uint16_t)r.word && s16[i] == (uint16_t)r.scale_factor);
        }
        sbp16_vsub_n(a16, b16, o16, s16, n);
        for (size_t i = 0; i < n; ++i) {
            sbp_op_result_t r = sbp_log_offset_sub(&f16, a16[i], b16[i]);
            assert(o16[i] == (uint16_t)r.word && s16[i] == (uint16_t)r.scale_factor);
        }
        sbp16_unit_mul_sat_n(a16, b16, o16, n, false);
        for (size_t i = 0; i < n; ++i) assert(o16[i] == (uint16_t)sbp_unit_mul_sat(&f16, a16[i], b16[i]));
        sbp16_unit_mul_sat_n(a16, b16, o16, n, true);
        for (size_t i = 0; i < n; ++i) assert(o16[i] == (uint16_t)sbp_unit_mul_sat(&f16a, a16[i], b16[i]));
        sbp16_unit_div_sat_n(a16, b16, o16, n, false);
        for (size_t i = 0; i < n; ++i) assert(o16[i] == (uint16_t)sbp_unit_div_sat(&f16, a16[i], b16[i]));
        sbp16_unit_div_sat_n(a16, b16, o16, n, true);
        for (size_t i = 0; i < n; ++i) assert(o16[i] == (uint16_t)sbp_unit_div_sat(&f16a, a16[i], b16[i]));
        sbp16_unit_mul_n(a16, b16, o16, s16, n);
        for (size_t i = 0; i < n; ++i) {
            sbp_op_result_t r = sbp_unit_mul(&f16, a16[i], b16[i]);
            assert(o16[i] == (uint16_t)r.word && s16[i] == (uint16_t)r.scale_factor);
        }
        sbp16_unit_div_n(a16, b16, o16, s16, n);
        for (size_t i = 0; i < n; ++i) {
            sbp_op_result_t r = sbp_unit_div(&f16, a16[i], b16[i]);
            assert(o16[i] == (uint16_t)r.word && s16[i] == (uint16_t)r.scale_factor);
        }

        /* SBP32 */
        sbp32_neg_n(a32, o32, n);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_neg(&f32, a32[i]));
        sbp32_vadd_sat_n(a32, b32, o32, n);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_log_offset_add_sat(&f32, a32[i], b32[i]));
        sbp32_vsub_sat_n(a32, b32, o32, n);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_log_offset_sub_sat(&f32, a32[i], b32[i]));
        sbp32_vadd_n(a32, b32, o32, s32, n);
        for (size_t i = 0; i < n; ++i) {
            sbp_op_result_t r = sbp_log_offset_add(&f32, a32[i], b32[i]);
            assert(o32[i] == (uint32_t)r.word && s32[i] == (uint32_t)r.scale_factor);
        }
        sbp32_vsub_n(a32, b32, o32, s32, n);
        for (size_t i = 0; i < n; ++i) {
            sbp_op_result_t r = sbp_log_offset_sub(&f32, a32[i], b32[i]);
            assert(o32[i] == (uint32_t)r.word && s32[i] == (uint32_t)r.scale_factor);
        }
        sbp32_unit_mul_sat_n(a32, b32, o32, n, false);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_unit_mul_sat(&f32, a32[i], b32[i]));
        sbp32_unit_mul_sat_n(a32, b32, o32, n, true);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_unit_mul_sat(&f32a, a32[i], b32[i]));
        sbp32_unit_div_sat_n(a32, b32, o32, n, false);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_unit_div_sat(&f32, a32[i], b32[i]));
        sbp32_unit_div_sat_n(a32, b32, o32, n, true);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_unit_div_sat(&f32a, a32[i], b32[i]));
        sbp32_unit_recip_sat_n(a32, o32, n, false);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_unit_recip_sat(&f32, a32[i]));
        sbp32_unit_recip_sat_n(a32, o32, n, true);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_unit_recip_sat(&f32a, a32[i]));
        sbp32_unit_mul_n(a32, b32, o32, s32, n);
        for (size_t i = 0; i < n; ++i) {
            sbp_op_result_t r = sbp_unit_mul(&f32, a32[i], b32[i]);
            assert(o32[i] == (uint32_t)r.word && s32[i] == (uint32_t)r.scale_factor);
        }
        sbp32_unit_div_n(a32, b32, o32, s32, n);
        for (size_t i = 0; i < n; ++i) {
            sbp_op_result_t r = sbp_unit_div(&f32, a32[i], b32[i]);
            assert(o32[i] == (uint32_t)r.word && s32[i] == (uint32_t)r.scale_factor);
        }

        /* Polar32 & Gray32 */
        sbp32_polar_mul_n(a32, b32, o32, n);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_polar_mul(16, 16, a32[i], b32[i]));
        sbp32_polar_div_n(a32, b32, o32, n);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_polar_div(16, 16, a32[i], b32[i]));
        sbp32_polar_recip_n(a32, o32, n);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_polar_recip(16, 16, a32[i]));
        sbp32_polar_rot90_n(a32, o32, n);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_polar_rot90(16, 16, a32[i]));
        sbp32_gray_encode_n(a32, o32, n);
        for (size_t i = 0; i < n; ++i) assert(o32[i] == (uint32_t)sbp_gray_encode(a32[i]));
        sbp32_gray_decode_n(o32, s32, n);
        for (size_t i = 0; i < n; ++i) assert(s32[i] == a32[i]);

        /* SBP64 & Polar64 */
        sbp64_neg_n(a64, o64, n);
        for (size_t i = 0; i < n; ++i) assert(o64[i] == sbp_neg(&f64, a64[i]));
        sbp64_vadd_sat_n(a64, b64, o64, n);
        for (size_t i = 0; i < n; ++i) assert(o64[i] == sbp_log_offset_add_sat(&f64, a64[i], b64[i]));
        sbp64_vsub_sat_n(a64, b64, o64, n);
        for (size_t i = 0; i < n; ++i) assert(o64[i] == sbp_log_offset_sub_sat(&f64, a64[i], b64[i]));
        sbp64_unit_mul_sat_n(a64, b64, o64, n, false);
        for (size_t i = 0; i < n; ++i) assert(o64[i] == sbp_unit_mul_sat(&f64, a64[i], b64[i]));
        sbp64_unit_mul_sat_n(a64, b64, o64, n, true);
        for (size_t i = 0; i < n; ++i) assert(o64[i] == sbp_unit_mul_sat(&f64a, a64[i], b64[i]));
        sbp64_unit_div_sat_n(a64, b64, o64, n, false);
        for (size_t i = 0; i < n; ++i) assert(o64[i] == sbp_unit_div_sat(&f64, a64[i], b64[i]));
        sbp64_unit_div_sat_n(a64, b64, o64, n, true);
        for (size_t i = 0; i < n; ++i) assert(o64[i] == sbp_unit_div_sat(&f64a, a64[i], b64[i]));
        sbp64_polar_mul_n(a64, b64, o64, n);
        for (size_t i = 0; i < n; ++i) assert(o64[i] == sbp_polar_mul(32, 32, a64[i], b64[i]));
        sbp64_polar_div_n(a64, b64, o64, n);
        for (size_t i = 0; i < n; ++i) assert(o64[i] == sbp_polar_div(32, 32, a64[i], b64[i]));
    }
}

static void test_reductions(void) {
    sbp_format_t f = sbp_make_format(SBP_32, SBP_BASE_E);
    uint32_t v[100];
    int64_t expected_d = 0;
    for (size_t i = 0; i < 100; ++i) {
        int64_t d = (int64_t)((i % 7) * 1000) - 2500;
        v[i] = (d >= 0) ? (uint32_t)(f.msb + (uint64_t)d) : (uint32_t)(f.msb - 1ULL - (uint64_t)(-d));
        expected_d += d;
    }
    sbp_op_result_t s = sbp32_vsum_reduce(&f, v, 100);
    uint64_t exp_w = (expected_d >= 0) ? (f.msb + (uint64_t)expected_d) : (f.msb - 1ULL - (uint64_t)(-expected_d));
    assert(s.scale_factor == 1 && s.word == exp_w);

    /* Overflowing sum reduction auto-rebases cleanly */
    uint32_t big[16];
    for (size_t i = 0; i < 16; ++i) big[i] = (uint32_t)f.largest_pos;
    sbp_op_result_t sb = sbp32_vsum_reduce(&f, big, 16);
    assert(sb.rebased && sb.scale_factor == 16 && sb.word == f.largest_pos);

    /* Geometric product reduction exact & signed */
    uint32_t g[16];
    int64_t exp_gd = 0;
    bool exp_neg = false;
    for (size_t i = 0; i < 16; ++i) {
        int64_t d = (int64_t)i * 10 - 50;
        uint32_t pw = (uint32_t)((int64_t)f.one + d);
        bool neg = (i % 3 == 0);
        g[i] = neg ? (uint32_t)sbp_neg(&f, pw) : pw;
        exp_gd += d;
        exp_neg ^= neg;
    }
    sbp_op_result_t gp = sbp32_gprod_reduce(&f, g, 16);
    uint64_t exp_pw = (uint64_t)((int64_t)f.one + exp_gd);
    uint64_t exp_gw = exp_neg ? sbp_neg(&f, exp_pw) : exp_pw;
    assert(gp.scale_factor == 1 && gp.word == exp_gw);

    /* Sentinel propagation */
    v[5] = (uint32_t)f.nan;
    assert(sbp32_vsum_reduce(&f, v, 100).word == f.nan);
    g[5] = 0u;
    assert(sbp32_gprod_reduce(&f, g, 16).word == 0u);
    g[7] = (uint32_t)f.pos_inf;
    assert(sbp32_gprod_reduce(&f, g, 16).word == f.nan);
}

int main(void) {
    test_sbp8_exhaustive();
    test_sbp16_32_64_tails();
    test_reductions();
    printf("SBP SIMD (%s): exhaustive SBP8 (65536 pairs x 10 ops) + SBP16/32/64/Polar/Gray/Reduce PASSED\n",
           SBP_SIMD_ISA_NAME);
    return 0;
}
