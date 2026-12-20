/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include "sbp.h"
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static sbp_i128 add10_remap(sbp_i128 d, void *ctx) {
    int64_t k = *(const int64_t *)ctx;
    return d + (sbp_i128)k;
}

static sbp_preset_t preset_from_name(const char *s) {
    if (strcmp(s, "SBP4") == 0)  return SBP_4;
    if (strcmp(s, "SBP6") == 0)  return SBP_6;
    if (strcmp(s, "SBP8") == 0)  return SBP_8;
    if (strcmp(s, "SBP16") == 0) return SBP_16;
    if (strcmp(s, "SBP32") == 0) return SBP_32;
    if (strcmp(s, "SBP48") == 0) return SBP_48;
    return SBP_64;
}

/* Minimal zero-dependency JSON field extractor for sdk/vectors.json verification */
static bool json_str_field(const char *obj, const char *end, const char *key, char *out, size_t cap) {
    char pat[64];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(obj, pat);
    if (!p || p >= end) return false;
    p = strchr(p + strlen(pat), ':');
    if (!p || p >= end) return false;
    p++;
    while (p < end && (*p == ' ' || *p == '\t')) p++;
    if (p < end && *p == '"') {
        p++;
        size_t i = 0;
        while (p < end && *p != '"' && i + 1 < cap) out[i++] = *p++;
        out[i] = '\0';
        return true;
    }
    size_t i = 0;
    while (p < end && *p != ',' && *p != '}' && *p != ' ' && *p != '\n' && i + 1 < cap) out[i++] = *p++;
    out[i] = '\0';
    return i > 0;
}

static uint64_t parse_u64(const char *s) { return strtoull(s, NULL, 10); }
static int64_t  parse_i64(const char *s) { return strtoll(s, NULL, 10); }

static int verify_vectors_json(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) fp = fopen("../vectors.json", "rb");
    assert(fp != NULL && "sdk/vectors.json must exist");
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    assert(buf != NULL);
    size_t rd = fread(buf, 1, (size_t)sz, fp);
    buf[rd] = '\0';
    fclose(fp);

    int checks = 0;
    char tmp[64];

    /* Helper macro to iterate `{ ... }` objects inside `"section": [ ... ]` */
    #define FOR_SECTION(sec_name, body) do { \
        const char *sec = strstr(buf, "\"" sec_name "\""); \
        assert(sec != NULL); \
        const char *arr = strchr(sec, '['); \
        const char *arr_end = strchr(arr, ']'); \
        assert(arr && arr_end); \
        const char *cur = arr; \
        while ((cur = strchr(cur, '{')) != NULL && cur < arr_end) { \
            const char *obj_end = strchr(cur, '}'); \
            assert(obj_end && obj_end < arr_end); \
            body \
            cur = obj_end + 1; \
        } \
    } while (0)

    FOR_SECTION("presets", {
        assert(json_str_field(cur, obj_end, "name", tmp, sizeof(tmp)));
        sbp_format_t f = sbp_make_format(preset_from_name(tmp), SBP_BASE_E);
        assert(json_str_field(cur, obj_end, "msb", tmp, sizeof(tmp)) && f.msb == parse_u64(tmp));
        assert(json_str_field(cur, obj_end, "one", tmp, sizeof(tmp)) && f.one == parse_u64(tmp));
        assert(json_str_field(cur, obj_end, "negOne", tmp, sizeof(tmp)) && f.neg_one == parse_u64(tmp));
        assert(json_str_field(cur, obj_end, "largestPos", tmp, sizeof(tmp)) && f.largest_pos == parse_u64(tmp));
        assert(json_str_field(cur, obj_end, "posInf", tmp, sizeof(tmp)) && f.pos_inf == parse_u64(tmp));
        assert(json_str_field(cur, obj_end, "nan", tmp, sizeof(tmp)) && f.nan == parse_u64(tmp));
        checks += 6;
    });

    FOR_SECTION("line_ops", {
        json_str_field(cur, obj_end, "M", tmp, sizeof(tmp)); sbp_i128 M = (sbp_i128)parse_i64(tmp);
        json_str_field(cur, obj_end, "p", tmp, sizeof(tmp)); sbp_i128 p = (sbp_i128)parse_i64(tmp);
        json_str_field(cur, obj_end, "q", tmp, sizeof(tmp)); sbp_i128 q = (sbp_i128)parse_i64(tmp);
        json_str_field(cur, obj_end, "add", tmp, sizeof(tmp)); assert(sbp_line_add(M, p, q) == (sbp_i128)parse_i64(tmp));
        json_str_field(cur, obj_end, "sub", tmp, sizeof(tmp)); assert(sbp_line_sub(M, p, q) == (sbp_i128)parse_i64(tmp));
        json_str_field(cur, obj_end, "reflect", tmp, sizeof(tmp)); assert(sbp_line_reflect(M, p) == (sbp_i128)parse_i64(tmp));
        json_str_field(cur, obj_end, "scaleN", tmp, sizeof(tmp)); uint64_t sn = parse_u64(tmp);
        json_str_field(cur, obj_end, "scale", tmp, sizeof(tmp)); assert(sbp_line_scale(M, sn, p) == (sbp_i128)parse_i64(tmp));
        checks += 4;
    });

    FOR_SECTION("klein", {
        json_str_field(cur, obj_end, "preset", tmp, sizeof(tmp));
        sbp_format_t f = sbp_make_format(preset_from_name(tmp), SBP_BASE_E);
        json_str_field(cur, obj_end, "w", tmp, sizeof(tmp)); uint64_t w = parse_u64(tmp);
        json_str_field(cur, obj_end, "notSign", tmp, sizeof(tmp)); assert(sbp_klein_mirror(&f, w, true, false) == parse_u64(tmp));
        json_str_field(cur, obj_end, "notMult", tmp, sizeof(tmp)); assert(sbp_klein_mirror(&f, w, false, true) == parse_u64(tmp));
        json_str_field(cur, obj_end, "notMsb", tmp, sizeof(tmp));  assert(sbp_klein_mirror(&f, w, true, true) == parse_u64(tmp));
        checks += 3;
    });

    sbp_format_t f8 = sbp_make_format(SBP_8, SBP_BASE_E);
    FOR_SECTION("vadd_sbp8", {
        json_str_field(cur, obj_end, "a", tmp, sizeof(tmp)); uint64_t a = parse_u64(tmp);
        json_str_field(cur, obj_end, "b", tmp, sizeof(tmp)); uint64_t b = parse_u64(tmp);
        sbp_op_result_t r = sbp_log_offset_add(&f8, a, b);
        json_str_field(cur, obj_end, "word", tmp, sizeof(tmp)); assert(r.word == parse_u64(tmp));
        json_str_field(cur, obj_end, "scaleFactor", tmp, sizeof(tmp)); assert(r.scale_factor == parse_u64(tmp));
        checks += 2;
    });

    FOR_SECTION("unit_ops_sbp8", {
        char op[16];
        json_str_field(cur, obj_end, "op", op, sizeof(op));
        json_str_field(cur, obj_end, "a", tmp, sizeof(tmp)); uint64_t a = parse_u64(tmp);
        json_str_field(cur, obj_end, "b", tmp, sizeof(tmp)); uint64_t b = parse_u64(tmp);
        sbp_op_result_t r = strcmp(op, "mul") == 0 ? sbp_unit_mul(&f8, a, b) : sbp_unit_recip(&f8, a);
        json_str_field(cur, obj_end, "word", tmp, sizeof(tmp)); assert(r.word == parse_u64(tmp));
        json_str_field(cur, obj_end, "scaleFactor", tmp, sizeof(tmp)); assert(r.scale_factor == parse_u64(tmp));
        checks += 2;
    });

    FOR_SECTION("cx32", {
        json_str_field(cur, obj_end, "w", tmp, sizeof(tmp)); uint64_t w = parse_u64(tmp);
        json_str_field(cur, obj_end, "recip", tmp, sizeof(tmp)); assert(sbp_cx_recip(16, 16, w) == parse_u64(tmp));
        json_str_field(cur, obj_end, "conj", tmp, sizeof(tmp));  assert(sbp_cx_conj(16, 16, w) == parse_u64(tmp));
        json_str_field(cur, obj_end, "rad", tmp, sizeof(tmp));   assert(sbp_cx_rad(16, 16, w) == parse_u64(tmp));
        json_str_field(cur, obj_end, "neg", tmp, sizeof(tmp));   assert(sbp_cx_neg(16, 16, w) == parse_u64(tmp));
        json_str_field(cur, obj_end, "imag", tmp, sizeof(tmp));  assert(sbp_cx_imag(16, 16, w) == parse_u64(tmp));
        json_str_field(cur, obj_end, "rot90", tmp, sizeof(tmp)); assert(sbp_cx_rot90(16, 16, w) == parse_u64(tmp));
        checks += 6;
    });

    FOR_SECTION("polar32", {
        json_str_field(cur, obj_end, "w1", tmp, sizeof(tmp)); uint64_t w1 = parse_u64(tmp);
        json_str_field(cur, obj_end, "w2", tmp, sizeof(tmp)); uint64_t w2 = parse_u64(tmp);
        json_str_field(cur, obj_end, "mul", tmp, sizeof(tmp)); assert(sbp_polar_mul(16, 16, w1, w2) == parse_u64(tmp));
        json_str_field(cur, obj_end, "div", tmp, sizeof(tmp)); assert(sbp_polar_div(16, 16, w1, w2) == parse_u64(tmp));
        json_str_field(cur, obj_end, "add", tmp, sizeof(tmp)); assert(sbp_polar_add(16, 16, w1, w2) == parse_u64(tmp));
        json_str_field(cur, obj_end, "sub", tmp, sizeof(tmp)); assert(sbp_polar_sub(16, 16, w1, w2) == parse_u64(tmp));
        json_str_field(cur, obj_end, "conj1", tmp, sizeof(tmp)); assert(sbp_polar_conj(16, 16, w1) == parse_u64(tmp));
        json_str_field(cur, obj_end, "recip1", tmp, sizeof(tmp)); assert(sbp_polar_recip(16, 16, w1) == parse_u64(tmp));
        json_str_field(cur, obj_end, "identity", tmp, sizeof(tmp)); assert(sbp_polar_mul(16, 16, w1, sbp_polar_recip(16, 16, w1)) == parse_u64(tmp));
        checks += 7;
    });

    FOR_SECTION("chainSum", {
        json_str_field(cur, obj_end, "g", tmp, sizeof(tmp)); int64_t g = parse_i64(tmp);
        json_str_field(cur, obj_end, "val", tmp, sizeof(tmp)); assert(sbp_p96_chain_sum(g) == parse_i64(tmp));
        checks++;
    });

    FOR_SECTION("difSq", {
        json_str_field(cur, obj_end, "g", tmp, sizeof(tmp)); int64_t g = parse_i64(tmp);
        json_str_field(cur, obj_end, "val", tmp, sizeof(tmp)); assert(sbp_p96_dif_sq(g, 25) == parse_i64(tmp));
        checks++;
    });

    FOR_SECTION("gray", {
        json_str_field(cur, obj_end, "x", tmp, sizeof(tmp)); uint64_t x = parse_u64(tmp);
        json_str_field(cur, obj_end, "g", tmp, sizeof(tmp)); uint64_t g = parse_u64(tmp);
        assert(sbp_gray_encode(x) == g && sbp_gray_decode(g) == x);
        checks += 2;
    });

    FOR_SECTION("qleg", {
        json_str_field(cur, obj_end, "p", tmp, sizeof(tmp)); int64_t p = parse_i64(tmp);
        json_str_field(cur, obj_end, "n", tmp, sizeof(tmp)); int64_t n = parse_i64(tmp);
        json_str_field(cur, obj_end, "val", tmp, sizeof(tmp)); assert(sbp_qleg(p, n) == parse_i64(tmp));
        checks++;
    });

    FOR_SECTION("div_conv_qleg", {
        json_str_field(cur, obj_end, "p", tmp, sizeof(tmp)); int64_t p = parse_i64(tmp);
        json_str_field(cur, obj_end, "n", tmp, sizeof(tmp)); int64_t n = parse_i64(tmp);
        json_str_field(cur, obj_end, "val", tmp, sizeof(tmp)); assert(sbp_divisor_conv_qleg(p, n) == parse_i64(tmp));
        checks++;
    });

    FOR_SECTION("radical", {
        json_str_field(cur, obj_end, "n", tmp, sizeof(tmp)); int64_t n = parse_i64(tmp);
        json_str_field(cur, obj_end, "val", tmp, sizeof(tmp)); assert(sbp_radical(n) == parse_i64(tmp));
        checks++;
    });

    FOR_SECTION("eisenstein", {
        json_str_field(cur, obj_end, "a", tmp, sizeof(tmp)); int64_t a = parse_i64(tmp);
        json_str_field(cur, obj_end, "b", tmp, sizeof(tmp)); int64_t b = parse_i64(tmp);
        json_str_field(cur, obj_end, "val", tmp, sizeof(tmp)); assert(sbp_eisenstein_norm(a, b) == (sbp_i128)parse_i64(tmp));
        checks++;
    });

    const char *p96 = strstr(buf, "\"p96\"");
    assert(p96 != NULL);
    sbp_format_t f32 = sbp_make_format(SBP_32, SBP_BASE_E);
    json_str_field(p96, buf + rd, "one32", tmp, sizeof(tmp)); uint64_t one32 = parse_u64(tmp);
    json_str_field(p96, buf + rd, "two32", tmp, sizeof(tmp)); uint64_t two32 = parse_u64(tmp);
    json_str_field(p96, buf + rd, "onePlusOne", tmp, sizeof(tmp)); assert(sbp_rebase_dominant_add(&f32, one32, one32).word == parse_u64(tmp));
    json_str_field(p96, buf + rd, "twoMinusOne", tmp, sizeof(tmp)); assert(sbp_rebase_dominant_sub(&f32, two32, one32).word == parse_u64(tmp));
    assert(sbp_rebase_dominant_sub(&f32, 0xC1234567ULL, 0xC1234567ULL).word == 0ULL);
    assert(sbp_rebase_dominant_add(&f32, 0xC1234567ULL, sbp_neg(&f32, 0xC1234567ULL)).word == 0ULL);
    checks += 4;

    #undef FOR_SECTION
    free(buf);
    return checks;
}

int main(void) {
    sbp_base_t base = SBP_BASE_E;
    const uint64_t expected_one[7] = {
        0xCULL, 0x30ULL, 0xC0ULL, 0xC000ULL,
        0xC0000000ULL, 0xC00000000000ULL, 0xC000000000000000ULL
    };

    for (int i = 0; i < 7; i++) {
        sbp_format_t f = sbp_make_format((sbp_preset_t)i, base);
        assert(f.one == expected_one[i]);
        assert(sbp_neg(&f, f.zero) == f.zero);
        assert(sbp_neg(&f, f.nan) == f.nan);
        assert(sbp_neg(&f, f.one) == f.neg_one);
        assert(sbp_neg(&f, f.neg_one) == f.one);
        assert(sbp_classify(&f, f.one) == SBP_CLS_FINITE_POS);
        assert(sbp_classify(&f, f.neg_one) == SBP_CLS_FINITE_NEG);

        uint64_t a = f.one;
        uint64_t b = f.one + 1ULL;
        sbp_op_result_t prod = sbp_unit_mul(&f, a, b);
        assert(prod.word == b && !prod.rebased);
        assert(sbp_unit_div(&prod.fmt, prod.word, b).word == a);
        assert(sbp_unit_mul(&f, f.neg_one, b).word == sbp_neg(&f, b));
        assert(sbp_unit_mul(&f, f.neg_one, f.neg_one).word == f.one);

        assert(sbp_log_offset_add(&f, b, sbp_neg(&f, b)).word == f.zero);
        assert(sbp_log_offset_sub(&f, b, b).word == f.zero);
        assert(sbp_log_offset_neg(&f, sbp_log_offset_neg(&f, b)) == b);
    }

    /* Base ALPHA (< 1, ln_base < 0) sentinel regression check */
    sbp_format_t f_alpha = sbp_make_format(SBP_8, SBP_BASE_ALPHA);
    assert(sbp_from_double(&f_alpha, 1e300, f_alpha.base.ln_base) == f_alpha.pos_inf);
    assert(sbp_from_double(&f_alpha, -1e300, f_alpha.base.ln_base) == f_alpha.neg_inf);
    assert(sbp_from_double(&f_alpha, 1e-300, f_alpha.base.ln_base) == f_alpha.zero);

    /* SBP64 62-bit exactness at idx = 100 */
    sbp_format_t f64 = sbp_make_format(SBP_64, SBP_BASE_E);
    uint64_t w_base = f64.one + (100ULL << 48);
    double v0 = sbp_to_double(&f64, w_base, 1.0);
    double v1 = sbp_to_double(&f64, w_base + 1ULL, 1.0);
    assert(v0 != v1);
    assert(sbp_from_double(&f64, v1, 1.0) == w_base + 1ULL);

    /* P00E lineRemap, hetProd, hetSum, hyperbolicPair, polyhedronOk */
    int64_t k10 = 10;
    assert(sbp_line_remap(128, add10_remap, &k10, 135) == 145);
    sbp_het_pair_t hp = sbp_het_prod(128, 0, 130, 10, 135, 20);
    assert(hp.first == 137 && hp.second == 30);
    assert(sbp_het_sum(128, add10_remap, &k10, 130, 135) == 147);
    sbp_hyp_pair_t hyp = sbp_hyperbolic_pair(128, 135);
    assert(hyp.pos == 135 && hyp.mirror == 121 && hyp.sum == 128);

    /* 128-bit overflow-safe elliptic discriminant & Kuttaka */
    assert(sbp_elliptic_discriminant(2000000LL, 0LL) != 0);
    sbp_kuttaka_t kg_big = sbp_kuttaka_gcd(5000000000000000000LL, 2500000000000000000LL);
    assert(kg_big.gcd == 2500000000000000000LL);

    int64_t hs_coeffs[4] = { 1, 2, -1, 0 };
    int64_t hs_rhs[2] = { 11, 0 };
    int64_t hx[2] = { 3, 4 };
    assert(sbp_polyhedron_ok(hs_coeffs, hs_rhs, 2, 2, hx));

    int vec_checks = verify_vectors_json("sdk/vectors.json");
    printf("C11 SDK: all unit tests + %d Rocq 9.1.1 ground-truth assertions PASSED\n", vec_checks);
    return 0;
}
