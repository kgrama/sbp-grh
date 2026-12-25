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

/* Hardened zero-dependency JSON scanner resilient to key ordering, whitespace, escapes, and nesting */
static const char *json_skip_ws(const char *p, const char *end) {
    while (p < end && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
    return p;
}

static const char *json_skip_string(const char *p, const char *end) {
    if (p >= end || *p != '"') return NULL;
    p++;
    while (p < end) {
        if (*p == '\\') {
            if (p + 1 >= end) return NULL;
            p += 2;
            continue;
        }
        if (*p == '"') return p + 1;
        p++;
    }
    return NULL;
}

static const char *json_skip_composite(const char *p, const char *end, char open_ch, char close_ch) {
    if (p >= end || *p != open_ch) return NULL;
    int depth = 0;
    while (p < end) {
        if (*p == '"') {
            p = json_skip_string(p, end);
            if (!p) return NULL;
            continue;
        }
        if (*p == open_ch) depth++;
        else if (*p == close_ch && --depth == 0) return p + 1;
        p++;
    }
    return NULL;
}

static const char *json_skip_value(const char *p, const char *end) {
    p = json_skip_ws(p, end);
    if (p >= end) return NULL;
    if (*p == '"') return json_skip_string(p, end);
    if (*p == '{') return json_skip_composite(p, end, '{', '}');
    if (*p == '[') return json_skip_composite(p, end, '[', ']');
    const char *start = p;
    while (p < end && *p != ',' && *p != '}' && *p != ']' &&
           *p != ' ' && *p != '\t' && *p != '\r' && *p != '\n') {
        p++;
    }
    return p > start ? p : NULL;
}

static bool json_copy_string(const char *p, const char *end, char *out, size_t cap, const char **after) {
    if (p >= end || *p != '"' || cap == 0) return false;
    p++;
    size_t i = 0;
    while (p < end && *p != '"') {
        char ch = *p++;
        if (ch == '\\') {
            if (p >= end) return false;
            char esc = *p++;
            if (esc == 'n') ch = '\n';
            else if (esc == 'r') ch = '\r';
            else if (esc == 't') ch = '\t';
            else ch = esc;
        }
        if (i + 1 >= cap) return false;
        out[i++] = ch;
    }
    if (p >= end || *p != '"') return false;
    out[i] = '\0';
    if (after) *after = p + 1;
    return true;
}

static bool json_obj_lookup(const char *obj, const char *obj_end, const char *key,
                            const char **val_start, const char **val_end) {
    const char *p = json_skip_ws(obj, obj_end);
    if (p >= obj_end || *p != '{') return false;
    p++;
    while (p < obj_end) {
        p = json_skip_ws(p, obj_end);
        if (p >= obj_end || *p == '}') return false;
        if (*p == ',') { p++; continue; }
        char kbuf[64];
        const char *key_end = NULL;
        if (!json_copy_string(p, obj_end, kbuf, sizeof(kbuf), &key_end)) return false;
        p = json_skip_ws(key_end, obj_end);
        if (p >= obj_end || *p != ':') return false;
        p = json_skip_ws(p + 1, obj_end);
        const char *ve = json_skip_value(p, obj_end);
        if (!ve) return false;
        if (strcmp(kbuf, key) == 0) {
            *val_start = p;
            *val_end = ve;
            return true;
        }
        p = ve;
    }
    return false;
}

static bool json_str_field(const char *obj, const char *end, const char *key, char *out, size_t cap) {
    const char *vs = NULL, *ve = NULL;
    if (!json_obj_lookup(obj, end, key, &vs, &ve)) return false;
    if (*vs == '"') return json_copy_string(vs, ve, out, cap, NULL);
    size_t len = (size_t)(ve - vs);
    if (len == 0 || len >= cap) return false;
    memcpy(out, vs, len);
    out[len] = '\0';
    return true;
}

static bool json_find_section(const char *doc, const char *doc_end, const char *sec_name,
                              const char **arr_start, const char **arr_end) {
    const char *vs = NULL, *ve = NULL;
    if (!json_obj_lookup(doc, doc_end, sec_name, &vs, &ve)) return false;
    if (ve < vs + 2 || *vs != '[' || *(ve - 1) != ']') return false;
    *arr_start = vs + 1;
    *arr_end = ve - 1;
    return true;
}

static bool json_next_obj(const char **cur, const char *arr_end, const char **obj_start, const char **obj_end) {
    const char *p = json_skip_ws(*cur, arr_end);
    while (p < arr_end && *p == ',') {
        p = json_skip_ws(p + 1, arr_end);
    }
    if (p >= arr_end) return false;
    const char *oe = json_skip_composite(p, arr_end, '{', '}');
    if (!oe) return false;
    *obj_start = p;
    *obj_end = oe;
    *cur = oe;
    return true;
}

static uint64_t parse_u64(const char *s) {
    assert(s[0] >= '0' && s[0] <= '9');
    char *end = NULL;
    uint64_t v = strtoull(s, &end, 10);
    assert(end != NULL && *end == '\0');
    return v;
}

static int64_t parse_i64(const char *s) {
    assert((s[0] >= '0' && s[0] <= '9') || s[0] == '-');
    char *end = NULL;
    int64_t v = strtoll(s, &end, 10);
    assert(end != NULL && *end == '\0');
    return v;
}

static sbp_i128 parse_i128(const char *s) {
    bool neg = false;
    if (*s == '-') { neg = true; s++; }
    assert(*s >= '0' && *s <= '9');
    sbp_u128 acc = 0;
    while (*s >= '0' && *s <= '9') {
        acc = acc * 10U + (sbp_u128)(*s - '0');
        s++;
    }
    assert(*s == '\0');
    return neg ? -(sbp_i128)acc : (sbp_i128)acc;
}

static uint64_t json_req_u64(const char *obj, const char *end, const char *key) {
    char tmp[64];
    assert(json_str_field(obj, end, key, tmp, sizeof(tmp)));
    return parse_u64(tmp);
}

static int64_t json_req_i64(const char *obj, const char *end, const char *key) {
    char tmp[64];
    assert(json_str_field(obj, end, key, tmp, sizeof(tmp)));
    return parse_i64(tmp);
}

static sbp_i128 json_req_i128(const char *obj, const char *end, const char *key) {
    char tmp[64];
    assert(json_str_field(obj, end, key, tmp, sizeof(tmp)));
    return parse_i128(tmp);
}

static void json_req_str(const char *obj, const char *end, const char *key, char *out, size_t cap) {
    assert(json_str_field(obj, end, key, out, cap));
}

static void test_json_parser_hardening(void) {
    const char *doc =
        "{\n"
        "  \"noise\": { \"presets\": [ { \"name\": \"BAD\" } ], \"text\": \"[ { \\\"fake\\\": 1 } ]\" },\n"
        "  \"items\" : [\r\n"
        "    {\r\n"
        "      \"b\" : 42 ,\r\n"
        "      \"meta\" : { \"a\": 999, \"tags\": [\"[}\", \"\\\"a\\\"\"] },\r\n"
        "      \"label\" : \"add \\\"M\\\" {here}\",\r\n"
        "      \"a\"\t:\n\t\"7\"\r\n"
        "    }\r\n"
        "  ]\n"
        "}";
    const char *doc_end = doc + strlen(doc);
    const char *arr = NULL, *arr_end = NULL;
    assert(json_find_section(doc, doc_end, "items", &arr, &arr_end));
    const char *cur = arr, *os = NULL, *oe = NULL;
    assert(json_next_obj(&cur, arr_end, &os, &oe));
    assert(json_req_u64(os, oe, "a") == 7ULL);
    assert(json_req_u64(os, oe, "b") == 42ULL);
    char label[64];
    json_req_str(os, oe, "label", label, sizeof(label));
    assert(strcmp(label, "add \"M\" {here}") == 0);
    assert(!json_str_field(os, oe, "tags", label, sizeof(label)));
    assert(!json_next_obj(&cur, arr_end, &os, &oe));
}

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
    const char *buf_end = buf + rd;

    int checks = 0;
    char tmp[64];

    #define FOR_SECTION(sec_name, body) do { \
        const char *arr = NULL, *arr_end = NULL; \
        assert(json_find_section(buf, buf_end, sec_name, &arr, &arr_end)); \
        const char *cur = arr, *obj_start = NULL, *obj_end = NULL; \
        while (json_next_obj(&cur, arr_end, &obj_start, &obj_end)) { \
            body \
        } \
    } while (0)

    FOR_SECTION("presets", {
        json_req_str(obj_start, obj_end, "name", tmp, sizeof(tmp));
        sbp_format_t f = sbp_make_format(preset_from_name(tmp), SBP_BASE_E);
        assert(f.msb == json_req_u64(obj_start, obj_end, "msb"));
        assert(f.one == json_req_u64(obj_start, obj_end, "one"));
        assert(f.neg_one == json_req_u64(obj_start, obj_end, "negOne"));
        assert(f.largest_pos == json_req_u64(obj_start, obj_end, "largestPos"));
        assert(f.pos_inf == json_req_u64(obj_start, obj_end, "posInf"));
        assert(f.nan == json_req_u64(obj_start, obj_end, "nan"));
        checks += 6;
    });

    FOR_SECTION("line_ops", {
        sbp_i128 M = json_req_i128(obj_start, obj_end, "M");
        sbp_i128 p = json_req_i128(obj_start, obj_end, "p");
        sbp_i128 q = json_req_i128(obj_start, obj_end, "q");
        assert(sbp_line_add(M, p, q) == json_req_i128(obj_start, obj_end, "add"));
        assert(sbp_line_sub(M, p, q) == json_req_i128(obj_start, obj_end, "sub"));
        assert(sbp_line_reflect(M, p) == json_req_i128(obj_start, obj_end, "reflect"));
        uint64_t sn = json_req_u64(obj_start, obj_end, "scaleN");
        assert(sbp_line_scale(M, sn, p) == json_req_i128(obj_start, obj_end, "scale"));
        checks += 4;
    });

    FOR_SECTION("klein", {
        json_req_str(obj_start, obj_end, "preset", tmp, sizeof(tmp));
        sbp_format_t f = sbp_make_format(preset_from_name(tmp), SBP_BASE_E);
        uint64_t w = json_req_u64(obj_start, obj_end, "w");
        assert(sbp_klein_mirror(&f, w, true, false) == json_req_u64(obj_start, obj_end, "notSign"));
        assert(sbp_klein_mirror(&f, w, false, true) == json_req_u64(obj_start, obj_end, "notMult"));
        assert(sbp_klein_mirror(&f, w, true, true) == json_req_u64(obj_start, obj_end, "notMsb"));
        checks += 3;
    });

    FOR_SECTION("vadd", {
        json_req_str(obj_start, obj_end, "preset", tmp, sizeof(tmp));
        sbp_format_t f = sbp_make_format(preset_from_name(tmp), SBP_BASE_E);
        uint64_t a = json_req_u64(obj_start, obj_end, "a");
        uint64_t b = json_req_u64(obj_start, obj_end, "b");
        sbp_op_result_t r = sbp_log_offset_add(&f, a, b);
        assert(r.word == json_req_u64(obj_start, obj_end, "word"));
        assert(r.scale_factor == json_req_u64(obj_start, obj_end, "scaleFactor"));
        checks += 2;
    });

    FOR_SECTION("unit_ops", {
        char op[16];
        json_req_str(obj_start, obj_end, "preset", tmp, sizeof(tmp));
        sbp_format_t f = sbp_make_format(preset_from_name(tmp), SBP_BASE_E);
        json_req_str(obj_start, obj_end, "op", op, sizeof(op));
        uint64_t a = json_req_u64(obj_start, obj_end, "a");
        uint64_t b = json_req_u64(obj_start, obj_end, "b");
        sbp_op_result_t r = strcmp(op, "mul") == 0 ? sbp_unit_mul(&f, a, b)
                          : strcmp(op, "div") == 0 ? sbp_unit_div(&f, a, b)
                          : sbp_unit_recip(&f, a);
        assert(r.word == json_req_u64(obj_start, obj_end, "word"));
        assert(r.scale_factor == json_req_u64(obj_start, obj_end, "scaleFactor"));
        checks += 2;
    });

    FOR_SECTION("cx", {
        uint8_t wr = (uint8_t)json_req_u64(obj_start, obj_end, "wr");
        uint8_t wt = (uint8_t)json_req_u64(obj_start, obj_end, "wt");
        uint64_t w = json_req_u64(obj_start, obj_end, "w");
        assert(sbp_cx_recip(wr, wt, w) == json_req_u64(obj_start, obj_end, "recip"));
        assert(sbp_cx_conj(wr, wt, w) == json_req_u64(obj_start, obj_end, "conj"));
        assert(sbp_cx_rad(wr, wt, w) == json_req_u64(obj_start, obj_end, "rad"));
        assert(sbp_cx_neg(wr, wt, w) == json_req_u64(obj_start, obj_end, "neg"));
        assert(sbp_cx_imag(wr, wt, w) == json_req_u64(obj_start, obj_end, "imag"));
        assert(sbp_cx_rot90(wr, wt, w) == json_req_u64(obj_start, obj_end, "rot90"));
        checks += 6;
    });

    FOR_SECTION("polar", {
        uint8_t wr = (uint8_t)json_req_u64(obj_start, obj_end, "wr");
        uint8_t wt = (uint8_t)json_req_u64(obj_start, obj_end, "wt");
        uint64_t w1 = json_req_u64(obj_start, obj_end, "w1");
        uint64_t w2 = json_req_u64(obj_start, obj_end, "w2");
        assert(sbp_polar_mul(wr, wt, w1, w2) == json_req_u64(obj_start, obj_end, "mul"));
        assert(sbp_polar_div(wr, wt, w1, w2) == json_req_u64(obj_start, obj_end, "div"));
        assert(sbp_polar_add(wr, wt, w1, w2) == json_req_u64(obj_start, obj_end, "add"));
        assert(sbp_polar_sub(wr, wt, w1, w2) == json_req_u64(obj_start, obj_end, "sub"));
        assert(sbp_polar_conj(wr, wt, w1) == json_req_u64(obj_start, obj_end, "conj1"));
        assert(sbp_polar_recip(wr, wt, w1) == json_req_u64(obj_start, obj_end, "recip1"));
        assert(sbp_polar_mul(wr, wt, w1, sbp_polar_recip(wr, wt, w1)) == json_req_u64(obj_start, obj_end, "identity"));
        checks += 7;
    });

    FOR_SECTION("gray", {
        uint64_t x = json_req_u64(obj_start, obj_end, "x");
        uint64_t g = json_req_u64(obj_start, obj_end, "g");
        assert(sbp_gray_encode(x) == g && sbp_gray_decode(g) == x);
        checks += 2;
    });

    FOR_SECTION("qleg", {
        int64_t p = json_req_i64(obj_start, obj_end, "p");
        int64_t n = json_req_i64(obj_start, obj_end, "n");
        assert(sbp_qleg(p, n) == json_req_i64(obj_start, obj_end, "val"));
        checks++;
    });

    FOR_SECTION("div_conv_qleg", {
        int64_t p = json_req_i64(obj_start, obj_end, "p");
        int64_t n = json_req_i64(obj_start, obj_end, "n");
        assert(sbp_divisor_conv_qleg(p, n) == json_req_i64(obj_start, obj_end, "val"));
        checks++;
    });

    FOR_SECTION("radical", {
        int64_t n = json_req_i64(obj_start, obj_end, "n");
        assert(sbp_radical(n) == json_req_i64(obj_start, obj_end, "val"));
        checks++;
    });

    FOR_SECTION("eisenstein", {
        int64_t a = json_req_i64(obj_start, obj_end, "a");
        int64_t b = json_req_i64(obj_start, obj_end, "b");
        assert(sbp_eisenstein_norm(a, b) == json_req_i128(obj_start, obj_end, "val"));
        checks++;
    });

    #undef FOR_SECTION
    free(buf);
    return checks;
}

static void test_pure_sbp_n01_n33_lines(void) {
    /* Multi-base independence: pure SBP-word identities identical across bases e, 2, phi, plastic */
    sbp_base_t bases[4] = { SBP_BASE_E, SBP_BASE_2, SBP_BASE_PHI, SBP_BASE_PLASTIC };
    for (int bi = 0; bi < 4; bi++) {
        sbp_format_t f8 = sbp_make_format(SBP_8, bases[bi]);
        sbp_format_t f16 = sbp_make_format(SBP_16, bases[bi]);
        sbp_word_t z8 = sbp_w_zero(&f8), o8 = sbp_w_one(&f8);
        sbp_word_t z16 = sbp_w_zero(&f16), o16 = sbp_w_one(&f16), no16 = sbp_w_neg_one(&f16);

        /* N01: Klein-4 mirrors, disp2, chamber2, quarter_shift, signed_word */
        sbp_word_t c8 = sbp_w_make(&f8, 0xC3ULL);
        assert(sbp_n01_not_sign(c8).bits == 0x3CULL);
        assert(sbp_n01_not_mult(c8).bits == 0xBCULL);
        assert(sbp_n01_not_msb(c8).bits == 0x43ULL);
        assert(sbp_n01_not_sign(sbp_n01_not_mult(c8)).bits == sbp_n01_not_msb(c8).bits);
        assert(sbp_n01_chamber2(c8) == 3u);
        assert(sbp_n01_quarter_shift(c8).bits == 0x03ULL);
        assert(sbp_n01_disp2(sbp_w_from_steps(&f16, 5)).bits == sbp_w_from_steps(&f16, 10).bits);
        sbp_word_t sw = sbp_n01_signed_word(sbp_w_make(&f8, 0x80ULL));
        assert(sbp_n01_of_signed_word(sw).bits == 0x80ULL);

        /* N02 / N03 / N04 / N05 / N06 */
        assert(sbp_n02_is_disk(sbp_w_make(&f8, f8.one - 4ULL)));
        assert(sbp_n02_is_exterior(sbp_w_make(&f8, f8.one + 4ULL)));
        assert(sbp_n02_rad_recip(sbp_w_make(&f8, f8.one + 4ULL)).bits == f8.one - 4ULL);
        assert(sbp_n02_scalar_to_rho(sbp_w_make(&f8, 0xC0ULL)).bits == 0x80ULL);
        assert(sbp_n03_phase_rot90(sbp_w_make(&f8, 0x10ULL)).bits == 0x50ULL);
        assert(sbp_n03_phase_disp2(sbp_w_make(&f8, 0xFFULL)).bits == 0xFFULL);
        sbp_word_t g35 = sbp_w_make(&f8, sbp_gray_encode(0x35ULL));
        assert(sbp_n04_gray_not_sign(g35).bits == sbp_gray_encode(0xCAULL));
        sbp_word_t gx = sbp_n04_gray_circle_step_xor(sbp_w_make(&f8, 0xFFULL));
        assert(gx.bits != 0ULL && (gx.bits & (gx.bits - 1ULL)) == 0ULL);
        assert(sbp_n05_lerp(o16, o16, o16, o16).bits == o16.bits);
        assert(sbp_n05_mobius_u_to_r(o16).num.bits == z16.bits);
        sbp_word_t b1 = sbp_w_make(&f8, f8.one + 5ULL), b2 = sbp_w_make(&f8, f8.one + 3ULL);
        sbp_word_t bc = sbp_n06_rebase_compose(b1, b2);
        assert(bc.bits == f8.one + 8ULL && sbp_n06_rebase_ratio(bc, b2).bits == b1.bits);

        /* N07 / N08 */
        assert(sbp_n07_cx_spiral_step(4, 4, 0xFFULL) == 0ULL);
        assert(sbp_n07_cx_gray_recip(4, 4, 0x12ULL) == 0x92ULL);
        assert(sbp_n07_cx_is_disk(4, 4, 0x30ULL) && sbp_n07_cx_is_exterior(4, 4, 0x80ULL));
        assert(sbp_n07_cx_is_sentinel(4, 4, 0x05ULL));
        for (uint8_t s = 0; s < 4; s++) {
            assert(sbp_n08_sent_project(sbp_n08_sent_embed(&f8, s)) == (int8_t)s);
        }
        assert(sbp_n08_sent_project(o8) == -1);
        assert(sbp_n08_sent_add(1, 2) == 3 && sbp_n08_sent_mul(1, 1) == 2 && sbp_n08_sent_recip(0) == 2);

        /* N09 / N09a / N09b */
        sbp_word_t w8p = sbp_w_make(&f8, f8.one + 8ULL);
        assert(sbp_n09_radial_decay(w8p, sbp_w_from_steps(&f8, 1), sbp_w_from_steps(&f8, 2)).bits == f8.one - 4ULL);
        assert(sbp_n09_radial_decay(w8p, sbp_w_from_steps(&f8, 1), sbp_w_from_steps(&f8, 1)).bits == f8.one - 8ULL);
        assert(sbp_n09_radial_decay(w8p, z8, sbp_w_from_steps(&f8, 3)).bits == f8.one);
        assert(sbp_n09_radial_decay(w8p, sbp_w_from_steps(&f8, -3), sbp_w_from_steps(&f8, 3)).bits == w8p.bits);
        assert(sbp_n09_radial_decay(z8, sbp_w_from_steps(&f8, 1), sbp_w_from_steps(&f8, 1)).bits == f8.nan);
        assert(sbp_w_cmp(sbp_n09a_spf(sbp_w_from_steps(&f16, 91)), sbp_w_from_steps(&f16, 7)) == 0);
        assert(sbp_n09a_is_prime(sbp_w_from_steps(&f16, 97)) && !sbp_n09a_is_prime(sbp_w_from_steps(&f16, 91)));
        sbp_word_t ps[3] = { sbp_w_from_steps(&f16, 2), sbp_w_from_steps(&f16, 3), sbp_w_from_steps(&f16, 5) };
        assert(sbp_n09a_sieve_coprime(ps, 3, sbp_w_from_steps(&f16, 49)));
        assert(!sbp_n09a_sieve_coprime(ps, 3, sbp_w_from_steps(&f16, 35)));
        sbp_word_t rsw[2] = { sbp_w_make(&f8, 0xC3ULL), sbp_w_make(&f8, 0xC5ULL) };
        assert(sbp_n09b_sbp_riemann_sum(&f8, rsw, 2).bits == 0xC4ULL);

        /* N10 / N11 / N12 */
        sbp_vec2_t po = sbp_n10_phase_osc_polar(&f16, sbp_w_from_steps(&f16, 8),
            sbp_w_from_steps(&f16, 1), sbp_w_from_steps(&f16, 2),
            sbp_w_from_steps(&f16, 1), sbp_w_from_steps(&f16, 4));
        assert(po.v1.bits == f16.one - 4ULL && sbp_w_cmp(po.v2, sbp_w_from_steps(&f16, -2)) == 0);
        assert(sbp_n11_gauss_kernel(sbp_w_from_steps(&f16, 1), sbp_w_from_steps(&f16, 2), z16).bits == f16.one);
        assert(sbp_n11_gauss_kernel(sbp_w_from_steps(&f16, 1), z16, sbp_w_from_steps(&f16, 1)).bits == f16.nan);
        assert(sbp_n11_gauss_time_mirror(o16, no16).num.bits == no16.bits);
        assert(sbp_n12_qleg_neg_one(sbp_w_from_steps(&f16, 5)).bits == o16.bits);
        assert(sbp_n12_qleg_neg_one(sbp_w_from_steps(&f16, 7)).bits == no16.bits);
        assert(sbp_w_cmp(sbp_n12_binom(sbp_w_from_steps(&f16, 10), sbp_w_from_steps(&f16, 3)),
                         sbp_w_from_steps(&f16, 120)) == 0);

        /* N13 / N13a-N13f */
        assert(sbp_w_cmp(sbp_n13_sdiv(sbp_w_from_steps(&f16, -5), sbp_w_from_steps(&f16, 3)),
                         sbp_w_from_steps(&f16, -2)) == 0);
        assert(sbp_w_cmp(sbp_n13_srem(sbp_w_from_steps(&f16, -5), sbp_w_from_steps(&f16, 3)),
                         sbp_w_from_steps(&f16, 1)) == 0);
        sbp_mat2_t km = sbp_n13_kuttaka_mat(sbp_w_make(&f16, f16.one + 3ULL));
        assert(sbp_n13_mat2_det(km).bits == no16.bits);
        assert(sbp_n13_mat2_euler_poly(km, z16).bits == o16.bits);
        sbp_word_t ga[2] = { z16, o16 }, gb[2] = { o16, o16 };
        assert(sbp_n13b_gcf_eval(ga, gb, 1).den.bits == o16.bits);
        assert(sbp_n13c_ram_exp_pade(z16, o16, 1).num.bits == sbp_n13c_ram_exp_pade(z16, o16, 1).den.bits);
        sbp_triple_t ck = sbp_n13d_cubic_kuttaka_step(sbp_w_from_steps(&f16, 7),
            sbp_w_from_steps(&f16, 3), sbp_w_from_steps(&f16, 5));
        assert(sbp_w_cmp(ck.c, sbp_w_from_steps(&f16, 1)) == 0);
        assert(sbp_w_cmp(sbp_n13d_padovan(&f16, 7), sbp_w_from_steps(&f16, 5)) == 0);
        sbp_word_t dt3[3] = { sbp_w_from_steps(&f16, 7), sbp_w_from_steps(&f16, 3), sbp_w_from_steps(&f16, 5) };
        sbp_n13e_dtuple_step(dt3, 3);
        assert(sbp_w_cmp(dt3[2], sbp_w_from_steps(&f16, 1)) == 0);
        assert(sbp_w_cmp(sbp_n13f_coprime_part(sbp_w_from_steps(&f16, 3), sbp_w_from_steps(&f16, 12)),
                         sbp_w_from_steps(&f16, 4)) == 0);
        assert(sbp_w_cmp(sbp_n13f_coprime_lift(sbp_w_from_steps(&f16, 2),
                         sbp_w_from_steps(&f16, 3), sbp_w_from_steps(&f16, 12)),
                         sbp_w_from_steps(&f16, 5)) == 0);

        /* N14 / N15 / N16 / N17a / N18 / N19 / N20 */
        assert(sbp_w_cmp(sbp_n14_divisor_count(sbp_w_from_steps(&f16, 12)), sbp_w_from_steps(&f16, 6)) == 0);
        assert(sbp_w_cmp(sbp_n14_divisor_sum(sbp_w_from_steps(&f16, 12)), sbp_w_from_steps(&f16, 28)) == 0);
        assert(sbp_w_cmp(sbp_n15_chebyshev_lcm(sbp_w_from_steps(&f16, 6)), sbp_w_from_steps(&f16, 60)) == 0);
        assert(sbp_w_cmp(sbp_n15_chebyshev_theta_primorial(sbp_w_from_steps(&f16, 7)),
                         sbp_w_from_steps(&f16, 210)) == 0);
        sbp_word_t blw = sbp_w_make(&f16, f16.one + 5ULL);
        assert(sbp_n15_von_mangoldt_sbp(blw, sbp_w_from_steps(&f16, 8)).bits == blw.bits);
        assert(sbp_n15_von_mangoldt_sbp(blw, sbp_w_from_steps(&f16, 6)).bits == o16.bits);
        assert(sbp_n16_is_squarefree(sbp_w_from_steps(&f16, 30)));
        assert(!sbp_n16_is_squarefree(sbp_w_from_steps(&f16, 12)));
        assert(sbp_w_cmp(sbp_n16_rad_product(sbp_w_from_steps(&f16, 4),
                         sbp_w_from_steps(&f16, 9), sbp_w_from_steps(&f16, 6)),
                         sbp_w_from_steps(&f16, 6)) == 0);
        sbp_mat2_t hn = sbp_n17a_hecke_neighbour(sbp_w_make(&f16, f16.one + 5ULL), z16);
        assert(sbp_n13_mat2_mul(hn, sbp_n17a_lat_adj(hn)).m12.bits == z16.bits);
        assert(sbp_n18_geom_sum(3, o16, z16).bits == o16.bits);
        assert(sbp_n18_quad_eval_hom(o16, z16, no16, o16, o16).bits == z16.bits);
        assert(sbp_w_cmp(sbp_n19_hensel_inv_step(sbp_w_from_steps(&f16, 3),
                         sbp_w_from_steps(&f16, 2), sbp_w_from_steps(&f16, 25)),
                         sbp_w_from_steps(&f16, 17)) == 0);
        assert(sbp_w_cmp(sbp_n19_hensel_sqrt_step(sbp_w_from_steps(&f16, 2),
                         sbp_w_from_steps(&f16, 3), sbp_w_from_steps(&f16, 6),
                         sbp_w_from_steps(&f16, 49)), sbp_w_from_steps(&f16, 10)) == 0);
        assert(sbp_w_cmp(sbp_n20_coboundary(sbp_w_from_steps(&f16, 7),
                         sbp_w_from_steps(&f16, 3), sbp_w_from_steps(&f16, 2)),
                         sbp_w_from_steps(&f16, 4)) == 0);
        assert(sbp_w_cmp(sbp_n20a_cup_1_1(sbp_w_from_steps(&f16, 7),
                         sbp_w_from_steps(&f16, 3), sbp_w_from_steps(&f16, 2),
                         sbp_w_from_steps(&f16, 5)), sbp_w_from_steps(&f16, 2)) == 0);
        assert(sbp_w_is_zero(sbp_n20a_norm_sum(sbp_w_from_steps(&f16, 7), sbp_w_from_steps(&f16, 2), 3)));

        /* N21 / N21a / N22 / N23 / N24 / N25 / N26 */
        assert(sbp_w_cmp(sbp_n21_sigma_pow(2, sbp_w_from_steps(&f16, 6)), sbp_w_from_steps(&f16, 50)) == 0);
        assert(sbp_w_cmp(sbp_n21_uhp_cusp_steps(sbp_w_from_steps(&f16, 7), sbp_w_from_steps(&f16, 3)),
                         sbp_w_from_steps(&f16, 2)) == 0);
        sbp_eis_t ew = { z16, o16 };
        assert(sbp_n21a_eis_is_unit(ew) && sbp_n21a_eis_mul(ew, ew).a.bits == no16.bits);
        sbp_eis_parity_t ep = sbp_n21a_eis_parity_inv(sbp_w_from_steps(&f16, 5), sbp_w_from_steps(&f16, -3));
        sbp_vec2_t ef = sbp_n21a_eis_parity_fwd(ep);
        assert(sbp_w_cmp(ef.v1, sbp_w_from_steps(&f16, 5)) == 0 && sbp_w_cmp(ef.v2, sbp_w_from_steps(&f16, -3)) == 0);
        assert(sbp_n22_walsh_char(sbp_w_make(&f8, 3), sbp_w_make(&f8, 5)).bits == f8.neg_one);
        assert(sbp_n22_hadamard_sequency(sbp_w_make(&f8, 2), sbp_w_make(&f8, 1)).bits == f8.neg_one);
        sbp_word_t fin_w[2] = { sbp_w_make(&f8, f8.one + 2ULL), sbp_w_make(&f8, f8.one + 5ULL) };
        assert(sbp_n23_idele_norm(sbp_w_make(&f8, f8.one + 7ULL), fin_w, 2).bits == o8.bits);
        assert(sbp_n23_idele_inv(sbp_w_make(&f8, f8.one + 4ULL)).bits == f8.one - 4ULL);
        assert(sbp_n24_idele_even(sbp_w_make(&f8, f8.one + 7ULL)).bits == z8.bits);
        sbp_word_t cs[2] = { o16, o16 };
        assert(sbp_n24_spec_quad_sum(&f16, cs, 2).bits == sbp_w_add(o16, o16).bits);
        assert(sbp_n25_ray_norm2(o16, z16).bits == o16.bits);
        assert(sbp_n26_chi5_polar(8, sbp_w_from_steps(&f16, 2)).theta == 64ULL);
        assert(sbp_n26_chi5_polar(8, sbp_w_from_steps(&f16, 5)).is_zero);
        sbp_vec2_t ps5 = sbp_n26_chi5_partial_sum(sbp_w_from_steps(&f16, 5));
        assert(sbp_w_is_zero(ps5.v1) && sbp_w_is_zero(ps5.v2));

        /* N27 / N28 / N29 / N30 / N31 / N32 / N33 */
        sbp_word_t xs[2] = { sbp_w_make(&f16, f16.one + 3ULL), sbp_w_make(&f16, f16.one + 9ULL) };
        assert(sbp_n27_disc_diff(xs, 2, 0).bits == sbp_w_sub(xs[1], xs[0]).bits);
        assert(sbp_n27_cayley_u(o16, o16).num.bits == z16.bits);
        assert(sbp_n28_sinh_offset(o8).bits == z8.bits);
        assert(sbp_n28_pell_norm(sbp_w_make(&f16, f16.one + 2ULL), o16, z16).bits == o16.bits);
        assert(sbp_n28_lambert_tanh_cf(z16, o16, 2).num.bits == z16.bits);
        assert(sbp_n28b_ram_ln_ratio(o16, o16, 2).num.bits == z16.bits);
        assert(sbp_n29_pythag_triple(o16, z16).c.bits == o16.bits);
        assert(sbp_w_cmp(sbp_n29_curve_genus(sbp_w_from_steps(&f16, 4)), sbp_w_from_steps(&f16, 3)) == 0);
        assert(sbp_n30_ec_on_curve(no16, z16, z16, z16));
        sbp_ec_pt_t ep1 = { false, sbp_w_from_steps(&f16, 5), sbp_w_from_steps(&f16, 1) };
        sbp_ec_pt_t ep2 = { false, sbp_w_from_steps(&f16, 6), sbp_w_from_steps(&f16, 3) };
        sbp_ec_pt_t ep3 = sbp_n30_ec_add_mod(sbp_w_from_steps(&f16, 17), sbp_w_from_steps(&f16, 2), ep1, ep2);
        assert(!ep3.inf && sbp_w_cmp(ep3.x, sbp_w_from_steps(&f16, 10)) == 0 && sbp_w_cmp(ep3.y, sbp_w_from_steps(&f16, 6)) == 0);
        assert(sbp_n30_agm_geo(sbp_w_make(&f16, f16.one + 4ULL), sbp_w_make(&f16, f16.one + 12ULL)).bits == f16.one + 8ULL);
        assert(sbp_n30_agm_geo(z16, o16).bits == f16.nan);
        sbp_mat2_t sm = { sbp_w_from_steps(&f16, 1), sbp_w_from_steps(&f16, 2), z16, sbp_w_from_steps(&f16, 5) };
        assert(sbp_n31_mat2_rank_mod(sbp_w_from_steps(&f16, 5), sm) == 1u);
        assert(sbp_w_cmp(sbp_n31_mat2_fp_image_size(sbp_w_from_steps(&f16, 5), sm), sbp_w_from_steps(&f16, 5)) == 0);
        assert(sbp_n32_dual_reading_step(sbp_w_make(&f8, 0x85ULL), sbp_w_make(&f8, 0x8AULL)).bits == 0x8AULL);
        assert(sbp_n32_geo_reading_step(sbp_w_make(&f8, f8.one + 3ULL), sbp_w_make(&f8, f8.one + 8ULL)).bits == f8.one + 8ULL);
        assert(!sbp_n32_dff_switch_step(z16, o16, z16, z16, o16, o16, z16, o16).is_nonlinear);
        assert(sbp_n32_dff_switch_step(o16, o16, z16, z16, o16, o16, z16, o16).is_nonlinear);
        sbp_metric2_t gm = { sbp_w_make(&f16, f16.one + 2ULL), sbp_w_make(&f16, f16.one + 1ULL), sbp_w_make(&f16, f16.one + 3ULL) };
        assert(sbp_n33_m2_pos_def(gm));
        sbp_mat2_t swap_m = { z16, o16, o16, z16 };
        assert(sbp_n33_m2_pullback(swap_m, gm).g11.bits == gm.g22.bits);
        assert(sbp_n33_einstein_4d_trace(z16, o16).bits == sbp_w_scale_nat(o16, 4ULL).bits);
    }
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
        assert(sbp_unit_mul_sat(&f, a, b) == b);
        assert(sbp_unit_div_sat(&f, b, b) == f.one);
        assert(sbp_unit_recip_sat(&f, f.one) == f.one);

        assert(sbp_log_offset_add(&f, b, sbp_neg(&f, b)).word == f.zero);
        assert(sbp_log_offset_sub(&f, b, b).word == f.zero);
        assert(sbp_log_offset_add_sat(&f, b, sbp_neg(&f, b)) == f.zero);
        assert(sbp_log_offset_sub_sat(&f, b, b) == f.zero);
        assert(sbp_log_offset_neg(&f, sbp_log_offset_neg(&f, b)) == b);
    }

    /* Base normalization (zero-den -> SBP_BASE_E) & scale_base naming (<name>^<k>) */
    sbp_base_t bad_b = sbp_normalize_base(SBP_MAKE_BASE("bad", 5LL, 0LL, 9.0));
    assert(strcmp(bad_b.name, "e") == 0 && bad_b.scale_num == 1 && bad_b.scale_den == 1 && bad_b.ln_base == 1.0);
    sbp_base_t e2 = sbp_scale_base(SBP_BASE_E, 2ULL);
    sbp_base_t two8 = sbp_scale_base(SBP_BASE_2, 8ULL);
    sbp_base_t e23 = sbp_scale_base(e2, 3ULL);
    assert(strcmp(e2.name, "e^2") == 0 && strcmp(two8.name, "2^8") == 0 && strcmp(e23.name, "e^2^3") == 0);
    assert(strcmp(sbp_scale_base(SBP_BASE_E, 1ULL).name, "e") == 0);
    assert(sbp_scale_base(SBP_BASE_E, 2ULL).name == e2.name);

    /* Base ALPHA (< 1, ln_base < 0) sentinel regression check */
    sbp_format_t f_alpha = sbp_make_format(SBP_8, SBP_BASE_ALPHA);
    assert(sbp_from_double(&f_alpha, 1e300, f_alpha.base.ln_base) == f_alpha.pos_inf);
    assert(sbp_from_double(&f_alpha, -1e300, f_alpha.base.ln_base) == f_alpha.neg_inf);
    assert(sbp_from_double(&f_alpha, 1e-300, f_alpha.base.ln_base) == f_alpha.zero);

    /* SBP64 uniform step (0-ULP exact, pure integer) + 1-LSB IEEE roundtrip at idx = 100 */
    sbp_format_t f64 = sbp_make_format(SBP_64, SBP_BASE_E);
    assert(sbp_unit_div(&f64, f64.smallest_pos + 1ULL, f64.smallest_pos).word == f64.one + 1ULL);
    assert(sbp_unit_div(&f64, f64.one + 1ULL, f64.one).word == f64.one + 1ULL);
    assert(sbp_unit_div(&f64, f64.largest_pos, f64.largest_pos - 1ULL).word == f64.one + 1ULL);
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

    test_pure_sbp_n01_n33_lines();
    test_json_parser_hardening();
    int vec_checks = verify_vectors_json("sdk/vectors.json");
    printf("C11 SDK: all unit tests + %d Rocq 9.1.1 ground-truth assertions PASSED\n", vec_checks);
    return 0;
}
