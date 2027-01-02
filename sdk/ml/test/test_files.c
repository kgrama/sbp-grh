/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* JSON, safetensors folders, GGUF files, tokenizers, model top-level files
   and .sbp files: what is right is read, and what is broken is refused. The
   argument is a folder for the files made here. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#include "../sbp_json.h"
#include "../sbp_src.h"
#include "../sbp_util.h"
#include "test_make.h"

static const char *dir;

/* ---- JSON ---- */

/* The parser must not read past the text, so it gets a copy of exact size. */
static json *parse(const char *text) {
    size_t n = strlen(text);
    char *exact = malloc(n ? n : 1);
    memcpy(exact, text, n);
    json *j = json_parse(exact, n);
    free(exact);
    return j;
}

static int refused(const char *text) {
    json *j = parse(text);
    json_free(j);
    return !j;
}

static void test_json(void) {
    static const char *const bad[] = {"", "{", "[1,", "{\"a\"}", "{\"a\":}", "\"a", "\"a\\", "nul", "1x", "[1] 2", "{\"s\":\"a\\u\"d83d\\ude00\"}",
                                      "\"\\u12\"", "\"\\u12zz\"", "[1 2]", "--1", "{1:2}"};
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++)
        if (!EXPECT(refused(bad[i]))) printf("  the text was %s\n", bad[i]);
    char deep[201];
    memset(deep, '[', 200);
    deep[200] = 0;
    EXPECT(refused(deep));
    json *j = parse(" {\"a\": [1, -2.5e1, true, null], \"b\": \"x\\n\\u00e9\\ud83d\\ude00\\ud800\", \"c\": {}} ");
    if (!EXPECT(j != NULL)) return;
    int64_t v;
    EXPECT(json_whole(json_get(j, "a")->child, 10, &v) && v == 1);
    EXPECT(!json_whole(json_get(j, "a")->child->next, 10, &v));
    EXPECT(!json_whole(json_get(j, "a")->child, 0, &v));
    EXPECT(json_get(j, "a")->child->next->num == -25);
    EXPECT(!strcmp(json_get(j, "b")->str, "x\n\xC3\xA9\xF0\x9F\x98\x80\xEF\xBF\xBD"));
    EXPECT(json_get(j, "c")->kind == J_OBJ && !json_get(j, "d"));
    EXPECT(json_num(j, "d", 7) == 7);
    json_free(j);
}

/* ---- safetensors ---- */

/* Puts header and data in one file. */
static void write_st(const char *path, const char *header, size_t data) {
    blob o = {.n = 0};
    blob_str(&o, header);
    for (size_t i = 0; i < data / 4; i++) blob_put(&o, &(float){(float)i - 1.5f}, 4);
    test_write(path, o.b, o.n);
}

static void folder(const char *config, const char *tokenizer, const char *header) {
    char path[4200];
    snprintf(path, sizeof path, "%s/hf", dir);
    mkdir(path, 0777);
    snprintf(path, sizeof path, "%s/hf/config.json", dir);
    test_write(path, config, strlen(config));
    snprintf(path, sizeof path, "%s/hf/tokenizer.json", dir);
    remove(path);
    if (tokenizer) test_write(path, tokenizer, strlen(tokenizer));
    snprintf(path, sizeof path, "%s/hf/model.safetensors", dir);
    write_st(path, header, 24);
}

static int opens(const char *name) {
    sbp_src s;
    int bad = sbp_src_open(&s, test_path(dir, name));
    if (!bad) sbp_src_close(&s);
    return !bad;
}

#define TENSOR(shape, from, to) "{\"w\":{\"dtype\":\"F32\",\"shape\":" shape ",\"data_offsets\":[" from "," to "]}}"
#define CONFIG "{\"model_type\":\"t\",\"kind\":[\"x\",\"y\"],\"n\":{\"k\":[4,5]}}"
#define TOKENS(id, merges) "{\"pre_tokenizer\":{\"type\":\"ByteLevel\"},\"model\":{\"vocab\":{\"a\":0,\"b\":1,\"ab\":" id "},\"merges\":" merges "},\"added_tokens\":[{\"id\":3,\"content\":\"<s>\"}]}"

static void test_safetensors(void) {
    static const char *const bad[] = {"[]", "[{\"dtype\":\"F32\"}]", "{\"w\":1}", TENSOR("[2,3]", "0", "20"), TENSOR("[2,3]", "0", "28"), TENSOR("[2,3]", "24", "0"),
        TENSOR("[2,-3]", "0", "24"), TENSOR("[2,1.5]", "0", "12"), TENSOR("[1e30,1e30]", "0", "24"), TENSOR("[4294967296,4294967296]", "0", "0"),
        TENSOR("[0]", "0", "0"), TENSOR("7", "0", "24"), TENSOR("[2,3]", "-1", "23"), TENSOR("[2,3]", "0.5", "24.5")};
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) {
        folder(CONFIG, NULL, bad[i]);
        if (!EXPECT(!opens("hf"))) printf("  the header was %s\n", bad[i]);
    }
    sbp_src s;
    folder(CONFIG, TOKENS("2", "[\"a b\"]"), TENSOR("[2,3]", "0", "24"));
    if (!EXPECT(!sbp_src_open(&s, test_path(dir, "hf")))) return;
    const src_tensor *t = sbp_src_get(&s, "w");
    sbp_pos row[3];
    EXPECT(t && t->rows == 2 && t->cols == 3 && !sbp_src_row(t, 1, row));
    for (int i = 0; i < 3; i++) EXPECT(fabs(sbp_to_double(row[i]) - (1.5 + i)) < 1e-3);
    double v = 0;
    EXPECT(sbp_src_key(&s, "n.k.1", &v) && v == 5 && !sbp_src_key(&s, "n.k.2", &v));
    EXPECT(s.tok.n == 4 && s.tok.special[3] && sbp_tok_id(&s.tok, "ab") == 2);
    sbp_src_close(&s);
    static const char *const ids[] = {TOKENS("2147483647", "[]"), TOKENS("-1", "[]"), TOKENS("2.5", "[]"), TOKENS("\"x\"", "[]"), TOKENS("1e300", "[]"), TOKENS("2", "{}")};
    for (size_t i = 0; i < sizeof ids / sizeof *ids; i++) {
        folder(CONFIG, ids[i], TENSOR("[2,3]", "0", "24"));
        if (!EXPECT(!opens("hf"))) printf("  the tokenizer was %s\n", ids[i]);
    }
    folder(CONFIG, TOKENS("2", "[1,[\"a\"],[\"a\",\"b\"]]"), TENSOR("[2,3]", "0", "24"));
    EXPECT(opens("hf"));
}

#define EXPERT(name, shape, from, to) "\"" name "\":{\"dtype\":\"F32\",\"shape\":" shape ",\"data_offsets\":[" from "," to "]}"

/* The experts' matrices, one tensor each or all in one. */
static void test_expert_stack(void) {
    static const char *const good[] = {"{" EXPERT("e.0.w", "[1,3]", "0", "12") "," EXPERT("e.1.w", "[1,3]", "12", "24") "}", "{" EXPERT("e.*.w", "[2,1,3]", "0", "24") "}"};
    sbp_src s;
    src_stack t;
    sbp_top none = {0};
    sbp_pos row[3];
    for (int i = 0; i < 2; i++) {
        folder(CONFIG, NULL, good[i]);
        if (!EXPECT(!sbp_src_open(&s, test_path(dir, "hf")))) continue;
        EXPECT(!sbp_src_experts(&s, "e.*.w", &t) && t.n == 2 - i && t.all == 2 && t.part->rows == 1 + i && t.part->cols == 3);
        EXPECT(!sbp_src_row(&t.part[t.n - 1], i, row) && fabs(sbp_to_double(row[2]) - 3.5) < 2e-3);
        free(t.part);
        EXPECT(!sbp_src_experts(&s, "f.*.w", &t) && !t.n && !t.part);
        EXPECT(sbp_src_has(&s, &none, "e.*.w") == 1 && sbp_src_has(&s, &none, "f.*.w") == 0);
        EXPECT(sbp_src_has(&s, &none, "kind.1=y") == 1 && !sbp_src_has(&s, &none, "kind.0=y") && !sbp_src_has(&s, &none, "n=y"));
        sbp_src_close(&s);
    }
    folder(CONFIG, NULL, "{" EXPERT("e.0.w", "[1,3]", "0", "12") "," EXPERT("e.1.w", "[3,1]", "12", "24") "}");
    if (!EXPECT(!sbp_src_open(&s, test_path(dir, "hf")))) return;
    EXPECT(sbp_src_experts(&s, "e.*.w", &t) && !t.part);
    sbp_src_close(&s);
}

/* More files than the 64 that were once the limit. */
static void test_shards(void) {
    blob ix = {.n = 0};
    char path[4200], text[256];
    snprintf(path, sizeof path, "%s/many", dir);
    mkdir(path, 0777);
    snprintf(path, sizeof path, "%s/many/config.json", dir);
    test_write(path, CONFIG, strlen(CONFIG));
    blob_put(&ix, "{\"weight_map\":{", 15);
    for (int i = 0; i < 70; i++) {
        snprintf(path, sizeof path, "%s/many/%d.st", dir, i);
        snprintf(text, sizeof text, "{\"w%d\":{\"dtype\":\"F32\",\"shape\":[2,3],\"data_offsets\":[0,24]}}", i);
        write_st(path, text, 24);
        int n = snprintf(text, sizeof text, "%s\"w%d\":\"%d.st\"", i ? "," : "", i, i);
        blob_put(&ix, text, (size_t)n);
    }
    blob_put(&ix, "}}", 2);
    snprintf(path, sizeof path, "%s/many/model.safetensors.index.json", dir);
    test_write(path, ix.b, ix.n);
    sbp_src s;
    if (!EXPECT(!sbp_src_open(&s, test_path(dir, "many")))) return;
    EXPECT(s.nmap == 70 && s.n == 70 && sbp_src_get(&s, "w69"));
    sbp_src_close(&s);
}

/* ---- GGUF ---- */

/* What is put in the one tensor and the tokenizer of a small GGUF file. */
typedef struct { uint64_t dim[2], offset, align; int types, tokens; } gguf;

static void key(blob *o, const char *name, uint32_t type) { blob_str(o, name); blob_int(o, type, 4); }

static blob make_gguf(gguf g) {
    blob o = {.n = 0};
    blob_put(&o, "GGUF", 4);
    blob_int(&o, 3, 4); blob_int(&o, 1, 8); blob_int(&o, 7, 8);
    key(&o, "general.architecture", 8); blob_str(&o, "t");
    key(&o, "general.alignment", 4); blob_int(&o, g.align, 4);
    key(&o, "t.size", 4); blob_int(&o, 77, 4);
    key(&o, "tokenizer.ggml.pre", 8); blob_str(&o, "gpt-2");
    key(&o, "tokenizer.ggml.tokens", 9); blob_int(&o, 8, 4); blob_int(&o, (uint64_t)g.tokens, 8);
    for (int i = 0; i < g.tokens; i++) blob_str(&o, (const char *[]){"a", "b", "ab"}[i % 3]);
    key(&o, "tokenizer.ggml.merges", 9); blob_int(&o, 8, 4); blob_int(&o, 1, 8); blob_str(&o, "a b");
    key(&o, "tokenizer.ggml.token_type", 9); blob_int(&o, 5, 4); blob_int(&o, (uint64_t)g.types, 8);
    for (int i = 0; i < g.types; i++) blob_int(&o, 1, 4);
    blob_str(&o, "w"); blob_int(&o, 2, 4);
    blob_int(&o, g.dim[0], 8); blob_int(&o, g.dim[1], 8);
    blob_int(&o, 0, 4); blob_int(&o, g.offset, 8);
    while (o.n % 32) blob_int(&o, 0, 1);
    for (int i = 0; i < 6; i++) blob_put(&o, &(float){(float)i}, 4);
    return o;
}

static int opens_gguf(gguf g) {
    blob o = make_gguf(g);
    test_write(test_path(dir, "m.gguf"), o.b, o.n);
    return opens("m.gguf");
}

static void test_gguf(void) {
    const gguf good = {{3, 2}, 0, 32, 3, 3};
    sbp_src s;
    EXPECT(opens_gguf(good));
    if (EXPECT(!sbp_src_open(&s, test_path(dir, "m.gguf")))) {
        const src_tensor *t = sbp_src_get(&s, "w");
        sbp_pos row[3];
        double v = 0;
        EXPECT(t && t->rows == 2 && t->cols == 3 && !sbp_src_row(t, 1, row) && fabs(sbp_to_double(row[2]) - 5) < 2e-3);
        EXPECT(sbp_src_key(&s, "size", &v) && v == 77 && s.tok.n == 3);
        sbp_src_close(&s);
    }
    const gguf bad[] = {{{3, 2}, (uint64_t)-4, 32, 3, 3}, {{3, 2}, 4, 32, 3, 3}, {{3, 2}, (uint64_t)-32, 32, 3, 3}, {{1ull << 40, 1ull << 40}, 0, 32, 3, 3},
        {{(uint64_t)-1, 2}, 0, 32, 3, 3}, {{0, 2}, 0, 32, 3, 3}, {{3, 2}, 0, 0, 3, 3}, {{3, 2}, 0, 33, 3, 3}, {{3, 2}, 0, 32, 1, 3}, {{3, 2}, 0, 32, 4, 3}};
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++)
        if (!EXPECT(!opens_gguf(bad[i]))) printf("  broken file %zu was read\n", i);
    /* Every shorter file is refused, and no damaged byte leads outside it. */
    blob o = make_gguf(good);
    for (size_t n = 0; n < o.n; n++) {
        test_write(test_path(dir, "m.gguf"), o.b, n);
        if (!EXPECT(!opens("m.gguf"))) printf("  the first %zu bytes were read\n", n);
    }
    for (size_t i = 0; i < o.n; i++) {
        blob d = o;
        d.b[i] ^= (uint8_t)(1 << (int)test_random(0, 8));
        d.b[(size_t)test_random(0, (double)o.n)] = 0xFF;
        test_write(test_path(dir, "m.gguf"), d.b, d.n);
        opens("m.gguf");
    }
}

/* ---- tokenizer ---- */

static int ids_are(const sbp_tok *t, const char *text, const char *want) {
    int32_t id[64];
    char got[512] = "";
    sbp_ids ids = {id, 0, 64};
    if (sbp_tok_encode(t, text, &ids)) return 0;
    for (int i = 0; i < ids.n; i++) snprintf(got + strlen(got), sizeof got - strlen(got), "%s%d", i ? " " : "", id[i]);
    if (strcmp(got, want)) printf("  %s gave %s, not %s\n", text, got, want);
    return !strcmp(got, want);
}

static void test_tokens(void) {
    /* A space is spelled U+0120, a newline U+010A. */
    static const char *const str[] = {"a", "b", "c", "\xC4\xA0", "ab", "abc", "\xC4\xA0" "ab", "1", "2", "12", "\xC4\x8A", "<s>", "<s>x", "bc"};
    static const char *const merge[] = {"a b", "\xC4\xA0 ab", "ab c", "1 2", "b c"};
    const int n = sizeof str / sizeof *str, m = sizeof merge / sizeof *merge;
    sbp_tok t;
    if (!EXPECT(!sbp_tok_alloc(&t, n + 1, m + 1))) return; /* one gap in each list */
    for (int i = 0; i < n; i++) t.str[i] = sbp_copy(str[i], strlen(str[i]));
    for (int i = 0; i < m; i++) t.merge[i] = sbp_copy(merge[i], strlen(merge[i]));
    t.special[11] = t.special[12] = 1;
    EXPECT(!sbp_tok_index(&t));
    t.split = SPLIT_GPT2;
    EXPECT(ids_are(&t, "abc", "5"));
    EXPECT(ids_are(&t, "ab ab", "4 6"));
    EXPECT(ids_are(&t, "bc", "13"));
    EXPECT(ids_are(&t, "12", "9"));
    EXPECT(ids_are(&t, "a<s>b<s>x", "0 11 1 12"));
    EXPECT(ids_are(&t, "a\n\nb", "0 10 10 1"));
    EXPECT(ids_are(&t, "", ""));
    t.split = SPLIT_DIGITS;
    EXPECT(ids_are(&t, "a12", "0 7 8"));
    t.split = SPLIT_QWEN2;
    EXPECT(ids_are(&t, "ab 12", "4 3 7 8"));
    EXPECT(ids_are(&t, "\xF0\x9F", "") && ids_are(&t, "\xFF\xC4", ""));
    int32_t two[2];
    sbp_ids few = {two, 0, 2};
    EXPECT(!sbp_tok_encode(&t, "a b a b", &few) && few.n == 2);
    char out[SBP_TOKEN_BYTES];
    EXPECT(sbp_tok_decode(&t, 6, out) == 3 && !memcmp(out, " ab", 3));
    EXPECT(sbp_tok_decode(&t, 11, out) == 3 && !memcmp(out, "<s>", 3));
    EXPECT(!sbp_tok_decode(&t, -1, out) && !sbp_tok_decode(&t, 99, out));
    sbp_tok_free(&t);
}

/* Characters as they are, without a split. */
static void test_tokens_whole(void) {
    static const char *const str[] = {"<unk>", "a", "b", "\xE2\x96\x81", "\xE2\x96\x81" "a", "ab", "\xC3\xA9", "<0xE2>", "<0x82>", "<0xAC>", "<0x0A>", "<s>", "a\xE2\x96\x81" "a"};
    static const char *const merge[] = {"\xE2\x96\x81 a", "a \xE2\x96\x81" "a", "a b"};
    sbp_tok t;
    if (!EXPECT(!sbp_tok_alloc(&t, 13, 3))) return;
    for (int i = 0; i < 13; i++) t.str[i] = sbp_copy(str[i], strlen(str[i]));
    for (int i = 0; i < 3; i++) t.merge[i] = sbp_copy(merge[i], strlen(merge[i]));
    t.special[11] = 1;
    t.split = SPLIT_NONE;
    EXPECT(!sbp_tok_index(&t));
    EXPECT(ids_are(&t, "a a", "12") && ids_are(&t, " ab", "4 2") && ids_are(&t, "ab b", "5 3 2"));
    EXPECT(ids_are(&t, "\xC3\xA9\xE2\x82\xAC\n", "6 7 8 9 10") && ids_are(&t, "a<s> a", "1 11 4") && ids_are(&t, "", ""));
    char out[SBP_TOKEN_BYTES];
    EXPECT(sbp_tok_decode(&t, 12, out) == 3 && !memcmp(out, "a a", 3));
    EXPECT(sbp_tok_decode(&t, 7, out) == 1 && out[0] == '\xE2' && sbp_tok_decode(&t, 11, out) == 3 && !memcmp(out, "<s>", 3));
    sbp_tok_free(&t);
}

/* ---- model top-level files ---- */

#define HEAD "family image\narch t\n"

static int parses(const char *text) {
    sbp_model m;
    int bad = test_model(&m, text);
    sbp_model_free(&m);
    return !bad;
}

static void test_top(void) {
    sbp_model m;
    const char *good = HEAD "size a = nokey | 2 * (3 + 1) - 1 # seven\nblock two x n\n{x}{n} = up2 {x}\nend\n"
                            "program\nx = image {a} {a+1} 3\nrepeat i 2\ntwo x {i*2}\nend\noutput\ny = up2 x2\nend\n";
    EXPECT(!test_model(&m, good));
    EXPECT(sbp_top_eval(&m.top, "1/sqrt(a+9)*2") == 0.5 && isnan(sbp_top_eval(&m.top, "sqrt(4")) && isnan(sbp_top_eval(&m.top, "sqrt(0-1)")));
    EXPECT(sbp_top_eval(&m.top, "a") == 7 && isnan(sbp_top_eval(&m.top, "b")) && isnan(sbp_top_eval(&m.top, "1 +")));
    EXPECT(m.top.nop == 4 && m.top.tail == 3);
    EXPECT(m.top.nop == 4 && !strcmp(m.top.op[0].arg[2], "8") && !strcmp(m.top.op[2].out, "x2"));
    sbp_model_free(&m);
    static const char *const bad[] = {"", HEAD, HEAD "program\n", HEAD "program\nend\n", HEAD "what\n", HEAD "program\nx up2\nend\n",
        HEAD "program\nx = image {q} 1 1\nend\n", HEAD "program\nx = image {1/2} 1 1\nend\n", HEAD "program\nx = image {1/0} 1 1\nend\n",
        HEAD "block b\nb\nend\nprogram\nb\nend\n", HEAD "block b x\ny = up2 {x}\nend\nprogram\nb\nend\n", HEAD "size a = nokey\nprogram\nx = up2 x\nend\n",
        HEAD "program\nrepeat i 99999\nend\nend\n", HEAD "program\nrepeat i 9999\nrepeat j 9999\nx = up2 x\nend\nend\nend\n",
        HEAD "program\n1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0\nend\n"};
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++)
        if (!EXPECT(!parses(bad[i]))) printf("  the text was %s\n", bad[i]);
}

/* The lines of an if, by the weights the model has: those that start with a y. */
static void test_top_if(void) {
    sbp_model m;
    EXPECT(!test_model(&m, HEAD "program\nrepeat i 2\nif n{i}|y{i}\na = up2 x\nif n\nb = up2 x\nelse\nc = up2 x\nend\nelse\nd = up2 x\nend\nend\n"
                                "if n\ne = up2 x\nend\nif n\nif y\nf = up2 x\nelse\ng = up2 x\nend\nelse\nh = up2 x\nend\nend\n"));
    const char *const out[] = {"a", "c", "a", "c", "h"};
    EXPECT(m.top.nop == 5);
    for (int i = 0; i < m.top.nop && i < 5; i++) EXPECT(!strcmp(m.top.op[i].out, out[i]));
    EXPECT(m.top.nfound == 8 && !strcmp(m.top.found[0].name, "has n0") && !m.top.found[0].val && m.top.found[1].val == 1);
    sbp_model_free(&m);
    static const char *const bad[] = {HEAD "program\nif y\nx = up2 x\nend\n", HEAD "program\nif\nx = up2 x\nend\nend\n", HEAD "program\nif ?\nx = up2 x\nend\nend\n",
        HEAD "program\nif y y\nx = up2 x\nend\nend\n", HEAD "program\nx = up2 x\nelse\nend\n", HEAD "program\nif n\nx = up2 x\nend\nend\n"};
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++)
        if (!EXPECT(!parses(bad[i]))) printf("  the text was %s\n", bad[i]);
}

/* Words and expressions that are far too long. */
static void test_top_long(void) {
    static char text[300000];
    char word[701];
    memset(word, 'w', 700);
    word[700] = 0;
    snprintf(text, sizeof text, HEAD "block b v\n{v}{v} = up2 {v}\nend\nprogram\nb %s\nend\n", word);
    EXPECT(!parses(text));
    int n = snprintf(text, sizeof text, HEAD "size a = ");
    memset(text + n, '(', 200000);
    snprintf(text + n + 200000, 100, "1\nprogram\nx = up2 x\nend\n");
    EXPECT(!parses(text));
    memset(text + n, '-', 200000);
    EXPECT(!parses(text));
}

/* ---- .sbp files ---- */

#define PROGRAM HEAD "program\nx = image 1 1 128\ny = linear x a b\nend\n"

static void test_sbp(void) {
    sbp_model m, back;
    double a[9 * 128], b[9];
    EXPECT(!test_model(&m, PROGRAM));
    test_weight(&m, (sbp_weight){"a", 4, 9, 128, {0}, NULL, 0}, a);
    test_weight(&m, (sbp_weight){"b", 16, 1, 9, {0}, NULL, 0}, b);
    char path[4200];
    snprintf(path, sizeof path, "%s/m.sbp", dir);
    EXPECT(!sbp_model_save(&m, path));
    sbp_model_free(&m);
    if (!EXPECT(!sbp_model_load(&back, path))) return;
    EXPECT(sbp_model_weight(&back, "a", 1)->m.blk == 64);
    sbp_pos row[128];
    for (int r = 0; r < 9; r++) {
        sbp_mat_get_row(&sbp_model_weight(&back, "a", 1)->m, r, row);
        int same = sbp_to_double(sbp_model_weight(&back, "b", 1)->w[r]) == b[r];
        for (int i = 0; i < 128; i++) same &= sbp_to_double(row[i]) == a[r * 128 + i];
        EXPECT(same);
    }
    sbp_model_free(&back);
    char *bytes = sbp_top_read(path);
    struct stat st;
    stat(path, &st);
    for (size_t n = 0; n < (size_t)st.st_size; n += 7) {
        test_write(path, bytes, n);
        if (!EXPECT(sbp_model_load(&back, path))) sbp_model_free(&back);
    }
    for (int i = 0; i < 1500; i++) {
        size_t at = (size_t)test_random(0, (double)st.st_size);
        char was = bytes[at];
        bytes[at] = (char)test_random(0, 256);
        test_write(path, bytes, (size_t)st.st_size);
        bytes[at] = was;
        sbp_engine e;
        if (sbp_model_load(&back, path)) continue;
        if (!sbp_engine_open(&e, &back, (sbp_setup){1, SBP_SUM_WORD, 1, 0, 1, 0})) {
            const sbp_reg *in = sbp_engine_sample(&e);
            sbp_pos *x = sbp_grab((size_t)sbp_rows(in) * in->c, sizeof *x);
            e.image = x;
            sbp_engine_run(&e, 1);
            free(x);
            sbp_engine_close(&e);
        }
        sbp_model_free(&back);
    }
    free(bytes);
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: %s <folder>\n", argv[0]); return 2; }
    dir = argv[1];
    sbp_ops_init();
    if (!freopen(test_path(dir, "messages.txt"), "w", stderr)) return 2;
    test_json();
    test_safetensors();
    test_expert_stack();
    test_shards();
    test_gguf();
    test_tokens();
    test_tokens_whole();
    test_top();
    test_top_if();
    test_top_long();
    test_sbp();
    return test_done("files");
}
