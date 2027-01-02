/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* GGUF files. Every length is checked against what is left of the file. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_src_parts.h"
#include "sbp_util.h"

#define LIST_MAX (1 << 24) /* entries of a tokenizer list */

/* ntype: entries of the token_type list. align: of the tensors' data. */
typedef struct { const uint8_t *p, *end; int bad, ntype; uint64_t align; } cur;
typedef struct { const char *s; uint64_t n; } str;

static uint64_t rd(cur *c, int n) {
    uint64_t v = 0;
    if (c->end - c->p < n) { c->bad = 1; return 0; }
    memcpy(&v, c->p, (size_t)n);
    c->p += n;
    return v;
}

static str rd_str(cur *c) {
    str s = {NULL, rd(c, 8)};
    if (c->bad || s.n > (uint64_t)(c->end - c->p)) { c->bad = 1; return (str){"", 0}; }
    s.s = (const char *)c->p;
    c->p += s.n;
    return s;
}

enum { G_I8 = 1, G_I16 = 3, G_I32 = 5, G_F32 = 6, G_STR = 8, G_ARR = 9, G_I64 = 11, G_F64 = 12 };
static int scalar_size(uint32_t t) {
    static const int size[] = {1, 1, 2, 2, 4, 4, 4, 1, 0, 0, 8, 8, 8};
    return t < 13 ? size[t] : 0;
}

/* ---- keys ---- */

/* n strings into a list of the tokenizer; list is NULL to pass over them. */
static void rd_strings(cur *c, uint64_t n, char **list) {
    for (uint64_t i = 0; i < n && !c->bad; i++) {
        str v = rd_str(c);
        if (list && !(list[i] = sbp_copy(v.s, (size_t)v.n))) c->bad = 1;
    }
}

/* Room for a list of n; a second one under the same key is refused. */
static char **new_list(cur *c, uint64_t n, const void *already) {
    char **list = already || n > LIST_MAX ? NULL : sbp_grab((size_t)n + 1, sizeof *list);
    if (!list) c->bad = 1;
    return list;
}

/* n numbers of size bytes each. */
typedef struct { uint64_t n; int size; } run;

static void rd_types(cur *c, run r, sbp_tok *t) {
    uint64_t n = r.n;
    t->special = t->special || n > LIST_MAX ? t->special : sbp_grab((size_t)n + 1, 1);
    if (!t->special || c->ntype >= 0 || n > LIST_MAX) { c->bad = 1; return; }
    c->ntype = (int)n;
    for (uint64_t i = 0; i < n && !c->bad; i++) {
        uint64_t v = rd(c, r.size);
        t->special[i] = v == 3 || v == 4; /* control, user defined */
    }
}

/* One array of the tokenizer, or one to pass over. */
static void gguf_array(cur *c, sbp_tok *t, const char *key) {
    uint32_t type = (uint32_t)rd(c, 4);
    uint64_t n = rd(c, 8);
    int size = scalar_size(type);
    if (c->bad || (type != G_STR && !size) || n > (uint64_t)(c->end - c->p) / (size ? size : 1)) { c->bad = 1; return; }
    if (size && !strcmp(key, "tokenizer.ggml.token_type")) { rd_types(c, (run){n, size}, t); return; }
    if (size) { c->p += n * (uint64_t)size; return; }
    if (!strcmp(key, "tokenizer.ggml.tokens")) {
        char **list = new_list(c, n, t->str);
        if (!list) return;
        t->str = list;
        t->n = (int32_t)n;
        rd_strings(c, n, list);
    } else if (!strcmp(key, "tokenizer.ggml.merges")) {
        char **list = new_list(c, n, t->merge);
        if (!list) return;
        t->merge = list;
        t->nmerge = (int32_t)n;
        rd_strings(c, n, list);
    } else rd_strings(c, n, NULL);
}

static double number_of(uint32_t type, uint64_t raw) {
    float f;
    double d;
    memcpy(&f, &raw, 4);
    memcpy(&d, &raw, 8);
    switch (type) {
    case G_I8: return (int8_t)raw;
    case G_I16: return (int16_t)raw;
    case G_I32: return (int32_t)raw;
    case G_F32: return f;
    case G_I64: return (double)(int64_t)raw;
    case G_F64: return d;
    default: return (double)raw;
    }
}

static void gguf_string(sbp_src *s, const char *key, str v) {
    static const struct { const char *pre; sbp_split split; } rule[] = {
        {"qwen2", SPLIT_QWEN2}, {"smollm", SPLIT_DIGITS}, {"gpt-2", SPLIT_GPT2}, {"mpt", SPLIT_GPT2}, {"olmo", SPLIT_GPT2}};
    if (!strcmp(key, "general.architecture")) snprintf(s->arch, sizeof s->arch, "%.*s", (int)(v.n < 63 ? v.n : 63), v.s);
    if (strcmp(key, "tokenizer.ggml.pre")) return;
    for (size_t i = 0; i < sizeof rule / sizeof *rule; i++)
        if (strlen(rule[i].pre) == v.n && !memcmp(rule[i].pre, v.s, v.n)) s->tok.split = rule[i].split;
}

static void gguf_number(cur *c, sbp_src *s, const char *key) {
    uint32_t type = (uint32_t)rd(c, 4);
    if (type == G_ARR) { gguf_array(c, &s->tok, key); return; }
    if (type == G_STR) { gguf_string(s, key, rd_str(c)); return; }
    if (!scalar_size(type)) { c->bad = 1; return; }
    uint64_t v = rd(c, scalar_size(type));
    if (!strcmp(key, "general.alignment")) c->align = v;
    top_num *t = sbp_more(s->key, s->nkey, sizeof *t);
    if (t) s->key = t;
    char *name = t ? sbp_copy(key, strlen(key)) : NULL;
    if (!name) { c->bad = 1; return; }
    t[s->nkey++] = (top_num){name, number_of(type, v)};
}

static void gguf_keys(cur *c, sbp_src *s, uint64_t n) {
    s->tok.split = -1;
    for (uint64_t i = 0; i < n && !c->bad; i++) {
        char key[128];
        str k = rd_str(c);
        snprintf(key, sizeof key, "%.*s", (int)(k.n < 127 ? k.n : 127), k.s);
        gguf_number(c, s, key);
    }
    if (!c->align || c->align > 1 << 20 || c->align & (c->align - 1)) c->bad = 1;
}

/* ---- tensors ---- */

/* Name, sizes and type of one tensor; returns where its data starts. */
static uint64_t gguf_tensor(cur *c, src_tensor *t) {
    str k = rd_str(c);
    snprintf(t->name, sizeof t->name, "%.*s", (int)(k.n < 95 ? k.n : 95), k.s);
    uint32_t nd = (uint32_t)rd(c, 4);
    if (nd > 8) c->bad = 1;
    /* Written innermost first: the last one counts the rows. */
    t->rows = t->cols = t->inner = 1;
    for (uint32_t d = 0; d < nd && !c->bad; d++) {
        uint64_t len = rd(c, 8);
        if (len < 1 || len > (uint64_t)(SRC_MOST / (t->rows * t->cols))) c->bad = 1;
        else if (d && d == nd - 1) t->rows = (int64_t)len;
        else t->cols *= (int64_t)len;
        if (!d) t->inner = (int64_t)len;
    }
    uint32_t type = (uint32_t)rd(c, 4);
    t->type = type == 0 ? SRC_F32 : type == 1 ? SRC_F16 : type == 30 ? SRC_BF16 : SRC_OTHER;
    return rd(c, 8);
}

/* Points each tensor at its data, which starts at the next aligned byte. */
static void gguf_data(cur *c, sbp_src *s, const uint64_t *offset) {
    src_map m = s->map[0];
    size_t start = ((size_t)(c->p - m.p) + c->align - 1) / c->align * c->align;
    size_t room = start < m.n ? m.n - start : 0;
    for (int i = 0; i < s->n && !c->bad; i++) {
        src_tensor *t = &s->tensor[i];
        uint64_t size = t->type == SRC_OTHER ? 0 : (uint64_t)src_bytes(t);
        if (offset[i] > room || size > room - offset[i]) c->bad = 1;
        else t->data = m.p + start + offset[i];
    }
}

int src_open_gguf(sbp_src *s, const char *path) {
    src_map m = src_hold(s, path);
    if (!m.p || m.n < 24 || memcmp(m.p, "GGUF", 4))
        return src_fail(path, "not GGUF; for safetensors give the folder that holds config.json");
    cur c = {m.p + 4, m.p + m.n, 0, -1, 32};
    uint32_t version = (uint32_t)rd(&c, 4);
    uint64_t nt = rd(&c, 8), nk = rd(&c, 8);
    if (version < 2 || version > 3) return src_fail(path, "GGUF version is not 2 or 3");
    gguf_keys(&c, s, nk);
    if (c.bad || nt > 1 << 20) return src_fail(path, "broken GGUF header");
    if (c.ntype >= 0 && c.ntype != s->tok.n) return src_fail(path, "the lists of tokens and token types differ in length");
    uint64_t *offset = sbp_grab((size_t)nt, sizeof *offset);
    for (uint64_t i = 0; i < nt && offset && !c.bad; i++) {
        src_tensor *t = src_add(s);
        if (t) offset[i] = gguf_tensor(&c, t);
        else c.bad = 1;
    }
    if (offset) gguf_data(&c, s, offset);
    int bad = !offset || c.bad;
    free(offset);
    if (bad) return src_fail(path, "broken GGUF file");
    if (!s->tok.str || !s->tok.merge || s->tok.split < 0) sbp_tok_free(&s->tok); /* not one of ours */
    return 0;
}
