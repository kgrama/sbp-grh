/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Folders with config.json, safetensors files and tokenizer.json. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>

#include "sbp_src_parts.h"
#include "sbp_util.h"

#define ID_MAX (1 << 24) /* token ids */

/* The one pattern SPLIT_QWEN2 stands for. */
static const char QWEN2_PATTERN[] =
    "(?i:'s|'t|'re|'ve|'m|'ll|'d)|[^\\r\\n\\p{L}\\p{N}]?\\p{L}+|\\p{N}| ?[^\\s\\p{L}\\p{N}]+[\\r\\n]*|"
    "\\s*[\\r\\n]+|\\s+(?!\\S)|\\s+";

/* ---- safetensors ---- */

/* Entry e of a header; data is what follows the header. */
static int st_tensor(sbp_src *s, const json *e, src_map data) {
    const json *type = json_get(e, "dtype"), *shape = json_get(e, "shape"), *off = json_get(e, "data_offsets");
    int64_t from, to, len;
    if (!type || type->kind != J_STR || !shape || shape->kind != J_ARR || !off || !off->child) return -1;
    if (!json_whole(off->child, (double)data.n, &from) || !json_whole(off->child->next, (double)data.n, &to)) return -1;
    src_tensor *t = src_add(s);
    if (!t) return -1;
    snprintf(t->name, sizeof t->name, "%s", e->key);
    /* The first dimension counts the rows, the rest make one. */
    t->rows = t->cols = t->inner = 1;
    for (const json *d = shape->child; d; d = d->next) {
        if (!json_whole(d, (double)SRC_MOST, &len) || len < 1 || len > SRC_MOST / (t->rows * t->cols)) return -1;
        if (d == shape->child && d->next) t->rows = len;
        else t->cols *= len;
        t->inner = len;
    }
    t->type = !strcmp(type->str, "F32") ? SRC_F32 : !strcmp(type->str, "F16") ? SRC_F16
            : !strcmp(type->str, "BF16") ? SRC_BF16 : SRC_OTHER;
    if (to < from || (t->type != SRC_OTHER && src_bytes(t) != to - from)) return -1;
    t->data = data.p + from;
    return 0;
}

static int open_st(sbp_src *s, const char *path) {
    src_map m = src_hold(s, path);
    uint64_t n = 0;
    if (!m.p || m.n < 8) return src_fail(path, "cannot read");
    memcpy(&n, m.p, 8);
    if (n > m.n - 8) return src_fail(path, "broken safetensors header");
    json *h = json_parse((const char *)m.p + 8, (size_t)n);
    src_map data = {m.p + 8 + n, m.n - 8 - (size_t)n};
    int bad = !h || h->kind != J_OBJ;
    for (const json *e = bad ? NULL : h->child; e && !bad; e = e->next)
        if (strcmp(e->key, "__metadata__")) bad = st_tensor(s, e, data) != 0;
    json_free(h);
    return bad ? src_fail(path, "broken safetensors header") : 0;
}

static json *read_json(const char *dir, const char *name) {
    char path[4096];
    snprintf(path, sizeof path, "%s/%s", dir, name);
    src_map m = src_map_file(path);
    json *j = m.p ? json_parse((const char *)m.p, m.n) : NULL;
    if (m.p) munmap((void *)m.p, m.n);
    return j;
}

/* Every file that weight_map names, once. */
static int open_listed(sbp_src *s, const char *dir, const json *map) {
    char path[4096];
    for (const json *e = map->child; e; e = e->next) {
        int seen = e->kind != J_STR;
        for (const json *b = map->child; b != e && !seen; b = b->next) seen = b->kind == J_STR && !strcmp(b->str, e->str);
        if (seen) continue;
        snprintf(path, sizeof path, "%s/%s", dir, e->str);
        if (open_st(s, path)) return -1;
    }
    return 0;
}

/* The files NAME.index.json lists, or NAME. */
static int open_shards(sbp_src *s, const char *dir, const char *name) {
    char path[4096], index[128];
    snprintf(index, sizeof index, "%s.index.json", name);
    snprintf(path, sizeof path, "%s/%s", dir, name);
    json *ix = read_json(dir, index);
    const json *map = json_get(ix, "weight_map");
    int bad = map ? open_listed(s, dir, map) : open_st(s, path);
    json_free(ix);
    return bad;
}

static int hf_config(sbp_src *s, const char *dir) {
    s->config = read_json(dir, "config.json");
    s->sched = read_json(dir, "scheduler_config.json");
    const json *type = json_get(s->config, "model_type");
    if (!type) type = json_get(s->config, "_class_name");
    if (!type || type->kind != J_STR) return src_fail(dir, "config.json is missing or names no model_type");
    snprintf(s->arch, sizeof s->arch, "%s", type->str);
    return 0;
}

/* ---- tokenizer.json ---- */

/* The split rule from the pre_tokenizer, or -1. */
static int split_rule(const json *pre) {
    const json *type = json_get(pre, "type");
    if (!type || type->kind != J_STR) return -1;
    if (!strcmp(type->str, "ByteLevel")) return json_num(pre, "use_regex", 1) ? SPLIT_GPT2 : -1;
    const json *list = json_get(pre, "pretokenizers"), *a = list ? list->child : NULL, *b = a ? a->next : NULL;
    const json *first = json_get(a, "type");
    if (!b || b->next || !first || first->kind != J_STR) return -1;
    if (!strcmp(first->str, "Digits") && json_num(a, "individual_digits", 0))
        return split_rule(b) == SPLIT_GPT2 ? SPLIT_DIGITS : -1;
    const json *re = json_get(json_get(a, "pattern"), "Regex");
    return re && re->kind == J_STR && !strcmp(re->str, QWEN2_PATTERN) ? SPLIT_QWEN2 : -1;
}

static int text_is(const json *j, const char *want) { return j && j->kind == J_STR && !strcmp(j->str, want); }

/* Gemma: every space becomes U+2581, which leaves the pre_tokenizer nothing to
   split, and bytes have tokens of their own. */
static int whole_text(const json *j) {
    const json *n = json_get(j, "normalizer"), *pre = json_get(j, "pre_tokenizer");
    return text_is(json_get(n, "type"), "Replace") && text_is(json_get(json_get(n, "pattern"), "String"), " ")
           && text_is(json_get(n, "content"), "\xE2\x96\x81") && text_is(json_get(pre, "type"), "Split")
           && text_is(json_get(json_get(pre, "pattern"), "String"), " ")
           && json_num(json_get(j, "model"), "byte_fallback", 0);
}

static int exists(const char *dir, const char *name) {
    char path[4096];
    struct stat st;
    snprintf(path, sizeof path, "%s/%s", dir, name);
    return !stat(path, &st);
}

static int list_len(const json *j) {
    int n = 0;
    for (const json *c = j ? j->child : NULL; c; c = c->next) n++;
    return n;
}

static char *merge_text(const json *e) {
    if (e->kind == J_STR) return sbp_copy(e->str, e->len);
    const json *a = e->kind == J_ARR ? e->child : NULL, *b = a ? a->next : NULL;
    if (!b || a->kind != J_STR || b->kind != J_STR) return sbp_copy("", 0);
    size_t n = a->len + b->len + 2;
    char *d = sbp_grab(n, 1);
    if (d) snprintf(d, n, "%s %s", a->str, b->str);
    return d;
}

/* One more than the highest id, or -1 if an id is not a whole number up to ID_MAX. */
static int64_t count_ids(const json *vocab, const json *added) {
    int64_t n = 0, id;
    for (const json *e = vocab->child; e; e = e->next) {
        if (!json_whole(e, ID_MAX, &id)) return -1;
        n = id >= n ? id + 1 : n;
    }
    for (const json *e = added ? added->child : NULL; e; e = e->next) {
        if (!json_whole(json_get(e, "id"), ID_MAX, &id)) return -1;
        n = id >= n ? id + 1 : n;
    }
    return n;
}

static int put_token(sbp_tok *t, int id, const char *text) {
    free(t->str[id]);
    t->str[id] = sbp_copy(text, strlen(text));
    return t->str[id] ? 0 : -1;
}

/* The ids have passed count_ids. */
static int fill_tokens(sbp_tok *t, const json *model, const json *added) {
    int bad = 0, i = 0;
    for (const json *e = json_get(model, "vocab")->child; e && !bad; e = e->next) bad = put_token(t, (int)e->num, e->key);
    for (const json *e = json_get(model, "merges")->child; e && !bad; e = e->next) bad = !(t->merge[i++] = merge_text(e));
    for (const json *e = added ? added->child : NULL; e && !bad; e = e->next) {
        const json *text = json_get(e, "content");
        int id = (int)json_num(e, "id", 0);
        if (!text || text->kind != J_STR) continue;
        bad = put_token(t, id, text->str);
        t->special[id] = 1;
    }
    return bad;
}

static int hf_tokenizer(sbp_src *s, const char *dir) {
    json *j = read_json(dir, "tokenizer.json");
    const json *model = json_get(j, "model"), *vocab = json_get(model, "vocab");
    const json *merges = json_get(model, "merges"), *added = json_get(j, "added_tokens");
    int rule = whole_text(j) ? SPLIT_NONE : split_rule(json_get(j, "pre_tokenizer")), bad;
    int64_t n = vocab && vocab->kind == J_OBJ ? count_ids(vocab, added) : -1;
    if (n < 0 || !merges || merges->kind != J_ARR || rule < 0)
        bad = src_fail(dir, "tokenizer.json is not BPE with plain ids and a split rule this program knows");
    else bad = sbp_tok_alloc(&s->tok, (int)n, list_len(merges)) || fill_tokens(&s->tok, model, added);
    s->tok.split = rule;
    json_free(j);
    return bad ? -1 : 0;
}

int src_open_folder(sbp_src *s, const char *path) {
    static const char *const names[] = {"model.safetensors", "diffusion_pytorch_model.safetensors"};
    char index[128];
    if (hf_config(s, path)) return -1;
    if (exists(path, "tokenizer.json") && hf_tokenizer(s, path)) return -1;
    for (int i = 0; i < 2; i++) {
        snprintf(index, sizeof index, "%s.index.json", names[i]);
        if (exists(path, names[i]) || exists(path, index)) return open_shards(s, path, names[i]);
    }
    return src_fail(path, "no model.safetensors or diffusion_pytorch_model.safetensors");
}
