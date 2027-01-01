/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_src.h"

#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#include "sbp_json.h"

/* The one pattern SPLIT_QWEN2 stands for. */
static const char QWEN2_PATTERN[] =
    "(?i:'s|'t|'re|'ve|'m|'ll|'d)|[^\\r\\n\\p{L}\\p{N}]?\\p{L}+|\\p{N}| ?[^\\s\\p{L}\\p{N}]+[\\r\\n]*|"
    "\\s*[\\r\\n]+|\\s+(?!\\S)|\\s+";

static int fail(const char *what, const char *why) {
    fprintf(stderr, "%s: %s\n", what, why);
    return -1;
}

static src_map *map_file(sbp_src *s, const char *path) {
    struct stat st;
    int fd = open(path, O_RDONLY);
    if (fd < 0 || fstat(fd, &st) || !st.st_size || s->nmap == 64) {
        if (fd >= 0) close(fd);
        return NULL;
    }
    void *p = mmap(NULL, (size_t)st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (p == MAP_FAILED) return NULL;
    s->map[s->nmap] = (src_map){p, (size_t)st.st_size};
    return &s->map[s->nmap++];
}

static src_tensor *add_tensor(sbp_src *s) {
    src_tensor *t = realloc(s->tensor, (size_t)(s->n + 1) * sizeof *t);
    if (!t) { fprintf(stderr, "out of memory\n"); exit(1); }
    s->tensor = t;
    t[s->n] = (src_tensor){0};
    return &t[s->n++];
}

/* ---- GGUF ---- */

typedef struct { const uint8_t *p, *end; int bad; } cur;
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

static char *dup_str(str s) {
    char *d = calloc((size_t)s.n + 1, 1);
    memcpy(d, s.s, (size_t)s.n);
    return d;
}

enum { G_I8 = 1, G_I16 = 3, G_I32 = 5, G_F32 = 6, G_STR = 8, G_ARR = 9, G_I64 = 11, G_F64 = 12 };
static int scalar_size(uint32_t t) {
    static const int size[] = {1, 1, 2, 2, 4, 4, 4, 1, 0, 0, 8, 8, 8};
    return t < 13 ? size[t] : 0;
}

/* One array of the tokenizer, or one to pass over. */
static void gguf_array(cur *c, sbp_src *s, const char *key) {
    uint32_t type = (uint32_t)rd(c, 4);
    uint64_t n = rd(c, 8);
    int is_tok = !strcmp(key, "tokenizer.ggml.tokens"), is_merge = !strcmp(key, "tokenizer.ggml.merges");
    int is_type = !strcmp(key, "tokenizer.ggml.token_type");
    if (c->bad || n > (uint64_t)(c->end - c->p)) { c->bad = 1; return; }
    if (is_tok) { s->tok.n = (int32_t)n; s->tok.str = calloc(n + 1, sizeof(char *)); }
    if (is_merge) { s->tok.nmerge = (int32_t)n; s->tok.merge = calloc(n + 1, sizeof(char *)); }
    if (is_type) s->tok.special = calloc(n + 1, 1);
    if (type != G_STR && !scalar_size(type)) { c->bad = 1; return; }
    for (uint64_t i = 0; i < n && !c->bad; i++) {
        if (type == G_STR) {
            str v = rd_str(c);
            if (is_tok) s->tok.str[i] = dup_str(v);
            if (is_merge) s->tok.merge[i] = dup_str(v);
        } else {
            uint64_t v = rd(c, scalar_size(type));
            if (is_type) s->tok.special[i] = v == 3 || v == 4; /* control, user defined */
        }
    }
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
    static const char *const rule[][2] = {{"qwen2", "2"}, {"smollm", "1"}, {"gpt-2", "0"}, {"mpt", "0"}, {"olmo", "0"}};
    if (!strcmp(key, "general.architecture")) snprintf(s->arch, sizeof s->arch, "%.*s", (int)(v.n < 63 ? v.n : 63), v.s);
    if (strcmp(key, "tokenizer.ggml.pre")) return;
    for (int i = 0; i < 5; i++)
        if (strlen(rule[i][0]) == v.n && !memcmp(rule[i][0], v.s, v.n)) s->tok.split = atoi(rule[i][1]);
}

static void gguf_keys(cur *c, sbp_src *s, uint64_t n, uint64_t *align) {
    s->tok.split = -1;
    for (uint64_t i = 0; i < n && !c->bad; i++) {
        char key[128];
        str k = rd_str(c);
        snprintf(key, sizeof key, "%.*s", (int)(k.n < 127 ? k.n : 127), k.s);
        uint32_t type = (uint32_t)rd(c, 4);
        if (type == G_ARR) { gguf_array(c, s, key); continue; }
        if (type == G_STR) { gguf_string(s, key, rd_str(c)); continue; }
        if (!scalar_size(type)) { c->bad = 1; break; }
        uint64_t v = rd(c, scalar_size(type));
        if (!strcmp(key, "general.alignment") && v) *align = v;
        top_num *t = realloc(s->key, (size_t)(s->nkey + 1) * sizeof *t);
        if (!t) { c->bad = 1; break; }
        s->key = t;
        t[s->nkey++] = (top_num){strdup(key), number_of(type, v)};
    }
}

static int type_bytes(src_type t) { return t == SRC_F32 ? 4 : 2; }

static int open_gguf(sbp_src *s, const char *path, src_map *m) {
    cur c = {m->p + 4, m->p + m->n, 0};
    uint64_t align = 32;
    uint32_t version = (uint32_t)rd(&c, 4);
    uint64_t nt = rd(&c, 8), nk = rd(&c, 8);
    if (version < 2 || version > 3) return fail(path, "GGUF version is not 2 or 3");
    gguf_keys(&c, s, nk, &align);
    if (c.bad || nt > 1 << 20) return fail(path, "broken GGUF header");
    uint64_t *offset = calloc(nt + 1, sizeof *offset);
    for (uint64_t i = 0; i < nt && !c.bad; i++) {
        src_tensor *t = add_tensor(s);
        str k = rd_str(&c);
        snprintf(t->name, sizeof t->name, "%.*s", (int)(k.n < 95 ? k.n : 95), k.s);
        uint32_t nd = (uint32_t)rd(&c, 4);
        /* Written innermost first: the last one counts the rows. */
        t->rows = t->cols = 1;
        for (uint32_t d = 0; d < nd && !c.bad; d++) {
            int64_t len = (int64_t)rd(&c, 8);
            if (len < 1 || len > (int64_t)1 << 40) c.bad = 1;
            else if (d && d == nd - 1) t->rows = len;
            else t->cols *= len;
        }
        uint32_t type = (uint32_t)rd(&c, 4);
        t->type = type == 0 ? SRC_F32 : type == 1 ? SRC_F16 : type == 30 ? SRC_BF16 : SRC_OTHER;
        offset[i] = rd(&c, 8);
    }
    size_t start = ((size_t)(c.p - m->p) + align - 1) / align * align;
    for (uint64_t i = 0; i < nt && !c.bad; i++) {
        src_tensor *t = &s->tensor[i];
        uint64_t size = t->type == SRC_OTHER ? 0 : (uint64_t)(t->rows * t->cols) * type_bytes(t->type);
        if (start + offset[i] + size > m->n) c.bad = 1;
        else t->data = m->p + start + offset[i];
    }
    free(offset);
    return c.bad ? fail(path, "broken GGUF file") : 0;
}

/* ---- safetensors ---- */

static int st_tensor(sbp_src *s, const json *e, const uint8_t *data, size_t size) {
    const json *type = json_get(e, "dtype"), *shape = json_get(e, "shape");
    const json *off = json_get(e, "data_offsets");
    if (!type || type->kind != J_STR || !shape || !off || !off->child || !off->child->next) return -1;
    src_tensor *t = add_tensor(s);
    snprintf(t->name, sizeof t->name, "%s", e->key);
    /* The first dimension counts the rows, the rest make one. */
    const json *a = shape->child;
    t->rows = a && a->next ? (int64_t)a->num : 1;
    t->cols = 1;
    for (const json *d = a && a->next ? a->next : a; d; d = d->next) t->cols *= (int64_t)d->num;
    if (t->rows < 1 || t->cols < 1) return -1;
    t->type = !strcmp(type->str, "F32") ? SRC_F32 : !strcmp(type->str, "F16") ? SRC_F16
            : !strcmp(type->str, "BF16") ? SRC_BF16 : SRC_OTHER;
    double from = off->child->num, to = off->child->next->num;
    if (from < 0 || to < from || to > (double)size) return -1;
    if (t->type != SRC_OTHER && (double)(t->rows * t->cols) * type_bytes(t->type) != to - from) return -1;
    t->data = data + (size_t)from;
    return 0;
}

static int open_st(sbp_src *s, const char *path) {
    src_map *m = map_file(s, path);
    uint64_t n = 0;
    if (!m || m->n < 8) return fail(path, "cannot read");
    memcpy(&n, m->p, 8);
    if (n > m->n - 8) return fail(path, "broken safetensors header");
    json *h = json_parse((const char *)m->p + 8, (size_t)n);
    int bad = !h;
    for (const json *e = h ? h->child : NULL; e && !bad; e = e->next)
        if (strcmp(e->key, "__metadata__")) bad = st_tensor(s, e, m->p + 8 + n, m->n - 8 - (size_t)n) != 0;
    json_free(h);
    return bad ? fail(path, "broken safetensors header") : 0;
}

static json *read_json(sbp_src *s, const char *dir, const char *name) {
    char path[4096];
    snprintf(path, sizeof path, "%s/%s", dir, name);
    src_map *m = map_file(s, path);
    return m ? json_parse((const char *)m->p, m->n) : NULL;
}

/* Every file NAME.index.json lists, or NAME. */
static int open_shards(sbp_src *s, const char *dir, const char *name) {
    char path[4096], index[128];
    snprintf(index, sizeof index, "%s.index.json", name);
    json *ix = read_json(s, dir, index);
    const json *w = json_get(ix, "weight_map");
    if (!w) {
        json_free(ix);
        snprintf(path, sizeof path, "%s/%s", dir, name);
        return open_st(s, path);
    }
    int bad = 0;
    for (const json *e = w->child; e && !bad; e = e->next) {
        int seen = e->kind != J_STR;
        for (const json *b = w->child; b != e && !seen; b = b->next) seen = b->kind == J_STR && !strcmp(b->str, e->str);
        if (seen) continue;
        snprintf(path, sizeof path, "%s/%s", dir, e->str);
        bad = open_st(s, path);
    }
    json_free(ix);
    return bad;
}

static int hf_config(sbp_src *s, const char *dir) {
    s->config = read_json(s, dir, "config.json");
    s->sched = read_json(s, dir, "scheduler_config.json");
    const json *type = json_get(s->config, "model_type");
    if (!type) type = json_get(s->config, "_class_name");
    if (!type || type->kind != J_STR) return fail(dir, "config.json is missing or names no model_type");
    snprintf(s->arch, sizeof s->arch, "%s", type->str);
    return 0;
}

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
    if (e->kind == J_STR) return strdup(e->str);
    const json *a = e->child, *b = a ? a->next : NULL;
    if (!b || a->kind != J_STR || b->kind != J_STR) return calloc(1, 1);
    char *d = malloc(a->len + b->len + 2);
    sprintf(d, "%s %s", a->str, b->str);
    return d;
}

static int hf_tokenizer(sbp_src *s, const char *dir) {
    json *j = read_json(s, dir, "tokenizer.json");
    const json *model = json_get(j, "model"), *vocab = json_get(model, "vocab");
    const json *merges = json_get(model, "merges"), *added = json_get(j, "added_tokens");
    int rule = split_rule(json_get(j, "pre_tokenizer"));
    if (!vocab || !merges || rule < 0) {
        if (j) fprintf(stderr, "%s: tokenizer.json is not BPE with a split rule this program knows\n", dir);
        json_free(j);
        return -1;
    }
    int n = 0, i = 0;
    for (const json *e = vocab->child; e; e = e->next) n = e->num >= n ? (int)e->num + 1 : n;
    for (const json *e = added ? added->child : NULL; e; e = e->next)
        n = json_num(e, "id", 0) >= n ? (int)json_num(e, "id", 0) + 1 : n;
    sbp_tok_alloc(&s->tok, n, list_len(merges));
    for (const json *e = vocab->child; e; e = e->next)
        if (e->num >= 0) s->tok.str[(int)e->num] = strdup(e->key);
    for (const json *e = merges->child; e; e = e->next) s->tok.merge[i++] = merge_text(e);
    for (const json *e = added ? added->child : NULL; e; e = e->next) {
        const json *text = json_get(e, "content");
        int id = (int)json_num(e, "id", -1);
        if (!text || text->kind != J_STR || id < 0) continue;
        free(s->tok.str[id]);
        s->tok.str[id] = strdup(text->str);
        s->tok.special[id] = 1;
    }
    s->tok.split = rule;
    json_free(j);
    return 0;
}

/* ---- either ---- */

static int open_folder(sbp_src *s, const char *path) {
    static const char *const names[] = {"model.safetensors", "diffusion_pytorch_model.safetensors"};
    char index[128];
    if (hf_config(s, path)) return -1;
    if (exists(path, "tokenizer.json") && hf_tokenizer(s, path)) return -1;
    for (int i = 0; i < 2; i++) {
        snprintf(index, sizeof index, "%s.index.json", names[i]);
        if (exists(path, names[i]) || exists(path, index)) return open_shards(s, path, names[i]);
    }
    return fail(path, "no model.safetensors or diffusion_pytorch_model.safetensors");
}

int sbp_src_open(sbp_src *s, const char *path) {
    struct stat st;
    *s = (sbp_src){0};
    if (stat(path, &st)) { perror(path); return -1; }
    if (S_ISDIR(st.st_mode)) {
        if (open_folder(s, path)) return -1;
    } else {
        src_map *m = map_file(s, path);
        if (!m || m->n < 24 || memcmp(m->p, "GGUF", 4))
            return fail(path, "not GGUF; for safetensors give the folder that holds config.json");
        if (open_gguf(s, path, m)) return -1;
        if (!s->tok.str || !s->tok.merge || s->tok.split < 0) s->tok.n = 0; /* not one of ours */
    }
    if (!s->tok.n) return 0;
    if (!s->tok.special) s->tok.special = calloc((size_t)s->tok.n + 1, 1);
    sbp_tok_index(&s->tok);
    return 0;
}

/* A dotted path into a JSON value: members by name, list items by number. */
static const json *walk(const json *j, const char *path) {
    while (j && *path) {
        char part[128];
        size_t n = strcspn(path, ".");
        snprintf(part, sizeof part, "%.*s", (int)(n < 127 ? n : 127), path);
        if (j->kind == J_ARR) {
            const json *c = j->child;
            for (int i = atoi(part); c && i > 0; i--) c = c->next;
            j = c;
        } else j = json_get(j, part);
        path += n + (path[n] == '.');
    }
    return j;
}

int sbp_src_key(void *src, const char *key, double *val) {
    const sbp_src *s = src;
    const json *j = walk(s->config, key);
    if (!j || j->kind != J_NUM) j = walk(s->sched, key);
    if (j && j->kind == J_NUM) { *val = j->num; return 1; }
    size_t n = strlen(s->arch);
    for (int i = 0; i < s->nkey; i++) {
        const char *k = s->key[i].name;
        if (!strcmp(k, key) || (!strncmp(k, s->arch, n) && k[n] == '.' && !strcmp(k + n + 1, key))) {
            *val = s->key[i].val;
            return 1;
        }
    }
    return 0;
}

/* If name starts with from, whose {} stands for a number, the name with that
   part replaced by to. */
static int replace(const char *name, const char *from, const char *to, char *out, size_t cap) {
    char num[16] = "";
    const char *p = name;
    for (; *from; from++) {
        if (from[0] != '{' || from[1] != '}') {
            if (*p++ != *from) return 0;
            continue;
        }
        size_t n = strspn(p, "0123456789");
        if (!n || n > 15) return 0;
        snprintf(num, sizeof num, "%.*s", (int)n, p);
        p += n;
        from++;
    }
    const char *hole = strstr(to, "{}");
    int before = hole ? (int)(hole - to) : (int)strlen(to);
    return snprintf(out, cap, "%.*s%s%s%s", before, to, hole ? num : "", hole ? hole + 2 : "", p) < (int)cap;
}

int sbp_src_rename(sbp_src *s, const sbp_top *top) {
    if (s->config) return 0;
    for (int i = 0; i < s->n; i++) {
        src_tensor *t = &s->tensor[i];
        for (int k = 0; k < top->nalias; k++) {
            const top_alias *a = &top->alias[k];
            char name[sizeof t->name];
            if (!replace(t->name, a->from, a->to, name, sizeof name)) continue;
            strcpy(t->name, name);
            double pair = a->pair ? sbp_top_eval(top, a->pair) : 0;
            if (a->pair && !(pair >= 2 && t->rows % (int64_t)pair == 0)) return fail(a->from, "bad head size");
            t->pair = (int)pair;
            break;
        }
    }
    return 0;
}

void sbp_src_close(sbp_src *s) {
    for (int i = 0; i < s->nmap; i++) munmap(s->map[i].p, s->map[i].n);
    for (int i = 0; i < s->nkey; i++) free(s->key[i].name);
    free(s->key);
    free(s->tensor);
    json_free(s->config);
    json_free(s->sched);
    sbp_tok_free(&s->tok);
}

const src_tensor *sbp_src_get(const sbp_src *s, const char *name) {
    for (int i = 0; i < s->n; i++)
        if (!strcmp(s->tensor[i].name, name)) return &s->tensor[i];
    return NULL;
}

/* Sign, mantissa and exponent of an IEEE number with e exponent bits and
   m mantissa bits; the value is mant * 2^expo. */
static int split_float(uint32_t v, int e, int m, sbp_pos *out) {
    uint32_t mant = v & ((1u << m) - 1), expo = v >> m & ((1u << e) - 1);
    int side = !(v >> (e + m) & 1), bias = (1 << (e - 1)) - 1;
    if (expo == (1u << e) - 1) return -1;
    if (expo) mant |= 1u << m;
    *out = sbp_from_word(sx_of_bin(side, mant, (int)(expo ? expo : 1) - bias - m));
    return 0;
}

int sbp_src_row(const src_tensor *t, int64_t r, sbp_pos *out) {
    int size = type_bytes(t->type), bad = 0;
    if (t->pair) { /* row i + s * half of a head is stored as 2 i + s */
        int64_t in = r % t->pair, half = t->pair / 2;
        r = r - in + 2 * (in % half) + in / half;
    }
    const uint8_t *p = t->data + (size_t)(r * t->cols) * (size_t)size;
    for (int64_t i = 0; i < t->cols; i++, p += size) {
        uint32_t v = 0;
        memcpy(&v, p, (size_t)size);
        if (t->type == SRC_F32) bad |= split_float(v, 8, 23, &out[i]);
        else if (t->type == SRC_F16) bad |= split_float(v, 5, 10, &out[i]);
        else bad |= split_float(v, 8, 7, &out[i]);
    }
    return bad;
}
