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

#include "sbp_src_parts.h"
#include "sbp_util.h"

int src_fail(const char *what, const char *why) {
    fprintf(stderr, "%s: %s\n", what, why);
    return -1;
}

src_map src_map_file(const char *path) {
    struct stat st;
    void *p = MAP_FAILED;
    int fd = open(path, O_RDONLY);
    if (fd < 0) return (src_map){NULL, 0};
    if (!fstat(fd, &st) && S_ISREG(st.st_mode) && st.st_size)
        p = mmap(NULL, (size_t)st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    return p == MAP_FAILED ? (src_map){NULL, 0} : (src_map){p, (size_t)st.st_size};
}

src_map src_hold(sbp_src *s, const char *path) {
    src_map m = src_map_file(path), *list = m.p ? sbp_more(s->map, s->nmap, sizeof *list) : NULL;
    if (list) {
        s->map = list;
        list[s->nmap++] = m;
        return m;
    }
    if (m.p) munmap((void *)m.p, m.n);
    return (src_map){NULL, 0};
}

src_tensor *src_add(sbp_src *s) {
    src_tensor *t = sbp_more(s->tensor, s->n, sizeof *t);
    if (!t) return NULL;
    s->tensor = t;
    t[s->n] = (src_tensor){0};
    return &t[s->n++];
}

static int type_bytes(src_type t) { return t == SRC_F32 ? 4 : 2; }

int64_t src_bytes(const src_tensor *t) { return t->rows * t->cols * type_bytes(t->type); }

/* ---- open and close ---- */

static int index_tokens(sbp_tok *t) {
    if (!t->n) return 0;
    if (!t->special && !(t->special = sbp_grab((size_t)t->n + 1, 1))) return -1;
    return sbp_tok_index(t);
}

int sbp_src_open(sbp_src *s, const char *path) {
    struct stat st;
    *s = (sbp_src){0};
    if (stat(path, &st)) { perror(path); return -1; }
    int bad = S_ISDIR(st.st_mode) ? src_open_folder(s, path) : src_open_gguf(s, path);
    if (!bad) bad = index_tokens(&s->tok);
    if (bad) sbp_src_close(s);
    return bad ? -1 : 0;
}

void sbp_src_close(sbp_src *s) {
    for (int i = 0; i < s->nmap; i++) munmap((void *)s->map[i].p, s->map[i].n);
    for (int i = 0; i < s->nkey; i++) free(s->key[i].name);
    free(s->map);
    free(s->key);
    free(s->tensor);
    json_free(s->config);
    json_free(s->sched);
    sbp_tok_free(&s->tok);
    *s = (sbp_src){0};
}

/* ---- keys ---- */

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

static int is_number(const json *j) { return j && (j->kind == J_NUM || j->kind == J_BOOL); }

int sbp_src_key(void *src, const char *key, double *val) {
    const sbp_src *s = src;
    const json *j = walk(s->config, key);
    if (!is_number(j)) j = walk(s->sched, key);
    if (is_number(j)) { *val = j->num; return 1; }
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

/* ---- tensors ---- */

/* If t's name starts with a's from, whose {} stands for a number, puts a's to
   in place of that part. */
static int rename_tensor(src_tensor *t, const top_alias *a) {
    char num[16] = "", out[sizeof t->name];
    const char *p = t->name;
    for (const char *from = a->from; *from; from++) {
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
    const char *hole = strstr(a->to, "{}");
    int before = hole ? (int)(hole - a->to) : (int)strlen(a->to);
    int n = snprintf(out, sizeof out, "%.*s%s%s%s", before, a->to, hole ? num : "", hole ? hole + 2 : "", p);
    if (n >= (int)sizeof out) return 0;
    memcpy(t->name, out, (size_t)n + 1);
    return 1;
}

/* The head size of an alias's paired rows; they must fill whole heads. */
static int set_pair(src_tensor *t, double pair) {
    if (!(pair >= 2 && pair <= 1 << 20) || (int)pair % 2 || t->rows % (int)pair) return -1;
    t->pair = (int)pair;
    return 0;
}

int sbp_src_rename(sbp_src *s, const sbp_top *top) {
    if (s->config || s->renamed) return 0;
    s->renamed = 1;
    for (int i = 0; i < s->n; i++) {
        src_tensor *t = &s->tensor[i];
        int k = 0;
        while (k < top->nalias && !rename_tensor(t, &top->alias[k])) k++;
        const top_alias *a = k < top->nalias ? &top->alias[k] : NULL;
        if (a && a->pair && set_pair(t, sbp_top_eval(top, a->pair))) return src_fail(a->from, "bad head size");
    }
    return 0;
}

const src_tensor *sbp_src_get(const sbp_src *s, const char *name) {
    for (int i = 0; i < s->n; i++)
        if (!strcmp(s->tensor[i].name, name)) return &s->tensor[i];
    return NULL;
}

/* The tensor of expert e, or NULL. */
static const src_tensor *expert(const sbp_src *s, const char *name, int e) {
    char one[256];
    const char *star = strchr(name, '*');
    if (!star) return NULL;
    int n = snprintf(one, sizeof one, "%.*s%d%s", (int)(star - name), name, e, star + 1);
    return n < (int)sizeof one ? sbp_src_get(s, one) : NULL;
}

/* Whether the key before the = holds the text after it. */
static int key_is(const sbp_src *s, const char *name, const char *eq) {
    char key[256];
    if (snprintf(key, sizeof key, "%.*s", (int)(eq - name), name) >= (int)sizeof key) return 0;
    const json *j = walk(s->config, key);
    return j && j->kind == J_STR && !strcmp(j->str, eq + 1);
}

int sbp_src_has(void *src, const sbp_top *top, const char *name) {
    const char *eq = strchr(name, '=');
    if (eq) return key_is(src, name, eq);
    if (sbp_src_rename(src, top)) return -1;
    return sbp_src_get(src, name) || expert(src, name, 0);
}

static int same_shape(const src_tensor *a, const src_tensor *b) {
    return a->rows == b->rows && a->cols == b->cols && a->type == b->type;
}

/* Adds a copy of t to the stack. */
static int pile(src_stack *o, const src_tensor *t) {
    if (o->n && !same_shape(t, o->part)) return -1;
    src_tensor *list = sbp_more(o->part, o->n, sizeof *list);
    if (!list) return -1;
    o->part = list;
    list[o->n++] = *t;
    return 0;
}

int sbp_src_experts(const sbp_src *s, const char *name, src_stack *out) {
    const src_tensor *whole = sbp_src_get(s, name), *t;
    *out = (src_stack){NULL, 0, 0};
    int bad = whole && whole->rows > SBP_DIM_MAX;
    if (whole && !bad && !(bad = pile(out, whole))) {
        out->part->rows = whole->rows * whole->cols / whole->inner;
        out->part->cols = whole->inner;
    }
    while (!whole && !bad && (t = expert(s, name, out->n))) bad = pile(out, t);
    out->all = whole ? (int)whole->rows : out->n;
    if (!bad) return 0;
    free(out->part);
    *out = (src_stack){NULL, 0, 0};
    return src_fail(name, "the experts differ in shape, or there is no memory");
}

/* Exponent and mantissa bits of an IEEE type. */
typedef struct { int expo, mant; } ieee;
static ieee bits_of(src_type t) { return t == SRC_F32 ? (ieee){8, 23} : t == SRC_F16 ? (ieee){5, 10} : (ieee){8, 7}; }

/* The word of a float, whose value is mant * 2^expo. */
static int word_of(uint32_t v, ieee b, sbp_pos *out) {
    uint32_t mant = v & ((1u << b.mant) - 1), expo = v >> b.mant & ((1u << b.expo) - 1);
    int side = !(v >> (b.expo + b.mant) & 1), bias = (1 << (b.expo - 1)) - 1;
    if (expo == (1u << b.expo) - 1) return -1;
    if (expo) mant |= 1u << b.mant;
    *out = sbp_from_word(sx_of_bin(side, mant, (int)(expo ? expo : 1) - bias - b.mant));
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
        bad |= word_of(v, bits_of(t->type), &out[i]);
    }
    return bad;
}
