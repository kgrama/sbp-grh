/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_json.h"

#include <stdlib.h>
#include <string.h>

#include "sbp_util.h"

typedef struct { const char *p, *end; int bad, depth; } reader;

static json *value(reader *r);

static void blank(reader *r) {
    while (r->p < r->end && strchr(" \t\r\n", *r->p) && *r->p) r->p++;
}

static int take(reader *r, char c) {
    blank(r);
    if (r->p < r->end && *r->p == c) { r->p++; return 1; }
    return 0;
}

static unsigned hex4(reader *r) {
    unsigned v = 0;
    for (int i = 0; i < 4; i++) {
        if (r->p >= r->end) { r->bad = 1; return 0; }
        char c = *r->p++;
        unsigned d = c >= '0' && c <= '9' ? (unsigned)(c - '0')
                   : (c | 32) >= 'a' && (c | 32) <= 'f' ? (unsigned)((c | 32) - 'a' + 10) : 16;
        if (d == 16) r->bad = 1;
        v = v << 4 | (d & 15);
    }
    return v;
}

/* Half of a surrogate pair on its own becomes U+FFFD. */
static char *escape(reader *r, char *o) {
    char c = r->p < r->end ? *r->p++ : 0;
    const char *from = "bfnrt", *to = "\b\f\n\r\t", *at = c ? strchr(from, c) : NULL;
    if (at) { *o++ = to[at - from]; return o; }
    if (c != 'u') { *o++ = c; return o; }
    unsigned u = hex4(r);
    if (u >= 0xD800 && u < 0xDC00 && r->end - r->p >= 6 && r->p[0] == '\\' && r->p[1] == 'u') {
        r->p += 2;
        unsigned low = hex4(r);
        u = low >= 0xDC00 && low < 0xE000 ? 0x10000 + ((u - 0xD800) << 10) + (low - 0xDC00) : 0xFFFD;
    }
    return sbp_put_utf8(o, u >= 0xD800 && u < 0xE000 ? 0xFFFD : u);
}

/* After the opening quote. The result is never longer than the source. */
static char *string(reader *r, size_t *len) {
    const char *q = r->p, *end = r->end;
    while (q < end && *q != '"') q += *q == '\\' ? 2 : 1;
    char *s = q < end ? sbp_grab((size_t)(q - r->p) + 1, 1) : NULL, *o = s;
    if (!s) { r->bad = 1; return NULL; }
    r->end = q; /* an escape must not run past the closing quote */
    while (r->p < q) {
        if (*r->p == '\\') { r->p++; o = escape(r, o); }
        else *o++ = *r->p++;
    }
    r->end = end;
    r->p = q + 1;
    *len = (size_t)(o - s);
    return s;
}

static void members(reader *r, json *j, char close) {
    json **tail = &j->child;
    if (take(r, close)) return;
    do {
        char *key = NULL;
        size_t n;
        if (j->kind == J_OBJ) {
            if (!take(r, '"') || !(key = string(r, &n)) || !take(r, ':')) r->bad = 1;
        }
        json *v = r->bad ? NULL : value(r);
        if (!v) { free(key); r->bad = 1; return; }
        v->key = key;
        *tail = v;
        tail = &v->next;
    } while (take(r, ','));
    if (!take(r, close)) r->bad = 1;
}

static int word(reader *r, const char *w) {
    size_t n = strlen(w);
    if ((size_t)(r->end - r->p) < n || memcmp(r->p, w, n)) return 0;
    r->p += n;
    return 1;
}

static void number(reader *r, json *j) {
    char buf[64];
    size_t n = 0;
    while (r->p < r->end && *r->p && strchr("+-.0123456789eE", *r->p) && n < sizeof buf - 1)
        buf[n++] = *r->p++;
    buf[n] = 0;
    char *stop;
    j->kind = J_NUM;
    j->num = strtod(buf, &stop);
    if (!n || *stop) r->bad = 1;
}

static json *value(reader *r) {
    json *j = r->depth < 64 ? sbp_grab(1, sizeof *j) : NULL;
    if (!j) { r->bad = 1; return NULL; }
    r->depth++;
    if (take(r, '{')) { j->kind = J_OBJ; members(r, j, '}'); }
    else if (take(r, '[')) { j->kind = J_ARR; members(r, j, ']'); }
    else if (take(r, '"')) { j->kind = J_STR; j->str = string(r, &j->len); }
    else if (word(r, "true")) { j->kind = J_BOOL; j->num = 1; }
    else if (word(r, "false")) j->kind = J_BOOL;
    else if (!word(r, "null")) number(r, j);
    r->depth--;
    return j;
}

json *json_parse(const char *text, size_t n) {
    reader r = {text, text + n, 0, 0};
    json *j = value(&r);
    blank(&r);
    if (r.bad || r.p != r.end) { json_free(j); return NULL; }
    return j;
}

void json_free(json *j) {
    while (j) {
        json *next = j->next;
        json_free(j->child);
        free(j->key);
        free(j->str);
        free(j);
        j = next;
    }
}

const json *json_get(const json *j, const char *key) {
    if (!j || j->kind != J_OBJ) return NULL;
    for (const json *c = j->child; c; c = c->next)
        if (!strcmp(c->key, key)) return c;
    return NULL;
}

double json_num(const json *j, const char *key, double otherwise) {
    const json *v = json_get(j, key);
    return v && (v->kind == J_NUM || v->kind == J_BOOL) ? v->num : otherwise;
}

int json_whole(const json *j, double max, int64_t *out) {
    if (!j || j->kind != J_NUM || !(j->num >= 0 && j->num <= max)) return 0;
    *out = (int64_t)j->num;
    return (double)*out == j->num;
}
