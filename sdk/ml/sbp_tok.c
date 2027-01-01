/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_tok.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- string index ---- */

static uint32_t hash_of(const char *s, size_t n) {
    uint32_t h = 2166136261u;
    for (size_t i = 0; i < n; i++) h = (h ^ (uint8_t)s[i]) * 16777619u;
    return h;
}

static void index_all(sbp_hash *h, char **s, int n) {
    uint32_t size = 16;
    while (size < 2u * (uint32_t)n) size *= 2;
    h->mask = size - 1;
    h->slot = malloc(size * sizeof *h->slot);
    memset(h->slot, 0xFF, size * sizeof *h->slot);
    for (int i = 0; i < n; i++) {
        size_t len = strlen(s[i]);
        uint32_t k = hash_of(s[i], len) & h->mask;
        while (h->slot[k] >= 0 && strcmp(s[h->slot[k]], s[i])) k = (k + 1) & h->mask;
        if (h->slot[k] < 0) h->slot[k] = i;
    }
}

static int look_up(const sbp_hash *h, char **s, const char *key, size_t n) {
    for (uint32_t k = hash_of(key, n) & h->mask; h->slot[k] >= 0; k = (k + 1) & h->mask) {
        const char *c = s[h->slot[k]];
        if (!strncmp(c, key, n) && !c[n]) return h->slot[k];
    }
    return -1;
}

void sbp_tok_alloc(sbp_tok *t, int n, int nmerge) {
    *t = (sbp_tok){.n = n, .nmerge = nmerge};
    t->str = calloc((size_t)n + 1, sizeof *t->str);
    t->merge = calloc((size_t)nmerge + 1, sizeof *t->merge);
    t->special = calloc((size_t)n + 1, 1);
}

void sbp_tok_index(sbp_tok *t) {
    for (int i = 0; i < t->n; i++)
        if (!t->str[i]) t->str[i] = calloc(1, 1);
    for (int i = 0; i < t->n; i++) {
        int len = (int)strlen(t->str[i]);
        if (!t->special[i] || !len) continue;
        t->starts[(uint8_t)t->str[i][0]] = 1;
        if (len > t->longest) t->longest = len;
    }
    index_all(&t->by_str, t->str, t->n);
    index_all(&t->by_merge, t->merge, t->nmerge);
}

void sbp_tok_free(sbp_tok *t) {
    for (int i = 0; i < t->n; i++) free(t->str[i]);
    for (int i = 0; i < t->nmerge; i++) free(t->merge[i]);
    free(t->str); free(t->merge); free(t->special);
    free(t->by_str.slot); free(t->by_merge.slot);
    *t = (sbp_tok){0};
}

int sbp_tok_id(const sbp_tok *t, const char *str) {
    return look_up(&t->by_str, t->str, str, strlen(str));
}

/* ---- characters ---- */

/* The printable character that spells a byte in the vocabulary. */
static uint32_t byte_char(uint8_t b) {
    if ((b >= 33 && b <= 126) || (b >= 161 && b <= 172) || b >= 174) return b;
    if (b <= 32) return 256u + b;
    return b == 173 ? 323u : 289u + (b - 127u);
}

static int char_byte(uint32_t c) {
    if (c < 256) return (int)c;
    if (c <= 288) return (int)(c - 256);
    return c == 323 ? 173 : c < 323 ? (int)(c - 289 + 127) : -1;
}

static uint32_t next_char(const char **p) {
    const uint8_t *s = (const uint8_t *)*p;
    int n = s[0] < 0x80 ? 1 : s[0] < 0xE0 ? 2 : s[0] < 0xF0 ? 3 : 4;
    uint32_t c = n == 1 ? s[0] : s[0] & (0x7F >> n);
    for (int i = 1; i < n; i++) {
        if ((s[i] & 0xC0) != 0x80) { *p += 1; return 0xFFFD; }
        c = c << 6 | (s[i] & 63);
    }
    *p += n;
    return c;
}

typedef enum { C_END, C_LETTER, C_DIGIT, C_LINE, C_SPACE, C_OTHER } cls;

static cls class_of(uint32_t c) {
    if (!c) return C_END;
    if (c == '\n' || c == '\r') return C_LINE;
    if (c == ' ' || (c >= 9 && c <= 12) || c == 0x85 || c == 0xA0 || (c >= 0x2000 && c <= 0x200A)
        || c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x3000) return C_SPACE;
    if (c < 128) {
        if (c >= '0' && c <= '9') return C_DIGIT;
        return (c | 32) >= 'a' && (c | 32) <= 'z' ? C_LETTER : C_OTHER;
    }
    if (c == 0xB2 || c == 0xB3 || c == 0xB9 || (c >= 0xBC && c <= 0xBE) || (c >= 0x2070 && c <= 0x2089)
        || (c >= 0x2150 && c <= 0x2189) || (c >= 0x2460 && c <= 0x249B) || (c >= 0xFF10 && c <= 0xFF19)
        || (c >= 0x660 && c <= 0x669) || (c >= 0x966 && c <= 0x96F)) return C_DIGIT;
    if ((c < 0xC0 && c != 0xAA && c != 0xB5 && c != 0xBA) || c == 0xD7 || c == 0xF7
        || (c >= 0x300 && c <= 0x36F) || (c >= 0x2010 && c <= 0x2BFF) || (c >= 0x3001 && c <= 0x3004)
        || (c >= 0x3008 && c <= 0x3020) || c == 0x30FB || (c >= 0xFE00 && c <= 0xFE6F)
        || (c >= 0xFF01 && c <= 0xFF20) || (c >= 0xFF3B && c <= 0xFF40) || (c >= 0xFF5B && c <= 0xFF65)
        || c == 0xFFFD || (c >= 0x1F000 && c <= 0x1FAFF) || (c >= 0xE000 && c <= 0xF8FF)) return C_OTHER;
    return C_LETTER;
}

static cls peek(const char *p) {
    return *p ? class_of(next_char(&p)) : C_END;
}

static const char *run_of(const char *p, cls k) {
    while (peek(p) == k) next_char(&p);
    return p;
}

/* ---- the split pattern of Qwen2 ---- */

/* 's 't 're 've 'm 'll 'd, in either case. */
static int contraction(const char *p) {
    static const char *const two[] = {"re", "ve", "ll"};
    if (*p != '\'' || !p[1]) return 0;
    if (strchr("stmdSTMD", p[1])) return 2;
    for (int i = 0; i < 3; i++)
        if ((p[1] | 32) == two[i][0] && (p[2] | 32) == two[i][1]) return 3;
    return 0;
}

/* \s*[\r\n]+ | \s+(?!\S) | \s+ */
static const char *blank_piece(const char *p) {
    const char *q = p, *last = NULL, *prev = p;
    while (peek(q) == C_SPACE || peek(q) == C_LINE) {
        int line = peek(q) == C_LINE;
        prev = q;
        next_char(&q);
        if (line) last = q;
    }
    if (last) return last;
    return *q && prev > p ? prev : q;
}

/* GPT-2: 's|'t|'re|'ve|'m|'ll|'d| ?\p{L}+| ?\p{N}+| ?[^\s\p{L}\p{N}]+|\s+(?!\S)|\s+ */
static const char *piece_gpt2(const char *p) {
    int n = contraction(p);
    if (n && p[1] >= 'a' && (n < 3 || p[2] >= 'a')) return p + n;
    const char *q = *p == ' ' ? p + 1 : p;
    cls k = peek(q);
    if (k == C_LETTER || k == C_DIGIT || k == C_OTHER) return run_of(q, k);
    const char *prev = p;
    for (q = p; peek(q) == C_SPACE || peek(q) == C_LINE;) { prev = q; next_char(&q); }
    return *q && prev > p ? prev : q;
}

/* Qwen2. End of the piece that starts at p. */
static const char *piece_qwen2(const char *p) {
    int n = contraction(p);
    if (n) return p + n;
    const char *q = p;
    cls k = peek(p);
    next_char(&q);
    if (k == C_LETTER) return run_of(p, C_LETTER);
    if (k == C_DIGIT) return q;
    if (k != C_LINE && peek(q) == C_LETTER) return run_of(q, C_LETTER);
    if (k == C_OTHER || (*p == ' ' && peek(q) == C_OTHER)) return run_of(run_of(q, C_OTHER), C_LINE);
    return blank_piece(p);
}

/* ---- merges ---- */

typedef struct { int32_t at, len; } part;

static int rank_of(const sbp_tok *t, const char *s, part a, part b) {
    char key[1024];
    if (a.len + b.len + 2 > (int)sizeof key) return -1;
    memcpy(key, s + a.at, (size_t)a.len);
    key[a.len] = ' ';
    memcpy(key + a.len + 1, s + b.at, (size_t)b.len);
    return look_up(&t->by_merge, t->merge, key, (size_t)(a.len + b.len + 1));
}

/* Joins the pair of lowest rank until no pair is in the list. */
static int join(const sbp_tok *t, const char *s, part *w, int n) {
    while (n > 1) {
        int best = -1, rank = 0;
        for (int i = 0; i + 1 < n; i++) {
            int r = rank_of(t, s, w[i], w[i + 1]);
            if (r >= 0 && (best < 0 || r < rank)) { best = i; rank = r; }
        }
        if (best < 0) break;
        w[best].len += w[best + 1].len;
        memmove(w + best + 1, w + best + 2, (size_t)(n - best - 2) * sizeof *w);
        n--;
    }
    return n;
}

static int encode_piece(const sbp_tok *t, const char *p, int len, int32_t *ids, int cap) {
    char *s = malloc((size_t)len * 2 + 1);
    part *w = malloc((size_t)len * sizeof *w);
    int o = 0, out = 0;
    for (int i = 0; i < len; i++) {
        uint32_t c = byte_char((uint8_t)p[i]);
        w[i].at = o;
        if (c < 128) s[o++] = (char)c;
        else { s[o++] = (char)(0xC0 | c >> 6); s[o++] = (char)(0x80 | (c & 63)); }
        w[i].len = o - w[i].at;
    }
    int n = join(t, s, w, len);
    for (int i = 0; i < n && out < cap; i++) {
        int id = look_up(&t->by_str, t->str, s + w[i].at, (size_t)w[i].len);
        if (id >= 0) ids[out++] = id;
    }
    free(s);
    free(w);
    return out;
}

/* The longest special token at p, or -1. */
static int special_at(const sbp_tok *t, const char *p) {
    if (!*p || !t->starts[(uint8_t)*p]) return -1;
    for (int n = (int)strnlen(p, (size_t)t->longest); n > 0; n--) {
        int id = look_up(&t->by_str, t->str, p, (size_t)n);
        if (id >= 0 && t->special[id]) return id;
    }
    return -1;
}

/* Text with no special token in it. */
static int encode_plain(const sbp_tok *t, const char *s, int32_t *ids, int cap) {
    int n = 0;
    while (*s && n < cap) {
        const char *e = t->split == SPLIT_QWEN2 ? piece_qwen2(s) : piece_gpt2(s);
        n += encode_piece(t, s, (int)(e - s), ids + n, cap - n);
        s = e;
    }
    return n;
}

/* The end of the run from p that the split pattern may look at. */
static const char *stretch(const sbp_tok *t, const char *p) {
    int digit = t->split == SPLIT_DIGITS && peek(p) == C_DIGIT;
    for (const char *q = p; *q;) {
        if (q > p && (special_at(t, q) >= 0 || digit || (t->split == SPLIT_DIGITS && peek(q) == C_DIGIT))) return q;
        next_char(&q);
        if (!*q) return q;
    }
    return p;
}

int sbp_tok_encode(const sbp_tok *t, const char *text, int32_t *ids, int cap) {
    int n = 0;
    while (*text && n < cap) {
        int id = special_at(t, text);
        if (id >= 0) {
            ids[n++] = id;
            text += strlen(t->str[id]);
            continue;
        }
        const char *e = stretch(t, text);
        char *part = strndup(text, (size_t)(e - text));
        n += encode_plain(t, part, ids + n, cap - n);
        free(part);
        text = e;
    }
    return n;
}

int sbp_tok_decode(const sbp_tok *t, int id, char *out) {
    if (id < 0 || id >= t->n) return 0;
    const char *p = t->str[id];
    int n = 0;
    while (*p && n < 1020) {
        const char *from = p;
        int b = char_byte(next_char(&p));
        if (!t->special[id] && b >= 0) out[n++] = (char)b;
        else { memcpy(out + n, from, (size_t)(p - from)); n += (int)(p - from); }
    }
    return n;
}
