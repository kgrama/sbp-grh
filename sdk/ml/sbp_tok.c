/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_tok.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_util.h"

/* Some bytes of a text. */
typedef struct { const char *s; size_t n; } bytes;

/* ---- string index ---- */

static uint32_t hash_of(bytes b) {
    uint32_t h = 2166136261u;
    for (size_t i = 0; i < b.n; i++) h = (h ^ (uint8_t)b.s[i]) * 16777619u;
    return h;
}

static int index_all(sbp_hash *h, char **s, int n) {
    uint32_t size = 16;
    while (size < 2u * (uint32_t)n) size *= 2;
    h->mask = size - 1;
    h->slot = sbp_grab(size, sizeof *h->slot);
    if (!h->slot) return -1;
    memset(h->slot, 0xFF, size * sizeof *h->slot);
    for (int i = 0; i < n; i++) {
        uint32_t k = hash_of((bytes){s[i], strlen(s[i])}) & h->mask;
        while (h->slot[k] >= 0 && strcmp(s[h->slot[k]], s[i])) k = (k + 1) & h->mask;
        if (h->slot[k] < 0) h->slot[k] = i;
    }
    return 0;
}

static int look_up(const sbp_hash *h, char **s, bytes key) {
    for (uint32_t k = hash_of(key) & h->mask; h->slot[k] >= 0; k = (k + 1) & h->mask) {
        const char *c = s[h->slot[k]];
        if (!strncmp(c, key.s, key.n) && !c[key.n]) return h->slot[k];
    }
    return -1;
}

static int token_of(const sbp_tok *t, const char *s, size_t n) { return look_up(&t->by_str, t->str, (bytes){s, n}); }

int sbp_tok_alloc(sbp_tok *t, int n, int nmerge) {
    *t = (sbp_tok){0};
    t->str = sbp_grab((size_t)n + 1, sizeof *t->str);
    t->merge = sbp_grab((size_t)nmerge + 1, sizeof *t->merge);
    t->special = sbp_grab((size_t)n + 1, 1);
    if (!t->str || !t->merge || !t->special) { sbp_tok_free(t); return -1; }
    t->n = n;
    t->nmerge = nmerge;
    return 0;
}

static int fill_gaps(char **s, int n) {
    for (int i = 0; i < n; i++)
        if (!s[i] && !(s[i] = sbp_copy("", 0))) return -1;
    return 0;
}

int sbp_tok_index(sbp_tok *t) {
    if (fill_gaps(t->str, t->n) || fill_gaps(t->merge, t->nmerge)) return -1;
    for (int i = 0; i < t->n; i++) {
        int len = (int)strlen(t->str[i]);
        if (!t->special[i] || !len) continue;
        t->starts[(uint8_t)t->str[i][0]] = 1;
        if (len > t->longest) t->longest = len;
    }
    return index_all(&t->by_str, t->str, t->n) || index_all(&t->by_merge, t->merge, t->nmerge) ? -1 : 0;
}

void sbp_tok_free(sbp_tok *t) {
    for (int i = 0; i < t->n; i++) free(t->str[i]);
    for (int i = 0; i < t->nmerge; i++) free(t->merge[i]);
    free(t->str); free(t->merge); free(t->special);
    free(t->by_str.slot); free(t->by_merge.slot);
    *t = (sbp_tok){0};
}

int sbp_tok_id(const sbp_tok *t, const char *str) { return token_of(t, str, strlen(str)); }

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

/* ---- the split patterns ---- */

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

/* rank: of the merge with the next part, or -1. */
typedef struct { int32_t at, len, rank; } part;
/* A piece of text as the vocabulary spells it, in n parts. */
typedef struct { char *s; part *w; int n; } piece;

/* Rank of the merge of part i with the next one, or -1. */
static int rank_of(const sbp_tok *t, const piece *k, int i) {
    char key[1024];
    if (i < 0 || i + 1 >= k->n) return -1;
    part a = k->w[i], b = k->w[i + 1];
    if (a.len + b.len + 2 > (int)sizeof key) return -1;
    memcpy(key, k->s + a.at, (size_t)a.len);
    key[a.len] = ' ';
    memcpy(key + a.len + 1, k->s + b.at, (size_t)b.len);
    return look_up(&t->by_merge, t->merge, (bytes){key, (size_t)(a.len + b.len + 1)});
}

/* Joins the pair of lowest rank until no pair is in the list. */
static void join(const sbp_tok *t, piece *k) {
    for (int i = 0; i < k->n; i++) k->w[i].rank = rank_of(t, k, i);
    while (k->n > 1) {
        int best = -1;
        for (int i = 0; i + 1 < k->n; i++)
            if (k->w[i].rank >= 0 && (best < 0 || k->w[i].rank < k->w[best].rank)) best = i;
        if (best < 0) break;
        k->w[best].len += k->w[best + 1].len;
        memmove(k->w + best + 1, k->w + best + 2, (size_t)(k->n - best - 2) * sizeof *k->w);
        k->n--;
        k->w[best].rank = rank_of(t, k, best);
        if (best) k->w[best - 1].rank = rank_of(t, k, best - 1);
    }
}

/* Cuts a piece into its bytes, each spelled as its character. */
static void cut_bytes(piece *k, bytes p) {
    char *o = k->s;
    for (k->n = 0; k->n < (int)p.n; k->n++) {
        part *w = &k->w[k->n];
        w->at = (int32_t)(o - k->s);
        o = sbp_put_utf8(o, byte_char((uint8_t)p.s[k->n]));
        w->len = (int32_t)(o - k->s) - w->at;
    }
}

#define SPACE "\xE2\x96\x81" /* U+2581 */

/* Cuts a text into its characters. */
static void cut_chars(piece *k, bytes p) {
    int32_t at = 0;
    for (const char *s = p.s, *end = p.s + p.n; s < end; k->n++) {
        const char *from = s;
        next_char(&s);
        bytes c = *from == ' ' ? (bytes){SPACE, 3} : (bytes){from, (size_t)(s - from)};
        memcpy(k->s + at, c.s, c.n);
        k->w[k->n] = (part){at, (int32_t)c.n, -1};
        at += (int32_t)c.n;
    }
}

static void add_id(sbp_ids *out, int id) {
    if (id >= 0 && out->n < out->cap) out->id[out->n++] = id;
}

/* The id of a part, or those of its bytes. */
static void put_part(const sbp_tok *t, bytes p, sbp_ids *out) {
    int id = token_of(t, p.s, p.n);
    if (id >= 0 || t->split != SPLIT_NONE) { add_id(out, id); return; }
    for (size_t i = 0; i < p.n; i++) {
        char name[8];
        snprintf(name, sizeof name, "<0x%02X>", (unsigned)(uint8_t)p.s[i]);
        add_id(out, sbp_tok_id(t, name));
    }
}

static int encode_piece(const sbp_tok *t, bytes p, sbp_ids *out) {
    piece k = {sbp_grab(p.n * 3 + 1, 1), sbp_grab(p.n, sizeof *k.w), 0};
    int bad = !k.s || !k.w;
    if (!bad) {
        if (t->split == SPLIT_NONE) cut_chars(&k, p);
        else cut_bytes(&k, p);
        join(t, &k);
    }
    for (int i = 0; i < k.n && !bad; i++) put_part(t, (bytes){k.s + k.w[i].at, (size_t)k.w[i].len}, out);
    free(k.s);
    free(k.w);
    return bad ? -1 : 0;
}

/* ---- texts ---- */

/* The longest special token at p, or -1. */
static int special_at(const sbp_tok *t, const char *p) {
    if (!*p || !t->starts[(uint8_t)*p]) return -1;
    for (size_t n = strnlen(p, (size_t)t->longest); n > 0; n--) {
        int id = token_of(t, p, n);
        if (id >= 0 && t->special[id]) return id;
    }
    return -1;
}

/* Text with no special token in it. */
static int encode_plain(const sbp_tok *t, const char *s, sbp_ids *out) {
    while (*s && out->n < out->cap) {
        const char *e = t->split == SPLIT_NONE ? s + strlen(s) : t->split == SPLIT_QWEN2 ? piece_qwen2(s) : piece_gpt2(s);
        if (encode_piece(t, (bytes){s, (size_t)(e - s)}, out)) return -1;
        s = e;
    }
    return 0;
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

int sbp_tok_encode(const sbp_tok *t, const char *text, sbp_ids *out) {
    int bad = 0;
    while (*text && out->n < out->cap && !bad) {
        int id = special_at(t, text);
        if (id >= 0) {
            out->id[out->n++] = id;
            text += strlen(t->str[id]);
            continue;
        }
        const char *e = stretch(t, text);
        char *plain = sbp_copy(text, (size_t)(e - text));
        bad = !plain || encode_plain(t, plain, out);
        free(plain);
        text = e;
    }
    return bad ? -1 : 0;
}

/* A token of SPLIT_NONE: a byte's name, or characters with their spaces. */
static int decode_chars(const char *p, char *out) {
    unsigned byte;
    char end;
    int n = 0;
    if (strlen(p) == 6 && sscanf(p, "<0x%2X%c", &byte, &end) == 2 && end == '>') { out[0] = (char)byte; return 1; }
    while (*p && n < SBP_TOKEN_BYTES) {
        int space = !strncmp(p, SPACE, 3);
        out[n++] = space ? ' ' : *p;
        p += space ? 3 : 1;
    }
    return n;
}

int sbp_tok_decode(const sbp_tok *t, int id, char *out) {
    if (id < 0 || id >= t->n) return 0;
    if (t->split == SPLIT_NONE && !t->special[id]) return decode_chars(t->str[id], out);
    const char *p = t->str[id];
    int n = 0;
    while (*p && n <= SBP_TOKEN_BYTES - 4) {
        const char *from = p;
        int b = char_byte(next_char(&p));
        if (!t->special[id] && b >= 0) out[n++] = (char)b;
        else { memcpy(out + n, from, (size_t)(p - from)); n += (int)(p - from); }
    }
    return n;
}
