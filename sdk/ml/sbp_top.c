/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_top.h"

#include <ctype.h>
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_util.h"

#define NEST_MAX 32       /* blocks within blocks */
#define BRACKET_MAX 64    /* brackets and minus signs within each other */
#define STEP_MAX (1 << 20) /* lines gone over while blocks and repeats unfold */

/* Names bound by a block call or a repeat; inner scopes first. */
typedef struct scope { const struct scope *up; int n; const char *name[TOP_ARGS], *val[TOP_ARGS]; } scope;
typedef struct { const char *name; int from, to, n; char *arg[TOP_ARGS]; } block;
typedef struct { char *w[TOP_ARGS + 1]; int n; } words;

/* The file while it is read: its lines, its blocks and where the program is. */
typedef struct {
    sbp_top *t;
    char **line;
    block *b;
    int n, nblock, prog, steps;
    top_keys keys;
} reader;

/* Lines from .. to, with the names they may use. */
typedef struct { int from, to, depth; const scope *s; } range;

static void complain(sbp_top *t, int line, const char *fmt, ...) {
    va_list a;
    va_start(a, fmt);
    fprintf(stderr, "model file, line %d: ", line + 1);
    vfprintf(stderr, fmt, a);
    fputc('\n', stderr);
    va_end(a);
    t->bad = 1;
}

/* A copy that lives as long as t. Without memory t is marked bad and the
   result is an empty string. */
static char *keep(sbp_top *t, const char *s, size_t n) {
    static char none[1];
    char **own = sbp_more(t->own, t->nown, sizeof *own), *d = own ? sbp_copy(s, n) : NULL;
    if (own) t->own = own;
    if (!d) { t->bad = 1; none[0] = 0; return none; }
    return t->own[t->nown++] = d;
}

/* ---- expressions: + - * / ( ) sqrt( ), numbers, names ---- */

typedef struct { const sbp_top *t; const scope *s; const char *p; int depth; } expr;

static double sum(expr *e);

static int is_name(const char *name, const char *s, size_t n) { return strlen(name) == n && !memcmp(name, s, n); }

static double named(const expr *e, const char *name, size_t n) {
    for (const scope *s = e->s; s; s = s->up)
        for (int i = 0; i < s->n; i++)
            if (is_name(s->name[i], name, n)) {
                char *end;
                double v = strtod(s->val[i], &end);
                return *s->val[i] && !*end ? v : NAN;
            }
    for (int i = 0; i < e->t->nsize; i++)
        if (is_name(e->t->size[i].name, name, n)) return e->t->size[i].val;
    return NAN;
}

static double atom(expr *e);

/* What follows a minus sign or an opening bracket. */
static double inner(expr *e, char c) {
    if (++e->depth > BRACKET_MAX) { e->p += strlen(e->p); return NAN; }
    double v = c == '-' ? -atom(e) : sum(e);
    e->depth--;
    if (c == '-') return v;
    if (*e->p != ')') return NAN;
    e->p++;
    return v;
}

static double atom(expr *e) {
    while (*e->p == ' ') e->p++;
    if (*e->p == '-' || *e->p == '(') return inner(e, *e->p++);
    if (isdigit((unsigned char)*e->p) || *e->p == '.') {
        char *end;
        double v = strtod(e->p, &end);
        if (end == e->p) return NAN;
        e->p = end;
        return v;
    }
    const char *q = e->p;
    while (isalnum((unsigned char)*q) || *q == '_') q++;
    if (*q == '(' && is_name("sqrt", e->p, (size_t)(q - e->p))) {
        e->p = q + 1;
        return sqrt(inner(e, '('));
    }
    double v = q > e->p ? named(e, e->p, (size_t)(q - e->p)) : NAN;
    e->p = q;
    return v;
}

static double product(expr *e) {
    double v = atom(e);
    for (;;) {
        while (*e->p == ' ') e->p++;
        if (*e->p == '*') { e->p++; v *= atom(e); }
        else if (*e->p == '/') { e->p++; v /= atom(e); }
        else return v;
    }
}

static double sum(expr *e) {
    double v = product(e);
    for (;;) {
        if (*e->p == '+') { e->p++; v += product(e); }
        else if (*e->p == '-') { e->p++; v -= product(e); }
        else return v;
    }
}

static double eval(const sbp_top *t, const scope *s, const char *text) {
    expr e = {t, s, text, 0};
    double v = sum(&e);
    return *e.p ? NAN : v;
}

double sbp_top_eval(const sbp_top *t, const char *text) { return eval(t, NULL, text); }

/* ---- lines ---- */

/* The first words of a line, up to one more than a line may have; a # word
   and the rest are left out. */
static words split(sbp_top *t, const char *line) {
    words w = {.n = 0};
    for (const char *p = line; w.n <= TOP_ARGS;) {
        while (isspace((unsigned char)*p)) p++;
        if (!*p || *p == '#') break;
        const char *q = p;
        int depth = 0;
        while (*q && (depth || !isspace((unsigned char)*q))) { depth += (*q == '{') - (*q == '}'); q++; }
        w.w[w.n++] = keep(t, p, (size_t)(q - p));
        p = q;
    }
    return w;
}

static int is(const char *line, const char *word) {
    while (isspace((unsigned char)*line)) line++;
    size_t n = strlen(word);
    return !strncmp(line, word, n) && (!line[n] || isspace((unsigned char)line[n]));
}

/* Text after the first word, without the blanks around it. */
static char *rest(sbp_top *t, const char *line) {
    while (isspace((unsigned char)*line)) line++;
    while (*line && !isspace((unsigned char)*line)) line++;
    while (isspace((unsigned char)*line)) line++;
    size_t n = strlen(line);
    while (n && isspace((unsigned char)line[n - 1])) n--;
    return keep(t, line, n);
}

/* The end that closes the line at `from`. */
static int closing(const reader *r, int from) {
    int depth = 1;
    for (int i = from + 1; i < r->n; i++) {
        depth += is(r->line[i], "repeat") || is(r->line[i], "block") || is(r->line[i], "program") || is(r->line[i], "if");
        depth -= is(r->line[i], "end");
        if (!depth) return i;
    }
    return -1;
}

/* The else of the if on line `from`, or its end. */
static int otherwise(const reader *r, int from, int end) {
    for (int i = from + 1; i < end; i++) {
        if (is(r->line[i], "else")) return i;
        if (is(r->line[i], "repeat") || is(r->line[i], "if")) i = closing(r, i);
    }
    return end;
}

/* Keeps what was asked of the model, for when its file is read again. */
static void note(sbp_top *t, top_num fact) {
    top_num *list = sbp_more(t->found, t->nfound, sizeof *list);
    if (!list) { t->bad = 1; return; }
    t->found = list;
    list[t->nfound++] = fact;
}

/* ---- {..} in a word ---- */

/* Where names are looked up. */
typedef struct { const sbp_top *t; const scope *s; } names;
/* A text put together piece by piece. */
typedef struct { char s[1024]; size_t n; } text;

static int put(text *o, const char *s, size_t n) {
    if (n > sizeof o->s - o->n) return -1;
    memcpy(o->s + o->n, s, n);
    o->n += n;
    return 0;
}

/* The value of one {..}: what its name is bound to, or a whole number. */
static int put_value(text *o, const names *at, const char *name) {
    for (const scope *k = at->s; k; k = k->up)
        for (int i = 0; i < k->n; i++)
            if (!strcmp(k->name[i], name)) return put(o, k->val[i], strlen(k->val[i]));
    char num[32];
    double v = eval(at->t, at->s, name);
    if (!(fabs(v) < 1e15) || v != floor(v)) return -1;
    int n = snprintf(num, sizeof num, "%.0f", v);
    return put(o, num, (size_t)n);
}

/* Puts the value of each {..} in its place. */
static char *fill(sbp_top *t, const scope *s, const char *word) {
    text o = {.n = 0};
    char in[256];
    int bad = 0;
    for (const char *w = word; *w && !bad;) {
        const char *end = *w == '{' ? strchr(w, '}') : NULL;
        if (!end) { bad = put(&o, w++, 1); continue; }
        size_t len = (size_t)(end - w - 1);
        if (len >= sizeof in) { bad = 1; break; }
        memcpy(in, w + 1, len);
        in[len] = 0;
        bad = put_value(&o, &(names){t, s}, in);
        w = end + 1;
    }
    return bad ? NULL : keep(t, o.s, o.n);
}

/* ---- the program ---- */

static void expand(reader *r, range at);

/* The block whose name is the first word, or NULL. */
static const block *block_of(const reader *r, const words *w) {
    for (int k = r->nblock - 1; k >= 0; k--)
        if (!strcmp(r->b[k].name, w->w[0])) return &r->b[k];
    return NULL;
}

/* A line that calls a block. */
static void call(reader *r, const words *w, range at) {
    const block *b = block_of(r, w);
    if (w->n - 1 != b->n) {
        complain(r->t, at.from, "%s takes %d arguments, not %d", b->name, b->n, w->n - 1);
        return;
    }
    scope in = {.up = at.s, .n = b->n};
    for (int i = 0; i < b->n; i++) { in.name[i] = b->arg[i]; in.val[i] = w->w[i + 1]; }
    expand(r, (range){b->from, b->to, at.depth + 1, &in});
}

/* The repeat on line at.from; returns the line of its end. */
static int repeat(reader *r, const words *w, range at) {
    int end = closing(r, at.from);
    double count = w->n == 3 ? eval(r->t, at.s, w->w[2]) : NAN;
    if (end < 0 || !(count >= 0) || count > 10000) {
        complain(r->t, at.from, "repeat NAME COUNT .. end, the count a known number");
        return at.to;
    }
    for (int i = 0; i < count && !r->t->bad; i++) {
        char num[16];
        snprintf(num, sizeof num, "%d", i);
        scope in = {.up = at.s, .n = 1, .name = {w->w[1]}, .val = {num}};
        expand(r, (range){at.from + 1, end, at.depth + 1, &in});
    }
    return end;
}

/* 1 if the model has a weight of one of the names A|B, 0 if not, -1 if that
   cannot be told. */
static int has_any(reader *r, const char *names) {
    int has = 0;
    for (const char *p = names; !has;) {
        char key[256] = "has ";
        size_t n = strcspn(p, "|");
        if (!r->keys.has || n >= sizeof key - 4) return -1;
        memcpy(key + 4, p, n);
        has = r->keys.has(r->keys.ctx, r->t, key + 4);
        if (has >= 0) note(r->t, (top_num){keep(r->t, key, n + 4), has});
        if (!p[n]) break;
        p += n + 1;
    }
    return has;
}

/* The if on line at.from; returns the line of its end. */
static int choose(reader *r, const words *w, range at) {
    int end = closing(r, at.from), has = end < 0 || w->n != 2 ? -1 : has_any(r, w->w[1]);
    if (has < 0) {
        complain(r->t, at.from, "if WEIGHT or KEY=TEXT .. else .. end, of a model that can be asked");
        return at.to;
    }
    int mid = otherwise(r, at.from, end);
    expand(r, has ? (range){at.from + 1, mid, at.depth + 1, at.s} : (range){mid + 1, end, at.depth + 1, at.s});
    return end;
}

static void add_op(sbp_top *t, const words *w, int line) {
    if (w->n < 3 || strcmp(w->w[1], "=")) {
        complain(t, line, "no block %s, and not OUT = COMPONENT ..", w->w[0]);
        return;
    }
    top_op *list = sbp_more(t->op, t->nop, sizeof *list);
    if (!list) { t->bad = 1; return; }
    t->op = list;
    top_op *o = &list[t->nop++];
    *o = (top_op){.line = line, .n = w->n - 2, .out = w->w[0]};
    for (int i = 2; i < w->n; i++) o->arg[i - 2] = w->w[i];
}

/* One line of the program; returns the last line it has dealt with. */
static int expand_line(reader *r, range at) {
    sbp_top *t = r->t;
    words w = split(t, r->line[at.from]);
    if (w.n > TOP_ARGS) { complain(t, at.from, "too many words"); return at.from; }
    for (int k = 0; k < w.n && !t->bad; k++) {
        char *v = fill(t, at.s, w.w[k]);
        if (v) w.w[k] = v;
        else complain(t, at.from, "%.60s: too long, or a {} that is not a whole number", w.w[k]);
    }
    if (!w.n || t->bad) return at.from;
    if (!strcmp(w.w[0], "repeat")) return repeat(r, &w, at);
    if (!strcmp(w.w[0], "if")) return choose(r, &w, at);
    if (!strcmp(w.w[0], "output") && w.n == 1) { t->tail = t->nop; return at.from; }
    if (block_of(r, &w)) call(r, &w, at);
    else add_op(t, &w, at.from);
    return at.from;
}

static void expand(reader *r, range at) {
    if (at.depth > NEST_MAX) { complain(r->t, at.from, "blocks are nested too deep"); return; }
    for (int i = at.from; i < at.to && !r->t->bad; i++) {
        if (++r->steps > STEP_MAX) { complain(r->t, i, "the program is too long"); return; }
        i = expand_line(r, (range){i, at.to, at.depth, at.s});
    }
}

/* ---- the other lines ---- */

/* One of the alternatives of a size: a key of the config, or an expression. */
static double size_value(reader *r, char *a) {
    sbp_top *t = r->t;
    double v = NAN;
    words w = split(t, a);
    if (w.n == 1 && r->keys.find(r->keys.ctx, w.w[0], &v)) {
        note(t, (top_num){w.w[0], v});
        return v;
    }
    for (size_t k = strlen(a); k && isspace((unsigned char)a[k - 1]); k--) a[k - 1] = 0;
    return eval(t, NULL, a);
}

/* size NAME = A | B */
static void add_size(reader *r, int at) {
    sbp_top *t = r->t;
    char *text = rest(t, r->line[at]), *eq = strchr(text, '='), *save = NULL;
    if (!eq) { complain(t, at, "size NAME = KEY | EXPRESSION"); return; }
    char *name = strtok_r(keep(t, text, (size_t)(eq - text)), " \t", &save), *mark = strchr(eq, '#');
    if (mark) *mark = 0;
    double v = NAN;
    for (char *a = strtok_r(eq + 1, "|", &save); a && isnan(v); a = strtok_r(NULL, "|", &save)) v = size_value(r, a);
    if (isnan(v) || !name) { complain(t, at, "the model's config does not give size %s", name ? name : ""); return; }
    top_num *list = sbp_more(t->size, t->nsize, sizeof *list);
    if (!list) { t->bad = 1; return; }
    t->size = list;
    list[t->nsize++] = (top_num){name, v};
}

static void add_chat(reader *r, int at) {
    sbp_top *t = r->t;
    char *s = rest(t, r->line[at]), *o = s;
    if (t->nchat == (int)(sizeof t->chat / sizeof *t->chat)) { complain(t, at, "too many chat lines"); return; }
    t->chat[t->nchat++] = s;
    for (const char *p = s; *p; p++) {
        if (p[0] == '\\' && p[1] == 'n') { *o++ = '\n'; p++; }
        else *o++ = *p;
    }
    *o = 0;
}

static void add_block(reader *r, int at, int end) {
    words w = split(r->t, r->line[at]);
    if (w.n < 2 || w.n > TOP_ARGS) { complain(r->t, at, "block NAME ARG .."); return; }
    block *list = sbp_more(r->b, r->nblock, sizeof *list);
    if (!list) { r->t->bad = 1; return; }
    r->b = list;
    block *b = &list[r->nblock++];
    *b = (block){.name = w.w[1], .from = at + 1, .to = end, .n = w.n - 2};
    for (int i = 2; i < w.n; i++) b->arg[i - 2] = w.w[i];
}

static void add_alias(reader *r, int at) {
    sbp_top *t = r->t;
    words w = split(t, r->line[at]);
    if ((w.n != 4 && w.n != 6) || strcmp(w.w[2], "=") || (w.n == 6 && strcmp(w.w[4], "paired"))) {
        complain(t, at, "gguf FROM = TO [paired HEAD_SIZE]");
        return;
    }
    top_alias *list = sbp_more(t->alias, t->nalias, sizeof *list);
    if (!list) { t->bad = 1; return; }
    t->alias = list;
    list[t->nalias++] = (top_alias){w.w[1], w.w[3], w.n == 6 ? w.w[5] : NULL};
}

/* One line outside the blocks; returns the last line it has dealt with. */
static int top_line(reader *r, int at) {
    sbp_top *t = r->t;
    const char *l = r->line[at];
    if (!split(t, l).n) return at;
    if (is(l, "block") || is(l, "program")) {
        int end = closing(r, at);
        if (end < 0) { complain(t, at, "no end"); return at; }
        if (is(l, "block")) add_block(r, at, end);
        else r->prog = at;
        return end;
    }
    if (is(l, "size")) add_size(r, at);
    else if (is(l, "gguf")) add_alias(r, at);
    else if (is(l, "chat")) add_chat(r, at);
    else if (is(l, "family")) t->family = rest(t, l);
    else if (is(l, "arch")) t->arch = rest(t, l);
    else if (is(l, "stop")) t->stop = rest(t, l);
    else complain(t, at, "unknown line: %s", l);
    return at;
}

static void read_lines(reader *r, const char *text) {
    for (const char *p = text; *p && !r->t->bad;) {
        size_t n = strcspn(p, "\n");
        char **list = sbp_more(r->line, r->n, sizeof *list);
        if (!list) { r->t->bad = 1; return; }
        r->line = list;
        list[r->n++] = keep(r->t, p, n);
        p += n + (p[n] == '\n');
    }
}

int sbp_top_parse(sbp_top *t, const char *text, top_keys keys) {
    reader r = {.t = t, .prog = -1, .keys = keys};
    static char none[1];
    *t = (sbp_top){.family = none, .arch = none, .stop = none, .tail = -1};
    t->text = keep(t, text, strlen(text));
    read_lines(&r, text);
    for (int i = 0; i < r.n && !t->bad; i++) i = top_line(&r, i);
    if (!t->bad && r.prog < 0) complain(t, r.n, "no program");
    if (!t->bad) expand(&r, (range){r.prog + 1, closing(&r, r.prog), 0, NULL});
    if (!t->bad && !t->nop) complain(t, r.prog, "the program is empty");
    if (t->tail < 0) t->tail = 0;
    free(r.line);
    free(r.b);
    return t->bad ? -1 : 0;
}

void sbp_top_free(sbp_top *t) {
    for (int i = 0; i < t->nown; i++) free(t->own[i]);
    free(t->own); free(t->size); free(t->found); free(t->alias); free(t->op);
    *t = (sbp_top){0};
}

char *sbp_top_read(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); return NULL; }
    const size_t step = 65536;
    char *s = NULL;
    size_t n = 0, k;
    do {
        char *q = realloc(s, n + step + 1);
        if (!q) { fprintf(stderr, "%s: out of memory\n", path); free(s); fclose(f); return NULL; }
        s = q;
        k = fread(s + n, 1, step, f);
        n += k;
    } while (k);
    fclose(f);
    s[n] = 0;
    return s;
}
