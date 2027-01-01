/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
#include "sbp_top.h"

#include <ctype.h>
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Names bound by a block call or a repeat; inner scopes first. */
typedef struct scope { const struct scope *up; int n; const char *name[TOP_ARGS], *val[TOP_ARGS]; } scope;
typedef struct { const char *name; int from, to, n; char *arg[TOP_ARGS]; } block;
typedef struct { char **line; int n, nblock; block *b; } source;

static void complain(sbp_top *t, int line, const char *fmt, ...) {
    va_list a;
    va_start(a, fmt);
    fprintf(stderr, "model file, line %d: ", line + 1);
    vfprintf(stderr, fmt, a);
    fputc('\n', stderr);
    va_end(a);
    t->bad = 1;
}

static void *more(void *p, int n, size_t size) {
    if (n & (n - 1)) return p; /* room is always a power of two */
    void *q = realloc(p, (size_t)(n ? 2 * n : 1) * size);
    if (!q) { fprintf(stderr, "out of memory\n"); exit(1); }
    return q;
}

static char *keep(sbp_top *t, const char *s, size_t n) {
    char *d = malloc(n + 1);
    if (!d) { fprintf(stderr, "out of memory\n"); exit(1); }
    memcpy(d, s, n);
    d[n] = 0;
    t->own = more(t->own, t->nown, sizeof *t->own);
    return t->own[t->nown++] = d;
}

/* ---- expressions: + - * / ( ), numbers, names ---- */

typedef struct { const sbp_top *t; const scope *s; const char *p; } expr;

static double sum(expr *e);

static double named(const expr *e, const char *name, size_t n) {
    for (const scope *s = e->s; s; s = s->up)
        for (int i = 0; i < s->n; i++)
            if (strlen(s->name[i]) == n && !memcmp(s->name[i], name, n)) {
                char *end;
                double v = strtod(s->val[i], &end);
                return *s->val[i] && !*end ? v : NAN;
            }
    for (int i = 0; i < e->t->nsize; i++)
        if (strlen(e->t->size[i].name) == n && !memcmp(e->t->size[i].name, name, n))
            return e->t->size[i].val;
    return NAN;
}

static double atom(expr *e) {
    while (*e->p == ' ') e->p++;
    if (*e->p == '-') { e->p++; return -atom(e); }
    if (*e->p == '(') {
        e->p++;
        double v = sum(e);
        if (*e->p != ')') return NAN;
        e->p++;
        return v;
    }
    if (isdigit((unsigned char)*e->p) || *e->p == '.') {
        char *end;
        double v = strtod(e->p, &end);
        e->p = end;
        return v;
    }
    const char *q = e->p;
    while (isalnum((unsigned char)*q) || *q == '_') q++;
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
    expr e = {t, s, text};
    double v = sum(&e);
    return *e.p ? NAN : v;
}

double sbp_top_eval(const sbp_top *t, const char *text) { return eval(t, NULL, text); }

/* ---- lines ---- */

/* Words of a line, a # word and the rest left out. */
static int split(sbp_top *t, const char *line, char **w, int cap) {
    int n = 0;
    for (const char *p = line;;) {
        while (isspace((unsigned char)*p)) p++;
        if (!*p || *p == '#') return n;
        const char *q = p;
        int depth = 0;
        while (*q && (depth || !isspace((unsigned char)*q))) { depth += (*q == '{') - (*q == '}'); q++; }
        if (n == cap) return cap + 1;
        w[n++] = keep(t, p, (size_t)(q - p));
        p = q;
    }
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
static int closing(const source *s, int from) {
    int depth = 1;
    for (int i = from + 1; i < s->n; i++) {
        depth += is(s->line[i], "repeat") || is(s->line[i], "block") || is(s->line[i], "program");
        depth -= is(s->line[i], "end");
        if (!depth) return i;
    }
    return -1;
}

/* Puts the value of each {..} in its place. */
static char *fill(sbp_top *t, const scope *s, const char *w, int line) {
    char out[1024], in[256];
    size_t n = 0;
    while (*w && n < sizeof out - 300) {
        const char *end = *w == '{' ? strchr(w, '}') : NULL;
        if (!end) { out[n++] = *w++; continue; }
        size_t len = (size_t)(end - w - 1);
        if (len >= sizeof in) { complain(t, line, "too long: %s", w); break; }
        memcpy(in, w + 1, len);
        in[len] = 0;
        const char *val = NULL;
        for (const scope *k = s; k && !val; k = k->up)
            for (int i = 0; i < k->n && !val; i++)
                if (!strcmp(k->name[i], in)) val = k->val[i];
        double v = val ? 0 : eval(t, s, in);
        if (!val && (isnan(v) || v != floor(v))) complain(t, line, "{%s} is not a whole number", in);
        n += (size_t)(val ? snprintf(out + n, 256, "%s", val) : snprintf(out + n, 256, "%.0f", v));
        w = end + 1;
    }
    return keep(t, out, n);
}

/* ---- the program ---- */

static void expand(sbp_top *t, const source *src, int from, int to, const scope *s, int depth);

static void call(sbp_top *t, const source *src, const block *b, char **w, int n, const scope *s,
                 int line, int depth) {
    if (n - 1 != b->n) {
        complain(t, line, "%s takes %d arguments, not %d", b->name, b->n, n - 1);
        return;
    }
    scope in = {.up = s, .n = b->n};
    for (int i = 0; i < b->n; i++) { in.name[i] = b->arg[i]; in.val[i] = w[i + 1]; }
    expand(t, src, b->from, b->to, &in, depth + 1);
}

static int repeat(sbp_top *t, const source *src, char **w, int n, const scope *s, int line, int depth) {
    int end = closing(src, line);
    double count = n == 3 ? eval(t, s, w[2]) : NAN;
    if (end < 0 || !(count >= 0) || count > 10000) {
        complain(t, line, "repeat NAME COUNT .. end, the count a known number");
        return end < 0 ? src->n : end;
    }
    for (int i = 0; i < count && !t->bad; i++) {
        char num[16];
        snprintf(num, sizeof num, "%d", i);
        scope in = {.up = s, .n = 1, .name = {w[1]}, .val = {num}};
        expand(t, src, line + 1, end, &in, depth + 1);
    }
    return end;
}

static void add_op(sbp_top *t, char **w, int n, int line) {
    if (n < 3 || strcmp(w[1], "=")) {
        complain(t, line, "no block %s, and not OUT = COMPONENT ..", w[0]);
        return;
    }
    t->op = more(t->op, t->nop, sizeof *t->op);
    top_op *o = &t->op[t->nop++];
    *o = (top_op){.line = line, .n = n - 2, .out = w[0]};
    for (int i = 2; i < n; i++) o->arg[i - 2] = w[i];
}

static void expand(sbp_top *t, const source *src, int from, int to, const scope *s, int depth) {
    if (depth > 32) { complain(t, from, "blocks are nested too deep"); return; }
    for (int i = from; i < to && !t->bad; i++) {
        char *w[TOP_ARGS + 2];
        int n = split(t, src->line[i], w, TOP_ARGS);
        if (n > TOP_ARGS) { complain(t, i, "too many words"); return; }
        if (!n) continue;
        for (int k = 0; k < n; k++) w[k] = fill(t, s, w[k], i);
        if (t->bad) return;
        if (!strcmp(w[0], "repeat")) { i = repeat(t, src, w, n, s, i, depth); continue; }
        if (!strcmp(w[0], "output") && n == 1) { t->tail = t->nop; continue; }
        const block *b = NULL;
        for (int k = 0; k < src->nblock; k++)
            if (!strcmp(src->b[k].name, w[0])) b = &src->b[k];
        if (b) call(t, src, b, w, n, s, i, depth);
        else add_op(t, w, n, i);
    }
}

/* ---- the other lines ---- */

/* size NAME = A | B */
static void add_size(sbp_top *t, const char *line, int at, top_keys keys) {
    char *text = rest(t, line), *eq = strchr(text, '='), *save = NULL;
    if (!eq) { complain(t, at, "size NAME = KEY | EXPRESSION"); return; }
    char *name = strtok(keep(t, text, (size_t)(eq - text)), " \t");
    char *note = strchr(eq, '#');
    if (note) *note = 0;
    double v = NAN;
    for (char *a = strtok_r(eq + 1, "|", &save); a && isnan(v); a = strtok_r(NULL, "|", &save)) {
        char *w[2];
        int n = split(t, a, w, 2);
        if (n == 1 && keys.find(keys.ctx, w[0], &v)) {
            t->found = more(t->found, t->nfound, sizeof *t->found);
            t->found[t->nfound++] = (top_num){w[0], v};
        } else {
            for (size_t k = strlen(a); k && isspace((unsigned char)a[k - 1]); k--) a[k - 1] = 0;
            v = eval(t, NULL, a);
        }
    }
    if (isnan(v) || !name) { complain(t, at, "the model's config does not give size %s", name ? name : ""); return; }
    t->size = more(t->size, t->nsize, sizeof *t->size);
    t->size[t->nsize++] = (top_num){name, v};
}

static void add_chat(sbp_top *t, const char *line, int at) {
    char *s = rest(t, line), *o = s;
    if (t->nchat == 8) { complain(t, at, "more than 8 chat lines"); return; }
    t->chat[t->nchat++] = s;
    for (const char *p = s; *p; p++) {
        if (p[0] == '\\' && p[1] == 'n') { *o++ = '\n'; p++; }
        else *o++ = *p;
    }
    *o = 0;
}

static void add_block(sbp_top *t, source *src, int at, int end) {
    char *w[TOP_ARGS];
    int n = split(t, src->line[at], w, TOP_ARGS);
    if (n < 2 || n > TOP_ARGS) { complain(t, at, "block NAME ARG .."); return; }
    src->b = more(src->b, src->nblock, sizeof *src->b);
    block *b = &src->b[src->nblock++];
    *b = (block){.name = w[1], .from = at + 1, .to = end, .n = n - 2};
    for (int i = 2; i < n; i++) b->arg[i - 2] = w[i];
}

static void add_alias(sbp_top *t, const char *line, int at) {
    char *w[8];
    int n = split(t, line, w, 8);
    if ((n != 4 && n != 6) || strcmp(w[2], "=") || (n == 6 && strcmp(w[4], "paired"))) {
        complain(t, at, "gguf FROM = TO [paired HEAD_SIZE]");
        return;
    }
    t->alias = more(t->alias, t->nalias, sizeof *t->alias);
    t->alias[t->nalias++] = (top_alias){w[1], w[3], n == 6 ? w[5] : NULL};
}

static void top_line(sbp_top *t, source *src, int *i, int *prog, top_keys keys) {
    const char *l = src->line[*i];
    char *w[1];
    if (!split(t, l, w, 1)) return;
    if (is(l, "block") || is(l, "program")) {
        int end = closing(src, *i);
        if (end < 0) { complain(t, *i, "no end"); return; }
        if (is(l, "block")) add_block(t, src, *i, end);
        else *prog = *i;
        *i = end;
    }
    else if (is(l, "size")) add_size(t, l, *i, keys);
    else if (is(l, "gguf")) add_alias(t, l, *i);
    else if (is(l, "chat")) add_chat(t, l, *i);
    else if (is(l, "family")) t->family = rest(t, l);
    else if (is(l, "arch")) t->arch = rest(t, l);
    else if (is(l, "stop")) t->stop = rest(t, l);
    else complain(t, *i, "unknown line: %s", l);
}

int sbp_top_parse(sbp_top *t, const char *text, top_keys keys) {
    source src = {0};
    int prog = -1;
    *t = (sbp_top){0};
    t->text = keep(t, text, strlen(text));
    t->family = t->arch = t->stop = "";
    for (const char *p = text; *p;) {
        size_t n = strcspn(p, "\n");
        src.line = more(src.line, src.n, sizeof *src.line);
        src.line[src.n++] = keep(t, p, n);
        p += n + (p[n] == '\n');
    }
    for (int i = 0; i < src.n && !t->bad; i++) top_line(t, &src, &i, &prog, keys);
    if (!t->bad && prog < 0) complain(t, src.n, "no program");
    t->tail = -1;
    if (!t->bad) expand(t, &src, prog + 1, closing(&src, prog), NULL, 0);
    if (!t->bad && !t->nop) complain(t, prog, "the program is empty");
    if (t->tail < 0) t->tail = 0;
    free(src.line);
    free(src.b);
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
    char *s = NULL;
    size_t n = 0, k;
    do {
        char *q = realloc(s, n + 65537);
        if (!q) { fprintf(stderr, "out of memory\n"); exit(1); }
        s = q;
        k = fread(s + n, 1, 65536, f);
        n += k;
    } while (k);
    fclose(f);
    s[n] = 0;
    return s;
}
