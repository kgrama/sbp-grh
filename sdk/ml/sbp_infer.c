/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* sbp_infer — runs a model written by sbp_quant.

   Every value between a component's inputs and outputs is an SBP4, SBP8 or
   SBP16 word, and the arithmetic on them is the Rocq extraction. Floating
   point appears in rotary angles, time embeddings, the noise and the sampler's
   schedule, each turned into words before use, and in printed reports. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "sbp_engine.h"

typedef struct { const char *cmd, *model, *text, *noise; int n, chat; unsigned seed; sbp_sum sum; } options;

static double seconds(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

/* ---- tokens ---- */

/* The order of the positions is the order of the numbers. */
static int largest(const sbp_pos *x, int n) {
    int best = 0;
    for (int i = 1; i < n; i++)
        if (x[best].at < x[i].at) best = i;
    return best;
}

/* The chat template whose leading token the tokenizer has. */
static const char *template_of(const sbp_model *m) {
    for (int i = 0; i < m->top.nchat; i++) {
        char first[64];
        const char *c = m->top.chat[i], *end = strchr(c, '>');
        snprintf(first, sizeof first, "%.*s", end ? (int)(end - c + 1) : 0, c);
        if (end && sbp_tok_id(&m->tok, first) >= 0 && strstr(c, "%s")) return c;
    }
    return NULL;
}

static int32_t *encode(const sbp_model *m, const options *o, int *n) {
    const char *c = o->chat ? template_of(m) : "%s", *at = c ? strstr(c, "%s") : NULL;
    *n = 0;
    if (!at) { fprintf(stderr, "the model file has no chat line for this tokenizer\n"); return NULL; }
    size_t len = strlen(c) + strlen(o->text) + 1;
    char *t = sbp_grab(len, 1);
    int32_t *ids = sbp_grab(len, sizeof *ids);
    snprintf(t, len, "%.*s%s%s", (int)(at - c), c, o->text, at + 2);
    *n = sbp_tok_encode(&m->tok, t, ids, (int)len);
    free(t);
    return ids;
}

static int stops(const sbp_model *m, int id) {
    char word[64];
    double eos = sbp_top_eval(&m->top, "eos");
    if (id == eos) return 1;
    for (const char *p = m->top.stop; *p; p += strspn(p, " \t")) {
        size_t k = strcspn(p, " \t");
        snprintf(word, sizeof word, "%.*s", (int)k, p);
        if (sbp_tok_id(&m->tok, word) == id) return 1;
        p += k;
    }
    return 0;
}

static const sbp_reg *step(sbp_engine *e, int id, int pos, int want) {
    e->token = id;
    e->pos = pos;
    return sbp_engine_run(e, want);
}

/* Greedy: the token of the largest logit each time. */
static int run(const sbp_model *m, const options *o) {
    int n, made = 0, want = o->n < 0 ? 64 : o->n;
    int32_t *ids = encode(m, o, &n);
    sbp_engine e;
    const sbp_reg *y = NULL;
    if (!n) { fprintf(stderr, "empty prompt\n"); free(ids); return 1; }
    if (sbp_engine_open(&e, m, n + want, o->sum)) { free(ids); return 1; }
    double t0 = seconds();
    for (int i = 0; i < n; i++) y = step(&e, ids[i], i, i == n - 1);
    double t1 = seconds();
    for (; made < want; made++) {
        char piece[1024];
        int id = largest(y->v, y->c);
        if (stops(m, id)) break;
        fwrite(piece, 1, (size_t)sbp_tok_decode(&m->tok, id, piece), stdout);
        fflush(stdout);
        if (made + 1 < want) y = step(&e, id, n + made, 1);
    }
    printf("\n");
    fflush(stdout);
    fprintf(stderr, "prompt %d tokens in %.2f s; %d new tokens in %.2f s\n", n, t1 - t0, made, seconds() - t1);
    sbp_engine_close(&e);
    free(ids);
    return 0;
}

/* Each token after the first, the largest logit's token, and minus the log
   probability in nepers. */
static int score(const sbp_model *m, const options *o) {
    int n;
    int32_t *ids = encode(m, o, &n);
    sbp_engine e;
    if (o->n >= 0 && n > o->n) n = o->n;
    if (n < 2) { fprintf(stderr, "two tokens are needed\n"); free(ids); return 1; }
    if (sbp_engine_open(&e, m, n, o->sum)) { free(ids); return 1; }
    int v = e.node[e.n - 1].out.c;
    int64_t *tmp = sbp_grab((size_t)v, sizeof *tmp), sum = 0;
    double t0 = seconds();
    for (int i = 0; i + 1 < n; i++) {
        sbp_pos *y = step(&e, ids[i], i, 1)->v;
        int top = largest(y, v);
        sbp_logsoft(sbp_put(1, 0), y, v, tmp);
        sum -= sbp_log(y[ids[i + 1]]);
        printf("%d %d %.4f\n", ids[i + 1], top, -sbp_log(y[ids[i + 1]]) / 2048.0);
    }
    fprintf(stderr, "%d tokens, mean loss %.4f nepers, %.2f s\n", n - 1, (double)sum / 2048.0 / (n - 1), seconds() - t0);
    sbp_engine_close(&e);
    free(tmp);
    free(ids);
    return 0;
}

static int tokens(const sbp_model *m, const options *o) {
    int n;
    int32_t *ids = encode(m, o, &n);
    for (int i = 0; i < n; i++) printf("%d%c", ids[i], i + 1 < n ? ' ' : '\n');
    free(ids);
    return 0;
}

/* ---- images ---- */

static double uniform(uint64_t *s) { /* splitmix64 */
    uint64_t z = (*s += 0x9E3779B97F4A7C15u);
    z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9u;
    z = (z ^ z >> 27) * 0x94D049BB133111EBu;
    return ((double)((z ^ z >> 31) >> 11) + 0.5) / 9007199254740992.0;
}

/* Normal noise from the seed, or h * w * c floats from a file. */
static int noise(const options *o, sbp_pos *x, int n) {
    uint64_t s = o->seed;
    FILE *f = o->noise ? fopen(o->noise, "rb") : NULL;
    if (o->noise && !f) { perror(o->noise); return -1; }
    for (int i = 0; i < n; i++) {
        float v;
        if (!f) v = (float)(sqrt(-2 * log(uniform(&s))) * cos(2 * M_PI * uniform(&s)));
        else if (fread(&v, sizeof v, 1, f) != 1) { fprintf(stderr, "%s is too short\n", o->noise); fclose(f); return -1; }
        x[i] = sbp_to_word(v);
    }
    if (f) fclose(f);
    return 0;
}

/* A .f32 name gets the raw floats, any other a PPM or PGM picture. */
static int write_image(const char *path, const sbp_reg *r, const sbp_pos *x) {
    FILE *f = fopen(path, "wb");
    size_t n = strlen(path);
    int raw = n > 4 && !strcmp(path + n - 4, ".f32");
    if (!f) { perror(path); return 1; }
    if (!raw && r->c != 1 && r->c != 3) { fprintf(stderr, "%d channels: give a .f32 name\n", r->c); fclose(f); return 1; }
    if (!raw) fprintf(f, "P%d\n%d %d\n255\n", r->c == 3 ? 6 : 5, r->w, r->h);
    for (int i = 0; i < sbp_rows(r) * r->c; i++) {
        float v = (float)sbp_to_double(x[i]);
        if (raw) fwrite(&v, sizeof v, 1, f);
        else fputc((int)lround(fmin(fmax((v + 1) * 127.5, 0), 255)), f);
    }
    return fclose(f) != 0;
}

static double alpha_bar(const sbp_model *m, int t) {
    double total = sbp_top_eval(&m->top, "train_steps"), a = 1;
    double b0 = sbp_top_eval(&m->top, "beta_start"), b1 = sbp_top_eval(&m->top, "beta_end");
    for (int i = 0; i <= t; i++) a *= 1 - (b0 + (b1 - b0) * i / (total - 1));
    return a;
}

/* DDIM without noise: each step is axpby of the sample and the network's
   output (P12F ddim_real). */
static int draw(const sbp_model *m, const options *o) {
    sbp_engine e;
    int steps = o->n < 0 ? 20 : o->n;
    double total = sbp_top_eval(&m->top, "train_steps");
    if (!(total > 1) || isnan(alpha_bar(m, 0)) || steps < 1 || steps > total) {
        fprintf(stderr, "needs sizes train_steps, beta_start and beta_end, and 1 to train_steps steps\n");
        return 1;
    }
    if (sbp_engine_open(&e, m, 1, o->sum)) return 1;
    const sbp_reg *y = &e.node[e.n - 1].out;
    int n = sbp_rows(y) * y->c, gap = (int)total / steps;
    sbp_pos *x = sbp_grab((size_t)n, sizeof *x);
    int bad = noise(o, x, n);
    double t0 = seconds();
    for (int i = steps - 1; i >= 0 && !bad; i--) {
        double a = alpha_bar(m, i * gap), b = i ? alpha_bar(m, (i - 1) * gap) : 1;
        sbp_pos k1 = sbp_to_word(sqrt(b / a)), k2 = sbp_to_word(sqrt(1 - b) - sqrt(b * (1 - a) / a));
        e.time = i * gap;
        e.image = x;
        sbp_engine_run(&e, 1);
        for (int k = 0; k < n; k++) x[k] = sbp_axpby(k1, k2, x[k], y->v[k]);
        fprintf(stderr, "\rstep %d of %d", steps - i, steps);
    }
    if (!bad) fprintf(stderr, "\n%d steps in %.2f s\n", steps, seconds() - t0);
    bad = bad || write_image(o->text, y, x);
    free(x);
    sbp_engine_close(&e);
    return bad ? 1 : 0;
}

/* The network once: the noise file and a time in, its output out. */
static int once(const sbp_model *m, const options *o) {
    sbp_engine e;
    if (sbp_engine_open(&e, m, 1, o->sum)) return 1;
    const sbp_reg *y = &e.node[e.n - 1].out;
    int n = sbp_rows(y) * y->c;
    sbp_pos *x = sbp_grab((size_t)n, sizeof *x);
    int bad = noise(o, x, n);
    e.time = o->n < 0 ? 0 : o->n;
    e.image = x;
    if (!bad) bad = write_image(o->text, y, sbp_engine_run(&e, 1)->v);
    free(x);
    sbp_engine_close(&e);
    return bad ? 1 : 0;
}

static int show(const sbp_model *m, const options *o) {
    sbp_engine e;
    if (sbp_engine_open(&e, m, 1, o->sum)) return 1;
    sbp_engine_show(&e);
    sbp_engine_close(&e);
    return 0;
}

/* ---- commands ---- */

typedef struct { const char *name, *family, *help; int (*run)(const sbp_model *, const options *); } command;
static const command COMMANDS[] = {
    {"run", "tokens", "<text>     greedy text after the prompt; -n tokens, --chat", run},
    {"score", "tokens", "<text>   loss of each token; -n tokens", score},
    {"tokens", "tokens", "<text>  ids of the text", tokens},
    {"draw", "image", "<out.ppm | out.f32>   a picture; -n steps, --seed n or --noise in.f32", draw},
    {"once", "image", "<out.f32>   the network once; -n time, --noise in.f32", once},
    {"show", "", "           the program with its shapes", show}};

static int usage(const char *name) {
    fprintf(stderr, "usage: %s <command> <model.sbp> ...\n", name);
    for (size_t i = 0; i < sizeof COMMANDS / sizeof *COMMANDS; i++)
        fprintf(stderr, "  %s %s\n", COMMANDS[i].name, COMMANDS[i].help);
    fprintf(stderr, "  --mirror   sum about the sign mirror over the delta line (P12I) in place of the word add (P12B1)\n");
    return 2;
}

static int parse(int argc, char **argv, options *o) {
    *o = (options){.cmd = argc > 1 ? argv[1] : "", .model = argc > 2 ? argv[2] : "", .n = -1, .seed = 1};
    int i = 3;
    if (argc < 3) return -1;
    if (strcmp(o->cmd, "show")) {
        if (argc < 4) return -1;
        o->text = argv[i++];
    }
    for (; i < argc; i++) {
        if (!strcmp(argv[i], "-n") && i + 1 < argc) o->n = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--seed") && i + 1 < argc) o->seed = (unsigned)strtoul(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--noise") && i + 1 < argc) o->noise = argv[++i];
        else if (!strcmp(argv[i], "--chat")) o->chat = 1;
        else if (!strcmp(argv[i], "--mirror")) o->sum = SBP_SUM_MIRROR;
        else return -1;
    }
    return 0;
}

int main(int argc, char **argv) {
    options o;
    const command *c = NULL;
    if (parse(argc, argv, &o)) return usage(argv[0]);
    for (size_t i = 0; i < sizeof COMMANDS / sizeof *COMMANDS; i++)
        if (!strcmp(COMMANDS[i].name, o.cmd)) c = &COMMANDS[i];
    if (!c) return usage(argv[0]);
    sbp_model m;
    sbp_ops_init();
    if (sbp_model_load(&m, o.model)) return 1;
    int r = 1;
    if (*c->family && strcmp(c->family, m.top.family))
        fprintf(stderr, "%s is for models of family %s; this one is %s\n", o.cmd, c->family, m.top.family);
    else r = c->run(&m, &o);
    sbp_model_free(&m);
    return r;
}
