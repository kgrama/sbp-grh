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

#include "sbp_talk.h"
#include "sbp_util.h"

#define TOKENS_MAX (1 << 20) /* new tokens, or time steps */

/* n: as given by -n, or -1. batch: prompt tokens to run at once. more: texts
   after the first. */
typedef struct {
    const char *cmd, *model, *text, *noise;
    char **more;
    int n, nmore, chat, batch;
    unsigned seed;
    sbp_sum sum;
} options;

static double seconds(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

static int fail(const char *why) {
    fprintf(stderr, "%s\n", why);
    return -1;
}

/* ---- tokens ---- */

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

/* The ids of the text, for the caller to free; id is NULL if that fails. */
static sbp_ids encode(const sbp_model *m, const options *o) {
    sbp_ids ids = {NULL, 0, 0};
    const char *c = o->chat ? template_of(m) : "%s", *at = c ? strstr(c, "%s") : NULL;
    if (!at) { fail("the model file has no chat line for this tokenizer"); return ids; }
    size_t len = strlen(c) + strlen(o->text) + 2;
    double first = sbp_top_eval(&m->top, "bos");
    if (len > INT32_MAX) { fail("the text is too long"); return ids; }
    char *t = sbp_grab(len, 1);
    ids = (sbp_ids){sbp_grab(len, sizeof *ids.id), 0, (int)len};
    if (t) snprintf(t, len, "%.*s%s%s", (int)(at - c), c, o->text, at + 2);
    if (ids.id && first >= 0) ids.id[ids.n++] = (int32_t)first;
    if (!t || !ids.id || sbp_tok_encode(&m->tok, t, &ids)) { free(ids.id); ids.id = NULL; }
    free(t);
    return ids;
}

static int stops(const sbp_model *m, int id) {
    char word[64];
    if (id == sbp_top_eval(&m->top, "eos")) return 1;
    for (const char *p = m->top.stop; *p; p += strspn(p, " \t")) {
        size_t k = strcspn(p, " \t");
        snprintf(word, sizeof word, "%.*s", (int)(k < 63 ? k : 63), p);
        if (sbp_tok_id(&m->tok, word) == id) return 1;
        p += k;
    }
    return 0;
}

/* Prints a token unless it ends the text. */
static int speak(const sbp_model *m, int32_t id) {
    char piece[SBP_TOKEN_BYTES];
    if (stops(m, id)) return 0;
    fwrite(piece, 1, (size_t)sbp_tok_decode(&m->tok, id, piece), stdout);
    fflush(stdout);
    return 1;
}

/* Greedy: the token of the largest logit each time, want of them at most.
   Returns how many were printed, or -1. */
static int answer(sbp_tree *t, int want) {
    int made = 0;
    while (made < want) {
        const sbp_reg *y = sbp_engine_out(t->e);
        int32_t id = sbp_largest(y->v, y->c);
        if (!speak(t->e->m, id)) break;
        if (++made < want && sbp_tree_add(t, &id, 1)) return -1;
    }
    printf("\n");
    fflush(stdout);
    return made;
}

/* One text and what follows it. */
static int run_text(sbp_tree *t, sbp_ids ids, int want) {
    double t0 = seconds(), t1;
    int had = sbp_tree_text(t, ids.id, ids.n);
    if (had < 0) return -1;
    t1 = seconds();
    int made = answer(t, want);
    if (made < 0) return -1;
    if (had) fprintf(stderr, "%d prompt tokens had run before\n", had);
    fprintf(stderr, "prompt %d tokens in %.2f s; %d new tokens in %.2f s\n", ids.n, t1 - t0, made, seconds() - t1);
    return 0;
}

/* The ids of every text, and the most one has; -1 if a text has none. */
static int encode_all(const sbp_model *m, const options *o, sbp_ids *ids) {
    int longest = 0;
    for (int i = 0; i <= o->nmore; i++) {
        options one = *o;
        if (i) one.text = o->more[i - 1];
        ids[i] = encode(m, &one);
        if (!ids[i].id) return -1;
        if (!ids[i].n) return fail("empty prompt");
        if (ids[i].n > longest) longest = ids[i].n;
    }
    return longest;
}

/* All texts on one engine, so that a later one finds the rows of an earlier. */
static int run(const sbp_model *m, const options *o) {
    int want = o->n < 0 ? 64 : o->n;
    sbp_engine e = {0};
    sbp_tree t = {0};
    sbp_ids *ids = sbp_grab((size_t)o->nmore + 1, sizeof *ids);
    int longest = ids ? encode_all(m, o, ids) : -1;
    int bad = longest < 0 || sbp_engine_open(&e, m, (sbp_setup){longest + want, o->sum, o->batch, 0, 0, 0})
              || sbp_tree_open(&t, &e, 8 * (int64_t)e.cap);
    for (int i = 0; i <= o->nmore && !bad; i++) bad = run_text(&t, ids[i], want);
    sbp_tree_close(&t);
    sbp_engine_close(&e);
    for (int i = 0; ids && i <= o->nmore; i++) free(ids[i].id);
    free(ids);
    return bad != 0;
}

typedef struct { sbp_ids ids; int64_t sum; } scored;

/* Runs token i and prints the next one, the largest logit's token, and minus
   the log probability of the next one in nepers. Adds that, in codes, to the sum. */
static int score_one(sbp_engine *e, scored *s, int i) {
    const sbp_reg *y = sbp_engine_out(e);
    e->token = s->ids.id[i];
    e->pos = i;
    if (sbp_engine_run(e, 1)) return -1;
    int top = sbp_largest(y->v, y->c), next = s->ids.id[i + 1];
    if (next >= y->c) return fail("the model has no logit for a token of the text");
    if (sbp_logsoft(sbp_put(1, 0), y->v, y->c)) return -1;
    s->sum -= sbp_log(y->v[next]);
    printf("%d %d %.4f\n", next, top, -sbp_log(y->v[next]) / 2048.0);
    return 0;
}

static int score(const sbp_model *m, const options *o) {
    sbp_engine e = {0};
    scored s = {encode(m, o), 0};
    if (o->n >= 0 && s.ids.n > o->n) s.ids.n = o->n;
    int bad = !s.ids.id || (s.ids.n < 2 && fail("two tokens are needed"))
              || sbp_engine_open(&e, m, (sbp_setup){s.ids.n, o->sum, 1, 0, 1, 0});
    double t0 = seconds();
    for (int i = 0; i + 1 < s.ids.n && !bad; i++) bad = score_one(&e, &s, i);
    if (!bad)
        fprintf(stderr, "%d tokens, mean loss %.4f nepers, %.2f s\n", s.ids.n - 1, (double)s.sum / 2048.0 / (s.ids.n - 1), seconds() - t0);
    sbp_engine_close(&e);
    free(s.ids.id);
    return bad != 0;
}

static int tokens(const sbp_model *m, const options *o) {
    sbp_ids ids = encode(m, o);
    for (int i = 0; ids.id && i < ids.n; i++) printf("%d%c", ids.id[i], i + 1 < ids.n ? ' ' : '\n');
    free(ids.id);
    return !ids.id;
}

/* ---- images ---- */

static size_t words_of(const sbp_reg *r) { return (size_t)sbp_rows(r) * r->c; }

static double uniform(uint64_t *s) { /* splitmix64 */
    uint64_t z = (*s += 0x9E3779B97F4A7C15u);
    z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9u;
    z = (z ^ z >> 27) * 0x94D049BB133111EBu;
    return ((double)((z ^ z >> 31) >> 11) + 0.5) / 9007199254740992.0;
}

/* Normal noise from the seed, or h * w * c floats from a file. */
static int noise(const options *o, sbp_pos *x, size_t n) {
    uint64_t s = o->seed;
    int bad = 0;
    FILE *f = o->noise ? fopen(o->noise, "rb") : NULL;
    if (o->noise && !f) { perror(o->noise); return -1; }
    for (size_t i = 0; i < n && !bad; i++) {
        float v;
        if (!f) v = (float)(sqrt(-2 * log(uniform(&s))) * cos(2 * M_PI * uniform(&s)));
        else if (fread(&v, sizeof v, 1, f) != 1) { bad = fail("the noise file is too short"); break; }
        x[i] = sbp_to_word(v);
    }
    if (f) fclose(f);
    return bad;
}

/* A .f32 name gets the raw floats, any other a PPM or PGM picture. */
static int write_image(const char *path, const sbp_reg *r) {
    size_t n = strlen(path);
    int raw = n > 4 && !strcmp(path + n - 4, ".f32");
    if (!raw && r->c != 1 && r->c != 3) return fail("the image has neither 1 nor 3 channels: give a .f32 name");
    FILE *f = fopen(path, "wb");
    if (!f) { perror(path); return -1; }
    if (!raw) fprintf(f, "P%d\n%d %d\n255\n", r->c == 3 ? 6 : 5, r->w, r->h);
    for (size_t i = 0; i < words_of(r); i++) {
        float v = (float)sbp_to_double(r->v[i]);
        if (raw) fwrite(&v, sizeof v, 1, f);
        else fputc((int)lround(fmin(fmax((v + 1) * 127.5, 0), 255)), f);
    }
    int bad = ferror(f);
    return fclose(f) || bad ? fail("the image was not written") : 0;
}

/* The noise schedule's sizes from the model file. */
typedef struct { double total, b0, b1; } schedule;

static double alpha_bar(schedule s, int t) {
    double a = 1;
    for (int i = 0; i <= t; i++) a *= 1 - (s.b0 + (s.b1 - s.b0) * i / (s.total - 1));
    return a;
}

/* Opens the engine and puts noise in its sample. */
static int open_image(sbp_engine *e, const sbp_model *m, const options *o) {
    if (sbp_engine_open(e, m, (sbp_setup){1, o->sum, 1, 0, 0, 0})) return -1;
    const sbp_reg *r = sbp_engine_sample(e);
    if (!r) return fail("the program has no image line");
    sbp_pos *x = sbp_grab(words_of(r), sizeof *x);
    e->image = x;
    return x ? noise(o, x, words_of(r)) : -1;
}

static void close_image(sbp_engine *e) {
    free((sbp_pos *)e->image);
    sbp_engine_close(e);
}

/* One step of DDIM without noise, from time t to u or to the picture if u is
   below 0: axpby of the sample and the network's output (P12F ddim_real). */
static int draw_step(sbp_engine *e, schedule s, const int time[2]) {
    sbp_pos *x = (sbp_pos *)e->image;
    const sbp_reg *y = sbp_engine_out(e);
    double a = alpha_bar(s, time[0]), b = time[1] < 0 ? 1 : alpha_bar(s, time[1]);
    sbp_pos k[2] = {sbp_to_word(sqrt(b / a)), sbp_to_word(sqrt(1 - b) - sqrt(b * (1 - a) / a))};
    e->time = time[0];
    if (sbp_engine_run(e, 1)) return -1;
    for (size_t i = 0; i < words_of(y); i++) x[i] = sbp_axpby(k, x[i], y->v[i]);
    return 0;
}

static int draw(const sbp_model *m, const options *o) {
    sbp_engine e = {0};
    schedule s = {sbp_top_eval(&m->top, "train_steps"), sbp_top_eval(&m->top, "beta_start"), sbp_top_eval(&m->top, "beta_end")};
    int steps = o->n < 0 ? 20 : o->n;
    if (!(s.total > 1 && s.total <= TOKENS_MAX) || isnan(alpha_bar(s, 0)) || steps < 1 || steps > s.total)
        return fail("needs sizes train_steps, beta_start and beta_end, and 1 to train_steps steps"), 1;
    int bad = open_image(&e, m, o), gap = (int)s.total / steps;
    if (!bad && words_of(sbp_engine_sample(&e)) != words_of(sbp_engine_out(&e)))
        bad = fail("the program's output is not the size of its image");
    double t0 = seconds();
    for (int i = steps - 1; i >= 0 && !bad; i--) {
        bad = draw_step(&e, s, (int[]){i * gap, (i - 1) * gap});
        fprintf(stderr, "\rstep %d of %d", steps - i, steps);
    }
    if (!bad) {
        sbp_reg r = *sbp_engine_sample(&e);
        r.v = (sbp_pos *)e.image;
        fprintf(stderr, "\n%d steps in %.2f s\n", steps, seconds() - t0);
        bad = write_image(o->text, &r);
    }
    close_image(&e);
    return bad != 0;
}

/* The network once: the noise file and a time in, its output out. */
static int once(const sbp_model *m, const options *o) {
    sbp_engine e = {0};
    int bad = open_image(&e, m, o);
    e.time = o->n < 0 ? 0 : o->n;
    if (!bad) bad = sbp_engine_run(&e, 1) || write_image(o->text, sbp_engine_out(&e));
    close_image(&e);
    return bad != 0;
}

static int show(const sbp_model *m, const options *o) {
    sbp_engine e;
    if (sbp_engine_open(&e, m, (sbp_setup){1, o->sum, 1, 0, 0, 0})) return 1;
    sbp_engine_show(&e);
    sbp_engine_close(&e);
    return 0;
}

/* ---- commands ---- */

typedef struct { const char *name, *family, *help; int (*run)(const sbp_model *, const options *); } command;
static const command COMMANDS[] = {
    {"run", "tokens", "<text> ..   greedy text after each prompt; -n tokens, --chat, --batch prompt tokens at once", run},
    {"score", "tokens", "<text>   loss of each token; -n tokens", score},
    {"tokens", "tokens", "<text>  ids of the text", tokens},
    {"draw", "image", "<out.ppm | out.f32>   a picture; -n steps, --seed n or --noise in.f32", draw},
    {"once", "image", "<out.f32>   the network once; -n time, --noise in.f32", once},
    {"show", "", "           the program with its shapes", show}};

static int usage(const char *name) {
    fprintf(stderr, "usage: %s <command> <model.sbp> ...\n", name);
    for (size_t i = 0; i < sizeof COMMANDS / sizeof *COMMANDS; i++)
        fprintf(stderr, "  %s %s\n", COMMANDS[i].name, COMMANDS[i].help);
    fprintf(stderr, "  --mirror   SBP8 rows: sum about the sign mirror over the delta line (P12I), not by the word add (P12B1).\n"
                    "             SBP4 rows are always summed about the sign mirror (P12K).\n");
    return 2;
}

static int count_arg(const char *s, int *n) {
    char *end;
    long v = strtol(s, &end, 10);
    if (!*s || *end || v < 0 || v > TOKENS_MAX) return -1;
    *n = (int)v;
    return 0;
}

static int parse(int argc, char **argv, options *o) {
    *o = (options){.cmd = argc > 1 ? argv[1] : "", .model = argc > 2 ? argv[2] : "", .n = -1, .seed = 1, .batch = 64};
    int i = 3;
    if (argc < 3) return -1;
    if (strcmp(o->cmd, "show")) {
        if (argc < 4) return -1;
        o->text = argv[i++];
        o->more = argv + i;
        while (!strcmp(o->cmd, "run") && i < argc && argv[i][0] != '-') { i++; o->nmore++; }
    }
    for (; i < argc; i++) {
        if (!strcmp(argv[i], "-n") && i + 1 < argc) { if (count_arg(argv[++i], &o->n)) return -1; }
        else if (!strcmp(argv[i], "--batch") && i + 1 < argc) { if (count_arg(argv[++i], &o->batch)) return -1; }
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
