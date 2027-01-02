/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* The tree and the oracle against a new engine that runs one token at a time
   and the whole last matrix. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../sbp_talk.h"
#include "../sbp_util.h"
#include "test_make.h"

enum { WIDE = 24, WORDS = 101, CAP = 40, GROUPS = (WORDS + 7) / 8 };

#define TEXT_TOP(program, output) "family tokens\narch t\nprogram\nx = embed e\n" program "output\nx = rmsnorm x b\n" output "end\n"
#define PLAIN "y = head x e\n"
#define ROWS "q = linear x w b\nk = rope x 2 100\nv = slice x 12 12\nk = slice k 0 12\na = attend q k v 4 2\nx = add x a\n"
#define WINDOW "a = attend x x x 4 4 1 12\nx = add x a\na = attend x x x 2 2\nx = add x a\n"
#define RUNS "h = shortconv x c b\nx = add x h\na = attend x x x 2 2\nx = add x a\n"

static int make(sbp_model *m, const char *program) {
    if (!EXPECT(!test_model(m, program))) return 0;
    test_weight(m, (sbp_weight){"e", 8, WORDS, WIDE, {0}, NULL, 0}, NULL);
    test_weight(m, (sbp_weight){"w", 4, WIDE, WIDE, {0}, NULL, 0}, NULL);
    test_weight(m, (sbp_weight){"b", 16, WIDE, 1, {0}, NULL, 0}, NULL);
    test_weight(m, (sbp_weight){"s", 16, WORDS, 1, {0}, NULL, 0}, NULL);
    test_weight(m, (sbp_weight){"c", 16, WIDE, 3, {0}, NULL, 0}, NULL);
    return 1;
}

/* Gives m the oracle of e. */
static void add_oracle(sbp_model *m) {
    sbp_pos w[2 * WIDE];
    test_weight(m, (sbp_weight){"oracle e", 4, WORDS, WIDE, {0}, NULL, 0}, NULL);
    const sbp_weight *e = sbp_model_weight(m, "e", 1);
    sbp_weight *o = sbp_model_weight(m, "oracle e", 8);
    for (int r = 0; r < WORDS; r++) {
        sbp_mat_get_row(&e->m, r, w);
        EXPECT(!sbp_mat_set_row(&o->m, r, w));
    }
}

/* The output after each token of a text, one at a time on a new engine. */
static void plain(const sbp_model *m, const int32_t *id, int n, sbp_pos *y) {
    sbp_engine e;
    if (!EXPECT(!sbp_engine_open(&e, m, (sbp_setup){CAP, 0, 1, 0, 1, 0}))) return;
    for (int i = 0; i < n; i++) {
        EXPECT(!sbp_engine_feed(&e, (sbp_span){id + i, 1, i}));
        memcpy(y + i * WORDS, sbp_engine_out(&e)->v, WORDS * sizeof *y);
    }
    sbp_engine_close(&e);
}

/* ---- the tree ---- */

/* A text, and how many of its tokens need not run if rows are kept, if they
   are lost past a window of 12, and if there is a state without rows. */
typedef struct { const char *text; int kept, window, runs; } visit;

static void test_tree(const char *program, int which, int64_t most) {
    static const visit all[] = {
        {"abcdefgh", 0, 0, 0}, {"abcdefghij", 8, 8, 8}, {"abcdxyz", 4, 4, 0}, {"abcdefghijk", 10, 10, 0},
        {"abcdxyzw", 7, 7, 0}, {"abcdxyzw", 7, 7, 0}, {"q", 0, 0, 0}, {"abcdefghijklmnopq", 11, 11, 0},
        {"abcdefghijklmnopqr", 17, 17, 17}, {"abcdefghijklmnoz", 15, 11, 0}, {"abcdefghijklmnopqrs", 18, 11, 0}, {"qa", 1, 1, 0}};
    static sbp_pos want[CAP * WORDS];
    sbp_model m;
    sbp_engine e;
    sbp_tree t;
    if (!make(&m, program)) return;
    EXPECT(!sbp_engine_open(&e, &m, (sbp_setup){CAP, 0, 5, 0, 1, 0}));
    EXPECT(!sbp_tree_open(&t, &e, most));
    for (size_t k = 0; k < sizeof all / sizeof *all; k++) {
        int32_t id[CAP];
        int n = (int)strlen(all[k].text), kept = (int[]){all[k].kept, all[k].window, all[k].runs}[which];
        for (int i = 0; i < n; i++) id[i] = all[k].text[i] - 'a';
        plain(&m, id, n, want);
        /* The last token of every third text is added to it. */
        int had = sbp_tree_text(&t, id, n - (k % 3 == 2));
        if (k % 3 == 2) EXPECT(!sbp_tree_add(&t, id + n - 1, 1));
        EXPECT(k % 3 == 2 ? had >= 0 : most < 1000 ? had >= 0 && had <= kept : had == kept);
        EXPECT(!memcmp(want + (n - 1) * WORDS, sbp_engine_out(&e)->v, WORDS * sizeof *want));
        EXPECT(t.held <= most && t.n == n);
    }
    EXPECT(sbp_tree_text(&t, (int32_t[CAP + 1]){0}, CAP + 1) < 0);
    EXPECT(sbp_tree_text(&t, (int32_t[]){0}, 0) < 0);
    EXPECT(sbp_tree_add(&t, (int32_t[CAP]){0}, CAP));
    sbp_tree_close(&t);
    sbp_engine_close(&e);
    sbp_model_free(&m);
}

/* ---- the oracle ---- */

/* Every group that is not at the low end has the words of the full matrix, and
   there are keep of them. Returns how often the largest word is the same. */
static int test_oracle(const char *program, int keep) {
    static sbp_pos want[CAP * WORDS];
    sbp_model m;
    sbp_engine e;
    int32_t id[CAP];
    int same = 0;
    sbp_pos low = sbp_put(0, SBP_SPAN);
    for (int i = 0; i < CAP; i++) id[i] = i * 31 % WORDS;
    if (!make(&m, program)) return 0;
    add_oracle(&m);
    plain(&m, id, CAP, want);
    EXPECT(!sbp_engine_open(&e, &m, (sbp_setup){CAP, 0, 1, 0, 0, keep}));
    for (int i = 0; i < CAP; i++) {
        int chosen = 0;
        const sbp_pos *full = want + i * WORDS;
        EXPECT(!sbp_engine_feed(&e, (sbp_span){id + i, 1, i}));
        const sbp_pos *y = sbp_engine_out(&e)->v;
        for (int g = 0; g < GROUPS; g++) {
            size_t size = (size_t)(g + 1 < GROUPS ? 8 : WORDS - g * 8) * sizeof *y;
            if (y[g * 8].at == low.at) continue;
            chosen++;
            EXPECT(!memcmp(full + g * 8, y + g * 8, size));
        }
        EXPECT(chosen == (keep && keep < GROUPS ? keep : GROUPS));
        same += sbp_largest(y, WORDS) == sbp_largest(full, WORDS);
    }
    sbp_engine_close(&e);
    sbp_model_free(&m);
    return same;
}

static void test_oracles(const char *program) {
    for (int keep = 0; keep <= GROUPS + 1; keep += 1 + keep / 2) {
        int same = test_oracle(program, keep);
        printf("oracle, %2d of %d groups: same largest word %d of %d\n", keep ? keep : GROUPS, GROUPS, same, CAP);
        EXPECT(same == CAP || (keep && keep < GROUPS / 2));
    }
}

static int opens(const sbp_model *m, int whole) {
    sbp_engine e;
    int bad = sbp_engine_open(&e, m, (sbp_setup){CAP, 0, 1, 0, whole, 0});
    if (!bad) sbp_engine_close(&e);
    return !bad;
}

/* A model without an oracle, or with one of another shape, does not run. */
static void test_needed(void) {
    sbp_model m;
    if (!make(&m, TEXT_TOP(ROWS, PLAIN))) return;
    EXPECT(!opens(&m, 0) && opens(&m, 1));
    test_weight(&m, (sbp_weight){"oracle e", 4, WORDS - 1, WIDE, {0}, NULL, 0}, NULL);
    EXPECT(!opens(&m, 0) && opens(&m, 1));
    sbp_model_free(&m);
    if (!make(&m, TEXT_TOP(ROWS, "y = linear x w\n"))) return;
    EXPECT(opens(&m, 0));
    sbp_model_free(&m);
}

int main(void) {
    static const char *const program[] = {TEXT_TOP(ROWS, PLAIN), TEXT_TOP(WINDOW, PLAIN), TEXT_TOP(RUNS, PLAIN)};
    sbp_ops_init();
    for (int k = 0; k < 3; k++) {
        test_tree(program[k], k, 1000);
        test_tree(program[k], k, 20);
    }
    test_oracles(TEXT_TOP(ROWS, PLAIN));
    test_oracles(TEXT_TOP(ROWS, "y = head x e s\n"));
    test_needed();
    return test_done("talk");
}
