/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* The rows of keys and values that texts share (tree of P12M). Attention reads
   the engine's own memory; rows go to the tree when the text changes, and come
   back from it when a text begins like an earlier one. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sbp_pass.h"
#include "sbp_talk.h"
#include "sbp_util.h"

struct sbp_leaf { int32_t id; sbp_leaf *below, *beside; uint8_t rows[]; };

/* ---- leaves ---- */

static sbp_leaf *look(sbp_leaf *l, int32_t id) {
    while (l && l->id != id) l = l->beside;
    return l;
}

/* What is below a leaf goes in front of what is beside it: no stack is needed. */
static void drop_leaves(sbp_tree *t) {
    for (sbp_leaf *l = t->root, *next; l; l = next) {
        next = l->beside;
        if (l->below) {
            sbp_leaf *end = l->below;
            while (end->beside) end = end->beside;
            end->beside = next;
            next = l->below;
        }
        free(l);
    }
    t->root = NULL;
    t->held = 0;
}

/* Whether the engine still has the rows of all its tokens. */
static int has_rows(const sbp_tree *t) { return !t->running && t->n <= t->whole; }

/* The rows of token i of the text, from the engine to at or back. */
static void carry(const sbp_tree *t, int i, uint8_t *at, int back) {
    for (int k = 0; k < t->e->n; k++) at += sbp_memory_carry(&t->e->node[k], i, at, back);
}

/* insert: the engine's text goes into the tree. */
static int keep(sbp_tree *t) {
    sbp_leaf **at = &t->root;
    if (!has_rows(t) || t->n > t->most) return 0;
    if (t->held + t->n > t->most) drop_leaves(t);
    for (int i = 0; i < t->n; i++) {
        sbp_leaf *l = look(*at, t->id[i]);
        if (!l) {
            if (!(l = sbp_grab(1, sizeof *l + t->bytes))) return -1;
            l->id = t->id[i];
            l->beside = *at;
            carry(t, i, l->rows, 0);
            *at = l;
            t->held++;
        }
        at = &l->below;
    }
    return 0;
}

/* fetch: the rows of s that the tree has go to the engine, which has the first
   n of them. Returns how many it has then. */
static int fetch(sbp_tree *t, sbp_span s, int n) {
    sbp_leaf *l = t->root;
    for (int i = 0; i < s.n && i < t->whole && (l = look(l, s.id[i])); i++, l = l->below) {
        if (i < n) continue;
        carry(t, i, l->rows, 1);
        n = i + 1;
    }
    return n;
}

/* ---- texts ---- */

int sbp_tree_open(sbp_tree *t, sbp_engine *e, int64_t most) {
    *t = (sbp_tree){.e = e, .whole = e->cap, .most = most, .id = sbp_grab((size_t)e->cap, sizeof *t->id)};
    for (int i = 0; i < e->n; i++) {
        int kept = sbp_memory_kept(e, &e->node[i]);
        if (kept && kept < t->whole) t->whole = kept;
        t->running |= sbp_state_runs(&e->node[i]);
        t->bytes += sbp_memory_carry(&e->node[i], 0, NULL, 0);
    }
    return t->id ? 0 : -1;
}

void sbp_tree_close(sbp_tree *t) {
    drop_leaves(t);
    free(t->id);
    *t = (sbp_tree){0};
}

/* Leaves the engine with the first tokens of s, as many as it or the tree has. */
static int turn_to(sbp_tree *t, sbp_span s) {
    int n = 0;
    while (n < t->n && n < s.n && t->id[n] == s.id[n]) n++;
    if (n < t->n) {
        if (keep(t)) return -1;
        if (!has_rows(t)) n = 0;
        for (int i = 0; i < t->e->n && !n; i++) sbp_state_clear(&t->e->node[i]);
    }
    t->n = t->running ? n : fetch(t, s, n);
    return t->n;
}

/* The tokens of s have just run. */
static int ran(sbp_tree *t, sbp_span s, int bad) {
    if (bad) return -1;
    memcpy(t->id + s.pos, s.id, (size_t)s.n * sizeof *s.id);
    t->n = s.pos + s.n;
    return 0;
}

int sbp_tree_text(sbp_tree *t, const int32_t *id, int n) {
    if (n < 1 || n > t->e->cap) {
        fprintf(stderr, "a text of %d tokens: the engine holds 1 to %d\n", n, t->e->cap);
        return -1;
    }
    int had = turn_to(t, (sbp_span){id, n - 1, 0});
    if (had < 0) return -1;
    memcpy(t->id, id, (size_t)had * sizeof *id);
    sbp_span rest = {id + had, n - had, had};
    return ran(t, rest, sbp_engine_feed(t->e, rest)) ? -1 : had;
}

int sbp_tree_add(sbp_tree *t, const int32_t *id, int n) {
    sbp_span s = {id, n, t->n};
    return ran(t, s, sbp_engine_feed(t->e, s));
}
