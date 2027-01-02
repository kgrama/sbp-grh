/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Texts on an engine, and the rows of keys and values that they share (P12M). */
#ifndef SBP_TALK_H
#define SBP_TALK_H
#include "sbp_engine.h"

/* The engine holds the rows of one text, id[0..n). The rows of earlier texts
   are in the tree: below a token are those that followed it, next to it the
   others that could have stood there. A text longer than a window of attention
   has lost its first rows, and a shortconv or scan has no rows at all: such a
   text is not put in the tree. */
typedef struct sbp_leaf sbp_leaf;
typedef struct {
    sbp_engine *e;
    int32_t *id;
    int n, whole;       /* tokens now, and tokens until a window loses one */
    int running;        /* a component has a state without rows */
    sbp_leaf *root;
    size_t bytes;       /* of a token's rows */
    int64_t held, most; /* tokens in the tree, and the most it may hold */
} sbp_tree;

/* An engine without tokens yet. 0, or -1 with a message. The engine must stay
   open longer than the tree. */
int sbp_tree_open(sbp_tree *t, sbp_engine *e, int64_t most);
void sbp_tree_close(sbp_tree *t);
/* Makes ids the engine's text, running only the tokens whose rows neither the
   engine nor the tree has; the last one always runs, and its output is the
   engine's. Returns how many did not run, or -1 with a message. */
int sbp_tree_text(sbp_tree *t, const int32_t *id, int n);
/* Runs n more tokens, with the output of the last. 0, or -1 with a message. */
int sbp_tree_add(sbp_tree *t, const int32_t *id, int n);
#endif
