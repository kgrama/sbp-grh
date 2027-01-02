/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Steps of a program that run as one pass over the rows (sbp_fuse.c), and what
   a pass is made of. */
#ifndef SBP_PASS_H
#define SBP_PASS_H
#include "sbp_engine.h"
#include "sbp_line8.h"

/* ---- many operands at once (sbp_gemm.c) ---- */

/* Operands of one length for matrices with the same blocks: as SBP8 in x, and
   for SBP4 also side by side in packs of 16. A last pack of four or more is
   filled up with zeros; fewer than that are in x alone. */
typedef struct { sbp_vec *x; sbp_wide *by; int n, packs, room; } sbp_batch;

/* Room for s.rows operands of up to s.cols entries. 0, or -1 with a message. */
int sbp_batch_open(sbp_batch *b, sbp_shape s);
void sbp_batch_close(sbp_batch *b);
/* The next n operands are for m, and for others with its blocks. */
void sbp_batch_start(sbp_batch *b, const sbp_mat *m, int n);
/* Operands and the zeros that fill a pack. */
static inline int sbp_batch_slots(const sbp_batch *b) { return b->n > b->packs * SBP_WIDE ? b->n : b->packs * SBP_WIDE; }
/* Puts block j of slot i, which is in x or is a zero, in its pack. */
void sbp_batch_put(sbp_batch *b, int i, int j);
/* Group g of m's rows. Word l of operand i is at y[i * step + l]. */
typedef struct { const sbp_mat *m; sbp_sum sum; int g; sbp_pos *y; size_t step; } sbp_rows8;
/* These rows times each operand; y holds the starting words, and head has room
   for a head of each block. */
void sbp_batch_times(const sbp_batch *b, const sbp_rows8 *r, sbp_head *head);

/* ---- rows of components ---- */

/* A rmsnorm or layernorm of row r, counting each of its parts. */
int sbp_norm_row(const sbp_node *n, int r, sbp_pos *y);
/* The word function of a component that bends each entry alone, or NULL. */
typedef sbp_pos (*sbp_bend)(sbp_pos);
sbp_bend sbp_bend_of(const sbp_comp *c);
/* Row r of k ropes that turn by the same angles. A rope whose input has no
   room of its own turns its output in place. */
void sbp_rope_row(const sbp_engine *e, sbp_node *const *n, int k, int r);

/* ---- what components keep between tokens ---- */

/* Tokens an attend keeps rows for; 0 for every other component. */
int sbp_memory_kept(const sbp_engine *e, const sbp_node *n);
/* Copies row r of an attend's keys and values to at, or from there if back.
   Returns the bytes; 0 for every other component. With at NULL it only counts. */
size_t sbp_memory_carry(const sbp_node *n, int r, uint8_t *at, int back);
/* Whether a component has a state that each token changes: shortconv, scan. */
int sbp_state_runs(const sbp_node *n);
/* The state before the first token. */
void sbp_state_clear(sbp_node *n);

/* ---- the oracle (sbp_oracle.c) ---- */

int sbp_is_matrix(const sbp_node *n);
/* The last matrix after the output line, if it has an oracle: an SBP8 matrix
   for one row. Or NULL. */
const sbp_node *sbp_last_matrix(const sbp_engine *e);
/* Opens the oracle of the last matrix, if that has one. 0, or -1 with a message. */
int sbp_oracle_open(sbp_engine *e, int keep);
void sbp_oracle_close(sbp_engine *e);
/* The node that runs by the oracle, or NULL. */
const sbp_node *sbp_oracle_node(const sbp_oracle *o);
int sbp_oracle_run(const sbp_engine *e);

/* ---- passes ---- */

/* Finds the passes of a program and gives their nodes to them. Every word a
   pass leaves is the one its nodes leave one by one. 0, or -1 with a message. */
int sbp_fuse(sbp_engine *e);
/* The first and the last node of a pass. */
typedef struct { int first, last; } sbp_range;
sbp_range sbp_pass_span(const sbp_pass *p);
int sbp_pass_run(const sbp_engine *e, const sbp_pass *p);
void sbp_fuse_close(sbp_engine *e);
#endif
