/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* The file sbp_quant writes: the model's top-level text, the config keys it
   used, the tokenizer if there is one, and the weights in SBP words. */
#ifndef SBP_MODEL_H
#define SBP_MODEL_H
#include "sbp_ops.h"
#include "sbp_tok.h"
#include "sbp_top.h"

/* kind 4 or 8: a matrix of SBP4 or SBP8 codes, in the blocks m.blk says. kind 16: rows * cols SBP16
   words in w. parts: 0, or a matrix of that many experts, one below the other,
   each from a new group of eight rows of m; rows counts those of all experts. */
typedef struct {
    char *name;
    int32_t kind, rows, cols;
    sbp_mat m;
    sbp_pos *w;
    int32_t parts;
} sbp_weight;

typedef struct {
    sbp_top top;
    sbp_tok tok;
    sbp_weight *weight;
    int32_t n;
} sbp_model;

/* Entries of a weight. */
static inline int64_t sbp_count(const sbp_weight *w) { return (int64_t)w->rows * w->cols; }

/* Makes room for the codes of a weight, whose m.blk may say how long its
   blocks are. 0 on success. */
int sbp_weight_alloc(sbp_weight *w);
/* The row of a weight that row r of its codes holds, or -1 if it only fills a group. */
static inline int sbp_row_of(const sbp_weight *w, int r) {
    if (!w->parts) return r;
    int room = w->m.rows / w->parts, each = w->rows / w->parts;
    return r % room < each ? r / room * each + r % room : -1;
}

/* Writes a model. 0 on success; a message goes to stderr otherwise. */
int sbp_model_save(sbp_model *m, const char *path);
/* Reads a model. 0 on success; otherwise a message goes to stderr and m is empty. */
int sbp_model_load(sbp_model *m, const char *path);
void sbp_model_free(sbp_model *m);
/* An oracle's name is this and the name of its matrix. */
#define SBP_ORACLE_NAME "oracle "
/* The SBP4 copy of a matrix, or NULL if there is none of its shape. */
const sbp_weight *sbp_model_oracle(const sbp_model *m, const sbp_weight *w);
/* The weight whose name is the first n bytes of name, or NULL. */
sbp_weight *sbp_model_weight(const sbp_model *m, const char *name, size_t n);
#endif
