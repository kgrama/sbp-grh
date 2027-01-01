/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Array loops over the Rocq-extracted word operations (sbp_rebase.h).
   Each function names the definition of engine/P12G_RebaseInfer.v it runs. */
#ifndef SBP_OPS_H
#define SBP_OPS_H
#include <stddef.h>
#include <stdint.h>

#include "sbp_rebase.h"

#define SBP_BLK 32  /* entries that share a base and a shift */
#define SBP_LANES 8 /* rows stored side by side */

/* An SBP16 word as one position about the sign mirror, which is between 0 and
   -1: a code from 0 up is above it, and NOT crosses it. 1.0 is SBP_ONE, and a
   neper is 2048 codes on every base, so a word's own base need not be kept.
   Codes nearer to the mirror than SBP_ONE / 2 are the zero sentinel. */
typedef struct { int32_t at; } sbp_pos;
#define SBP_ONE (1 << 28)
static const sbp_pos SBP_ZERO_WORD = {0};

static inline int sbp_up(sbp_pos a) { return a.at >= 0; }
/* Distance from the sign mirror, and from there the position against 1.0. */
static inline int32_t sbp_mag(sbp_pos a) { return a.at ^ a.at >> 31; }
static inline int32_t sbp_log(sbp_pos a) { return sbp_mag(a) - SBP_ONE; }
static inline int sbp_is_zero(sbp_pos a) { return sbp_mag(a) < SBP_ONE / 2; }
/* The word p codes from 1.0 on a side. */
static inline sbp_pos sbp_put(int up, int64_t p) {
    int32_t m = p < -SBP_ONE ? 0 : (int32_t)(p + SBP_ONE);
    return (sbp_pos){up ? m : ~m};
}
static inline sbp_pos sbp_neg(sbp_pos a) { return sbp_is_zero(a) ? SBP_ZERO_WORD : (sbp_pos){~a.at}; } /* wneg */
static inline sbp_pos sbp_from_word(sbp_word w) {
    return w.on ? sbp_put(sx_up16(w.c), sx_disp16(w.c, w.b)) : SBP_ZERO_WORD;
}

/* The base of a block is a code of the rebase line (P12F1). SBP8: the lowest
   one that holds every entry. SBP4: the one with the least squared error of
   the entries' distances from the sign mirror, once they are divided by the
   largest; the largest is on an end of the line, code 14 or 1. */

/* Rows of SBP4 or SBP8 codes in blocks. Eight rows are interleaved; a column
   of them is 4 bytes of SBP4 or 8 bytes of SBP8. Code 0 is zero. A block's
   shift is an SBP16 word in the base its row has for shifts. */
typedef struct {
    int32_t bits, rows, cols, nblk, groups;
    uint8_t *codes;
    uint8_t *base;   /* of each block */
    uint16_t *shift; /* of each block */
    uint8_t *row;    /* each row's base for its shifts */
} sbp_mat;

/* An SBP8 operand in its two readings: at, each code's displacement from 1.0
   in its block's base, and far, its distance from the sign mirror (x_far).
   top is the position of a block's top code, SBP_EMPTY if all are zero. */
typedef struct {
    int32_t n, nblk;
    sbp_pos *at;
    int32_t *shift, *far, *top;
    uint8_t *code, *base;
} sbp_vec;
#define SBP_EMPTY INT32_MIN

typedef enum { SBP_SUM_WORD, SBP_SUM_MIRROR } sbp_sum;

void sbp_ops_init(void);
size_t sbp_mat_bytes(const sbp_mat *m);
void sbp_mat_alloc(sbp_mat *m, int bits, int rows, int cols);
void sbp_mat_free(sbp_mat *m);
void sbp_mat_set_row(sbp_mat *m, int row, const sbp_pos *w);
void sbp_mat_get_row(const sbp_mat *m, int row, sbp_pos *out);
void sbp_vec_alloc(sbp_vec *v, int n);
void sbp_vec_free(sbp_vec *v);

sbp_pos sbp_add(sbp_pos a, sbp_pos b);              /* wadd */
sbp_pos sbp_mul(sbp_pos a, sbp_pos b);              /* wmul */
sbp_pos sbp_shift(sbp_pos a, int32_t by);           /* wshift */
void sbp_quant8(sbp_vec *v, const sbp_pos *x, int n); /* quant sbp8 */
void sbp_unquant8(const sbp_vec *v, sbp_pos *out);  /* unquant sbp8 */
/* Each row with x; out holds the starting words. SBP4 rows are csum (P12K),
   SBP8 rows dot or mdot. */
void sbp_gemv(const sbp_mat *m, const sbp_vec *x, sbp_pos *out, sbp_sum sum);
/* wdot of the probabilities with each of d columns of v, n rows of d. */
void sbp_mix(const sbp_pos *pr, const sbp_pos *v, int n, int d, sbp_pos *out);
void sbp_norm(sbp_pos *x, int n);                   /* wnorm */
/* wsoft: x becomes log probabilities, 2048 to a neper. tmp holds n. */
void sbp_logsoft(sbp_pos temp, sbp_pos *x, int n, int64_t *tmp);
sbp_pos sbp_silu(sbp_pos a);                        /* wsilu */
sbp_pos sbp_gelu(sbp_pos a);                        /* wgelu */
sbp_pos sbp_sigmoid(sbp_pos a);                     /* wsigmoid */
sbp_pos sbp_relu(sbp_pos a);                        /* wrelu */
sbp_pos sbp_exp(sbp_pos a);                         /* wexp */
sbp_pos sbp_softplus(sbp_pos a);                    /* wsoftplus */
void sbp_center(sbp_pos *x, int n);                 /* wcenter */
/* One state entry after the next input: sstep. */
sbp_pos sbp_state_step(sbp_pos a, sbp_pos dt, sbp_pos b, sbp_pos x, sbp_pos s);
sbp_pos sbp_axpby(sbp_pos k1, sbp_pos k2, sbp_pos x, sbp_pos e); /* axpby */
#endif
