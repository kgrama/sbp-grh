/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Array loops over the Rocq-extracted word operations (sbp_rebase.h). Each
   function names the definition of engine/P12G to P12L it runs. */
#ifndef SBP_OPS_H
#define SBP_OPS_H
#include <stddef.h>
#include <stdint.h>

#include "sbp_rebase.h"

#define SBP_BLK 32  /* entries that share a base and a shift, if nothing else is said */
#define SBP_BLK_MAX 64 /* the most that may */
#define SBP_LANES 8 /* rows stored side by side */
#define SBP_DIM_MAX (1 << 28) /* rows or columns of a matrix */

/* An SBP16 word as one position about the sign mirror, which is between 0 and
   -1: a code from 0 up is above it, and NOT crosses it. 1.0 is SBP_ONE, and a
   neper is 2048 codes on every base, so a word's own base need not be kept.
   Positions run SBP_SPAN codes, 65536 nepers, to each side of 1.0. Farther
   out a word stays at the end, and farther in it is the zero sentinel. */
typedef struct { int32_t at; } sbp_pos;
#define SBP_ONE (1 << 28)
#define SBP_SPAN (SBP_ONE / 2)
static const sbp_pos SBP_ZERO_WORD = {0};

static inline int sbp_up(sbp_pos a) { return a.at >= 0; }
/* Distance from the sign mirror, and from there the position against 1.0. */
static inline int32_t sbp_mag(sbp_pos a) { return a.at ^ a.at >> 31; }
static inline int32_t sbp_log(sbp_pos a) { return sbp_mag(a) - SBP_ONE; }
static inline int sbp_is_zero(sbp_pos a) { return sbp_mag(a) < SBP_ONE - SBP_SPAN; }
/* The word p codes from 1.0 on a side. */
static inline sbp_pos sbp_put(int up, int64_t p) {
    if (p < -SBP_SPAN) return SBP_ZERO_WORD;
    int32_t m = (int32_t)(p > SBP_SPAN ? SBP_SPAN : p) + SBP_ONE;
    return (sbp_pos){up ? m : ~m};
}
/* wneg */
static inline sbp_pos sbp_neg(sbp_pos a) { return sbp_is_zero(a) ? SBP_ZERO_WORD : (sbp_pos){~a.at}; }
static inline sbp_pos sbp_from_word(sbp_word w) {
    return w.on ? sbp_put(sx_up16(w.c), sx_disp16(w.c, w.b)) : SBP_ZERO_WORD;
}

/* The base of a block is a code of the rebase line (P12F1). SBP8: the lowest
   one that holds every entry. SBP4: the one with the least squared error of
   the entries' distances from the sign mirror, once they are divided by the
   largest; the largest is on an end of the line, code 14 or 1. */

/* blk: entries of a block, or 0 for SBP_BLK. */
typedef struct { int32_t bits, rows, cols, blk; } sbp_shape;

/* Rows of SBP4 or SBP8 codes in blocks of blk. Eight rows are interleaved; a column
   of them is 4 bytes of SBP4 or 8 bytes of SBP8. Code 0 is zero. A block's
   shift is an SBP16 word in the base its row has for shifts. */
typedef struct {
    int32_t bits, rows, cols, blk, nblk, groups;
    uint8_t *codes;
    uint8_t *base;   /* of each block */
    uint16_t *shift; /* of each block */
    uint8_t *row;    /* each row's base for its shifts */
} sbp_mat;

/* An SBP8 operand in its readings: at, each code's displacement from 1.0
   in its block's base, and far, its distance from the sign mirror (x_far),
   as many of which as a block has are still a code of SBP16.
   pair is that distance for SBP8 rows (pfar), two to a word of 32 bits.
   top is the position of a block's top code, SBP_EMPTY if all are zero. */
typedef struct {
    int32_t n, blk, nblk;
    sbp_pos *at;
    int32_t *shift, *top;
    int16_t *far, *pair;
    uint8_t *code, *base;
} sbp_vec;
#define SBP_EMPTY INT32_MIN

typedef enum { SBP_SUM_WORD, SBP_SUM_MIRROR } sbp_sum;
/* A matrix, a vector and how the rows of SBP8 are summed. */
typedef struct { const sbp_mat *m; const sbp_vec *x; sbp_sum sum; } sbp_product;
/* n weights, and n rows of d words to add by them. */
typedef struct { const sbp_pos *weight, *v; int n, d; } sbp_blend;
/* What moves a state entry on: decay rate, step, input gain and input. */
typedef struct { sbp_pos a, dt, b, x; } sbp_drive;

/* Call once before anything else here. */
void sbp_ops_init(void);

/* Functions that return int need memory: 0, or -1 with a message. */
/* Room for a matrix of zeros. */
int sbp_mat_alloc(sbp_mat *m, sbp_shape s);
/* Bytes of all codes of a matrix. */
size_t sbp_mat_bytes(const sbp_mat *m);
void sbp_mat_free(sbp_mat *m);
/* quant or quant_near of a row's blocks, then keep_row. */
int sbp_mat_set_row(sbp_mat *m, int row, const sbp_pos *w);
/* The words a row's codes stand for. */
void sbp_mat_get_row(const sbp_mat *m, int row, sbp_pos *out);
/* Room for an operand of up to n entries, in blocks of SBP_BLK. */
int sbp_vec_alloc(sbp_vec *v, int n);
/* Room for an operand of m, in blocks like those of m. */
int sbp_vec_for(sbp_vec *v, const sbp_mat *m);
void sbp_vec_free(sbp_vec *v);
/* quant sbp8; n is at most what v was made for. */
void sbp_quant8(sbp_vec *v, const sbp_pos *x, int n);
/* Block j of v, whose n, blk and nblk are set, from the block's words w. */
void sbp_quant8_block(sbp_vec *v, int j, const sbp_pos *w);
/* unquant sbp8 */
void sbp_unquant8(const sbp_vec *v, sbp_pos *out);

/* Each row times x, which has the blocks of m; out holds the starting words. SBP4 rows are csum (P12K),
   SBP8 rows pdot (P12K) or mdot. */
void sbp_gemv(const sbp_product *p, sbp_pos *out);
/* A matrix and n vectors for it. */
typedef struct { const sbp_mat *m; const sbp_vec *x; int n; sbp_sum sum; } sbp_many;
/* sbp_gemv with each vector, the same words; out holds the rows of x one after
   the other, each as many words as the matrix has rows. 0, or -1 with a message. */
int sbp_gemm(const sbp_many *p, sbp_pos *out);
/* wdot of the weights with each column of v. */
void sbp_mix(const sbp_blend *b, sbp_pos *out);

/* The entry farthest up the line, the first of equals (top of P12M). */
int sbp_largest(const sbp_pos *v, int n);
/* wadd */
sbp_pos sbp_add(sbp_pos a, sbp_pos b);
/* wmul */
sbp_pos sbp_mul(sbp_pos a, sbp_pos b);
/* wshift */
sbp_pos sbp_shift(sbp_pos a, int32_t by);
/* wsilu */
sbp_pos sbp_silu(sbp_pos a);
/* wgelu */
sbp_pos sbp_gelu(sbp_pos a);
/* wgelut */
sbp_pos sbp_gelu_tanh(sbp_pos a);
/* wtanh: the side stays, the position moves. */
sbp_pos sbp_tanh(sbp_pos a);
/* wsigmoid */
sbp_pos sbp_sigmoid(sbp_pos a);
/* wrelu */
sbp_pos sbp_relu(sbp_pos a);
/* wexp */
sbp_pos sbp_exp(sbp_pos a);
/* wsoftplus */
sbp_pos sbp_softplus(sbp_pos a);
/* wnorm: x over its root mean square. */
int sbp_norm(sbp_pos *x, int n);
/* wsoft: x becomes the log probabilities of temp * x, 2048 to a neper. */
int sbp_logsoft(sbp_pos temp, sbp_pos *x, int n);
/* Which experts a token takes: the k of the largest logits. own: their weights
   add up to one, a softmax of theirs alone; else it is of all logits. */
typedef struct { int k, own; } sbp_choice;
/* route (P12L) at temperature 1: logits become weights, zero for the rest. */
int sbp_route(sbp_choice c, sbp_pos *x, int n);
/* wcenter: x less its mean. */
int sbp_center(sbp_pos *x, int n);
/* sstep: the state entry s after the next input. */
sbp_pos sbp_state_step(const sbp_drive *k, sbp_pos s);
/* axpby: k[0] * x + k[1] * e */
sbp_pos sbp_axpby(const sbp_pos k[2], sbp_pos x, sbp_pos e);
#endif
