/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Runs the program of a model's top-level file. A register holds h * w rows
   of c SBP16 words: one row for a token, a row for each pixel of an image.

   Components. x y q k v: registers. W: an SBP4 matrix, E: an SBP8 matrix,
   g b: SBP16 words. n: a whole number, r: a number. [..] may be left out.

   tokens and state (sbp_nodes.c)
     embed E                 the row of the current token
     linear x W [b]          W x + b, for every row
     head x E [b]            the same with an SBP8 matrix
     rope x heads r          rotary position; r is theta
     attend q k v heads n    attention over the tokens so far; n key heads
     attend_all q k v heads  attention over all rows
     shortconv x W b         causal convolution of each channel over tokens;
                             W is stored as words
     scan x dt B C A g       selective state space (P12H): A holds the logs of
                             the decay rates, g the direct gain
   any (sbp_nodes.c)
     add x y, mul x y        y may have one row, used for all of x's
     scale x r
     silu gelu relu sigmoid softplus exp x
     rmsnorm x g [parts]     each row, or each of its equal parts
     layernorm x g [b]
     slice x from count      channels
     concat x y              channels
   images (sbp_image.c)
     image h w c             the current sample
     timestep n shift        sin and cos of the current time, n channels
     conv x W b size stride before after    zero padding before and after
     groupnorm x g b groups
     up2 x                   nearest neighbour */
#ifndef SBP_ENGINE_H
#define SBP_ENGINE_H
#include "sbp_model.h"

typedef struct { int h, w, c; sbp_pos *v; } sbp_reg;

typedef struct sbp_engine sbp_engine;
typedef struct sbp_node sbp_node;

/* sig, one letter an argument: r register, m e w weights of kind 4, 8, 16,
   i whole number, d number; those after ? are optional. shape sets out's
   size and allocates state; it returns what is wrong, or NULL. */
typedef struct {
    const char *name, *sig;
    const char *(*shape)(const sbp_engine *e, sbp_node *n);
    void (*run)(const sbp_engine *e, sbp_node *n);
    void (*drop)(sbp_node *n);
} sbp_comp;

struct sbp_node {
    const sbp_comp *comp;
    const sbp_reg *in[8];
    const sbp_weight *wt[4];
    double num[8];
    int nin, nwt, nnum, line, buf, last;
    sbp_reg out;
    void *state;
};

struct sbp_engine {
    const sbp_model *m;
    sbp_sum sum;
    int cap, pos, token; /* tokens to hold, position and id of the current one */
    double time;
    const sbp_pos *image;
    sbp_node *node;
    sbp_pos **buf;
    int n, nbuf;
};

const sbp_comp *sbp_comp_find(const char *name);
extern const sbp_comp SBP_NODES[], SBP_IMAGE[]; /* each ends with a NULL name */

int sbp_engine_open(sbp_engine *e, const sbp_model *m, int cap, sbp_sum sum);
/* One token or one image; NULL if want is 0, else the last register. */
const sbp_reg *sbp_engine_run(sbp_engine *e, int want);
void sbp_engine_close(sbp_engine *e);
/* Prints the program with the shapes. */
void sbp_engine_show(const sbp_engine *e);

void *sbp_grab(size_t n, size_t size); /* zeroed; ends the program if there is no memory */
sbp_pos sbp_to_word(double v);
double sbp_to_double(sbp_pos a);
static inline int sbp_rows(const sbp_reg *r) { return r->h * r->w; }
#endif
