/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Runs the program of a model's top-level file. A register holds h * w rows
   of c SBP16 words: one row for each token of a batch, or for each pixel of an
   image. What comes after the output line runs for the last token only.

   Components. x y q k v: registers. W: an SBP4 matrix, or SBP8 if the model
   was made with --sbp8. E: an SBP8 matrix. D G U: the W of every
   expert in one; * in the name stands for the expert's number, or one tensor
   holds them all. g b: SBP16 words. The names
   in small letters after them are whole numbers, and r is any number. [..] may
   be left out.

   tokens and state (sbp_nodes.c, sbp_attend.c)
     embed E                 the row of the current token
     linear x W [b]          W x + b, for every row
     head x E [b]            the same with an SBP8 matrix
     rope x heads r [r]      rotary position of one token: theta, and the part
                             of each head that turns, 1 if left out
     attend q k v heads n [r [w]]   attention over the tokens so far; n key
                             heads; r times q k, not 1 / sqrt(head size); w:
                             over the last w tokens, 0 for all
     attend_all q k v heads  attention over all rows
     shortconv x W b         causal convolution of each channel over tokens;
                             W is stored as words
     scan x dt B C A g       selective state space (P12H): A holds the logs of
                             the decay rates, g the direct gain
   mixture of experts (sbp_experts.c)
     route x k own           weights of the experts from their logits x: the k
                             largest, the rest zero. own 1: the k add up to 1;
                             0: as they are in the softmax of all
     experts x s D G [U]     sum over the experts e of s_e D_e(silu(G_e x) * U_e x);
                             those with s_e zero do not run. Without U the
                             first half of G's rows is G, the second half U
     experts_gelu ..         the same with gelu_tanh for silu
   any (sbp_nodes.c)
     add x y, mul x y        y may have one row or one channel, used for all
                             of x's
     scale x r
     gain x g                times a learned scale, one or one for each channel
     silu gelu gelu_tanh relu tanh sigmoid softplus
     exp x                   gelu is x sigmoid(1.702 x), gelu_tanh the tanh form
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

#define SBP_REG_MAX (1 << 29) /* words in a register */

/* many: the rows are tokens that follow each other. */
typedef struct { int h, w, c; sbp_pos *v; int many; } sbp_reg;

typedef struct sbp_engine sbp_engine;
typedef struct sbp_node sbp_node;
typedef struct sbp_pass sbp_pass; /* nodes that run together (sbp_pass.h) */
typedef struct sbp_oracle sbp_oracle; /* chooses rows of the last matrix (sbp_oracle.c) */

/* sig has one letter for each argument: r a register; m a matrix of kind 4 or
   8, x the same for all experts, e of kind 8, w words of kind 16; i a whole number, d any number. Those
   after ? are optional. shape sets out's size and makes the state; it returns
   what is wrong, or NULL. run returns 0, or -1 with a message. drop frees the
   state. */
typedef struct {
    const char *name, *sig;
    const char *(*shape)(const sbp_engine *e, sbp_node *n);
    int (*run)(const sbp_engine *e, sbp_node *n);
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
    const sbp_pass *pass; /* the pass it runs in, or NULL */
    int inside;           /* only its pass reads out, which then has no room */
};

struct sbp_engine {
    const sbp_model *m;
    sbp_sum sum;
    int cap, batch;      /* tokens to hold, and to run at once at most */
    int pos, token;      /* position and id of the current token */
    const int32_t *ids;  /* the tokens of a batch from pos on, or NULL: token */
    double time;
    const sbp_pos *image;
    sbp_node *node;
    sbp_pos **buf;
    int n, nbuf;
    sbp_pass *pass;
    int npass;
    void *work;          /* of the passes */
    sbp_oracle *oracle;  /* of the last matrix, or NULL */
};

/* What sbp_engine_open needs to know: tokens to hold, how SBP8 rows sum, and
   how many tokens sbp_engine_feed may run at once; 0 is 1. apart: every node
   runs on its own, with the same words. An SBP8 matrix that ends the part
   after the output line runs by its oracle: only the keep groups of eight rows
   that its SBP4 copy finds the largest are right, and the other rows get the
   lowest word. keep 0 is SBP_ORACLE_KEEP. whole: all of its rows are right, and
   no oracle is needed. */
enum { SBP_ORACLE_KEEP = 1024 };
typedef struct { int cap; sbp_sum sum; int batch, apart, whole, keep; } sbp_setup;

/* A component by its name, or NULL. */
const sbp_comp *sbp_comp_find(const char *name);
extern const sbp_comp SBP_NODES[], SBP_ATTEND[], SBP_EXPERTS[], SBP_IMAGE[]; /* each ends with a NULL name */

/* Builds the program and checks every shape. 0 on success; a message goes to
   stderr otherwise and nothing stays open. */
int sbp_engine_open(sbp_engine *e, const sbp_model *m, sbp_setup s);
/* One token or one image: all of the program if want, else up to its output
   line. 0 on success. */
int sbp_engine_run(sbp_engine *e, int want);
/* n tokens of a text, the first at position pos. */
typedef struct { const int32_t *id; int n, pos; } sbp_span;
/* The tokens in batches, with the same words as one by one; then the output of
   the last one. 0 on success. */
int sbp_engine_feed(sbp_engine *e, sbp_span s);
/* The last register of the program. */
const sbp_reg *sbp_engine_out(const sbp_engine *e);
/* The register the current image goes to, or NULL. */
const sbp_reg *sbp_engine_sample(const sbp_engine *e);
void sbp_engine_close(sbp_engine *e);
/* Prints the program with the shapes. */
void sbp_engine_show(const sbp_engine *e);

/* The word nearest to v; the zero sentinel for 0, an infinity or NaN. */
sbp_pos sbp_to_word(double v);
double sbp_to_double(sbp_pos a);
static inline int sbp_rows(const sbp_reg *r) { return r->h * r->w; }
/* A shape that keeps the rows of the first input and has c channels. */
const char *sbp_keep_rows(sbp_node *n, int c);
#endif
