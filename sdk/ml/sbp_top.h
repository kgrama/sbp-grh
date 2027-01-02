/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Model top-level files (models/ *.top): text that names a model's sizes and
   assembles components into its program.

     family tokens | image      what drives the program
     arch   NAME ...            config.json model_type or GGUF architecture
     size   NAME = A | B | ...  first of: a key of the model's config, an
                                expression over earlier sizes
     gguf   FROM = TO [paired HD]   tensor prefix in a GGUF file -> the name used
                                here; {} is a number. paired: the rows of each
                                head of HD were interleaved for rotary pairs
     A size named bos is the id put before every text, eos one that ends a run.
     stop   TOKEN ...           ends a run
     chat   TEXT                prompt template, %s the user's text, \n a newline;
                                the first whose leading token exists is used
     block  NAME ARG ... / end  lines to insert where NAME is called
     program / end              OUT = COMPONENT ARG ..., a block call,
                                repeat I COUNT / end, if WEIGHT / else / end,
                                if KEY=TEXT / else / end,
                                or output

   {..} in a block or the program is an argument, a repeat counter or an
   expression of them. Lines after `output` run only when the result is
   wanted. The lines of an if are used if the published model has the weight,
   those after its else, which may be left out, if not; KEY=TEXT asks if a key
   of the config holds that text. A weight is given by tensor name, A|B for the first that exists,
   and - for none. Components are listed in sbp_engine.h. */
#ifndef SBP_TOP_H
#define SBP_TOP_H

#define TOP_ARGS 24

typedef struct { char *name; double val; } top_num;
typedef struct { char *from, *to, *pair; } top_alias;
typedef struct { int line, n; char *arg[TOP_ARGS]; char *out; } top_op; /* arg[0]: component */

typedef struct sbp_top sbp_top;
/* find: a config key; nonzero if it exists. has: 1 if the model has a weight of
   that name, or a key with the text after the = in it, 0 if not, -1 if that cannot be told. */
typedef struct {
    int (*find)(void *ctx, const char *key, double *val);
    void *ctx;
    int (*has)(void *ctx, const sbp_top *t, const char *name);
} top_keys;

struct sbp_top {
    char *text, *family, *arch, *stop;
    char *chat[8];
    top_num *size, *found; /* found: the config keys that were used,
                              and "has NAME" for each name an if asked for */
    top_alias *alias;
    top_op *op;
    int nsize, nfound, nalias, nop, tail, nchat;
    char **own;            /* every string and the lines, for freeing */
    int nown, bad;
};

/* A whole file as text, for the caller to free, or NULL. */
char *sbp_top_read(const char *path);
/* 0 on success; messages with line numbers go to stderr. */
int sbp_top_parse(sbp_top *t, const char *text, top_keys keys);
/* Value of an expression over the sizes; NAN if it has none. */
double sbp_top_eval(const sbp_top *t, const char *expr);
/* Frees all of a parsed file. */
void sbp_top_free(sbp_top *t);
#endif
