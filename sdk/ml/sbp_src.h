/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* A model as published: a GGUF file, or a folder with config.json,
   safetensors files and, for a language model, tokenizer.json. */
#ifndef SBP_SRC_H
#define SBP_SRC_H
#include "sbp_json.h"
#include "sbp_ops.h"
#include "sbp_tok.h"
#include "sbp_top.h"

typedef enum { SRC_F32, SRC_F16, SRC_BF16, SRC_OTHER } src_type;

/* rows: the outermost dimension; cols: all the others together; inner: the
   innermost one. pair: the
   head size if the rows of each head are interleaved, else 0. */
typedef struct {
    char name[160];
    src_type type;
    int64_t rows, cols, inner;
    int pair;
    const uint8_t *data;
} src_tensor;

typedef struct { const uint8_t *p; size_t n; } src_map;

typedef struct {
    char arch[64];
    json *config, *sched;   /* config.json, scheduler_config.json */
    top_num *key;           /* GGUF numbers */
    int nkey;
    sbp_tok tok;
    src_tensor *tensor;
    src_map *map;           /* files the tensors point into */
    int n, nmap, renamed;
} sbp_src;

/* 0 on success. Otherwise a message goes to stderr and nothing stays open. */
int sbp_src_open(sbp_src *s, const char *path);
/* Frees all of a source. */
void sbp_src_close(sbp_src *s);
/* top_keys.find: a dotted path in the JSON files, or a GGUF key with or
   without the architecture before it. */
int sbp_src_key(void *src, const char *key, double *val);
/* Applies the gguf lines of a top-level file to a GGUF source, once. */
int sbp_src_rename(sbp_src *s, const sbp_top *top);
/* top_keys.has, after sbp_src_rename; * is the number of any expert. KEY=TEXT
   is looked for in the JSON files. */
int sbp_src_has(void *src, const sbp_top *top, const char *name);
/* A tensor by its name, or NULL. */
const src_tensor *sbp_src_get(const sbp_src *s, const char *name);
/* Tensors of one shape and type, one below the other. all: the experts they
   are of, or 0. */
typedef struct { src_tensor *part; int n, all; } src_stack;
/* A matrix of every expert, for the caller to free: the tensors whose names
   have 0, 1, .. for the * in name, or the one of that very name, whose
   outermost dimension is the experts. n is 0 if there is none. Returns -1,
   with a message, if they do not fit each other or there is no memory. */
int sbp_src_experts(const sbp_src *s, const char *name, src_stack *out);
/* Row r as SBP16 words (of_bin). -1 if an entry is an infinity or NaN. */
int sbp_src_row(const src_tensor *t, int64_t r, sbp_pos *out);
#endif
