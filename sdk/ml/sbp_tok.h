/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* Byte-level BPE tokenizers. */
#ifndef SBP_TOK_H
#define SBP_TOK_H
#include <stdint.h>

typedef struct { int32_t *slot; uint32_t mask; } sbp_hash;

/* How text is cut before the merges: the pattern of GPT-2, the same with each
   digit on its own first (SmolLM), or the pattern of Qwen2. */
typedef enum { SPLIT_GPT2, SPLIT_DIGITS, SPLIT_QWEN2 } sbp_split;

/* str: each token as the vocabulary spells it, a byte as one printable
   character. merge: "left right", in rank order. special: matched whole in
   the text, the longest first, and not split. */
typedef struct {
    int32_t n, nmerge, split;
    int32_t longest;       /* bytes of the longest special token */
    uint8_t starts[256];   /* first bytes of special tokens */
    char **str, **merge;
    uint8_t *special;
    sbp_hash by_str, by_merge;
} sbp_tok;

void sbp_tok_alloc(sbp_tok *t, int n, int nmerge);
/* Call once str, merge and special are filled. */
void sbp_tok_index(sbp_tok *t);
void sbp_tok_free(sbp_tok *t);
/* Number of ids written, at most cap. Letters outside ASCII are told from
   punctuation by code point range, not by the full Unicode tables, and the
   text is taken as it is, without Unicode normalisation. */
int sbp_tok_encode(const sbp_tok *t, const char *text, int32_t *ids, int cap);
/* The bytes of one token; returns their number. out holds 1024. */
int sbp_tok_decode(const sbp_tok *t, int id, char *out);
/* Id of a token by its spelling, or -1. */
int sbp_tok_id(const sbp_tok *t, const char *str);
#endif
