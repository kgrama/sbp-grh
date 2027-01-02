/* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. */
/* BPE tokenizers, byte-level ones and those of characters. */
#ifndef SBP_TOK_H
#define SBP_TOK_H
#include <stdint.h>

typedef struct { int32_t *slot; uint32_t mask; } sbp_hash;

/* How text is cut before the merges: the pattern of GPT-2, the same with each
   digit on its own first (SmolLM), the pattern of Qwen2, or not at all (Gemma):
   then the vocabulary spells characters as they are, a space as U+2581, and a
   byte of a character it does not have as <0x..>. */
typedef enum { SPLIT_GPT2, SPLIT_DIGITS, SPLIT_QWEN2, SPLIT_NONE } sbp_split;

/* str: each token as the vocabulary spells it, a byte as one printable
   character unless split is SPLIT_NONE. merge: "left right", in rank order. special: matched whole in
   the text, the longest first, and not split. */
typedef struct {
    int32_t n, nmerge, split;
    int32_t longest;       /* bytes of the longest special token */
    uint8_t starts[256];   /* first bytes of special tokens */
    char **str, **merge;
    uint8_t *special;
    sbp_hash by_str, by_merge;
} sbp_tok;

/* Where ids go: n so far, never more than cap. */
typedef struct { int32_t *id; int n, cap; } sbp_ids;

#define SBP_TOKEN_BYTES 1024 /* room one decoded token needs */

/* Room for n tokens and nmerge merges. 0 on success. */
int sbp_tok_alloc(sbp_tok *t, int n, int nmerge);
/* Call once str, merge and special are filled; gaps become empty strings. 0 on success. */
int sbp_tok_index(sbp_tok *t);
/* Frees all of a tokenizer. */
void sbp_tok_free(sbp_tok *t);
/* Adds the ids of a text. 0 on success. Letters outside ASCII are told from
   punctuation by code point range, not by the full Unicode tables, and the
   text is taken as it is, without Unicode normalisation. */
int sbp_tok_encode(const sbp_tok *t, const char *text, sbp_ids *out);
/* The bytes of one token; returns their number. out holds SBP_TOKEN_BYTES. */
int sbp_tok_decode(const sbp_tok *t, int id, char *out);
/* Id of a token by its spelling, or -1. */
int sbp_tok_id(const sbp_tok *t, const char *str);
#endif
