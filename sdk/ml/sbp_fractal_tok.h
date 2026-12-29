/*
 * sbp_fractal_tok.h — Zero-Heap Dual Structure + Content Fractal Tokenizer
 *
 * Matches engine/P07O_FractalTokenizer.v verbatim:
 *   - Structure : depth (doc/section/clause/word/byte), radix-B path,
 *                 wrap-free Polar S^1 role phase (mod 256).
 *   - Content   : strictly finite SBP8 word in [2, 253] (NEVER 0, -INF, +INF, NaN)
 *                 via sdk/ml/sbp8_train_tile.h (sbp8_tr_from_disp).
 *   - Scale     : hoisted parent-node superblock scale.
 *
 * Zero float, zero double, zero libm, zero malloc (caller-supplied arena only).
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_FRACTAL_TOK_H
#define SBP_FRACTAL_TOK_H

#include "sbp8_train_tile.h"

#ifdef __cplusplus
extern "C" {
#endif

#define SBP_FTOK_BRANCH   16u   /* radix-16 self-similar branching factor */
#define SBP_FTOK_MOD_TH   256u  /* wrap-free S^1 structural role wheel    */

typedef struct {
    uint8_t  depth;    /* 0=doc, 1=section, 2=clause, 3=word, 4=byte */
    uint8_t  phase;    /* wrap-free structural role angle (0..255)   */
    uint8_t  content;  /* strictly finite SBP8 content in [2, 253]   */
    int8_t   scale;    /* hoisted parent superblock scale            */
    uint32_t path;     /* radix-B hierarchical branch path           */
} sbp_ftok_t;

static inline uint8_t sbp_ftok_encode_byte(uint8_t raw_byte) {
    return sbp8_tr_from_disp((int32_t)raw_byte - 125);
}

static inline uint32_t sbp_ftok_child_path(uint32_t parent, uint32_t child_idx) {
    return parent * SBP_FTOK_BRANCH + (child_idx % SBP_FTOK_BRANCH);
}

static inline uint32_t sbp_ftok_parent_path(uint32_t path) {
    return path / SBP_FTOK_BRANCH;
}

static inline uint32_t sbp_ftok_child_idx(uint32_t path) {
    return path % SBP_FTOK_BRANCH;
}

static inline uint8_t sbp_ftok_phase_diff(sbp_ftok_t a, sbp_ftok_t b) {
    return (uint8_t)((a.phase - b.phase) & 0xFFu);
}

static inline sbp_ftok_t sbp_ftok_turn(sbp_ftok_t t, uint8_t dth) {
    t.phase = (uint8_t)((t.phase + dth) & 0xFFu);
    return t;
}

/* Tokenize UTF-8/ASCII text into caller-supplied fractal token arena.
 * Automatically tracks hierarchical structure (line/section -> word -> byte)
 * and encodes every byte into finite SBP8 [2, 253]. Returns token count. */
static inline size_t sbp_ftok_encode_text(const char *text, size_t len,
                                          sbp_ftok_t *out, size_t cap) {
    size_t n = 0u;
    uint32_t sec_idx = 0u, word_idx = 0u, byte_idx = 0u;
    for (size_t i = 0u; i < len && n < cap; ++i) {
        uint8_t ch = (uint8_t)text[i];
        uint8_t depth = 4u;
        uint8_t phase = 0x20u; /* byte/char role */
        uint32_t path = 0u;
        int8_t scale = 0;

        if (ch == '\n') {
            depth = 1u; phase = 0x00u; /* section break role */
            path = sbp_ftok_child_path(0u, sec_idx++);
            word_idx = 0u; byte_idx = 0u; scale = 1;
        } else if (ch == ' ' || ch == '\t' || ch == ',' || ch == '.' || ch == ':') {
            depth = 2u; phase = 0x40u; /* clause/delimiter role */
            path = sbp_ftok_child_path(sec_idx, word_idx++);
            byte_idx = 0u; scale = 0;
        } else {
            uint32_t wpath = sbp_ftok_child_path(sec_idx, word_idx);
            path = sbp_ftok_child_path(wpath, byte_idx++);
            depth = 4u;
            /* Role phase distinguishes alpha vs digit vs symbol */
            if ((ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z')) phase = 0x80u;
            else if (ch >= '0' && ch <= '9') phase = 0xC0u;
            else phase = 0xE0u;
        }

        sbp_ftok_t t;
        t.depth   = depth;
        t.phase   = phase;
        t.content = sbp_ftok_encode_byte(ch);
        t.scale   = scale;
        t.path    = path;
        out[n++]  = t;
    }
    return n;
}

/* Pack token contents straight into contiguous uint8_t buffer for sbp8_train_tile.h */
static inline void sbp_ftok_pack_contents(const sbp_ftok_t *toks, size_t n, uint8_t *out_sbp8) {
    for (size_t i = 0u; i < n; ++i) out_sbp8[i] = toks[i].content;
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_FRACTAL_TOK_H */
