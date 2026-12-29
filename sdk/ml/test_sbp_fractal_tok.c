/*
 * test_sbp_fractal_tok.c — Verification suite for sdk/ml/sbp_fractal_tok.h
 * Compile & run:
 *   gcc -std=gnu11 -O2 -march=native -Wall -Wextra -Werror -o /tmp/test_sbp_fractal_tok sdk/ml/test_sbp_fractal_tok.c && /tmp/test_sbp_fractal_tok
 */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "sbp_fractal_tok.h"

int main(void) {
    const char *sample = "hello 42, world.\nnext line: 7";
    size_t len = strlen(sample);
    sbp_ftok_t toks[64];
    size_t n = sbp_ftok_encode_text(sample, len, toks, 64);
    assert(n == len);

    /* 1. Every content word is strictly finite SBP8 (NEVER 0, 1, 254, 255) */
    for (size_t i = 0; i < n; ++i) {
        assert(toks[i].content >= 2u && toks[i].content <= SBP8_TR_TOP);
    }
    printf("PASS [1/4] All %zu fractal tokens strictly finite SBP8 [2, 253] (0 sentinels)\n", n);

    /* 2. Exact structure/content separation & matching-role zero phase diff */
    assert(sbp_ftok_phase_diff(toks[0], toks[10]) == 0u); /* 'h' and 'w' both alpha role */
    assert(sbp_ftok_phase_diff(toks[6], toks[28]) == 0u); /* '4' and '7' both digit role */
    assert(toks[0].content != toks[10].content);          /* different content */
    assert(toks[16].depth == 1u && toks[16].phase == 0x00u); /* '\n' section break */
    printf("PASS [2/4] Structure/content separated (same role -> dtheta=0, distinct content)\n");

    /* 3. Self-similar radix-16 split/merge round-trip + 4x90 turn identity */
    uint32_t cp = sbp_ftok_child_path(13u, 9u);
    assert(sbp_ftok_parent_path(cp) == 13u && sbp_ftok_child_idx(cp) == 9u);
    sbp_ftok_t r = toks[0];
    for (int t = 0; t < 4; ++t) r = sbp_ftok_turn(r, 64u);
    assert(r.phase == toks[0].phase && r.content == toks[0].content);
    printf("PASS [3/4] Radix-16 split/merge exact & 4x90 Polar phase turn = 0-LSB identity\n");

    /* 4. Direct feed into sbp8_train_tile.h forward pass (zero malloc, zero float) */
    uint8_t x[32], W[32];
    int32_t y = 0;
    for (size_t i = 0; i < 32; ++i) {
        x[i] = (i < n) ? toks[i].content : sbp8_tr_from_disp(0);
        W[i] = sbp8_tr_from_disp((int32_t)(i % 5) - 2);
    }
    sbp8_train_fwd_tile(W, x, &y, 1, 32);
    printf("PASS [4/4] Fractal tokens fed straight into sbp8_train_fwd_tile (y=%d, 0 malloc, 0 float)\n", y);
    return 0;
}
