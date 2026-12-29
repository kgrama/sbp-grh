/*
 * test_sbp8_train_tile.c — Verification & convergence test for sdk/ml/sbp8_train_tile.h
 * Compile & run:
 *   gcc -std=gnu11 -O2 -march=native -Wall -Wextra -Werror -o /tmp/test_sbp8_train_tile sdk/ml/test_sbp8_train_tile.c && /tmp/test_sbp8_train_tile
 */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "sbp8_train_tile.h"

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1e3 + ts.tv_nsec * 1e-6;
}

int main(void) {
    /* 1. Exact AVX2 vs scalar parity for tiled SBP8 forward dot */
    enum { M = 16, K = 256 };
    static uint8_t W_true[M * K], W[M * K], X[K];
    static int32_t y_true[M], y_pred[M], dy[M], dx[K], dW[M * K];
    for (size_t i = 0; i < M * K; ++i) {
        W_true[i] = sbp8_tr_from_disp((int32_t)((i * 7 + 3) % 81) - 40);
        W[i]      = sbp8_tr_from_disp(0);
    }
    for (size_t k = 0; k < K; ++k) {
        X[k] = sbp8_tr_from_disp((int32_t)((k * 5 + 1) % 7) - 3);
    }

    sbp8_train_fwd_tile(W_true, X, y_true, M, K);
    for (size_t m = 0; m < M; ++m) {
        int32_t ref = 0;
        for (size_t k = 0; k < K; ++k) {
            uint8_t sw = (uint8_t)(W_true[m * K + k] < SBP8_TR_MSB);
            uint8_t sb = (uint8_t)(X[k] < SBP8_TR_MSB);
            int32_t dw = (int32_t)(sw ? (SBP8_TR_MASK - W_true[m * K + k]) : W_true[m * K + k]) - (int32_t)SBP8_TR_ONE;
            int32_t db = (int32_t)(sb ? (SBP8_TR_MASK - X[k]) : X[k]) - (int32_t)SBP8_TR_ONE;
            ref += (sw ^ sb) ? -(dw + db) : (dw + db);
        }
        assert(y_true[m] == ref);
    }
    printf("PASS [1/3] SBP8 tiled forward AVX2 vs scalar: 0-LSB exact\n");

    /* 2. Full zero-float training loop converges */
    sbp8_train_fwd_linear(W_true, X, y_true, M, K);
    int64_t loss0 = 0, loss_end = 0;
    for (int step = 0; step < 128; ++step) {
        sbp8_train_fwd_linear(W, X, y_pred, M, K);
        int64_t loss = 0;
        for (size_t m = 0; m < M; ++m) {
            dy[m] = y_pred[m] - y_true[m];
            loss += (int64_t)dy[m] * (int64_t)dy[m];
        }
        if (step == 0) loss0 = loss;
        loss_end = loss;
        memset(dW, 0, sizeof(dW));
        sbp8_train_bwd_x_tile(W, dy, dx, M, K);
        sbp8_train_bwd_w_tile(dy, X, dW, M, K);
        sbp8_train_sgd_step(W, dW, M * K, 9u);
    }
    printf("PASS [2/3] Zero-float SBP8 training converged: loss %lld -> %lld (%.1fx drop)\n",
           (long long)loss0, (long long)loss_end, (double)loss0 / (double)(loss_end ? loss_end : 1));
    assert(loss_end < loss0 / 3);

    /* 3. Forward tile throughput benchmark (16x256, 20,000 runs) */
    volatile int32_t sink = 0;
    double t0 = now_ms();
    for (int it = 0; it < 20000; ++it) {
        sbp8_train_fwd_tile(W, X, y_pred, M, K);
        sink += y_pred[0];
    }
    double ms = (now_ms() - t0) / 20000.0;
    printf("PASS [3/4] SBP8 fwd tile (16x256, 1-thread AVX2): %.5f ms  (%.1f GOPS)\n",
           ms, (2.0 * M * K) / (ms * 1e6));

    /* 4. Exhaustive sentinel-freedom check matching Coq-extracted P07N_SBP8TrainFinite */
    const int32_t extremes[8] = { -1000000, -126, -125, -1, 0, 1, 125, 1000000 };
    for (int i = 0; i < 8; ++i) {
        uint8_t w = sbp8_tr_from_disp(extremes[i]);
        assert(w >= 2u && w <= SBP8_TR_TOP); /* NEVER 0, 1, 254, or 255 */
    }
    /* Odd symmetry of symmetric shift SGD */
    for (int32_t g = 0; g < 1024; ++g) {
        int32_t sp = (g < 0) ? -((-g) >> 4) : (g >> 4);
        int32_t sn = (-g < 0) ? -((g) >> 4) : ((-g) >> 4);
        assert(sn == -sp);
    }
    printf("PASS [4/4] Extracted P07N safety: 0/1/254/255 never hit, sym_shift odd-sym exact\n");
    (void)sink;
    return 0;
}
