/*
 * bench_polar8_kernels.c — Verify & benchmark Polar8 SIMD kernels (AVX2 / scalar)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../sdk/c/sbp_polar8_kernels.h"

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static int check_eq(const char *name, const uint8_t *got, const uint8_t *ref, size_t n) {
    for (size_t i = 0; i < n; i++) {
        if (got[i] != ref[i]) {
            fprintf(stderr, "FAIL %s at [%zu]: got=0x%02X ref=0x%02X\n", name, i, got[i], ref[i]);
            return 1;
        }
    }
    return 0;
}

int main(void) {
    const size_t N = 65536;
    const int ITERS = 2000;
    uint8_t *a   = (uint8_t *)malloc(N);
    uint8_t *b   = (uint8_t *)malloc(N);
    uint8_t *ref = (uint8_t *)malloc(N);
    uint8_t *got = (uint8_t *)malloc(N);
    if (!a || !b || !ref || !got) return 2;

    uint32_t s = 0x12345678u;
    for (size_t i = 0; i < N; i++) {
        s = s * 1664525u + 1013904223u;
        a[i] = (uint8_t)(s >> 24);
        s = s * 1664525u + 1013904223u;
        b[i] = (uint8_t)(s >> 24);
    }

    int fails = 0;
    printf("=== SBP Polar8 Multi-ISA Kernel Verification & Benchmark (N=%zu, ITERS=%d) ===\n", N, ITERS);
#if defined(__AVX2__)
    printf("Active backend: AVX2 (32 lanes/op)\n\n");
    p8_44_mul_scalar_n(a, b, ref, N);      p8_44_mul_avx2_n(a, b, got, N);      fails += check_eq("p8_44_mul", got, ref, N);
    p8_44_div_scalar_n(a, b, ref, N);      p8_44_div_avx2_n(a, b, got, N);      fails += check_eq("p8_44_div", got, ref, N);
    p8_44_conj_scalar_n(a, ref, N);        p8_44_conj_avx2_n(a, got, N);        fails += check_eq("p8_44_conj", got, ref, N);
    p8_44_neg_scalar_n(a, ref, N);         p8_44_neg_avx2_n(a, got, N);         fails += check_eq("p8_44_neg", got, ref, N);
    p8_44_rot90_scalar_n(a, ref, N);       p8_44_rot90_avx2_n(a, got, N);       fails += check_eq("p8_44_rot90", got, ref, N);
    p8_71_mul_scalar_n(a, b, ref, N);      p8_71_mul_avx2_n(a, b, got, N);      fails += check_eq("p8_71_mul", got, ref, N);
    p8_conv_44_to_71_scalar_n(a, ref, N);  p8_conv_44_to_71_avx2_n(a, got, N);  fails += check_eq("p8_conv_44_to_71", got, ref, N);
    if (fails == 0) printf("Bit-exact parity: 7 / 7 AVX2 kernels match scalar reference (0 mismatches)\n\n");

    volatile uint8_t sink = 0;
    double total_ops = (double)N * (double)ITERS;
    double t0, dt;

    t0 = now_ns(); for (int k = 0; k < ITERS; k++) { p8_44_mul_avx2_n(a, b, got, N); sink ^= got[k & 255]; } dt = (now_ns() - t0) / 1e9;
    printf("  p8_44_mul_avx2        : %6.2f Gops/s\n", (total_ops / 1e9) / dt);

    t0 = now_ns(); for (int k = 0; k < ITERS; k++) { p8_44_div_avx2_n(a, b, got, N); sink ^= got[k & 255]; } dt = (now_ns() - t0) / 1e9;
    printf("  p8_44_div_avx2        : %6.2f Gops/s\n", (total_ops / 1e9) / dt);

    t0 = now_ns(); for (int k = 0; k < ITERS; k++) { p8_44_conj_avx2_n(a, got, N); sink ^= got[k & 255]; } dt = (now_ns() - t0) / 1e9;
    printf("  p8_44_conj_avx2       : %6.2f Gops/s\n", (total_ops / 1e9) / dt);

    t0 = now_ns(); for (int k = 0; k < ITERS; k++) { p8_44_neg_avx2_n(a, got, N); sink ^= got[k & 255]; } dt = (now_ns() - t0) / 1e9;
    printf("  p8_44_neg_avx2        : %6.2f Gops/s\n", (total_ops / 1e9) / dt);

    t0 = now_ns(); for (int k = 0; k < ITERS; k++) { p8_44_rot90_avx2_n(a, got, N); sink ^= got[k & 255]; } dt = (now_ns() - t0) / 1e9;
    printf("  p8_44_rot90_avx2      : %6.2f Gops/s\n", (total_ops / 1e9) / dt);

    t0 = now_ns(); for (int k = 0; k < ITERS; k++) { p8_71_mul_avx2_n(a, b, got, N); sink ^= got[k & 255]; } dt = (now_ns() - t0) / 1e9;
    printf("  p8_71_mul_avx2        : %6.2f Gops/s\n", (total_ops / 1e9) / dt);

    t0 = now_ns(); for (int k = 0; k < ITERS; k++) { p8_conv_44_to_71_avx2_n(a, got, N); sink ^= got[k & 255]; } dt = (now_ns() - t0) / 1e9;
    printf("  p8_conv_44_to_71_avx2 : %6.2f Gops/s\n", (total_ops / 1e9) / dt);

    (void)sink;
#else
    printf("Active backend: scalar fallback (compile with -mavx2 for AVX2 benchmark)\n");
#endif
    free(a); free(b); free(ref); free(got);
    return fails ? 1 : 0;
}
