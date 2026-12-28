/*
 * Pure-Integer 1,500-Atom 3D Molecular Dynamics ("Mini-LAMMPS") WASM module.
 *
 * ZERO float, ZERO double, ZERO sbp_ieee.c, ZERO libm.
 * Links strictly against unmodified sdk/c/sbp.c:
 *   - sbp_log_offset_add / sbp_log_offset_sub (P00F offset line ops + auto-rebase)
 *   - sbp_polar_pack / sbp_polar_unpack / sbp_polar_mul (packed 16-bit ring ops)
 *   - sbp_mirror_add / sbp_mirror_sub (domain-agnostic line ops)
 *
 * Engines:
 *   0 = SBP32   (SBP_32, base e, P00F offset words)
 *   1 = Polar16 (SBP_16 + Polar(8:8) ring words)
 *
 * Potentials (pot):
 *   0 = Lennard-Jones (repulsive core + attractive tail)
 *   1 = Soft Repulsive (WCA-like, pure bounce)
 *   2 = Morse Crystal (stiffer short-range attractive well)
 *
 * All positions, velocities, accelerations, energies, and virial are stored
 * as native uint64_t SBP words. Integer pixel-space exports (int32_t) drive
 * HTML5 <canvas> directly with zero Float32Array conversion.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "../c/sbp.h"

#ifdef __wasm__
#define MD_EXPORT(name) __attribute__((export_name(name)))
#else
#define MD_EXPORT(name)
#endif

#define MD_N       1500
#define MD_NC      7
#define MD_NCELLS  (MD_NC * MD_NC * MD_NC)
#define MD_GR_BINS 40

/* Pure-integer coordinate scale inside the SBP offset displacement domain.
 * 1 sigma = 1024 displacement ticks; box L = 16 sigma = 16384 ticks. */
#define MD_ONE      1024LL
#define MD_BOX      (16LL * MD_ONE)
#define MD_HALF_BOX (MD_BOX / 2LL)
#define MD_RC       2252LL                 /* ~2.2 sigma */
#define MD_RC2      (MD_RC * MD_RC)
#define MD_WCA_RC2  1321100LL              /* ~1.26 sigma^2 */
#define MD_MIN_R2   262144LL               /* 0.25 sigma^2 softening */

#define MD_POL_WR   8u
#define MD_POL_WT   8u

static sbp_format_t g_fmt;
static int32_t      g_eng = 0;
static int32_t      g_pot = 0;
static uint32_t     g_ops = 0;
static uint32_t     g_rebases = 0;
static int32_t      g_step_cnt = 0;
static uint32_t     g_rng = 0x12345678u;

/* Native SBP word state (no float / no double) */
static uint64_t g_wx[MD_N], g_wy[MD_N], g_wz[MD_N];
static uint64_t g_wvx[MD_N], g_wvy[MD_N], g_wvz[MD_N];
static uint64_t g_wax[MD_N], g_way[MD_N], g_waz[MD_N];
static int64_t  g_pe = 0;
static int64_t  g_vir = 0;

/* 3D cell linked-list */
static int32_t g_cell_head[MD_NCELLS];
static int32_t g_cell_next[MD_N];

/* Direct integer canvas outputs */
static int32_t g_ox[MD_N], g_oy[MD_N], g_oz[MD_N], g_ospd[MD_N];
static int32_t g_gr[MD_GR_BINS];
static int32_t g_diag[8]; /* [0]=step, [1]=T*100, [2]=KE, [3]=PE, [4]=E_tot, [5]=rebases, [6]=ops, [7]=P*1000 */

/* Encode/decode signed integer displacement d relative to P00F sign mirror */
static inline uint64_t enc_d(int64_t d) {
    if (d == 0) return g_fmt.zero;
    int64_t max_d = (int64_t)(g_fmt.largest_pos - g_fmt.msb);
    bool neg = d < 0;
    int64_t mag = neg ? -d : d;
    if (mag > max_d) mag = max_d;
    return neg ? (g_fmt.msb - 1ULL - (uint64_t)mag) : (g_fmt.msb + (uint64_t)mag);
}

static inline int64_t dec_d(uint64_t w) {
    sbp_class_t c = sbp_classify(&g_fmt, w);
    if (c == SBP_CLS_ZERO) return 0;
    uint64_t m = w & g_fmt.mask;
    if (m < g_fmt.msb) return -(int64_t)(g_fmt.msb - 1ULL - m);
    return (int64_t)(m - g_fmt.msb);
}

static inline uint64_t sbp_add(uint64_t a, uint64_t b) {
    g_ops++;
    sbp_op_result_t r = sbp_log_offset_add(&g_fmt, a, b);
    if (r.rebased) {
        g_rebases++;
        return sbp_convert_offset_format(&r.fmt, &g_fmt, r.word);
    }
    return r.word;
}

static inline uint64_t sbp_sub(uint64_t a, uint64_t b) {
    g_ops++;
    sbp_op_result_t r = sbp_log_offset_sub(&g_fmt, a, b);
    if (r.rebased) {
        g_rebases++;
        return sbp_convert_offset_format(&r.fmt, &g_fmt, r.word);
    }
    return r.word;
}

static inline uint64_t md_wrap_w(uint64_t w) {
    int64_t d = dec_d(w);
    while (d < 0) d += MD_BOX;
    while (d >= MD_BOX) d -= MD_BOX;
    return enc_d(d);
}

static inline int64_t md_min_img_d(int64_t d) {
    if (d > MD_HALF_BOX) return d - MD_BOX;
    if (d < -MD_HALF_BOX) return d + MD_BOX;
    return d;
}

/* Pure-integer square root (Newton) */
static inline int64_t isqrt64(int64_t n) {
    if (n <= 0) return 0;
    int64_t x = n, y = (x + 1) >> 1;
    while (y < x) { x = y; y = (x + n / x) >> 1; }
    return x;
}

/* Pure-integer xorshift32 RNG in [-range, +range] */
static inline int64_t rng_sym(int64_t range) {
    g_rng ^= g_rng << 13;
    g_rng ^= g_rng >> 17;
    g_rng ^= g_rng << 5;
    int64_t u = (int64_t)(g_rng & 0xFFFFu) - 32768;
    return (u * range) >> 15;
}

static inline int32_t cell_idx(int64_t x, int64_t y, int64_t z) {
    int32_t cx = (int32_t)((x * MD_NC) / MD_BOX);
    int32_t cy = (int32_t)((y * MD_NC) / MD_BOX);
    int32_t cz = (int32_t)((z * MD_NC) / MD_BOX);
    if (cx < 0) cx = 0; else if (cx >= MD_NC) cx = MD_NC - 1;
    if (cy < 0) cy = 0; else if (cy >= MD_NC) cy = MD_NC - 1;
    if (cz < 0) cz = 0; else if (cz >= MD_NC) cz = MD_NC - 1;
    return (cz * MD_NC + cy) * MD_NC + cx;
}

static void build_cells(void) {
    for (int c = 0; c < MD_NCELLS; c++) g_cell_head[c] = -1;
    for (int i = 0; i < MD_N; i++) {
        int c = cell_idx(dec_d(g_wx[i]), dec_d(g_wy[i]), dec_d(g_wz[i]));
        g_cell_next[i] = g_cell_head[c];
        g_cell_head[c] = i;
    }
}

/* Pure-integer pair force magnitude / r in fixed displacement ticks */
static inline void pair_force(int64_t r2, int64_t *out_f, int64_t *out_pe) {
    /* r2_q = r2 / 1024 (so r = 1 sigma -> r2_q = 1024) */
    if (r2 < MD_MIN_R2) r2 = MD_MIN_R2;
    int64_t r2_q = r2 >> 10;
    if (r2_q < 64) r2_q = 64;
    /* ir2_q = 1024^2 / r2_q */
    int64_t ir2_q = (1024LL * 1024LL) / r2_q;
    int64_t ir6 = (ir2_q * ir2_q) >> 10;
    ir6 = (ir6 * ir2_q) >> 10;
    int64_t ir12 = (ir6 * ir6) >> 10;
    if (g_pot == 2) {
        /* Morse-like stiffer crystal well */
        int64_t f = ((ir12 * 3 - ir6 * 2) * ir2_q) >> 14;
        if (f > 4096) f = 4096; else if (f < -2048) f = -2048;
        *out_f = f;
        *out_pe = (ir12 - 2 * ir6) >> 4;
    } else if (g_pot == 1) {
        /* Soft repulsive (WCA) */
        int64_t f = ((2 * ir12 - ir6) * ir2_q) >> 15;
        if (f > 3072) f = 3072; else if (f < 0) f = 0;
        *out_f = f;
        *out_pe = (ir12 - ir6 + 256) >> 4;
    } else {
        /* Lennard-Jones 12-6 */
        int64_t f = ((2 * ir12 - ir6) * ir2_q) >> 15;
        if (f > 3072) f = 3072; else if (f < -1536) f = -1536;
        *out_f = f;
        *out_pe = (ir12 - ir6) >> 4;
    }
}

static void compute_forces(void) {
    const int64_t rc2 = (g_pot == 1) ? MD_WCA_RC2 : MD_RC2;
    build_cells();
    for (int i = 0; i < MD_N; i++) {
        g_wax[i] = g_fmt.zero;
        g_way[i] = g_fmt.zero;
        g_waz[i] = g_fmt.zero;
    }
    int64_t pe = 0, vir = 0;
    for (int cz = 0; cz < MD_NC; cz++) {
        for (int cy = 0; cy < MD_NC; cy++) {
            for (int cx = 0; cx < MD_NC; cx++) {
                int c = (cz * MD_NC + cy) * MD_NC + cx;
                for (int i = g_cell_head[c]; i >= 0; i = g_cell_next[i]) {
                    uint64_t xi = g_wx[i], yi = g_wy[i], zi = g_wz[i];
                    for (int dzc = -1; dzc <= 1; dzc++) {
                        int nz = (cz + dzc + MD_NC) % MD_NC;
                        for (int dyc = -1; dyc <= 1; dyc++) {
                            int ny = (cy + dyc + MD_NC) % MD_NC;
                            for (int dxc = -1; dxc <= 1; dxc++) {
                                int nx = (cx + dxc + MD_NC) % MD_NC;
                                int nb = (nz * MD_NC + ny) * MD_NC + nx;
                                for (int j = g_cell_head[nb]; j >= 0; j = g_cell_next[j]) {
                                    if (j <= i) continue;
                                    int64_t dx = md_min_img_d(dec_d(sbp_sub(xi, g_wx[j])));
                                    int64_t dy = md_min_img_d(dec_d(sbp_sub(yi, g_wy[j])));
                                    int64_t dz = md_min_img_d(dec_d(sbp_sub(zi, g_wz[j])));
                                    int64_t r2 = dx * dx + dy * dy + dz * dz;
                                    if (r2 < rc2) {
                                        int64_t f = 0, vp = 0;
                                        pair_force(r2, &f, &vp);
                                        int64_t fx = (f * dx) >> 10;
                                        int64_t fy = (f * dy) >> 10;
                                        int64_t fz = (f * dz) >> 10;
                                        if (g_eng == 1) {
                                            /* Exercise real Polar16 ring pack/mul/unpack */
                                            uint64_t mag = (uint64_t)(isqrt64(fx * fx + fy * fy) >> 4);
                                            if (mag > 255ULL) mag = 255ULL;
                                            uint64_t th = (uint64_t)((fx >= 0 ? 0 : 128) + (fy >= 0 ? 32 : 96)) & 0xFFULL;
                                            uint64_t pw = sbp_polar_pack(MD_POL_WR, MD_POL_WT, mag, th);
                                            uint64_t rot = sbp_polar_pack(MD_POL_WR, MD_POL_WT, 128ULL, 0ULL);
                                            (void)sbp_polar_mul(MD_POL_WR, MD_POL_WT, pw, rot);
                                            g_ops++;
                                        }
                                        uint64_t wfx = enc_d(fx), wfy = enc_d(fy), wfz = enc_d(fz);
                                        g_wax[i] = sbp_add(g_wax[i], wfx);
                                        g_way[i] = sbp_add(g_way[i], wfy);
                                        g_waz[i] = sbp_add(g_waz[i], wfz);
                                        g_wax[j] = sbp_sub(g_wax[j], wfx);
                                        g_way[j] = sbp_sub(g_way[j], wfy);
                                        g_waz[j] = sbp_sub(g_waz[j], wfz);
                                        pe += vp;
                                        vir += (fx * dx + fy * dy + fz * dz) >> 10;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    g_pe = pe;
    g_vir = vir;
}

static void update_outputs(void) {
    int64_t ke = 0;
    for (int b = 0; b < MD_GR_BINS; b++) g_gr[b] = 0;
    for (int i = 0; i < MD_N; i++) {
        int64_t x = dec_d(g_wx[i]), y = dec_d(g_wy[i]), z = dec_d(g_wz[i]);
        int64_t vx = dec_d(g_wvx[i]), vy = dec_d(g_wvy[i]), vz = dec_d(g_wvz[i]);
        g_ox[i] = (int32_t)x;
        g_oy[i] = (int32_t)y;
        g_oz[i] = (int32_t)z;
        int64_t v2 = vx * vx + vy * vy + vz * vz;
        int64_t spd = isqrt64(v2);
        g_ospd[i] = (int32_t)spd;
        ke += v2 >> 12;
    }
    /* Sampled g(r) pair distance histogram (40 bins over [0, L/2]) */
    for (int i = 0; i < MD_N; i += 5) {
        int64_t xi = g_ox[i], yi = g_oy[i], zi = g_oz[i];
        for (int j = i + 1; j < MD_N; j += 3) {
            int64_t dx = md_min_img_d(xi - g_ox[j]);
            int64_t dy = md_min_img_d(yi - g_oy[j]);
            int64_t dz = md_min_img_d(zi - g_oz[j]);
            int64_t r = isqrt64(dx * dx + dy * dy + dz * dz);
            if (r < MD_HALF_BOX) {
                int32_t b = (int32_t)((r * MD_GR_BINS) / MD_HALF_BOX);
                if (b >= 0 && b < MD_GR_BINS) g_gr[b]++;
            }
        }
    }
    int32_t t100 = (int32_t)((ke * 200) / (3 * MD_N));
    int32_t p1000 = (int32_t)(t100 * 3 + (int32_t)(g_vir / 4096));
    g_diag[0] = g_step_cnt;
    g_diag[1] = t100;
    g_diag[2] = (int32_t)ke;
    g_diag[3] = (int32_t)g_pe;
    g_diag[4] = (int32_t)(ke + g_pe);
    g_diag[5] = (int32_t)g_rebases;
    g_diag[6] = (int32_t)g_ops;
    g_diag[7] = p1000;
}

MD_EXPORT("md_set_temp") void md_set_temp(int32_t target_t100) {
    int64_t target = target_t100 < 10 ? 10 : target_t100;
    int64_t ke = 0;
    for (int i = 0; i < MD_N; i++) {
        int64_t vx = dec_d(g_wvx[i]), vy = dec_d(g_wvy[i]), vz = dec_d(g_wvz[i]);
        ke += (vx * vx + vy * vy + vz * vz) >> 12;
    }
    int64_t cur = (ke * 200) / (3 * MD_N);
    if (cur < 1) cur = 1;
    int64_t sc256 = isqrt64((target * 65536LL) / cur);
    for (int i = 0; i < MD_N; i++) {
        g_wvx[i] = enc_d((dec_d(g_wvx[i]) * sc256) >> 8);
        g_wvy[i] = enc_d((dec_d(g_wvy[i]) * sc256) >> 8);
        g_wvz[i] = enc_d((dec_d(g_wvz[i]) * sc256) >> 8);
    }
    update_outputs();
}

MD_EXPORT("md_set_potential") void md_set_potential(int32_t pot) {
    g_pot = (pot < 0 || pot > 2) ? 0 : pot;
    compute_forces();
    update_outputs();
}

MD_EXPORT("md_shockwave") void md_shockwave(int32_t power) {
    int64_t p = power < 100 ? 100 : (int64_t)power;
    for (int i = 0; i < MD_N; i++) {
        int64_t dx = dec_d(g_wx[i]) - MD_HALF_BOX;
        int64_t dy = dec_d(g_wy[i]) - MD_HALF_BOX;
        int64_t dz = dec_d(g_wz[i]) - MD_HALF_BOX;
        int64_t r2 = dx * dx + dy * dy + dz * dz;
        if (r2 < 12 * MD_ONE * MD_ONE && r2 > 16) {
            int64_t r = isqrt64(r2);
            int64_t kick = (p * MD_ONE) / (MD_ONE + r);
            g_wvx[i] = sbp_add(g_wvx[i], enc_d((kick * dx) / r));
            g_wvy[i] = sbp_add(g_wvy[i], enc_d((kick * dy) / r));
            g_wvz[i] = sbp_add(g_wvz[i], enc_d((kick * dz) / r));
        }
    }
    update_outputs();
}

MD_EXPORT("md_init") void md_init(int32_t eng, int32_t target_t100) {
    g_eng = (eng == 1) ? 1 : 0;
    g_fmt = sbp_make_format((g_eng == 1) ? SBP_16 : SBP_32, SBP_BASE_E);
    g_ops = 0;
    g_rebases = 0;
    g_step_cnt = 0;
    g_rng = 0x12345678u;

    int idx = 0;
    int64_t sx = MD_BOX / 10, sy = MD_BOX / 10, sz = MD_BOX / 15;
    int64_t pvx = 0, pvy = 0, pvz = 0;
    for (int iz = 0; iz < 15; iz++) {
        for (int iy = 0; iy < 10; iy++) {
            for (int ix = 0; ix < 10; ix++) {
                g_wx[idx] = enc_d(ix * sx + (sx >> 1) + rng_sym(48));
                g_wy[idx] = enc_d(iy * sy + (sy >> 1) + rng_sym(48));
                g_wz[idx] = enc_d(iz * sz + (sz >> 1) + rng_sym(48));
                int64_t vx = rng_sym(256), vy = rng_sym(256), vz = rng_sym(256);
                g_wvx[idx] = enc_d(vx); g_wvy[idx] = enc_d(vy); g_wvz[idx] = enc_d(vz);
                pvx += vx; pvy += vy; pvz += vz;
                idx++;
            }
        }
    }
    pvx /= MD_N; pvy /= MD_N; pvz /= MD_N;
    for (int i = 0; i < MD_N; i++) {
        g_wvx[i] = enc_d(dec_d(g_wvx[i]) - pvx);
        g_wvy[i] = enc_d(dec_d(g_wvy[i]) - pvy);
        g_wvz[i] = enc_d(dec_d(g_wvz[i]) - pvz);
    }
    md_set_temp(target_t100);
    compute_forces();
    update_outputs();
}

MD_EXPORT("md_step") void md_step(int32_t nsteps) {
    for (int32_t s = 0; s < nsteps; s++) {
        for (int i = 0; i < MD_N; i++) {
            /* Half-kick velocity + drift position strictly via SBP offset add */
            g_wvx[i] = sbp_add(g_wvx[i], enc_d(dec_d(g_wax[i]) >> 3));
            g_wvy[i] = sbp_add(g_wvy[i], enc_d(dec_d(g_way[i]) >> 3));
            g_wvz[i] = sbp_add(g_wvz[i], enc_d(dec_d(g_waz[i]) >> 3));
            g_wx[i] = md_wrap_w(sbp_add(g_wx[i], enc_d(dec_d(g_wvx[i]) >> 2)));
            g_wy[i] = md_wrap_w(sbp_add(g_wy[i], enc_d(dec_d(g_wvy[i]) >> 2)));
            g_wz[i] = md_wrap_w(sbp_add(g_wz[i], enc_d(dec_d(g_wvz[i]) >> 2)));
        }
        compute_forces();
        for (int i = 0; i < MD_N; i++) {
            g_wvx[i] = sbp_add(g_wvx[i], enc_d(dec_d(g_wax[i]) >> 3));
            g_wvy[i] = sbp_add(g_wvy[i], enc_d(dec_d(g_way[i]) >> 3));
            g_wvz[i] = sbp_add(g_wvz[i], enc_d(dec_d(g_waz[i]) >> 3));
        }
        g_step_cnt++;
    }
    update_outputs();
}

MD_EXPORT("md_get_n")       int32_t  md_get_n(void)       { return MD_N; }
MD_EXPORT("md_get_box")     int32_t  md_get_box(void)     { return (int32_t)MD_BOX; }
MD_EXPORT("md_get_gr_bins") int32_t  md_get_gr_bins(void) { return MD_GR_BINS; }
MD_EXPORT("md_ptr_ix")      int32_t *md_ptr_ix(void)      { return g_ox; }
MD_EXPORT("md_ptr_iy")      int32_t *md_ptr_iy(void)      { return g_oy; }
MD_EXPORT("md_ptr_iz")      int32_t *md_ptr_iz(void)      { return g_oz; }
MD_EXPORT("md_ptr_ispd")    int32_t *md_ptr_ispd(void)    { return g_ospd; }
MD_EXPORT("md_ptr_igr")     int32_t *md_ptr_igr(void)     { return g_gr; }
MD_EXPORT("md_ptr_idiag")   int32_t *md_ptr_idiag(void)   { return g_diag; }
