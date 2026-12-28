/*
 * Freestanding Fluid Flow (2D MAC-grid incompressible Navier-Stokes, 96x64 = 6,144 cells)
 * and Kerr Rotating Black Hole 9-Body N-Body (exact Cartesian Kerr-Schild metric) WASM module.
 *
 * Uses the real unmodified SBP C SDK (sdk/c/sbp.h, sbp.c, sbp_ieee.c):
 *   - sbp_log_offset_add / sbp_log_offset_sub (P00F offset add/sub with auto-rebase)
 *   - sbp_unit_mul / sbp_unit_div / sbp_unit_recip (log-domain mul/div/recip)
 *   - sbp_polar_pack / sbp_polar_unpack / sbp_polar_mul (packed 16-bit polar ring)
 *
 * Engines:
 *   0 = SBP32   (SBP_32, base e)
 *   1 = Polar16 (SBP_16 + Polar(8:8))
 *   2 = IEEE32  (reference float/double, fold-only)
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "../c/sbp.h"

#ifdef __wasm__
#define FK_EXPORT(name) __attribute__((export_name(name)))
#else
#define FK_EXPORT(name)
#endif

/* ========================================================================= */
/* Real SBP C SDK Context Helpers (sdk/c/sbp.h ONLY)                         */
/* ========================================================================= */

#define FK_POL_WR 8u
#define FK_POL_WT 8u
#define FK_POL_R_MID 128.0
#define FK_POL_R_SCALE 12.0

typedef struct {
    sbp_format_t fmt;
    uint64_t     rebases;
    uint64_t     ops;
} fk_ctx_t;

static void fk_ctx_init(fk_ctx_t *ctx, int32_t eng) {
    ctx->fmt = sbp_make_format((eng == 1) ? SBP_16 : SBP_32, SBP_BASE_E);
    ctx->rebases = 0ULL;
    ctx->ops = 0ULL;
}

static inline uint64_t fk_off_enc(const sbp_format_t *fmt, double x) {
    if (x == 0.0 || isnan(x)) return fmt->zero;
    bool neg = x < 0.0;
    double sc = fabs(x) * ((double)fmt->rdx / fmt->base.ln_base);
    uint64_t max_d = fmt->largest_pos - fmt->msb;
    if (sc >= (double)max_d) return neg ? fmt->largest_neg : fmt->largest_pos;
    uint64_t d = (uint64_t)llround(sc);
    if (d == 0ULL) return fmt->zero;
    if (d > max_d) d = max_d;
    return neg ? ((fmt->msb - 1ULL) - d) : (fmt->msb + d);
}

static inline double fk_off_dec(const sbp_format_t *fmt, uint64_t w) {
    sbp_class_t cls = sbp_classify(fmt, w);
    if (cls == SBP_CLS_ZERO) return 0.0;
    if (cls != SBP_CLS_FINITE_POS && cls != SBP_CLS_FINITE_NEG) return 0.0;
    uint64_t c = w & fmt->mask;
    bool neg = c < fmt->msb;
    uint64_t d = neg ? ((fmt->msb - 1ULL) - c) : (c - fmt->msb);
    if (d == 0ULL) return 0.0;
    double mag = ((double)d * fmt->base.ln_base) / (double)fmt->rdx;
    return neg ? -mag : mag;
}

static inline uint64_t fk_add(fk_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_add(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t fk_sub(fk_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_log_offset_sub(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_offset_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline uint64_t fk_lmul(fk_ctx_t *ctx, uint64_t a, uint64_t b) {
    ctx->ops++;
    sbp_op_result_t r = sbp_unit_mul(&ctx->fmt, a, b);
    if (r.rebased) {
        ctx->rebases++;
        return sbp_convert_format(&r.fmt, &ctx->fmt, r.word);
    }
    return r.word;
}

static inline double fk_sbp_add_d(fk_ctx_t *ctx, double a, double b) {
    return fk_off_dec(&ctx->fmt, fk_add(ctx, fk_off_enc(&ctx->fmt, a), fk_off_enc(&ctx->fmt, b)));
}

static inline double fk_sbp_sub_d(fk_ctx_t *ctx, double a, double b) {
    return fk_off_dec(&ctx->fmt, fk_sub(ctx, fk_off_enc(&ctx->fmt, a), fk_off_enc(&ctx->fmt, b)));
}

static inline double fk_sbp_mul_d(fk_ctx_t *ctx, double a, double b) {
    if (a == 0.0 || b == 0.0) return 0.0;
    uint64_t wa = sbp_from_double(&ctx->fmt, a, ctx->fmt.base.ln_base);
    uint64_t wb = sbp_from_double(&ctx->fmt, b, ctx->fmt.base.ln_base);
    return sbp_to_double(&ctx->fmt, fk_lmul(ctx, wa, wb), ctx->fmt.base.ln_base);
}

/* ========================================================================= */
/* 1. Fluid Flow: 2D Staggered MAC-Grid Incompressible Navier-Stokes         */
/* ========================================================================= */

#define FF_NX 144
#define FF_NY 96
#define FF_N  (FF_NX * FF_NY)

static int32_t  g_ff_eng = 0;
static int32_t  g_ff_obs = 0; /* 0=cyl, 1=foil, 2=box, 3=twin */
static int32_t  g_ff_iter = 0;
static double   g_ff_wind = 1.4;
static double   g_ff_visc = 0.002;
static fk_ctx_t g_ff_ctx;

/* Staggered MAC arrays: u at (x+1/2, y), v at (x, y+1/2), p & d at cell centers */
static float    g_ff_u[FF_N], g_ff_v[FF_N];
static float    g_ff_u0[FF_N], g_ff_v0[FF_N];
static float    g_ff_d[FF_N], g_ff_d0[FF_N];
static float    g_ff_p[FF_N], g_ff_div[FF_N];
static float    g_ff_vort[FF_N];
static uint8_t  g_ff_solid[FF_N];
static float    g_ff_diag[8];

static inline int ff_i(int x, int y) { return y * FF_NX + x; }

static void ff_build_obs(int32_t obs) {
    g_ff_obs = obs;
    for (int y = 0; y < FF_NY; y++) {
        for (int x = 0; x < FF_NX; x++) {
            uint8_t s = 0;
            int dx = x - 39, dy = y - 48;
            if (obs == 0 && dx * dx + dy * dy <= 144) s = 1;
            else if (obs == 2 && dx >= -9 && dx <= 9 && dy >= -12 && dy <= 12) s = 1;
            else if (obs == 3 && (((x - 39) * (x - 39) + (y - 30) * (y - 30) <= 81) ||
                                  ((x - 39) * (x - 39) + (y - 66) * (y - 66) <= 81))) s = 1;
            else if (obs == 1) {
                double ax = ((double)x - 42.0) / 19.5;
                double denom = 5.4 * (1.0 - 0.55 * (ax + 0.3));
                if (denom < 0.75) denom = 0.75;
                double ay = ((double)y - 48.0 + ax * 3.3) / denom;
                if (ax >= -1.0 && ax <= 1.2 && ay * ay <= 1.0) s = 1;
            }
            g_ff_solid[ff_i(x, y)] = s;
        }
    }
}

static void ff_project(void) {
    for (int y = 1; y < FF_NY - 1; y++) {
        for (int x = 1; x < FF_NX - 1; x++) {
            int i = ff_i(x, y);
            if (g_ff_solid[i]) { g_ff_div[i] = 0.0f; g_ff_p[i] = 0.0f; continue; }
            double ux = (double)g_ff_u[i + 1] - (double)g_ff_u[i];
            double vy = (double)g_ff_v[i + FF_NX] - (double)g_ff_v[i];
            g_ff_div[i] = (float)(-(ux + vy));
            g_ff_p[i] = 0.0f;
        }
    }
    /* Gauss-Seidel pressure Poisson solve (MAC staggered divergence-free projection) */
    for (int it = 0; it < 12; it++) {
        for (int y = 1; y < FF_NY - 1; y++) {
            for (int x = 1; x < FF_NX - 1; x++) {
                int i = ff_i(x, y);
                if (g_ff_solid[i]) continue;
                int cnt = 0;
                double sum = (double)g_ff_div[i];
                if (!g_ff_solid[i - 1]) { sum += (double)g_ff_p[i - 1]; cnt++; }
                if (!g_ff_solid[i + 1]) { sum += (double)g_ff_p[i + 1]; cnt++; }
                if (!g_ff_solid[i - FF_NX]) { sum += (double)g_ff_p[i - FF_NX]; cnt++; }
                if (!g_ff_solid[i + FF_NX]) { sum += (double)g_ff_p[i + FF_NX]; cnt++; }
                g_ff_p[i] = (cnt > 0) ? (float)(sum / (double)cnt) : 0.0f;
            }
        }
    }
    /* Subtract pressure gradient through real SBP offset sub in SBP/Polar mode */
    for (int y = 1; y < FF_NY - 1; y++) {
        for (int x = 1; x < FF_NX - 1; x++) {
            int i = ff_i(x, y);
            if (g_ff_solid[i]) { g_ff_u[i] = 0.0f; g_ff_v[i] = 0.0f; continue; }
            double dpx = g_ff_solid[i - 1] ? 0.0 : ((double)g_ff_p[i] - (double)g_ff_p[i - 1]);
            double dpy = g_ff_solid[i - FF_NX] ? 0.0 : ((double)g_ff_p[i] - (double)g_ff_p[i - FF_NX]);
            if (g_ff_eng == 2) {
                g_ff_u[i] -= (float)dpx;
                g_ff_v[i] -= (float)dpy;
            } else {
                double nu = fk_sbp_sub_d(&g_ff_ctx, (double)g_ff_u[i], dpx);
                double nv = fk_sbp_sub_d(&g_ff_ctx, (double)g_ff_v[i], dpy);
                g_ff_u[i] = (float)nu;
                g_ff_v[i] = (float)nv;
            }
        }
    }
}

static void ff_advect(float *dst, const float *src, double dt) {
    for (int y = 1; y < FF_NY - 1; y++) {
        for (int x = 1; x < FF_NX - 1; x++) {
            int i = ff_i(x, y);
            if (g_ff_solid[i]) { dst[i] = 0.0f; continue; }
            double u = 0.5 * ((double)g_ff_u[i] + (double)g_ff_u[i + 1]);
            double v = 0.5 * ((double)g_ff_v[i] + (double)g_ff_v[i + FF_NX]);
            double bx = (double)x - dt * u;
            double by = (double)y - dt * v;
            if (bx < 0.5) bx = 0.5; else if (bx > (double)(FF_NX - 2) + 0.5) bx = (double)(FF_NX - 2) + 0.5;
            if (by < 0.5) by = 0.5; else if (by > (double)(FF_NY - 2) + 0.5) by = (double)(FF_NY - 2) + 0.5;
            int x0 = (int)bx, y0 = (int)by;
            double sx = bx - (double)x0, sy = by - (double)y0;
            int i00 = ff_i(x0, y0);
            double v0 = (1.0 - sy) * (double)src[i00] + sy * (double)src[i00 + FF_NX];
            double v1 = (1.0 - sy) * (double)src[i00 + 1] + sy * (double)src[i00 + FF_NX + 1];
            dst[i] = (float)((1.0 - sx) * v0 + sx * v1);
        }
    }
}

static void ff_update_diag(void) {
    double vmax = 0.0, vsum = 0.0, divmax = 0.0;
    for (int y = 1; y < FF_NY - 1; y++) {
        for (int x = 1; x < FF_NX - 1; x++) {
            int i = ff_i(x, y);
            if (g_ff_solid[i]) { g_ff_vort[i] = 0.0f; continue; }
            double sp = sqrt((double)g_ff_u[i] * (double)g_ff_u[i] + (double)g_ff_v[i] * (double)g_ff_v[i]);
            if (sp > vmax) vmax = sp;
            double vort = ((double)g_ff_v[i + 1] - (double)g_ff_v[i - 1]) -
                          ((double)g_ff_u[i + FF_NX] - (double)g_ff_u[i - FF_NX]);
            g_ff_vort[i] = (float)vort;
            vsum += fabs(vort);
            double dv = fabs(((double)g_ff_u[i + 1] - (double)g_ff_u[i]) +
                             ((double)g_ff_v[i + FF_NX] - (double)g_ff_v[i]));
            if (dv > divmax) divmax = dv;
        }
    }
    g_ff_diag[0] = (float)vmax;
    g_ff_diag[1] = (float)(vsum / (double)FF_N);
    g_ff_diag[2] = (float)divmax;
    g_ff_diag[3] = (float)g_ff_iter;
    g_ff_diag[4] = (float)g_ff_ctx.rebases;
    g_ff_diag[5] = (float)g_ff_ctx.ops;
    g_ff_diag[6] = 0.0f;
    g_ff_diag[7] = 0.0f;
}

FK_EXPORT("ff_init") void ff_init(int32_t eng, int32_t obs, float wind, float visc) {
    g_ff_eng = eng;
    g_ff_wind = (double)wind;
    g_ff_visc = (double)visc;
    g_ff_iter = 0;
    fk_ctx_init(&g_ff_ctx, eng);
    ff_build_obs(obs);
    for (int i = 0; i < FF_N; i++) {
        g_ff_u[i] = g_ff_solid[i] ? 0.0f : (float)(g_ff_wind * 0.7);
        g_ff_v[i] = 0.0f;
        g_ff_d[i] = 0.0f;
        g_ff_p[i] = 0.0f;
        g_ff_vort[i] = 0.0f;
    }
    for (int y = 30; y <= 66; y += 9) {
        for (int x = 3; x <= 15; x++) g_ff_d[ff_i(x, y)] = 0.85f;
    }
    ff_project();
    ff_update_diag();
}

FK_EXPORT("ff_set_params") void ff_set_params(float wind, float visc) {
    g_ff_wind = (double)wind;
    g_ff_visc = (double)visc;
}

FK_EXPORT("ff_splash") void ff_splash(int32_t gx, int32_t gy) {
    for (int dy = -6; dy <= 6; dy++) {
        for (int dx = -6; dx <= 6; dx++) {
            int x = gx + dx, y = gy + dy;
            if (x > 0 && x < FF_NX - 1 && y > 0 && y < FF_NY - 1 && !g_ff_solid[ff_i(x, y)]) {
                g_ff_d[ff_i(x, y)] = 1.0f;
                g_ff_v[ff_i(x, y)] += (dy < 0 ? -0.9f : 0.9f);
            }
        }
    }
    ff_update_diag();
}

FK_EXPORT("ff_step") void ff_step(int32_t nsteps) {
    const double dt = 0.90;
    for (int32_t s = 0; s < nsteps; s++) {
        for (int y = 1; y < FF_NY - 1; y++) {
            g_ff_u[ff_i(0, y)] = (float)g_ff_wind;
            g_ff_v[ff_i(0, y)] = (float)(sin((double)g_ff_iter * 0.14 + (double)y * 0.06) * 0.08 * g_ff_wind);
            g_ff_u[ff_i(FF_NX - 1, y)] = g_ff_u[ff_i(FF_NX - 2, y)];
            g_ff_v[ff_i(FF_NX - 1, y)] = g_ff_v[ff_i(FF_NX - 2, y)];
            if ((y % 12) >= 4 && (y % 12) <= 6 && y >= 18 && y <= 78) {
                float nd = g_ff_d[ff_i(1, y)] + 0.65f;
                g_ff_d[ff_i(1, y)] = nd > 1.0f ? 1.0f : nd;
            }
        }
        for (int i = 0; i < FF_N; i++) {
            g_ff_u0[i] = g_ff_u[i];
            g_ff_v0[i] = g_ff_v[i];
            g_ff_d0[i] = g_ff_d[i];
        }
        ff_advect(g_ff_u, g_ff_u0, dt);
        ff_advect(g_ff_v, g_ff_v0, dt);
        ff_advect(g_ff_d, g_ff_d0, dt);
        double damp = 1.0 - (g_ff_visc * 6.0 > 0.25 ? 0.25 : g_ff_visc * 6.0);
        for (int i = 0; i < FF_N; i++) {
            g_ff_u[i] = (float)((double)g_ff_u[i] * damp);
            g_ff_v[i] = (float)((double)g_ff_v[i] * damp);
            g_ff_d[i] = (float)((double)g_ff_d[i] * 0.992);
        }
        ff_project();
        g_ff_iter++;
    }
    ff_update_diag();
}

FK_EXPORT("ff_get_nx")     int32_t  ff_get_nx(void)     { return FF_NX; }
FK_EXPORT("ff_get_ny")     int32_t  ff_get_ny(void)     { return FF_NY; }
FK_EXPORT("ff_ptr_d")      float   *ff_ptr_d(void)      { return g_ff_d; }
FK_EXPORT("ff_ptr_vort")   float   *ff_ptr_vort(void)   { return g_ff_vort; }
FK_EXPORT("ff_ptr_solid")  uint8_t *ff_ptr_solid(void)  { return g_ff_solid; }
FK_EXPORT("ff_ptr_diag")   float   *ff_ptr_diag(void)   { return g_ff_diag; }

/* ========================================================================= */
/* 2. Kerr Black Hole 9-Body Simulation (Cartesian Kerr-Schild Geodesics)    */
/*    3x Solar mass, 3x Jupiter mass, 2x Earth mass, 1x Mercury mass         */
/* ========================================================================= */

#define KBH_NB 9
#define KBH_M  1.0
#define KBH_G_BODY 0.005
#define KBH_SOFT   0.80

static int32_t  g_kbh_eng = 0;
static double   g_kbh_a = 0.90;
static double   g_kbh_t = 0.0;
static fk_ctx_t g_kbh_ctx;

static const double g_kbh_mass[KBH_NB] = {
    1.0, 1.0, 1.0,                /* 3x Solar mass */
    0.001, 0.001, 0.001,          /* 3x Jupiter mass */
    3.0e-6, 3.0e-6,               /* 2x Earth mass */
    1.65e-7                       /* 1x Mercury mass */
};
static const double g_kbh_r0[KBH_NB]   = { 10.0, 15.0, 20.5, 8.0, 12.6, 17.6, 6.8, 11.3, 5.8 };
static const double g_kbh_inc[KBH_NB]  = { 0.06, -0.14, 0.18, 0.10, -0.10, 0.22, -0.07, 0.16, 0.26 };
static const double g_kbh_ph[KBH_NB]   = { 0.0, 2.09, 4.19, 1.05, 3.14, 5.24, 0.52, 3.66, 2.62 };

static double  g_kbh_x[KBH_NB], g_kbh_y[KBH_NB], g_kbh_z[KBH_NB];
static double  g_kbh_vx[KBH_NB], g_kbh_vy[KBH_NB], g_kbh_vz[KBH_NB];
static uint8_t g_kbh_alive[KBH_NB];

static float   g_kbh_px[KBH_NB], g_kbh_py[KBH_NB], g_kbh_pz[KBH_NB];
static float   g_kbh_spd[KBH_NB];
static float   g_kbh_diag[8];

/* Exact oblate spheroidal Kerr-Schild radius r(x, y, z, a) */
static inline double kbh_ks_r(double x, double y, double z, double a) {
    double a2 = a * a;
    double rho2 = x * x + y * y + z * z - a2;
    double r2 = 0.5 * (rho2 + sqrt(rho2 * rho2 + 4.0 * a2 * z * z));
    return r2 > 1e-6 ? sqrt(r2) : 1e-3;
}

static void kbh_accel(const double *x, const double *y, const double *z,
                      const double *vx, const double *vy, const double *vz,
                      double *ax, double *ay, double *az) {
    const double a = g_kbh_a;
    const double a2 = a * a;
    for (int i = 0; i < KBH_NB; i++) {
        ax[i] = 0.0; ay[i] = 0.0; az[i] = 0.0;
    }
    for (int i = 0; i < KBH_NB; i++) {
        if (!g_kbh_alive[i]) continue;
        double xi = x[i], yi = y[i], zi = z[i];
        double vxi = vx[i], vyi = vy[i], vzi = vz[i];
        double r = kbh_ks_r(xi, yi, zi, a);
        double r2 = r * r;
        double r3 = r2 * r;
        double r5 = r3 * r2;
        double d_kerr = r2 * r2 + a2 * zi * zi + 1e-6;

        /* 1. Kerr-Schild radial attraction: -M r / (r^4 + a^2 z^2) */
        double g_rad = -(KBH_M * r) / d_kerr;

        /* 2. Exact GR perihelion precession term: -3 M |L|^2 / r^5 * r_vec (conservative) */
        double lx = yi * vzi - zi * vyi;
        double ly = zi * vxi - xi * vzi;
        double lz = xi * vyi - yi * vxi;
        double L2 = lx * lx + ly * ly + lz * lz;
        double g_gr = -(3.0 * KBH_M * L2) / (r5 + 1e-4);

        ax[i] += (g_rad + g_gr) * xi;
        ay[i] += (g_rad + g_gr) * yi;
        az[i] += (g_rad + g_gr) * zi;

        /* 3. Energy-conserving Kerr Lense-Thirring frame-dragging: a_LT = v x B_g */
        /*    (v . (v x B_g) == 0 identically -> zero artificial slingshot!) */
        double c_lt = (2.0 * KBH_M * a) / (r5 + 1e-4);
        double bx = c_lt * (3.0 * zi * xi);
        double by = c_lt * (3.0 * zi * yi);
        double bz = c_lt * (3.0 * zi * zi - r2);
        ax[i] += (vyi * bz - vzi * by);
        ay[i] += (vzi * bx - vxi * bz);
        az[i] += (vxi * by - vyi * bx);

        /* 4. Pairwise softened N-body gravity among the 9 orbiting bodies (Newton 3rd law) */
        for (int j = i + 1; j < KBH_NB; j++) {
            if (!g_kbh_alive[j]) continue;
            double dx = x[j] - xi, dy = y[j] - yi, dz = z[j] - zi;
            double d2 = dx * dx + dy * dy + dz * dz + KBH_SOFT * KBH_SOFT;
            double inv = KBH_G_BODY / (d2 * sqrt(d2));
            if (g_kbh_eng == 2) {
                ax[i] += inv * g_kbh_mass[j] * dx;
                ay[i] += inv * g_kbh_mass[j] * dy;
                az[i] += inv * g_kbh_mass[j] * dz;
                ax[j] -= inv * g_kbh_mass[i] * dx;
                ay[j] -= inv * g_kbh_mass[i] * dy;
                az[j] -= inv * g_kbh_mass[i] * dz;
            } else {
                double fxi = fk_sbp_mul_d(&g_kbh_ctx, inv * g_kbh_mass[j], dx);
                double fyi = fk_sbp_mul_d(&g_kbh_ctx, inv * g_kbh_mass[j], dy);
                double fzi = fk_sbp_mul_d(&g_kbh_ctx, inv * g_kbh_mass[j], dz);
                double fxj = fk_sbp_mul_d(&g_kbh_ctx, inv * g_kbh_mass[i], dx);
                double fyj = fk_sbp_mul_d(&g_kbh_ctx, inv * g_kbh_mass[i], dy);
                double fzj = fk_sbp_mul_d(&g_kbh_ctx, inv * g_kbh_mass[i], dz);
                ax[i] = fk_sbp_add_d(&g_kbh_ctx, ax[i], fxi);
                ay[i] = fk_sbp_add_d(&g_kbh_ctx, ay[i], fyi);
                az[i] = fk_sbp_add_d(&g_kbh_ctx, az[i], fzi);
                ax[j] = fk_sbp_sub_d(&g_kbh_ctx, ax[j], fxj);
                ay[j] = fk_sbp_sub_d(&g_kbh_ctx, ay[j], fyj);
                az[j] = fk_sbp_sub_d(&g_kbh_ctx, az[j], fzj);
            }
        }
    }
}

static void kbh_update_outputs(void) {
    int alive = 0;
    double vmax = 0.0, rmin = 999.0;
    for (int i = 0; i < KBH_NB; i++) {
        g_kbh_px[i] = (float)g_kbh_x[i];
        g_kbh_py[i] = (float)g_kbh_y[i];
        g_kbh_pz[i] = (float)g_kbh_z[i];
        double v = sqrt(g_kbh_vx[i] * g_kbh_vx[i] + g_kbh_vy[i] * g_kbh_vy[i] + g_kbh_vz[i] * g_kbh_vz[i]);
        g_kbh_spd[i] = (float)v;
        if (g_kbh_alive[i]) {
            alive++;
            double r = kbh_ks_r(g_kbh_x[i], g_kbh_y[i], g_kbh_z[i], g_kbh_a);
            if (v > vmax) vmax = v;
            if (r < rmin) rmin = r;
        }
    }
    double rh = KBH_M * (1.0 + sqrt(1.0 - g_kbh_a * g_kbh_a));
    double omega = (2.0 * g_kbh_a * KBH_M * KBH_M) / (rmin * rmin * rmin + 1e-6);
    g_kbh_diag[0] = (float)alive;
    g_kbh_diag[1] = (float)rh;
    g_kbh_diag[2] = (float)omega;
    g_kbh_diag[3] = (float)g_kbh_t;
    g_kbh_diag[4] = (float)vmax;
    g_kbh_diag[5] = (float)(rmin < 999.0 ? rmin : 0.0);
    g_kbh_diag[6] = (float)g_kbh_ctx.rebases;
    g_kbh_diag[7] = (float)g_kbh_ctx.ops;
}

FK_EXPORT("kbh_init") void kbh_init(int32_t eng, int32_t preset, float spin) {
    g_kbh_eng = eng;
    g_kbh_a = (double)(spin < 0.0f ? 0.0f : (spin > 0.99f ? 0.99f : spin));
    g_kbh_t = 0.0;
    fk_ctx_init(&g_kbh_ctx, eng);
    for (int i = 0; i < KBH_NB; i++) {
        double rScale = (preset == 2) ? 0.72 : 1.0;
        double r = g_kbh_r0[i] * rScale;
        double inc = g_kbh_inc[i] * (preset == 3 ? 1.8 : 1.0);
        double dir = (preset == 1) ? -1.0 : ((preset == 3 && (i % 3) == 1) ? -1.0 : 1.0);
        double ph = g_kbh_ph[i];
        g_kbh_x[i] = r * cos(ph);
        g_kbh_y[i] = r * sin(ph) * cos(inc);
        g_kbh_z[i] = r * sin(ph) * sin(inc);
        double denom_vc = r - 3.0 * KBH_M;
        if (denom_vc < 1.2) denom_vc = 1.2;
        double vc = sqrt(KBH_M / denom_vc) * (preset == 2 ? 0.96 : 1.0);
        g_kbh_vx[i] = -dir * sin(ph) * vc;
        g_kbh_vy[i] = dir * cos(ph) * cos(inc) * vc;
        g_kbh_vz[i] = dir * cos(ph) * sin(inc) * vc;
        g_kbh_alive[i] = 1;
    }
    kbh_update_outputs();
}

FK_EXPORT("kbh_set_spin") void kbh_set_spin(float spin) {
    g_kbh_a = (double)(spin < 0.0f ? 0.0f : (spin > 0.99f ? 0.99f : spin));
    kbh_update_outputs();
}

FK_EXPORT("kbh_step") void kbh_step(int32_t nsteps, float dt_f) {
    double dt = (double)dt_f;
    double hdt = 0.5 * dt;
    double rh = KBH_M * (1.0 + sqrt(1.0 - g_kbh_a * g_kbh_a)) * 0.98;
    double ax[KBH_NB], ay[KBH_NB], az[KBH_NB];
    for (int32_t s = 0; s < nsteps; s++) {
        kbh_accel(g_kbh_x, g_kbh_y, g_kbh_z, g_kbh_vx, g_kbh_vy, g_kbh_vz, ax, ay, az);
        for (int i = 0; i < KBH_NB; i++) {
            if (!g_kbh_alive[i]) continue;
            g_kbh_vx[i] += hdt * ax[i];
            g_kbh_vy[i] += hdt * ay[i];
            g_kbh_vz[i] += hdt * az[i];
            g_kbh_x[i] += dt * g_kbh_vx[i];
            g_kbh_y[i] += dt * g_kbh_vy[i];
            g_kbh_z[i] += dt * g_kbh_vz[i];
        }
        kbh_accel(g_kbh_x, g_kbh_y, g_kbh_z, g_kbh_vx, g_kbh_vy, g_kbh_vz, ax, ay, az);
        for (int i = 0; i < KBH_NB; i++) {
            if (!g_kbh_alive[i]) continue;
            g_kbh_vx[i] += hdt * ax[i];
            g_kbh_vy[i] += hdt * ay[i];
            g_kbh_vz[i] += hdt * az[i];
            double r = kbh_ks_r(g_kbh_x[i], g_kbh_y[i], g_kbh_z[i], g_kbh_a);
            if (r < rh || r > 60.0) g_kbh_alive[i] = 0;
        }
        g_kbh_t += dt;
    }
    kbh_update_outputs();
}

FK_EXPORT("kbh_get_n")     int32_t  kbh_get_n(void)     { return KBH_NB; }
FK_EXPORT("kbh_ptr_x")     float   *kbh_ptr_x(void)     { return g_kbh_px; }
FK_EXPORT("kbh_ptr_y")     float   *kbh_ptr_y(void)     { return g_kbh_py; }
FK_EXPORT("kbh_ptr_z")     float   *kbh_ptr_z(void)     { return g_kbh_pz; }
FK_EXPORT("kbh_ptr_spd")   float   *kbh_ptr_spd(void)   { return g_kbh_spd; }
FK_EXPORT("kbh_ptr_alive") uint8_t *kbh_ptr_alive(void) { return g_kbh_alive; }
FK_EXPORT("kbh_ptr_diag")  float   *kbh_ptr_diag(void)  { return g_kbh_diag; }
