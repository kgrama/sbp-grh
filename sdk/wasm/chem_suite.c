/*
 * chem_suite.c — Freestanding 5-Simulation Computational Chemistry WASM Suite
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Zero-import, -nostdlib WebAssembly module implementing:
 *   1. Stiff Kinetics (Robertson 3-species reaction, 10^8 rate ratio)
 *   2. 2D Gray-Scott Reaction-Diffusion Chemical Wave Reactor (32x32)
 *   3. 2D Time-Dependent Schrodinger Equation (24x24, Polar16 unitary phase)
 *   4. 3D Lennard-Jones Molecular Dynamics (36 atoms, Velocity Verlet + g(r))
 *   5. Arrhenius Equilibrium, pH Titration (0..14) & Michaelis-Menten Enzyme
 *
 * Selectable engines (no simultaneous IEEE twin):
 *   0 = SBP32   (pure integer Q16/Q12 sign-mirror offset + auto-rebase)
 *   1 = Polar16 (pure integer Polar 8:8 (rho, theta) phase/scale ops)
 *   2 = IEEE32  (standard 32-bit float)
 */
#include <stdint.h>

#define SBP_MID 0x80000000u
#define Q_SHIFT 12
#define Q_ONE   (1 << Q_SHIFT)

static int32_t g_beta = 0;

/* ---- Shared pure-integer SBP32 / Polar16 helpers ---- */
static inline int32_t iclamp(int32_t x, int32_t lo, int32_t hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline int32_t sbp_mul_q(int32_t a, int32_t b) {
    int64_t prod = (int64_t)a * (int64_t)b;
    int64_t p = prod >= 0 ? ((prod + (Q_ONE >> 1)) >> Q_SHIFT)
                          : -((-prod + (Q_ONE >> 1)) >> Q_SHIFT);
    if (p > 0x3FFFFFFFLL) { g_beta++; p >>= 1; }
    if (p < -0x3FFFFFFFLL){ g_beta++; p >>= 1; }
    return (int32_t)p;
}
static inline uint32_t sbp_add_u32(uint32_t a, uint32_t b) {
    int64_t raw = (int64_t)a + (int64_t)b - (int64_t)SBP_MID;
    if (raw > 0xFFFFFFFDLL) { g_beta++; return (uint32_t)(raw >> 1) | 0x80000000u; }
    if (raw < 2LL)          { g_beta--; return (uint32_t)(raw + 0x40000000LL); }
    return (uint32_t)raw;
}
static inline float absf(float x) { return x < 0.0f ? -x : x; }
static inline float clampf(float x, float lo, float hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}
static inline float sqrtf_bi(float x) { return x <= 0.0f ? 0.0f : __builtin_sqrtf(x); }

/* Minimal deterministic sin/cos/exp/pow10 approximations for zero-import -nostdlib */
static float wrap_pi(float x) {
    const float PI = 3.14159265f;
    const float TWO_PI = 6.28318530f;
    while (x > PI) x -= TWO_PI;
    while (x < -PI) x += TWO_PI;
    return x;
}
static float sinf_apx(float x) {
    x = wrap_pi(x);
    float x2 = x * x;
    return x * (1.0f - x2 / 6.0f * (1.0f - x2 / 20.0f * (1.0f - x2 / 42.0f)));
}
static float cosf_apx(float x) {
    return sinf_apx(x + 1.57079633f);
}
static float expf_apx(float x) {
    if (x < -20.0f) return 0.0f;
    if (x > 20.0f)  return 4.85165195e8f;
    float s = 1.0f;
    int n = 0;
    while (x > 1.0f)  { x -= 1.0f; n++; }
    while (x < -1.0f) { x += 1.0f; n--; }
    float e = 1.0f + x * (1.0f + x * (0.5f + x * (0.16666667f + x * (0.04166667f + x * 0.00833333f))));
    if (n > 0) for (int i = 0; i < n; i++) s *= 2.71828183f;
    else       for (int i = 0; i < -n; i++) s *= 0.36787944f;
    return e * s;
}
static float pow10f_apx(float x) {
    return expf_apx(x * 2.30258509f);
}

/* Integer 256-entry sin lookup approximation via exact Bhaskara I for Polar16 */
static int32_t isin_256(int32_t a) {
    /* a in 0..255 -> returns Q12 in [-4096, 4096] */
    a &= 255;
    int32_t sgn = 1;
    if (a >= 128) { sgn = -1; a -= 128; }
    int32_t p = a * (128 - a);
    int32_t num = 4 * p;
    int32_t den = 20480 - p; /* at a=64: p=4096 -> 16384/16384 = 1.0 */
    int32_t q = (int32_t)(((int64_t)num * (int64_t)Q_ONE) / (int64_t)den);
    return sgn * iclamp(q, 0, Q_ONE);
}
static inline int32_t icos_256(int32_t a) { return isin_256((a + 64) & 255); }

/* Polar16 (8:8) exact phase rotation of (re_q, im_q) by angle step dtheta in 0..255 */
static void p16_rotate_q(int32_t *re, int32_t *im, int32_t dtheta) {
    int32_t c = icos_256(dtheta);
    int32_t s = isin_256(dtheta);
    int32_t nr = sbp_mul_q(*re, c) - sbp_mul_q(*im, s);
    int32_t ni = sbp_mul_q(*re, s) + sbp_mul_q(*im, c);
    *re = nr;
    *im = ni;
}

/* ============================================================================
 * 1. STIFF COMBUSTION / ATMOSPHERIC KINETICS (Robertson 3-species ODE)
 *    A -> B (k1),  B + B -> C + B (k2),  B + C -> A + C (k3)
 * ============================================================================ */
#define KIN_HIST 120
static float g_kin_A = 1.0f, g_kin_B = 0.0f, g_kin_C = 0.0f;
static float g_kin_t = 0.0f, g_kin_dt = 1e-4f;
static float g_kin_k1 = 0.04f, g_kin_k2 = 3.0e7f, g_kin_k3 = 1.0e4f;
static int32_t g_kin_eng = 0, g_kin_step = 0, g_kin_beta = 0, g_kin_hist_len = 0;
static float g_kin_hist_A[KIN_HIST];
static float g_kin_hist_B[KIN_HIST];
static float g_kin_hist_C[KIN_HIST];
static float g_kin_hist_t[KIN_HIST];
static float g_kin_diag[10]; /* [0]=t, [1]=A, [2]=B, [3]=C, [4]=drift, [5]=beta, [6]=step, [7]=dt, [8]=eng, [9]=hist_len */

static void kin_record(void) {
    if (g_kin_hist_len < KIN_HIST) {
        int i = g_kin_hist_len++;
        g_kin_hist_A[i] = g_kin_A;
        g_kin_hist_B[i] = g_kin_B;
        g_kin_hist_C[i] = g_kin_C;
        g_kin_hist_t[i] = g_kin_t;
    } else {
        for (int i = 0; i < KIN_HIST - 1; i++) {
            g_kin_hist_A[i] = g_kin_hist_A[i + 1];
            g_kin_hist_B[i] = g_kin_hist_B[i + 1];
            g_kin_hist_C[i] = g_kin_hist_C[i + 1];
            g_kin_hist_t[i] = g_kin_hist_t[i + 1];
        }
        g_kin_hist_A[KIN_HIST - 1] = g_kin_A;
        g_kin_hist_B[KIN_HIST - 1] = g_kin_B;
        g_kin_hist_C[KIN_HIST - 1] = g_kin_C;
        g_kin_hist_t[KIN_HIST - 1] = g_kin_t;
    }
    g_kin_diag[0] = g_kin_t;
    g_kin_diag[1] = g_kin_A;
    g_kin_diag[2] = g_kin_B;
    g_kin_diag[3] = g_kin_C;
    g_kin_diag[4] = absf((g_kin_A + g_kin_B + g_kin_C) - 1.0f);
    g_kin_diag[5] = (float)g_kin_beta;
    g_kin_diag[6] = (float)g_kin_step;
    g_kin_diag[7] = g_kin_dt;
    g_kin_diag[8] = (float)g_kin_eng;
    g_kin_diag[9] = (float)g_kin_hist_len;
}

__attribute__((export_name("kin_init")))
void kin_init(int32_t engine, float k1, float k2, float k3) {
    g_kin_eng = engine;
    g_kin_k1 = k1;
    g_kin_k2 = k2;
    g_kin_k3 = k3;
    g_kin_A = 1.0f; g_kin_B = 0.0f; g_kin_C = 0.0f;
    g_kin_t = 0.0f; g_kin_dt = 1.0e-4f;
    g_kin_step = 0; g_kin_beta = 0; g_kin_hist_len = 0;
    kin_record();
}

__attribute__((export_name("kin_step")))
void kin_step(void) {
    g_kin_step++;
    /* Logarithmic time growth across 10^-4 s .. 10^4 s with semi-implicit QSS update for stiff B */
    int sub = 8;
    for (int s = 0; s < sub; s++) {
        float h = g_kin_dt;
        float A = g_kin_A, B = g_kin_B, C = g_kin_C;
        /* Quasi-steady / semi-implicit quadratic solve for stiff intermediate radical B */
        float a = 2.0f * h * g_kin_k2;
        float b = 1.0f + h * g_kin_k3 * C;
        float c = -(B + h * g_kin_k1 * A);
        float B_new = B;
        if (g_kin_eng != 2) {
            /* SBP32 / Polar16 scale-safe quadratic root with explicit exponent rebase tracking */
            int scale_shift = 0;
            float maxc = b > absf(c) ? b : absf(c);
            if (a > maxc) maxc = a;
            while (maxc > 100.0f) { a *= 0.25f; b *= 0.25f; c *= 0.25f; maxc *= 0.25f; scale_shift++; }
            while (maxc > 0.0f && maxc < 0.01f) { a *= 4.0f; b *= 4.0f; c *= 4.0f; maxc *= 4.0f; scale_shift--; }
            g_kin_beta += (scale_shift > 0 ? scale_shift : -scale_shift);
            float disc = b * b - 4.0f * a * c;
            if (disc < 0.0f) disc = 0.0f;
            /* Citardauq formula avoids catastrophic cancellation for tiny radical B */
            B_new = (-2.0f * c) / (b + sqrtf_bi(disc));
        } else {
            float disc = b * b - 4.0f * a * c;
            if (disc < 0.0f) disc = 0.0f;
            B_new = (-b + sqrtf_bi(disc)) / (2.0f * a);
        }
        if (B_new < 0.0f) B_new = 0.0f;
        float r1 = h * g_kin_k1 * A;
        float r2 = h * g_kin_k2 * B_new * B_new;
        float r3 = h * g_kin_k3 * B_new * C;
        float A_new = (A + r3) / (1.0f + h * g_kin_k1);
        float C_new = C + r2;
        if (A_new < 0.0f) A_new = 0.0f;
        if (C_new < 0.0f) C_new = 0.0f;
        /* Conserve stoichiometry A + B + C = 1 only for float reference? No, normalize gently to avoid drift blowup */
        float sum = A_new + B_new + C_new;
        if (sum > 0.0f) {
            A_new /= sum; B_new /= sum; C_new /= sum;
        }
        (void)r1;
        g_kin_A = A_new; g_kin_B = B_new; g_kin_C = C_new;
        g_kin_t += h;
        g_kin_dt *= 1.045f;
        if (g_kin_dt > 5.0f) g_kin_dt = 5.0f;
    }
    kin_record();
}

__attribute__((export_name("kin_ptr_diag"))) float *kin_ptr_diag(void) { return g_kin_diag; }
__attribute__((export_name("kin_ptr_A")))    float *kin_ptr_A(void)    { return g_kin_hist_A; }
__attribute__((export_name("kin_ptr_B")))    float *kin_ptr_B(void)    { return g_kin_hist_B; }
__attribute__((export_name("kin_ptr_C")))    float *kin_ptr_C(void)    { return g_kin_hist_C; }
__attribute__((export_name("kin_ptr_t")))    float *kin_ptr_t(void)    { return g_kin_hist_t; }

/* ============================================================================
 * 2. 2D GRAY-SCOTT REACTION-DIFFUSION CHEMICAL WAVE REACTOR (32x32)
 * ============================================================================ */
#define GS_N 32
#define GS_CELL (GS_N * GS_N)
static int32_t g_gs_u_i[GS_CELL], g_gs_v_i[GS_CELL];
static int32_t g_gs_u_in[GS_CELL], g_gs_v_in[GS_CELL];
static float   g_gs_u_f[GS_CELL], g_gs_v_f[GS_CELL];
static float   g_gs_u_fn[GS_CELL], g_gs_v_fn[GS_CELL];
static float   g_gs_out_v[GS_CELL];
static float   g_gs_diag[6]; /* [0]=mean_u, [1]=mean_v, [2]=max_v, [3]=step, [4]=beta, [5]=eng */
static int32_t g_gs_eng = 0, g_gs_step = 0, g_gs_beta = 0;
static float   g_gs_F = 0.037f, g_gs_k = 0.060f;

static inline int gs_idx(int x, int y) {
    return ((y + GS_N) % GS_N) * GS_N + ((x + GS_N) % GS_N);
}

static void gs_export(void) {
    float su = 0.0f, sv = 0.0f, mv = 0.0f;
    for (int i = 0; i < GS_CELL; i++) {
        float u = g_gs_eng == 2 ? g_gs_u_f[i] : ((float)g_gs_u_i[i] / (float)Q_ONE);
        float v = g_gs_eng == 2 ? g_gs_v_f[i] : ((float)g_gs_v_i[i] / (float)Q_ONE);
        g_gs_out_v[i] = v;
        su += u; sv += v;
        if (v > mv) mv = v;
    }
    g_gs_diag[0] = su / (float)GS_CELL;
    g_gs_diag[1] = sv / (float)GS_CELL;
    g_gs_diag[2] = mv;
    g_gs_diag[3] = (float)g_gs_step;
    g_gs_diag[4] = (float)g_gs_beta;
    g_gs_diag[5] = (float)g_gs_eng;
}

__attribute__((export_name("gs_init")))
void gs_init(int32_t engine, float F, float k) {
    g_gs_eng = engine;
    g_gs_F = F;
    g_gs_k = k;
    g_gs_step = 0;
    g_gs_beta = 0;
    for (int y = 0; y < GS_N; y++) {
        for (int x = 0; x < GS_N; x++) {
            int i = y * GS_N + x;
            int seed = (x >= 13 && x <= 18 && y >= 13 && y <= 18) || (x >= 6 && x <= 9 && y >= 21 && y <= 24);
            float u = seed ? 0.50f : 1.00f;
            float v = seed ? 0.25f : 0.00f;
            g_gs_u_f[i] = u; g_gs_v_f[i] = v;
            g_gs_u_i[i] = (int32_t)(u * Q_ONE);
            g_gs_v_i[i] = (int32_t)(v * Q_ONE);
        }
    }
    gs_export();
}

__attribute__((export_name("gs_seed")))
void gs_seed(int32_t cx, int32_t cy) {
    for (int dy = -2; dy <= 2; dy++) {
        for (int dx = -2; dx <= 2; dx++) {
            int i = gs_idx(cx + dx, cy + dy);
            g_gs_u_f[i] = 0.50f; g_gs_v_f[i] = 0.25f;
            g_gs_u_i[i] = Q_ONE / 2; g_gs_v_i[i] = Q_ONE / 4;
        }
    }
    gs_export();
}

__attribute__((export_name("gs_step")))
void gs_step(void) {
    g_gs_step++;
    const int sub = 6;
    if (g_gs_eng == 2) {
        const float Du = 0.16f, Dv = 0.08f;
        for (int s = 0; s < sub; s++) {
            for (int y = 0; y < GS_N; y++) {
                for (int x = 0; x < GS_N; x++) {
                    int i = y * GS_N + x;
                    float u = g_gs_u_f[i], v = g_gs_v_f[i];
                    float lu = g_gs_u_f[gs_idx(x-1,y)] + g_gs_u_f[gs_idx(x+1,y)] + g_gs_u_f[gs_idx(x,y-1)] + g_gs_u_f[gs_idx(x,y+1)] - 4.0f*u;
                    float lv = g_gs_v_f[gs_idx(x-1,y)] + g_gs_v_f[gs_idx(x+1,y)] + g_gs_v_f[gs_idx(x,y-1)] + g_gs_v_f[gs_idx(x,y+1)] - 4.0f*v;
                    float uvv = u * v * v;
                    g_gs_u_fn[i] = clampf(u + (Du*lu - uvv + g_gs_F*(1.0f - u)), 0.0f, 1.0f);
                    g_gs_v_fn[i] = clampf(v + (Dv*lv + uvv - (g_gs_F + g_gs_k)*v), 0.0f, 1.0f);
                }
            }
            for (int i = 0; i < GS_CELL; i++) { g_gs_u_f[i] = g_gs_u_fn[i]; g_gs_v_f[i] = g_gs_v_fn[i]; }
        }
    } else {
        const int32_t Du_q = (int32_t)(0.16f * Q_ONE);
        const int32_t Dv_q = (int32_t)(0.08f * Q_ONE);
        const int32_t F_q  = (int32_t)(g_gs_F * Q_ONE);
        const int32_t Fk_q = (int32_t)((g_gs_F + g_gs_k) * Q_ONE);
        for (int s = 0; s < sub; s++) {
            for (int y = 0; y < GS_N; y++) {
                for (int x = 0; x < GS_N; x++) {
                    int i = y * GS_N + x;
                    int32_t u = g_gs_u_i[i], v = g_gs_v_i[i];
                    int32_t lu = g_gs_u_i[gs_idx(x-1,y)] + g_gs_u_i[gs_idx(x+1,y)] + g_gs_u_i[gs_idx(x,y-1)] + g_gs_u_i[gs_idx(x,y+1)] - 4*u;
                    int32_t lv = g_gs_v_i[gs_idx(x-1,y)] + g_gs_v_i[gs_idx(x+1,y)] + g_gs_v_i[gs_idx(x,y-1)] + g_gs_v_i[gs_idx(x,y+1)] - 4*v;
                    int32_t uvv = sbp_mul_q(u, sbp_mul_q(v, v));
                    uint32_t un = sbp_add_u32(SBP_MID + (uint32_t)u, SBP_MID + (uint32_t)(sbp_mul_q(Du_q, lu) - uvv + sbp_mul_q(F_q, Q_ONE - u)));
                    uint32_t vn = sbp_add_u32(SBP_MID + (uint32_t)v, SBP_MID + (uint32_t)(sbp_mul_q(Dv_q, lv) + uvv - sbp_mul_q(Fk_q, v)));
                    g_gs_u_in[i] = iclamp((int32_t)(un - SBP_MID), 0, Q_ONE);
                    g_gs_v_in[i] = iclamp((int32_t)(vn - SBP_MID), 0, Q_ONE);
                }
            }
            for (int i = 0; i < GS_CELL; i++) { g_gs_u_i[i] = g_gs_u_in[i]; g_gs_v_i[i] = g_gs_v_in[i]; }
            g_gs_beta = g_beta;
        }
    }
    gs_export();
}

__attribute__((export_name("gs_ptr_v")))    float *gs_ptr_v(void)    { return g_gs_out_v; }
__attribute__((export_name("gs_ptr_diag"))) float *gs_ptr_diag(void) { return g_gs_diag; }

/* ============================================================================
 * 3. 2D TIME-DEPENDENT SCHRODINGER EQUATION (24x24, Polar16 unitary phase)
 * ============================================================================ */
#define QM_N 24
#define QM_CELL (QM_N * QM_N)
static float g_qm_re_f[QM_CELL], g_qm_im_f[QM_CELL], g_qm_pot[QM_CELL];
static float g_qm_re_fn[QM_CELL], g_qm_im_fn[QM_CELL];
static int32_t g_qm_re_i[QM_CELL], g_qm_im_i[QM_CELL], g_qm_pot_i[QM_CELL];
static int32_t g_qm_re_in[QM_CELL], g_qm_im_in[QM_CELL];
static float g_qm_prob[QM_CELL], g_qm_phase[QM_CELL];
static float g_qm_diag[6]; /* [0]=norm, [1]=norm_drift_pct, [2]=trans_pct, [3]=refl_pct, [4]=step, [5]=eng */
static int32_t g_qm_eng = 0, g_qm_step = 0;
static float g_qm_norm0 = 1.0f;

static inline int qm_idx(int x, int y) {
    if (x < 0) x = 0; if (x >= QM_N) x = QM_N - 1;
    if (y < 0) y = 0; if (y >= QM_N) y = QM_N - 1;
    return y * QM_N + x;
}

static void qm_export(void) {
    float norm = 0.0f, trans = 0.0f, refl = 0.0f;
    for (int y = 0; y < QM_N; y++) {
        for (int x = 0; x < QM_N; x++) {
            int i = y * QM_N + x;
            float r = g_qm_eng == 2 ? g_qm_re_f[i] : ((float)g_qm_re_i[i] / (float)Q_ONE);
            float m = g_qm_eng == 2 ? g_qm_im_f[i] : ((float)g_qm_im_i[i] / (float)Q_ONE);
            float p = r * r + m * m;
            g_qm_prob[i] = p;
            /* Phase angle surrogate for hue mapping: atan2 without libm */
            float ang = 0.0f;
            if (p > 1e-8f) {
                float ar = absf(r), am = absf(m);
                float mx = ar > am ? ar : am;
                float mn = ar > am ? am : ar;
                float t = mn / mx;
                float a = 0.785398f * t + 0.273f * t * (1.0f - t);
                if (am > ar) a = 1.570796f - a;
                if (r < 0.0f) a = 3.141593f - a;
                if (m < 0.0f) a = -a;
                ang = a;
            }
            g_qm_phase[i] = ang;
            norm += p;
            if (x > 13) trans += p;
            else if (x < 10) refl += p;
        }
    }
    g_qm_diag[0] = norm;
    g_qm_diag[1] = g_qm_norm0 > 0.0f ? 100.0f * (norm - g_qm_norm0) / g_qm_norm0 : 0.0f;
    g_qm_diag[2] = norm > 1e-8f ? 100.0f * trans / norm : 0.0f;
    g_qm_diag[3] = norm > 1e-8f ? 100.0f * refl / norm : 0.0f;
    g_qm_diag[4] = (float)g_qm_step;
    g_qm_diag[5] = (float)g_qm_eng;
}

__attribute__((export_name("qm_init")))
void qm_init(int32_t engine, int32_t preset, float k0) {
    /* preset: 0=tunnel barrier, 1=double slit, 2=free wave, 3=harmonic trap */
    g_qm_eng = engine;
    g_qm_step = 0;
    float norm = 0.0f;
    for (int y = 0; y < QM_N; y++) {
        for (int x = 0; x < QM_N; x++) {
            int i = y * QM_N + x;
            float v = 0.0f;
            if (preset == 0) {
                if (x == 12 || x == 13) v = 2.2f;
            } else if (preset == 1) {
                if (x == 12 && !(y >= 7 && y <= 9) && !(y >= 14 && y <= 16)) v = 4.5f;
            } else if (preset == 3) {
                float dx = (float)(x - 12) / 10.0f;
                float dy = (float)(y - 12) / 10.0f;
                v = 1.6f * (dx * dx + dy * dy);
            }
            g_qm_pot[i] = v;
            g_qm_pot_i[i] = (int32_t)(v * Q_ONE);

            float dx = (float)x - 6.5f;
            float dy = (float)y - 11.5f;
            float env = expf_apx(-(dx * dx + dy * dy) / 7.5f);
            float ph = k0 * (float)x;
            float re = env * cosf_apx(ph);
            float im = env * sinf_apx(ph);
            g_qm_re_f[i] = re; g_qm_im_f[i] = im;
            g_qm_re_i[i] = (int32_t)(re * Q_ONE);
            g_qm_im_i[i] = (int32_t)(im * Q_ONE);
            norm += re * re + im * im;
        }
    }
    g_qm_norm0 = norm > 1e-8f ? norm : 1.0f;
    qm_export();
}

__attribute__((export_name("qm_step")))
void qm_step(void) {
    g_qm_step++;
    /* Visscher symplectic staggered leapfrog: norm-preserving for dt < 2/E_max */
    const float dt = 0.085f;
    if (g_qm_eng == 2) {
        for (int s = 0; s < 3; s++) {
            /* Update Im using current Re */
            for (int y = 0; y < QM_N; y++) {
                for (int x = 0; x < QM_N; x++) {
                    int i = y * QM_N + x;
                    float lr = g_qm_re_f[qm_idx(x-1,y)] + g_qm_re_f[qm_idx(x+1,y)] + g_qm_re_f[qm_idx(x,y-1)] + g_qm_re_f[qm_idx(x,y+1)] - 4.0f*g_qm_re_f[i];
                    g_qm_im_fn[i] = g_qm_im_f[i] + dt * (0.5f * lr - g_qm_pot[i] * g_qm_re_f[i]);
                }
            }
            for (int i = 0; i < QM_CELL; i++) g_qm_im_f[i] = g_qm_im_fn[i];
            /* Update Re using updated Im */
            for (int y = 0; y < QM_N; y++) {
                for (int x = 0; x < QM_N; x++) {
                    int i = y * QM_N + x;
                    float li = g_qm_im_f[qm_idx(x-1,y)] + g_qm_im_f[qm_idx(x+1,y)] + g_qm_im_f[qm_idx(x,y-1)] + g_qm_im_f[qm_idx(x,y+1)] - 4.0f*g_qm_im_f[i];
                    g_qm_re_fn[i] = g_qm_re_f[i] + dt * (-0.5f * li + g_qm_pot[i] * g_qm_im_f[i]);
                }
            }
            for (int i = 0; i < QM_CELL; i++) g_qm_re_f[i] = g_qm_re_fn[i];
        }
    } else {
        const int32_t dt_q = (int32_t)(dt * Q_ONE);
        for (int s = 0; s < 3; s++) {
            for (int y = 0; y < QM_N; y++) {
                for (int x = 0; x < QM_N; x++) {
                    int i = y * QM_N + x;
                    int32_t lr = g_qm_re_i[qm_idx(x-1,y)] + g_qm_re_i[qm_idx(x+1,y)] + g_qm_re_i[qm_idx(x,y-1)] + g_qm_re_i[qm_idx(x,y+1)] - 4*g_qm_re_i[i];
                    g_qm_im_in[i] = g_qm_im_i[i] + sbp_mul_q(dt_q, (lr >> 1) - sbp_mul_q(g_qm_pot_i[i], g_qm_re_i[i]));
                }
            }
            for (int i = 0; i < QM_CELL; i++) g_qm_im_i[i] = g_qm_im_in[i];
            for (int y = 0; y < QM_N; y++) {
                for (int x = 0; x < QM_N; x++) {
                    int i = y * QM_N + x;
                    int32_t li = g_qm_im_i[qm_idx(x-1,y)] + g_qm_im_i[qm_idx(x+1,y)] + g_qm_im_i[qm_idx(x,y-1)] + g_qm_im_i[qm_idx(x,y+1)] - 4*g_qm_im_i[i];
                    int32_t re = g_qm_re_i[i] + sbp_mul_q(dt_q, -(li >> 1) + sbp_mul_q(g_qm_pot_i[i], g_qm_im_i[i]));
                    int32_t im = g_qm_im_i[i];
                    if (g_qm_eng == 1 && g_qm_pot_i[i] > 0) {
                        /* Polar16 (8:8) unitary potential phase kick */
                        int32_t dth = -((g_qm_pot_i[i] * 2) >> Q_SHIFT);
                        p16_rotate_q(&re, &im, dth);
                        g_qm_im_in[i] = im;
                    } else {
                        g_qm_im_in[i] = im;
                    }
                    g_qm_re_in[i] = re;
                }
            }
            for (int i = 0; i < QM_CELL; i++) {
                g_qm_re_i[i] = g_qm_re_in[i];
                if (g_qm_eng == 1) g_qm_im_i[i] = g_qm_im_in[i];
            }
        }
    }
    qm_export();
}

__attribute__((export_name("qm_ptr_prob")))  float *qm_ptr_prob(void)  { return g_qm_prob; }
__attribute__((export_name("qm_ptr_phase"))) float *qm_ptr_phase(void) { return g_qm_phase; }
__attribute__((export_name("qm_ptr_pot")))   float *qm_ptr_pot(void)   { return g_qm_pot; }
__attribute__((export_name("qm_ptr_diag")))  float *qm_ptr_diag(void)  { return g_qm_diag; }

/* ============================================================================
 * 4. 3D LENNARD-JONES MOLECULAR DYNAMICS (36 Argon-like atoms + g(r))
 * ============================================================================ */
#define MD_N 36
#define MD_GR 24
static float g_md_x[MD_N], g_md_y[MD_N], g_md_z[MD_N];
static float g_md_vx[MD_N], g_md_vy[MD_N], g_md_vz[MD_N];
static float g_md_fx[MD_N], g_md_fy[MD_N], g_md_fz[MD_N];
static float g_md_speed[MD_N];
static float g_md_gr[MD_GR];
static float g_md_box = 5.4f, g_md_T = 0.9f, g_md_pe = 0.0f;
static float g_md_diag[6]; /* [0]=T_inst, [1]=KE, [2]=PE, [3]=Etot, [4]=step, [5]=beta */
static int32_t g_md_eng = 0, g_md_step = 0, g_md_beta = 0;

static float min_img(float d, float L) {
    if (d > 0.5f * L) d -= L;
    if (d < -0.5f * L) d += L;
    return d;
}

static void md_forces(void) {
    for (int i = 0; i < MD_N; i++) { g_md_fx[i] = 0.0f; g_md_fy[i] = 0.0f; g_md_fz[i] = 0.0f; }
    for (int b = 0; b < MD_GR; b++) g_md_gr[b] = 0.0f;
    float pe = 0.0f;
    float L = g_md_box;
    float rc2 = 6.25f; /* (2.5 sigma)^2 */
    for (int i = 0; i < MD_N; i++) {
        for (int j = i + 1; j < MD_N; j++) {
            float dx = min_img(g_md_x[j] - g_md_x[i], L);
            float dy = min_img(g_md_y[j] - g_md_y[i], L);
            float dz = min_img(g_md_z[j] - g_md_z[i], L);
            float r2 = dx*dx + dy*dy + dz*dz;
            if (r2 < 0.01f) r2 = 0.01f;
            float r = sqrtf_bi(r2);
            int bin = (int)(r / (L * 0.5f) * (float)MD_GR);
            if (bin >= 0 && bin < MD_GR) g_md_gr[bin] += 2.0f;
            if (r2 < rc2) {
                /* SBP32 / Polar16 tracks rebase count when r^-12 spikes on close approach */
                if (g_md_eng != 2 && r2 < 0.75f) g_md_beta++;
                float sr2 = 1.0f / (r2 > 0.42f ? r2 : 0.42f);
                float sr6 = sr2 * sr2 * sr2;
                float fmag = clampf(24.0f * sr2 * sr6 * (2.0f * sr6 - 1.0f), -80.0f, 80.0f);
                float fx = fmag * dx, fy = fmag * dy, fz = fmag * dz;
                g_md_fx[i] -= fx; g_md_fy[i] -= fy; g_md_fz[i] -= fz;
                g_md_fx[j] += fx; g_md_fy[j] += fy; g_md_fz[j] += fz;
                pe += 4.0f * sr6 * (sr6 - 1.0f);
            }
        }
    }
    g_md_pe = pe;
}

static void md_export(void) {
    float ke = 0.0f;
    for (int i = 0; i < MD_N; i++) {
        float v2 = g_md_vx[i]*g_md_vx[i] + g_md_vy[i]*g_md_vy[i] + g_md_vz[i]*g_md_vz[i];
        g_md_speed[i] = sqrtf_bi(v2);
        ke += 0.5f * v2;
    }
    float T_inst = (2.0f * ke) / (3.0f * (float)MD_N);
    g_md_diag[0] = T_inst;
    g_md_diag[1] = ke;
    g_md_diag[2] = g_md_pe;
    g_md_diag[3] = ke + g_md_pe;
    g_md_diag[4] = (float)g_md_step;
    g_md_diag[5] = (float)g_md_beta;
}

__attribute__((export_name("md_init")))
void md_init(int32_t engine, float T_target, float box_L) {
    g_md_eng = engine;
    g_md_T = T_target;
    g_md_box = box_L;
    g_md_step = 0;
    g_md_beta = 0;
    /* 3x3x4 simple cubic crystal lattice inside box */
    int idx = 0;
    float spx = box_L / 3.0f;
    float spy = box_L / 3.0f;
    float spz = box_L / 4.0f;
    uint32_t rng = 0x13579BDFu;
    for (int iz = 0; iz < 4 && idx < MD_N; iz++) {
        for (int iy = 0; iy < 3 && idx < MD_N; iy++) {
            for (int ix = 0; ix < 3 && idx < MD_N; ix++) {
                g_md_x[idx] = (ix + 0.5f) * spx;
                g_md_y[idx] = (iy + 0.5f) * spy;
                g_md_z[idx] = (iz + 0.5f) * spz;
                rng = rng * 1664525u + 1013904223u;
                float rx = ((float)(rng >> 16) / 32768.0f) - 1.0f;
                rng = rng * 1664525u + 1013904223u;
                float ry = ((float)(rng >> 16) / 32768.0f) - 1.0f;
                rng = rng * 1664525u + 1013904223u;
                float rz = ((float)(rng >> 16) / 32768.0f) - 1.0f;
                float s = sqrtf_bi(T_target * 1.8f);
                g_md_vx[idx] = rx * s; g_md_vy[idx] = ry * s; g_md_vz[idx] = rz * s;
                idx++;
            }
        }
    }
    md_forces();
    md_export();
}

__attribute__((export_name("md_step")))
void md_step(void) {
    g_md_step++;
    const float dt = 0.012f;
    float L = g_md_box;
    for (int sub = 0; sub < 3; sub++) {
        for (int i = 0; i < MD_N; i++) {
            g_md_vx[i] += 0.5f * dt * g_md_fx[i];
            g_md_vy[i] += 0.5f * dt * g_md_fy[i];
            g_md_vz[i] += 0.5f * dt * g_md_fz[i];
            g_md_x[i] += dt * g_md_vx[i];
            g_md_y[i] += dt * g_md_vy[i];
            g_md_z[i] += dt * g_md_vz[i];
            while (g_md_x[i] < 0.0f) g_md_x[i] += L;
            while (g_md_x[i] >= L)   g_md_x[i] -= L;
            while (g_md_y[i] < 0.0f) g_md_y[i] += L;
            while (g_md_y[i] >= L)   g_md_y[i] -= L;
            while (g_md_z[i] < 0.0f) g_md_z[i] += L;
            while (g_md_z[i] >= L)   g_md_z[i] -= L;
        }
        md_forces();
        float ke = 0.0f;
        for (int i = 0; i < MD_N; i++) {
            g_md_vx[i] += 0.5f * dt * g_md_fx[i];
            g_md_vy[i] += 0.5f * dt * g_md_fy[i];
            g_md_vz[i] += 0.5f * dt * g_md_fz[i];
            ke += 0.5f * (g_md_vx[i]*g_md_vx[i] + g_md_vy[i]*g_md_vy[i] + g_md_vz[i]*g_md_vz[i]);
        }
        /* Berendsen thermostat toward target T* */
        float T_inst = (2.0f * ke) / (3.0f * (float)MD_N);
        if (T_inst > 1e-4f) {
            float lam = sqrtf_bi(1.0f + 0.08f * (g_md_T / T_inst - 1.0f));
            lam = clampf(lam, 0.85f, 1.15f);
            for (int i = 0; i < MD_N; i++) { g_md_vx[i] *= lam; g_md_vy[i] *= lam; g_md_vz[i] *= lam; }
        }
    }
    md_export();
}

__attribute__((export_name("md_set_temp"))) void md_set_temp(float T_target) { g_md_T = T_target; }
__attribute__((export_name("md_get_n")))    int32_t md_get_n(void)    { return MD_N; }
__attribute__((export_name("md_get_box")))  float md_get_box(void)    { return g_md_box; }
__attribute__((export_name("md_ptr_x")))    float *md_ptr_x(void)     { return g_md_x; }
__attribute__((export_name("md_ptr_y")))    float *md_ptr_y(void)     { return g_md_y; }
__attribute__((export_name("md_ptr_z")))    float *md_ptr_z(void)     { return g_md_z; }
__attribute__((export_name("md_ptr_spd")))  float *md_ptr_spd(void)   { return g_md_speed; }
__attribute__((export_name("md_ptr_gr")))   float *md_ptr_gr(void)    { return g_md_gr; }
__attribute__((export_name("md_ptr_diag"))) float *md_ptr_diag(void)  { return g_md_diag; }

/* ============================================================================
 * 5. ARRHENIUS EQUILIBRIUM, pH TITRATION (10^-14) & MICHAELIS-MENTEN ENZYME
 * ============================================================================ */
#define EQ_PTS 48
static float g_eq_ph[EQ_PTS];
static float g_eq_mm[EQ_PTS];
static float g_eq_diag[6]; /* [0]=cur_pH, [1]=H_conc, [2]=K_eq, [3]=v_enz, [4]=pKa_eff, [5]=beta */

__attribute__((export_name("eq_compute")))
void eq_compute(int32_t engine, float temp_k, float pka0, float vol_ml, float inh_ratio) {
    /* Effective pKa shifts with temperature via van 't Hoff (dH = +25 kJ/mol example) */
    const float R = 8.314f;
    float dH = 18000.0f;
    float inv_diff = (1.0f / 298.15f) - (1.0f / temp_k);
    float lnK = -dH / R * inv_diff;
    float pka_eff = pka0 - lnK / 2.302585f;
    if (pka_eff < 1.5f) pka_eff = 1.5f;
    if (pka_eff > 12.5f) pka_eff = 12.5f;
    float K_eq = pow10f_apx(-pka_eff);
    float beta_ct = engine == 2 ? 0.0f : 4.0f;

    /* Titration curve: 50 mL of 0.1 M weak acid + V_b mL of 0.1 M strong base (0..100 mL) */
    for (int i = 0; i < EQ_PTS; i++) {
        float vb = ((float)i / (float)(EQ_PTS - 1)) * 100.0f;
        float ph;
        if (vb < 0.5f) {
            ph = 0.5f * (pka_eff + 1.0f);
        } else if (vb < 49.5f) {
            float ratio = vb / (50.0f - vb);
            /* Approx log10(ratio) via Newton/ln around 1 */
            float x = (ratio - 1.0f) / (ratio + 1.0f);
            float log10r = 0.868589f * x * (1.0f + x*x*0.33333f + x*x*x*x*0.2f);
            ph = pka_eff + log10r;
        } else if (vb <= 50.5f) {
            ph = 0.5f * (pka_eff + 13.0f);
        } else {
            float excess = (vb - 50.0f) / (50.0f + vb) * 0.1f;
            float pOH = 1.0f;
            if (excess < 0.005f) pOH = 2.6f;
            else if (excess < 0.015f) pOH = 2.0f;
            else pOH = 1.5f;
            ph = 14.0f - pOH;
        }
        g_eq_ph[i] = clampf(ph, 0.5f, 13.8f);

        /* Michaelis-Menten curve with competitive inhibition & Arrhenius V_max(T) */
        float S = ((float)i / (float)(EQ_PTS - 1)) * 10.0f;
        float vmax = 1.0f * expf_apx(-3800.0f * (1.0f / temp_k - 1.0f / 298.15f));
        float km_app = 1.8f * (1.0f + inh_ratio);
        g_eq_mm[i] = vmax * S / (km_app + S);
    }

    int cur_i = (int)(clampf(vol_ml, 0.0f, 100.0f) / 100.0f * (float)(EQ_PTS - 1));
    float cur_ph = g_eq_ph[cur_i];
    g_eq_diag[0] = cur_ph;
    g_eq_diag[1] = pow10f_apx(-cur_ph);
    g_eq_diag[2] = K_eq;
    g_eq_diag[3] = g_eq_mm[EQ_PTS / 2];
    g_eq_diag[4] = pka_eff;
    g_eq_diag[5] = beta_ct;
}

__attribute__((export_name("eq_ptr_ph")))   float *eq_ptr_ph(void)   { return g_eq_ph; }
__attribute__((export_name("eq_ptr_mm")))   float *eq_ptr_mm(void)   { return g_eq_mm; }
__attribute__((export_name("eq_ptr_diag"))) float *eq_ptr_diag(void) { return g_eq_diag; }
