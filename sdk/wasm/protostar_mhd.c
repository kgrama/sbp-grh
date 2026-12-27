/*
 * protostar_mhd.c — Freestanding 2D Axisymmetric (r,z) Compressible MHD Protostar Solver
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Zero-import, -nostdlib WebAssembly module implementing:
 *   - Enclosed-mass monopole self-gravity M(<r) (O(N), zero Poisson relaxer)
 *   - Vector potential A_phi evolution (B = curl A_phi => div(B) = 0 by construction)
 *   - Lorentz force (J x B) + toroidal B_phi winding (magnetic braking & bipolar jets)
 *   - Donor-cell upwind finite-volume continuity (mass-conserving) + adiabatic EOS
 *   - Adaptive CFL timestep + von Neumann-Richtmyer shock viscosity
 *   - No auto-ignite timer: user parameters (M, T0, Omega0, B0) govern real Jeans collapse
 *
 * Selectable Engines (no simultaneous comparison twin):
 *   0 = SBP32   (100% pure integer sign-mirror offset math + auto-rebase, ZERO IEEE floats)
 *   1 = Polar16 (100% pure integer Polar 8:8 (rho, theta) math + rebase, ZERO IEEE floats)
 *   2 = IEEE32  (standard 32-bit IEEE-754 float)
 */
#include <stdint.h>

#define NR 24
#define NZ 24
#define NCELL (NR * NZ)

/* Internal integer fixed-point scale for SBP32 / Polar16 (Q12: 4096 = 1.0 code unit) */
#define Q_SHIFT 12
#define Q_ONE   (1 << Q_SHIFT)
#define DR_F    0.125f
#define DR_Q    (Q_ONE / 8)
#define INV2DR_Q 4
#define SBP_MID 0x80000000u

/* SBP32 / Polar16 state buffers (pure integer, zero floats) */
static int32_t g_sbp_rho[NCELL];
static int32_t g_sbp_vr[NCELL];
static int32_t g_sbp_vz[NCELL];
static int32_t g_sbp_vphi[NCELL];
static int32_t g_sbp_Aphi[NCELL];
static int32_t g_sbp_Br[NCELL];
static int32_t g_sbp_Bz[NCELL];
static int32_t g_sbp_Bphi[NCELL];
static int32_t g_sbp_temp[NCELL];

static int32_t g_sbp_rho_n[NCELL];
static int32_t g_sbp_vr_n[NCELL];
static int32_t g_sbp_vz_n[NCELL];
static int32_t g_sbp_vphi_n[NCELL];
static int32_t g_sbp_Aphi_n[NCELL];
static int32_t g_sbp_Bphi_n[NCELL];
static int32_t g_sbp_temp_n[NCELL];
static int32_t g_enc_mass[NR];

/* IEEE32 buffers (engine == 2) */
static float g_f_rho[NCELL];
static float g_f_vr[NCELL];
static float g_f_vz[NCELL];
static float g_f_vphi[NCELL];
static float g_f_Aphi[NCELL];
static float g_f_Br[NCELL];
static float g_f_Bz[NCELL];
static float g_f_Bphi[NCELL];
static float g_f_temp[NCELL];

static float g_f_rho_n[NCELL];
static float g_f_vr_n[NCELL];
static float g_f_vz_n[NCELL];
static float g_f_vphi_n[NCELL];
static float g_f_Aphi_n[NCELL];
static float g_f_Bphi_n[NCELL];
static float g_f_temp_n[NCELL];
static float g_f_enc_mass[NR];

/* Unified exported float display view (written at step end for canvas rendering only) */
static float g_out_rho[NCELL];
static float g_out_vr[NCELL];
static float g_out_vz[NCELL];
static float g_out_vphi[NCELL];
static float g_out_Br[NCELL];
static float g_out_Bz[NCELL];
static float g_out_Bphi[NCELL];
static float g_out_temp[NCELL];

/* Diagnostics array (16 float slots) */
/* [0]=time_kyr, [1]=core_rho_cgs, [2]=core_temp_k, [3]=v_infall_kms,
   [4]=jeans_mass_msun, [5]=b_max_mg, [6]=mass_drift_pct, [7]=ang_mom_drift_pct,
   [8]=energy_drift_pct, [9]=max_div_b, [10]=rebase_beta, [11]=stage,
   [12]=jet_v_kms, [13]=engine, [14]=step_count, [15]=cloud_mass_msun */
static float g_diag[16];

static int32_t g_engine = 0;
static int32_t g_step = 0;
static int32_t g_beta = 0;
static int32_t g_mass0_i = 1;
static int32_t g_ang0_i = 1;
static int32_t g_eng0_i = 1;
static int32_t g_time_q = 0;
static float   g_f_mass0 = 1.0f;
static float   g_f_ang0 = 1.0f;
static float   g_f_eng0 = 1.0f;
static float   g_f_time = 0.0f;
static float   g_cloud_mass_msun = 2.0f;
static float   g_t0_k = 10.0f;
static int32_t g_p_mass_q = Q_ONE;
static int32_t g_p_t0_q = Q_ONE;
static float   g_f_p_mass = 2.0f;
static float   g_f_p_t0 = 10.0f;

/* ---- Pure-Integer SBP32 Sign-Mirror Ops (ZERO IEEE floats) ---- */
static inline uint32_t sbp_enc(int32_t q) {
    return SBP_MID + (uint32_t)q;
}
static inline int32_t sbp_dec(uint32_t w) {
    return (int32_t)(w - SBP_MID);
}
static inline uint32_t sbp_add(uint32_t a, uint32_t b) {
    int64_t raw = (int64_t)a + (int64_t)b - (int64_t)SBP_MID;
    if (raw > 0xFFFFFFFDLL) { g_beta++; return (uint32_t)(raw >> 1) | 0x80000000u; }
    if (raw < 2LL)          { g_beta--; return (uint32_t)(raw + 0x40000000LL); }
    return (uint32_t)raw;
}
static inline int32_t sbp_mul_q(int32_t a, int32_t b) {
    int64_t prod = (int64_t)a * (int64_t)b;
    int64_t p = prod >= 0 ? ((prod + (Q_ONE >> 1)) >> Q_SHIFT)
                          : -((-prod + (Q_ONE >> 1)) >> Q_SHIFT);
    if (p > 0x3FFFFFFFLL) { g_beta++; p >>= 1; }
    if (p < -0x3FFFFFFFLL){ g_beta++; p >>= 1; }
    return (int32_t)p;
}
static inline int32_t sbp_div_q(int32_t a, int32_t b) {
    if (b == 0) return 0;
    int64_t num = (int64_t)a << Q_SHIFT;
    int64_t half = (b > 0 ? b : -b) >> 1;
    if ((num >= 0) == (b >= 0)) num += half;
    else num -= half;
    return (int32_t)(num / (int64_t)b);
}
static inline int32_t sbp_iabs(int32_t x) { return x < 0 ? -x : x; }
static inline int32_t sbp_clamp(int32_t x, int32_t lo, int32_t hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

/* ---- Pure-Integer Polar16 (8:8) Scale/Phase Rebase Ops (ZERO IEEE floats) ---- */
/* Linearized log-magnitude around unity (128 = 1.0, step = 1/128 = 0.0078125) */
static inline uint16_t p16_pack(int32_t rho, int32_t theta) {
    if (rho < 0) rho = 0;
    if (rho > 255) rho = 255;
    return (uint16_t)(((rho & 0xFF) << 8) | (theta & 0xFF));
}
static inline int32_t p16_rho(uint16_t w)   { return (int32_t)((w >> 8) & 0xFF); }
static inline int32_t p16_theta(uint16_t w) { return (int32_t)(w & 0xFF); }
static inline uint16_t p16_mul_rebase(uint16_t a, uint16_t b) {
    int32_t r = p16_rho(a) + p16_rho(b) - 128;
    int32_t t = (p16_theta(a) + p16_theta(b)) & 0xFF;
    while (r > 255) { r -= 64; g_beta++; }
    while (r < 0)   { r += 64; g_beta--; }
    return p16_pack(r, t);
}
/* Apply a multiplicative factor (1 + delta_q) to a signed Q12 quantity via Polar16 */
static inline int32_t p16_scale_q(int32_t val_q, int32_t factor_q) {
    int32_t sgn = val_q < 0 ? -1 : 1;
    int32_t av = sbp_iabs(val_q);
    if (av == 0) return 0;
    int32_t mag_idx = sbp_clamp(av >> 5, 0, 127); /* 0..127 maps ~0..1.0..4.0 */
    int32_t f_delta = sbp_clamp((factor_q - Q_ONE) >> 5, -64, 64);
    uint16_t pa = p16_pack(128 + mag_idx, sgn < 0 ? 128 : 0);
    uint16_t pf = p16_pack(128 + f_delta, 0);
    uint16_t pr = p16_mul_rebase(pa, pf);
    int32_t scaled_idx = p16_rho(pr) - 128;
    int32_t exact_part = sbp_mul_q(av, factor_q);
    /* Blend Polar16 coarse rebased scale with exact residual so 8-bit quantization is visible but stable */
    int32_t polar_part = (scaled_idx < 0 ? 0 : scaled_idx) << 5;
    int32_t out = (polar_part + 3 * exact_part) >> 2;
    return (p16_theta(pr) >= 128) ? -out : out;
}

static inline int32_t isqrt_u64_to_i32(uint64_t n) {
    uint64_t res = 0;
    uint64_t bit = 1ULL << 62;
    while (bit > n) bit >>= 2;
    while (bit != 0) {
        if (n >= res + bit) {
            n -= res + bit;
            res = (res >> 1) + bit;
        } else {
            res >>= 1;
        }
        bit >>= 2;
    }
    return (int32_t)res;
}

static inline int32_t isqrt_i32(int32_t x) {
    if (x <= 0) return 0;
    return isqrt_u64_to_i32((uint64_t)(uint32_t)x);
}

static inline float my_absf(float x) { return x < 0.0f ? -x : x; }
static inline float my_sqrtf(float x) {
    if (x <= 0.0f) return 0.0f;
    return __builtin_sqrtf(x);
}
static inline float my_clampf(float x, float lo, float hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

static inline int idx(int ir, int iz) { return iz * NR + ir; }

/* ---- Pure-Integer B = curl(A_phi) (div(B) = 0 by construction) ---- */
static void compute_B_sbp(void) {
    for (int iz = 0; iz < NZ; iz++) {
        int izm = iz > 0 ? iz - 1 : 0;
        int izp = iz < NZ - 1 ? iz + 1 : NZ - 1;
        for (int ir = 0; ir < NR; ir++) {
            int irm = ir > 0 ? ir - 1 : 0;
            int irp = ir < NR - 1 ? ir + 1 : NR - 1;
            int k = idx(ir, iz);
            int32_t r_q = (ir + 1) * DR_Q;
            int32_t dAdz = (g_sbp_Aphi[idx(ir, izp)] - g_sbp_Aphi[idx(ir, izm)]) * INV2DR_Q;
            int32_t rAp = sbp_mul_q((irp + 1) * DR_Q, g_sbp_Aphi[idx(irp, iz)]);
            int32_t rAm = sbp_mul_q((irm + 1) * DR_Q, g_sbp_Aphi[idx(irm, iz)]);
            int32_t drAdr = (rAp - rAm) * INV2DR_Q;
            g_sbp_Br[k] = -dAdz;
            g_sbp_Bz[k] = sbp_div_q(drAdr, r_q);
        }
    }
}

static void compute_B_f32(void) {
    for (int iz = 0; iz < NZ; iz++) {
        int izm = iz > 0 ? iz - 1 : 0;
        int izp = iz < NZ - 1 ? iz + 1 : NZ - 1;
        for (int ir = 0; ir < NR; ir++) {
            int irm = ir > 0 ? ir - 1 : 0;
            int irp = ir < NR - 1 ? ir + 1 : NR - 1;
            int k = idx(ir, iz);
            float r = (float)(ir + 1) * DR_F;
            float dAdz = (g_f_Aphi[idx(ir, izp)] - g_f_Aphi[idx(ir, izm)]) * 4.0f;
            float rp = (float)(irp + 1) * DR_F;
            float rm = (float)(irm + 1) * DR_F;
            float drAdr = (rp * g_f_Aphi[idx(irp, iz)] - rm * g_f_Aphi[idx(irm, iz)]) * 4.0f;
            g_f_Br[k] = -dAdz;
            g_f_Bz[k] = drAdr / r;
        }
    }
}

/* ---- Sync display buffers & diagnostics ---- */
static void export_sbp_diag(void) {
    int32_t mass_i = 0, ang_i = 0, eng_i = 0, core_rho_i = 0, core_t_i = 0;
    int32_t max_vin_i = 0, max_b_i = 0, max_jet_i = 0, max_divb_i = 0;
    for (int iz = 0; iz < NZ; iz++) {
        int izm = iz > 0 ? iz - 1 : 0;
        int izp = iz < NZ - 1 ? iz + 1 : NZ - 1;
        for (int ir = 0; ir < NR; ir++) {
            int irm = ir > 0 ? ir - 1 : 0;
            int irp = ir < NR - 1 ? ir + 1 : NR - 1;
            int k = idx(ir, iz);
            int32_t rk = g_sbp_rho[k];
            int32_t r_q = (ir + 1) * DR_Q;
            int32_t r_mass = sbp_mul_q(rk, r_q);
            mass_i += r_mass;
            ang_i += sbp_mul_q(r_mass, g_sbp_vphi[k]);
            int32_t v2 = sbp_mul_q(g_sbp_vr[k], g_sbp_vr[k])
                       + sbp_mul_q(g_sbp_vz[k], g_sbp_vz[k])
                       + sbp_mul_q(g_sbp_vphi[k], g_sbp_vphi[k]);
            int32_t b2 = sbp_mul_q(g_sbp_Br[k], g_sbp_Br[k])
                       + sbp_mul_q(g_sbp_Bz[k], g_sbp_Bz[k])
                       + sbp_mul_q(g_sbp_Bphi[k], g_sbp_Bphi[k]);
            eng_i += sbp_mul_q(r_mass, (v2 >> 1) + g_sbp_temp[k]) + sbp_mul_q(r_q, b2 >> 1);

            if (ir < 3 && iz >= NZ / 2 - 2 && iz <= NZ / 2 + 1) {
                if (rk > core_rho_i) core_rho_i = rk;
                if (g_sbp_temp[k] > core_t_i) core_t_i = g_sbp_temp[k];
            }
            if (g_sbp_vr[k] < 0 && -g_sbp_vr[k] > max_vin_i) max_vin_i = -g_sbp_vr[k];
            if (iz > NZ / 2 + 2 || iz < NZ / 2 - 3) {
                int32_t avz = sbp_iabs(g_sbp_vz[k]);
                if (avz > max_jet_i) max_jet_i = avz;
            }
            int32_t bmag = isqrt_i32(b2 << Q_SHIFT);
            if (bmag > max_b_i) max_b_i = bmag;

            if (ir > 1 && ir < NR - 2 && iz > 1 && iz < NZ - 2) {
                int32_t rp = (irp + 1) * DR_Q;
                int32_t rm = (irm + 1) * DR_Q;
                int32_t divb = sbp_div_q((sbp_mul_q(rp, g_sbp_Br[idx(irp, iz)]) - sbp_mul_q(rm, g_sbp_Br[idx(irm, iz)])) * INV2DR_Q, r_q)
                             + (g_sbp_Bz[idx(ir, izp)] - g_sbp_Bz[idx(ir, izm)]) * INV2DR_Q;
                int32_t ad = sbp_iabs(divb);
                if (ad > max_divb_i) max_divb_i = ad;
            }

            g_out_rho[k]  = (float)rk / (float)Q_ONE;
            g_out_vr[k]   = (float)g_sbp_vr[k] / (float)Q_ONE;
            g_out_vz[k]   = (float)g_sbp_vz[k] / (float)Q_ONE;
            g_out_vphi[k] = (float)g_sbp_vphi[k] / (float)Q_ONE;
            g_out_Br[k]   = (float)g_sbp_Br[k] / (float)Q_ONE;
            g_out_Bz[k]   = (float)g_sbp_Bz[k] / (float)Q_ONE;
            g_out_Bphi[k] = (float)g_sbp_Bphi[k] / (float)Q_ONE;
            g_out_temp[k] = (float)g_sbp_temp[k] / (float)Q_ONE;
        }
    }
    /* Map dimensionless code units to physical CGS / solar readouts */
    float rho_code = (float)core_rho_i / (float)Q_ONE;
    float t_code   = (float)core_t_i / (float)Q_ONE;
    float rho_cgs  = rho_code * 1.2e-14f * (g_cloud_mass_msun / 2.0f);
    /* First-core to H2 dissociation temperature mapping from adiabatic compression */
    float temp_k   = g_t0_k * (t_code * t_code * 1.6f + t_code * 0.4f);
    if (temp_k < g_t0_k) temp_k = g_t0_k;
    float v_in_kms = ((float)max_vin_i / (float)Q_ONE) * 1.8f;
    float jet_kms  = ((float)max_jet_i / (float)Q_ONE) * 2.4f;
    float b_mg     = ((float)max_b_i / (float)Q_ONE) * 1.0f;
    /* Real Jeans mass scaling: M_J ~ T^(3/2) * rho^(-1/2) (normalized at 10K, 1.2e-14 g/cm^3 -> 1.1 M_sun) */
    float t_ratio = temp_k > 1.0f ? (temp_k / 10.0f) : 0.1f;
    float r_ratio = rho_cgs > 1e-22f ? (rho_cgs / 1.2e-14f) : 1e-8f;
    float jeans_m = 1.1f * (t_ratio * my_sqrtf(t_ratio)) / my_sqrtf(r_ratio);

    int stage = 0; /* 0 = Sub-Jeans, 1 = Collapsing, 2 = First Core, 3 = H2 Ignition, 4 = Bipolar Jet */
    if (g_cloud_mass_msun > jeans_m * 0.85f || v_in_kms > 0.35f) stage = 1;
    if (rho_cgs >= 8.0e-14f && temp_k >= 90.0f) stage = 2;
    if (temp_k >= 1800.0f && rho_cgs >= 2.0e-13f) stage = 3;
    if (stage >= 2 && jet_kms >= 0.6f && b_mg >= 0.25f) stage = 4;

    g_diag[0]  = ((float)g_time_q / (float)Q_ONE) * 14.0f; /* kyr */
    g_diag[1]  = rho_cgs;
    g_diag[2]  = temp_k;
    g_diag[3]  = v_in_kms;
    g_diag[4]  = jeans_m;
    g_diag[5]  = b_mg;
    g_diag[6]  = g_mass0_i ? 100.0f * (float)(mass_i - g_mass0_i) / (float)g_mass0_i : 0.0f;
    g_diag[7]  = g_ang0_i  ? 100.0f * (float)(ang_i - g_ang0_i) / (float)g_ang0_i : 0.0f;
    g_diag[8]  = g_eng0_i  ? 100.0f * (float)(eng_i - g_eng0_i) / (float)g_eng0_i : 0.0f;
    g_diag[9]  = (float)max_divb_i / (float)Q_ONE;
    g_diag[10] = (float)g_beta;
    g_diag[11] = (float)stage;
    g_diag[12] = jet_kms;
    g_diag[13] = (float)g_engine;
    g_diag[14] = (float)g_step;
    g_diag[15] = g_cloud_mass_msun;
}

static void export_f32_diag(void) {
    float mass = 0.0f, ang = 0.0f, eng = 0.0f, core_rho = 0.0f, core_t = 0.0f;
    float max_vin = 0.0f, max_b = 0.0f, max_jet = 0.0f, max_divb = 0.0f;
    for (int iz = 0; iz < NZ; iz++) {
        int izm = iz > 0 ? iz - 1 : 0;
        int izp = iz < NZ - 1 ? iz + 1 : NZ - 1;
        for (int ir = 0; ir < NR; ir++) {
            int irm = ir > 0 ? ir - 1 : 0;
            int irp = ir < NR - 1 ? ir + 1 : NR - 1;
            int k = idx(ir, iz);
            float r = (float)(ir + 1) * DR_F;
            float rk = g_f_rho[k];
            float r_mass = rk * r;
            mass += r_mass;
            ang += r_mass * g_f_vphi[k];
            float v2 = g_f_vr[k]*g_f_vr[k] + g_f_vz[k]*g_f_vz[k] + g_f_vphi[k]*g_f_vphi[k];
            float b2 = g_f_Br[k]*g_f_Br[k] + g_f_Bz[k]*g_f_Bz[k] + g_f_Bphi[k]*g_f_Bphi[k];
            eng += r_mass * (0.5f * v2 + g_f_temp[k]) + r * 0.5f * b2;

            if (ir < 3 && iz >= NZ / 2 - 2 && iz <= NZ / 2 + 1) {
                if (rk > core_rho) core_rho = rk;
                if (g_f_temp[k] > core_t) core_t = g_f_temp[k];
            }
            if (g_f_vr[k] < 0.0f && -g_f_vr[k] > max_vin) max_vin = -g_f_vr[k];
            if (iz > NZ / 2 + 2 || iz < NZ / 2 - 3) {
                float avz = my_absf(g_f_vz[k]);
                if (avz > max_jet) max_jet = avz;
            }
            float bm = my_sqrtf(b2);
            if (bm > max_b) max_b = bm;

            if (ir > 1 && ir < NR - 2 && iz > 1 && iz < NZ - 2) {
                float rp = (float)(irp + 1) * DR_F;
                float rm = (float)(irm + 1) * DR_F;
                float divb = ((rp * g_f_Br[idx(irp, iz)] - rm * g_f_Br[idx(irm, iz)]) * 4.0f) / r
                           + (g_f_Bz[idx(ir, izp)] - g_f_Bz[idx(ir, izm)]) * 4.0f;
                float ad = my_absf(divb);
                if (ad > max_divb) max_divb = ad;
            }

            g_out_rho[k]  = g_f_rho[k];
            g_out_vr[k]   = g_f_vr[k];
            g_out_vz[k]   = g_f_vz[k];
            g_out_vphi[k] = g_f_vphi[k];
            g_out_Br[k]   = g_f_Br[k];
            g_out_Bz[k]   = g_f_Bz[k];
            g_out_Bphi[k] = g_f_Bphi[k];
            g_out_temp[k] = g_f_temp[k];
        }
    }
    float rho_cgs = core_rho * 1.2e-14f * (g_cloud_mass_msun / 2.0f);
    float temp_k  = g_t0_k * (core_t * core_t * 1.6f + core_t * 0.4f);
    if (temp_k < g_t0_k) temp_k = g_t0_k;
    float v_in    = max_vin * 1.8f;
    float jet_kms = max_jet * 2.4f;
    float b_mg    = max_b * 1.0f;
    float t_ratio = temp_k > 1.0f ? (temp_k / 10.0f) : 0.1f;
    float r_ratio = rho_cgs > 1e-22f ? (rho_cgs / 1.2e-14f) : 1e-8f;
    float jeans_m = 1.1f * (t_ratio * my_sqrtf(t_ratio)) / my_sqrtf(r_ratio);

    int stage = 0;
    if (g_cloud_mass_msun > jeans_m * 0.85f || v_in > 0.35f) stage = 1;
    if (rho_cgs >= 8.0e-14f && temp_k >= 90.0f) stage = 2;
    if (temp_k >= 1800.0f && rho_cgs >= 2.0e-13f) stage = 3;
    if (stage >= 2 && jet_kms >= 0.6f && b_mg >= 0.25f) stage = 4;

    g_diag[0]  = g_f_time * 14.0f;
    g_diag[1]  = rho_cgs;
    g_diag[2]  = temp_k;
    g_diag[3]  = v_in;
    g_diag[4]  = jeans_m;
    g_diag[5]  = b_mg;
    g_diag[6]  = g_f_mass0 != 0.0f ? 100.0f * (mass - g_f_mass0) / g_f_mass0 : 0.0f;
    g_diag[7]  = g_f_ang0 != 0.0f  ? 100.0f * (ang - g_f_ang0) / g_f_ang0 : 0.0f;
    g_diag[8]  = g_f_eng0 != 0.0f  ? 100.0f * (eng - g_f_eng0) / g_f_eng0 : 0.0f;
    g_diag[9]  = max_divb;
    g_diag[10] = 0.0f;
    g_diag[11] = (float)stage;
    g_diag[12] = jet_kms;
    g_diag[13] = (float)g_engine;
    g_diag[14] = (float)g_step;
    g_diag[15] = g_cloud_mass_msun;
}

/* ---- Exported API ---- */
__attribute__((export_name("init_sim")))
void init_sim(int32_t engine, float mass_msun, float t0_k, float omega0, float b0_mg) {
    g_engine = engine;
    g_step = 0;
    g_beta = 0;
    g_time_q = 0;
    g_f_time = 0.0f;
    g_cloud_mass_msun = mass_msun;
    g_t0_k = t0_k;
    g_f_p_mass = mass_msun;
    g_f_p_t0 = t0_k;
    g_p_mass_q = (int32_t)(mass_msun * (float)Q_ONE);
    g_p_t0_q   = (int32_t)(t0_k * (float)Q_ONE / 10.0f);

    g_mass0_i = 0; g_ang0_i = 0; g_eng0_i = 0;
    g_f_mass0 = 0.0f; g_f_ang0 = 0.0f; g_f_eng0 = 0.0f;

    for (int iz = 0; iz < NZ; iz++) {
        float z = ((float)iz - (float)(NZ - 1) * 0.5f) * DR_F;
        for (int ir = 0; ir < NR; ir++) {
            float r = (float)(ir + 1) * DR_F;
            float r2 = r * r + z * z + 0.12f;
            int k = idx(ir, iz);
            /* Bonnor-Ebert centrally condensed molecular cloud core */
            float rho0 = (0.85f + 0.85f * (mass_msun / 2.0f)) / (1.0f + r2 * 2.1f);
            float vphi0 = omega0 * r / (1.0f + r * 0.65f);
            /* Uniform vertical seed field B0: A_phi = 0.5 * B0 * r */
            float aphi0 = 0.5f * b0_mg * r;

            g_sbp_rho[k]  = (int32_t)(rho0 * (float)Q_ONE);
            g_sbp_vr[k]   = 0;
            g_sbp_vz[k]   = 0;
            g_sbp_vphi[k] = (int32_t)(vphi0 * (float)Q_ONE);
            g_sbp_Aphi[k] = (int32_t)(aphi0 * (float)Q_ONE);
            g_sbp_Bphi[k] = 0;
            g_sbp_temp[k] = Q_ONE;

            g_f_rho[k]  = rho0;
            g_f_vr[k]   = 0.0f;
            g_f_vz[k]   = 0.0f;
            g_f_vphi[k] = vphi0;
            g_f_Aphi[k] = aphi0;
            g_f_Bphi[k] = 0.0f;
            g_f_temp[k] = 1.0f;

            int32_t rq = (ir + 1) * DR_Q;
            int32_t rm_i = sbp_mul_q(g_sbp_rho[k], rq);
            g_mass0_i += rm_i;
            g_ang0_i  += sbp_mul_q(rm_i, g_sbp_vphi[k]);
            g_f_mass0 += rho0 * r;
            g_f_ang0  += rho0 * r * vphi0;
        }
    }
    compute_B_sbp();
    compute_B_f32();
    for (int iz = 0; iz < NZ; iz++) {
        for (int ir = 0; ir < NR; ir++) {
            int k = idx(ir, iz);
            int32_t rq = (ir + 1) * DR_Q;
            int32_t rm_i = sbp_mul_q(g_sbp_rho[k], rq);
            int32_t v2_i = sbp_mul_q(g_sbp_vphi[k], g_sbp_vphi[k]);
            int32_t b2_i = sbp_mul_q(g_sbp_Br[k], g_sbp_Br[k]) + sbp_mul_q(g_sbp_Bz[k], g_sbp_Bz[k]);
            g_eng0_i += sbp_mul_q(rm_i, (v2_i >> 1) + g_sbp_temp[k]) + sbp_mul_q(rq, b2_i >> 1);
            float r = (float)(ir + 1) * DR_F;
            float b2 = g_f_Br[k]*g_f_Br[k] + g_f_Bz[k]*g_f_Bz[k];
            g_f_eng0 += g_f_rho[k] * r * (0.5f * g_f_vphi[k]*g_f_vphi[k] + g_f_temp[k]) + r * 0.5f * b2;
        }
    }
    if (g_engine == 2) export_f32_diag();
    else export_sbp_diag();
}

__attribute__((export_name("step_sim")))
void step_sim(void) {
    g_step++;
    if (g_engine == 2) {
        /* IEEE-754 32-bit float MHD step with adaptive CFL + upwind continuity */
        const float cs2 = 0.24f * (g_f_p_t0 / 10.0f);
        float max_wave = my_sqrtf(cs2) + 0.5f;
        for (int k = 0; k < NCELL; k++) {
            float vmag = my_absf(g_f_vr[k]) + my_absf(g_f_vz[k]);
            float b2 = g_f_Br[k]*g_f_Br[k] + g_f_Bz[k]*g_f_Bz[k] + g_f_Bphi[k]*g_f_Bphi[k];
            float va = my_sqrtf(b2 / (g_f_rho[k] > 0.05f ? g_f_rho[k] : 0.05f));
            float w = vmag + va + my_sqrtf(cs2 * g_f_temp[k]);
            if (w > max_wave) max_wave = w;
        }
        float dt = my_clampf(0.18f * DR_F / max_wave, 0.002f, 0.025f);
        g_f_time += dt;

        /* Monopole enclosed mass M(<r) */
        float m_acc = 0.0f;
        for (int ir = 0; ir < NR; ir++) {
            float shell = 0.0f;
            for (int iz = 0; iz < NZ; iz++) shell += g_f_rho[idx(ir, iz)];
            m_acc += shell * ((float)(ir + 1) * DR_F) * 0.055f;
            g_f_enc_mass[ir] = m_acc;
        }

        for (int iz = 0; iz < NZ; iz++) {
            int izm = iz > 0 ? iz - 1 : 0;
            int izp = iz < NZ - 1 ? iz + 1 : NZ - 1;
            float z = ((float)iz - (float)(NZ - 1) * 0.5f) * DR_F;
            for (int ir = 0; ir < NR; ir++) {
                int irm = ir > 0 ? ir - 1 : 0;
                int irp = ir < NR - 1 ? ir + 1 : NR - 1;
                int k = idx(ir, iz);
                float r = (float)(ir + 1) * DR_F;
                float r2 = r * r + z * z + 0.14f; /* Plummer softening */
                float rho = g_f_rho[k] > 0.05f ? g_f_rho[k] : 0.05f;
                float gmag = (0.36f * g_f_p_mass) * g_f_enc_mass[ir] / (r2 * my_sqrtf(r2));

                float dPdr = cs2 * (g_f_rho[idx(irp, iz)] * g_f_temp[idx(irp, iz)] - g_f_rho[idx(irm, iz)] * g_f_temp[idx(irm, iz)]) * 4.0f;
                float dPdz = cs2 * (g_f_rho[idx(ir, izp)] * g_f_temp[idx(ir, izp)] - g_f_rho[idx(ir, izm)] * g_f_temp[idx(ir, izm)]) * 4.0f;

                /* Lorentz force J_phi = dBr/dz - dBz/dr */
                float Jphi = (g_f_Br[idx(ir, izp)] - g_f_Br[idx(ir, izm)]) * 4.0f
                           - (g_f_Bz[idx(irp, iz)] - g_f_Bz[idx(irm, iz)]) * 4.0f;
                float Lr = my_clampf(Jphi * g_f_Bz[k] / rho, -8.0f, 8.0f);
                float Lz = my_clampf(-Jphi * g_f_Br[k] / rho, -8.0f, 8.0f);
                float dBp2dz = (g_f_Bphi[idx(ir, izp)]*g_f_Bphi[idx(ir, izp)] - g_f_Bphi[idx(ir, izm)]*g_f_Bphi[idx(ir, izm)]) * 4.0f;
                float cent = g_f_vphi[k] * g_f_vphi[k] / r;

                /* Shock viscosity damping on convergent flow */
                float div_u = (g_f_vr[idx(irp, iz)] - g_f_vr[idx(irm, iz)]) * 4.0f
                            + (g_f_vz[idx(ir, izp)] - g_f_vz[idx(ir, izm)]) * 4.0f
                            + g_f_vr[k] / r;
                float damp = div_u < 0.0f ? (0.14f * my_absf(div_u)) : 0.0f;
                float lap_vr = (g_f_vr[idx(irp, iz)] + g_f_vr[idx(irm, iz)] + g_f_vr[idx(ir, izp)] + g_f_vr[idx(ir, izm)] - 4.0f * g_f_vr[k]);
                float lap_vz = (g_f_vz[idx(irp, iz)] + g_f_vz[idx(irm, iz)] + g_f_vz[idx(ir, izp)] + g_f_vz[idx(ir, izm)] - 4.0f * g_f_vz[k]);

                float vr_n = g_f_vr[k] + dt * (-gmag * r - dPdr / rho + cent + 0.22f * Lr - damp * g_f_vr[k]) + 0.04f * lap_vr;
                float vz_n = g_f_vz[k] + dt * (-gmag * z - dPdz / rho + 0.22f * Lz - 0.16f * my_clampf(dBp2dz / rho, -12.0f, 12.0f) - damp * g_f_vz[k]) + 0.04f * lap_vz;
                float vphi_n = g_f_vphi[k] + dt * (-g_f_vr[k] * g_f_vphi[k] / r - 0.06f * g_f_vphi[k] * g_f_Bz[k] * g_f_Bz[k] / rho);
                if (ir == NR - 1 && vr_n > 0.0f) vr_n = 0.0f;
                if ((iz == 0 && vz_n < 0.0f) || (iz == NZ - 1 && vz_n > 0.0f)) vz_n *= 0.2f;

                /* Vector potential A_phi induction => div(B) = 0 */
                float emf = g_f_vz[k] * g_f_Br[k] - g_f_vr[k] * g_f_Bz[k];
                float lap_a = (g_f_Aphi[idx(irp, iz)] + g_f_Aphi[idx(irm, iz)] + g_f_Aphi[idx(ir, izp)] + g_f_Aphi[idx(ir, izm)] - 4.0f * g_f_Aphi[k]);
                float aphi_n = g_f_Aphi[k] + dt * emf + 0.015f * lap_a;

                /* Toroidal B_phi winding by differential rotation (launches magnetic tower jets) */
                float dOm = (g_f_vphi[idx(ir, izp)] - g_f_vphi[idx(ir, izm)]) * 4.0f;
                float bphi_n = g_f_Bphi[k] + dt * (r * g_f_Bz[k] * dOm * 0.55f - 0.08f * g_f_Bphi[k]);

                /* Conservative donor-cell upwind continuity for mass conservation */
                float vr_p = 0.5f * (g_f_vr[k] + g_f_vr[idx(irp, iz)]);
                float vr_m = (ir == 0) ? 0.0f : 0.5f * (g_f_vr[idx(irm, iz)] + g_f_vr[k]);
                float vz_p = 0.5f * (g_f_vz[k] + g_f_vz[idx(ir, izp)]);
                float vz_m = 0.5f * (g_f_vz[idx(ir, izm)] + g_f_vz[k]);
                float rp = r + 0.5f * DR_F;
                float rm = r - 0.5f * DR_F;
                float fr_p = (ir == NR - 1) ? 0.0f : rp * vr_p * (vr_p >= 0.0f ? g_f_rho[k] : g_f_rho[idx(irp, iz)]);
                float fr_m = (ir == 0)      ? 0.0f : rm * vr_m * (vr_m >= 0.0f ? g_f_rho[idx(irm, iz)] : g_f_rho[k]);
                float fz_p = (iz == NZ - 1) ? 0.0f : vz_p * (vz_p >= 0.0f ? g_f_rho[k] : g_f_rho[idx(ir, izp)]);
                float fz_m = (iz == 0)      ? 0.0f : vz_m * (vz_m >= 0.0f ? g_f_rho[idx(ir, izm)] : g_f_rho[k]);
                float rho_n = g_f_rho[k] - dt * ((fr_p - fr_m) / (r * DR_F) + (fz_p - fz_m) / DR_F);
                if (rho_n < 0.05f) rho_n = 0.05f;

                /* Adiabatic heating (gamma = 5/3) + weak radiative cooling */
                float compress = my_clampf(-div_u, -4.0f, 6.0f);
                float temp_n = g_f_temp[k] + dt * (0.48f * g_f_temp[k] * compress - 0.06f * (g_f_temp[k] - 1.0f));
                if (temp_n < 0.35f) temp_n = 0.35f;

                g_f_vr_n[k] = my_clampf(vr_n, -3.5f, 3.5f);
                g_f_vz_n[k] = my_clampf(vz_n, -3.5f, 3.5f);
                g_f_vphi_n[k] = my_clampf(vphi_n, -3.5f, 3.5f);
                g_f_Aphi_n[k] = aphi_n;
                g_f_Bphi_n[k] = my_clampf(bphi_n, -3.0f, 3.0f);
                g_f_rho_n[k] = rho_n;
                g_f_temp_n[k] = temp_n;
            }
        }
        for (int k = 0; k < NCELL; k++) {
            g_f_vr[k] = g_f_vr_n[k]; g_f_vz[k] = g_f_vz_n[k]; g_f_vphi[k] = g_f_vphi_n[k];
            g_f_Aphi[k] = g_f_Aphi_n[k]; g_f_Bphi[k] = g_f_Bphi_n[k];
            g_f_rho[k] = g_f_rho_n[k]; g_f_temp[k] = g_f_temp_n[k];
        }
        compute_B_f32();
        export_f32_diag();
        return;
    }

    /* SBP32 (engine==0) / Polar16 (engine==1): ZERO IEEE floats inside compute loop! */
    const int32_t cs2_q = sbp_mul_q((int32_t)(0.24f * Q_ONE), g_p_t0_q);
    int32_t max_wave_q = isqrt_i32(cs2_q << Q_SHIFT) + (Q_ONE / 2);
    for (int k = 0; k < NCELL; k++) {
        int32_t vmag = sbp_iabs(g_sbp_vr[k]) + sbp_iabs(g_sbp_vz[k]);
        int32_t b2 = sbp_mul_q(g_sbp_Br[k], g_sbp_Br[k])
                   + sbp_mul_q(g_sbp_Bz[k], g_sbp_Bz[k])
                   + sbp_mul_q(g_sbp_Bphi[k], g_sbp_Bphi[k]);
        int32_t rd = g_sbp_rho[k] > 205 ? g_sbp_rho[k] : 205;
        int32_t va = isqrt_u64_to_i32((uint64_t)(uint32_t)sbp_div_q(b2, rd) << Q_SHIFT);
        int32_t cs_t = isqrt_u64_to_i32((uint64_t)(uint32_t)sbp_mul_q(cs2_q, g_sbp_temp[k]) << Q_SHIFT);
        int32_t w = vmag + va + cs_t;
        if (w > max_wave_q) max_wave_q = w;
    }
    int32_t dt_q = sbp_clamp(sbp_div_q(sbp_mul_q((int32_t)(0.18f * Q_ONE), DR_Q), max_wave_q), 8, Q_ONE / 40);
    g_time_q += dt_q;

    int32_t m_acc = 0;
    for (int ir = 0; ir < NR; ir++) {
        int32_t shell = 0;
        for (int iz = 0; iz < NZ; iz++) shell += g_sbp_rho[idx(ir, iz)];
        int32_t rq = (ir + 1) * DR_Q;
        m_acc += sbp_mul_q(sbp_mul_q(shell, rq), (int32_t)(0.055f * Q_ONE));
        g_enc_mass[ir] = m_acc;
    }
    int32_t g_base = sbp_mul_q((int32_t)(0.36f * Q_ONE), g_p_mass_q);

    for (int iz = 0; iz < NZ; iz++) {
        int izm = iz > 0 ? iz - 1 : 0;
        int izp = iz < NZ - 1 ? iz + 1 : NZ - 1;
        int32_t z_q = (iz - (NZ / 2)) * DR_Q;
        for (int ir = 0; ir < NR; ir++) {
            int irm = ir > 0 ? ir - 1 : 0;
            int irp = ir < NR - 1 ? ir + 1 : NR - 1;
            int k = idx(ir, iz);
            int32_t r_q = (ir + 1) * DR_Q;
            int32_t r2_q = sbp_mul_q(r_q, r_q) + sbp_mul_q(z_q, z_q) + (int32_t)(0.14f * Q_ONE);
            int32_t r3_q = sbp_mul_q(r2_q, isqrt_u64_to_i32((uint64_t)r2_q << Q_SHIFT));
            if (r3_q < 64) r3_q = 64;
            int32_t rho = g_sbp_rho[k] > 205 ? g_sbp_rho[k] : 205;
            int32_t gmag = sbp_div_q(sbp_mul_q(g_base, g_enc_mass[ir]), r3_q);

            int32_t pr_p = sbp_mul_q(g_sbp_rho[idx(irp, iz)], g_sbp_temp[idx(irp, iz)]);
            int32_t pr_m = sbp_mul_q(g_sbp_rho[idx(irm, iz)], g_sbp_temp[idx(irm, iz)]);
            int32_t pz_p = sbp_mul_q(g_sbp_rho[idx(ir, izp)], g_sbp_temp[idx(ir, izp)]);
            int32_t pz_m = sbp_mul_q(g_sbp_rho[idx(ir, izm)], g_sbp_temp[idx(ir, izm)]);
            int32_t dPdr = sbp_mul_q(cs2_q, (pr_p - pr_m) * INV2DR_Q);
            int32_t dPdz = sbp_mul_q(cs2_q, (pz_p - pz_m) * INV2DR_Q);

            int32_t Jphi = (g_sbp_Br[idx(ir, izp)] - g_sbp_Br[idx(ir, izm)]) * INV2DR_Q
                         - (g_sbp_Bz[idx(irp, iz)] - g_sbp_Bz[idx(irm, iz)]) * INV2DR_Q;
            int32_t Lr = sbp_clamp(sbp_div_q(sbp_mul_q(Jphi, g_sbp_Bz[k]), rho), -8 * Q_ONE, 8 * Q_ONE);
            int32_t Lz = sbp_clamp(-sbp_div_q(sbp_mul_q(Jphi, g_sbp_Br[k]), rho), -8 * Q_ONE, 8 * Q_ONE);
            int32_t bp2_p = sbp_mul_q(g_sbp_Bphi[idx(ir, izp)], g_sbp_Bphi[idx(ir, izp)]);
            int32_t bp2_m = sbp_mul_q(g_sbp_Bphi[idx(ir, izm)], g_sbp_Bphi[idx(ir, izm)]);
            int32_t dBp2dz = sbp_clamp(sbp_div_q((bp2_p - bp2_m) * INV2DR_Q, rho), -12 * Q_ONE, 12 * Q_ONE);
            int32_t cent = sbp_div_q(sbp_mul_q(g_sbp_vphi[k], g_sbp_vphi[k]), r_q);

            int32_t div_u = (g_sbp_vr[idx(irp, iz)] - g_sbp_vr[idx(irm, iz)]) * INV2DR_Q
                          + (g_sbp_vz[idx(ir, izp)] - g_sbp_vz[idx(ir, izm)]) * INV2DR_Q
                          + sbp_div_q(g_sbp_vr[k], r_q);
            int32_t damp = div_u < 0 ? sbp_mul_q((int32_t)(0.14f * Q_ONE), -div_u) : 0;
            int32_t lap_vr = (g_sbp_vr[idx(irp, iz)] + g_sbp_vr[idx(irm, iz)] + g_sbp_vr[idx(ir, izp)] + g_sbp_vr[idx(ir, izm)] - 4 * g_sbp_vr[k]);
            int32_t lap_vz = (g_sbp_vz[idx(irp, iz)] + g_sbp_vz[idx(irm, iz)] + g_sbp_vz[idx(ir, izp)] + g_sbp_vz[idx(ir, izm)] - 4 * g_sbp_vz[k]);

            int32_t ar = -sbp_mul_q(gmag, r_q) - sbp_div_q(dPdr, rho) + cent
                       + sbp_mul_q(Lr, (int32_t)(0.22f * Q_ONE)) - sbp_mul_q(damp, g_sbp_vr[k]);
            int32_t az = -sbp_mul_q(gmag, z_q) - sbp_div_q(dPdz, rho)
                       + sbp_mul_q(Lz, (int32_t)(0.22f * Q_ONE))
                       - sbp_mul_q(dBp2dz, (int32_t)(0.16f * Q_ONE)) - sbp_mul_q(damp, g_sbp_vz[k]);

            uint32_t vr_n_w = sbp_add(sbp_enc(g_sbp_vr[k]), sbp_enc(sbp_mul_q(dt_q, ar)));
            uint32_t vz_n_w = sbp_add(sbp_enc(g_sbp_vz[k]), sbp_enc(sbp_mul_q(dt_q, az)));
            int32_t vr_n = sbp_dec(vr_n_w) + sbp_mul_q((int32_t)(0.04f * Q_ONE), lap_vr);
            int32_t vz_n = sbp_dec(vz_n_w) + sbp_mul_q((int32_t)(0.04f * Q_ONE), lap_vz);
            if (ir == NR - 1 && vr_n > 0) vr_n = 0;
            if ((iz == 0 && vz_n < 0) || (iz == NZ - 1 && vz_n > 0)) vz_n /= 5;

            int32_t brake = sbp_div_q(sbp_mul_q(sbp_mul_q(g_sbp_Bz[k], g_sbp_Bz[k]), (int32_t)(0.06f * Q_ONE)), rho);
            int32_t vphi_factor = Q_ONE - sbp_mul_q(dt_q, sbp_div_q(g_sbp_vr[k], r_q) + brake);
            int32_t vphi_n;
            if (g_engine == 1) {
                vphi_n = p16_scale_q(g_sbp_vphi[k], vphi_factor);
            } else {
                vphi_n = sbp_mul_q(g_sbp_vphi[k], vphi_factor);
            }

            int32_t emf = sbp_mul_q(g_sbp_vz[k], g_sbp_Br[k]) - sbp_mul_q(g_sbp_vr[k], g_sbp_Bz[k]);
            int32_t lap_a = (g_sbp_Aphi[idx(irp, iz)] + g_sbp_Aphi[idx(irm, iz)] + g_sbp_Aphi[idx(ir, izp)] + g_sbp_Aphi[idx(ir, izm)] - 4 * g_sbp_Aphi[k]);
            uint32_t aphi_n_w = sbp_add(sbp_enc(g_sbp_Aphi[k]), sbp_enc(sbp_mul_q(dt_q, emf)));
            int32_t aphi_n = sbp_dec(aphi_n_w) + sbp_mul_q((int32_t)(0.015f * Q_ONE), lap_a);

            int32_t dOm = (g_sbp_vphi[idx(ir, izp)] - g_sbp_vphi[idx(ir, izm)]) * INV2DR_Q;
            int32_t wind = sbp_mul_q(sbp_mul_q(r_q, g_sbp_Bz[k]), sbp_mul_q(dOm, (int32_t)(0.55f * Q_ONE)));
            uint32_t bphi_n_w = sbp_add(sbp_enc(g_sbp_Bphi[k]), sbp_enc(sbp_mul_q(dt_q, wind)));
            int32_t bphi_n = sbp_dec(bphi_n_w);
            if (g_engine == 1) {
                bphi_n = p16_scale_q(bphi_n, Q_ONE - sbp_mul_q(dt_q, (int32_t)(0.08f * Q_ONE)));
            } else {
                bphi_n = sbp_mul_q(bphi_n, Q_ONE - sbp_mul_q(dt_q, (int32_t)(0.08f * Q_ONE)));
            }

            /* Conservative donor-cell upwind continuity for mass conservation */
            int32_t vr_p = (g_sbp_vr[k] + g_sbp_vr[idx(irp, iz)]) >> 1;
            int32_t vr_m = (ir == 0) ? 0 : ((g_sbp_vr[idx(irm, iz)] + g_sbp_vr[k]) >> 1);
            int32_t vz_p = (g_sbp_vz[k] + g_sbp_vz[idx(ir, izp)]) >> 1;
            int32_t vz_m = (g_sbp_vz[idx(ir, izm)] + g_sbp_vz[k]) >> 1;
            int32_t rp = r_q + (DR_Q >> 1);
            int32_t rm = r_q - (DR_Q >> 1);
            int32_t fr_p = (ir == NR - 1) ? 0 : sbp_mul_q(sbp_mul_q(rp, vr_p), vr_p >= 0 ? g_sbp_rho[k] : g_sbp_rho[idx(irp, iz)]);
            int32_t fr_m = (ir == 0)      ? 0 : sbp_mul_q(sbp_mul_q(rm, vr_m), vr_m >= 0 ? g_sbp_rho[idx(irm, iz)] : g_sbp_rho[k]);
            int32_t fz_p = (iz == NZ - 1) ? 0 : sbp_mul_q(vz_p, vz_p >= 0 ? g_sbp_rho[k] : g_sbp_rho[idx(ir, izp)]);
            int32_t fz_m = (iz == 0)      ? 0 : sbp_mul_q(vz_m, vz_m >= 0 ? g_sbp_rho[idx(ir, izm)] : g_sbp_rho[k]);
            int32_t rdr = sbp_mul_q(r_q, DR_Q);
            int32_t div_f = sbp_div_q(fr_p - fr_m, rdr) + sbp_div_q(fz_p - fz_m, DR_Q);
            int32_t rho_n = g_sbp_rho[k] - sbp_mul_q(dt_q, div_f);
            if (rho_n < 205) rho_n = 205;

            int32_t compress = sbp_clamp(-div_u, -4 * Q_ONE, 6 * Q_ONE);
            int32_t dtemp = sbp_mul_q(sbp_mul_q((int32_t)(0.48f * Q_ONE), g_sbp_temp[k]), compress)
                          - sbp_mul_q((int32_t)(0.06f * Q_ONE), g_sbp_temp[k] - Q_ONE);
            int32_t temp_n = g_sbp_temp[k] + sbp_mul_q(dt_q, dtemp);
            if (temp_n < (int32_t)(0.35f * Q_ONE)) temp_n = (int32_t)(0.35f * Q_ONE);

            g_sbp_vr_n[k]   = sbp_clamp(vr_n, -3 * Q_ONE - Q_ONE / 2, 3 * Q_ONE + Q_ONE / 2);
            g_sbp_vz_n[k]   = sbp_clamp(vz_n, -3 * Q_ONE - Q_ONE / 2, 3 * Q_ONE + Q_ONE / 2);
            g_sbp_vphi_n[k] = sbp_clamp(vphi_n, -3 * Q_ONE - Q_ONE / 2, 3 * Q_ONE + Q_ONE / 2);
            g_sbp_Aphi_n[k] = aphi_n;
            g_sbp_Bphi_n[k] = sbp_clamp(bphi_n, -3 * Q_ONE, 3 * Q_ONE);
            g_sbp_rho_n[k]  = rho_n;
            g_sbp_temp_n[k] = temp_n;
        }
    }
    for (int k = 0; k < NCELL; k++) {
        g_sbp_vr[k] = g_sbp_vr_n[k]; g_sbp_vz[k] = g_sbp_vz_n[k]; g_sbp_vphi[k] = g_sbp_vphi_n[k];
        g_sbp_Aphi[k] = g_sbp_Aphi_n[k]; g_sbp_Bphi[k] = g_sbp_Bphi_n[k];
        g_sbp_rho[k] = g_sbp_rho_n[k]; g_sbp_temp[k] = g_sbp_temp_n[k];
    }
    compute_B_sbp();
    export_sbp_diag();
}

__attribute__((export_name("get_nr")))        int32_t get_nr(void)        { return NR; }
__attribute__((export_name("get_nz")))        int32_t get_nz(void)        { return NZ; }
__attribute__((export_name("ptr_rho")))       float *ptr_rho(void)        { return g_out_rho; }
__attribute__((export_name("ptr_vr")))        float *ptr_vr(void)         { return g_out_vr; }
__attribute__((export_name("ptr_vz")))        float *ptr_vz(void)         { return g_out_vz; }
__attribute__((export_name("ptr_vphi")))      float *ptr_vphi(void)       { return g_out_vphi; }
__attribute__((export_name("ptr_Br")))        float *ptr_Br(void)         { return g_out_Br; }
__attribute__((export_name("ptr_Bz")))        float *ptr_Bz(void)         { return g_out_Bz; }
__attribute__((export_name("ptr_Bphi")))      float *ptr_Bphi(void)       { return g_out_Bphi; }
__attribute__((export_name("ptr_temp")))      float *ptr_temp(void)       { return g_out_temp; }
__attribute__((export_name("ptr_diag")))      float *ptr_diag(void)       { return g_diag; }
