/*
 * Pure-Integer Piezo Actuator Control WASM module (ZERO float/double/libm).
 *
 * Links strictly against unmodified sdk/c/sbp.c:
 *   - sbp_log_offset_add / sbp_log_offset_sub (P00F offset line ops + auto-rebase)
 *   - sbp_polar_pack / sbp_polar_unpack / sbp_polar_mul (packed 8:8 polar ring ops)
 *   - sbp_classify / sbp_make_format / sbp_convert_offset_format
 *
 * Physical model (all integer Q12-style ticks, 1024 = 1.0 nm or 1.0 V scaled):
 *   - Maxwell-slip hysteresis operator (PZ_SLIP = 6 parallel play/backlash elements)
 *   - 2nd-order underdamped resonant piezo stack (position x, velocity v)
 *   - 3 controller modes:
 *       0 = Open Loop (no feedback: raw hysteresis lag + ringing)
 *       1 = SBP Closed-Loop PID + Anti-Hysteresis Feedforward
 *       2 = SBP Polar16 Phase-Lock (wrap-free S^1 resonant phase tracking)
 *   - 4 waveform presets:
 *       0 = Step Jump (0 -> +600 nm)
 *       1 = Sine Trace (classic bow-tie hysteresis loop)
 *       2 = Staircase (AFM nano-steps: 0..600..0 nm)
 *       3 = Resonant Sweep (near-natural-frequency drive)
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "../c/sbp.h"

#ifdef __wasm__
#define PZ_EXPORT(name) __attribute__((export_name(name)))
#else
#define PZ_EXPORT(name)
#endif

#define PZ_HIST      240
#define PZ_SLIP      6
#define PZ_V_MAX     1000   /* +/- 100.0 V in 0.1 V ticks */
#define PZ_X_MAX     950    /* +/- 950 nm physical travel */
#define PZ_SCALE     1024LL /* internal sub-nm ticks per nm */

static sbp_format_t g_fmt;
static int32_t g_eng      = 0; /* 0 = SBP16 (4:12), 1 = Polar16 (8:8) */
static int32_t g_ctrl     = 1; /* 0 = Open, 1 = SBP PID+FF, 2 = Polar Phase-Lock */
static int32_t g_preset   = 0; /* 0 = Step, 1 = Sine, 2 = Stair, 3 = Resonant */
static int32_t g_hyst_p   = 350; /* hysteresis strength 0..600 (0.00..0.60) */
static int32_t g_damp_p   = 180; /* damping 50..800 (0.05..0.80) */
static int32_t g_gain_p   = 1000; /* controller gain 200..2000 (0.20..2.00) */

/* Native SBP word state */
static uint64_t g_x_w;     /* tip displacement in SBP offset word */
static uint64_t g_v_w;     /* tip velocity in SBP offset word */
static uint64_t g_int_w;   /* PID integrator in SBP offset word */
static uint64_t g_prev_e_w;/* previous error in SBP offset word */
static uint64_t g_u_w;     /* applied drive voltage in SBP offset word */
static uint64_t g_polar_w; /* packed Polar(8:8) resonator phase/amp word */

/* Maxwell-slip play elements (integer sub-ticks) */
static int32_t g_slip[PZ_SLIP];
static const int32_t g_slip_half[PZ_SLIP] = { 18, 42, 76, 120, 175, 240 };

/* Counters & ring buffers */
static int32_t g_step_cnt = 0;
static int32_t g_head     = 0;
static int32_t g_ops      = 0;
static int32_t g_rebases  = 0;
static int32_t g_sat_cnt  = 0;
static int32_t g_peak_x   = 0;
static int32_t g_phase_u16 = 0; /* wrap-free S^1 angle 0..65535 */
static int32_t g_err_last = 0;
static int32_t g_hyst_lag = 0;
static int32_t g_tgt_last = 0;
static int32_t g_x_last   = 0;
static int32_t g_u_last   = 0;

/* Direct integer canvas buffers */
static int32_t g_hist_t[PZ_HIST]; /* target (nm) */
static int32_t g_hist_x[PZ_HIST]; /* actual tip x (nm) */
static int32_t g_hist_u[PZ_HIST]; /* control voltage (0.1 V) */
static int32_t g_diag[10];
/* diag:
 * [0]=step, [1]=x_nm, [2]=tgt_nm, [3]=err_nm, [4]=u_dV,
 * [5]=hyst_lag_nm, [6]=phase_deg, [7]=peak_nm, [8]=rebases, [9]=ops
 */

/* Pure-integer sine approximation (Bhaskara-style integer curve on 0..65535 -> -1024..1024) */
static inline int32_t isin_u16(uint16_t a) {
    int32_t neg = 0;
    uint32_t u = (uint32_t)a;
    if (u >= 32768u) { u -= 32768u; neg = 1; }
    /* Bhaskara I: sin(x) ~= 16*t*(1-t) / (5 - 4*t*(1-t)) for t in [0, 1] */
    int64_t t = (int64_t)u;            /* 0..32768 */
    int64_t q = t * (32768LL - t);     /* max 2^28 */
    int64_t qn = q >> 16;              /* 0..4096 (1.0 at peak) */
    int64_t num = 16LL * qn * 1024LL;
    int64_t den = 5LL * 4096LL - 4LL * qn;
    int32_t s = (int32_t)(num / (den > 0 ? den : 1));
    if (s > 1024) s = 1024;
    return neg ? -s : s;
}

static inline int32_t icos_u16(uint16_t a) {
    return isin_u16((uint16_t)(a + 16384u));
}

/* Encode/decode signed integer displacement relative to P00F sign mirror */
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

static inline uint64_t pz_sbp_add(uint64_t a, uint64_t b) {
    g_ops++;
    sbp_op_result_t r = sbp_log_offset_add(&g_fmt, a, b);
    if (r.rebased) {
        g_rebases++;
        return sbp_convert_offset_format(&r.fmt, &g_fmt, r.word);
    }
    return r.word;
}

static inline uint64_t pz_sbp_sub(uint64_t a, uint64_t b) {
    g_ops++;
    sbp_op_result_t r = sbp_log_offset_sub(&g_fmt, a, b);
    if (r.rebased) {
        g_rebases++;
        return sbp_convert_offset_format(&r.fmt, &g_fmt, r.word);
    }
    return r.word;
}

static inline int32_t clamp_i32(int32_t v, int32_t lo, int32_t hi) {
    return (v < lo) ? lo : (v > hi) ? hi : v;
}

/* Compute reference target position in nm for the active preset */
static int32_t pz_target_nm(int32_t step) {
    switch (g_preset) {
    case 0: /* Step jump 0 -> +600 nm, then back to 0 */
        if (step < 12) return 0;
        if ((step % 180) < 120) return 600;
        return 0;
    case 1: { /* Sine trace (-550..+550 nm) for hysteresis bow-tie */
        uint16_t ang = (uint16_t)((step * 780) & 0xFFFF);
        return (isin_u16(ang) * 550) / 1024;
    }
    case 2: { /* AFM staircase 0 -> 200 -> 400 -> 600 -> 400 -> 200 -> 0 */
        static const int32_t levels[8] = { 0, 200, 400, 600, 600, 400, 200, 0 };
        int32_t idx = (step / 30) & 7;
        return levels[idx];
    }
    default: { /* Resonant high-speed sweep */
        uint16_t ang = (uint16_t)((step * 4200) & 0xFFFF);
        return (isin_u16(ang) * 480) / 1024;
    }
    }
}

/* Update Maxwell-slip hysteresis operator given applied voltage u (-1000..1000) */
static int32_t pz_hyst_update(int32_t u) {
    int64_t sum = 0;
    for (int i = 0; i < PZ_SLIP; ++i) {
        int32_t w = g_slip_half[i];
        int32_t diff = u - g_slip[i];
        if (diff > w)       g_slip[i] = u - w;
        else if (diff < -w) g_slip[i] = u + w;
        sum += g_slip[i];
    }
    /* Hysteresis lag force proportional to average slip element */
    int32_t avg = (int32_t)(sum / PZ_SLIP);
    return (avg * g_hyst_p) / 1000;
}

static void pz_update_diag(void) {
    g_diag[0] = g_step_cnt;
    g_diag[1] = g_x_last;
    g_diag[2] = g_tgt_last;
    g_diag[3] = g_err_last;
    g_diag[4] = g_u_last;
    g_diag[5] = g_hyst_lag;
    g_diag[6] = (g_phase_u16 * 360) / 65536;
    g_diag[7] = g_peak_x;
    g_diag[8] = g_rebases;
    g_diag[9] = g_ops;
}

PZ_EXPORT("pz_init") void pz_init(int32_t eng, int32_t ctrl, int32_t preset) {
    g_eng    = (eng == 1) ? 1 : 0;
    g_ctrl   = clamp_i32(ctrl, 0, 2);
    g_preset = clamp_i32(preset, 0, 3);
    g_fmt    = sbp_make_format(SBP_16, SBP_BASE_E);

    g_x_w      = enc_d(0);
    g_v_w      = enc_d(0);
    g_int_w    = enc_d(0);
    g_prev_e_w = enc_d(0);
    g_u_w      = enc_d(0);
    g_polar_w  = sbp_polar_pack(8, 8, 192u, 0u); /* unit radius on Polar(8:8) */

    for (int i = 0; i < PZ_SLIP; ++i) g_slip[i] = 0;
    for (int i = 0; i < PZ_HIST; ++i) {
        g_hist_t[i] = 0;
        g_hist_x[i] = 0;
        g_hist_u[i] = 0;
    }

    g_step_cnt  = 0;
    g_head      = 0;
    g_ops       = 0;
    g_rebases   = 0;
    g_sat_cnt   = 0;
    g_peak_x    = 0;
    g_phase_u16 = 0;
    g_err_last  = 0;
    g_hyst_lag  = 0;
    g_tgt_last  = 0;
    g_x_last    = 0;
    g_u_last    = 0;
    pz_update_diag();
}

PZ_EXPORT("pz_set_params") void pz_set_params(int32_t ctrl, int32_t preset,
                                              int32_t hyst_p, int32_t damp_p,
                                              int32_t gain_p) {
    g_ctrl   = clamp_i32(ctrl, 0, 2);
    g_preset = clamp_i32(preset, 0, 3);
    g_hyst_p = clamp_i32(hyst_p, 0, 600);
    g_damp_p = clamp_i32(damp_p, 50, 800);
    g_gain_p = clamp_i32(gain_p, 200, 2000);
}

PZ_EXPORT("pz_step") void pz_step(int32_t nsteps) {
    if (nsteps < 1) nsteps = 1;
    if (nsteps > 20) nsteps = 20;

    for (int s = 0; s < nsteps; ++s) {
        int32_t tgt_nm = pz_target_nm(g_step_cnt);
        int32_t x_nm   = (int32_t)dec_d(g_x_w);
        int32_t v_nm   = (int32_t)dec_d(g_v_w);

        /* Error in SBP offset domain (exact P00F subtraction, no float) */
        uint64_t tgt_w = enc_d((int64_t)tgt_nm);
        uint64_t err_w = pz_sbp_sub(tgt_w, g_x_w);
        int32_t err_nm = (int32_t)dec_d(err_w);

        /* Derivative in SBP offset domain */
        uint64_t derr_w = pz_sbp_sub(err_w, g_prev_e_w);
        int32_t derr_nm = (int32_t)dec_d(derr_w);
        g_prev_e_w = err_w;

        /* Hysteresis state estimate from previous drive voltage */
        int32_t u_prev = (int32_t)dec_d(g_u_w);
        int32_t h_lag  = pz_hyst_update(u_prev);

        /* Wrap-free Polar16 phase advance on S^1 (zero branch cut) */
        uint8_t dtheta8 = (g_preset == 3) ? 16u : 4u;
        uint8_t amp8 = (uint8_t)clamp_i32(192 + (x_nm / 18), 130, 252);
        uint64_t rot_w = sbp_polar_pack(8, 8, amp8, dtheta8);
        g_polar_w = sbp_polar_mul(8, 8, g_polar_w, rot_w);
        g_ops++;
        sbp_polar_t pu = sbp_polar_unpack(8, 8, g_polar_w);
        g_phase_u16 = (g_eng == 1)
            ? (int32_t)((pu.theta & 0xFFu) << 8)
            : (int32_t)((g_phase_u16 + (dtheta8 << 8)) & 0xFFFF);

        /* Compute control voltage u (-PZ_V_MAX..+PZ_V_MAX in 0.1 V ticks) */
        int32_t u_cmd = 0;
        if (g_ctrl == 0) {
            /* Open Loop: raw voltage proportional to target (no feedback) */
            u_cmd = tgt_nm;
            g_int_w = enc_d(0);
        } else if (g_ctrl == 1) {
            /* SBP Closed-Loop PID + Anti-Hysteresis Feedforward */
            int32_t i_cur = (int32_t)dec_d(g_int_w);
            int32_t i_next = clamp_i32(i_cur + (err_nm / 4), -800, 800);
            uint64_t i_step_w = enc_d((int64_t)(i_next - i_cur));
            g_int_w = pz_sbp_add(g_int_w, i_step_w);

            int32_t p_term = (err_nm * g_gain_p) / 900;
            int32_t i_term = ((int32_t)dec_d(g_int_w) * g_gain_p) / 1400;
            int32_t d_term = (derr_nm * g_gain_p) / 650;
            /* Anti-hysteresis feedforward cancels Maxwell-slip lag */
            int32_t ff     = tgt_nm + (h_lag * 9) / 10;
            u_cmd = ff + p_term + i_term + d_term;
        } else {
            /* SBP Polar Phase-Lock: active lead/resonant damping + phase feed */
            int32_t lead = (icos_u16((uint16_t)g_phase_u16) * (err_nm / 8)) / 1024;
            int32_t damp_fb = -(v_nm * 9) / 10;
            int32_t p_term = (err_nm * g_gain_p) / 800;
            int32_t ff = tgt_nm + h_lag;
            u_cmd = ff + p_term + damp_fb + lead;
        }

        if (u_cmd > PZ_V_MAX)  { u_cmd = PZ_V_MAX;  g_sat_cnt++; }
        if (u_cmd < -PZ_V_MAX) { u_cmd = -PZ_V_MAX; g_sat_cnt++; }
        g_u_w = enc_d((int64_t)u_cmd);

        /* 2nd-order underdamped piezo dynamics (integer Verlet-like update):
         *   effective drive = u_cmd - h_lag
         *   acc = k*(eff - x) - c*v
         */
        int32_t eff = u_cmd - h_lag;
        int32_t acc = ((eff - x_nm) * 185) / 1000 - (v_nm * g_damp_p) / 1000;
        int32_t v_next = clamp_i32(v_nm + acc, -400, 400);
        int32_t x_next = clamp_i32(x_nm + v_next, -PZ_X_MAX, PZ_X_MAX);

        /* Accumulate state update through SBP offset words */
        uint64_t dx_w = enc_d((int64_t)(x_next - x_nm));
        uint64_t dv_w = enc_d((int64_t)(v_next - v_nm));
        g_x_w = pz_sbp_add(g_x_w, dx_w);
        g_v_w = pz_sbp_add(g_v_w, dv_w);

        g_tgt_last = tgt_nm;
        g_x_last   = (int32_t)dec_d(g_x_w);
        g_u_last   = u_cmd;
        g_err_last = tgt_nm - g_x_last;
        g_hyst_lag = h_lag;
        int32_t abs_x = g_x_last < 0 ? -g_x_last : g_x_last;
        if (abs_x > g_peak_x) g_peak_x = abs_x;

        g_hist_t[g_head] = tgt_nm;
        g_hist_x[g_head] = g_x_last;
        g_hist_u[g_head] = u_cmd;
        g_head = (g_head + 1) % PZ_HIST;
        g_step_cnt++;
    }
    pz_update_diag();
}

PZ_EXPORT("pz_hist_len") int32_t pz_hist_len(void) { return PZ_HIST; }
PZ_EXPORT("pz_hist_head") int32_t pz_hist_head(void) { return g_head; }
PZ_EXPORT("pz_hist_t_ptr") int32_t *pz_hist_t_ptr(void) { return g_hist_t; }
PZ_EXPORT("pz_hist_x_ptr") int32_t *pz_hist_x_ptr(void) { return g_hist_x; }
PZ_EXPORT("pz_hist_u_ptr") int32_t *pz_hist_u_ptr(void) { return g_hist_u; }
PZ_EXPORT("pz_diag_ptr") int32_t *pz_diag_ptr(void) { return g_diag; }

/* ========================================================================= */
/* 2. PHASE-LOCKED LOOP (PLL / AC GRID & CLOCK SYNC) — ZERO BRANCH CUT       */
/* ========================================================================= */
#define PLL_HIST 200

static int32_t g_pll_preset = 0; /* 0=PhaseStep, 1=FreqJump, 2=Noisy, 3=Sweep */
static int32_t g_pll_bw     = 220; /* loop bandwidth 50..600 */
static int32_t g_pll_damp   = 700; /* damping 200..1200 */
static int32_t g_pll_step_n = 0;
static int32_t g_pll_head   = 0;
static uint16_t g_pll_ref_th = 0;
static uint16_t g_pll_vco_th = 0;
static int32_t g_pll_freq_nom = 2600; /* nominal step in S^1 counts/tick */
static int32_t g_pll_ref_freq = 2600;
static int32_t g_pll_vco_int  = 0;    /* integrator frequency offset */
static uint64_t g_pll_ref_w = 0;
static uint64_t g_pll_vco_w = 0;
static int32_t g_pll_err_s16 = 0;
static int32_t g_pll_ops = 0;
static uint32_t g_pll_rng = 0x13579BDFu;
static int32_t g_pll_lock_cnt = 0;
static int32_t g_pll_hist_ref[PLL_HIST];
static int32_t g_pll_hist_vco[PLL_HIST];
static int32_t g_pll_hist_err[PLL_HIST];
static int32_t g_pll_diag[8];
/* [0]=step, [1]=ref_deg, [2]=vco_deg, [3]=err_deg, [4]=vco_freq, [5]=locked_pct, [6]=wraps, [7]=ops */
static int32_t g_pll_wraps = 0;

static inline int32_t pll_noise(void) {
    g_pll_rng = g_pll_rng * 1664525u + 1013904223u;
    return (int32_t)((g_pll_rng >> 19) & 0x1FFFu) - 4096; /* -4096..+4095 */
}

PZ_EXPORT("pll_init") void pll_init(int32_t preset) {
    g_pll_preset   = clamp_i32(preset, 0, 3);
    g_pll_step_n   = 0;
    g_pll_head     = 0;
    g_pll_ref_th   = 0;
    g_pll_vco_th   = 24576u; /* intentionally start ~135 deg out of phase! */
    g_pll_ref_freq = g_pll_freq_nom;
    g_pll_vco_int  = 0;
    g_pll_ref_w    = sbp_polar_pack(8, 8, 192u, 0u);
    g_pll_vco_w    = sbp_polar_pack(8, 8, 192u, 96u);
    g_pll_err_s16  = 0;
    g_pll_ops      = 0;
    g_pll_lock_cnt = 0;
    g_pll_wraps    = 0;
    for (int i = 0; i < PLL_HIST; ++i) {
        g_pll_hist_ref[i] = 0;
        g_pll_hist_vco[i] = 0;
        g_pll_hist_err[i] = 0;
    }
    g_pll_diag[0] = 0; g_pll_diag[1] = 0; g_pll_diag[2] = 135; g_pll_diag[3] = -135;
    g_pll_diag[4] = g_pll_freq_nom; g_pll_diag[5] = 0; g_pll_diag[6] = 0; g_pll_diag[7] = 0;
}

PZ_EXPORT("pll_set_params") void pll_set_params(int32_t preset, int32_t bw, int32_t damp) {
    g_pll_preset = clamp_i32(preset, 0, 3);
    g_pll_bw     = clamp_i32(bw, 50, 600);
    g_pll_damp   = clamp_i32(damp, 200, 1200);
}

PZ_EXPORT("pll_step") void pll_step(int32_t nsteps) {
    if (nsteps < 1) nsteps = 1;
    if (nsteps > 20) nsteps = 20;
    for (int s = 0; s < nsteps; ++s) {
        /* Reference disturbance */
        int32_t ref_step = g_pll_freq_nom;
        int32_t ph_jitt  = 0;
        if (g_pll_preset == 0) {
            if (g_pll_step_n > 0 && (g_pll_step_n % 110) == 0) {
                g_pll_ref_th = (uint16_t)(g_pll_ref_th + 16384u); /* +90 deg jump */
            }
        } else if (g_pll_preset == 1) {
            ref_step = ((g_pll_step_n % 180) < 90) ? g_pll_freq_nom : (g_pll_freq_nom + 950);
        } else if (g_pll_preset == 2) {
            ph_jitt = (pll_noise() * 7) / 16; /* noisy AC line */
        } else {
            ref_step = g_pll_freq_nom + (isin_u16((uint16_t)(g_pll_step_n * 900)) * 900) / 1024;
        }
        g_pll_ref_freq = ref_step;

        uint16_t prev_ref = g_pll_ref_th;
        g_pll_ref_th = (uint16_t)(g_pll_ref_th + (uint16_t)ref_step + (uint16_t)ph_jitt);
        if (g_pll_ref_th < prev_ref) g_pll_wraps++;

        /* Polar(8:8) phase advance on reference and VCO (read back via unpack) */
        g_pll_ref_w = sbp_polar_mul(8, 8, g_pll_ref_w,
                        sbp_polar_pack(8, 8, 192u, (uint8_t)((ref_step >> 8) & 0xFF)));
        g_pll_ops++;

        /* Wrap-free S^1 phase error: single signed-16 subtraction mod 2^16! */
        int16_t e16 = (int16_t)(g_pll_ref_th - g_pll_vco_th);
        g_pll_err_s16 = (int32_t)e16;

        /* Type-II PI loop filter (pure integer) */
        int32_t kp = (e16 * g_pll_bw) / 1024;
        g_pll_vco_int = clamp_i32(g_pll_vco_int + (e16 * g_pll_bw) / (g_pll_damp * 12), -3000, 3000);
        int32_t vco_step = g_pll_freq_nom + g_pll_vco_int + kp;
        g_pll_vco_th = (uint16_t)(g_pll_vco_th + (uint16_t)vco_step);
        g_pll_vco_w = sbp_polar_mul(8, 8, g_pll_vco_w,
                        sbp_polar_pack(8, 8, 192u, (uint8_t)((vco_step >> 8) & 0xFF)));
        g_pll_ops++;
        sbp_polar_t pr_u = sbp_polar_unpack(8, 8, g_pll_ref_w);
        sbp_polar_t pv_u = sbp_polar_unpack(8, 8, g_pll_vco_w);
        g_pll_ref_w = sbp_polar_pack(8, 8, 192u, pr_u.theta);
        g_pll_vco_w = sbp_polar_pack(8, 8, 192u, pv_u.theta);

        int32_t abs_e = g_pll_err_s16 < 0 ? -g_pll_err_s16 : g_pll_err_s16;
        if (abs_e < 910) g_pll_lock_cnt++; /* within +/- 5 deg */

        g_pll_hist_ref[g_pll_head] = isin_u16(g_pll_ref_th);
        g_pll_hist_vco[g_pll_head] = isin_u16(g_pll_vco_th);
        g_pll_hist_err[g_pll_head] = (g_pll_err_s16 * 180) / 32768;
        g_pll_head = (g_pll_head + 1) % PLL_HIST;
        g_pll_step_n++;
    }
    g_pll_diag[0] = g_pll_step_n;
    g_pll_diag[1] = ((int32_t)g_pll_ref_th * 360) / 65536;
    g_pll_diag[2] = ((int32_t)g_pll_vco_th * 360) / 65536;
    g_pll_diag[3] = (g_pll_err_s16 * 180) / 32768;
    g_pll_diag[4] = g_pll_ref_freq;
    g_pll_diag[5] = (g_pll_step_n > 0) ? (g_pll_lock_cnt * 100) / g_pll_step_n : 0;
    g_pll_diag[6] = g_pll_wraps;
    g_pll_diag[7] = g_pll_ops;
}

PZ_EXPORT("pll_hist_len") int32_t pll_hist_len(void) { return PLL_HIST; }
PZ_EXPORT("pll_hist_head") int32_t pll_hist_head(void) { return g_pll_head; }
PZ_EXPORT("pll_hist_ref_ptr") int32_t *pll_hist_ref_ptr(void) { return g_pll_hist_ref; }
PZ_EXPORT("pll_hist_vco_ptr") int32_t *pll_hist_vco_ptr(void) { return g_pll_hist_vco; }
PZ_EXPORT("pll_hist_err_ptr") int32_t *pll_hist_err_ptr(void) { return g_pll_hist_err; }
PZ_EXPORT("pll_diag_ptr") int32_t *pll_diag_ptr(void) { return g_pll_diag; }

/* ========================================================================= */
/* 3. BLDC MOTOR FOC (FIELD-ORIENTED CONTROL) — EXACT 90° & 120° S^1 OPS     */
/* ========================================================================= */
#define FOC_HIST 180
#define FOC_THIRD_TURN 21845u /* exact 120 deg = 2*pi/3 on 16-bit S^1 */

static int32_t g_foc_preset = 0; /* 0=Cruise, 1=HighTorque, 2=LoadStep, 3=Reverse */
static int32_t g_foc_tgt_spd = 1200; /* target speed (RPM-like units) */
static int32_t g_foc_load    = 200;  /* load torque 0..700 */
static int32_t g_foc_lead    = 16384; /* torque lead angle: exact 90 deg = 0x4000 */
static uint16_t g_foc_rotor_th = 0;
static int32_t g_foc_omega  = 0;
static int32_t g_foc_iq     = 0;
static int32_t g_foc_id     = 0;
static int32_t g_foc_step_n = 0;
static int32_t g_foc_head   = 0;
static int32_t g_foc_ops    = 0;
static uint64_t g_foc_polar_w = 0;
static int32_t g_foc_iu[FOC_HIST];
static int32_t g_foc_iv[FOC_HIST];
static int32_t g_foc_iw[FOC_HIST];
static int32_t g_foc_diag[10];
/* [0]=step, [1]=rotor_deg, [2]=stator_deg, [3]=omega, [4]=iq, [5]=id, [6]=eff_pct, [7]=lead_deg, [8]=load, [9]=ops */

PZ_EXPORT("foc_init") void foc_init(int32_t preset) {
    g_foc_preset   = clamp_i32(preset, 0, 3);
    g_foc_rotor_th = 0;
    g_foc_omega    = 0;
    g_foc_iq       = 0;
    g_foc_id       = 0;
    g_foc_step_n   = 0;
    g_foc_head     = 0;
    g_foc_ops      = 0;
    g_foc_lead     = 16384;
    g_foc_polar_w  = sbp_polar_pack(8, 8, 192u, 0u);
    if (g_foc_preset == 0) { g_foc_tgt_spd = 1200; g_foc_load = 180; }
    else if (g_foc_preset == 1) { g_foc_tgt_spd = 1600; g_foc_load = 520; }
    else if (g_foc_preset == 2) { g_foc_tgt_spd = 1200; g_foc_load = 150; }
    else { g_foc_tgt_spd = -1200; g_foc_load = 200; }

    for (int i = 0; i < FOC_HIST; ++i) { g_foc_iu[i] = 0; g_foc_iv[i] = 0; g_foc_iw[i] = 0; }
    g_foc_diag[0] = 0; g_foc_diag[1] = 0; g_foc_diag[2] = 90; g_foc_diag[3] = 0;
    g_foc_diag[4] = 0; g_foc_diag[5] = 0; g_foc_diag[6] = 100; g_foc_diag[7] = 90;
    g_foc_diag[8] = g_foc_load; g_foc_diag[9] = 0;
}

PZ_EXPORT("foc_set_params") void foc_set_params(int32_t preset, int32_t tgt_spd,
                                                int32_t load, int32_t lead_deg) {
    g_foc_preset  = clamp_i32(preset, 0, 3);
    g_foc_tgt_spd = clamp_i32(tgt_spd, -2000, 2000);
    g_foc_load    = clamp_i32(load, 0, 700);
    g_foc_lead    = (clamp_i32(lead_deg, 0, 180) * 65536) / 360;
}

PZ_EXPORT("foc_step") void foc_step(int32_t nsteps) {
    if (nsteps < 1) nsteps = 1;
    if (nsteps > 20) nsteps = 20;
    for (int s = 0; s < nsteps; ++s) {
        int32_t load = g_foc_load;
        if (g_foc_preset == 2) {
            load = ((g_foc_step_n % 140) < 70) ? g_foc_load : clamp_i32(g_foc_load + 380, 0, 700);
        }

        /* Speed PI loop computes required current magnitude */
        int32_t spd_err = g_foc_tgt_spd - g_foc_omega;
        int32_t i_mag = clamp_i32(spd_err * 2 + (g_foc_tgt_spd >= 0 ? load : -load), -1000, 1000);
        int32_t lead_signed = (i_mag >= 0) ? g_foc_lead : -g_foc_lead;
        int32_t amp = (i_mag < 0) ? -i_mag : i_mag;

        /* Exact S^1 stator angle via Polar(8:8) pack/unpack */
        g_foc_polar_w = sbp_polar_mul(8, 8,
                            sbp_polar_pack(8, 8, (uint8_t)clamp_i32(192 + amp / 20, 140, 250),
                                           (uint8_t)((g_foc_rotor_th >> 8) & 0xFF)),
                            sbp_polar_pack(8, 8, 192u, (uint8_t)((lead_signed >> 8) & 0xFF)));
        sbp_polar_t st_u = sbp_polar_unpack(8, 8, g_foc_polar_w);
        uint16_t stator_th = (uint16_t)((g_foc_rotor_th + (uint16_t)lead_signed) & 0x00FFu)
                           | (uint16_t)((st_u.theta & 0xFFu) << 8);
        g_foc_ops++;

        /* Torque (q-axis) and wasted flux (d-axis) from lead angle */
        int32_t sin_lead = isin_u16((uint16_t)g_foc_lead);
        int32_t cos_lead = icos_u16((uint16_t)g_foc_lead);
        g_foc_iq = (i_mag * sin_lead) / 1024;
        g_foc_id = (amp * cos_lead) / 1024;

        /* Rotor dynamics */
        int32_t drag = (g_foc_omega >= 0) ? load : -load;
        int32_t acc = (g_foc_iq - drag / 2) / 10 - g_foc_omega / 40;
        g_foc_omega = clamp_i32(g_foc_omega + acc, -2400, 2400);
        g_foc_rotor_th = (uint16_t)(g_foc_rotor_th + (uint16_t)(g_foc_omega * 2));

        /* Exact 120-deg 3-phase currents: stator, stator + 0x5555, stator + 0xAAAA */
        int32_t iu = (amp * isin_u16(stator_th)) / 1024;
        int32_t iv = (amp * isin_u16((uint16_t)(stator_th + FOC_THIRD_TURN))) / 1024;
        int32_t iw = (amp * isin_u16((uint16_t)(stator_th + (uint16_t)(2u * FOC_THIRD_TURN)))) / 1024;

        g_foc_iu[g_foc_head] = iu;
        g_foc_iv[g_foc_head] = iv;
        g_foc_iw[g_foc_head] = iw;
        g_foc_head = (g_foc_head + 1) % FOC_HIST;
        g_foc_step_n++;

        int32_t eff = (sin_lead < 0 ? -sin_lead : sin_lead) * 100 / 1024;
        g_foc_diag[0] = g_foc_step_n;
        g_foc_diag[1] = ((int32_t)g_foc_rotor_th * 360) / 65536;
        g_foc_diag[2] = ((int32_t)stator_th * 360) / 65536;
        g_foc_diag[3] = g_foc_omega;
        g_foc_diag[4] = g_foc_iq;
        g_foc_diag[5] = g_foc_id;
        g_foc_diag[6] = eff;
        g_foc_diag[7] = (g_foc_lead * 360) / 65536;
        g_foc_diag[8] = load;
        g_foc_diag[9] = g_foc_ops;
    }
}

PZ_EXPORT("foc_hist_len") int32_t foc_hist_len(void) { return FOC_HIST; }
PZ_EXPORT("foc_hist_head") int32_t foc_hist_head(void) { return g_foc_head; }
PZ_EXPORT("foc_iu_ptr") int32_t *foc_iu_ptr(void) { return g_foc_iu; }
PZ_EXPORT("foc_iv_ptr") int32_t *foc_iv_ptr(void) { return g_foc_iv; }
PZ_EXPORT("foc_iw_ptr") int32_t *foc_iw_ptr(void) { return g_foc_iw; }
PZ_EXPORT("foc_diag_ptr") int32_t *foc_diag_ptr(void) { return g_foc_diag; }
