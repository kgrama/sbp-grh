/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/*
 * SBP C11 SDK — Layer 2 (Analytic, Arithmetic & Kuttaka) and Layer 3 (Geometry, Solvers, Tensor & Polyhedron)
 */
#include <stdatomic.h>
#include "sbp.h"

/* 4. Layer 2: Analytic, Arithmetic & Kuttaka Master Cylinder (N09-N26, P02) */

sbp_polar_t sbp_decay_osc_step(sbp_i128 m_rho, sbp_u128 n_rho, sbp_u128 n_theta,
                               uint64_t rho, uint64_t theta, uint64_t d_rho, uint64_t d_theta) {
    sbp_polar_t out = {
        sbp_line_sub_mod(m_rho, n_rho, (sbp_i128)rho, (sbp_i128)d_rho),
        sbp_line_add_mod(0, n_theta, (sbp_i128)theta, (sbp_i128)d_theta)
    };
    return out;
}

sbp_i128 sbp_gauss_radial_defect(sbp_i128 M, sbp_i128 x) {
    sbp_i128 d = x - M;
    return d * d;
}

int64_t sbp_zpow_mod(int64_t a, uint64_t k, int64_t p) {
    sbp_i128 base = (sbp_i128)sbp_mod_euc((sbp_i128)a, (sbp_u128)p);
    sbp_i128 res  = (sbp_i128)sbp_mod_euc(1, (sbp_u128)p);
    while (k > 0) {
        if (k & 1ULL) res = (res * base) % p;
        base = (base * base) % p;
        k >>= 1;
    }
    return (int64_t)res;
}

int8_t sbp_qleg(int64_t p, int64_t n) {
    int64_t r = (int64_t)sbp_mod_euc((sbp_i128)n, (sbp_u128)p);
    if (r == 0) return 0;
    int64_t e = sbp_zpow_mod(r, (uint64_t)((p - 1) / 2), p);
    return e == 1 ? 1 : -1;
}

sbp_kuttaka_t sbp_kuttaka_gcd(int64_t a, int64_t b) {
    sbp_i128 r0 = (sbp_i128)a, r1 = (sbp_i128)b;
    sbp_i128 s0 = 1, s1 = 0, t0 = 0, t1 = 1;
    while (r1 != 0) {
        sbp_i128 q = ((sbp_i128)2 * r0 + (r0 >= 0 ? r1 : -r1)) / ((sbp_i128)2 * r1);
        sbp_i128 r2 = r0 - q * r1;
        sbp_i128 s2 = s0 - q * s1;
        sbp_i128 t2 = t0 - q * t1;
        r0 = r1; r1 = r2;
        s0 = s1; s1 = s2;
        t0 = t1; t1 = t2;
    }
    if (r0 < 0) { r0 = -r0; s0 = -s0; t0 = -t0; }
    sbp_kuttaka_t res = { r0, s0, t0 };
    return res;
}

int64_t sbp_divisor_conv_qleg(int64_t p, int64_t n) {
    int64_t sum = 0;
    for (int64_t d = 1; (sbp_i128)d * d <= (sbp_i128)n; d++) {
        if (n % d == 0) {
            sum += sbp_qleg(p, d);
            int64_t q = n / d;
            if (q != d) sum += sbp_qleg(p, q);
        }
    }
    return sum;
}

int64_t sbp_von_mangoldt_base(int64_t n) {
    if (n <= 1) return 1;
    for (int64_t d = 2; (sbp_i128)d * d <= (sbp_i128)n; d++) {
        if (n % d == 0) {
            while (n % d == 0) n /= d;
            return n == 1 ? d : 1;
        }
    }
    return n;
}

int64_t sbp_radical(int64_t n) {
    if (n <= 1) return 1;
    int64_t rad = 1;
    for (int64_t d = 2; (sbp_i128)d * d <= (sbp_i128)n; d++) {
        if (n % d == 0) {
            rad *= d;
            while (n % d == 0) n /= d;
        }
    }
    if (n > 1) rad *= n;
    return rad;
}

sbp_i128 sbp_lattice_covolume2(int64_t a, int64_t b, int64_t c, int64_t d) {
    sbp_i128 det = (sbp_i128)a * d - (sbp_i128)b * c;
    return det < 0 ? -det : det;
}

bool sbp_mod_inverse(int64_t a, int64_t m, int64_t *out) {
    sbp_kuttaka_t k = sbp_kuttaka_gcd(a, m);
    if (k.gcd != 1) return false;
    *out = (int64_t)sbp_mod_euc(k.x, (sbp_u128)m);
    return true;
}

sbp_i128 sbp_affine_cocycle(sbp_i128 M, sbp_i128 shift, sbp_i128 p) {
    return sbp_line_add(M, p, shift);
}

sbp_i128 sbp_eisenstein_norm(int64_t a, int64_t b) {
    sbp_i128 A = (sbp_i128)a, B = (sbp_i128)b;
    return A * A - A * B + B * B;
}

void sbp_fwht_inplace(int64_t *a, size_t n) {
    for (size_t len = 1; len < n; len <<= 1) {
        for (size_t i = 0; i < n; i += len << 1) {
            for (size_t j = 0; j < len; j++) {
                int64_t u = a[i + j];
                int64_t v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}

sbp_i128 sbp_idele_norm_offset(sbp_i128 M, const int64_t *vals, size_t len) {
    sbp_i128 acc = M;
    for (size_t i = 0; i < len; i++) acc = sbp_line_add(M, acc, (sbp_i128)vals[i]);
    return acc;
}

/* 5. Layer 3: Geometry, Solvers, Tensor & Polyhedron Cylinders (N27-N33, P03e) */

sbp_i128 sbp_rebase_integral(sbp_i128 p0, const int64_t *drives, size_t len) {
    return sbp_line_integrate(p0, sbp_line_sum(drives, len));
}

sbp_hyp_pair_t sbp_hyperbolic_pair(sbp_i128 M, sbp_i128 p) {
    sbp_i128 ref = sbp_line_reflect(M, p);
    sbp_hyp_pair_t h = { p, ref, sbp_line_add(M, p, ref) };
    return h;
}

sbp_i128 sbp_elliptic_discriminant(int64_t a, int64_t b) {
    sbp_i128 A = (sbp_i128)a, B = (sbp_i128)b;
    return (sbp_i128)(-16) * ((sbp_i128)4 * A * A * A + (sbp_i128)27 * B * B);
}

sbp_frob_t sbp_shtuka_frob_char(int64_t p, int64_t a, int64_t b, int64_t c, int64_t d) {
    sbp_frob_t f = {
        (int64_t)sbp_mod_euc((sbp_i128)a + d, (sbp_u128)p),
        (int64_t)sbp_mod_euc((sbp_i128)a * d - (sbp_i128)b * c, (sbp_u128)p)
    };
    return f;
}

sbp_i128 sbp_dual_reading_step(sbp_i128 M, sbp_i128 state, sbp_i128 target, sbp_i128 *residual_out) {
    sbp_i128 res = sbp_line_sub(M, target, state);
    if (residual_out) *residual_out = res;
    return sbp_line_add(M, state, res);
}

sbp_tensor2_t sbp_tensor2x2_invariants(int64_t g11, int64_t g12, int64_t g22) {
    sbp_i128 a = (sbp_i128)g11, b = (sbp_i128)g12, c = (sbp_i128)g22;
    sbp_tensor2_t t = { a + c, a * c - b * b, a - c, b };
    return t;
}

sbp_i128 sbp_halfspace_defect(const int64_t *coeffs, const int64_t *x, size_t dim, int64_t rhs) {
    sbp_i128 dot = 0;
    for (size_t i = 0; i < dim; i++) dot += (sbp_i128)coeffs[i] * (sbp_i128)x[i];
    sbp_i128 diff = dot - (sbp_i128)rhs;
    return diff > 0 ? diff : 0;
}

bool sbp_polyhedron_ok(const int64_t *coeffs_flat, const int64_t *rhs, size_t num_hs, size_t dim, const int64_t *x) {
    for (size_t h = 0; h < num_hs; h++) {
        if (sbp_halfspace_defect(coeffs_flat + h * dim, x, dim, rhs[h]) != 0) return false;
    }
    return true;
}

/* ========================================================================= */
/* 6. PURE-SBP-WORD N01-N33 1D LINES (P00F-ONLY, ZERO DECODING, ZERO IEEE)   */
/* ========================================================================= */

#define SBP_FMT_REG_CAP 1024u
static sbp_format_t g_fmt_reg[SBP_FMT_REG_CAP];
static _Atomic uint32_t g_fmt_count = 0u;
static _Atomic bool g_fmt_lock = false;

static inline void wl_fmt_lock(void) {
    while (atomic_exchange_explicit(&g_fmt_lock, true, memory_order_acquire)) {}
}
static inline void wl_fmt_unlock(void) {
    atomic_store_explicit(&g_fmt_lock, false, memory_order_release);
}

static inline bool wl_same_scale(const sbp_format_t *f1, const sbp_format_t *f2) {
    return f1->width == f2->width &&
           f1->idx_bits == f2->idx_bits &&
           f1->base.scale_num * f2->base.scale_den == f2->base.scale_num * f1->base.scale_den;
}

static void wl_fmt_ensure_builtins(void) {
    if (atomic_load_explicit(&g_fmt_count, memory_order_acquire) >= 7u) return;
    wl_fmt_lock();
    if (atomic_load_explicit(&g_fmt_count, memory_order_relaxed) < 7u) {
        for (uint32_t i = 0u; i < 7u; i++) {
            g_fmt_reg[i] = sbp_make_format((sbp_preset_t)i, SBP_BASE_E);
        }
        atomic_store_explicit(&g_fmt_count, 7u, memory_order_release);
    }
    wl_fmt_unlock();
}

uint16_t sbp_fmt_intern(const sbp_format_t *fmt) {
    wl_fmt_ensure_builtins();
    if (fmt->base.scale_num == 1 && fmt->base.scale_den == 1 && (uint32_t)fmt->preset < 7u) {
        const sbp_format_t *bf = &g_fmt_reg[(uint32_t)fmt->preset];
        if (bf->width == fmt->width && bf->idx_bits == fmt->idx_bits) {
            return (uint16_t)fmt->preset;
        }
    }
    uint32_t n = atomic_load_explicit(&g_fmt_count, memory_order_acquire);
    for (uint32_t i = 0u; i < n; i++) {
        if (wl_same_scale(&g_fmt_reg[i], fmt)) return (uint16_t)i;
    }
    wl_fmt_lock();
    n = atomic_load_explicit(&g_fmt_count, memory_order_relaxed);
    for (uint32_t i = 0u; i < n; i++) {
        if (wl_same_scale(&g_fmt_reg[i], fmt)) {
            wl_fmt_unlock();
            return (uint16_t)i;
        }
    }
    if (n >= SBP_FMT_REG_CAP) {
        wl_fmt_unlock();
        return (uint16_t)((uint32_t)fmt->preset < 7u ? fmt->preset : 0u);
    }
    g_fmt_reg[n] = *fmt;
    atomic_store_explicit(&g_fmt_count, n + 1u, memory_order_release);
    wl_fmt_unlock();
    return (uint16_t)n;
}

const sbp_format_t *sbp_fmt_get(uint16_t fmt_id) {
    return &g_fmt_reg[fmt_id < SBP_FMT_REG_CAP ? fmt_id : 0u];
}

static inline uint16_t wl_wider_fmt_id(uint16_t id1, uint16_t id2) {
    const sbp_format_t *f1 = sbp_fmt_get(id1);
    const sbp_format_t *f2 = sbp_fmt_get(id2);
    if (f1->width != f2->width) return f1->width > f2->width ? id1 : id2;
    sbp_i128 a1 = f1->base.scale_num < 0 ? -f1->base.scale_num : f1->base.scale_num;
    sbp_i128 a2 = f2->base.scale_num < 0 ? -f2->base.scale_num : f2->base.scale_num;
    return (a1 * f2->base.scale_den * (sbp_i128)f1->quarter >=
            a2 * f1->base.scale_den * (sbp_i128)f2->quarter) ? id1 : id2;
}

static inline uint64_t wl_mask_w(uint8_t W) {
    if (W == 0u) return 0ULL;
    if (W >= 64u) return UINT64_MAX;
    return (1ULL << W) - 1ULL;
}

typedef uint64_t (*wl_conv_fn)(const sbp_format_t *, const sbp_format_t *, uint64_t);

static inline void wl_align(sbp_word_t a, sbp_word_t b, wl_conv_fn conv,
                            uint16_t *cf_id, uint64_t *oa, uint64_t *ob) {
    if (a.fmt_id == b.fmt_id) {
        const sbp_format_t *f = sbp_fmt_get(a.fmt_id);
        *cf_id = a.fmt_id;
        *oa = a.bits & f->mask;
        *ob = b.bits & f->mask;
        return;
    }
    uint16_t wid = wl_wider_fmt_id(a.fmt_id, b.fmt_id);
    const sbp_format_t *cf = sbp_fmt_get(wid);
    const sbp_format_t *fa = sbp_fmt_get(a.fmt_id);
    const sbp_format_t *fb = sbp_fmt_get(b.fmt_id);
    *cf_id = wid;
    *oa = (a.fmt_id == wid) ? (a.bits & fa->mask) : conv(fa, cf, a.bits);
    *ob = (b.fmt_id == wid) ? (b.bits & fb->mask) : conv(fb, cf, b.bits);
}

/* Core P00F SBP-word combinators */
sbp_word_t sbp_w_make(const sbp_format_t *fmt, uint64_t bits) {
    return sbp_w_make_id(sbp_fmt_intern(fmt), bits & fmt->mask);
}
static inline sbp_word_t wl_zero_id(uint16_t id)    { return sbp_w_make_id(id, sbp_fmt_get(id)->zero); }
static inline sbp_word_t wl_one_id(uint16_t id)     { return sbp_w_make_id(id, sbp_fmt_get(id)->one); }
static inline sbp_word_t wl_neg_one_id(uint16_t id) { return sbp_w_make_id(id, sbp_fmt_get(id)->neg_one); }
static inline sbp_word_t wl_step_id(uint16_t id)    { return sbp_w_make_id(id, sbp_fmt_get(id)->msb + 1ULL); }
static inline sbp_word_t wl_nan_id(uint16_t id)     { return sbp_w_make_id(id, sbp_fmt_get(id)->nan); }

sbp_word_t sbp_w_zero(const sbp_format_t *fmt)    { return wl_zero_id(sbp_fmt_intern(fmt)); }
sbp_word_t sbp_w_one(const sbp_format_t *fmt)     { return wl_one_id(sbp_fmt_intern(fmt)); }
sbp_word_t sbp_w_neg_one(const sbp_format_t *fmt) { return wl_neg_one_id(sbp_fmt_intern(fmt)); }
sbp_word_t sbp_w_step(const sbp_format_t *fmt)    { return wl_step_id(sbp_fmt_intern(fmt)); }
sbp_word_t sbp_w_nan(const sbp_format_t *fmt)     { return wl_nan_id(sbp_fmt_intern(fmt)); }

sbp_word_t sbp_w_add(sbp_word_t a, sbp_word_t b) {
    uint16_t cf_id; uint64_t oa, ob;
    wl_align(a, b, sbp_convert_offset_format, &cf_id, &oa, &ob);
    sbp_op_result_t r = sbp_log_offset_add(sbp_fmt_get(cf_id), oa, ob);
    uint16_t out_id = r.rebased ? sbp_fmt_intern(&r.fmt) : cf_id;
    return sbp_w_make_id(out_id, r.word & sbp_fmt_get(out_id)->mask);
}

sbp_word_t sbp_w_sub(sbp_word_t a, sbp_word_t b) {
    uint16_t cf_id; uint64_t oa, ob;
    wl_align(a, b, sbp_convert_offset_format, &cf_id, &oa, &ob);
    sbp_op_result_t r = sbp_log_offset_sub(sbp_fmt_get(cf_id), oa, ob);
    uint16_t out_id = r.rebased ? sbp_fmt_intern(&r.fmt) : cf_id;
    return sbp_w_make_id(out_id, r.word & sbp_fmt_get(out_id)->mask);
}

sbp_word_t sbp_w_mul(sbp_word_t a, sbp_word_t b) {
    uint16_t cf_id; uint64_t oa, ob;
    wl_align(a, b, sbp_convert_format, &cf_id, &oa, &ob);
    sbp_op_result_t r = sbp_unit_mul(sbp_fmt_get(cf_id), oa, ob);
    uint16_t out_id = r.rebased ? sbp_fmt_intern(&r.fmt) : cf_id;
    return sbp_w_make_id(out_id, r.word & sbp_fmt_get(out_id)->mask);
}

sbp_word_t sbp_w_div(sbp_word_t a, sbp_word_t b) {
    uint16_t cf_id; uint64_t oa, ob;
    wl_align(a, b, sbp_convert_format, &cf_id, &oa, &ob);
    sbp_op_result_t r = sbp_unit_div(sbp_fmt_get(cf_id), oa, ob);
    uint16_t out_id = r.rebased ? sbp_fmt_intern(&r.fmt) : cf_id;
    return sbp_w_make_id(out_id, r.word & sbp_fmt_get(out_id)->mask);
}

sbp_word_t sbp_w_neg(sbp_word_t a) {
    const sbp_format_t *f = sbp_fmt_get(a.fmt_id);
    return sbp_w_make_id(a.fmt_id, sbp_neg(f, a.bits) & f->mask);
}

sbp_word_t sbp_w_recip(sbp_word_t a) {
    sbp_op_result_t r = sbp_unit_recip(sbp_fmt_get(a.fmt_id), a.bits);
    uint16_t out_id = r.rebased ? sbp_fmt_intern(&r.fmt) : a.fmt_id;
    return sbp_w_make_id(out_id, r.word & sbp_fmt_get(out_id)->mask);
}

bool sbp_w_is_zero(sbp_word_t a) { return sbp_classify(sbp_fmt_get(a.fmt_id), a.bits) == SBP_CLS_ZERO; }
bool sbp_w_is_pos(sbp_word_t a)  { return sbp_classify(sbp_fmt_get(a.fmt_id), a.bits) == SBP_CLS_FINITE_POS; }
bool sbp_w_is_neg(sbp_word_t a)  { return sbp_classify(sbp_fmt_get(a.fmt_id), a.bits) == SBP_CLS_FINITE_NEG; }
bool sbp_w_is_finite(sbp_word_t a) {
    sbp_class_t c = sbp_classify(sbp_fmt_get(a.fmt_id), a.bits);
    return c == SBP_CLS_ZERO || c == SBP_CLS_FINITE_NEG || c == SBP_CLS_FINITE_POS;
}

static inline int64_t wl_to_step(sbp_word_t a) {
    const sbp_format_t *f = sbp_fmt_get(a.fmt_id);
    sbp_class_t c = sbp_classify(f, a.bits);
    uint64_t v = a.bits & f->mask;
    if (c == SBP_CLS_FINITE_POS) return (int64_t)sbp_wline_sub(f->width, 0ULL, v, f->msb);
    if (c == SBP_CLS_FINITE_NEG) return -(int64_t)sbp_wline_sub(f->width, 0ULL, f->msb - 1ULL, v);
    return 0;
}

static inline sbp_word_t wl_from_step_id(uint16_t id, int64_t k) {
    if (k == 0) return wl_zero_id(id);
    const sbp_format_t *f = sbp_fmt_get(id);
    if (k > 0) return sbp_w_make_id(id, sbp_wline_add(f->width, 0ULL, f->msb, (uint64_t)k) & f->mask);
    uint64_t mag = (uint64_t)(-(k + 1)) + 1ULL;
    return sbp_w_make_id(id, sbp_wline_sub(f->width, 0ULL, f->msb - 1ULL, mag) & f->mask);
}

static inline int64_t wl_floor_div_i64(int64_t num, int64_t den) {
    if (den < 0) { num = -num; den = -den; }
    if (num >= 0) return num / den;
    return -((-num + den - 1) / den);
}

static inline int64_t wl_sdiv_i64(int64_t a, int64_t b) {
    if (b == 0) return 0;
    if (b > 0) return wl_floor_div_i64(2 * a + b, 2 * b);
    return -wl_floor_div_i64(2 * a - b, -2 * b);
}

static inline int64_t wl_mod_euc_i64(int64_t a, int64_t m) {
    int64_t r = a % m;
    return r < 0 ? r + m : r;
}

static inline uint64_t wl_gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline int8_t wl_cmp_same(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    static const int8_t R[6] = { 0, -2, -1, 1, 2, 0 };
    sbp_class_t ca = sbp_classify(fmt, a);
    sbp_class_t cb = sbp_classify(fmt, b);
    if (ca == SBP_CLS_NAN || cb == SBP_CLS_NAN) return 0;
    if (ca != cb) return R[ca] < R[cb] ? -1 : 1;
    uint64_t va = a & fmt->mask, vb = b & fmt->mask;
    return va < vb ? -1 : (va > vb ? 1 : 0);
}

int8_t sbp_w_cmp(sbp_word_t a, sbp_word_t b) {
    if (a.fmt_id == b.fmt_id) return wl_cmp_same(sbp_fmt_get(a.fmt_id), a.bits, b.bits);
    uint16_t cf_id; uint64_t oa, ob;
    wl_align(a, b, sbp_convert_offset_format, &cf_id, &oa, &ob);
    return wl_cmp_same(sbp_fmt_get(cf_id), oa, ob);
}

sbp_word_t sbp_w_abs(sbp_word_t a) {
    sbp_class_t c = sbp_classify(sbp_fmt_get(a.fmt_id), a.bits);
    return (c == SBP_CLS_FINITE_NEG || c == SBP_CLS_NEG_INF) ? sbp_w_neg(a) : a;
}

sbp_word_t sbp_w_scale_nat(sbp_word_t a, uint64_t n) {
    if (n == 0ULL || sbp_w_is_zero(a)) return wl_zero_id(a.fmt_id);
    if (n == 1ULL) return a;
    return wl_from_step_id(a.fmt_id, wl_to_step(a) * (int64_t)n);
}

sbp_word_t sbp_w_from_steps(const sbp_format_t *fmt, int64_t k) {
    return wl_from_step_id(sbp_fmt_intern(fmt), k);
}

sbp_wdiv_t sbp_w_divmod(sbp_word_t a, sbp_word_t b) {
    sbp_wdiv_t z = { wl_zero_id(a.fmt_id), wl_zero_id(a.fmt_id) };
    if (!sbp_w_is_finite(a) || !sbp_w_is_pos(b)) return z;
    int64_t x = wl_to_step(a);
    int64_t y = wl_to_step(b);
    if (y <= 0) return z;
    int64_t q = wl_floor_div_i64(x, y);
    int64_t r = x - q * y;
    sbp_wdiv_t out = { wl_from_step_id(a.fmt_id, q), wl_from_step_id(a.fmt_id, r) };
    return out;
}

sbp_word_t sbp_w_mod_euc(sbp_word_t a, sbp_word_t m) {
    if (!sbp_w_is_finite(a) || !sbp_w_is_pos(m)) return wl_zero_id(a.fmt_id);
    int64_t mv = wl_to_step(m);
    if (mv <= 0) return wl_zero_id(a.fmt_id);
    return wl_from_step_id(a.fmt_id, wl_mod_euc_i64(wl_to_step(a), mv));
}

sbp_word_t sbp_w_ring_mul(sbp_word_t a, sbp_word_t b) {
    if (!sbp_w_is_finite(a) || !sbp_w_is_finite(b)) return wl_nan_id(a.fmt_id);
    sbp_u128 prod = (sbp_u128)(sbp_i128)wl_to_step(a) * (sbp_u128)(sbp_i128)wl_to_step(b);
    return wl_from_step_id(a.fmt_id, (int64_t)(uint64_t)prod);
}

sbp_word_t sbp_w_ring_mul_mod(sbp_word_t a, sbp_word_t b, sbp_word_t m) {
    if (!sbp_w_is_pos(m)) return wl_zero_id(m.fmt_id);
    int64_t mv = wl_to_step(m);
    if (mv <= 0) return wl_zero_id(m.fmt_id);
    sbp_i128 xv = wl_mod_euc_i64(wl_to_step(a), mv);
    sbp_i128 yv = wl_mod_euc_i64(wl_to_step(b), mv);
    return wl_from_step_id(m.fmt_id, (int64_t)((xv * yv) % (sbp_i128)mv));
}

sbp_word_t sbp_w_ring_pow(sbp_word_t base, uint64_t exp) {
    sbp_u128 res = 1;
    sbp_u128 cur = (sbp_u128)(sbp_i128)wl_to_step(base);
    while (exp > 0ULL) {
        if (exp & 1ULL) res *= cur;
        exp >>= 1;
        if (exp > 0ULL) cur *= cur;
    }
    return wl_from_step_id(base.fmt_id, (int64_t)(uint64_t)res);
}

sbp_word_t sbp_w_ring_pow_mod(sbp_word_t base, sbp_word_t exp_w, sbp_word_t m) {
    if (!sbp_w_is_pos(m)) return wl_zero_id(m.fmt_id);
    int64_t mv = wl_to_step(m);
    if (mv <= 0) return wl_zero_id(m.fmt_id);
    sbp_i128 res = 1 % mv;
    sbp_i128 cur = wl_mod_euc_i64(wl_to_step(base), mv);
    int64_t ev = wl_to_step(exp_w);
    uint64_t e = (ev < 0) ? ((uint64_t)(-(ev + 1)) + 1ULL) : (uint64_t)ev;
    while (e > 0ULL) {
        if (e & 1ULL) res = (res * cur) % (sbp_i128)mv;
        e >>= 1;
        if (e > 0ULL) cur = (cur * cur) % (sbp_i128)mv;
    }
    return wl_from_step_id(m.fmt_id, (int64_t)res);
}

sbp_word_t sbp_w_sdiv(sbp_word_t a, sbp_word_t b) {
    if (sbp_w_is_zero(b) || !sbp_w_is_finite(a) || !sbp_w_is_finite(b)) {
        return wl_zero_id(a.fmt_id);
    }
    return wl_from_step_id(a.fmt_id, wl_sdiv_i64(wl_to_step(a), wl_to_step(b)));
}

sbp_word_t sbp_w_srem(sbp_word_t a, sbp_word_t b) {
    if (sbp_w_is_zero(b) || !sbp_w_is_finite(a) || !sbp_w_is_finite(b)) {
        return wl_zero_id(a.fmt_id);
    }
    int64_t x = wl_to_step(a), y = wl_to_step(b);
    return wl_from_step_id(a.fmt_id, x - wl_sdiv_i64(x, y) * y);
}

sbp_word_t sbp_w_gcd(sbp_word_t a, sbp_word_t b) {
    int64_t x = wl_to_step(a), y = wl_to_step(b);
    uint64_t ax = (x < 0) ? ((uint64_t)(-(x + 1)) + 1ULL) : (uint64_t)x;
    uint64_t ay = (y < 0) ? ((uint64_t)(-(y + 1)) + 1ULL) : (uint64_t)y;
    return wl_from_step_id(a.fmt_id, (int64_t)wl_gcd_u64(ax, ay));
}

bool sbp_w_mod_inverse(sbp_word_t a, sbp_word_t m, sbp_word_t *out) {
    if (!sbp_w_is_pos(m)) return false;
    int64_t r0 = wl_to_step(a), r1 = wl_to_step(m);
    if (r1 <= 0) return false;
    int64_t mv = r1, s0 = 1, s1 = 0;
    while (r1 != 0) {
        int64_t q = wl_sdiv_i64(r0, r1);
        int64_t r2 = r0 - q * r1;
        int64_t s2 = s0 - q * s1;
        r0 = r1; r1 = r2;
        s0 = s1; s1 = s2;
    }
    if (r0 < 0) { r0 = -r0; s0 = -s0; }
    if (r0 != 1) return false;
    if (out) *out = wl_from_step_id(m.fmt_id, wl_mod_euc_i64(s0, mv));
    return true;
}

static sbp_word_t wl_radical(sbp_word_t n) {
    int64_t x = wl_to_step(n);
    if (x <= 1) return wl_step_id(n.fmt_id);
    int64_t rad = 1;
    for (int64_t d = 2; d <= x / d; d++) {
        if (x % d == 0) {
            rad *= d;
            while (x % d == 0) x /= d;
        }
    }
    if (x > 1) rad *= x;
    return wl_from_step_id(n.fmt_id, rad);
}

static sbp_word_t wl_von_mangoldt_base(sbp_word_t n) {
    int64_t x = wl_to_step(n);
    if (x <= 1) return wl_step_id(n.fmt_id);
    for (int64_t d = 2; d <= x / d; d++) {
        if (x % d == 0) {
            while (x % d == 0) x /= d;
            return wl_from_step_id(n.fmt_id, x == 1 ? d : 1);
        }
    }
    return wl_from_step_id(n.fmt_id, x);
}

/* N01: Sign Mirror Line & Signed Word Bijection                             */
/* ========================================================================= */

sbp_word_t sbp_n01_not_sign(sbp_word_t c) { return sbp_w_make_id(c.fmt_id, sbp_klein_mirror(sbp_fmt_get(c.fmt_id), c.bits, true, false)); }
sbp_word_t sbp_n01_not_mult(sbp_word_t c) { return sbp_w_make_id(c.fmt_id, sbp_klein_mirror(sbp_fmt_get(c.fmt_id), c.bits, false, true)); }
sbp_word_t sbp_n01_not_msb(sbp_word_t c)  { return sbp_w_make_id(c.fmt_id, sbp_klein_mirror(sbp_fmt_get(c.fmt_id), c.bits, true, true)); }
sbp_word_t sbp_n01_disp2(sbp_word_t c)    { return sbp_w_add(c, c); }

uint8_t sbp_n01_chamber2(sbp_word_t c) {
    if (sbp_fmt_get(c.fmt_id)->width < 2u) return 0u;
    return (uint8_t)(((c.bits & sbp_fmt_get(c.fmt_id)->mask) >> (sbp_fmt_get(c.fmt_id)->width - 2u)) & 3ULL);
}

sbp_word_t sbp_n01_quarter_shift(sbp_word_t c) {
    if (sbp_fmt_get(c.fmt_id)->width < 2u) return wl_zero_id(c.fmt_id);
    return sbp_w_make_id(c.fmt_id, sbp_wline_add(sbp_fmt_get(c.fmt_id)->width, 0ULL, c.bits & sbp_fmt_get(c.fmt_id)->mask, 1ULL << (sbp_fmt_get(c.fmt_id)->width - 2u)));
}

sbp_word_t sbp_n01_signed_word(sbp_word_t c) {
    uint64_t v = c.bits & sbp_fmt_get(c.fmt_id)->mask;
    uint64_t h = sbp_fmt_get(c.fmt_id)->msb;
    sbp_word_t step = wl_step_id(c.fmt_id);
    sbp_word_t mag_off = sbp_w_make_id(c.fmt_id, sbp_wline_sub(sbp_fmt_get(c.fmt_id)->width, 0ULL, v, h));
    if (v < h) {
        return sbp_w_make_id(c.fmt_id, v);
    }
    return sbp_w_add(sbp_w_make_id(c.fmt_id, h + mag_off.bits), step);
}

sbp_word_t sbp_n01_of_signed_word(sbp_word_t k) {
    sbp_word_t step = wl_step_id(k.fmt_id);
    if (sbp_w_is_neg(k)) {
        return sbp_w_make_id(k.fmt_id, k.bits & sbp_fmt_get(k.fmt_id)->mask);
    }
    sbp_word_t adj = sbp_w_sub(k, step);
    return sbp_w_make_id(k.fmt_id, (adj.bits & sbp_fmt_get(k.fmt_id)->mask) | sbp_fmt_get(k.fmt_id)->msb);
}

/* ========================================================================= */
/* N02: Radial Log Line                                                      */
/* ========================================================================= */

bool sbp_n02_is_disk(sbp_word_t r)     { return sbp_w_is_pos(r) && sbp_w_cmp(r, wl_one_id(r.fmt_id)) < 0; }
bool sbp_n02_is_exterior(sbp_word_t r) { return sbp_w_is_pos(r) && sbp_w_cmp(r, wl_one_id(r.fmt_id)) >= 0; }
sbp_word_t sbp_n02_rad_recip(sbp_word_t r) { return sbp_w_recip(r); }

sbp_word_t sbp_n02_scalar_to_rho(sbp_word_t w) {
    if (sbp_fmt_get(w.fmt_id)->width < 2u) return wl_zero_id(w.fmt_id);
    return sbp_w_make_id(w.fmt_id, sbp_wline_sub(sbp_fmt_get(w.fmt_id)->width, 0ULL, w.bits & sbp_fmt_get(w.fmt_id)->mask, 1ULL << (sbp_fmt_get(w.fmt_id)->width - 2u)));
}

/* ========================================================================= */
/* N03: Phase Circle Line                                                    */
/* ========================================================================= */

sbp_word_t sbp_n03_phase_rot90(sbp_word_t t) { return sbp_n01_quarter_shift(t); }
sbp_word_t sbp_n03_phase_conj(sbp_word_t t)  { return sbp_n01_not_sign(t); }
sbp_word_t sbp_n03_phase_neg(sbp_word_t t)   { return sbp_n01_not_msb(t); }
sbp_word_t sbp_n03_phase_imag(sbp_word_t t)  { return sbp_n01_not_mult(t); }

sbp_word_t sbp_n03_phase_disp2(sbp_word_t t) {
    uint64_t d2 = sbp_wline_add(sbp_fmt_get(t.fmt_id)->width, 0ULL, t.bits, t.bits);
    return sbp_w_make_id(t.fmt_id, sbp_wline_add(sbp_fmt_get(t.fmt_id)->width, 0ULL, d2, 1ULL));
}

/* ========================================================================= */
/* N04: Gray Line                                                            */
/* ========================================================================= */

sbp_word_t sbp_n04_gray_not_sign(sbp_word_t g) {
    if (sbp_fmt_get(g.fmt_id)->width < 1u) return wl_zero_id(g.fmt_id);
    return sbp_w_make_id(g.fmt_id, (g.bits & sbp_fmt_get(g.fmt_id)->mask) ^ (1ULL << (sbp_fmt_get(g.fmt_id)->width - 1u)));
}

sbp_word_t sbp_n04_gray_not_mult(sbp_word_t g) {
    if (sbp_fmt_get(g.fmt_id)->width < 2u) return wl_zero_id(g.fmt_id);
    return sbp_w_make_id(g.fmt_id, (g.bits & sbp_fmt_get(g.fmt_id)->mask) ^ (1ULL << (sbp_fmt_get(g.fmt_id)->width - 2u)));
}

sbp_word_t sbp_n04_gray_not_msb(sbp_word_t g) {
    if (sbp_fmt_get(g.fmt_id)->width < 2u) return wl_zero_id(g.fmt_id);
    uint64_t top2 = (1ULL << (sbp_fmt_get(g.fmt_id)->width - 1u)) | (1ULL << (sbp_fmt_get(g.fmt_id)->width - 2u));
    return sbp_w_make_id(g.fmt_id, (g.bits & sbp_fmt_get(g.fmt_id)->mask) ^ top2);
}

sbp_word_t sbp_n04_gray_circle_step_xor(sbp_word_t t) {
    uint64_t v = t.bits & sbp_fmt_get(t.fmt_id)->mask;
    uint64_t nxt = sbp_wline_add(sbp_fmt_get(t.fmt_id)->width, 0ULL, v, 1ULL);
    return sbp_w_make_id(t.fmt_id, sbp_gray_encode(v) ^ sbp_gray_encode(nxt));
}

/* ========================================================================= */
/* N05: Base-Independent Mirror & Mobius Line                                */
/* ========================================================================= */

sbp_word_t sbp_n05_crebase(sbp_word_t M, sbp_word_t x, sbp_word_t num, sbp_word_t den) {
    if (sbp_w_is_zero(den)) return M;
    return sbp_w_add(M, sbp_w_div(sbp_w_mul(sbp_w_sub(x, M), num), den));
}

sbp_word_t sbp_n05_lerp(sbp_word_t a, sbp_word_t b, sbp_word_t num, sbp_word_t den) {
    return sbp_n05_crebase(a, b, num, den);
}

sbp_rat_t sbp_n05_mobius_u_to_r(sbp_word_t u) {
    sbp_word_t one = wl_one_id(u.fmt_id);
    sbp_rat_t r = { sbp_w_sub(u, one), sbp_w_add(u, one) };
    return r;
}

/* ========================================================================= */
/* N06: Rebase Line                                                          */
/* ========================================================================= */

sbp_word_t sbp_n06_not_rebase(sbp_word_t b)              { return sbp_w_recip(b); }
bool       sbp_n06_is_fine(sbp_word_t b)                 { return sbp_n02_is_disk(b); }
bool       sbp_n06_is_coarse(sbp_word_t b)               { return sbp_n02_is_exterior(b); }
sbp_word_t sbp_n06_rebase_compose(sbp_word_t b1, sbp_word_t b2) { return sbp_w_mul(b1, b2); }
sbp_word_t sbp_n06_rebase_ratio(sbp_word_t b1, sbp_word_t b2)   { return sbp_w_div(b1, b2); }

/* ========================================================================= */
/* N07: Complex Line (single-word packed SBP Complex)                        */
/* ========================================================================= */

static bool wl_rad_is_disk(uint8_t W, uint64_t r) {
    if (W < 3u) return false;
    uint64_t v = r & wl_mask_w(W);
    return v >= 2ULL && v < (1ULL << (W - 1u));
}

static bool wl_rad_is_ext(uint8_t W, uint64_t r) {
    if (W < 3u) return false;
    uint64_t m = wl_mask_w(W);
    uint64_t v = r & m;
    return v >= (1ULL << (W - 1u)) && v <= m - 2ULL;
}

uint64_t sbp_n07_cx_spiral_step(uint8_t Wr, uint8_t Wt, uint64_t w) {
    return sbp_wline_add((uint8_t)(Wr + Wt), 0ULL, w, 1ULL);
}

uint64_t sbp_n07_cx_gray_recip(uint8_t Wr, uint8_t Wt, uint64_t g) {
    uint8_t W = (uint8_t)(Wr + Wt);
    if (W < 1u) return 0ULL;
    return (g & wl_mask_w(W)) ^ (1ULL << (W - 1u));
}

bool sbp_n07_cx_is_disk(uint8_t Wr, uint8_t Wt, uint64_t w) {
    uint64_t r = (Wt >= 64u) ? 0ULL : ((w & wl_mask_w((uint8_t)(Wr + Wt))) >> Wt);
    return wl_rad_is_disk(Wr, r);
}

bool sbp_n07_cx_is_exterior(uint8_t Wr, uint8_t Wt, uint64_t w) {
    uint64_t r = (Wt >= 64u) ? 0ULL : ((w & wl_mask_w((uint8_t)(Wr + Wt))) >> Wt);
    return wl_rad_is_ext(Wr, r);
}

bool sbp_n07_cx_is_sentinel(uint8_t Wr, uint8_t Wt, uint64_t w) {
    return !sbp_n07_cx_is_disk(Wr, Wt, w) && !sbp_n07_cx_is_exterior(Wr, Wt, w);
}

/* ========================================================================= */
/* N08: Complete 2-Bit Sentinel Algebra                                      */
/* ========================================================================= */

uint8_t sbp_n08_sent_neg(uint8_t s) { return sbp_sentinel2_neg(s & 3u); }

uint8_t sbp_n08_sent_add(uint8_t a, uint8_t b) {
    uint8_t x = a & 3u, y = b & 3u;
    if (x == 3u || y == 3u) return 3u;
    if (x == 0u) return y;
    if (y == 0u) return x;
    return (x == y) ? x : 3u;
}

uint8_t sbp_n08_sent_mul(uint8_t a, uint8_t b) {
    uint8_t x = a & 3u, y = b & 3u;
    if (x == 3u || y == 3u) return 3u;
    if (x == 0u && y == 0u) return 0u;
    if (x == 0u || y == 0u) return 3u;
    return (x == y) ? 2u : 1u;
}

uint8_t sbp_n08_sent_recip(uint8_t s) {
    uint8_t v = s & 3u;
    if (v == 0u) return 2u;
    if (v == 1u || v == 2u) return 0u;
    return 3u;
}

sbp_word_t sbp_n08_sent_embed(const sbp_format_t *fmt, uint8_t s) {
    switch (s & 3u) {
        case 0u: return sbp_w_zero(fmt);
        case 1u: return sbp_w_make(fmt, fmt->neg_inf);
        case 2u: return sbp_w_make(fmt, fmt->pos_inf);
        default: return sbp_w_nan(fmt);
    }
}

int8_t sbp_n08_sent_project(sbp_word_t w) {
    uint64_t c = w.bits & sbp_fmt_get(w.fmt_id)->mask;
    if (c == sbp_fmt_get(w.fmt_id)->zero) return 0;
    if (c == sbp_fmt_get(w.fmt_id)->neg_inf) return 1;
    if (c == sbp_fmt_get(w.fmt_id)->pos_inf) return 2;
    if (c == sbp_fmt_get(w.fmt_id)->nan) return 3;
    return -1;
}

/* ========================================================================= */
/* N09 / N09a / N09b: Radial Decay, Prime Sieve & Offset Sum                 */
/* ========================================================================= */

sbp_word_t sbp_n09_radial_decay(sbp_word_t log_word, sbp_word_t sn, sbp_word_t sd) {
    if (sbp_w_is_zero(sd) || !sbp_w_is_pos(log_word)) return wl_nan_id(log_word.fmt_id);
    if (sbp_w_cmp(sn, sd) == 0) return sbp_w_recip(log_word);
    if (sbp_w_is_zero(sn)) return wl_one_id(log_word.fmt_id);
    if (sbp_w_cmp(sn, sbp_w_neg(sd)) == 0) return log_word;
    sbp_word_t inv = sbp_w_recip(log_word);
    sbp_word_t one = wl_one_id(inv.fmt_id);
    sbp_word_t d_inv = sbp_w_sub(inv, one);
    sbp_word_t scaled = sbp_w_sdiv(sbp_w_ring_mul(d_inv, sn), sd);
    return sbp_w_add(one, scaled);
}

sbp_word_t sbp_n09a_spf(sbp_word_t n) {
    sbp_word_t step = wl_step_id(n.fmt_id);
    if (!sbp_w_is_pos(n)) return wl_zero_id(n.fmt_id);
    if (sbp_w_cmp(n, step) == 0) return step;
    sbp_word_t d = sbp_w_add(step, step);
    for (int i = 0; i < 512 && sbp_w_cmp(sbp_w_ring_mul(d, d), n) <= 0; i++) {
        if (sbp_w_is_zero(sbp_w_mod_euc(n, d))) return d;
        d = sbp_w_add(d, step);
    }
    return n;
}

bool sbp_n09a_is_prime(sbp_word_t n) {
    sbp_word_t step = wl_step_id(n.fmt_id);
    sbp_word_t two = sbp_w_add(step, step);
    return sbp_w_cmp(n, two) >= 0 && sbp_w_cmp(sbp_n09a_spf(n), n) == 0;
}

bool sbp_n09a_sieve_coprime(const sbp_word_t *primes, size_t len, sbp_word_t n) {
    for (size_t i = 0; i < len; i++) {
        if (sbp_w_is_pos(primes[i]) && sbp_w_is_zero(sbp_w_mod_euc(n, primes[i]))) {
            return false;
        }
    }
    return true;
}

sbp_word_t sbp_n09b_sbp_riemann_sum(const sbp_format_t *fmt, const sbp_word_t *words, size_t len) {
    sbp_word_t acc = sbp_w_zero(fmt);
    for (size_t i = 0; i < len; i++) acc = sbp_w_add(acc, words[i]);
    return acc;
}

/* ========================================================================= */
/* N10: Phase Oscillation Line (SBP radial word + phase word)                */
/* ========================================================================= */

sbp_vec2_t sbp_n10_phase_osc_polar(const sbp_format_t *fmt, sbp_word_t rho_disp,
                                   sbp_word_t sn, sbp_word_t sd, sbp_word_t tn, sbp_word_t td) {
    sbp_word_t dr = sbp_w_is_zero(sd) ? sbp_w_zero(fmt) : sbp_w_sdiv(sbp_w_ring_mul(rho_disp, sn), sd);
    sbp_word_t dt = sbp_w_is_zero(td) ? sbp_w_zero(fmt) : sbp_w_sdiv(sbp_w_ring_mul(rho_disp, tn), td);
    sbp_vec2_t out = { sbp_w_sub(sbp_w_one(fmt), dr), sbp_w_neg(dt) };
    return out;
}

/* ========================================================================= */
/* N11: Gaussian Line                                                        */
/* ========================================================================= */

sbp_word_t sbp_n11_gauss_kernel(sbp_word_t t_num, sbp_word_t t_den, sbp_word_t d) {
    if (sbp_w_is_zero(t_den)) return wl_nan_id(t_num.fmt_id);
    sbp_word_t d2 = sbp_w_ring_mul(d, d);
    sbp_word_t step_d = sbp_w_ring_mul(d2, wl_from_step_id(t_num.fmt_id, (int64_t)sbp_fmt_get(t_num.fmt_id)->rdx));
    sbp_word_t scaled = sbp_w_sdiv(sbp_w_ring_mul(t_num, step_d), t_den);
    return sbp_w_sub(wl_one_id(t_num.fmt_id), scaled);
}

sbp_rat_t sbp_n11_gauss_time_mirror(sbp_word_t t_num, sbp_word_t t_den) {
    sbp_rat_t r = { t_den, t_num };
    return r;
}

/* ========================================================================= */
/* N12: Quadratic Line                                                       */
/* ========================================================================= */

sbp_word_t sbp_n12_qleg_neg_one(sbp_word_t p) {
    sbp_word_t step = wl_step_id(p.fmt_id);
    sbp_word_t two = sbp_w_add(step, step);
    if (sbp_w_cmp(p, two) <= 0 || sbp_w_is_zero(sbp_w_mod_euc(p, two))) {
        return wl_zero_id(p.fmt_id);
    }
    sbp_word_t half_pm1 = sbp_w_divmod(sbp_w_sub(p, step), two).q;
    return sbp_w_is_zero(sbp_w_mod_euc(half_pm1, two))
        ? wl_one_id(p.fmt_id) : wl_neg_one_id(p.fmt_id);
}

sbp_word_t sbp_n12_binom(sbp_word_t n, sbp_word_t k) {
    sbp_word_t step = wl_step_id(n.fmt_id);
    if (sbp_w_is_neg(k) || sbp_w_cmp(k, n) > 0) return wl_zero_id(n.fmt_id);
    sbp_word_t nk = sbp_w_sub(n, k);
    if (sbp_w_cmp(k, nk) > 0) k = nk;
    sbp_word_t res = step;
    sbp_word_t i = wl_zero_id(n.fmt_id);
    for (int iter = 0; iter < 512 && sbp_w_cmp(i, k) < 0; iter++) {
        res = sbp_w_ring_mul(res, sbp_w_sub(n, i));
        i = sbp_w_add(i, step);
        res = sbp_w_divmod(res, i).q;
    }
    return res;
}

/* ========================================================================= */
/* N13 / N13a-N13f: Signed Kuttaka, GCF, Pade, Cubic & d-Tuple, Coprime Lift */
/* ========================================================================= */

sbp_word_t sbp_n13_sdiv(sbp_word_t a, sbp_word_t b) { return sbp_w_sdiv(a, b); }
sbp_word_t sbp_n13_srem(sbp_word_t a, sbp_word_t b) { return sbp_w_srem(a, b); }

sbp_mat2_t sbp_n13_mat2_mul(sbp_mat2_t A, sbp_mat2_t B) {
    sbp_mat2_t C = {
        sbp_w_add(sbp_w_mul(A.m11, B.m11), sbp_w_mul(A.m12, B.m21)),
        sbp_w_add(sbp_w_mul(A.m11, B.m12), sbp_w_mul(A.m12, B.m22)),
        sbp_w_add(sbp_w_mul(A.m21, B.m11), sbp_w_mul(A.m22, B.m21)),
        sbp_w_add(sbp_w_mul(A.m21, B.m12), sbp_w_mul(A.m22, B.m22))
    };
    return C;
}

sbp_word_t sbp_n13_mat2_det(sbp_mat2_t A) {
    return sbp_w_sub(sbp_w_mul(A.m11, A.m22), sbp_w_mul(A.m12, A.m21));
}

sbp_word_t sbp_n13_mat2_trace(sbp_mat2_t A) {
    return sbp_w_add(A.m11, A.m22);
}

sbp_mat2_t sbp_n13_kuttaka_mat(sbp_word_t q) {
    sbp_mat2_t M = { wl_zero_id(q.fmt_id), wl_one_id(q.fmt_id), wl_one_id(q.fmt_id), sbp_w_neg(q) };
    return M;
}

sbp_word_t sbp_n13_mat2_euler_poly(sbp_mat2_t A, sbp_word_t z) {
    sbp_word_t one = wl_one_id(z.fmt_id);
    sbp_word_t t = sbp_w_mul(sbp_n13_mat2_trace(A), z);
    sbp_word_t d = sbp_w_mul(sbp_n13_mat2_det(A), sbp_w_mul(z, z));
    return sbp_w_add(sbp_w_sub(one, t), d);
}

sbp_rat_t sbp_n13b_gcf_eval(const sbp_word_t *a, const sbp_word_t *b, size_t k) {
    sbp_word_t p0 = b[0], q0 = wl_one_id(b[0].fmt_id);
    if (k == 0) { sbp_rat_t r = { p0, q0 }; return r; }
    sbp_word_t p1 = sbp_w_add(sbp_w_mul(b[1], p0), a[1]);
    sbp_word_t q1 = b[1];
    for (size_t j = 2; j <= k; j++) {
        sbp_word_t pn = sbp_w_add(sbp_w_mul(b[j], p1), sbp_w_mul(a[j], p0));
        sbp_word_t qn = sbp_w_add(sbp_w_mul(b[j], q1), sbp_w_mul(a[j], q0));
        p0 = p1; q0 = q1;
        p1 = pn; q1 = qn;
    }
    sbp_rat_t r = { p1, q1 };
    return r;
}

sbp_rat_t sbp_n13c_ram_exp_pade(sbp_word_t u, sbp_word_t v, size_t k) {
    sbp_word_t p0 = wl_one_id(u.fmt_id), q0 = wl_zero_id(u.fmt_id);
    sbp_word_t p1 = sbp_w_scale_nat(v, 2ULL), q1 = wl_one_id(u.fmt_id);
    sbp_word_t aj = sbp_w_mul(u, u);
    for (size_t j = 1; j <= k; j++) {
        sbp_word_t bj = sbp_w_scale_nat(v, (uint64_t)(4u * j + 2u));
        sbp_word_t pn = sbp_w_add(sbp_w_mul(bj, p1), sbp_w_mul(aj, p0));
        sbp_word_t qn = sbp_w_add(sbp_w_mul(bj, q1), sbp_w_mul(aj, q0));
        p0 = p1; q0 = q1;
        p1 = pn; q1 = qn;
    }
    sbp_word_t uq = sbp_w_mul(u, q1);
    sbp_rat_t r = { sbp_w_add(p1, uq), sbp_w_sub(p1, uq) };
    return r;
}

sbp_triple_t sbp_n13d_cubic_kuttaka_step(sbp_word_t a, sbp_word_t b, sbp_word_t c) {
    if (sbp_w_is_zero(c)) {
        sbp_triple_t t = { a, b, wl_zero_id(c.fmt_id) };
        return t;
    }
    sbp_word_t q2 = sbp_w_is_zero(b) ? wl_zero_id(b.fmt_id) : sbp_w_sdiv(a, b);
    sbp_word_t r2 = sbp_w_sub(a, sbp_w_ring_mul(q2, b));
    sbp_triple_t t = { b, c, sbp_w_srem(r2, c) };
    return t;
}

sbp_word_t sbp_n13d_padovan(const sbp_format_t *fmt, size_t k) {
    sbp_word_t step = sbp_w_step(fmt);
    if (k <= 2) return step;
    sbp_word_t p0 = step, p1 = step, p2 = step;
    for (size_t i = 3; i <= k; i++) {
        sbp_word_t pn = sbp_w_add(p0, p1);
        p0 = p1; p1 = p2; p2 = pn;
    }
    return p2;
}

void sbp_n13e_dtuple_step(sbp_word_t *t, size_t d) {
    if (d < 2 || sbp_w_is_zero(t[d - 1])) return;
    sbp_word_t rem = t[0];
    for (size_t i = 1; i + 1 < d; i++) {
        if (!sbp_w_is_zero(t[i])) {
            rem = sbp_w_sub(rem, sbp_w_ring_mul(sbp_w_sdiv(rem, t[i]), t[i]));
        }
    }
    sbp_word_t r_new = sbp_w_srem(rem, t[d - 1]);
    for (size_t i = 0; i + 1 < d; i++) t[i] = t[i + 1];
    t[d - 1] = r_new;
}

sbp_word_t sbp_n13f_coprime_part(sbp_word_t f, sbp_word_t M) {
    if (!sbp_w_is_pos(M) || !sbp_w_is_pos(f)) return wl_zero_id(M.fmt_id);
    sbp_word_t step = wl_step_id(M.fmt_id);
    sbp_word_t r = M;
    for (int i = 0; i < 64; i++) {
        sbp_word_t g = sbp_w_gcd(r, f);
        if (sbp_w_cmp(g, step) <= 0) break;
        r = sbp_w_divmod(r, g).q;
    }
    return r;
}

sbp_word_t sbp_n13f_coprime_lift(sbp_word_t n, sbp_word_t f, sbp_word_t M) {
    if (!sbp_w_is_pos(f) || !sbp_w_is_pos(M)) return wl_zero_id(f.fmt_id);
    sbp_word_t step = wl_step_id(f.fmt_id);
    sbp_word_t m_cop = sbp_n13f_coprime_part(f, M);
    sbp_word_t n0 = sbp_w_mod_euc(n, f);
    if (sbp_w_cmp(m_cop, step) <= 0) return n0;
    sbp_word_t inv;
    if (!sbp_w_mod_inverse(f, m_cop, &inv)) return n0;
    sbp_word_t k = sbp_w_mod_euc(sbp_w_ring_mul(sbp_w_sub(step, n0), inv), m_cop);
    return sbp_w_add(n0, sbp_w_ring_mul(f, k));
}

/* ========================================================================= */
/* N14: Divisor Convolution Line                                             */
/* ========================================================================= */

sbp_word_t sbp_n14_divisor_count(sbp_word_t n) {
    if (!sbp_w_is_pos(n)) return wl_zero_id(n.fmt_id);
    sbp_word_t step = wl_step_id(n.fmt_id);
    sbp_word_t two = sbp_w_add(step, step);
    sbp_word_t cnt = wl_zero_id(n.fmt_id);
    sbp_word_t d = step;
    for (int i = 0; i < 512 && sbp_w_cmp(sbp_w_ring_mul(d, d), n) <= 0; i++) {
        sbp_wdiv_t dm = sbp_w_divmod(n, d);
        if (sbp_w_is_zero(dm.r)) {
            cnt = sbp_w_add(cnt, sbp_w_cmp(dm.q, d) == 0 ? step : two);
        }
        d = sbp_w_add(d, step);
    }
    return cnt;
}

sbp_word_t sbp_n14_divisor_sum(sbp_word_t n) {
    if (!sbp_w_is_pos(n)) return wl_zero_id(n.fmt_id);
    sbp_word_t step = wl_step_id(n.fmt_id);
    sbp_word_t sum = wl_zero_id(n.fmt_id);
    sbp_word_t d = step;
    for (int i = 0; i < 512 && sbp_w_cmp(sbp_w_ring_mul(d, d), n) <= 0; i++) {
        sbp_wdiv_t dm = sbp_w_divmod(n, d);
        if (sbp_w_is_zero(dm.r)) {
            sum = sbp_w_add(sum, d);
            if (sbp_w_cmp(dm.q, d) != 0) sum = sbp_w_add(sum, dm.q);
        }
        d = sbp_w_add(d, step);
    }
    return sum;
}

/* ========================================================================= */
/* N15: Von Mangoldt & Chebyshev Line                                        */
/* ========================================================================= */

sbp_word_t sbp_n15_chebyshev_lcm(sbp_word_t X) {
    sbp_word_t step = wl_step_id(X.fmt_id);
    sbp_word_t res = step;
    sbp_word_t i = sbp_w_add(step, step);
    for (int iter = 0; iter < 512 && sbp_w_cmp(i, X) <= 0; iter++) {
        sbp_word_t g = sbp_w_gcd(res, i);
        res = sbp_w_ring_mul(sbp_w_divmod(res, g).q, i);
        i = sbp_w_add(i, step);
    }
    return res;
}

sbp_word_t sbp_n15_chebyshev_theta_primorial(sbp_word_t X) {
    sbp_word_t step = wl_step_id(X.fmt_id);
    sbp_word_t res = step;
    sbp_word_t i = sbp_w_add(step, step);
    for (int iter = 0; iter < 512 && sbp_w_cmp(i, X) <= 0; iter++) {
        if (sbp_n09a_is_prime(i)) res = sbp_w_ring_mul(res, i);
        i = sbp_w_add(i, step);
    }
    return res;
}

sbp_word_t sbp_n15_von_mangoldt_sbp(sbp_word_t base_log_word, sbp_word_t n) {
    sbp_word_t step = wl_step_id(n.fmt_id);
    return (sbp_w_cmp(wl_von_mangoldt_base(n), step) > 0)
        ? base_log_word : wl_one_id(base_log_word.fmt_id);
}

/* ========================================================================= */
/* N16: Radical Line                                                         */
/* ========================================================================= */

bool sbp_n16_is_squarefree(sbp_word_t n) {
    return sbp_w_is_pos(n) && sbp_w_cmp(wl_radical(n), n) == 0;
}

sbp_word_t sbp_n16_rad_product(sbp_word_t a, sbp_word_t b, sbp_word_t c) {
    sbp_word_t step = wl_step_id(a.fmt_id);
    if (!sbp_w_is_pos(a) || !sbp_w_is_pos(b) || !sbp_w_is_pos(c)) return step;
    sbp_word_t r1 = wl_radical(a);
    sbp_word_t r12 = sbp_w_ring_mul(r1, wl_radical(sbp_n13f_coprime_part(r1, b)));
    return sbp_w_ring_mul(r12, wl_radical(sbp_n13f_coprime_part(r12, c)));
}

/* ========================================================================= */
/* N17 / N17a: Lattice Covolume & Hecke Neighbours                           */
/* ========================================================================= */

sbp_metric2_t sbp_n17a_mat2_gram(sbp_mat2_t A) {
    sbp_metric2_t g = {
        sbp_w_add(sbp_w_mul(A.m11, A.m11), sbp_w_mul(A.m21, A.m21)),
        sbp_w_add(sbp_w_mul(A.m11, A.m12), sbp_w_mul(A.m21, A.m22)),
        sbp_w_add(sbp_w_mul(A.m12, A.m12), sbp_w_mul(A.m22, A.m22))
    };
    return g;
}

sbp_mat2_t sbp_n17a_lat_adj(sbp_mat2_t A) {
    sbp_mat2_t adj = { A.m22, sbp_w_neg(A.m12), sbp_w_neg(A.m21), A.m11 };
    return adj;
}

sbp_mat2_t sbp_n17a_hecke_neighbour(sbp_word_t p, sbp_word_t idx) {
    if (sbp_w_is_zero(idx)) {
        sbp_mat2_t m = { p, wl_zero_id(p.fmt_id), wl_zero_id(p.fmt_id), wl_one_id(p.fmt_id) };
        return m;
    }
    sbp_mat2_t m = { wl_one_id(p.fmt_id), sbp_w_sub(idx, wl_step_id(idx.fmt_id)), wl_zero_id(p.fmt_id), p };
    return m;
}

/* ========================================================================= */
/* N18: Liouville Line                                                       */
/* ========================================================================= */

sbp_word_t sbp_n18_geom_sum(size_t n_steps, sbp_word_t x, sbp_word_t y) {
    sbp_word_t sum = wl_zero_id(x.fmt_id);
    sbp_word_t ypow = wl_one_id(x.fmt_id);
    for (size_t i = 0; i < n_steps; i++) {
        sum = sbp_w_add(sbp_w_mul(sum, x), ypow);
        ypow = sbp_w_mul(ypow, y);
    }
    return sum;
}

sbp_word_t sbp_n18_quad_eval_hom(sbp_word_t a, sbp_word_t b, sbp_word_t c, sbp_word_t p, sbp_word_t q) {
    sbp_word_t t1 = sbp_w_mul(a, sbp_w_mul(p, p));
    sbp_word_t t2 = sbp_w_mul(b, sbp_w_mul(p, q));
    sbp_word_t t3 = sbp_w_mul(c, sbp_w_mul(q, q));
    return sbp_w_add(sbp_w_add(t1, t2), t3);
}

/* ========================================================================= */
/* N19: Residue & Hensel Lifting Line                                        */
/* ========================================================================= */

sbp_word_t sbp_n19_frob_pow(sbp_word_t p, sbp_word_t a, sbp_word_t m) {
    return sbp_w_ring_pow_mod(a, p, m);
}

sbp_word_t sbp_n19_hensel_inv_step(sbp_word_t a, sbp_word_t u, sbp_word_t m_sq) {
    sbp_word_t step = wl_step_id(a.fmt_id);
    sbp_word_t two = sbp_w_add(step, step);
    return sbp_w_mod_euc(sbp_w_ring_mul(u, sbp_w_sub(two, sbp_w_ring_mul(a, u))), m_sq);
}

sbp_word_t sbp_n19_hensel_sqrt_step(sbp_word_t D, sbp_word_t x, sbp_word_t u, sbp_word_t m_sq) {
    sbp_word_t diff = sbp_w_sub(sbp_w_ring_mul(x, x), D);
    return sbp_w_mod_euc(sbp_w_sub(x, sbp_w_ring_mul(diff, u)), m_sq);
}

/* ========================================================================= */
/* N20 / N20a: Affine Cocycle & Bloch-Kato Cohomology Line                   */
/* ========================================================================= */

sbp_mat2_t sbp_n20_affine_mat(sbp_word_t a, sbp_word_t b) {
    sbp_mat2_t M = { a, b, wl_zero_id(a.fmt_id), wl_one_id(a.fmt_id) };
    return M;
}

sbp_word_t sbp_n20_coboundary(sbp_word_t m, sbp_word_t chi_g, sbp_word_t u) {
    sbp_word_t step = wl_step_id(m.fmt_id);
    return sbp_w_mod_euc(sbp_w_ring_mul(sbp_w_sub(chi_g, step), u), m);
}

sbp_word_t sbp_n20a_cup_1_1(sbp_word_t m, sbp_word_t chi2_g, sbp_word_t c1_g, sbp_word_t c2_h) {
    return sbp_w_mod_euc(sbp_w_ring_mul(sbp_w_ring_mul(c1_g, chi2_g), c2_h), m);
}

sbp_word_t sbp_n20a_norm_sum(sbp_word_t m, sbp_word_t chi_g, size_t n_steps) {
    if (!sbp_w_is_pos(m)) return wl_zero_id(m.fmt_id);
    sbp_word_t step = wl_step_id(m.fmt_id);
    sbp_word_t acc = wl_zero_id(m.fmt_id);
    sbp_word_t pw = sbp_w_mod_euc(step, m);
    sbp_word_t ch = sbp_w_mod_euc(chi_g, m);
    for (size_t i = 0; i < n_steps; i++) {
        acc = sbp_w_mod_euc(sbp_w_add(acc, pw), m);
        pw = sbp_w_ring_mul_mod(pw, ch, m);
    }
    return acc;
}

/* ========================================================================= */
/* N21 / N21a: Eisenstein & Norm-Parity Line                                 */
/* ========================================================================= */

sbp_word_t sbp_n21_sigma_pow(uint32_t k, sbp_word_t n) {
    if (!sbp_w_is_pos(n)) return wl_zero_id(n.fmt_id);
    sbp_word_t step = wl_step_id(n.fmt_id);
    sbp_word_t sum = wl_zero_id(n.fmt_id);
    sbp_word_t d = step;
    for (int i = 0; i < 512 && sbp_w_cmp(sbp_w_ring_mul(d, d), n) <= 0; i++) {
        sbp_wdiv_t dm = sbp_w_divmod(n, d);
        if (sbp_w_is_zero(dm.r)) {
            sum = sbp_w_add(sum, sbp_w_ring_pow(d, k));
            if (sbp_w_cmp(dm.q, d) != 0) sum = sbp_w_add(sum, sbp_w_ring_pow(dm.q, k));
        }
        d = sbp_w_add(d, step);
    }
    return sum;
}

sbp_word_t sbp_n21_uhp_cusp_steps(sbp_word_t p, sbp_word_t q) {
    sbp_word_t step = wl_step_id(p.fmt_id);
    sbp_word_t steps = wl_zero_id(p.fmt_id);
    for (int i = 0; i < 128 && !sbp_w_is_zero(q); i++) {
        sbp_word_t r = sbp_w_srem(p, q);
        p = q;
        q = r;
        steps = sbp_w_add(steps, step);
    }
    return steps;
}

sbp_eis_t sbp_n21a_eis_mul(sbp_eis_t x, sbp_eis_t y) {
    sbp_eis_t z = {
        sbp_w_sub(sbp_w_mul(x.a, y.a), sbp_w_mul(x.b, y.b)),
        sbp_w_sub(sbp_w_add(sbp_w_mul(x.a, y.b), sbp_w_mul(x.b, y.a)), sbp_w_mul(x.b, y.b))
    };
    return z;
}

sbp_eis_t sbp_n21a_eis_conj(sbp_eis_t x) {
    sbp_eis_t z = { sbp_w_sub(x.a, x.b), sbp_w_neg(x.b) };
    return z;
}

bool sbp_n21a_eis_is_unit(sbp_eis_t x) {
    sbp_word_t norm = sbp_w_add(sbp_w_sub(sbp_w_mul(x.a, x.a), sbp_w_mul(x.a, x.b)), sbp_w_mul(x.b, x.b));
    return sbp_w_cmp(norm, wl_one_id(x.a.fmt_id)) == 0;
}

sbp_vec2_t sbp_n21a_eis_parity_fwd(sbp_eis_parity_t p) {
    sbp_word_t v2 = sbp_w_add(p.j, p.j);
    if (p.odd) v2 = sbp_w_add(v2, wl_step_id(p.i.fmt_id));
    sbp_vec2_t v = { sbp_w_add(p.i, p.j), v2 };
    return v;
}

sbp_eis_parity_t sbp_n21a_eis_parity_inv(sbp_word_t x, sbp_word_t y) {
    sbp_word_t step = wl_step_id(x.fmt_id);
    sbp_word_t two = sbp_w_add(step, step);
    sbp_wdiv_t dm = sbp_w_divmod(y, two);
    sbp_eis_parity_t p = { sbp_w_sub(x, dm.q), dm.q, !sbp_w_is_zero(dm.r) };
    return p;
}

/* ========================================================================= */
/* N22: Walsh-Hadamard Line                                                  */
/* ========================================================================= */

sbp_word_t sbp_n22_walsh_char(sbp_word_t k, sbp_word_t x) {
    uint64_t v = (k.bits & x.bits) & sbp_fmt_get(k.fmt_id)->mask;
    return (__builtin_popcountll(v) & 1) ? wl_neg_one_id(k.fmt_id) : wl_one_id(k.fmt_id);
}

sbp_word_t sbp_n22_hadamard_sequency(sbp_word_t k, sbp_word_t x) {
    return sbp_n22_walsh_char(sbp_w_make_id(k.fmt_id, sbp_gray_encode(k.bits & sbp_fmt_get(k.fmt_id)->mask)), x);
}

/* ========================================================================= */
/* N23: Idele Norm Line                                                      */
/* ========================================================================= */

sbp_word_t sbp_n23_idele_norm(sbp_word_t arch, const sbp_word_t *fin_words, size_t len) {
    sbp_word_t prod = wl_one_id(arch.fmt_id);
    for (size_t i = 0; i < len; i++) prod = sbp_w_mul(prod, fin_words[i]);
    return sbp_w_div(arch, prod);
}

sbp_word_t sbp_n23_idele_inv(sbp_word_t a) { return sbp_w_recip(a); }

/* ========================================================================= */
/* N24: Explicit Spectral Line                                               */
/* ========================================================================= */

sbp_vec2_t sbp_n24_spec_mirror(sbp_word_t m, sbp_word_t t, sbp_word_t sigma) {
    sbp_vec2_t v = { t, sbp_w_sub(sbp_w_add(m, m), sigma) };
    return v;
}

sbp_word_t sbp_n24_spec_quad_sum(const sbp_format_t *fmt, const sbp_word_t *cs, size_t len) {
    sbp_word_t acc = sbp_w_zero(fmt);
    for (size_t i = 0; i < len; i++) acc = sbp_w_add(acc, sbp_w_mul(cs[i], cs[i]));
    return acc;
}

sbp_word_t sbp_n24_idele_even(sbp_word_t w) { return sbp_w_add(w, sbp_w_neg(w)); }

/* ========================================================================= */
/* N25: Log-Deriv Ray Line                                                   */
/* ========================================================================= */

sbp_word_t sbp_n25_ray_norm2(sbp_word_t lr, sbp_word_t li) {
    return sbp_w_add(sbp_w_mul(lr, lr), sbp_w_mul(li, li));
}

sbp_word_t sbp_n25_abel_sum_parts(const sbp_format_t *fmt, const sbp_word_t *a, const sbp_word_t *w, size_t len) {
    if (len == 0) return sbp_w_zero(fmt);
    sbp_word_t A = sbp_w_zero(fmt);
    sbp_word_t acc = sbp_w_zero(fmt);
    for (size_t k = 0; k + 1 < len; k++) {
        A = sbp_w_add(A, a[k]);
        acc = sbp_w_add(acc, sbp_w_mul(A, sbp_w_sub(w[k], w[k + 1])));
    }
    A = sbp_w_add(A, a[len - 1]);
    return sbp_w_add(acc, sbp_w_mul(A, w[len - 1]));
}

/* ========================================================================= */
/* N26: Complex Primitive Dirichlet Character Line (chi5)                    */
/* ========================================================================= */

sbp_chi5_polar_t sbp_n26_chi5_polar(uint8_t Wt, sbp_word_t n) {
    sbp_word_t step = wl_step_id(n.fmt_id);
    sbp_word_t w1 = step;
    sbp_word_t w2 = sbp_w_add(w1, step);
    sbp_word_t w3 = sbp_w_add(w2, step);
    sbp_word_t w5 = sbp_w_add(w3, w2);
    sbp_word_t r = sbp_w_mod_euc(n, w5);
    sbp_chi5_polar_t out = { false, 0ULL };
    if (sbp_w_is_zero(r)) { out.is_zero = true; return out; }
    if (Wt < 2u) return out;
    uint64_t q = 1ULL << (Wt - 2u);
    if (sbp_w_cmp(r, w1) == 0) out.theta = 0ULL;
    else if (sbp_w_cmp(r, w2) == 0) out.theta = q;
    else if (sbp_w_cmp(r, w3) == 0) out.theta = 3ULL * q;
    else out.theta = 2ULL * q;
    return out;
}

sbp_chi5_reim_t sbp_n26_chi5_reim(sbp_word_t n) {
    sbp_word_t step = wl_step_id(n.fmt_id);
    sbp_word_t w1 = step;
    sbp_word_t w2 = sbp_w_add(w1, step);
    sbp_word_t w3 = sbp_w_add(w2, step);
    sbp_word_t w5 = sbp_w_add(w3, w2);
    sbp_word_t r = sbp_w_mod_euc(n, w5);
    sbp_word_t z = wl_zero_id(n.fmt_id);
    sbp_word_t o = wl_one_id(n.fmt_id);
    sbp_word_t no = wl_neg_one_id(n.fmt_id);
    if (sbp_w_cmp(r, w1) == 0) { sbp_chi5_reim_t c = { o, z }; return c; }
    if (sbp_w_cmp(r, w2) == 0) { sbp_chi5_reim_t c = { z, o }; return c; }
    if (sbp_w_cmp(r, w3) == 0) { sbp_chi5_reim_t c = { z, no }; return c; }
    if (sbp_w_is_zero(r))      { sbp_chi5_reim_t c = { z, z }; return c; }
    sbp_chi5_reim_t c = { no, z };
    return c;
}

sbp_vec2_t sbp_n26_chi5_partial_sum(sbp_word_t N) {
    sbp_word_t step = wl_step_id(N.fmt_id);
    sbp_word_t sr = wl_zero_id(N.fmt_id);
    sbp_word_t si = wl_zero_id(N.fmt_id);
    sbp_word_t k = step;
    for (int i = 0; i < 512 && sbp_w_cmp(k, N) <= 0; i++) {
        sbp_chi5_reim_t c = sbp_n26_chi5_reim(k);
        sr = sbp_w_add(sr, c.re);
        si = sbp_w_add(si, c.im);
        k = sbp_w_add(k, step);
    }
    sbp_vec2_t v = { sr, si };
    return v;
}

/* ========================================================================= */
/* N27: Rebase Integral Line                                                 */
/* ========================================================================= */

sbp_word_t sbp_n27_disc_diff(const sbp_word_t *xs, size_t len, size_t i) {
    if (i + 1 >= len) return (len > 0) ? wl_zero_id(xs[0].fmt_id) : wl_zero_id((uint16_t)SBP_8);
    return sbp_w_sub(xs[i + 1], xs[i]);
}

sbp_rat_t sbp_n27_cayley_u(sbp_word_t a, sbp_word_t b) {
    sbp_rat_t r = { sbp_w_sub(b, a), sbp_w_add(b, a) };
    return r;
}

/* ========================================================================= */
/* N28 / N28a / N28b: Hyperbolic, Pell & Ramanujan Atanh/Ln CF Line          */
/* ========================================================================= */

sbp_word_t sbp_n28_pell_norm(sbp_word_t D, sbp_word_t p, sbp_word_t q) {
    return sbp_w_sub(sbp_w_mul(p, p), sbp_w_mul(D, sbp_w_mul(q, q)));
}

sbp_vec2_t sbp_n28_pell_mul(sbp_word_t D, sbp_word_t p1, sbp_word_t q1, sbp_word_t p2, sbp_word_t q2) {
    sbp_vec2_t v = {
        sbp_w_add(sbp_w_mul(p1, p2), sbp_w_mul(D, sbp_w_mul(q1, q2))),
        sbp_w_add(sbp_w_mul(p1, q2), sbp_w_mul(q1, p2))
    };
    return v;
}

sbp_word_t sbp_n28_sinh_offset(sbp_word_t w) {
    return sbp_w_sub(w, sbp_w_recip(w));
}

sbp_rat_t sbp_n28_lambert_tanh_cf(sbp_word_t u, sbp_word_t v, size_t k) {
    sbp_word_t p0 = wl_one_id(u.fmt_id), q0 = wl_zero_id(u.fmt_id);
    sbp_word_t p1 = v, q1 = wl_one_id(u.fmt_id);
    sbp_word_t aj = sbp_w_mul(u, u);
    for (size_t j = 1; j <= k; j++) {
        sbp_word_t bj = sbp_w_scale_nat(v, (uint64_t)(2u * j + 1u));
        sbp_word_t pn = sbp_w_add(sbp_w_mul(bj, p1), sbp_w_mul(aj, p0));
        sbp_word_t qn = sbp_w_add(sbp_w_mul(bj, q1), sbp_w_mul(aj, q0));
        p0 = p1; q0 = q1;
        p1 = pn; q1 = qn;
    }
    sbp_rat_t r = { sbp_w_mul(u, q1), p1 };
    return r;
}

static sbp_rat_t wl_ram_atanh_pq(sbp_word_t a, sbp_word_t b, size_t k) {
    sbp_word_t p0 = wl_one_id(a.fmt_id), q0 = wl_zero_id(a.fmt_id);
    sbp_word_t p1 = b, q1 = wl_one_id(a.fmt_id);
    sbp_word_t a2 = sbp_w_mul(a, a);
    for (size_t j = 1; j <= k; j++) {
        sbp_word_t bj = sbp_w_scale_nat(b, (uint64_t)(2u * j + 1u));
        sbp_word_t aj = sbp_w_neg(sbp_w_scale_nat(a2, (uint64_t)(j * j)));
        sbp_word_t pn = sbp_w_add(sbp_w_mul(bj, p1), sbp_w_mul(aj, p0));
        sbp_word_t qn = sbp_w_add(sbp_w_mul(bj, q1), sbp_w_mul(aj, q0));
        p0 = p1; q0 = q1;
        p1 = pn; q1 = qn;
    }
    sbp_rat_t pq = { p1, q1 };
    return pq;
}

sbp_rat_t sbp_n28b_ram_atanh_cf(sbp_word_t a, sbp_word_t b, size_t k) {
    sbp_rat_t pq = wl_ram_atanh_pq(a, b, k);
    sbp_rat_t r = { sbp_w_mul(b, pq.den), pq.num };
    return r;
}

sbp_rat_t sbp_n28b_ram_ln_ratio(sbp_word_t A, sbp_word_t B, size_t k) {
    sbp_word_t a = sbp_w_sub(B, A);
    sbp_word_t b = sbp_w_add(B, A);
    sbp_rat_t pq = wl_ram_atanh_pq(a, b, k);
    sbp_rat_t r = { sbp_w_mul(sbp_w_scale_nat(a, 2ULL), pq.den), pq.num };
    return r;
}

/* ========================================================================= */
/* N29: Curve Line                                                           */
/* ========================================================================= */

sbp_triple_t sbp_n29_pythag_triple(sbp_word_t m, sbp_word_t n) {
    sbp_word_t mm = sbp_w_mul(m, m), nn = sbp_w_mul(n, n);
    sbp_triple_t t = { sbp_w_sub(mm, nn), sbp_w_scale_nat(sbp_w_mul(m, n), 2ULL), sbp_w_add(mm, nn) };
    return t;
}

sbp_word_t sbp_n29_curve_genus(sbp_word_t d) {
    sbp_word_t step = wl_step_id(d.fmt_id);
    sbp_word_t two = sbp_w_add(step, step);
    if (sbp_w_cmp(d, step) < 0) return wl_zero_id(d.fmt_id);
    return sbp_w_divmod(sbp_w_ring_mul(sbp_w_sub(d, step), sbp_w_sub(d, two)), two).q;
}

sbp_triple_t sbp_n29_stereo_circle(sbp_word_t p, sbp_word_t q) {
    sbp_word_t pp = sbp_w_mul(p, p), qq = sbp_w_mul(q, q);
    sbp_triple_t t = { sbp_w_sub(qq, pp), sbp_w_scale_nat(sbp_w_mul(p, q), 2ULL), sbp_w_add(qq, pp) };
    return t;
}

sbp_triple_t sbp_n29_stereo_hyp(sbp_word_t p, sbp_word_t q) {
    sbp_word_t pp = sbp_w_mul(p, p), qq = sbp_w_mul(q, q);
    sbp_triple_t t = { sbp_w_add(qq, pp), sbp_w_scale_nat(sbp_w_mul(p, q), 2ULL), sbp_w_sub(qq, pp) };
    return t;
}

/* ========================================================================= */
/* N30 / N30a: Elliptic Curve & Weierstrass Lattice Line                     */
/* ========================================================================= */

sbp_rat_t sbp_n30_ec_j_inv(sbp_word_t A, sbp_word_t B) {
    sbp_word_t a3_4 = sbp_w_scale_nat(sbp_w_mul(sbp_w_mul(A, A), A), 4ULL);
    sbp_rat_t r = {
        sbp_w_scale_nat(a3_4, 1728ULL),
        sbp_w_add(a3_4, sbp_w_scale_nat(sbp_w_mul(B, B), 27ULL))
    };
    return r;
}

bool sbp_n30_ec_on_curve(sbp_word_t A, sbp_word_t B, sbp_word_t x, sbp_word_t y) {
    sbp_word_t lhs = sbp_w_mul(y, y);
    sbp_word_t rhs = sbp_w_add(sbp_w_add(sbp_w_mul(sbp_w_mul(x, x), x), sbp_w_mul(A, x)), B);
    return sbp_w_cmp(lhs, rhs) == 0;
}

sbp_ec_pt_t sbp_n30_ec_add_mod(sbp_word_t p, sbp_word_t A, sbp_ec_pt_t P, sbp_ec_pt_t Q) {
    sbp_word_t z = wl_zero_id(p.fmt_id);
    sbp_ec_pt_t inf = { true, z, z };
    if (P.inf) return Q;
    if (Q.inf) return P;
    sbp_word_t step = wl_step_id(p.fmt_id);
    if (sbp_w_cmp(p, step) <= 0) return inf;
    sbp_word_t x1 = sbp_w_mod_euc(P.x, p);
    sbp_word_t y1 = sbp_w_mod_euc(P.y, p);
    sbp_word_t x2 = sbp_w_mod_euc(Q.x, p);
    sbp_word_t y2 = sbp_w_mod_euc(Q.y, p);
    sbp_word_t num, den, inv;
    if (sbp_w_cmp(x1, x2) == 0) {
        if (sbp_w_is_zero(sbp_w_mod_euc(sbp_w_add(y1, y2), p))) return inf;
        num = sbp_w_mod_euc(sbp_w_add(sbp_w_scale_nat(sbp_w_ring_mul(x1, x1), 3ULL), A), p);
        den = sbp_w_mod_euc(sbp_w_add(y1, y1), p);
    } else {
        num = sbp_w_mod_euc(sbp_w_sub(y2, y1), p);
        den = sbp_w_mod_euc(sbp_w_sub(x2, x1), p);
    }
    if (!sbp_w_mod_inverse(den, p, &inv)) return inf;
    sbp_word_t lam = sbp_w_ring_mul_mod(num, inv, p);
    sbp_word_t x3 = sbp_w_mod_euc(sbp_w_sub(sbp_w_sub(sbp_w_ring_mul(lam, lam), x1), x2), p);
    sbp_word_t y3 = sbp_w_mod_euc(sbp_w_sub(sbp_w_ring_mul(lam, sbp_w_sub(x1, x3)), y1), p);
    sbp_ec_pt_t out = { false, x3, y3 };
    return out;
}

sbp_word_t sbp_n30_agm_geo(sbp_word_t a, sbp_word_t b) {
    if (!sbp_w_is_pos(a) || !sbp_w_is_pos(b)) return wl_nan_id(a.fmt_id);
    sbp_i128 one = (sbp_i128)sbp_fmt_get(a.fmt_id)->one;
    sbp_i128 prod_pos = sbp_line_add(one, (sbp_i128)(a.bits & sbp_fmt_get(a.fmt_id)->mask), (sbp_i128)(b.bits & sbp_fmt_get(b.fmt_id)->mask));
    return sbp_w_make_id(a.fmt_id, (uint64_t)sbp_line_integrate(one, sbp_floor_div(sbp_line_sub(0, prod_pos, one), 2)));
}

sbp_vec2_t sbp_n30a_family_a_curve(sbp_word_t u0, sbp_word_t v0) {
    sbp_word_t uu = sbp_w_mul(u0, u0);
    sbp_vec2_t v = {
        sbp_w_neg(sbp_w_scale_nat(uu, 3ULL)),
        sbp_w_add(sbp_w_mul(v0, v0), sbp_w_scale_nat(sbp_w_mul(uu, u0), 2ULL))
    };
    return v;
}

/* ========================================================================= */
/* N31 / N31a: Shtuka Line                                                   */
/* ========================================================================= */

sbp_word_t sbp_n31_mat2_frob_norm_sq(sbp_mat2_t A) {
    sbp_word_t s1 = sbp_w_add(sbp_w_mul(A.m11, A.m11), sbp_w_mul(A.m12, A.m12));
    sbp_word_t s2 = sbp_w_add(sbp_w_mul(A.m21, A.m21), sbp_w_mul(A.m22, A.m22));
    return sbp_w_add(s1, s2);
}

uint8_t sbp_n31_mat2_rank_mod(sbp_word_t p, sbp_mat2_t A) {
    sbp_word_t step = wl_step_id(p.fmt_id);
    if (sbp_w_cmp(p, step) <= 0) return 0u;
    if (sbp_w_is_zero(sbp_w_mod_euc(A.m11, p)) &&
        sbp_w_is_zero(sbp_w_mod_euc(A.m12, p)) &&
        sbp_w_is_zero(sbp_w_mod_euc(A.m21, p)) &&
        sbp_w_is_zero(sbp_w_mod_euc(A.m22, p))) return 0u;
    sbp_word_t det = sbp_w_sub(sbp_w_ring_mul(A.m11, A.m22), sbp_w_ring_mul(A.m12, A.m21));
    return sbp_w_is_zero(sbp_w_mod_euc(det, p)) ? 1u : 2u;
}

sbp_word_t sbp_n31_mat2_fp_image_size(sbp_word_t p, sbp_mat2_t A) {
    uint8_t r = sbp_n31_mat2_rank_mod(p, A);
    if (r == 0u) return wl_step_id(p.fmt_id);
    if (r == 1u) return p;
    return sbp_w_ring_mul(p, p);
}

/* ========================================================================= */
/* N32: Two-Readings Dual Solver & Mobius DFF Line                           */
/* ========================================================================= */

sbp_word_t sbp_n32_dual_reading_step(sbp_word_t state, sbp_word_t target) {
    return sbp_w_add(state, sbp_w_sub(target, state));
}

sbp_word_t sbp_n32_geo_reading_step(sbp_word_t state, sbp_word_t target) {
    return sbp_w_mul(state, sbp_w_div(target, state));
}

sbp_word_t sbp_n32_lin_solver_step(sbp_word_t mu_num, sbp_word_t mu_den,
                                   sbp_word_t m0, sbp_word_t b, sbp_word_t x) {
    if (sbp_w_is_zero(mu_den)) return x;
    sbp_word_t res_b = sbp_w_sub(b, x);
    sbp_word_t res_m = sbp_w_sub(x, m0);
    sbp_word_t num = sbp_w_mul(sbp_w_sub(mu_den, mu_num),
                               sbp_w_sub(sbp_w_mul(res_b, mu_den), sbp_w_mul(mu_num, res_m)));
    return sbp_w_add(x, sbp_w_div(num, sbp_w_mul(mu_den, mu_den)));
}

sbp_rat_t sbp_n32_mat2_mobius(sbp_mat2_t M, sbp_word_t xn, sbp_word_t xd) {
    sbp_rat_t r = {
        sbp_w_add(sbp_w_mul(M.m11, xn), sbp_w_mul(M.m12, xd)),
        sbp_w_add(sbp_w_mul(M.m21, xn), sbp_w_mul(M.m22, xd))
    };
    return r;
}

sbp_dff_step_t sbp_n32_dff_switch_step(sbp_word_t s, sbp_word_t sth, sbp_word_t m0, sbp_word_t b,
                                       sbp_word_t B, sbp_word_t C, sbp_word_t xn, sbp_word_t xd) {
    if (sbp_w_cmp(s, sth) < 0) {
        sbp_dff_step_t r = {
            sbp_w_add(xn, sbp_w_mul(sbp_w_add(sbp_w_scale_nat(b, 2ULL), m0), xd)),
            sbp_w_scale_nat(xd, 4ULL),
            false
        };
        return r;
    }
    sbp_dff_step_t r = {
        sbp_w_mul(sbp_w_mul(B, C), xd),
        sbp_w_add(xn, sbp_w_mul(C, xd)),
        true
    };
    return r;
}

/* ========================================================================= */
/* N33: Tensor Geometry Line                                                 */
/* ========================================================================= */

bool sbp_n33_m2_pos_def(sbp_metric2_t g) {
    if (!sbp_w_is_pos(g.g11)) return false;
    sbp_word_t det = sbp_w_sub(sbp_w_mul(g.g11, g.g22), sbp_w_mul(g.g12, g.g12));
    return sbp_w_is_pos(det);
}

sbp_word_t sbp_n33_m2_eval(sbp_metric2_t g, sbp_vec2_t v, sbp_vec2_t w) {
    sbp_word_t t1 = sbp_w_mul(sbp_w_mul(g.g11, v.v1), w.v1);
    sbp_word_t t2 = sbp_w_mul(g.g12, sbp_w_add(sbp_w_mul(v.v1, w.v2), sbp_w_mul(v.v2, w.v1)));
    sbp_word_t t3 = sbp_w_mul(sbp_w_mul(g.g22, v.v2), w.v2);
    return sbp_w_add(sbp_w_add(t1, t2), t3);
}

sbp_vec2_t sbp_n33_m2_flat(sbp_metric2_t g, sbp_vec2_t v) {
    sbp_vec2_t out = {
        sbp_w_add(sbp_w_mul(g.g11, v.v1), sbp_w_mul(g.g12, v.v2)),
        sbp_w_add(sbp_w_mul(g.g12, v.v1), sbp_w_mul(g.g22, v.v2))
    };
    return out;
}

sbp_vec2_t sbp_n33_m2_adj_sharp(sbp_metric2_t g, sbp_vec2_t a) {
    sbp_vec2_t out = {
        sbp_w_sub(sbp_w_mul(g.g22, a.v1), sbp_w_mul(g.g12, a.v2)),
        sbp_w_add(sbp_w_neg(sbp_w_mul(g.g12, a.v1)), sbp_w_mul(g.g11, a.v2))
    };
    return out;
}

sbp_word_t sbp_n33_m2_contract_num(sbp_metric2_t g, sbp_metric2_t t) {
    sbp_word_t mid = sbp_w_scale_nat(sbp_w_mul(g.g12, t.g12), 2ULL);
    return sbp_w_add(sbp_w_sub(sbp_w_mul(g.g22, t.g11), mid), sbp_w_mul(g.g11, t.g22));
}

sbp_metric2_t sbp_n33_m2_pullback(sbp_mat2_t J, sbp_metric2_t g) {
    sbp_word_t g11 = sbp_w_add(
        sbp_w_add(sbp_w_mul(g.g11, sbp_w_mul(J.m11, J.m11)),
                  sbp_w_scale_nat(sbp_w_mul(g.g12, sbp_w_mul(J.m11, J.m21)), 2ULL)),
        sbp_w_mul(g.g22, sbp_w_mul(J.m21, J.m21)));
    sbp_word_t cross = sbp_w_add(sbp_w_mul(J.m11, J.m22), sbp_w_mul(J.m12, J.m21));
    sbp_word_t g12 = sbp_w_add(
        sbp_w_add(sbp_w_mul(g.g11, sbp_w_mul(J.m11, J.m12)), sbp_w_mul(g.g12, cross)),
        sbp_w_mul(g.g22, sbp_w_mul(J.m21, J.m22)));
    sbp_word_t g22 = sbp_w_add(
        sbp_w_add(sbp_w_mul(g.g11, sbp_w_mul(J.m12, J.m12)),
                  sbp_w_scale_nat(sbp_w_mul(g.g12, sbp_w_mul(J.m12, J.m22)), 2ULL)),
        sbp_w_mul(g.g22, sbp_w_mul(J.m22, J.m22)));
    sbp_metric2_t out = { g11, g12, g22 };
    return out;
}

sbp_word_t sbp_n33_einstein_4d_trace(sbp_word_t R, sbp_word_t Lambda) {
    return sbp_w_sub(sbp_w_scale_nat(Lambda, 4ULL), R);
}
