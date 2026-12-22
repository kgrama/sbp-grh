/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
/*
 * SBP C11 SDK — Layer 2 (Analytic, Arithmetic & Kuttaka) and Layer 3 (Geometry, Solvers, Tensor & Polyhedron)
 */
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
