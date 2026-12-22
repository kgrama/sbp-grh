//! Layer 2 (N09-N26 analytic/arithmetic cylinders) & Layer 3 (N27-N33, P03e geometry/polyhedron).

use crate::ops::{
    line_add, line_add_mod, line_integrate, line_reflect, line_sub, line_sub_mod, line_sum, mod_euc,
};

// ============================================================================
// LAYER 2: ANALYTIC, ARITHMETIC & KUTTAKA MASTER CYLINDER (N09-N26)
// ============================================================================

pub fn decay_osc_step(
    m_rho: i128,
    n_rho: u128,
    n_theta: u128,
    rho: u64,
    theta: u64,
    d_rho: u64,
    d_theta: u64,
) -> (u64, u64) {
    (
        line_sub_mod(m_rho, n_rho, rho as i128, d_rho as i128),
        line_add_mod(0, n_theta, theta as i128, d_theta as i128),
    )
}

pub fn gauss_radial_defect(m: i128, x: i128) -> i128 {
    let d = x - m;
    d * d
}

pub fn zpow_mod(a: i64, mut k: u64, p: i64) -> i64 {
    let mut base = mod_euc(a as i128, p as u128) as i128;
    let mut res = mod_euc(1, p as u128) as i128;
    let pm = p as i128;
    while k > 0 {
        if (k & 1) == 1 {
            res = (res * base) % pm;
        }
        base = (base * base) % pm;
        k >>= 1;
    }
    res as i64
}

pub fn qleg(p: i64, n: i64) -> i8 {
    let r = mod_euc(n as i128, p as u128) as i64;
    if r == 0 {
        return 0;
    }
    if zpow_mod(r, ((p - 1) / 2) as u64, p) == 1 {
        1
    } else {
        -1
    }
}

pub fn kuttaka_gcd(a: i64, b: i64) -> (i128, i128, i128) {
    let (mut r0, mut r1) = (a as i128, b as i128);
    let (mut s0, mut s1) = (1i128, 0i128);
    let (mut t0, mut t1) = (0i128, 1i128);
    while r1 != 0 {
        let q = (2 * r0 + if r0 >= 0 { r1 } else { -r1 }) / (2 * r1);
        let r2 = r0 - q * r1;
        let s2 = s0 - q * s1;
        let t2 = t0 - q * t1;
        r0 = r1;
        r1 = r2;
        s0 = s1;
        s1 = s2;
        t0 = t1;
        t1 = t2;
    }
    if r0 < 0 {
        r0 = -r0;
        s0 = -s0;
        t0 = -t0;
    }
    (r0, s0, t0)
}

pub fn divisor_conv_qleg(p: i64, n: i64) -> i64 {
    let mut sum = 0i64;
    let mut d = 1i64;
    while (d as i128) * (d as i128) <= (n as i128) {
        if n % d == 0 {
            sum += qleg(p, d) as i64;
            let q = n / d;
            if q != d {
                sum += qleg(p, q) as i64;
            }
        }
        d += 1;
    }
    sum
}

pub fn von_mangoldt_base(mut n: i64) -> i64 {
    if n <= 1 {
        return 1;
    }
    let mut d = 2i64;
    while (d as i128) * (d as i128) <= (n as i128) {
        if n % d == 0 {
            while n % d == 0 {
                n /= d;
            }
            return if n == 1 { d } else { 1 };
        }
        d += 1;
    }
    n
}

pub fn radical(mut n: i64) -> i64 {
    if n <= 1 {
        return 1;
    }
    let mut rad = 1i64;
    let mut d = 2i64;
    while (d as i128) * (d as i128) <= (n as i128) {
        if n % d == 0 {
            rad *= d;
            while n % d == 0 {
                n /= d;
            }
        }
        d += 1;
    }
    if n > 1 {
        rad *= n;
    }
    rad
}

pub fn lattice_covolume2(a: i64, b: i64, c: i64, d: i64) -> i128 {
    ((a as i128) * (d as i128) - (b as i128) * (c as i128)).abs()
}

pub fn mod_inverse(a: i64, m: i64) -> Option<i64> {
    let (g, x, _) = kuttaka_gcd(a, m);
    if g != 1 {
        None
    } else {
        Some(mod_euc(x, m as u128) as i64)
    }
}

pub fn affine_cocycle(m: i128, shift: i128, p: i128) -> i128 {
    line_add(m, p, shift)
}

pub fn eisenstein_norm(a: i64, b: i64) -> i128 {
    let (a, b) = (a as i128, b as i128);
    a * a - a * b + b * b
}

pub fn fwht_inplace(a: &mut [i64]) {
    let n = a.len();
    let mut len = 1;
    while len < n {
        let mut i = 0;
        while i < n {
            for j in 0..len {
                let u = a[i + j];
                let v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
            i += len << 1;
        }
        len <<= 1;
    }
}

pub fn idele_norm_offset(m: i128, vals: &[i64]) -> i128 {
    vals.iter().fold(m, |acc, &v| line_add(m, acc, v as i128))
}

// ============================================================================
// LAYER 3: GEOMETRY, SOLVERS, TENSOR & POLYHEDRON CYLINDERS (N27-N33, P03e)
// ============================================================================

pub fn rebase_integral(p0: i128, drives: &[i64]) -> i128 {
    line_integrate(p0, line_sum(drives))
}

pub fn hyperbolic_pair(m: i128, p: i128) -> (i128, i128, i128) {
    let r = line_reflect(m, p);
    (p, r, line_add(m, p, r))
}

pub fn elliptic_discriminant(a: i64, b: i64) -> i128 {
    let (a, b) = (a as i128, b as i128);
    -16 * (4 * a * a * a + 27 * b * b)
}

pub fn shtuka_frob_char(p: i64, a: i64, b: i64, c: i64, d: i64) -> (i64, i64) {
    (
        mod_euc((a as i128) + (d as i128), p as u128) as i64,
        mod_euc((a as i128) * (d as i128) - (b as i128) * (c as i128), p as u128) as i64,
    )
}

pub fn dual_reading_step(m: i128, state: i128, target: i128) -> (i128, i128) {
    let res = line_sub(m, target, state);
    (line_add(m, state, res), res)
}

pub fn tensor2x2_invariants(g11: i64, g12: i64, g22: i64) -> (i128, i128, i128, i128) {
    let (a, b, c) = (g11 as i128, g12 as i128, g22 as i128);
    (a + c, a * c - b * b, a - c, b)
}

pub fn halfspace_defect(coeffs: &[i64], x: &[i64], rhs: i64) -> i128 {
    let dot: i128 = coeffs
        .iter()
        .zip(x.iter())
        .map(|(&a, &b)| (a as i128) * (b as i128))
        .sum();
    let diff = dot - (rhs as i128);
    if diff > 0 {
        diff
    } else {
        0
    }
}

pub fn polyhedron_ok(half_spaces: &[(&[i64], i64)], x: &[i64]) -> bool {
    half_spaces
        .iter()
        .all(|&(coeffs, rhs)| halfspace_defect(coeffs, x, rhs) == 0)
}
