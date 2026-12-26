// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// 3D Incompressible Navier-Stokes Over a Finite-Span NACA-0012 Wing (Direct Numerical Simulation)
// No potential-flow, thin-airfoil, Euler, or RANS turbulence approximations:
//   du/dt + (u . grad) u = -grad(p) + (1/Re) laplacian(u),   div(u) = 0
// Solved via Chorin fractional-step projection on a 3D Cartesian grid with a
// no-slip NACA-0012 wing immersed-boundary mask (alpha = 8 deg, Re = 100, finite span).
//
// Compares SBP32 (rho, theta) — using SDK sbp_log_offset_add/sub (P00F.vadd),
// sbp_polar_pack/unpack/neg, sbp_convert_offset_format, sbp_scale_format,
// sbp_round_half_away with ZERO float/double conversions inside the step loop —
// against IEEE float and IEEE double (reference).
//
// Note: 28x14x12 = 4,704 cells is a low-Re DNS verification grid suitable for
// single-workstation execution; flight-scale Re=10^6 DNS requires clusters.
//
// Build:
//   gcc -O2 -std=c11 -I sdk/c -c sdk/c/sbp.c -o /tmp/sbp.o
//   gcc -O2 -std=c11 -I sdk/c -c sdk/c/sbp_ieee.c -o /tmp/sbp_ieee.o
//   gcc -O2 -std=c11 -I sdk/c -c sdk/c/sbp_layers23.c -o /tmp/sbp_layers23.o
//   g++ -O2 -std=gnu++20 -I sdk/c /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o \
//       sdk/bench/ns3d_wing_sbp.cpp -o /tmp/ns3d_wing_sbp -lm

#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

extern "C" {
#include "sbp.h"
#include "sbp_simd.h"
}

static constexpr int NX = 28;
static constexpr int NY = 14;
static constexpr int NZ = 12;
static constexpr int NC = NX * NY * NZ;
static constexpr double H = 0.125;          // uniform grid spacing
static constexpr double DT = 0.005;         // explicit time step (CFL + viscous stable)
static constexpr double RE = 100.0;         // chord Reynolds number
static constexpr double NU = 1.0 / RE;      // U_inf = 1, chord = 1
static constexpr double ALPHA_DEG = 8.0;    // angle of attack
static constexpr int N_STEPS = 80;          // T = 0.40
static constexpr int POISSON_ITERS = 24;    // Jacobi projection sweeps per step

static inline int idx3(int i, int j, int k) { return (k * NY + j) * NX + i; }

// Exact NACA-0012 thickness distribution (finite-span wing centered in domain)
static std::vector<uint8_t> build_wing_mask() {
    std::vector<uint8_t> solid(NC, 0);
    const double alpha = ALPHA_DEG * 3.14159265358979323846 / 180.0;
    const double ca = std::cos(alpha), sa = std::sin(alpha);
    const double x0 = 0.75;                 // quarter-chord center in x
    const double y0 = 0.5 * (NY - 1) * H;   // vertical center
    const double z0 = 0.5 * (NZ - 1) * H;   // spanwise center
    const double half_span = 0.38;          // finite span -> genuine 3D tip vortices
    const double chord = 1.0;

    for (int k = 1; k < NZ - 1; ++k) {
        double z = k * H;
        if (std::fabs(z - z0) > half_span) continue;
        for (int j = 1; j < NY - 1; ++j) {
            double y = j * H;
            for (int i = 1; i < NX - 1; ++i) {
                double x = i * H;
                // Rotate into wing body frame (nose down = +alpha)
                double dx = x - x0;
                double dy = y - y0;
                double xc =  dx * ca - dy * sa + 0.25 * chord;
                double yc =  dx * sa + dy * ca;
                if (xc >= 0.0 && xc <= chord) {
                    double xi = xc / chord;
                    double yt = 5.0 * 0.12 * chord *
                                (0.2969 * std::sqrt(xi) - 0.1260 * xi -
                                 0.3516 * xi * xi + 0.2843 * xi * xi * xi -
                                 0.1015 * xi * xi * xi * xi);
                    if (std::fabs(yc) <= yt) {
                        solid[idx3(i, j, k)] = 1;
                    }
                }
            }
        }
    }
    return solid;
}

// Pure real-space SBP (rho, theta) word (same wrapper as export_complex_and_l96.cpp).
struct SbpRhoTheta {
    sbp_format_t fmt;
    uint64_t word;
    bool valid;

    static inline uint8_t wr(const sbp_format_t &f) { return (uint8_t)(f.width - 1); }
    static inline uint64_t max_rho(const sbp_format_t &f) { return f.largest_pos - f.msb; }

    static inline SbpRhoTheta pack(const sbp_format_t &f, uint64_t rho, uint64_t pol) {
        if (rho == 0ULL) pol = 0ULL;
        return { f, sbp_polar_pack(wr(f), 1, rho, pol & 1ULL), true };
    }
    static inline uint64_t to_offset_word(const sbp_format_t &f, uint64_t word) {
        sbp_polar_t p = sbp_polar_unpack(wr(f), 1, word);
        if (p.rho == 0ULL) return f.zero;
        return (p.theta == 0ULL) ? (f.msb + p.rho) : ((f.msb - 1ULL) - p.rho);
    }
    static inline SbpRhoTheta from_offset_word(const sbp_format_t &f, uint64_t ow) {
        uint64_t c = ow & f.mask;
        if (c == f.zero) return pack(f, 0ULL, 0ULL);
        if (c == f.pos_inf || c == f.neg_inf || c == f.nan) return { f, 0ULL, false };
        if (c >= f.msb) return pack(f, c - f.msb, 0ULL);
        return pack(f, (f.msb - 1ULL) - c, 1ULL);
    }
    static inline int cmp_scale(const sbp_format_t &a, const sbp_format_t &b) {
        sbp_i128 lhs = a.base.scale_num * b.base.scale_den;
        sbp_i128 rhs = b.base.scale_num * a.base.scale_den;
        return (lhs < rhs) ? -1 : ((lhs > rhs) ? 1 : 0);
    }
    static inline SbpRhoTheta add(const SbpRhoTheta &a, const SbpRhoTheta &b) {
        if (!a.valid || !b.valid) return { a.fmt, 0ULL, false };
        sbp_format_t f = a.fmt;
        uint64_t wa = to_offset_word(a.fmt, a.word);
        uint64_t wb = to_offset_word(b.fmt, b.word);
        int cs = cmp_scale(a.fmt, b.fmt);
        if (cs < 0) {
            f = b.fmt;
            wa = sbp_convert_offset_format(&a.fmt, &f, wa);
        } else if (cs > 0) {
            wb = sbp_convert_offset_format(&b.fmt, &f, wb);
        }
        sbp_op_result_t r = sbp_log_offset_add(&f, wa, wb);
        return from_offset_word(r.fmt, r.word);
    }
    static inline SbpRhoTheta neg(const SbpRhoTheta &a) {
        if (!a.valid) return a;
        sbp_polar_t p = sbp_polar_unpack(wr(a.fmt), 1, a.word);
        if (p.rho == 0ULL) return a;
        return { a.fmt, sbp_polar_neg(wr(a.fmt), 1, a.word), true };
    }
    static inline SbpRhoTheta sub(const SbpRhoTheta &a, const SbpRhoTheta &b) {
        return add(a, neg(b));
    }
    static inline SbpRhoTheta mul(const SbpRhoTheta &a, const SbpRhoTheta &b, const sbp_format_t &f0) {
        if (!a.valid || !b.valid) return { f0, 0ULL, false };
        sbp_polar_t pa = sbp_polar_unpack(wr(a.fmt), 1, a.word);
        sbp_polar_t pb = sbp_polar_unpack(wr(b.fmt), 1, b.word);
        if (pa.rho == 0ULL || pb.rho == 0ULL) return pack(f0, 0ULL, 0ULL);
        uint64_t pol = (pa.theta + pb.theta) & 1ULL;
        sbp_i128 mag_num = (sbp_i128)pa.rho * (sbp_i128)a.fmt.base.scale_num;
        mag_num *= (sbp_i128)pb.rho * (sbp_i128)b.fmt.base.scale_num;
        sbp_i128 mag_den = (sbp_i128)f0.rdx * (sbp_i128)a.fmt.base.scale_den * (sbp_i128)b.fmt.base.scale_den;
        sbp_i128 mag = sbp_round_half_away(mag_num, mag_den);
        if (mag <= 0) return pack(f0, 0ULL, 0ULL);
        uint64_t m_max = max_rho(f0);
        if ((sbp_u128)mag <= (sbp_u128)m_max) return pack(f0, (uint64_t)mag, pol);
        uint64_t k = 1ULL + (uint64_t)(((sbp_u128)mag - 1U) / (sbp_u128)m_max);
        sbp_format_t fk = sbp_scale_format(&f0, k);
        sbp_i128 mag_k = sbp_round_half_away(mag, (sbp_i128)k);
        if ((sbp_u128)mag_k > (sbp_u128)m_max) mag_k = (sbp_i128)m_max;
        return pack(fk, (uint64_t)mag_k, pol);
    }
    static inline SbpRhoTheta encode(const sbp_format_t &f0, double v) {
        if (v == 0.0) return pack(f0, 0ULL, 0ULL);
        uint64_t pol = (v < 0.0) ? 1ULL : 0ULL;
        double scaled = std::fabs(v) * (double)f0.rdx * ((double)f0.base.scale_den / (double)f0.base.scale_num);
        uint64_t m_max = max_rho(f0);
        if (scaled <= (double)m_max) return pack(f0, (uint64_t)std::llround(scaled), pol);
        uint64_t k = (uint64_t)std::ceil(scaled / (double)m_max);
        sbp_format_t fk = sbp_scale_format(&f0, k);
        uint64_t rho = (uint64_t)std::llround(scaled / (double)k);
        if (rho > m_max) rho = m_max;
        return pack(fk, rho, pol);
    }
    static inline double decode(const SbpRhoTheta &x) {
        if (!x.valid) return std::numeric_limits<double>::quiet_NaN();
        sbp_polar_t p = sbp_polar_unpack(wr(x.fmt), 1, x.word);
        if (p.rho == 0ULL) return 0.0;
        double sgn = (p.theta == 0ULL) ? 1.0 : -1.0;
        return sgn * (double)p.rho * ((double)x.fmt.base.scale_num / ((double)x.fmt.base.scale_den * (double)x.fmt.rdx));
    }
};

struct FieldSummary {
    bool finite = true;
    double elapsed_ms = 0.0;
    double max_div = 0.0;
    double lift_proxy = 0.0;
    double drag_proxy = 0.0;
    double max_omega_x = 0.0; // spanwise tip vortex indicator
    double u_rel_err = 0.0;
    double p_rel_err = 0.0;
    int solid_cells = 0;
};

static FieldSummary analyze_field(const std::vector<double> &u, const std::vector<double> &v,
                                  const std::vector<double> &w, const std::vector<double> &p,
                                  const std::vector<double> &uref, const std::vector<double> &vref,
                                  const std::vector<double> &wref, const std::vector<double> &pref,
                                  const std::vector<uint8_t> &solid, double elapsed_ms) {
    FieldSummary s;
    s.elapsed_ms = elapsed_ms;
    for (int c = 0; c < NC; ++c) {
        if (solid[c]) ++s.solid_cells;
        if (!std::isfinite(u[c]) || !std::isfinite(v[c]) || !std::isfinite(w[c]) || !std::isfinite(p[c])) {
            s.finite = false;
            return s;
        }
    }
    double ue2 = 0.0, ur2 = 0.0, pe2 = 0.0, pr2 = 0.0;
    const double inv2h = 0.5 / H;
    for (int k = 1; k < NZ - 1; ++k) {
        for (int j = 1; j < NY - 1; ++j) {
            for (int i = 1; i < NX - 1; ++i) {
                int c = idx3(i, j, k);
                if (solid[c]) continue;
                double du = u[c] - uref[c], dv = v[c] - vref[c], dw = w[c] - wref[c];
                ue2 += du * du + dv * dv + dw * dw;
                ur2 += uref[c] * uref[c] + vref[c] * vref[c] + wref[c] * wref[c];
                double dp = p[c] - pref[c];
                pe2 += dp * dp;
                pr2 += pref[c] * pref[c];

                // Discrete divergence |div(u)|
                double div = (u[idx3(i+1,j,k)] - u[idx3(i-1,j,k)]
                            + v[idx3(i,j+1,k)] - v[idx3(i,j-1,k)]
                            + w[idx3(i,j,k+1)] - w[idx3(i,j,k-1)]) * inv2h;
                if (std::fabs(div) > s.max_div) s.max_div = std::fabs(div);

                // Streamwise (tip-vortex) vorticity omega_x = dw/dy - dv/dz
                double ox = (w[idx3(i,j+1,k)] - w[idx3(i,j-1,k)]
                           - v[idx3(i,j,k+1)] + v[idx3(i,j,k-1)]) * inv2h;
                if (std::fabs(ox) > s.max_omega_x) s.max_omega_x = std::fabs(ox);

                // Pressure force proxy on wing surface cells
                if (solid[idx3(i,j-1,k)]) s.lift_proxy += p[c] * H * H;
                if (solid[idx3(i,j+1,k)]) s.lift_proxy -= p[c] * H * H;
                if (solid[idx3(i-1,j,k)]) s.drag_proxy -= p[c] * H * H;
                if (solid[idx3(i+1,j,k)]) s.drag_proxy += p[c] * H * H;
            }
        }
    }
    s.u_rel_err = (ur2 > 0.0) ? std::sqrt(ue2 / ur2) : 0.0;
    s.p_rel_err = (pr2 > 0.0) ? std::sqrt(pe2 / pr2) : 0.0;
    return s;
}

template <typename T>
static void run_fp_ns3d(const std::vector<uint8_t> &solid,
                        std::vector<double> &u_out, std::vector<double> &v_out,
                        std::vector<double> &w_out, std::vector<double> &p_out,
                        double &elapsed_ms) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<T> u(NC, T(0)), v(NC, T(0)), w(NC, T(0)), p(NC, T(0));
    std::vector<T> us(NC, T(0)), vs(NC, T(0)), ws(NC, T(0));
    std::vector<T> rhs(NC, T(0)), pnew(NC, T(0));

    const T dt = T(DT), inv2h = T(0.5 / H), nu_h2 = T(NU / (H * H));
    const T h2_dt = T((H * H) / DT), one6 = T(1.0 / 6.0), dt_2h = T(DT / (2.0 * H));
    const T six = T(6.0);

    auto apply_bc = [&]() {
        for (int k = 0; k < NZ; ++k) {
            for (int j = 0; j < NY; ++j) {
                for (int i = 0; i < NX; ++i) {
                    int c = idx3(i, j, k);
                    if (i == 0 || j == 0 || j == NY - 1 || k == 0 || k == NZ - 1) {
                        u[c] = T(1); v[c] = T(0); w[c] = T(0);
                    } else if (i == NX - 1) {
                        u[c] = u[idx3(i-1,j,k)]; v[c] = v[idx3(i-1,j,k)]; w[c] = w[idx3(i-1,j,k)];
                    }
                    if (solid[c]) { u[c] = T(0); v[c] = T(0); w[c] = T(0); }
                }
            }
        }
    };

    for (int c = 0; c < NC; ++c) u[c] = solid[c] ? T(0) : T(1);
    apply_bc();

    for (int step = 0; step < N_STEPS; ++step) {
        // 1. Advection + Viscous Diffusion (full 3D momentum equation)
        for (int k = 1; k < NZ - 1; ++k) {
            for (int j = 1; j < NY - 1; ++j) {
                for (int i = 1; i < NX - 1; ++i) {
                    int c = idx3(i, j, k);
                    if (solid[c]) { us[c] = vs[c] = ws[c] = T(0); continue; }
                    int xm = idx3(i-1,j,k), xp = idx3(i+1,j,k);
                    int ym = idx3(i,j-1,k), yp = idx3(i,j+1,k);
                    int zm = idx3(i,j,k-1), zp = idx3(i,j,k+1);
                    T uc = u[c], vc = v[c], wc = w[c];
                    T adv_u = (uc * (u[xp] - u[xm]) + vc * (u[yp] - u[ym]) + wc * (u[zp] - u[zm])) * inv2h;
                    T adv_v = (uc * (v[xp] - v[xm]) + vc * (v[yp] - v[ym]) + wc * (v[zp] - v[zm])) * inv2h;
                    T adv_w = (uc * (w[xp] - w[xm]) + vc * (w[yp] - w[ym]) + wc * (w[zp] - w[zm])) * inv2h;
                    T lap_u = (u[xp] + u[xm] + u[yp] + u[ym] + u[zp] + u[zm] - six * uc) * nu_h2;
                    T lap_v = (v[xp] + v[xm] + v[yp] + v[ym] + v[zp] + v[zm] - six * vc) * nu_h2;
                    T lap_w = (w[xp] + w[xm] + w[yp] + w[ym] + w[zp] + w[zm] - six * wc) * nu_h2;
                    us[c] = uc + dt * (lap_u - adv_u);
                    vs[c] = vc + dt * (lap_v - adv_v);
                    ws[c] = wc + dt * (lap_w - adv_w);
                }
            }
        }
        // Boundary conditions on tentative velocity
        for (int k = 0; k < NZ; ++k)
            for (int j = 0; j < NY; ++j)
                for (int i = 0; i < NX; ++i) {
                    int c = idx3(i, j, k);
                    if (i == 0 || j == 0 || j == NY - 1 || k == 0 || k == NZ - 1) {
                        us[c] = T(1); vs[c] = T(0); ws[c] = T(0);
                    } else if (i == NX - 1) {
                        us[c] = us[idx3(i-1,j,k)]; vs[c] = vs[idx3(i-1,j,k)]; ws[c] = ws[idx3(i-1,j,k)];
                    }
                    if (solid[c]) { us[c] = vs[c] = ws[c] = T(0); }
                }

        // 2. Pressure-Poisson RHS: (h^2 / dt) * div(u*)
        for (int k = 1; k < NZ - 1; ++k)
            for (int j = 1; j < NY - 1; ++j)
                for (int i = 1; i < NX - 1; ++i) {
                    int c = idx3(i, j, k);
                    if (solid[c]) { rhs[c] = T(0); continue; }
                    rhs[c] = h2_dt * inv2h * ((us[idx3(i+1,j,k)] - us[idx3(i-1,j,k)])
                                            + (vs[idx3(i,j+1,k)] - vs[idx3(i,j-1,k)])
                                            + (ws[idx3(i,j,k+1)] - ws[idx3(i,j,k-1)]));
                }

        // 3. 3D Jacobi pressure-Poisson solve
        for (int it = 0; it < POISSON_ITERS; ++it) {
            for (int k = 1; k < NZ - 1; ++k)
                for (int j = 1; j < NY - 1; ++j)
                    for (int i = 1; i < NX - 1; ++i) {
                        int c = idx3(i, j, k);
                        if (solid[c]) { pnew[c] = T(0); continue; }
                        T sum = p[idx3(i+1,j,k)] + p[idx3(i-1,j,k)]
                              + p[idx3(i,j+1,k)] + p[idx3(i,j-1,k)]
                              + p[idx3(i,j,k+1)] + p[idx3(i,j,k-1)] - rhs[c];
                        pnew[c] = one6 * sum;
                    }
            p.swap(pnew);
            for (int k = 0; k < NZ; ++k)
                for (int j = 0; j < NY; ++j) {
                    p[idx3(0,j,k)] = p[idx3(1,j,k)];
                    p[idx3(NX-1,j,k)] = T(0);
                }
        }

        // 4. Velocity projection: u^{n+1} = u* - dt * grad(p)
        for (int k = 1; k < NZ - 1; ++k)
            for (int j = 1; j < NY - 1; ++j)
                for (int i = 1; i < NX - 1; ++i) {
                    int c = idx3(i, j, k);
                    if (solid[c]) { u[c] = v[c] = w[c] = T(0); continue; }
                    u[c] = us[c] - dt_2h * (p[idx3(i+1,j,k)] - p[idx3(i-1,j,k)]);
                    v[c] = vs[c] - dt_2h * (p[idx3(i,j+1,k)] - p[idx3(i,j-1,k)]);
                    w[c] = ws[c] - dt_2h * (p[idx3(i,j,k+1)] - p[idx3(i,j,k-1)]);
                }
        apply_bc();
    }

    auto t1 = std::chrono::steady_clock::now();
    elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    u_out.resize(NC); v_out.resize(NC); w_out.resize(NC); p_out.resize(NC);
    for (int c = 0; c < NC; ++c) {
        u_out[c] = (double)u[c]; v_out[c] = (double)v[c];
        w_out[c] = (double)w[c]; p_out[c] = (double)p[c];
    }
}

static void run_sbp_ns3d(sbp_preset_t preset, const std::vector<uint8_t> &solid,
                         std::vector<double> &u_out, std::vector<double> &v_out,
                         std::vector<double> &w_out, std::vector<double> &p_out,
                         double &elapsed_ms) {
    auto t0 = std::chrono::steady_clock::now();
    const sbp_format_t f0 = sbp_make_format(preset, SBP_BASE_E);
    const SbpRhoTheta zero  = SbpRhoTheta::encode(f0, 0.0);
    const SbpRhoTheta one   = SbpRhoTheta::encode(f0, 1.0);
    const SbpRhoTheta six   = SbpRhoTheta::encode(f0, 6.0);
    const SbpRhoTheta one6  = SbpRhoTheta::encode(f0, 1.0 / 6.0);
    const SbpRhoTheta dt    = SbpRhoTheta::encode(f0, DT);
    const SbpRhoTheta inv2h = SbpRhoTheta::encode(f0, 0.5 / H);
    const SbpRhoTheta nu_h2 = SbpRhoTheta::encode(f0, NU / (H * H));
    const SbpRhoTheta h2_dt_2h = SbpRhoTheta::encode(f0, (H * H) / DT * (0.5 / H));
    const SbpRhoTheta dt_2h = SbpRhoTheta::encode(f0, DT / (2.0 * H));

    auto A = [&](const SbpRhoTheta &a, const SbpRhoTheta &b) { return SbpRhoTheta::add(a, b); };
    auto S = [&](const SbpRhoTheta &a, const SbpRhoTheta &b) { return SbpRhoTheta::sub(a, b); };
    auto M = [&](const SbpRhoTheta &a, const SbpRhoTheta &b) { return SbpRhoTheta::mul(a, b, f0); };

    std::vector<SbpRhoTheta> u(NC, one), v(NC, zero), w(NC, zero), p(NC, zero);
    std::vector<SbpRhoTheta> us(NC, zero), vs(NC, zero), ws(NC, zero);
    std::vector<SbpRhoTheta> rhs(NC, zero), pnew(NC, zero);

    auto apply_bc = [&]() {
        for (int k = 0; k < NZ; ++k)
            for (int j = 0; j < NY; ++j)
                for (int i = 0; i < NX; ++i) {
                    int c = idx3(i, j, k);
                    if (i == 0 || j == 0 || j == NY - 1 || k == 0 || k == NZ - 1) {
                        u[c] = one; v[c] = zero; w[c] = zero;
                    } else if (i == NX - 1) {
                        u[c] = u[idx3(i-1,j,k)]; v[c] = v[idx3(i-1,j,k)]; w[c] = w[idx3(i-1,j,k)];
                    }
                    if (solid[c]) { u[c] = zero; v[c] = zero; w[c] = zero; }
                }
    };

    for (int c = 0; c < NC; ++c) if (solid[c]) u[c] = zero;
    apply_bc();

    // ZERO float/double conversions inside the entire 3D Navier-Stokes loop!
    for (int step = 0; step < N_STEPS; ++step) {
        for (int k = 1; k < NZ - 1; ++k) {
            for (int j = 1; j < NY - 1; ++j) {
                for (int i = 1; i < NX - 1; ++i) {
                    int c = idx3(i, j, k);
                    if (solid[c]) { us[c] = vs[c] = ws[c] = zero; continue; }
                    int xm = idx3(i-1,j,k), xp = idx3(i+1,j,k);
                    int ym = idx3(i,j-1,k), yp = idx3(i,j+1,k);
                    int zm = idx3(i,j,k-1), zp = idx3(i,j,k+1);
                    SbpRhoTheta uc = u[c], vc = v[c], wc = w[c];
                    SbpRhoTheta adv_u = M(A(A(M(uc, S(u[xp], u[xm])), M(vc, S(u[yp], u[ym]))), M(wc, S(u[zp], u[zm]))), inv2h);
                    SbpRhoTheta adv_v = M(A(A(M(uc, S(v[xp], v[xm])), M(vc, S(v[yp], v[ym]))), M(wc, S(v[zp], v[zm]))), inv2h);
                    SbpRhoTheta adv_w = M(A(A(M(uc, S(w[xp], w[xm])), M(vc, S(w[yp], w[ym]))), M(wc, S(w[zp], w[zm]))), inv2h);
                    SbpRhoTheta lap_u = M(S(A(A(A(u[xp], u[xm]), A(u[yp], u[ym])), A(u[zp], u[zm])), M(six, uc)), nu_h2);
                    SbpRhoTheta lap_v = M(S(A(A(A(v[xp], v[xm]), A(v[yp], v[ym])), A(v[zp], v[zm])), M(six, vc)), nu_h2);
                    SbpRhoTheta lap_w = M(S(A(A(A(w[xp], w[xm]), A(w[yp], w[ym])), A(w[zp], w[zm])), M(six, wc)), nu_h2);
                    us[c] = A(uc, M(dt, S(lap_u, adv_u)));
                    vs[c] = A(vc, M(dt, S(lap_v, adv_v)));
                    ws[c] = A(wc, M(dt, S(lap_w, adv_w)));
                }
            }
        }
        for (int k = 0; k < NZ; ++k)
            for (int j = 0; j < NY; ++j)
                for (int i = 0; i < NX; ++i) {
                    int c = idx3(i, j, k);
                    if (i == 0 || j == 0 || j == NY - 1 || k == 0 || k == NZ - 1) {
                        us[c] = one; vs[c] = zero; ws[c] = zero;
                    } else if (i == NX - 1) {
                        us[c] = us[idx3(i-1,j,k)]; vs[c] = vs[idx3(i-1,j,k)]; ws[c] = ws[idx3(i-1,j,k)];
                    }
                    if (solid[c]) { us[c] = vs[c] = ws[c] = zero; }
                }

        for (int k = 1; k < NZ - 1; ++k)
            for (int j = 1; j < NY - 1; ++j)
                for (int i = 1; i < NX - 1; ++i) {
                    int c = idx3(i, j, k);
                    if (solid[c]) { rhs[c] = zero; continue; }
                    rhs[c] = M(h2_dt_2h, A(A(S(us[idx3(i+1,j,k)], us[idx3(i-1,j,k)]),
                                             S(vs[idx3(i,j+1,k)], vs[idx3(i,j-1,k)])),
                                           S(ws[idx3(i,j,k+1)], ws[idx3(i,j,k-1)])));
                }

        for (int it = 0; it < POISSON_ITERS; ++it) {
            for (int k = 1; k < NZ - 1; ++k)
                for (int j = 1; j < NY - 1; ++j)
                    for (int i = 1; i < NX - 1; ++i) {
                        int c = idx3(i, j, k);
                        if (solid[c]) { pnew[c] = zero; continue; }
                        SbpRhoTheta sum = S(A(A(A(p[idx3(i+1,j,k)], p[idx3(i-1,j,k)]),
                                                A(p[idx3(i,j+1,k)], p[idx3(i,j-1,k)])),
                                              A(p[idx3(i,j,k+1)], p[idx3(i,j,k-1)])), rhs[c]);
                        pnew[c] = M(one6, sum);
                    }
            p.swap(pnew);
            for (int k = 0; k < NZ; ++k)
                for (int j = 0; j < NY; ++j) {
                    p[idx3(0,j,k)] = p[idx3(1,j,k)];
                    p[idx3(NX-1,j,k)] = zero;
                }
        }

        for (int k = 1; k < NZ - 1; ++k)
            for (int j = 1; j < NY - 1; ++j)
                for (int i = 1; i < NX - 1; ++i) {
                    int c = idx3(i, j, k);
                    if (solid[c]) { u[c] = v[c] = w[c] = zero; continue; }
                    u[c] = S(us[c], M(dt_2h, S(p[idx3(i+1,j,k)], p[idx3(i-1,j,k)])));
                    v[c] = S(vs[c], M(dt_2h, S(p[idx3(i,j+1,k)], p[idx3(i,j-1,k)])));
                    w[c] = S(ws[c], M(dt_2h, S(p[idx3(i,j,k+1)], p[idx3(i,j,k-1)])));
                }
        apply_bc();
    }

    auto t1 = std::chrono::steady_clock::now();
    elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    u_out.resize(NC); v_out.resize(NC); w_out.resize(NC); p_out.resize(NC);
    for (int c = 0; c < NC; ++c) {
        u_out[c] = SbpRhoTheta::decode(u[c]); v_out[c] = SbpRhoTheta::decode(v[c]);
        w_out[c] = SbpRhoTheta::decode(w[c]); p_out[c] = SbpRhoTheta::decode(p[c]);
    }
}

static void emit_summary(const std::string &name, const FieldSummary &s, bool comma) {
    std::cout << "    {\"name\": \"" << name << "\", \"finite\": " << (s.finite ? "true" : "false")
              << ", \"elapsed_ms\": " << std::fixed << std::setprecision(1) << s.elapsed_ms
              << ", \"max_div\": " << std::scientific << std::setprecision(3) << s.max_div
              << ", \"lift_proxy\": " << std::fixed << std::setprecision(5) << s.lift_proxy
              << ", \"drag_proxy\": " << std::fixed << std::setprecision(5) << s.drag_proxy
              << ", \"max_omega_x\": " << std::fixed << std::setprecision(4) << s.max_omega_x
              << ", \"u_rel_err\": " << std::scientific << std::setprecision(3) << s.u_rel_err
              << ", \"p_rel_err\": " << std::scientific << std::setprecision(3) << s.p_rel_err
              << "}" << (comma ? "," : "") << "\n";
}

static void run_sbp32_simd_ns3d(const std::vector<uint8_t> &solid,
                                  std::vector<double> &u_out, std::vector<double> &v_out,
                                  std::vector<double> &w_out, std::vector<double> &p_out,
                                  double &elapsed_ms) {
    auto t0 = std::chrono::steady_clock::now();
    const sbp_format_t f0 = sbp_make_format(SBP_32, SBP_BASE_E);
    const int64_t rdx = (int64_t)f0.rdx;
    const uint32_t msb = (uint32_t)f0.msb;
    const uint32_t zero_w = (uint32_t)f0.zero;

    auto enc_u32 = [&](double val) -> uint32_t {
        int64_t k = (int64_t)std::llround(val * (double)rdx);
        if (k == 0) return zero_w;
        return (k > 0) ? (msb + (uint32_t)k) : ((msb - 1u) - (uint32_t)(-k));
    };
    auto dec_u32 = [&](uint32_t ow) -> double {
        if (ow == zero_w) return 0.0;
        if (ow >= msb) return (double)(int64_t)(ow - msb) / (double)rdx;
        return -(double)(int64_t)((msb - 1u) - ow) / (double)rdx;
    };
    // Exact integer scaled multiply on sign-mirror uint32_t offset words (zero float!).
    auto mul_u32_vec = [&](const uint32_t *a, const uint32_t *b, uint32_t *out, size_t n) {
        for (size_t i = 0; i < n; ++i) {
            uint32_t wa = a[i], wb = b[i];
            if (wa == zero_w || wb == zero_w) { out[i] = zero_w; continue; }
            bool na = wa < msb, nb = wb < msb;
            sbp_i128 da = na ? -(sbp_i128)((msb - 1u) - wa) : (sbp_i128)(wa - msb);
            sbp_i128 db = nb ? -(sbp_i128)((msb - 1u) - wb) : (sbp_i128)(wb - msb);
            sbp_i128 prod = sbp_round_half_away(da * db, (sbp_i128)rdx);
            if (prod == 0) out[i] = zero_w;
            else out[i] = (prod > 0) ? (msb + (uint32_t)prod) : ((msb - 1u) - (uint32_t)(-prod));
        }
    };
    auto mul_u32_scalar = [&](const uint32_t *a, uint32_t c_w, uint32_t *out, size_t n) {
        if (c_w == zero_w) { for (size_t i = 0; i < n; ++i) out[i] = zero_w; return; }
        bool nc = c_w < msb;
        sbp_i128 dc = nc ? -(sbp_i128)((msb - 1u) - c_w) : (sbp_i128)(c_w - msb);
        const sbp_i128 half = (sbp_i128)(rdx >> 1);
        for (size_t i = 0; i < n; ++i) {
            uint32_t wa = a[i];
            if (wa == zero_w) { out[i] = zero_w; continue; }
            bool na = wa < msb;
            sbp_i128 da = na ? -(sbp_i128)((msb - 1u) - wa) : (sbp_i128)(wa - msb);
            sbp_i128 num = da * dc;
            bool neg_p = num < 0;
            sbp_u128 mag = ((sbp_u128)(neg_p ? -num : num) + (sbp_u128)half) >> f0.lin_bits;
            if (mag == 0) out[i] = zero_w;
            else out[i] = neg_p ? ((msb - 1u) - (uint32_t)mag) : (msb + (uint32_t)mag);
        }
    };

    const uint32_t one_w = enc_u32(1.0);
    const uint32_t six_w = enc_u32(6.0);
    const uint32_t one6_w = enc_u32(1.0 / 6.0);
    const uint32_t dt_w = enc_u32(DT);
    const uint32_t inv2h_w = enc_u32(0.5 / H);
    const uint32_t nu_h2_w = enc_u32(NU / (H * H));
    const uint32_t h2_dt_2h_w = enc_u32((H * H) / DT * (0.5 / H));
    const uint32_t dt_2h_w = enc_u32(DT / (2.0 * H));

    std::vector<uint32_t> u(NC, one_w), v(NC, zero_w), w(NC, zero_w), p(NC, zero_w);
    std::vector<uint32_t> us(NC, zero_w), vs(NC, zero_w), ws(NC, zero_w);
    std::vector<uint32_t> rhs(NC, zero_w), pnew(NC, zero_w);
    constexpr size_t RL = NX - 2;
    uint32_t t1[RL], t2[RL], t3[RL], t4[RL], t5[RL], t6[RL], sf[RL];

    // Auto-rebasing SIMD add/sub wrappers (sbp32_vadd_n / sbp32_vsub_n from sbp_simd.h).
    // Uses non-aliased output buffers (matching SBP_RESTRICT contract) and preserves scale factor sf.
    auto rebase_if_needed = [&](uint32_t *out) {
        uint32_t mx = 1u;
        for (size_t i = 0; i < RL; ++i) mx |= sf[i];
        if (__builtin_expect(mx > 1u, 0)) {
            for (size_t i = 0; i < RL; ++i) {
                if (sf[i] > 1u) {
                    sbp_format_t fk = sbp_scale_format(&f0, sf[i]);
                    out[i] = (uint32_t)sbp_convert_offset_format(&fk, &f0, out[i]);
                }
            }
        }
    };
    auto vadd_reb = [&](const uint32_t *a, const uint32_t *b, uint32_t *out) {
        sbp32_vadd_n(a, b, out, sf, RL);
        rebase_if_needed(out);
    };
    auto vsub_reb = [&](const uint32_t *a, const uint32_t *b, uint32_t *out) {
        sbp32_vsub_n(a, b, out, sf, RL);
        rebase_if_needed(out);
    };
    // Exact power-of-2 integer shift for inv2h = 0.5 / H = 4 (<< 2) — zero rounding, zero multiply!
    auto shl_u32 = [&](const uint32_t *a, unsigned sh, uint32_t *out) {
        for (size_t i = 0; i < RL; ++i) {
            uint32_t wa = a[i];
            if (wa == zero_w) { out[i] = zero_w; continue; }
            bool na = wa < msb;
            uint32_t mag = na ? ((msb - 1u) - wa) : (wa - msb);
            uint32_t mag_s = mag << sh;
            out[i] = na ? ((msb - 1u) - mag_s) : (msb + mag_s);
        }
    };
    // Zero-carry 1-XOR negation (sbp_cx_neg / sbp_neg equivalent on uint32_t offset word)
    auto neg_u32_fast = [&](const uint32_t *a, uint32_t *out) {
        sbp32_neg_n(a, out, RL);
    };
    (void)neg_u32_fast;

    auto apply_bc = [&](std::vector<uint32_t> &uf, std::vector<uint32_t> &vf, std::vector<uint32_t> &wf) {
        for (int k = 0; k < NZ; ++k)
            for (int j = 0; j < NY; ++j)
                for (int i = 0; i < NX; ++i) {
                    int c = idx3(i, j, k);
                    if (i == 0 || j == 0 || j == NY - 1 || k == 0 || k == NZ - 1) {
                        uf[c] = one_w; vf[c] = zero_w; wf[c] = zero_w;
                    } else if (i == NX - 1) {
                        uf[c] = uf[idx3(i-1,j,k)]; vf[c] = vf[idx3(i-1,j,k)]; wf[c] = wf[idx3(i-1,j,k)];
                    }
                    if (solid[c]) { uf[c] = zero_w; vf[c] = zero_w; wf[c] = zero_w; }
                }
    };

    for (int c = 0; c < NC; ++c) if (solid[c]) u[c] = zero_w;
    apply_bc(u, v, w);

    auto mom_comp = [&](const std::vector<uint32_t> &f, std::vector<uint32_t> &fs, int j, int k) {
        int row = idx3(1, j, k);
        // adv = (u*(fx+ - fx-) + v*(fy+ - fy-) + w*(fz+ - fz-)) * inv2h
        vsub_reb(&f[idx3(2,j,k)], &f[idx3(0,j,k)], t1);
        mul_u32_vec(&u[row], t1, t2, RL);
        vsub_reb(&f[idx3(1,j+1,k)], &f[idx3(1,j-1,k)], t1);
        mul_u32_vec(&v[row], t1, t3, RL);
        vadd_reb(t2, t3, t6);
        vsub_reb(&f[idx3(1,j,k+1)], &f[idx3(1,j,k-1)], t1);
        mul_u32_vec(&w[row], t1, t3, RL);
        vadd_reb(t6, t3, t2);
        shl_u32(t2, 2u, t4); // adv (exact * 4 = << 2, zero multiply)

        // lap = (fx+ + fx- + fy+ + fy- + fz+ + fz- - 6*fc) * nu_h2
        vadd_reb(&f[idx3(2,j,k)], &f[idx3(0,j,k)], t1);
        vadd_reb(&f[idx3(1,j+1,k)], &f[idx3(1,j-1,k)], t2);
        vadd_reb(t1, t2, t6);
        vadd_reb(&f[idx3(1,j,k+1)], &f[idx3(1,j,k-1)], t2);
        vadd_reb(t6, t2, t1);
        mul_u32_scalar(&f[row], six_w, t2, RL);
        vsub_reb(t1, t2, t6);
        mul_u32_scalar(t6, nu_h2_w, t5, RL); // lap

        // fs = f + dt * (lap - adv)
        vsub_reb(t5, t4, t1);
        mul_u32_scalar(t1, dt_w, t2, RL);
        vadd_reb(&f[row], t2, &fs[row]);
        for (size_t ii = 0; ii < RL; ++ii) if (solid[row + (int)ii]) fs[row + (int)ii] = zero_w;
    };

    for (int step = 0; step < N_STEPS; ++step) {
        // 1. Advection + Viscous Diffusion (SIMD row-by-row via auto-rebasing sbp32_vadd_n / sbp32_vsub_n)
        for (int k = 1; k < NZ - 1; ++k)
            for (int j = 1; j < NY - 1; ++j) {
                mom_comp(u, us, j, k);
                mom_comp(v, vs, j, k);
                mom_comp(w, ws, j, k);
            }
        apply_bc(us, vs, ws);

        // 2. Pressure-Poisson RHS
        for (int k = 1; k < NZ - 1; ++k)
            for (int j = 1; j < NY - 1; ++j) {
                int row = idx3(1, j, k);
                vsub_reb(&us[idx3(2,j,k)], &us[idx3(0,j,k)], t1);
                vsub_reb(&vs[idx3(1,j+1,k)], &vs[idx3(1,j-1,k)], t2);
                vadd_reb(t1, t2, t6);
                vsub_reb(&ws[idx3(1,j,k+1)], &ws[idx3(1,j,k-1)], t2);
                vadd_reb(t6, t2, t1);
                mul_u32_scalar(t1, h2_dt_2h_w, &rhs[row], RL);
                for (size_t ii = 0; ii < RL; ++ii) if (solid[row + (int)ii]) rhs[row + (int)ii] = zero_w;
            }

        // 3. 3D Jacobi pressure-Poisson solve (auto-rebasing SIMD AVX2 rows)
        for (int it = 0; it < POISSON_ITERS; ++it) {
            for (int k = 1; k < NZ - 1; ++k)
                for (int j = 1; j < NY - 1; ++j) {
                    int row = idx3(1, j, k);
                    vadd_reb(&p[idx3(2,j,k)], &p[idx3(0,j,k)], t1);
                    vadd_reb(&p[idx3(1,j+1,k)], &p[idx3(1,j-1,k)], t2);
                    vadd_reb(t1, t2, t6);
                    vadd_reb(&p[idx3(1,j,k+1)], &p[idx3(1,j,k-1)], t2);
                    vadd_reb(t6, t2, t1);
                    vsub_reb(t1, &rhs[row], t6);
                    mul_u32_scalar(t6, one6_w, &pnew[row], RL);
                    for (size_t ii = 0; ii < RL; ++ii) if (solid[row + (int)ii]) pnew[row + (int)ii] = zero_w;
                }
            p.swap(pnew);
            for (int k = 0; k < NZ; ++k)
                for (int j = 0; j < NY; ++j) {
                    p[idx3(0,j,k)] = p[idx3(1,j,k)];
                    p[idx3(NX-1,j,k)] = zero_w;
                }
        }

        // 4. Velocity projection (auto-rebasing SIMD AVX2 rows)
        for (int k = 1; k < NZ - 1; ++k)
            for (int j = 1; j < NY - 1; ++j) {
                int row = idx3(1, j, k);
                vsub_reb(&p[idx3(2,j,k)], &p[idx3(0,j,k)], t1);
                mul_u32_scalar(t1, dt_2h_w, t2, RL);
                vsub_reb(&us[row], t2, &u[row]);

                vsub_reb(&p[idx3(1,j+1,k)], &p[idx3(1,j-1,k)], t1);
                mul_u32_scalar(t1, dt_2h_w, t2, RL);
                vsub_reb(&vs[row], t2, &v[row]);

                vsub_reb(&p[idx3(1,j,k+1)], &p[idx3(1,j,k-1)], t1);
                mul_u32_scalar(t1, dt_2h_w, t2, RL);
                vsub_reb(&ws[row], t2, &w[row]);
            }
        apply_bc(u, v, w);
    }

    auto t1_end = std::chrono::steady_clock::now();
    elapsed_ms = std::chrono::duration<double, std::milli>(t1_end - t0).count();
    u_out.resize(NC); v_out.resize(NC); w_out.resize(NC); p_out.resize(NC);
    for (int c = 0; c < NC; ++c) {
        u_out[c] = dec_u32(u[c]); v_out[c] = dec_u32(v[c]);
        w_out[c] = dec_u32(w[c]); p_out[c] = dec_u32(p[c]);
    }
}

int main() {
    auto solid = build_wing_mask();
    int n_solid = 0;
    for (uint8_t s : solid) n_solid += s;

    std::vector<double> u_d, v_d, w_d, p_d, u_f, v_f, w_f, p_f, u_s, v_s, w_s, p_s, u_v, v_v, w_v, p_v;
    double ms_d = 0, ms_f = 0, ms_s = 0, ms_v = 0;

    run_fp_ns3d<double>(solid, u_d, v_d, w_d, p_d, ms_d);
    run_fp_ns3d<float>(solid, u_f, v_f, w_f, p_f, ms_f);
    run_sbp_ns3d(SBP_32, solid, u_s, v_s, w_s, p_s, ms_s);
    run_sbp32_simd_ns3d(solid, u_v, v_v, w_v, p_v, ms_v);

    auto sd = analyze_field(u_d, v_d, w_d, p_d, u_d, v_d, w_d, p_d, solid, ms_d);
    auto sf = analyze_field(u_f, v_f, w_f, p_f, u_d, v_d, w_d, p_d, solid, ms_f);
    auto ss = analyze_field(u_s, v_s, w_s, p_s, u_d, v_d, w_d, p_d, solid, ms_s);
    auto sv = analyze_field(u_v, v_v, w_v, p_v, u_d, v_d, w_d, p_d, solid, ms_v);

    std::cout << "{\n"
              << "  \"meta\": {\n"
              << "    \"equation\": \"3D incompressible Navier-Stokes (Chorin projection, no turbulence/potential/Euler approx)\",\n"
              << "    \"airfoil\": \"finite-span NACA-0012\",\n"
              << "    \"nx\": " << NX << ", \"ny\": " << NY << ", \"nz\": " << NZ << ", \"cells\": " << NC << ",\n"
              << "    \"solid_wing_cells\": " << n_solid << ",\n"
              << "    \"h\": " << H << ", \"dt\": " << DT << ", \"Re\": " << RE << ",\n"
              << "    \"alpha_deg\": " << ALPHA_DEG << ", \"steps\": " << N_STEPS << ", \"T\": " << (DT * N_STEPS) << ",\n"
              << "    \"poisson_iters\": " << POISSON_ITERS << ", \"simd_isa\": \"" << SBP_SIMD_ISA_NAME << "\"\n"
              << "  },\n"
              << "  \"results\": [\n";
    emit_summary("IEEE double (ref)", sd, true);
    emit_summary("IEEE float", sf, true);
    emit_summary("SBP32 scalar (rho,theta)", ss, true);
    emit_summary("SBP32 SIMD (" SBP_SIMD_ISA_NAME ")", sv, false);
    std::cout << "  ]\n}\n";
    return 0;
}
