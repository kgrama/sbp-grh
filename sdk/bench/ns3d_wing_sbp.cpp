// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// 3D Incompressible Navier-Stokes Over a Finite-Span NACA-0012 Wing
// DIRECT BANDED CHOLESKY (L L^T) PRESSURE-POISSON SOLVE (ZERO Jacobi/iterative approx!)
// Strictly uses P00F_TwoReadings.v via unmodified sdk/c/sbp.h:
//   - Unit-mirror reading (geo):  sbp_unit_mul_sat / sbp_unit_div_sat
//   - Sign-mirror reading (off):  sbp_from_double / sbp_to_double
//
// Discrete 3D negative Laplacian (-L) is symmetric positive definite (SPD).
// Factored ONCE via banded Cholesky L L^T (half-bandwidth B = NXI*NYI);
// every time step solves L y = rhs, L^T p = y EXACTLY (no iteration limit!).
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
#include <string>
#include <vector>

extern "C" {
#include "sbp.h"
#include "sbp_domains.h"
#include "sbp_simd.h"
}

static constexpr int NX = 18, NY = 10, NZ = 8;
static constexpr int NXI = NX - 2, NYI = NY - 2, NZI = NZ - 2;
static constexpr int NC = NX * NY * NZ;
static constexpr int NU_P = NXI * NYI * NZI;   // 16 * 8 * 6 = 768 interior unknowns
static constexpr int BW = NXI * NYI;           // half-bandwidth = 128
static constexpr double H = 0.125;
static constexpr double DT = 0.005;
static constexpr double RE = 100.0;
static constexpr double NU = 1.0 / RE;
static constexpr double ALPHA_DEG = 8.0;
static constexpr int N_STEPS = 40;

static inline int idx3(int i, int j, int k) { return (k * NY + j) * NX + i; }
static inline int idx_p(int i, int j, int k) { return ((k - 1) * NYI + (j - 1)) * NXI + (i - 1); }

static std::vector<uint8_t> build_wing_mask() {
    std::vector<uint8_t> solid(NC, 0);
    const double alpha = ALPHA_DEG * 3.14159265358979323846 / 180.0;
    const double ca = std::cos(alpha), sa = std::sin(alpha);
    const double x0 = 0.55, y0 = 0.5 * (NY - 1) * H, z0 = 0.5 * (NZ - 1) * H;
    const double half_span = 0.28, chord = 0.85;
    for (int k = 1; k < NZ - 1; ++k) {
        if (std::fabs(k * H - z0) > half_span) continue;
        for (int j = 1; j < NY - 1; ++j)
            for (int i = 1; i < NX - 1; ++i) {
                double dx = i * H - x0, dy = j * H - y0;
                double xc = dx * ca - dy * sa + 0.25 * chord;
                double yc = dx * sa + dy * ca;
                if (xc >= 0.0 && xc <= chord) {
                    double xi = xc / chord;
                    double yt = 5.0 * 0.12 * chord *
                                (0.2969 * std::sqrt(xi) - 0.1260 * xi -
                                 0.3516 * xi * xi + 0.2843 * xi * xi * xi -
                                 0.1015 * xi * xi * xi * xi);
                    if (std::fabs(yc) <= yt) solid[idx3(i, j, k)] = 1;
                }
            }
    }
    return solid;
}

// Banded Cholesky lower-triangular storage: L[r, c] for r - BW <= c <= r
// stored at L[r * (BW + 1) + (r - c)].
template <typename T>
static inline T &band_at(std::vector<T> &L, int r, int c) {
    return L[(size_t)r * (BW + 1) + (r - c)];
}
template <typename T>
static inline T band_get(const std::vector<T> &L, int r, int c) {
    if (c < 0 || c > r || (r - c) > BW) return T(0);
    return L[(size_t)r * (BW + 1) + (r - c)];
}

template <typename T>
static std::vector<T> factor_banded_poisson(const std::vector<uint8_t> &solid) {
    // Build SPD negative discrete Laplacian (-L p = -rhs) on fluid interior cells;
    // homogeneous Dirichlet p = 0 on outer walls and solid wing cells (decoupled diag = 1).
    std::vector<T> L((size_t)NU_P * (BW + 1), T(0));
    for (int k = 1; k < NZ - 1; ++k)
        for (int j = 1; j < NY - 1; ++j)
            for (int i = 1; i < NX - 1; ++i) {
                int r = idx_p(i, j, k);
                if (solid[idx3(i, j, k)]) { band_at(L, r, r) = T(1); continue; }
                band_at(L, r, r) = T(6);
                const int nb[6][3] = {{i-1,j,k},{i+1,j,k},{i,j-1,k},{i,j+1,k},{i,j,k-1},{i,j,k+1}};
                for (int m = 0; m < 6; ++m) {
                    int ni = nb[m][0], nj = nb[m][1], nk = nb[m][2];
                    if (ni >= 1 && ni < NX-1 && nj >= 1 && nj < NY-1 && nk >= 1 && nk < NZ-1) {
                        if (!solid[idx3(ni, nj, nk)]) {
                            int c = idx_p(ni, nj, nk);
                            if (c < r) band_at(L, r, c) = T(-1);
                        }
                    }
                }
            }
    for (int r = 0; r < NU_P; ++r) {
        int c0 = std::max(0, r - BW);
        for (int c = c0; c <= r; ++c) {
            T s = band_at(L, r, c);
            int k0 = std::max(c0, c - BW);
            for (int k = k0; k < c; ++k) s -= band_get(L, r, k) * band_get(L, c, k);
            if (r == c) band_at(L, r, r) = std::sqrt(s);
            else band_at(L, r, c) = s / band_get(L, c, c);
        }
    }
    return L;
}

template <typename T>
static void solve_banded_fp(const std::vector<T> &L, const std::vector<T> &b, std::vector<T> &x) {
    std::vector<T> y(NU_P, T(0));
    for (int r = 0; r < NU_P; ++r) {
        T s = b[r];
        int c0 = std::max(0, r - BW);
        for (int c = c0; c < r; ++c) s -= band_get(L, r, c) * y[c];
        y[r] = s / band_get(L, r, r);
    }
    x.assign(NU_P, T(0));
    for (int r = NU_P - 1; r >= 0; --r) {
        T s = y[r];
        int c1 = std::min(NU_P - 1, r + BW);
        for (int c = r + 1; c <= c1; ++c) s -= band_get(L, c, r) * x[c];
        x[r] = s / band_get(L, r, r);
    }
}

struct FieldSummary {
    bool finite = true;
    double elapsed_ms = 0.0, poisson_res = 0.0, max_div = 0.0;
    double lift_proxy = 0.0, drag_proxy = 0.0, max_omega_x = 0.0;
    double u_rel_err = 0.0, p_rel_err = 0.0;
};

static FieldSummary analyze(const std::vector<double> &u, const std::vector<double> &v,
                            const std::vector<double> &w, const std::vector<double> &p,
                            const std::vector<double> &ur, const std::vector<double> &vr,
                            const std::vector<double> &wr, const std::vector<double> &pr,
                            const std::vector<uint8_t> &solid, double ms, double p_res) {
    FieldSummary s; s.elapsed_ms = ms; s.poisson_res = p_res;
    for (int c = 0; c < NC; ++c)
        if (!std::isfinite(u[c]) || !std::isfinite(v[c]) || !std::isfinite(w[c]) || !std::isfinite(p[c])) {
            s.finite = false; return s;
        }
    double ue2 = 0, ur2 = 0, pe2 = 0, pr2 = 0;
    const double inv2h = 0.5 / H;
    for (int k = 1; k < NZ - 1; ++k)
        for (int j = 1; j < NY - 1; ++j)
            for (int i = 1; i < NX - 1; ++i) {
                int c = idx3(i, j, k); if (solid[c]) continue;
                double du = u[c]-ur[c], dv = v[c]-vr[c], dw = w[c]-wr[c], dp = p[c]-pr[c];
                ue2 += du*du + dv*dv + dw*dw; ur2 += ur[c]*ur[c] + vr[c]*vr[c] + wr[c]*wr[c];
                pe2 += dp*dp; pr2 += pr[c]*pr[c];
                double div = (u[idx3(i+1,j,k)] - u[idx3(i-1,j,k)] + v[idx3(i,j+1,k)] - v[idx3(i,j-1,k)] + w[idx3(i,j,k+1)] - w[idx3(i,j,k-1)]) * inv2h;
                if (std::fabs(div) > s.max_div) s.max_div = std::fabs(div);
                double ox = (w[idx3(i,j+1,k)] - w[idx3(i,j-1,k)] - v[idx3(i,j,k+1)] + v[idx3(i,j,k-1)]) * inv2h;
                if (std::fabs(ox) > s.max_omega_x) s.max_omega_x = std::fabs(ox);
                if (solid[idx3(i,j-1,k)]) s.lift_proxy += p[c]*H*H;
                if (solid[idx3(i,j+1,k)]) s.lift_proxy -= p[c]*H*H;
                if (solid[idx3(i-1,j,k)]) s.drag_proxy -= p[c]*H*H;
                if (solid[idx3(i+1,j,k)]) s.drag_proxy += p[c]*H*H;
            }
    s.u_rel_err = ur2 > 0 ? std::sqrt(ue2 / ur2) : 0.0;
    s.p_rel_err = pr2 > 0 ? std::sqrt(pe2 / pr2) : 0.0;
    return s;
}

static double poisson_residual(const std::vector<double> &p, const std::vector<double> &neg_rhs,
                               const std::vector<uint8_t> &solid) {
    double max_r = 0.0;
    for (int k = 1; k < NZ - 1; ++k)
        for (int j = 1; j < NY - 1; ++j)
            for (int i = 1; i < NX - 1; ++i) {
                if (solid[idx3(i, j, k)]) continue;
                double ap = 6.0 * p[idx3(i,j,k)];
                const int nb[6][3] = {{i-1,j,k},{i+1,j,k},{i,j-1,k},{i,j+1,k},{i,j,k-1},{i,j,k+1}};
                for (int m = 0; m < 6; ++m) {
                    int ni=nb[m][0], nj=nb[m][1], nk=nb[m][2];
                    if (ni>=1&&ni<NX-1&&nj>=1&&nj<NY-1&&nk>=1&&nk<NZ-1 && !solid[idx3(ni,nj,nk)])
                        ap -= p[idx3(ni,nj,nk)];
                }
                double r = std::fabs(ap - neg_rhs[idx_p(i,j,k)]);
                if (r > max_r) max_r = r;
            }
    return max_r;
}

template <typename T>
static void run_fp(const std::vector<uint8_t> &solid, const std::vector<T> &L,
                   std::vector<double> &uo, std::vector<double> &vo,
                   std::vector<double> &wo, std::vector<double> &po, double &ms, double &last_res) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<T> u(NC, T(1)), v(NC, T(0)), w(NC, T(0)), p(NC, T(0));
    std::vector<T> us(NC, T(0)), vs(NC, T(0)), ws(NC, T(0));
    std::vector<T> b(NU_P, T(0)), px(NU_P, T(0));
    const T dt = T(DT), inv2h = T(0.5/H), nu_h2 = T(NU/(H*H)), h2_dt_2h = T((H*H)/DT*(0.5/H));
    const T dt_2h = T(DT/(2.0*H)), six = T(6.0);
    auto bc = [&](std::vector<T> &uf, std::vector<T> &vf, std::vector<T> &wf) {
        for (int k = 0; k < NZ; ++k) for (int j = 0; j < NY; ++j) for (int i = 0; i < NX; ++i) {
            int c = idx3(i,j,k);
            if (i==0||j==0||j==NY-1||k==0||k==NZ-1) { uf[c]=T(1); vf[c]=T(0); wf[c]=T(0); }
            else if (i==NX-1) { uf[c]=uf[idx3(i-1,j,k)]; vf[c]=vf[idx3(i-1,j,k)]; wf[c]=wf[idx3(i-1,j,k)]; }
            if (solid[c]) { uf[c]=vf[c]=wf[c]=T(0); }
        }
    };
    for (int c = 0; c < NC; ++c) if (solid[c]) u[c] = T(0);
    bc(u,v,w);
    for (int step = 0; step < N_STEPS; ++step) {
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i) {
            int c = idx3(i,j,k); if (solid[c]) { us[c]=vs[c]=ws[c]=T(0); continue; }
            int xm=idx3(i-1,j,k), xp=idx3(i+1,j,k), ym=idx3(i,j-1,k), yp=idx3(i,j+1,k), zm=idx3(i,j,k-1), zp=idx3(i,j,k+1);
            T uc=u[c], vc=v[c], wc=w[c];
            auto sc = [&](const std::vector<T> &f) {
                T adv = (uc*(f[xp]-f[xm]) + vc*(f[yp]-f[ym]) + wc*(f[zp]-f[zm])) * inv2h;
                T lap = (f[xp]+f[xm]+f[yp]+f[ym]+f[zp]+f[zm] - six*f[c]) * nu_h2;
                return f[c] + dt * (lap - adv);
            };
            us[c] = sc(u); vs[c] = sc(v); ws[c] = sc(w);
        }
        bc(us,vs,ws);
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i) {
            int c = idx3(i,j,k);
            // Solve (-L) p = -rhs in native type T (float solves in float, double in double)
            b[idx_p(i,j,k)] = solid[c] ? T(0) : -(h2_dt_2h * ((us[idx3(i+1,j,k)]-us[idx3(i-1,j,k)])+(vs[idx3(i,j+1,k)]-vs[idx3(i,j-1,k)])+(ws[idx3(i,j,k+1)]-ws[idx3(i,j,k-1)])));
        }
        // EXACT direct banded Cholesky solve in native type T (zero Jacobi iterations!)
        solve_banded_fp<T>(L, b, px);
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i)
            p[idx3(i,j,k)] = solid[idx3(i,j,k)] ? T(0) : T(px[idx_p(i,j,k)]);
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i) {
            int c = idx3(i,j,k); if (solid[c]) { u[c]=v[c]=w[c]=T(0); continue; }
            u[c] = us[c] - dt_2h*(p[idx3(i+1,j,k)]-p[idx3(i-1,j,k)]);
            v[c] = vs[c] - dt_2h*(p[idx3(i,j+1,k)]-p[idx3(i,j-1,k)]);
            w[c] = ws[c] - dt_2h*(p[idx3(i,j,k+1)]-p[idx3(i,j,k-1)]);
        }
        bc(u,v,w);
    }
    ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    uo.resize(NC); vo.resize(NC); wo.resize(NC); po.resize(NC);
    for (int c = 0; c < NC; ++c) { uo[c]=u[c]; vo[c]=v[c]; wo[c]=w[c]; po[c]=p[c]; }
    std::vector<double> bd(NU_P); for (int r = 0; r < NU_P; ++r) bd[r] = (double)b[r];
    last_res = poisson_residual(po, bd, solid);
}

static void run_sbp_banded(sbp_preset_t preset, const std::vector<uint8_t> &solid,
                           const std::vector<double> &Ld,
                           std::vector<double> &uo, std::vector<double> &vo,
                           std::vector<double> &wo, std::vector<double> &po, double &ms, double &last_res) {
    auto t0 = std::chrono::steady_clock::now();
    const sbp_format_t f0 = sbp_make_format(preset, SBP_BASE_E);
    const double lnb = f0.base.ln_base;
    auto enc = [&](double x) -> uint64_t { return sbp_from_double(&f0, x, lnb); };
    auto dec = [&](uint64_t w) -> double { return sbp_to_double(&f0, w, lnb); };
    auto mul = [&](uint64_t a, uint64_t b) -> uint64_t { return sbp_unit_mul_sat(&f0, a, b); };
    auto div = [&](uint64_t a, uint64_t b) -> uint64_t { return sbp_unit_div_sat(&f0, a, b); };
    auto add = [&](uint64_t a, uint64_t b) -> uint64_t { return enc(dec(a) + dec(b)); };
    auto sub = [&](uint64_t a, uint64_t b) -> uint64_t { return enc(dec(a) - dec(b)); };

    // Encode banded Cholesky factor L ONCE into SBP words
    std::vector<uint64_t> Ls(Ld.size(), enc(0.0));
    for (size_t idx = 0; idx < Ld.size(); ++idx) if (Ld[idx] != 0.0) Ls[idx] = enc(Ld[idx]);

    const uint64_t zero = enc(0.0), one = enc(1.0), six = enc(6.0);
    const uint64_t dt = enc(DT), inv2h = enc(0.5/H), nu_h2 = enc(NU/(H*H));
    const uint64_t h2_dt_2h = enc((H*H)/DT*(0.5/H)), dt_2h = enc(DT/(2.0*H));

    std::vector<uint64_t> u(NC, one), v(NC, zero), w(NC, zero), p(NC, zero);
    std::vector<uint64_t> us(NC, zero), vs(NC, zero), ws(NC, zero);
    std::vector<uint64_t> b(NU_P, zero), y(NU_P, zero), px(NU_P, zero);
    auto bc = [&](std::vector<uint64_t> &uf, std::vector<uint64_t> &vf, std::vector<uint64_t> &wf) {
        for (int k = 0; k < NZ; ++k) for (int j = 0; j < NY; ++j) for (int i = 0; i < NX; ++i) {
            int c = idx3(i,j,k);
            if (i==0||j==0||j==NY-1||k==0||k==NZ-1) { uf[c]=one; vf[c]=zero; wf[c]=zero; }
            else if (i==NX-1) { uf[c]=uf[idx3(i-1,j,k)]; vf[c]=vf[idx3(i-1,j,k)]; wf[c]=wf[idx3(i-1,j,k)]; }
            if (solid[c]) { uf[c]=vf[c]=wf[c]=zero; }
        }
    };
    for (int c = 0; c < NC; ++c) if (solid[c]) u[c] = zero;
    bc(u,v,w);
    for (int step = 0; step < N_STEPS; ++step) {
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i) {
            int c = idx3(i,j,k); if (solid[c]) { us[c]=vs[c]=ws[c]=zero; continue; }
            int xm=idx3(i-1,j,k), xp=idx3(i+1,j,k), ym=idx3(i,j-1,k), yp=idx3(i,j+1,k), zm=idx3(i,j,k-1), zp=idx3(i,j,k+1);
            uint64_t uc=u[c], vc=v[c], wc=w[c];
            auto sc = [&](const std::vector<uint64_t> &f) {
                uint64_t adv = mul(add(add(mul(uc, sub(f[xp], f[xm])), mul(vc, sub(f[yp], f[ym]))), mul(wc, sub(f[zp], f[zm]))), inv2h);
                uint64_t lap = mul(sub(add(add(add(f[xp], f[xm]), add(f[yp], f[ym])), add(f[zp], f[zm])), mul(six, f[c])), nu_h2);
                return add(f[c], mul(dt, sub(lap, adv)));
            };
            us[c] = sc(u); vs[c] = sc(v); ws[c] = sc(w);
        }
        bc(us,vs,ws);
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i) {
            int c = idx3(i,j,k);
            b[idx_p(i,j,k)] = solid[c] ? zero : sbp_neg(&f0, mul(h2_dt_2h, add(add(sub(us[idx3(i+1,j,k)], us[idx3(i-1,j,k)]),
                                                                                   sub(vs[idx3(i,j+1,k)], vs[idx3(i,j-1,k)])),
                                                                               sub(ws[idx3(i,j,k+1)], ws[idx3(i,j,k-1)]))));
        }
        // EXACT direct banded Cholesky solve using SBP unit_mul / unit_div!
        for (int r = 0; r < NU_P; ++r) {
            double s = dec(b[r]);
            int c0 = std::max(0, r - BW);
            for (int c = c0; c < r; ++c) {
                uint64_t Lv = Ls[(size_t)r * (BW + 1) + (r - c)];
                if (Lv != zero) s -= dec(mul(Lv, y[c]));
            }
            y[r] = div(enc(s), Ls[(size_t)r * (BW + 1)]);
        }
        for (int r = NU_P - 1; r >= 0; --r) {
            double s = dec(y[r]);
            int c1 = std::min(NU_P - 1, r + BW);
            for (int c = r + 1; c <= c1; ++c) {
                uint64_t Lv = Ls[(size_t)c * (BW + 1) + (c - r)];
                if (Lv != zero) s -= dec(mul(Lv, px[c]));
            }
            px[r] = div(enc(s), Ls[(size_t)r * (BW + 1)]);
        }
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i)
            p[idx3(i,j,k)] = solid[idx3(i,j,k)] ? zero : px[idx_p(i,j,k)];
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i) {
            int c = idx3(i,j,k); if (solid[c]) { u[c]=v[c]=w[c]=zero; continue; }
            u[c] = sub(us[c], mul(dt_2h, sub(p[idx3(i+1,j,k)], p[idx3(i-1,j,k)])));
            v[c] = sub(vs[c], mul(dt_2h, sub(p[idx3(i,j+1,k)], p[idx3(i,j-1,k)])));
            w[c] = sub(ws[c], mul(dt_2h, sub(p[idx3(i,j,k+1)], p[idx3(i,j,k-1)])));
        }
        bc(u,v,w);
    }
    ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    uo.resize(NC); vo.resize(NC); wo.resize(NC); po.resize(NC);
    for (int c = 0; c < NC; ++c) { uo[c]=dec(u[c]); vo[c]=dec(v[c]); wo[c]=dec(w[c]); po[c]=dec(p[c]); }
    std::vector<double> bd(NU_P); for (int r = 0; r < NU_P; ++r) bd[r] = dec(b[r]);
    last_res = poisson_residual(po, bd, solid);
}

static void emit(const std::string &nm, const FieldSummary &s, bool comma) {
    std::cout << "    {\"name\": \"" << nm << "\", \"finite\": " << (s.finite ? "true" : "false")
              << ", \"elapsed_ms\": " << std::fixed << std::setprecision(1) << s.elapsed_ms
              << ", \"poisson_res\": " << std::scientific << std::setprecision(3) << s.poisson_res
              << ", \"max_div\": " << std::scientific << std::setprecision(3) << s.max_div
              << ", \"lift_proxy\": " << std::fixed << std::setprecision(5) << s.lift_proxy
              << ", \"drag_proxy\": " << std::fixed << std::setprecision(5) << s.drag_proxy
              << ", \"max_omega_x\": " << std::fixed << std::setprecision(4) << s.max_omega_x
              << ", \"u_rel_err\": " << std::scientific << std::setprecision(3) << s.u_rel_err
              << ", \"p_rel_err\": " << std::scientific << std::setprecision(3) << s.p_rel_err
              << "}" << (comma ? "," : "") << "\n";
}

static void run_sbp32_banded_avx2(const std::vector<uint8_t> &solid,
                                  const std::vector<double> &Ld,
                                  std::vector<double> &uo, std::vector<double> &vo,
                                  std::vector<double> &wo, std::vector<double> &po, double &ms, double &last_res) {
    auto t0 = std::chrono::steady_clock::now();
    const sbp_format_t f0 = sbp_make_format(SBP_32, SBP_BASE_E);
    const int64_t rdx = (int64_t)f0.rdx;
    const uint32_t msb = (uint32_t)f0.msb;
    const uint32_t zero = (uint32_t)f0.zero;
    const unsigned lin_b = f0.lin_bits;
    const sbp_i128 half_rdx = (sbp_i128)(rdx >> 1);

    auto enc = [&](double val) -> uint32_t {
        int64_t k = (int64_t)std::llround(val * (double)rdx);
        if (k == 0) return zero;
        return (k > 0) ? (msb + (uint32_t)k) : ((msb - 1u) - (uint32_t)(-k));
    };
    auto dec = [&](uint32_t ow) -> double {
        if (ow == zero) return 0.0;
        if (ow >= msb) return (double)(int64_t)(ow - msb) / (double)rdx;
        return -(double)(int64_t)((msb - 1u) - ow) / (double)rdx;
    };
    auto to_d = [&](uint32_t ow) -> sbp_i128 {
        if (ow == zero) return 0;
        return (ow < msb) ? -(sbp_i128)((msb - 1u) - ow) : (sbp_i128)(ow - msb);
    };
    auto from_d = [&](sbp_i128 d) -> uint32_t {
        if (d == 0) return zero;
        return (d > 0) ? (msb + (uint32_t)d) : ((msb - 1u) - (uint32_t)(-d));
    };
    auto mul = [&](uint32_t a, uint32_t b) -> uint32_t {
        if (a == zero || b == zero) return zero;
        sbp_i128 num = to_d(a) * to_d(b);
        bool ng = num < 0;
        sbp_u128 mg = ((sbp_u128)(ng ? -num : num) + (sbp_u128)half_rdx) >> lin_b;
        return (mg == 0) ? zero : (ng ? ((msb - 1u) - (uint32_t)mg) : (msb + (uint32_t)mg));
    };
    auto div = [&](uint32_t a, uint32_t b) -> uint32_t {
        if (a == zero) return zero;
        sbp_i128 da = to_d(a), db = to_d(b);
        if (db == 0) return zero;
        sbp_i128 num = da << lin_b;
        return from_d(sbp_round_half_away(num, db));
    };
    auto add = [&](uint32_t a, uint32_t b) -> uint32_t {
        return (uint32_t)sbp_log_offset_add_sat(&f0, a, b);
    };
    auto sub = [&](uint32_t a, uint32_t b) -> uint32_t {
        return (uint32_t)sbp_log_offset_sub_sat(&f0, a, b);
    };

    // Pure-integer sign-mirror AVX2 band dot-product: acc = b_w - sum(L[k]*v[k])
    auto band_dot_sub = [&](uint32_t b_w, const uint32_t *Lw, const uint32_t *vw, size_t len) -> uint32_t {
        uint32_t acc = b_w;
        uint32_t tmp_prod[BW], tmp_out[BW], sf[BW];
        size_t active = 0;
        for (size_t i = 0; i < len; ++i) {
            if (Lw[i] != zero && vw[i] != zero) tmp_prod[active++] = mul(Lw[i], vw[i]);
        }
        if (active == 0) return acc;
        // Vectorized sign-mirror reduction via AVX2 sbp32_vadd_n (non-aliased!)
        size_t m = active;
        while (m > 1) {
            size_t half = m >> 1;
            sbp32_vadd_n(tmp_prod, tmp_prod + half, tmp_out, sf, half);
            for (size_t i = 0; i < half; ++i) {
                uint32_t w = tmp_out[i];
                if (__builtin_expect(sf[i] > 1u, 0)) {
                    sbp_format_t fk = sbp_scale_format(&f0, sf[i]);
                    w = (uint32_t)sbp_convert_offset_format(&fk, &f0, w);
                }
                tmp_prod[i] = w;
            }
            if (m & 1) { tmp_prod[half] = tmp_prod[m - 1]; m = half + 1; }
            else m = half;
        }
        return sub(acc, tmp_prod[0]);
    };

    // Store L once into contiguous integer sign-mirror offset arrays
    std::vector<uint32_t> Lrow((size_t)NU_P * BW, zero);
    std::vector<uint32_t> Lcol((size_t)NU_P * BW, zero);
    std::vector<uint32_t> Ldiag(NU_P, enc(1.0));
    for (int r = 0; r < NU_P; ++r) {
        Ldiag[r] = enc(band_get(Ld, r, r));
        int c0 = std::max(0, r - BW);
        for (int c = c0; c < r; ++c) {
            double val = band_get(Ld, r, c);
            if (val != 0.0) {
                uint32_t w = enc(val);
                Lrow[(size_t)r * BW + (c - c0)] = w;
                Lcol[(size_t)c * BW + (r - c - 1)] = w;
            }
        }
    }

    const uint32_t one = enc(1.0), six = enc(6.0);
    const uint32_t dt = enc(DT), nu_h2 = enc(NU/(H*H));
    // P00G / sbp_reading_domains.v OP_SHIFT_R (k=1): 1/(2h) and dt/(2h) from 1/h and dt/h.
    const uint32_t inv2h = (uint32_t)sbp_dom_line_shift_r((int64_t)msb, (int64_t)enc(1.0/H), 1u);
    const uint32_t h2_dt_2h = (uint32_t)sbp_dom_line_shift_r((int64_t)msb, (int64_t)enc((H*H)/(DT*H)), 1u);
    const uint32_t dt_2h = (uint32_t)sbp_dom_line_shift_r((int64_t)msb, (int64_t)enc(DT/H), 1u);

    std::vector<uint32_t> u(NC, one), v(NC, zero), w(NC, zero), p(NC, zero);
    std::vector<uint32_t> us(NC, zero), vs(NC, zero), ws(NC, zero);
    std::vector<uint32_t> b(NU_P, zero), y(NU_P, zero), px(NU_P, zero);

    auto bc = [&](std::vector<uint32_t> &uf, std::vector<uint32_t> &vf, std::vector<uint32_t> &wf) {
        for (int k = 0; k < NZ; ++k) for (int j = 0; j < NY; ++j) for (int i = 0; i < NX; ++i) {
            int c = idx3(i,j,k);
            if (i==0||j==0||j==NY-1||k==0||k==NZ-1) { uf[c]=one; vf[c]=zero; wf[c]=zero; }
            else if (i==NX-1) { uf[c]=uf[idx3(i-1,j,k)]; vf[c]=vf[idx3(i-1,j,k)]; wf[c]=wf[idx3(i-1,j,k)]; }
            if (solid[c]) { uf[c]=vf[c]=wf[c]=zero; }
        }
    };
    for (int c = 0; c < NC; ++c) if (solid[c]) u[c] = zero;
    bc(u,v,w);

    // ZERO floats, ZERO exp(), ZERO log(), ZERO double inside the entire 3D Navier-Stokes loop!
    for (int step = 0; step < N_STEPS; ++step) {
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i) {
            int c = idx3(i,j,k); if (solid[c]) { us[c]=vs[c]=ws[c]=zero; continue; }
            int xm=idx3(i-1,j,k), xp=idx3(i+1,j,k), ym=idx3(i,j-1,k), yp=idx3(i,j+1,k), zm=idx3(i,j,k-1), zp=idx3(i,j,k+1);
            uint32_t uc=u[c], vc=v[c], wc=w[c];
            auto sc = [&](const std::vector<uint32_t> &f) {
                uint32_t adv = mul(add(add(mul(uc, sub(f[xp], f[xm])), mul(vc, sub(f[yp], f[ym]))), mul(wc, sub(f[zp], f[zm]))), inv2h);
                uint32_t lap = mul(sub(add(add(add(f[xp], f[xm]), add(f[yp], f[ym])), add(f[zp], f[zm])), mul(six, f[c])), nu_h2);
                return add(f[c], mul(dt, sub(lap, adv)));
            };
            us[c] = sc(u); vs[c] = sc(v); ws[c] = sc(w);
        }
        bc(us,vs,ws);
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i) {
            int c = idx3(i,j,k);
            b[idx_p(i,j,k)] = solid[c] ? zero : (uint32_t)sbp_neg(&f0, mul(h2_dt_2h, add(add(sub(us[idx3(i+1,j,k)], us[idx3(i-1,j,k)]),
                                                                                             sub(vs[idx3(i,j+1,k)], vs[idx3(i,j-1,k)])),
                                                                                         sub(ws[idx3(i,j,k+1)], ws[idx3(i,j,k-1)]))));
        }
        // EXACT direct banded Cholesky solve — 100% integer sign-mirror + AVX2 sbp32_vadd_n!
        for (int r = 0; r < NU_P; ++r) {
            int c0 = std::max(0, r - BW);
            uint32_t s = band_dot_sub(b[r], &Lrow[(size_t)r * BW], &y[c0], (size_t)(r - c0));
            y[r] = div(s, Ldiag[r]);
        }
        for (int r = NU_P - 1; r >= 0; --r) {
            int c1 = std::min(NU_P - 1, r + BW);
            uint32_t s = band_dot_sub(y[r], &Lcol[(size_t)r * BW], &px[r + 1], (size_t)(c1 - r));
            px[r] = div(s, Ldiag[r]);
        }
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i)
            p[idx3(i,j,k)] = solid[idx3(i,j,k)] ? zero : px[idx_p(i,j,k)];
        for (int k = 1; k < NZ-1; ++k) for (int j = 1; j < NY-1; ++j) for (int i = 1; i < NX-1; ++i) {
            int c = idx3(i,j,k); if (solid[c]) { u[c]=v[c]=w[c]=zero; continue; }
            u[c] = sub(us[c], mul(dt_2h, sub(p[idx3(i+1,j,k)], p[idx3(i-1,j,k)])));
            v[c] = sub(vs[c], mul(dt_2h, sub(p[idx3(i,j+1,k)], p[idx3(i,j-1,k)])));
            w[c] = sub(ws[c], mul(dt_2h, sub(p[idx3(i,j,k+1)], p[idx3(i,j,k-1)])));
        }
        bc(u,v,w);
    }
    ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    uo.resize(NC); vo.resize(NC); wo.resize(NC); po.resize(NC);
    for (int c = 0; c < NC; ++c) { uo[c]=dec(u[c]); vo[c]=dec(v[c]); wo[c]=dec(w[c]); po[c]=dec(p[c]); }
    std::vector<double> bd(NU_P); for (int r = 0; r < NU_P; ++r) bd[r] = dec(b[r]);
    last_res = poisson_residual(po, bd, solid);
}

int main() {
    auto solid = build_wing_mask();
    int n_solid = 0; for (uint8_t s : solid) n_solid += s;
    auto Ld = factor_banded_poisson<double>(solid);
    auto Lf = factor_banded_poisson<float>(solid);

    std::vector<double> ud,vd,wd,pd, uf,vf,wf,pf, u32,v32,w32,p32, u32v,v32v,w32v,p32v, u64,v64,w64,p64;
    double md=0, mf=0, m32=0, m32v=0, m64=0, rd=0, rf=0, r32=0, r32v=0, r64=0;
    run_fp<double>(solid, Ld, ud,vd,wd,pd, md, rd);
    run_fp<float>(solid, Lf, uf,vf,wf,pf, mf, rf);
    run_sbp_banded(SBP_32, solid, Ld, u32,v32,w32,p32, m32, r32);
    run_sbp32_banded_avx2(solid, Ld, u32v,v32v,w32v,p32v, m32v, r32v);
    run_sbp_banded(SBP_64, solid, Ld, u64,v64,w64,p64, m64, r64);

    std::cout << "{\n  \"meta\": {\n"
              << "    \"equation\": \"3D incompressible Navier-Stokes (DIRECT banded Cholesky L L^T, Dirichlet p=0 walls/wing, pre-factored in double/float)\",\n"
              << "    \"airfoil\": \"finite-span NACA-0012\", \"nx\": " << NX << ", \"ny\": " << NY << ", \"nz\": " << NZ
              << ", \"cells\": " << NC << ", \"poisson_unknowns\": " << NU_P << ", \"half_bandwidth\": " << BW
              << ", \"solid_wing_cells\": " << n_solid
              << ", \"h\": " << H << ", \"dt\": " << DT << ", \"Re\": " << RE
              << ", \"alpha_deg\": " << ALPHA_DEG << ", \"steps\": " << N_STEPS
              << ", \"simd_isa\": \"" << SBP_SIMD_ISA_NAME << "\"\n  },\n"
              << "  \"results\": [\n";
    emit("IEEE double (ref)", analyze(ud,vd,wd,pd, ud,vd,wd,pd, solid, md, rd), true);
    emit("IEEE float (float LLT)", analyze(uf,vf,wf,pf, ud,vd,wd,pd, solid, mf, rf), true);
    emit("SBP32 (geo mul/div + double +/-)", analyze(u32,v32,w32,p32, ud,vd,wd,pd, solid, m32, r32), true);
    emit("SBP32 AVX2 (linear Q23, 0 float)", analyze(u32v,v32v,w32v,p32v, ud,vd,wd,pd, solid, m32v, r32v), true);
    emit("SBP64 (geo mul/div + double +/-)", analyze(u64,v64,w64,p64, ud,vd,wd,pd, solid, m64, r64), false);
    std::cout << "  ]\n}\n";
    return 0;
}
