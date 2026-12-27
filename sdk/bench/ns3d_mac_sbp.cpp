// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
//
// 3D Incompressible Navier-Stokes — COMPATIBLE STAGGERED MAC PROJECTION
//   D . G == L_7pt (exact discrete compatibility -> max |div u| ~ machine precision!)
//   - Pressure p at cell centers (nx * ny * nz)
//   - Velocity u on x-faces ((nx+1)*ny*nz), v on y-faces (nx*(ny+1)*nz), w on z-faces (nx*ny*(nz+1))
//   - Boundary conditions:
//       * Solid NACA-0012 wing cells: no-slip / no-penetration (face vel = 0), Neumann dp/dn = 0
//       * Lateral walls (j=0,ny-1; k=0,nz-1): free-slip (normal vel = 0), Neumann dp/dn = 0
//       * Inflow (i=0): u = U_IN, Neumann dp/dn = 0
//       * Outflow (i=nx-1): Dirichlet p = 0 (makes discrete -L_7pt strictly SPD!)
//   - Direct banded Cholesky (L L^T) pressure-Poisson solve (ZERO Jacobi iterations!)
//
// Build:
//   g++ -O2 -mavx2 -std=gnu++20 -I sdk/c /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o \
//       sdk/bench/ns3d_mac_sbp.cpp -o /tmp/ns3d_mac_sbp -lm

#include <algorithm>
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

static constexpr double DT = 0.005;
static constexpr double U_IN = 1.0;

struct Grid {
    int nx, ny, nz;
    int nc;
    int bw;
    double h;
    std::vector<uint8_t> solid;      // [nx*ny*nz]
    std::vector<int> cell_to_row;    // [nx*ny*nz] -> [0..nu_p-1] or -1
    int nu_p;

    int cid(int i, int j, int k) const { return (k * ny + j) * nx + i; }
    int uid(int i, int j, int k) const { return (k * ny + j) * (nx + 1) + i; }
    int vid(int i, int j, int k) const { return (k * (ny + 1) + j) * nx + i; }
    int wid(int i, int j, int k) const { return (k * ny + j) * nx + i; }
    int nu() const { return (nx + 1) * ny * nz; }
    int nv() const { return nx * (ny + 1) * nz; }
    int nw() const { return nx * ny * (nz + 1); }

    bool is_fluid(int i, int j, int k) const {
        if (i < 0 || i >= nx || j < 0 || j >= ny || k < 0 || k >= nz) return false;
        return !solid[cid(i, j, k)];
    }
    bool is_outflow(int i) const { return i == nx; }
};

static Grid build_grid(int nx, int ny, int nz, double h) {
    Grid g;
    g.nx = nx; g.ny = ny; g.nz = nz;
    g.nc = nx * ny * nz;
    g.bw = nx * ny;
    g.h = h;
    g.solid.assign(g.nc, 0);

    // Finite-span NACA-0012 wing (alpha = 8 deg) centered at (0.38*nx, 0.50*ny, 0.50*nz)
    const double alpha = 8.0 * M_PI / 180.0;
    const double ca = std::cos(alpha), sa = std::sin(alpha);
    const double x0 = 0.25 * (nx - 1) * h;
    const double y0 = 0.50 * (ny - 1) * h;
    const double z0 = 0.50 * (nz - 1) * h;
    const double chord = 0.30 * (nx - 1) * h;
    const double half_span = 0.30 * (nz - 1) * h;

    for (int k = 0; k < nz; ++k) {
        double z = k * h - z0;
        if (std::fabs(z) > half_span) continue;
        for (int j = 0; j < ny; ++j) {
            double y = j * h - y0;
            for (int i = 1; i < nx - 1; ++i) {
                double x = i * h - x0;
                double xc = (x * ca + y * sa) / chord;
                double yc = (-x * sa + y * ca) / chord;
                if (xc >= 0.0 && xc <= 1.0) {
                    double yt = 5.0 * 0.12 * (0.2969 * std::sqrt(xc) - 0.1260 * xc
                                - 0.3516 * xc * xc + 0.2843 * xc * xc * xc
                                - 0.1015 * xc * xc * xc * xc);
                    if (std::fabs(yc) <= yt) g.solid[g.cid(i, j, k)] = 1;
                }
            }
        }
    }

    g.cell_to_row.assign(g.nc, -1);
    g.nu_p = 0;
    for (int idx = 0; idx < g.nc; ++idx)
        if (!g.solid[idx]) g.cell_to_row[idx] = g.nu_p++;
    return g;
}

// Banded Cholesky factor of exact MAC compatible negative Laplacian (-D*G)
// Stored as lower triangular L[(size_t)r * (bw+1) + (r-c)] for c in [max(0,r-bw)..r]
template <typename T>
static std::vector<T> factor_mac_laplacian(const Grid &g) {
    const int N = g.nu_p, BW = g.bw;
    std::vector<T> L((size_t)N * (BW + 1), T(0));
    const int di[6] = {-1, 1, 0, 0, 0, 0};
    const int dj[6] = {0, 0, -1, 1, 0, 0};
    const int dk[6] = {0, 0, 0, 0, -1, 1};

    for (int k = 0; k < g.nz; ++k)
      for (int j = 0; j < g.ny; ++j)
        for (int i = 0; i < g.nx; ++i) {
            int r = g.cell_to_row[g.cid(i, j, k)];
            if (r < 0) continue;
            T diag = T(0);
            for (int d = 0; d < 6; ++d) {
                int ni = i + di[d], nj = j + dj[d], nk = k + dk[d];
                if (g.is_outflow(ni)) {
                    // Outflow face: Dirichlet p = 0 -> contributes +1 to diagonal, no off-diag
                    diag += T(1);
                } else if (g.is_fluid(ni, nj, nk)) {
                    diag += T(1);
                    int c = g.cell_to_row[g.cid(ni, nj, nk)];
                    if (c < r) L[(size_t)r * (BW + 1) + (r - c)] = T(-1);
                }
                // Solid/wall/inflow: Neumann dp/dn = 0 -> contributes 0
            }
            L[(size_t)r * (BW + 1) + 0] = diag;
        }

    // In-place banded Cholesky L L^T = A
    for (int r = 0; r < N; ++r) {
        int c0 = std::max(0, r - BW);
        for (int c = c0; c <= r; ++c) {
            T s = L[(size_t)r * (BW + 1) + (r - c)];
            int m0 = std::max(0, r - BW);
            for (int m = m0; m < c; ++m)
                s -= L[(size_t)r * (BW + 1) + (r - m)] * L[(size_t)c * (BW + 1) + (c - m)];
            if (c == r) L[(size_t)r * (BW + 1) + 0] = std::sqrt(s);
            else L[(size_t)r * (BW + 1) + (r - c)] = s / L[(size_t)c * (BW + 1) + 0];
        }
    }
    return L;
}

template <typename T>
static void solve_banded_fp(const Grid &g, const std::vector<T> &L,
                            const std::vector<T> &rhs, std::vector<T> &p, T &res_out) {
    const int N = g.nu_p, BW = g.bw;
    std::vector<T> y(N, T(0));
    p.assign(N, T(0));
    for (int r = 0; r < N; ++r) {
        T s = rhs[r];
        for (int c = std::max(0, r - BW); c < r; ++c)
            s -= L[(size_t)r * (BW + 1) + (r - c)] * y[c];
        y[r] = s / L[(size_t)r * (BW + 1) + 0];
    }
    for (int r = N - 1; r >= 0; --r) {
        T s = y[r];
        for (int c = r + 1; c < std::min(N, r + BW + 1); ++c)
            s -= L[(size_t)c * (BW + 1) + (c - r)] * p[c];
        p[r] = s / L[(size_t)r * (BW + 1) + 0];
    }
    // Check residual ||A p - rhs||_inf
    const int di[6] = {-1, 1, 0, 0, 0, 0};
    const int dj[6] = {0, 0, -1, 1, 0, 0};
    const int dk[6] = {0, 0, 0, 0, -1, 1};
    T mx = T(0);
    for (int k = 0; k < g.nz; ++k)
      for (int j = 0; j < g.ny; ++j)
        for (int i = 0; i < g.nx; ++i) {
            int r = g.cell_to_row[g.cid(i, j, k)];
            if (r < 0) continue;
            T Ap = T(0);
            for (int d = 0; d < 6; ++d) {
                int ni = i + di[d], nj = j + dj[d], nk = k + dk[d];
                if (g.is_outflow(ni)) Ap += p[r];
                else if (g.is_fluid(ni, nj, nk)) Ap += (p[r] - p[g.cell_to_row[g.cid(ni, nj, nk)]]);
            }
            T e = std::fabs(Ap - rhs[r]);
            if (e > mx) mx = e;
        }
    res_out = mx;
}

template <typename T>
static double compute_max_div(const Grid &g, const std::vector<T> &u,
                              const std::vector<T> &v, const std::vector<T> &w) {
    double mx = 0.0;
    for (int k = 0; k < g.nz; ++k)
      for (int j = 0; j < g.ny; ++j)
        for (int i = 0; i < g.nx; ++i) {
            if (g.solid[g.cid(i, j, k)]) continue;
            double d = ((double)u[g.uid(i + 1, j, k)] - (double)u[g.uid(i, j, k)]
                      + (double)v[g.vid(i, j + 1, k)] - (double)v[g.vid(i, j, k)]
                      + (double)w[g.wid(i, j, k + 1)] - (double)w[g.wid(i, j, k)]) / g.h;
            if (std::fabs(d) > mx) mx = std::fabs(d);
        }
    return mx;
}

struct Stats {
    std::string name;
    double elapsed_ms = 0.0;
    double poisson_res = 0.0;
    double max_div = 0.0;
    double u_rel_err = 0.0;
    double p_rel_err = 0.0;
};

template <typename T>
static Stats run_fp(const Grid &g, double Re, int steps,
                    std::vector<double> &uo, std::vector<double> &po,
                    const std::vector<double> *uref, const std::vector<double> *pref,
                    const std::string &name) {
    auto t0 = std::chrono::steady_clock::now();
    const T nu = T(1.0 / Re), dt = T(DT), inv_h = T(1.0 / g.h), h_dt = T(g.h / DT), dt_h = T(DT / g.h);
    auto L = factor_mac_laplacian<T>(g);
    std::vector<T> u(g.nu(), T(U_IN)), v(g.nv(), T(0)), w(g.nw(), T(0));
    std::vector<T> un(g.nu(), T(0)), vn(g.nv(), T(0)), wn(g.nw(), T(0));
    std::vector<T> rhs(g.nu_p, T(0)), p(g.nu_p, T(0));

    auto apply_bc = [&]() {
        for (int k = 0; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            u[g.uid(0, j, k)] = T(U_IN);
        for (int k = 0; k < g.nz; ++k)
          for (int i = 0; i < g.nx; ++i) {
              v[g.vid(i, 0, k)] = T(0); v[g.vid(i, g.ny, k)] = T(0);
          }
        for (int j = 0; j < g.ny; ++j)
          for (int i = 0; i < g.nx; ++i) {
              w[g.wid(i, j, 0)] = T(0); w[g.wid(i, j, g.nz)] = T(0);
          }
        // Solid wing no-penetration
        for (int k = 0; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            for (int i = 0; i < g.nx; ++i) {
                if (!g.solid[g.cid(i, j, k)]) continue;
                u[g.uid(i, j, k)] = T(0); u[g.uid(i + 1, j, k)] = T(0);
                v[g.vid(i, j, k)] = T(0); v[g.vid(i, j + 1, k)] = T(0);
                w[g.wid(i, j, k)] = T(0); w[g.wid(i, j, k + 1)] = T(0);
            }
    };

    T last_res = T(0);
    for (int st = 0; st < steps; ++st) {
        apply_bc();
        un = u; vn = v; wn = w;
        // Explicit viscous diffusion on interior faces (stable for Re=100..1000, dt=0.005, h=0.125)
        for (int k = 1; k < g.nz - 1; ++k)
          for (int j = 1; j < g.ny - 1; ++j)
            for (int i = 1; i < g.nx; ++i) {
                if (!g.is_fluid(i - 1, j, k) || !g.is_fluid(i, j, k)) continue;
                T uc = u[g.uid(i, j, k)];
                T lap = (u[g.uid(i+1,j,k)] + u[g.uid(i-1,j,k)] + u[g.uid(i,j+1,k)]
                       + u[g.uid(i,j-1,k)] + u[g.uid(i,j,k+1)] + u[g.uid(i,j,k-1)] - T(6)*uc) * inv_h * inv_h;
                T du_dx = (uc >= T(0)) ? (uc - u[g.uid(i-1,j,k)]) * inv_h : (u[g.uid(i+1,j,k)] - uc) * inv_h;
                un[g.uid(i, j, k)] = uc + dt * (nu * lap - uc * du_dx);
            }
        u.swap(un); v.swap(vn); w.swap(wn);
        apply_bc();

        // Compatible MAC divergence RHS: -D*u* * (h / dt)
        for (int k = 0; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            for (int i = 0; i < g.nx; ++i) {
                int r = g.cell_to_row[g.cid(i, j, k)];
                if (r < 0) continue;
                T div_u = u[g.uid(i+1,j,k)] - u[g.uid(i,j,k)]
                        + v[g.vid(i,j+1,k)] - v[g.vid(i,j,k)]
                        + w[g.wid(i,j,k+1)] - w[g.wid(i,j,k)];
                rhs[r] = -div_u * h_dt;
            }
        solve_banded_fp<T>(g, L, rhs, p, last_res);

        // Compatible MAC gradient projection: u = u* - (dt / h) * G*p
        for (int k = 0; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            for (int i = 1; i <= g.nx; ++i) {
                if (!g.is_fluid(i - 1, j, k)) continue;
                if (g.is_outflow(i)) {
                    T pl = p[g.cell_to_row[g.cid(i - 1, j, k)]];
                    u[g.uid(i, j, k)] -= dt_h * (T(0) - pl);
                } else if (g.is_fluid(i, j, k)) {
                    T pl = p[g.cell_to_row[g.cid(i - 1, j, k)]];
                    T pr = p[g.cell_to_row[g.cid(i, j, k)]];
                    u[g.uid(i, j, k)] -= dt_h * (pr - pl);
                }
            }
        for (int k = 0; k < g.nz; ++k)
          for (int j = 1; j < g.ny; ++j)
            for (int i = 0; i < g.nx; ++i) {
                if (!g.is_fluid(i, j - 1, k) || !g.is_fluid(i, j, k)) continue;
                T pl = p[g.cell_to_row[g.cid(i, j - 1, k)]];
                T pr = p[g.cell_to_row[g.cid(i, j, k)]];
                v[g.vid(i, j, k)] -= dt_h * (pr - pl);
            }
        for (int k = 1; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            for (int i = 0; i < g.nx; ++i) {
                if (!g.is_fluid(i, j, k - 1) || !g.is_fluid(i, j, k)) continue;
                T pl = p[g.cell_to_row[g.cid(i, j, k - 1)]];
                T pr = p[g.cell_to_row[g.cid(i, j, k)]];
                w[g.wid(i, j, k)] -= dt_h * (pr - pl);
            }
    }

    auto t1 = std::chrono::steady_clock::now();
    Stats s;
    s.name = name;
    s.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    s.poisson_res = (double)last_res;
    s.max_div = compute_max_div(g, u, v, w);
    uo.resize(u.size()); po.resize(p.size());
    for (size_t i = 0; i < u.size(); ++i) uo[i] = (double)u[i];
    for (size_t i = 0; i < p.size(); ++i) po[i] = (double)p[i];
    if (uref && pref) {
        double ue2 = 0, ur2 = 0, pe2 = 0, pr2 = 0;
        for (size_t i = 0; i < uo.size(); ++i) { double d = uo[i] - (*uref)[i]; ue2 += d*d; ur2 += (*uref)[i]*(*uref)[i]; }
        for (size_t i = 0; i < po.size(); ++i) { double d = po[i] - (*pref)[i]; pe2 += d*d; pr2 += (*pref)[i]*(*pref)[i]; }
        s.u_rel_err = (ur2 > 0) ? std::sqrt(ue2 / ur2) : 0.0;
        s.p_rel_err = (pr2 > 0) ? std::sqrt(pe2 / pr2) : 0.0;
    }
    return s;
}

// Pure-integer sign-mirror SBP32/SBP64 compatible MAC solver (0 exp/log/double in solve!)
template <sbp_preset_t PRESET>
static Stats run_sbp_mac(const Grid &g, double Re, int steps,
                         const std::vector<double> &uref, const std::vector<double> &pref,
                         const std::string &name) {
    auto t0 = std::chrono::steady_clock::now();
    const sbp_format_t f0 = sbp_make_format(PRESET, SBP_BASE_E);
    const uint64_t msb = f0.msb, zero = f0.zero;
    const unsigned sh = f0.lin_bits;
    const double sc = std::ldexp(1.0, (int)sh);
    const sbp_i128 half = (sbp_i128)1 << (sh - 1);

    auto enc = [&](double x) -> uint64_t {
        if (x == 0.0) return zero;
        sbp_i128 d = (sbp_i128)std::llround(x * sc);
        if (d == 0) return zero;
        return (d > 0) ? (msb + (uint64_t)d) : ((msb - 1ULL) - (uint64_t)(-d));
    };
    auto dec = [&](uint64_t w) -> double {
        if (w == zero) return 0.0;
        sbp_i128 d = (w >= msb) ? (sbp_i128)(w - msb) : -(sbp_i128)((msb - 1ULL) - w);
        return std::ldexp((double)d, -(int)sh);
    };
    auto to_d = [&](uint64_t w) -> sbp_i128 {
        if (w == zero) return 0;
        return (w >= msb) ? (sbp_i128)(w - msb) : -(sbp_i128)((msb - 1ULL) - w);
    };
    auto from_d = [&](sbp_i128 d) -> uint64_t {
        if (d == 0) return zero;
        return (d > 0) ? (msb + (uint64_t)d) : ((msb - 1ULL) - (uint64_t)(-d));
    };
    auto add = [&](uint64_t a, uint64_t b) { return sbp_log_offset_add_sat(&f0, a, b); };
    auto sub = [&](uint64_t a, uint64_t b) { return sbp_log_offset_sub_sat(&f0, a, b); };
    auto mul = [&](uint64_t a, uint64_t b) -> uint64_t {
        if (a == zero || b == zero) return zero;
        sbp_i128 pr = to_d(a) * to_d(b);
        return from_d((pr >= 0) ? ((pr + half) >> sh) : -(((-pr) + half) >> sh));
    };
    auto div = [&](uint64_t a, uint64_t b) -> uint64_t {
        if (a == zero) return zero;
        sbp_i128 num = to_d(a) << sh, den = to_d(b);
        if (den == 0) return zero;
        bool ng = (num < 0) ^ (den < 0);
        sbp_u128 an = (sbp_u128)(num < 0 ? -num : num), ad = (sbp_u128)(den < 0 ? -den : den);
        sbp_u128 q = (an + (ad >> 1)) / ad;
        return from_d(ng ? -(sbp_i128)q : (sbp_i128)q);
    };

    auto Ld = factor_mac_laplacian<double>(g);
    const int N = g.nu_p, BW = g.bw;
    std::vector<uint64_t> L(Ld.size());
    for (size_t i = 0; i < Ld.size(); ++i) L[i] = enc(Ld[i]);

    const uint64_t nu = enc(1.0 / Re), dt = enc(DT), inv_h = enc(1.0 / g.h);
    const uint64_t h_dt = enc(g.h / DT), dt_h = enc(DT / g.h), u_in = enc(U_IN), six = enc(6.0);
    std::vector<uint64_t> u(g.nu(), u_in), v(g.nv(), zero), w(g.nw(), zero);
    std::vector<uint64_t> un(g.nu(), zero), vn(g.nv(), zero), wn(g.nw(), zero);
    std::vector<uint64_t> rhs(N, zero), y(N, zero), p(N, zero);

    auto apply_bc = [&]() {
        for (int k = 0; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            u[g.uid(0, j, k)] = u_in;
        for (int k = 0; k < g.nz; ++k)
          for (int i = 0; i < g.nx; ++i) {
              v[g.vid(i, 0, k)] = zero; v[g.vid(i, g.ny, k)] = zero;
          }
        for (int j = 0; j < g.ny; ++j)
          for (int i = 0; i < g.nx; ++i) {
              w[g.wid(i, j, 0)] = zero; w[g.wid(i, j, g.nz)] = zero;
          }
        for (int k = 0; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            for (int i = 0; i < g.nx; ++i) {
                if (!g.solid[g.cid(i, j, k)]) continue;
                u[g.uid(i, j, k)] = zero; u[g.uid(i + 1, j, k)] = zero;
                v[g.vid(i, j, k)] = zero; v[g.vid(i, j + 1, k)] = zero;
                w[g.wid(i, j, k)] = zero; w[g.wid(i, j, k + 1)] = zero;
            }
    };

    const int di[6] = {-1, 1, 0, 0, 0, 0};
    const int dj[6] = {0, 0, -1, 1, 0, 0};
    const int dk[6] = {0, 0, 0, 0, -1, 1};
    double last_res = 0.0;

    for (int st = 0; st < steps; ++st) {
        apply_bc();
        un = u; vn = v; wn = w;
        for (int k = 1; k < g.nz - 1; ++k)
          for (int j = 1; j < g.ny - 1; ++j)
            for (int i = 1; i < g.nx; ++i) {
                if (!g.is_fluid(i - 1, j, k) || !g.is_fluid(i, j, k)) continue;
                uint64_t uc = u[g.uid(i, j, k)];
                uint64_t s = add(add(u[g.uid(i+1,j,k)], u[g.uid(i-1,j,k)]),
                             add(add(u[g.uid(i,j+1,k)], u[g.uid(i,j-1,k)]),
                                 add(u[g.uid(i,j,k+1)], u[g.uid(i,j,k-1)])));
                uint64_t lap = mul(mul(sub(s, mul(six, uc)), inv_h), inv_h);
                uint64_t du = (to_d(uc) >= 0) ? sub(uc, u[g.uid(i-1,j,k)]) : sub(u[g.uid(i+1,j,k)], uc);
                un[g.uid(i, j, k)] = add(uc, mul(dt, sub(mul(nu, lap), mul(uc, mul(du, inv_h)))));
            }
        u.swap(un); v.swap(vn); w.swap(wn);
        apply_bc();

        for (int k = 0; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            for (int i = 0; i < g.nx; ++i) {
                int r = g.cell_to_row[g.cid(i, j, k)];
                if (r < 0) continue;
                uint64_t div_u = add(add(sub(u[g.uid(i+1,j,k)], u[g.uid(i,j,k)]),
                                         sub(v[g.vid(i,j+1,k)], v[g.vid(i,j,k)])),
                                     sub(w[g.wid(i,j,k+1)], w[g.wid(i,j,k)]));
                rhs[r] = mul(sbp_neg(&f0, div_u), h_dt);
            }
        for (int r = 0; r < N; ++r) {
            uint64_t s = rhs[r];
            for (int c = std::max(0, r - BW); c < r; ++c) {
                uint64_t lv = L[(size_t)r * (BW + 1) + (r - c)];
                if (lv != zero) s = sub(s, mul(lv, y[c]));
            }
            y[r] = div(s, L[(size_t)r * (BW + 1) + 0]);
        }
        for (int r = N - 1; r >= 0; --r) {
            uint64_t s = y[r];
            for (int c = r + 1; c < std::min(N, r + BW + 1); ++c) {
                uint64_t lv = L[(size_t)c * (BW + 1) + (c - r)];
                if (lv != zero) s = sub(s, mul(lv, p[c]));
            }
            p[r] = div(s, L[(size_t)r * (BW + 1) + 0]);
        }
        for (int k = 0; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            for (int i = 1; i <= g.nx; ++i) {
                if (!g.is_fluid(i - 1, j, k)) continue;
                if (g.is_outflow(i)) {
                    u[g.uid(i, j, k)] = sub(u[g.uid(i, j, k)], mul(dt_h, sbp_neg(&f0, p[g.cell_to_row[g.cid(i - 1, j, k)]])));
                } else if (g.is_fluid(i, j, k)) {
                    uint64_t pl = p[g.cell_to_row[g.cid(i - 1, j, k)]];
                    uint64_t pr = p[g.cell_to_row[g.cid(i, j, k)]];
                    u[g.uid(i, j, k)] = sub(u[g.uid(i, j, k)], mul(dt_h, sub(pr, pl)));
                }
            }
        for (int k = 0; k < g.nz; ++k)
          for (int j = 1; j < g.ny; ++j)
            for (int i = 0; i < g.nx; ++i) {
                if (!g.is_fluid(i, j - 1, k) || !g.is_fluid(i, j, k)) continue;
                v[g.vid(i, j, k)] = sub(v[g.vid(i, j, k)], mul(dt_h, sub(p[g.cell_to_row[g.cid(i, j, k)]], p[g.cell_to_row[g.cid(i, j - 1, k)]])));
            }
        for (int k = 1; k < g.nz; ++k)
          for (int j = 0; j < g.ny; ++j)
            for (int i = 0; i < g.nx; ++i) {
                if (!g.is_fluid(i, j, k - 1) || !g.is_fluid(i, j, k)) continue;
                w[g.wid(i, j, k)] = sub(w[g.wid(i, j, k)], mul(dt_h, sub(p[g.cell_to_row[g.cid(i, j, k)]], p[g.cell_to_row[g.cid(i, j, k - 1)]])));
            }

        if (st == steps - 1) {
            double mx = 0.0;
            for (int k = 0; k < g.nz; ++k)
              for (int j = 0; j < g.ny; ++j)
                for (int i = 0; i < g.nx; ++i) {
                    int r = g.cell_to_row[g.cid(i, j, k)];
                    if (r < 0) continue;
                    double Ap = 0.0, pr = dec(p[r]);
                    for (int d = 0; d < 6; ++d) {
                        int ni = i + di[d], nj = j + dj[d], nk = k + dk[d];
                        if (g.is_outflow(ni)) Ap += pr;
                        else if (g.is_fluid(ni, nj, nk)) Ap += (pr - dec(p[g.cell_to_row[g.cid(ni, nj, nk)]]));
                    }
                    double e = std::fabs(Ap - dec(rhs[r]));
                    if (e > mx) mx = e;
                }
            last_res = mx;
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    std::vector<double> ud(u.size()), vd(v.size()), wd(w.size()), pd(p.size());
    for (size_t i = 0; i < u.size(); ++i) ud[i] = dec(u[i]);
    for (size_t i = 0; i < v.size(); ++i) vd[i] = dec(v[i]);
    for (size_t i = 0; i < w.size(); ++i) wd[i] = dec(w[i]);
    for (size_t i = 0; i < p.size(); ++i) pd[i] = dec(p[i]);
    Stats s;
    s.name = name;
    s.elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();
    s.poisson_res = last_res;
    s.max_div = compute_max_div(g, ud, vd, wd);
    double ue2 = 0, ur2 = 0, pe2 = 0, pr2 = 0;
    for (size_t i = 0; i < ud.size(); ++i) { double d = ud[i] - uref[i]; ue2 += d*d; ur2 += uref[i]*uref[i]; }
    for (size_t i = 0; i < pd.size(); ++i) { double d = pd[i] - pref[i]; pe2 += d*d; pr2 += pref[i]*pref[i]; }
    s.u_rel_err = (ur2 > 0) ? std::sqrt(ue2 / ur2) : 0.0;
    s.p_rel_err = (pr2 > 0) ? std::sqrt(pe2 / pr2) : 0.0;
    return s;
}

int main() {
    auto emit = [](const Stats &s, bool comma) {
        std::cout << "        {\"name\": \"" << s.name
                  << "\", \"elapsed_ms\": " << std::fixed << std::setprecision(1) << s.elapsed_ms
                  << ", \"poisson_res\": " << std::scientific << std::setprecision(3) << s.poisson_res
                  << ", \"max_div\": " << s.max_div
                  << ", \"u_rel_err\": " << s.u_rel_err
                  << ", \"p_rel_err\": " << s.p_rel_err << "}" << (comma ? "," : "") << "\n";
    };
    auto run_suite = [&](int nx, int ny, int nz, double h, double Re, int steps, bool comma) {
        Grid g = build_grid(nx, ny, nz, h);
        std::vector<double> uref, pref, uf, pf;
        auto s_d  = run_fp<double>(g, Re, steps, uref, pref, nullptr, nullptr, "IEEE double (MAC ref)");
        auto s_f  = run_fp<float>(g, Re, steps, uf, pf, &uref, &pref, "IEEE float (MAC f32)");
        auto s_32 = run_sbp_mac<SBP_32>(g, Re, steps, uref, pref, "SBP32 (MAC sign-mirror I=9 L=23, 0 float)");
        auto s_64 = run_sbp_mac<SBP_64>(g, Re, steps, uref, pref, "SBP64 (MAC sign-mirror I=12 L=52, 0 float)");
        std::cout << "    {\"nx\": " << nx << ", \"ny\": " << ny << ", \"nz\": " << nz
                  << ", \"h\": " << std::fixed << std::setprecision(4) << h
                  << ", \"cells\": " << g.nc << ", \"fluid_unknowns\": " << g.nu_p
                  << ", \"half_bandwidth\": " << g.bw << ", \"Re\": " << (int)Re << ", \"steps\": " << steps
                  << ", \"results\": [\n";
        emit(s_d, true); emit(s_f, true); emit(s_32, true); emit(s_64, false);
        std::cout << "    ]}" << (comma ? "," : "") << "\n";
    };

    std::cout << "{\n  \"meta\": {\n"
              << "    \"scheme\": \"Compatible staggered MAC grid (exact D*G = L_7pt, Neumann walls/wing, Dirichlet p=0 outflow)\",\n"
              << "    \"note_72x40x32\": \"92,160 cells x BW=2,880 requires ~2.1 GB dense banded Cholesky factor and ~7.6e11 ops\"\n"
              << "  },\n  \"runs\": [\n";
    // Priority 2 & 3: grid refinement (18x10x8, 36x20x16) + Re sweep (100, 500, 1000)
    run_suite(18, 10, 8,  0.1250,  100.0, 40, true);
    run_suite(18, 10, 8,  0.1250,  500.0, 40, true);
    run_suite(18, 10, 8,  0.1250, 1000.0, 40, true);
    run_suite(36, 20, 16, 0.0625,  100.0, 20, false);
    std::cout << "  ]\n}\n";
    return 0;
}