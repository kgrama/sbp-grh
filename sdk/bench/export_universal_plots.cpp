/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
// Exports Stillwater-style precision profiles (16-bit & 32-bit) and exhaustive
// 8-bit 256x256 arithmetic closure maps as JSON for plotting.
//
// Compile inside stillwater/universal:latest:
//   gcc -std=c11 -O3 -c /work/sdk/c/sbp.c -o /tmp/sbp.o
//   gcc -std=c11 -O3 -c /work/sdk/c/sbp_ieee.c -o /tmp/sbp_ieee.o
//   gcc -std=c11 -O3 -c /work/sdk/c/sbp_layers23.c -o /tmp/sbp_layers23.o
//   g++ -std=c++20 -O3 -I/work/sdk/c -I/bench/universal_math/include/sw \
//       /tmp/sbp.o /tmp/sbp_ieee.o /tmp/sbp_layers23.o /bench/export_universal_plots.cpp -o /tmp/export_universal_plots -lm

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <limits>
#include <quadmath.h>
#include <string>
#include <vector>

#include "sbp.h"

#include <universal/number/bfloat16/bfloat16.hpp>
#include <universal/number/cfloat/cfloat.hpp>
#include <universal/number/lns/lns.hpp>
#include <universal/number/posit/posit.hpp>
#include <universal/number/qd/qd.hpp>
#include <universal/number/takum/takum.hpp>

using namespace sw::universal;

// Emit a JSON float array (using null for out-of-range/invalid)
static void emit_num_array(const std::string& key, const std::vector<double>& vals, bool comma) {
    std::cout << "    \"" << key << "\": [";
    for (size_t i = 0; i < vals.size(); ++i) {
        if (i) std::cout << ",";
        if (std::isfinite(vals[i])) {
            std::cout << std::fixed << std::setprecision(4) << vals[i];
        } else {
            std::cout << "null";
        }
    }
    std::cout << "]" << (comma ? "," : "") << "\n";
}

// Compute effective precision in bits = -log2(max_rel_err) over dense sub-samples around 10^c.
template <typename Scalar>
static std::vector<double> profile_univ(double lo_dec, double hi_dec, size_t n_bins, size_t sub = 128) {
    std::vector<double> out(n_bins, std::numeric_limits<double>::quiet_NaN());
    double step = (hi_dec - lo_dec) / double(n_bins - 1);
    for (size_t i = 0; i < n_bins; ++i) {
        double c = lo_dec + double(i) * step;
        double max_rel = 0.0;
        size_t ok = 0;
        for (size_t s = 0; s < sub; ++s) {
            double frac = std::fmod(double(i) * 0.38196601125 + double(s) * 0.61803398875, 1.0) - 0.5;
            double x = std::pow(10.0, c + frac * step * 0.85);
            Scalar v = Scalar(x);
            double back = double(v);
            if (!std::isfinite(back) || back <= 0.0) continue;
            double rel = std::abs(back - x) / x;
            if (rel > max_rel) max_rel = rel;
            ++ok;
        }
        if (ok >= sub / 2) {
            if (max_rel <= 1e-16) max_rel = 1e-16;
            out[i] = -std::log2(max_rel);
        }
    }
    return out;
}
static std::vector<double> profile_sbp(sbp_preset_t preset, sbp_base_t base,
                                       double lo_dec, double hi_dec, size_t n_bins, size_t sub = 128) {
    sbp_format_t f = sbp_make_format(preset, base);
    std::vector<double> out(n_bins, std::numeric_limits<double>::quiet_NaN());
    double step = (hi_dec - lo_dec) / double(n_bins - 1);
    for (size_t i = 0; i < n_bins; ++i) {
        double c = lo_dec + double(i) * step;
        double max_rel = 0.0;
        size_t ok = 0;
        for (size_t s = 0; s < sub; ++s) {
            double frac = std::fmod(double(i) * 0.38196601125 + double(s) * 0.61803398875, 1.0) - 0.5;
            double x = std::pow(10.0, c + frac * step * 0.85);
            uint64_t w = sbp_from_double(&f, x, f.base.ln_base);
            if (sbp_classify(&f, w) != SBP_CLS_FINITE_POS) continue;
            double back = sbp_to_double(&f, w, f.base.ln_base);
            if (!std::isfinite(back) || back <= 0.0) continue;
            double rel = std::abs(back - x) / x;
            if (rel > max_rel) max_rel = rel;
            ++ok;
        }
        if (ok >= sub / 2) {
            if (max_rel <= 1e-16) max_rel = 1e-16;
            out[i] = -std::log2(max_rel);
        }
    }
    return out;
}
static std::vector<double> profile_sbp_rebase(sbp_preset_t preset, sbp_base_t base,
                                              double lo_dec, double hi_dec, size_t n_bins, size_t sub = 128) {
    sbp_format_t f = sbp_make_format(preset, base);
    double max_pos = double(f.largest_pos - f.one);
    double max_neg = double(f.one - f.smallest_pos);
    double rdx = double(f.rdx);
    std::vector<double> out(n_bins, std::numeric_limits<double>::quiet_NaN());
    double step = (hi_dec - lo_dec) / double(n_bins - 1);
    for (size_t i = 0; i < n_bins; ++i) {
        double c = lo_dec + double(i) * step;
        double max_rel = 0.0;
        size_t ok = 0;
        for (size_t s = 0; s < sub; ++s) {
            double frac = std::fmod(double(i) * 0.38196601125 + double(s) * 0.61803398875, 1.0) - 0.5;
            double x = std::pow(10.0, c + frac * step * 0.85);
            double d_exact = (std::log(x) / f.base.ln_base) * rdx;
            double lim = (d_exact >= 0.0) ? max_pos : max_neg;
            uint64_t k = (std::abs(d_exact) <= lim) ? 1ULL : (uint64_t)std::ceil(std::abs(d_exact) / lim);
            sbp_format_t fk = sbp_make_format(preset, sbp_scale_base(base, k));
            uint64_t w = sbp_from_double(&fk, x, fk.base.ln_base);
            if (sbp_classify(&fk, w) != SBP_CLS_FINITE_POS) continue;
            double back = sbp_to_double(&fk, w, fk.base.ln_base);
            if (!std::isfinite(back) || back <= 0.0) continue;
            double rel = std::abs(back - x) / x;
            if (rel > max_rel) max_rel = rel;
            ++ok;
        }
        if (ok >= sub / 2) {
            if (max_rel <= 1e-16) max_rel = 1e-16;
            out[i] = -std::log2(max_rel);
        }
    }
    return out;
}

static __float128 ln_base_q128(sbp_base_t base) {
    if (base.name && std::strcmp(base.name, "e") == 0) return 1.0Q;
    if (base.name && std::strcmp(base.name, "2") == 0) return M_LN2q;
    if (base.name && std::strcmp(base.name, "plastic") == 0) {
        __float128 rho = 1.324717957244746Q;
        for (int iter = 0; iter < 12; ++iter) {
            __float128 fx = rho * rho * rho - rho - 1.0Q;
            __float128 dfx = 3.0Q * rho * rho - 1.0Q;
            rho -= fx / dfx;
        }
        return logq(rho);
    }
    return (__float128)base.ln_base;
}

// Exact 113-bit __float128 log-space profiler for SBP64 (covers well past 10^+-8000 without double overflow).
static std::vector<double> profile_sbp64_impl(sbp_base_t base, bool rebase,
                                            double lo_dec, double hi_dec, size_t n_bins, size_t sub = 128) {
    sbp_format_t f = sbp_make_format(SBP_64, base);
    const int64_t lim_pos_i = (int64_t)(f.largest_pos - f.one);
    const int64_t lim_neg_i = (int64_t)(f.one - f.smallest_pos);
    const __float128 max_pos = (__float128)lim_pos_i;
    const __float128 max_neg = (__float128)lim_neg_i;
    const __float128 rdx_q = ldexpq(1.0Q, 48);
    const __float128 ln_base_q = ln_base_q128(base);
    const __float128 ln10_q = logq(10.0Q);

    std::vector<double> out(n_bins, std::numeric_limits<double>::quiet_NaN());
    __float128 step = ((__float128)hi_dec - (__float128)lo_dec) / (__float128)(n_bins - 1);
    for (size_t i = 0; i < n_bins; ++i) {
        __float128 c = (__float128)lo_dec + (__float128)i * step;
        __float128 max_rel = 0.0Q;
        size_t ok = 0;
        for (size_t s = 0; s < sub; ++s) {
            double frac = std::fmod(double(i) * 0.38196601125 + double(s) * 0.61803398875, 1.0) - 0.5;
            __float128 t = c + (__float128)frac * step * 0.85Q;
            __float128 d1 = ((t * ln10_q) / ln_base_q) * rdx_q;
            __float128 lim = (d1 >= 0.0Q) ? max_pos : max_neg;
            uint64_t k = 1ULL;
            __float128 d_exact = d1;
            if (fabsq(d1) > lim) {
                if (!rebase) continue;
                k = (uint64_t)ceilq(fabsq(d1) / lim);
                d_exact = d1 / (__float128)k;
            }
            int64_t d_q = (d_exact >= 0.0Q) ? (int64_t)floorq(d_exact + 0.5Q)
                                            : -(int64_t)floorq(-d_exact + 0.5Q);
            if (d_q > lim_pos_i || d_q < -lim_neg_i) {
                if (!rebase) continue;
                ++k;
                d_exact = d1 / (__float128)k;
                d_q = (d_exact >= 0.0Q) ? (int64_t)floorq(d_exact + 0.5Q)
                                        : -(int64_t)floorq(-d_exact + 0.5Q);
                if (d_q > lim_pos_i || d_q < -lim_neg_i) continue;
            }
            uint64_t w = (d_q >= 0) ? (f.one + (uint64_t)d_q) : (f.one - (uint64_t)(-d_q));
            if (sbp_classify(&f, w) != SBP_CLS_FINITE_POS) continue;
            __float128 delta = (((__float128)d_q - d_exact) / rdx_q) * ((__float128)k * ln_base_q);
            __float128 rel = fabsq(expm1q(delta));
            if (rel > max_rel) max_rel = rel;
            ++ok;
        }
        if (ok >= sub / 2) {
            if (max_rel < 1e-34Q) max_rel = 1e-34Q;
            out[i] = (double)(-log2q(max_rel));
        }
    }
    return out;
}

static std::vector<double> profile_sbp64(sbp_base_t base,
                                         double lo_dec, double hi_dec, size_t n_bins, size_t sub = 128) {
    return profile_sbp64_impl(base, false, lo_dec, hi_dec, n_bins, sub);
}

static std::vector<double> profile_sbp64_rebase(sbp_base_t base,
                                                double lo_dec, double hi_dec, size_t n_bins, size_t sub = 128) {
    return profile_sbp64_impl(base, true, lo_dec, hi_dec, n_bins, sub);
}

// Exact integer floor for non-negative qd values up to ~2^113 using limb extraction.
static qd floor_qd_113(qd s) {
    qd rem = s;
    qd fl = qd(0.0);
    for (int iter = 0; iter < 4; ++iter) {
        double hi = std::floor(double(rem));
        if (hi == 0.0) break;
        fl = fl + qd(hi);
        rem = s - fl;
    }
    while (rem < qd(0.0)) { fl = fl - qd(1.0); rem = s - fl; }
    while (rem >= qd(1.0)) { fl = fl + qd(1.0); rem = s - fl; }
    return fl;
}

static qd round_even_qd(qd s) {
    qd fl = floor_qd_113(s);
    qd f = s - fl;
    if (f > qd(0.5)) return fl + qd(1.0);
    if (f < qd(0.5)) return fl;
    qd half = floor_qd_113(fl * qd(0.5));
    return (fl == half * qd(2.0)) ? fl : (fl + qd(1.0));
}

// Exact IEEE 754 binary128 (f128) profiler using Universal's 212-bit qd with binary-exponent reduction.
static std::vector<double> profile_f128(double lo_dec, double hi_dec, size_t n_bins, size_t sub = 128) {
    const qd LN2_QD = log(qd(2.0));
    const qd LOG2_10_QD = log(qd(10.0)) / LN2_QD;
    const qd LIM_113 = qd(std::ldexp(1.0, 113));

    std::vector<double> out(n_bins, std::numeric_limits<double>::quiet_NaN());
    double step = (hi_dec - lo_dec) / double(n_bins - 1);
    for (size_t i = 0; i < n_bins; ++i) {
        double c = lo_dec + double(i) * step;
        if (c > 4936.0 || c < -4970.0) continue;
        double max_rel = 0.0;
        size_t ok = 0;
        for (size_t s = 0; s < sub; ++s) {
            double frac_j = std::fmod(double(i) * 0.38196601125 + double(s) * 0.61803398875, 1.0) - 0.5;
            double t = c + frac_j * step * 0.85;
            if (t > 4933.0 || t < -4967.0) continue;
            qd u = qd(t) * LOG2_10_QD;
            int e = (int)std::floor(double(u));
            qd frac = u - qd(double(e));
            while (frac >= qd(1.0)) { ++e; frac = u - qd(double(e)); }
            while (frac < qd(0.0))  { --e; frac = u - qd(double(e)); }
            if (e > 16383) continue;
            qd m = exp(frac * LN2_QD);
            int p = (e >= -16382) ? 112 : (112 + (e + 16382));
            if (p < -1) continue;
            qd scale = qd(std::ldexp(1.0, p));
            qd sv = m * scale;
            qd s_hat = round_even_qd(sv);
            if (s_hat == qd(0.0)) continue;
            if (e == 16383 && s_hat >= LIM_113) continue;
            double rel = double(abs(sv - s_hat) / sv);
            if (rel > max_rel) max_rel = rel;
            ++ok;
        }
        if (ok >= sub / 2) {
            if (max_rel < 1e-35) max_rel = 1e-35;
            out[i] = -std::log2(max_rel);
        }
    }
    return out;
}

// 80-bit long double profiler for 64-bit Universal baselines (double, posit<64,2>, lns<64,52>, takum_log<64,3>).
template <typename Scalar>
static std::vector<double> profile_univ_ld(double lo_dec, double hi_dec, size_t n_bins, size_t sub = 128) {
    std::vector<double> out(n_bins, std::numeric_limits<double>::quiet_NaN());
    double step = (hi_dec - lo_dec) / double(n_bins - 1);
    for (size_t i = 0; i < n_bins; ++i) {
        double c = lo_dec + double(i) * step;
        if (c < -350.0 || c > 350.0) continue;
        long double max_rel = 0.0L;
        size_t ok = 0;
        for (size_t s = 0; s < sub; ++s) {
            double frac = std::fmod(double(i) * 0.38196601125 + double(s) * 0.61803398875, 1.0) - 0.5;
            long double x = std::pow(10.0L, (long double)(c + frac * step * 0.85));
            if (!std::isfinite(x) || x <= 0.0L) continue;
            Scalar v = Scalar(x);
            long double back = (long double)v;
            if (!std::isfinite(back) || back <= 0.0L) continue;
            long double rel = std::fabs(back - x) / x;
            if (rel > max_rel) max_rel = rel;
            ++ok;
        }
        if (ok >= sub / 2) {
            if (max_rel < 1e-19L) max_rel = 1e-19L;
            out[i] = (double)(-std::log2(max_rel));
        }
    }
    return out;
}

// Closure categories:
//   0 = Exact
//   1 = Rounded (Inexact)
//   2 = Auto-Rebased (SBP finite preserved via scale_factor > 1)
//   3 = Overflow / Saturated
//   4 = Underflow to 0
//   5 = NaN / NaR

struct ClosureMap {
    std::string key;
    std::string grid; // 65536 chars of '0'..'5' (row-major, bottom=-max to top=+max/NaN)
    std::array<size_t, 6> counts{};
};

static ClosureMap closure_sbp8(const std::string& key, bool is_add) {
    sbp_format_t f = sbp_make_format(SBP_8, SBP_BASE_E);
    // SBP8 codes 0..255 are ALREADY strictly ordered: 0=zero, 1=-inf, 2..127=neg, 128..253=pos, 254=+inf, 255=NaN.
    // Put zero at index 127 or keep natural signed order: 1 (-inf), 2..127 (-), 0 (zero), 128..253 (+), 254 (+inf), 255 (NaN).
    std::vector<uint64_t> ord;
    ord.reserve(256);
    ord.push_back(1); // -inf
    for (uint64_t c = 2; c <= 127; ++c) ord.push_back(c);
    ord.push_back(0); // zero
    for (uint64_t c = 128; c <= 253; ++c) ord.push_back(c);
    ord.push_back(254); // +inf
    ord.push_back(255); // NaN

    ClosureMap cm;
    cm.key = key;
    cm.grid.resize(256 * 256);
    for (size_t i = 0; i < 256; ++i) {
        for (size_t j = 0; j < 256; ++j) {
            sbp_op_result_t r = is_add ? sbp_log_offset_add(&f, ord[i], ord[j])
                                       : sbp_unit_mul(&f, ord[i], ord[j]);
            sbp_class_t cls = sbp_classify(&f, r.word);
            int cat = 0;
            if (cls == SBP_CLS_NAN) cat = 5;
            else if (cls == SBP_CLS_POS_INF || cls == SBP_CLS_NEG_INF) cat = 3;
            else if (r.rebased) cat = 2;
            else cat = 0; // Exact in-range displacement add/sub!
            cm.grid[i * 256 + j] = char('0' + cat);
            cm.counts[cat]++;
        }
    }
    return cm;
}

template <typename Scalar>
static ClosureMap closure_univ8(const std::string& key, bool is_add) {
    struct Entry {
        Scalar v;
        double d;
        bool is_nan;
        bool is_inf;
        int sort_rank; // 0=-inf, 1=finite, 2=+inf, 3=nan
    };
    std::vector<Entry> entries;
    entries.reserve(256);
    double maxpos = 0.0;
    for (uint32_t bits = 0; bits < 256; ++bits) {
        Scalar v;
        v.setbits(bits);
        double d = double(v);
        bool nan = std::isnan(d);
        bool inf = std::isinf(d);
        int rank = nan ? 3 : (inf ? (d < 0 ? 0 : 2) : 1);
        if (!nan && !inf && std::isfinite(d) && std::abs(d) > maxpos) {
            maxpos = std::abs(d);
        }
        entries.push_back({v, d, nan, inf, rank});
    }
    std::stable_sort(entries.begin(), entries.end(), [](const Entry& a, const Entry& b) {
        if (a.sort_rank != b.sort_rank) return a.sort_rank < b.sort_rank;
        if (a.sort_rank == 1) return a.d < b.d;
        return false;
    });

    ClosureMap cm;
    cm.key = key;
    cm.grid.resize(256 * 256);
    for (size_t i = 0; i < 256; ++i) {
        for (size_t j = 0; j < 256; ++j) {
            const auto& A = entries[i];
            const auto& B = entries[j];
            Scalar r = is_add ? (A.v + B.v) : (A.v * B.v);
            double rd = double(r);
            int cat = 0;
            if (A.is_nan || B.is_nan || std::isnan(rd)) {
                cat = 5;
            } else if (A.is_inf || B.is_inf || std::isinf(rd)) {
                cat = 3;
            } else {
                double exact = is_add ? (A.d + B.d) : (A.d * B.d);
                if (exact == 0.0) {
                    cat = (rd == 0.0) ? 0 : 1;
                } else if (rd == 0.0) {
                    cat = 4; // Underflow to 0
                } else if (std::abs(exact) > maxpos * 1.0001 && std::abs(rd) >= maxpos * 0.9999) {
                    cat = 3; // Saturated overflow
                } else if (std::abs(rd - exact) <= 1e-12 * std::abs(exact)) {
                    cat = 0; // Exact
                } else {
                    cat = 1; // Rounded (inexact)
                }
            }
            cm.grid[i * 256 + j] = char('0' + cat);
            cm.counts[cat]++;
        }
    }
    return cm;
}

static void emit_closure(const ClosureMap& cm, bool comma) {
    std::cout << "    \"" << cm.key << "\": {\n";
    std::cout << "      \"counts\": [";
    for (size_t k = 0; k < 6; ++k) {
        if (k) std::cout << ",";
        std::cout << cm.counts[k];
    }
    std::cout << "],\n";
    std::cout << "      \"grid\": \"" << cm.grid << "\"\n";
    std::cout << "    }" << (comma ? "," : "") << "\n";
}

int main() {
    using Posit8_2   = posit<8, 2>;
    using Posit16_2  = posit<16, 2>;
    using Posit32_2  = posit<32, 2>;
    using Posit64_2  = posit<64, 2>;
    using Lns8_4     = lns<8, 4, uint8_t>;
    using Lns16_8    = lns<16, 8, uint16_t>;
    using Lns32_23   = lns<32, 23, uint32_t>;
    using Lns64_52   = lns<64, 52, uint64_t>;
    using Fp8e4m3    = cfloat<8, 4, uint8_t, true, true, false>;
    using TakumLog16 = takum_log<16, 3, uint16_t>;
    using TakumLog32 = takum_log<32, 3, uint32_t>;
    using TakumLog64 = takum_log<64, 3, uint64_t>;

    const size_t N16 = 481;
    const double LO16 = -16.0, HI16 = 16.0;
    std::vector<double> x16(N16);
    for (size_t i = 0; i < N16; ++i) x16[i] = LO16 + (HI16 - LO16) * double(i) / double(N16 - 1);

    const size_t N32 = 481;
    const double LO32 = -120.0, HI32 = 120.0;
    std::vector<double> x32(N32);
    for (size_t i = 0; i < N32; ++i) x32[i] = LO32 + (HI32 - LO32) * double(i) / double(N32 - 1);

    const size_t N64 = 1601;
    const double LO64 = -8000.0, HI64 = 8000.0;
    std::vector<double> x64(N64);
    for (size_t i = 0; i < N64; ++i) x64[i] = LO64 + (HI64 - LO64) * double(i) / double(N64 - 1);

    std::cout << "{\n";
    std::cout << "  \"profile16\": {\n";
    emit_num_array("x", x16, true);
    emit_num_array("SBP16 (base plastic, rebase)", profile_sbp_rebase(SBP_16, SBP_BASE_PLASTIC, LO16, HI16, N16), true);
    emit_num_array("SBP16 (base 2, rebase)",       profile_sbp_rebase(SBP_16, SBP_BASE_2, LO16, HI16, N16), true);
    emit_num_array("SBP16 (base e, rebase)",       profile_sbp_rebase(SBP_16, SBP_BASE_E, LO16, HI16, N16), true);
    emit_num_array("SBP16 (base 2, k=1)",          profile_sbp(SBP_16, SBP_BASE_2, LO16, HI16, N16), true);
    emit_num_array("SBP16 (base e, k=1)",          profile_sbp(SBP_16, SBP_BASE_E, LO16, HI16, N16), true);
    emit_num_array("Polar16 rho (8-bit, rebase)",  profile_sbp_rebase(SBP_8, SBP_BASE_E, LO16, HI16, N16), true);
    emit_num_array("posit<16,2>",                  profile_univ<Posit16_2>(LO16, HI16, N16), true);
    emit_num_array("lns<16,8>",                    profile_univ<Lns16_8>(LO16, HI16, N16), true);
    emit_num_array("takum_log<16,3>",              profile_univ<TakumLog16>(LO16, HI16, N16), true);
    emit_num_array("half (FP16)",                  profile_univ<half>(LO16, HI16, N16), true);
    emit_num_array("bfloat16",                     profile_univ<bfloat16>(LO16, HI16, N16), false);
    std::cout << "  },\n";

    std::cout << "  \"profile32\": {\n";
    emit_num_array("x", x32, true);
    emit_num_array("SBP32 (base plastic, rebase)", profile_sbp_rebase(SBP_32, SBP_BASE_PLASTIC, LO32, HI32, N32), true);
    emit_num_array("SBP32 (base 2, rebase)",       profile_sbp_rebase(SBP_32, SBP_BASE_2, LO32, HI32, N32), true);
    emit_num_array("SBP32 (base e, rebase)",       profile_sbp_rebase(SBP_32, SBP_BASE_E, LO32, HI32, N32), true);
    emit_num_array("SBP32 (base 2, k=1)",          profile_sbp(SBP_32, SBP_BASE_2, LO32, HI32, N32), true);
    emit_num_array("SBP32 (base e, k=1)",          profile_sbp(SBP_32, SBP_BASE_E, LO32, HI32, N32), true);
    emit_num_array("Polar32 rho (16-bit, rebase)", profile_sbp_rebase(SBP_16, SBP_BASE_E, LO32, HI32, N32), true);
    emit_num_array("posit<32,2>",                  profile_univ<Posit32_2>(LO32, HI32, N32), true);
    emit_num_array("lns<32,23>",                   profile_univ<Lns32_23>(LO32, HI32, N32), true);
    emit_num_array("takum_log<32,3>",              profile_univ<TakumLog32>(LO32, HI32, N32), true);
    emit_num_array("IEEE float",                   profile_univ<float>(LO32, HI32, N32), false);
    std::cout << "  },\n";

    std::cout << "  \"profile64\": {\n";
    emit_num_array("x", x64, true);
    emit_num_array("SBP64 (base plastic, rebase)", profile_sbp64_rebase(SBP_BASE_PLASTIC, LO64, HI64, N64), true);
    emit_num_array("SBP64 (base 2, rebase)",       profile_sbp64_rebase(SBP_BASE_2, LO64, HI64, N64), true);
    emit_num_array("SBP64 (base e, rebase)",       profile_sbp64_rebase(SBP_BASE_E, LO64, HI64, N64), true);
    emit_num_array("SBP64 (base e, k=1)",          profile_sbp64(SBP_BASE_E, LO64, HI64, N64), true);
    emit_num_array("Polar64 rho (32-bit, rebase)", profile_sbp_rebase(SBP_32, SBP_BASE_E, LO64, HI64, N64), true);
    emit_num_array("IEEE f128 (binary128)",        profile_f128(LO64, HI64, N64), true);
    emit_num_array("IEEE double",                  profile_univ_ld<double>(LO64, HI64, N64), true);
    emit_num_array("posit<64,2>",                  profile_univ_ld<Posit64_2>(LO64, HI64, N64), true);
    emit_num_array("lns<64,52>",                   profile_univ_ld<Lns64_52>(LO64, HI64, N64), true);
    emit_num_array("takum_log<64,3>",              profile_univ_ld<TakumLog64>(LO64, HI64, N64), false);
    std::cout << "  },\n";

    std::cout << "  \"closure8\": {\n";
    emit_closure(closure_sbp8("SBP8_mul", false), true);
    emit_closure(closure_univ8<Posit8_2>("posit8_2_mul", false), true);
    emit_closure(closure_univ8<Lns8_4>("lns8_4_mul", false), true);
    emit_closure(closure_univ8<Fp8e4m3>("fp8e4m3_mul", false), true);
    emit_closure(closure_sbp8("SBP8_add", true), true);
    emit_closure(closure_univ8<Posit8_2>("posit8_2_add", true), true);
    emit_closure(closure_univ8<Lns8_4>("lns8_4_add", true), true);
    emit_closure(closure_univ8<Fp8e4m3>("fp8e4m3_add", true), false);
    std::cout << "  }\n";
    std::cout << "}\n";
    return 0;
}
