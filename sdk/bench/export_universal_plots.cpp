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
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

#include "sbp.h"

#include <universal/number/bfloat16/bfloat16.hpp>
#include <universal/number/cfloat/cfloat.hpp>
#include <universal/number/lns/lns.hpp>
#include <universal/number/posit/posit.hpp>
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
    using Posit8_2  = posit<8, 2>;
    using Posit16_2 = posit<16, 2>;
    using Posit32_2 = posit<32, 2>;
    using Lns8_4    = lns<8, 4, uint8_t>;
    using Lns16_8   = lns<16, 8, uint16_t>;
    using Lns32_23  = lns<32, 23, uint32_t>;
    using Fp8e4m3   = cfloat<8, 4, uint8_t, true, true, false>;
    using TakumLog16 = takum_log<16, 3, uint16_t>;
    using TakumLog32 = takum_log<32, 3, uint32_t>;

    const size_t N16 = 481;
    const double LO16 = -16.0, HI16 = 16.0;
    std::vector<double> x16(N16);
    for (size_t i = 0; i < N16; ++i) x16[i] = LO16 + (HI16 - LO16) * double(i) / double(N16 - 1);

    const size_t N32 = 481;
    const double LO32 = -120.0, HI32 = 120.0;
    std::vector<double> x32(N32);
    for (size_t i = 0; i < N32; ++i) x32[i] = LO32 + (HI32 - LO32) * double(i) / double(N32 - 1);

    std::cout << "{\n";
    std::cout << "  \"profile16\": {\n";
    emit_num_array("x", x16, true);
    emit_num_array("SBP16 (base 2, rebase)", profile_sbp_rebase(SBP_16, SBP_BASE_2, LO16, HI16, N16), true);
    emit_num_array("SBP16 (base e, rebase)", profile_sbp_rebase(SBP_16, SBP_BASE_E, LO16, HI16, N16), true);
    emit_num_array("SBP16 (base 2, k=1)",    profile_sbp(SBP_16, SBP_BASE_2, LO16, HI16, N16), true);
    emit_num_array("SBP16 (base e, k=1)",    profile_sbp(SBP_16, SBP_BASE_E, LO16, HI16, N16), true);
    emit_num_array("posit<16,2>",            profile_univ<Posit16_2>(LO16, HI16, N16), true);
    emit_num_array("lns<16,8>",              profile_univ<Lns16_8>(LO16, HI16, N16), true);
    emit_num_array("takum_log<16,3>",        profile_univ<TakumLog16>(LO16, HI16, N16), true);
    emit_num_array("half (FP16)",            profile_univ<half>(LO16, HI16, N16), true);
    emit_num_array("bfloat16",               profile_univ<bfloat16>(LO16, HI16, N16), false);
    std::cout << "  },\n";

    std::cout << "  \"profile32\": {\n";
    emit_num_array("x", x32, true);
    emit_num_array("SBP32 (base 2, rebase)", profile_sbp_rebase(SBP_32, SBP_BASE_2, LO32, HI32, N32), true);
    emit_num_array("SBP32 (base e, rebase)", profile_sbp_rebase(SBP_32, SBP_BASE_E, LO32, HI32, N32), true);
    emit_num_array("SBP32 (base 2, k=1)",    profile_sbp(SBP_32, SBP_BASE_2, LO32, HI32, N32), true);
    emit_num_array("SBP32 (base e, k=1)",    profile_sbp(SBP_32, SBP_BASE_E, LO32, HI32, N32), true);
    emit_num_array("posit<32,2>",            profile_univ<Posit32_2>(LO32, HI32, N32), true);
    emit_num_array("lns<32,23>",             profile_univ<Lns32_23>(LO32, HI32, N32), true);
    emit_num_array("takum_log<32,3>",        profile_univ<TakumLog32>(LO32, HI32, N32), true);
    emit_num_array("IEEE float",             profile_univ<float>(LO32, HI32, N32), false);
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
