// test_sbp_ml.cpp — C++17 verification for SBP-ML SDK
#include <cstdio>
#include "sbp_ml.hpp"

int main() {
    int fails = 0;
    auto check = [&](bool ok, const char *msg) {
        if (!ok) { std::fprintf(stderr, "FAIL: %s\n", msg); fails++; }
    };
    int32_t b = 0;
    uint8_t a = sbp_ml::p8_44_pack(10u, 3u), c = sbp_ml::p8_44_pack(9u, 5u);
    check(sbp_ml::p8_44_div(sbp_ml::p8_44_mul(a, c, &b), c, &b) == a && b == 0, "p8_44 round-trip");
    check(sbp_ml::p16_88_rho(sbp_ml::p16_88_rot90(sbp_ml::p16_88_pack(160u, 37u))) == 160u, "p16_88 rot90");
    uint16_t sq = static_cast<uint16_t>(SBP_ML_SBP16_ONE + 200u);
    uint16_t rt = sbp_ml::sbp16_sqrt(sq);
    check(sbp_ml::sbp16_mul(rt, rt, &b) == sq, "sbp16 sqrt^2");

    sbp_ml::AdamWStateP8_71 st71{ sbp_ml::p8_71_pack(0u, 64u), sbp_ml::p8_71_pack(0u, 64u), sbp_ml::p8_71_pack(0u, 56u), 0, 0, 0 };
    sbp_ml::AdamWStateSbp16 sts16{ static_cast<uint16_t>(SBP_ML_SBP16_ONE), static_cast<uint16_t>(SBP_ML_SBP16_MSB),
                                   static_cast<uint16_t>(SBP_ML_SBP16_MSB + 10u), 0, 0, 0 };
    for (int t = 0; t < 500; t++) {
        sbp_ml::adamw_step(st71, sbp_ml::p8_71_pack(0u, 60u), sbp_ml::p8_71_pack(0u, 63u), sbp_ml::p8_71_pack(0u, 56u),
                           sbp_ml::p8_71_pack(0u, 64u), sbp_ml::p8_71_pack(0u, 50u), sbp_ml::p8_71_pack(0u, 56u),
                           sbp_ml::p8_71_pack(0u, 63u), sbp_ml::p8_71_pack(0u, 40u));
        sbp_ml::adamw_step(sts16, static_cast<uint16_t>(SBP_ML_SBP16_ONE - 64u), static_cast<uint16_t>(SBP_ML_SBP16_ONE - 16u),
                           static_cast<uint16_t>(SBP_ML_SBP16_ONE - 256u), static_cast<uint16_t>(SBP_ML_SBP16_ONE - 4u),
                           static_cast<uint16_t>(SBP_ML_SBP16_ONE - 512u), static_cast<uint16_t>(SBP_ML_SBP16_ONE - 256u),
                           static_cast<uint16_t>(SBP_ML_SBP16_ONE - 8u), static_cast<uint16_t>(SBP_ML_SBP16_ONE - 1024u));
    }
    check(st71.w == 0xCE && st71.beta_w == 49 && st71.beta_m == 85 && st71.beta_v == 172, "p8_71 adamw parity");
    check(sts16.w == 0x2E02 && sts16.beta_w == -1919 && sts16.beta_m == 243 && sts16.beta_v == 461, "sbp16 adamw parity");
    if (fails == 0) { std::printf("PASS: C++17 sbp_ml (exact parity with C)\n"); return 0; }
    return 1;
}
