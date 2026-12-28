#include <stdio.h>
#include <stdint.h>
#include "sbp_science.h"

int main(void) {
    sbp_sci_ctx_t ctx;
    sbp_sci_init(&ctx, SBP_32, SBP_BASE_E);

    /* Direct P00F offset add/sub identity */
    uint64_t a = ctx.fmt.msb + 1234ULL;
    uint64_t b = ctx.fmt.msb + 567ULL;
    uint64_t s = sbp_sci_add(&ctx, a, b);
    uint64_t back = sbp_sci_sub(&ctx, s, b);
    if (back != a) return 1;

    /* Direct geometric log mul/div/recip identity */
    uint64_t g1 = ctx.fmt.one + 200ULL;
    uint64_t g2 = ctx.fmt.one + 50ULL;
    uint64_t p = sbp_sci_mul(&ctx, g1, g2);
    if (sbp_sci_div(&ctx, p, g2) != g1) return 2;
    if (sbp_sci_mul(&ctx, g1, sbp_sci_recip(&ctx, g1)) != ctx.fmt.one) return 3;

    /* Direct mirror-line domain-agnostic ops */
    if (sbp_sci_mirror_sub(&ctx, ctx.fmt.one, sbp_sci_mirror_add(&ctx, ctx.fmt.one, g1, g2), g2) != g1) return 4;

    /* Direct polar ring mul/div and exact rot90 norm preservation */
    uint64_t pw = sbp_polar_pack(8u, 8u, 140ULL, 37ULL);
    uint64_t r90 = sbp_sci_polar_rot90(8u, 8u, pw);
    if (sbp_polar_unpack(8u, 8u, r90).rho != 140ULL) return 5;
    if (sbp_sci_polar_div(&ctx, 8u, 8u, sbp_sci_polar_mul(&ctx, 8u, 8u, pw, r90), r90) != pw) return 6;

    printf("test_sbp_science PASS: ops=%u rebases=%u back=0x%llX r90_rho=%llu\n",
           ctx.ops, ctx.rebases, (unsigned long long)back,
           (unsigned long long)sbp_polar_unpack(8u, 8u, r90).rho);
    return 0;
}
