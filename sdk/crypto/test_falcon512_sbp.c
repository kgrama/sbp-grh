/*
 * test_falcon512_sbp.c — 20-check KAT verifier for falcon512_sbp.h
 * (matches Coq proofs P09AB–P09AE and extracted OCaml output bit-for-bit).
 */
#include <stdio.h>
#include <string.h>
#include "falcon512_sbp.h"

static void check(const char *name, int cond) {
    if (cond) {
        printf("PASS: %s\n", name);
    } else {
        printf("FAIL: %s\n", name);
        exit(1);
    }
}

static void to_hex(const uint8_t *bs, size_t n, char *out) {
    static const char H[] = "0123456789abcdef";
    for (size_t i = 0; i < n; ++i) {
        out[2 * i]     = H[(bs[i] >> 4) & 0xFu];
        out[2 * i + 1] = H[bs[i] & 0xFu];
    }
    out[2 * n] = '\0';
}

int main(void) {
    uint8_t digest[32];
    char hex[65];

    f512_sha3_256((const uint8_t *)"", 0, digest);
    to_hex(digest, 32, hex);
    check("SHA3-256(\"\")", strcmp(hex, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a") == 0);

    f512_shake128((const uint8_t *)"", 0, digest, 32);
    to_hex(digest, 32, hex);
    check("SHAKE-128(\"\")[32]", strcmp(hex, "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26") == 0);

    f512_shake256((const uint8_t *)"", 0, digest, 32);
    to_hex(digest, 32, hex);
    check("SHAKE-256(\"\")[32]", strcmp(hex, "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f") == 0);

    const uint8_t abc[3] = { 'a', 'b', 'c' };
    f512_sha3_256(abc, 3, digest);
    to_hex(digest, 32, hex);
    check("SHA3-256(\"abc\")", strcmp(hex, "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532") == 0);

    f512_shake128(abc, 3, digest, 32);
    to_hex(digest, 32, hex);
    check("SHAKE-128(\"abc\")[32]", strcmp(hex, "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8") == 0);

    f512_shake256(abc, 3, digest, 32);
    to_hex(digest, 32, hex);
    check("SHAKE-256(\"abc\")[32]", strcmp(hex, "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739") == 0);

    uint8_t seq150[150];
    for (int i = 0; i < 150; ++i) seq150[i] = (uint8_t)i;
    f512_shake256(seq150, 150, digest, 32);
    to_hex(digest, 32, hex);
    check("SHAKE-256(0..149)[32]", strcmp(hex, "c9adeddb1d7c12e75577a7ba78af0b8e0e472b0a810ff2166dbd8de55e137862") == 0);

    uint8_t salt0[40];
    memset(salt0, 0, sizeof(salt0));
    int32_t h8[8], exp8[8] = { 7916, 3318, 1529, 11367, 2601, 7388, 11012, 8001 };
    f512_hash_to_point(salt0, 40, abc, 3, h8, 8);
    check("HashToPoint[:8]", memcmp(h8, exp8, sizeof(exp8)) == 0);

    int32_t h512[512];
    f512_hash_to_point(salt0, 40, abc, 3, h512, 512);
    int b_ok = 1;
    for (int i = 0; i < 512; ++i) if (h512[i] < 0 || h512[i] >= FALCON512_Q) b_ok = 0;
    check("HashToPoint_512 len=512 & bounded < 12289", b_ok);

    check("psi^512 = -1 mod 12289", f512_fq_pow(FALCON512_PSI_512, 512) == FALCON512_Q - 1);
    check("psi * psi_inv = 1", f512_fq_mul(FALCON512_PSI_512, FALCON512_PSI_INV) == 1);
    check("512 * inv_512 = 1", f512_fq_mul(512, FALCON512_INV_512) == 1);
    check("fq_inv(7916)*7916 = 1", f512_fq_mul(7916, f512_fq_inv(7916)) == 1);

    int32_t f[4] = { 1, 2, 0, 1 }, g[4] = { 0, 1, 3, 0 }, h[4];
    int ok_pk = f512_ntru_compute_pk(4, 7143, 8246, f512_fq_inv(4), f, g, h) &&
                f512_ntru_check_pk_rel(4, 7143, f, g, h);
    check("NTRU KeyGen n=4 h=g*f^-1", ok_pk);

    int32_t pk_in[512], pk_dec[512];
    uint8_t pk_wire[FALCON512_PK_SIZE];
    for (int i = 0; i < 512; ++i) pk_in[i] = (i * 37) % FALCON512_Q;
    size_t wire_len = f512_pk_encode(pk_in, 512, pk_wire);
    check("PK encode len=897 & hdr=0x09", wire_len == 897 && pk_wire[0] == 0x09);
    size_t dec_n = 0;
    check("PK decode roundtrip (512 coeffs)",
          f512_pk_decode(pk_wire, wire_len, pk_dec, &dec_n) &&
          dec_n == 512 && memcmp(pk_in, pk_dec, sizeof(pk_in)) == 0);

    const int32_t samples[11] = { 0, 1, -1, 127, -127, 128, -128, 255, -512, 1234, -2047 };
    int gr_ok = 1;
    for (int i = 0; i < 11; ++i) {
        uint8_t bits[64];
        size_t bl = f512_gr_encode_coeff(samples[i], bits), cons = 0;
        int32_t val = 0;
        if (!f512_gr_decode_coeff(bits, bl, &val, &cons) || val != samples[i] || cons != bl)
            gr_ok = 0;
    }
    check("Golomb-Rice roundtrip (11 values)", gr_ok);

    const uint8_t neg0[9] = { 1, 0, 0, 0, 0, 0, 0, 0, 1 };
    int32_t tmpv = 0; size_t tmpc = 0;
    check("Golomb-Rice rejects -0", !f512_gr_decode_coeff(neg0, 9, &tmpv, &tmpc));

    int64_t s1 = 0, s2 = 0;
    int sign_ok = f512_sign_with_shake256(salt0, 40, abc, 3, 123, 11, 1, 100, &s1, &s2);
    int32_t c0 = 0; f512_hash_to_point(salt0, 40, abc, 3, &c0, 1);
    int32_t lhs = f512_fq_norm(s1 * 123 + s2 * 11);
    int32_t rhs = f512_fq_norm((int64_t)c0 * 123);
    check("Trapdoor Sign->Verify (f=123,g=11,F=1,G=100)",
          sign_ok && lhs == rhs && (s1 * s1 + s2 * s2 <= FALCON512_BETA_SQ));

    /* ffSampling n=4 matching Coq/OCaml sample_tree_n4 */
    f512_ldl_tree_t leaf = { true, 8, NULL, 0, NULL, NULL };
    int64_t l_left[1] = { 512 }, l_right[1] = { -256 }, l_root[2] = { 1536, -768 };
    f512_ldl_tree_t n_left  = { false, 0, l_left, 1, &leaf, &leaf };
    f512_ldl_tree_t n_right = { false, 0, l_right, 1, &leaf, &leaf };
    f512_ldl_tree_t root    = { false, 0, l_root, 2, &n_left, &n_right };
    uint8_t stream[136];
    f512_shake256(abc, 3, stream, sizeof(stream));
    int64_t target[4] = { 100, -50, 25, -10 }, z[4] = { 0 };
    size_t spos = 0;
    int ff_ok = f512_ff_sample(4, stream, sizeof(stream), &spos, target, 4, &root, z);
    if (ff_ok) printf("  ff_sample z = [%lld; %lld; %lld; %lld]\n",
                      (long long)z[0], (long long)z[1], (long long)z[2], (long long)z[3]);
    check("ffSampling n=4 matches Coq/OCaml [104; -46; 23; -8]",
          ff_ok && z[0] == 104 && z[1] == -46 && z[2] == 23 && z[3] == -8);

    printf("ALL_C_FALCON_KATS=PASSED\n");
    return 0;
}
