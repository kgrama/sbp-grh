/*
 * falcon512_sbp.h — Self-contained, zero-float C99 port of the Coq/OCaml
 * verified Falcon-512 stack (P09AB + P09AC + P09AD + P09AE):
 *   - NIST FIPS 202 Keccak-f[1600], SHA3-256, SHAKE-128, SHAKE-256
 *   - Falcon-512 HashToPoint (q = 12289, rejection < 61445)
 *   - Field arithmetic mod 12289 & negacyclic NTT root (psi = 49)
 *   - 14-bit public-key wire codec (header 0x09 + 896 B = 897 B)
 *   - Golomb-Rice signature wire codec (rejects -0)
 *   - Log-domain discrete Gaussian sampler & integer trapdoor Sign->Verify
 *   - Recursive integer ffSampling (Algorithm 11)
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef FALCON512_SBP_H
#define FALCON512_SBP_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define FALCON512_Q        12289
#define FALCON512_H2P_K    61445
#define FALCON512_BETA_SQ  34034726LL
#define FALCON512_PSI_512  49
#define FALCON512_PSI_INV  1254
#define FALCON512_INV_512  12265
#define FALCON512_PK_HDR   0x09u
#define FALCON512_PK_SIZE  897u
#define FALCON512_SIG_HDR  0x39u
#define FALCON512_SIG_SIZE 666u

static const uint64_t F512_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};

static const unsigned F512_ROTC[25] = {
    0,  1,  62, 28, 27,
    36, 44, 6,  55, 20,
    3,  10, 43, 25, 39,
    41, 45, 15, 21, 8,
    18, 2,  61, 56, 14
};

static inline uint64_t f512_rotl64(uint64_t x, unsigned n) {
    n &= 63u;
    return n == 0u ? x : (x << n) | (x >> (64u - n));
}

static inline void f512_keccak_f1600(uint64_t st[25]) {
    for (int r = 0; r < 24; ++r) {
        uint64_t bc[5], t[25];
        for (int x = 0; x < 5; ++x)
            bc[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        for (int x = 0; x < 5; ++x) {
            uint64_t d = bc[(x + 4) % 5] ^ f512_rotl64(bc[(x + 1) % 5], 1u);
            for (int y = 0; y < 25; y += 5) st[y + x] ^= d;
        }
        for (int i = 0; i < 25; ++i) t[i] = f512_rotl64(st[i], F512_ROTC[i]);
        for (int y = 0; y < 5; ++y)
            for (int x = 0; x < 5; ++x)
                st[y * 5 + x] = t[x * 5 + ((x + 3 * y) % 5)];
        for (int y = 0; y < 25; y += 5) {
            uint64_t row[5];
            for (int x = 0; x < 5; ++x) row[x] = st[y + x];
            for (int x = 0; x < 5; ++x)
                st[y + x] = row[x] ^ ((~row[(x + 1) % 5]) & row[(x + 2) % 5]);
        }
        st[0] ^= F512_RC[r];
    }
}

static inline void f512_sponge(size_t rate, uint8_t dsep,
                               const uint8_t *in, size_t in_len,
                               uint8_t *out, size_t out_len) {
    uint64_t st[25];
    memset(st, 0, sizeof(st));
    size_t pos = 0;
    for (size_t i = 0; i < in_len; ++i) {
        st[pos >> 3] ^= (uint64_t)in[i] << ((pos & 7u) * 8u);
        if (++pos == rate) {
            f512_keccak_f1600(st);
            pos = 0;
        }
    }
    st[pos >> 3] ^= (uint64_t)dsep << ((pos & 7u) * 8u);
    st[(rate - 1u) >> 3] ^= (uint64_t)0x80u << (((rate - 1u) & 7u) * 8u);
    f512_keccak_f1600(st);

    size_t written = 0;
    while (written < out_len) {
        size_t take = out_len - written;
        if (take > rate) take = rate;
        for (size_t i = 0; i < take; ++i)
            out[written + i] = (uint8_t)((st[i >> 3] >> ((i & 7u) * 8u)) & 0xFFu);
        written += take;
        if (written < out_len) f512_keccak_f1600(st);
    }
}

static inline void f512_sha3_256(const uint8_t *in, size_t in_len, uint8_t out[32]) {
    f512_sponge(136u, 0x06u, in, in_len, out, 32u);
}

static inline void f512_shake128(const uint8_t *in, size_t in_len, uint8_t *out, size_t out_len) {
    f512_sponge(168u, 0x1Fu, in, in_len, out, out_len);
}

static inline void f512_shake256(const uint8_t *in, size_t in_len, uint8_t *out, size_t out_len) {
    f512_sponge(136u, 0x1Fu, in, in_len, out, out_len);
}

/* Falcon-512 HashToPoint */
static inline void f512_hash_to_point(const uint8_t *salt, size_t salt_len,
                                      const uint8_t *msg, size_t msg_len,
                                      int32_t *out_pts, size_t n) {
    uint64_t st[25];
    memset(st, 0, sizeof(st));
    size_t pos = 0;
    for (size_t i = 0; i < salt_len; ++i) {
        st[pos >> 3] ^= (uint64_t)salt[i] << ((pos & 7u) * 8u);
        if (++pos == 136u) { f512_keccak_f1600(st); pos = 0; }
    }
    for (size_t i = 0; i < msg_len; ++i) {
        st[pos >> 3] ^= (uint64_t)msg[i] << ((pos & 7u) * 8u);
        if (++pos == 136u) { f512_keccak_f1600(st); pos = 0; }
    }
    st[pos >> 3] ^= (uint64_t)0x1Fu << ((pos & 7u) * 8u);
    st[135u >> 3] ^= (uint64_t)0x80u << ((135u & 7u) * 8u);
    f512_keccak_f1600(st);

    uint8_t blk[136];
    size_t idx = 136u, got = 0;
    while (got < n) {
        if (idx + 1u >= 136u) {
            for (size_t i = 0; i < 136u; ++i)
                blk[i] = (uint8_t)((st[i >> 3] >> ((i & 7u) * 8u)) & 0xFFu);
            f512_keccak_f1600(st);
            idx = 0;
        }
        int32_t t = ((int32_t)blk[idx] << 8) | (int32_t)blk[idx + 1u];
        idx += 2u;
        if (t < FALCON512_H2P_K) out_pts[got++] = t % FALCON512_Q;
    }
}

/* Field arithmetic mod q = 12289 */
static inline int32_t f512_fq_norm(int64_t x) {
    int64_t r = x % FALCON512_Q;
    return (int32_t)(r < 0 ? r + FALCON512_Q : r);
}
static inline int32_t f512_fq_add(int32_t a, int32_t b) { return f512_fq_norm((int64_t)a + b); }
static inline int32_t f512_fq_sub(int32_t a, int32_t b) { return f512_fq_norm((int64_t)a - b); }
static inline int32_t f512_fq_mul(int32_t a, int32_t b) { return f512_fq_norm((int64_t)a * b); }

static inline int32_t f512_fq_pow(int32_t base, int64_t exp) {
    int32_t res = 1, b = f512_fq_norm(base);
    while (exp > 0) {
        if (exp & 1) res = f512_fq_mul(res, b);
        b = f512_fq_mul(b, b);
        exp >>= 1;
    }
    return res;
}

static inline int32_t f512_fq_inv(int32_t a) {
    a = f512_fq_norm(a);
    return a == 0 ? 0 : f512_fq_pow(a, FALCON512_Q - 2);
}

static inline void f512_ntt_eval_all(size_t n, int32_t psi, const int32_t *p, int32_t *out) {
    for (size_t j = 0; j < n; ++j) {
        int32_t omega = f512_fq_pow(psi, (int64_t)(2 * j + 1));
        int32_t acc = 0, w = 1;
        for (size_t i = 0; i < n; ++i) {
            acc = f512_fq_add(acc, f512_fq_mul(p[i], w));
            w = f512_fq_mul(w, omega);
        }
        out[j] = acc;
    }
}

static inline void f512_ntt_inv_all(size_t n, int32_t psi_inv, int32_t inv_n,
                                    const int32_t *phat, int32_t *out) {
    for (size_t i = 0; i < n; ++i) {
        int32_t s = 0;
        for (size_t k = 0; k < n; ++k) {
            int32_t w = f512_fq_pow(psi_inv, (int64_t)((2 * k + 1) * i));
            s = f512_fq_add(s, f512_fq_mul(phat[k], w));
        }
        out[i] = f512_fq_mul(inv_n, s);
    }
}

static inline bool f512_ntru_compute_pk(size_t n, int32_t psi, int32_t psi_inv, int32_t inv_n,
                                        const int32_t *f, const int32_t *g, int32_t *h_out) {
    int32_t *fh = (int32_t *)malloc(n * sizeof(int32_t));
    int32_t *gh = (int32_t *)malloc(n * sizeof(int32_t));
    int32_t *hh = (int32_t *)malloc(n * sizeof(int32_t));
    if (!fh || !gh || !hh) { free(fh); free(gh); free(hh); return false; }
    f512_ntt_eval_all(n, psi, f, fh);
    f512_ntt_eval_all(n, psi, g, gh);
    bool ok = true;
    for (size_t i = 0; i < n; ++i) {
        if (fh[i] == 0) { ok = false; break; }
        hh[i] = f512_fq_mul(gh[i], f512_fq_inv(fh[i]));
    }
    if (ok) f512_ntt_inv_all(n, psi_inv, inv_n, hh, h_out);
    free(fh); free(gh); free(hh);
    return ok;
}

static inline bool f512_ntru_check_pk_rel(size_t n, int32_t psi,
                                          const int32_t *f, const int32_t *g, const int32_t *h) {
    int32_t *fh = (int32_t *)malloc(n * sizeof(int32_t));
    int32_t *gh = (int32_t *)malloc(n * sizeof(int32_t));
    int32_t *hh = (int32_t *)malloc(n * sizeof(int32_t));
    if (!fh || !gh || !hh) { free(fh); free(gh); free(hh); return false; }
    f512_ntt_eval_all(n, psi, f, fh);
    f512_ntt_eval_all(n, psi, g, gh);
    f512_ntt_eval_all(n, psi, h, hh);
    bool ok = true;
    for (size_t i = 0; i < n; ++i)
        if (f512_fq_mul(fh[i], hh[i]) != gh[i]) { ok = false; break; }
    free(fh); free(gh); free(hh);
    return ok;
}

/* 14-bit public-key wire codec (897 B = 0x09 + 896 B for n=512) */
static inline size_t f512_pk_encode(const int32_t *h, size_t n, uint8_t *out) {
    out[0] = FALCON512_PK_HDR;
    size_t pos = 1;
    for (size_t i = 0; i + 3 < n; i += 4) {
        uint64_t x = ((uint64_t)(h[i] & 0x3FFF) << 42) |
                     ((uint64_t)(h[i + 1] & 0x3FFF) << 28) |
                     ((uint64_t)(h[i + 2] & 0x3FFF) << 14) |
                     ((uint64_t)(h[i + 3] & 0x3FFF));
        for (int b = 6; b >= 0; --b)
            out[pos++] = (uint8_t)((x >> (b * 8)) & 0xFFu);
    }
    return pos;
}

static inline bool f512_pk_decode(const uint8_t *in, size_t in_len, int32_t *h_out, size_t *n_out) {
    if (in_len < 1 || in[0] != FALCON512_PK_HDR) return false;
    size_t pos = 1, k = 0;
    while (pos + 6 < in_len) {
        uint64_t x = 0;
        for (int b = 0; b < 7; ++b) x = (x << 8) | (uint64_t)in[pos++];
        h_out[k++] = (int32_t)((x >> 42) & 0x3FFF);
        h_out[k++] = (int32_t)((x >> 28) & 0x3FFF);
        h_out[k++] = (int32_t)((x >> 14) & 0x3FFF);
        h_out[k++] = (int32_t)(x & 0x3FFF);
    }
    *n_out = k;
    return true;
}

/* Golomb-Rice coefficient codec (matches P09AC) */
static inline size_t f512_gr_encode_coeff(int32_t s, uint8_t *bits_out) {
    size_t len = 0;
    uint8_t sign = (s < 0) ? 1u : 0u;
    int32_t mag = s < 0 ? -s : s;
    int32_t low = mag & 127;
    int32_t high = mag >> 7;
    bits_out[len++] = sign;
    for (int i = 6; i >= 0; --i) bits_out[len++] = (uint8_t)((low >> i) & 1);
    for (int i = 0; i < high; ++i) bits_out[len++] = 0u;
    bits_out[len++] = 1u;
    return len;
}

static inline bool f512_gr_decode_coeff(const uint8_t *bits, size_t bit_len,
                                        int32_t *val_out, size_t *consumed) {
    if (bit_len < 9) return false;
    uint8_t sign = bits[0];
    int32_t low = 0;
    for (int i = 1; i <= 7; ++i) low = (low << 1) | (bits[i] ? 1 : 0);
    size_t idx = 8, high = 0;
    while (idx < bit_len && bits[idx] == 0u) { high++; idx++; }
    if (idx >= bit_len) return false;
    idx++; /* trailing 1 */
    int32_t mag = (int32_t)(high * 128u) + low;
    if (sign && mag == 0) return false; /* reject -0 */
    *val_out = sign ? -mag : mag;
    *consumed = idx;
    return true;
}

/* Integer rounding, discrete Gaussian sampler, trapdoor sign */
static inline int64_t f512_round_div_int(int64_t num, int64_t den) {
    if (den <= 0) return 0;
    int64_t n = 2 * num + den;
    int64_t d = 2 * den;
    int64_t q = n / d;
    int64_t r = n % d;
    if (r < 0) q -= 1; /* floor division matching Coq Z.div */
    return q;
}

static inline int64_t f512_center_sample_1d(int64_t u, int64_t sb) {
    int64_t span = 2 * sb + 1;
    int64_t r = u % span;
    if (r < 0) r += span;
    return r - sb;
}

static inline bool f512_dg_accept_int(int64_t x, int64_t c, int64_t two_sigma_sq, int64_t u_acc) {
    int64_t d = x - c;
    return (d * d) <= (u_acc * two_sigma_sq);
}

static inline bool f512_sampler_z_from_bytes(const uint8_t *bs, size_t len, size_t *pos,
                                             int64_t c, int64_t sb, int64_t two_sigma_sq,
                                             int64_t *z_out) {
    while (*pos + 2 < len) {
        int64_t b0 = bs[*pos], b1 = bs[*pos + 1], u0 = bs[*pos + 2];
        *pos += 3;
        int64_t x = c + f512_center_sample_1d(b0 * 256 + b1, sb);
        if (f512_dg_accept_int(x, c, two_sigma_sq, u0 & 15)) {
            *z_out = x;
            return true;
        }
    }
    return false;
}

static inline void f512_trapdoor_step(int64_t q, int64_t f, int64_t g, int64_t F, int64_t G,
                                      int64_t c, int64_t dk0, int64_t dk1,
                                      int64_t *s1_out, int64_t *s2_out) {
    int64_t k0 = f512_round_div_int(-(c * F), q) + dk0;
    int64_t k1 = f512_round_div_int(c * f, q) + dk1;
    *s1_out = c - (k0 * g + k1 * G);
    *s2_out = k0 * f + k1 * F;
}

static inline bool f512_sign_with_shake256(const uint8_t *salt, size_t salt_len,
                                           const uint8_t *msg, size_t msg_len,
                                           int64_t f, int64_t g, int64_t F, int64_t G,
                                           int64_t *s1_out, int64_t *s2_out) {
    int32_t c0 = 0;
    f512_hash_to_point(salt, salt_len, msg, msg_len, &c0, 1);
    size_t cat_len = salt_len + msg_len;
    uint8_t *cat = (uint8_t *)malloc(cat_len);
    if (!cat) return false;
    memcpy(cat, salt, salt_len);
    memcpy(cat + salt_len, msg, msg_len);
    uint8_t stream[136];
    f512_shake256(cat, cat_len, stream, sizeof(stream));
    free(cat);

    size_t pos = 0;
    for (int k = 0; k < 32; ++k) {
        int64_t dk0 = 0, dk1 = 0, s1 = 0, s2 = 0;
        if (!f512_sampler_z_from_bytes(stream, sizeof(stream), &pos, 0, 4, 8, &dk0)) return false;
        if (!f512_sampler_z_from_bytes(stream, sizeof(stream), &pos, 0, 4, 8, &dk1)) return false;
        f512_trapdoor_step(FALCON512_Q, f, g, F, G, (int64_t)c0, dk0, dk1, &s1, &s2);
        if (s1 * s1 + s2 * s2 <= FALCON512_BETA_SQ) {
            *s1_out = s1;
            *s2_out = s2;
            return true;
        }
    }
    return false;
}

/* Recursive integer ffSampling (Algorithm 11) */
typedef struct f512_ldl_tree {
    bool is_leaf;
    int64_t two_sigma_sq;
    const int64_t *l10;
    size_t l10_len;
    const struct f512_ldl_tree *t0;
    const struct f512_ldl_tree *t1;
} f512_ldl_tree_t;

static inline bool f512_ff_sample(int64_t sb, const uint8_t *stream, size_t stream_len,
                                  size_t *pos, const int64_t *t, size_t t_len,
                                  const f512_ldl_tree_t *tree, int64_t *z_out) {
    if (tree->is_leaf) {
        if (t_len != 1) return false;
        return f512_sampler_z_from_bytes(stream, stream_len, pos, t[0], sb, tree->two_sigma_sq, z_out);
    }
    size_t h0 = (t_len + 1) / 2, h1 = t_len / 2;
    int64_t *t0 = (int64_t *)calloc(h0 ? h0 : 1, sizeof(int64_t));
    int64_t *t1 = (int64_t *)calloc(h1 ? h1 : 1, sizeof(int64_t));
    int64_t *z0 = (int64_t *)calloc(h0 ? h0 : 1, sizeof(int64_t));
    int64_t *z1 = (int64_t *)calloc(h1 ? h1 : 1, sizeof(int64_t));
    if (!t0 || !t1 || !z0 || !z1) { free(t0); free(t1); free(z0); free(z1); return false; }
    for (size_t i = 0; i < t_len; ++i) {
        if ((i & 1) == 0) t0[i >> 1] = t[i];
        else t1[i >> 1] = t[i];
    }
    bool ok = f512_ff_sample(sb, stream, stream_len, pos, t1, h1, tree->t1, z1);
    if (ok) {
        for (size_t i = 0; i < h0 && i < h1 && i < tree->l10_len; ++i)
            t0[i] += f512_round_div_int((t1[i] - z1[i]) * tree->l10[i], FALCON512_Q);
        ok = f512_ff_sample(sb, stream, stream_len, pos, t0, h0, tree->t0, z0);
    }
    if (ok) {
        size_t i = 0, p = 0;
        for (; i < h0 && i < h1; ++i) { z_out[p++] = z0[i]; z_out[p++] = z1[i]; }
        for (; i < h0; ++i) z_out[p++] = z0[i];
        for (; i < h1; ++i) z_out[p++] = z1[i];
    }
    free(t0); free(t1); free(z0); free(z1);
    return ok;
}

#ifdef __cplusplus
}
#endif
#endif /* FALCON512_SBP_H */
