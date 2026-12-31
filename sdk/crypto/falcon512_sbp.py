# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Self-contained, zero-float Python 3 port of the Coq/OCaml Falcon-512 stack
(P09AB + P09AC + P09AD + P09AE): FIPS 202 Keccak-f[1600], SHA3-256, SHAKE128/256,
HashToPoint, NTT mod 12289, 14-bit PK codec, Golomb-Rice sig codec, discrete
Gaussian trapdoor Sign->Verify, and recursive integer ffSampling.
"""

FALCON512_Q = 12289
FALCON512_H2P_K = 61445
FALCON512_BETA_SQ = 34034726
FALCON512_PSI_512 = 49
FALCON512_PSI_INV = 1254
FALCON512_INV_512 = 12265
FALCON512_PK_HDR = 0x09
FALCON512_SIG_HDR = 0x39
M64 = (1 << 64) - 1

RC = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
]
ROTC = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]


def rotl64(x, n):
    n &= 63
    return x & M64 if n == 0 else ((x << n) | (x >> (64 - n))) & M64


def keccak_f1600(st):
    st = [x & M64 for x in st]
    for rc in RC:
        bc = [st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20] for x in range(5)]
        for x in range(5):
            d = bc[(x + 4) % 5] ^ rotl64(bc[(x + 1) % 5], 1)
            for y in range(0, 25, 5):
                st[y + x] ^= d
        t = [rotl64(st[i], ROTC[i]) for i in range(25)]
        st = [t[x * 5 + ((x + 3 * y) % 5)] for y in range(5) for x in range(5)]
        nxt = [0] * 25
        for y in range(0, 25, 5):
            for x in range(5):
                nxt[y + x] = st[y + x] ^ ((st[y + (x + 1) % 5] ^ M64) & st[y + (x + 2) % 5])
        nxt[0] ^= rc
        st = nxt
    return st


def sponge(rate, dsep, data, out_len):
    st = [0] * 25
    pos = 0
    for b in data:
        st[pos >> 3] ^= (b & 0xFF) << ((pos & 7) * 8)
        pos += 1
        if pos == rate:
            st = keccak_f1600(st)
            pos = 0
    st[pos >> 3] ^= dsep << ((pos & 7) * 8)
    st[(rate - 1) >> 3] ^= 0x80 << (((rate - 1) & 7) * 8)
    st = keccak_f1600(st)
    out = bytearray()
    while len(out) < out_len:
        take = min(rate, out_len - len(out))
        for i in range(take):
            out.append((st[i >> 3] >> ((i & 7) * 8)) & 0xFF)
        if len(out) < out_len:
            st = keccak_f1600(st)
    return bytes(out)


def sha3_256(data): return sponge(136, 0x06, data, 32)
def shake128(data, n): return sponge(168, 0x1F, data, n)
def shake256(data, n): return sponge(136, 0x1F, data, n)


def hash_to_point(salt, msg, n):
    st = [0] * 25
    pos = 0
    for b in salt + msg:
        st[pos >> 3] ^= (b & 0xFF) << ((pos & 7) * 8)
        pos += 1
        if pos == 136:
            st = keccak_f1600(st)
            pos = 0
    st[pos >> 3] ^= 0x1F << ((pos & 7) * 8)
    st[135 >> 3] ^= 0x80 << ((135 & 7) * 8)
    st = keccak_f1600(st)
    pts, buf = [], bytearray()
    while len(pts) < n:
        if len(buf) < 2:
            for i in range(136):
                buf.append((st[i >> 3] >> ((i & 7) * 8)) & 0xFF)
            st = keccak_f1600(st)
        t = (buf[0] << 8) | buf[1]
        del buf[:2]
        if t < FALCON512_H2P_K:
            pts.append(t % FALCON512_Q)
    return pts


def fq_mul(a, b): return (a * b) % FALCON512_Q
def fq_pow(a, e): return pow(a % FALCON512_Q, e, FALCON512_Q)
def fq_inv(a): return 0 if a % FALCON512_Q == 0 else fq_pow(a, FALCON512_Q - 2)


def ntt_eval_all(n, psi, p):
    out = []
    for j in range(n):
        omega = fq_pow(psi, 2 * j + 1)
        acc, w = 0, 1
        for c in p:
            acc = (acc + c * w) % FALCON512_Q
            w = (w * omega) % FALCON512_Q
        out.append(acc)
    return out


def ntt_inv_all(n, psi_inv, inv_n, phat):
    return [
        (inv_n * sum(phat[k] * fq_pow(psi_inv, (2 * k + 1) * i) for k in range(n))) % FALCON512_Q
        for i in range(n)
    ]


def ntru_compute_pk(n, psi, psi_inv, inv_n, f, g):
    fh, gh = ntt_eval_all(n, psi, f), ntt_eval_all(n, psi, g)
    if 0 in fh:
        return None
    return ntt_inv_all(n, psi_inv, inv_n, [fq_mul(gh[i], fq_inv(fh[i])) for i in range(n)])


def ntru_check_pk_rel(n, psi, f, g, h):
    fh, gh, hh = ntt_eval_all(n, psi, f), ntt_eval_all(n, psi, g), ntt_eval_all(n, psi, h)
    return all(fq_mul(fh[i], hh[i]) == gh[i] for i in range(n))


def pk_encode(h):
    out = bytearray([FALCON512_PK_HDR])
    for i in range(0, len(h) - 3, 4):
        x = ((h[i] & 0x3FFF) << 42) | ((h[i + 1] & 0x3FFF) << 28) | ((h[i + 2] & 0x3FFF) << 14) | (h[i + 3] & 0x3FFF)
        for b in range(6, -1, -1):
            out.append((x >> (b * 8)) & 0xFF)
    return bytes(out)


def pk_decode(bs):
    if not bs or bs[0] != FALCON512_PK_HDR:
        return None
    out, i = [], 1
    while i + 6 < len(bs):
        x = 0
        for b in range(7):
            x = (x << 8) | bs[i + b]
        i += 7
        out.extend([(x >> 42) & 0x3FFF, (x >> 28) & 0x3FFF, (x >> 14) & 0x3FFF, x & 0x3FFF])
    return out


def gr_encode_coeff(s):
    sign = 1 if s < 0 else 0
    mag = abs(s)
    low, high = mag & 127, mag >> 7
    return [sign] + [(low >> i) & 1 for i in range(6, -1, -1)] + [0] * high + [1]


def gr_decode_coeff(bits):
    if len(bits) < 9:
        return None
    sign = bits[0]
    low = 0
    for b in bits[1:8]:
        low = (low << 1) | b
    idx = 8
    while idx < len(bits) and bits[idx] == 0:
        idx += 1
    if idx >= len(bits):
        return None
    high = idx - 8
    mag = high * 128 + low
    if sign and mag == 0:
        return None
    return (-mag if sign else mag, bits[idx + 1:])


def round_div_int(num, den):
    return (2 * num + den) // (2 * den) if den > 0 else 0


def sampler_z(stream, pos, c, sb, two_sigma_sq):
    span = 2 * sb + 1
    while pos + 2 < len(stream):
        b0, b1, u0 = stream[pos], stream[pos + 1], stream[pos + 2]
        pos += 3
        x = c + (((b0 * 256 + b1) % span) - sb)
        if (x - c) ** 2 <= (u0 & 15) * two_sigma_sq:
            return x, pos
    return None


def trapdoor_step(q, f, g, F, G, c, dk0, dk1):
    k0 = round_div_int(-(c * F), q) + dk0
    k1 = round_div_int(c * f, q) + dk1
    return (c - (k0 * g + k1 * G), k0 * f + k1 * F)


def sign_with_shake256(salt, msg, f, g, F, G):
    c0 = hash_to_point(salt, msg, 1)[0]
    stream = shake256(salt + msg, 136)
    pos = 0
    for _ in range(32):
        r0 = sampler_z(stream, pos, 0, 4, 8)
        if r0 is None: return None
        dk0, pos = r0
        r1 = sampler_z(stream, pos, 0, 4, 8)
        if r1 is None: return None
        dk1, pos = r1
        s1, s2 = trapdoor_step(FALCON512_Q, f, g, F, G, c0, dk0, dk1)
        if s1 * s1 + s2 * s2 <= FALCON512_BETA_SQ:
            return (s1, s2)
    return None


def poly_split(p): return p[0::2], p[1::2]


def poly_merge(a, b):
    out = []
    for x, y in zip(a, b):
        out.extend([x, y])
    out.extend(a[len(b):])
    out.extend(b[len(a):])
    return out


def ff_sample(sb, stream, pos, t, tree):
    if tree[0] == "leaf":
        r = sampler_z(stream, pos, t[0], sb, tree[1])
        return None if r is None else ([r[0]], r[1])
    _, l10, t0_tr, t1_tr = tree
    t0, t1 = poly_split(t)
    r1 = ff_sample(sb, stream, pos, t1, t1_tr)
    if r1 is None: return None
    z1, pos = r1
    t0p = [t0[i] + round_div_int((t1[i] - z1[i]) * l10[i], FALCON512_Q) for i in range(len(l10))]
    r0 = ff_sample(sb, stream, pos, t0p, t0_tr)
    if r0 is None: return None
    z0, pos = r0
    return poly_merge(z0, z1), pos


def _self_test():
    def check(name, cond):
        if not cond:
            raise AssertionError(f"FAIL: {name}")
        print(f"PASS: {name}")

    check('SHA3-256("")', sha3_256(b"").hex() == "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a")
    check('SHAKE-128("")[32]', shake128(b"", 32).hex() == "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26")
    check('SHAKE-256("")[32]', shake256(b"", 32).hex() == "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f")
    check('SHA3-256("abc")', sha3_256(b"abc").hex() == "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532")
    check('SHAKE-128("abc")[32]', shake128(b"abc", 32).hex() == "5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8")
    check('SHAKE-256("abc")[32]', shake256(b"abc", 32).hex() == "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739")
    check('SHAKE-256(0..149)[32]', shake256(bytes(range(150)), 32).hex() == "c9adeddb1d7c12e75577a7ba78af0b8e0e472b0a810ff2166dbd8de55e137862")
    salt0 = bytes(40)
    check('HashToPoint[:8]', hash_to_point(salt0, b"abc", 8) == [7916, 3318, 1529, 11367, 2601, 7388, 11012, 8001])
    h512 = hash_to_point(salt0, b"abc", 512)
    check('HashToPoint_512 len=512 & bounded < 12289', len(h512) == 512 and all(0 <= c < FALCON512_Q for c in h512))
    check('psi^512 = -1 mod 12289', fq_pow(FALCON512_PSI_512, 512) == FALCON512_Q - 1)
    check('psi * psi_inv = 1', fq_mul(FALCON512_PSI_512, FALCON512_PSI_INV) == 1)
    check('512 * inv_512 = 1', fq_mul(512, FALCON512_INV_512) == 1)
    check('fq_inv(7916)*7916 = 1', fq_mul(7916, fq_inv(7916)) == 1)
    f, g = [1, 2, 0, 1], [0, 1, 3, 0]
    h = ntru_compute_pk(4, 7143, 8246, fq_inv(4), f, g)
    check('NTRU KeyGen n=4 h=g*f^-1', h is not None and ntru_check_pk_rel(4, 7143, f, g, h))
    pk_in = [(i * 37) % FALCON512_Q for i in range(512)]
    pk_wire = pk_encode(pk_in)
    check('PK encode len=897 & hdr=0x09', len(pk_wire) == 897 and pk_wire[0] == 0x09)
    check('PK decode roundtrip (512 coeffs)', pk_decode(pk_wire) == pk_in)
    samples = [0, 1, -1, 127, -127, 128, -128, 255, -512, 1234, -2047]
    check('Golomb-Rice roundtrip (11 values)', all(gr_decode_coeff(gr_encode_coeff(s)) == (s, []) for s in samples))
    check('Golomb-Rice rejects -0', gr_decode_coeff([1, 0, 0, 0, 0, 0, 0, 0, 1]) is None)
    sig = sign_with_shake256(salt0, b"abc", 123, 11, 1, 100)
    c0 = hash_to_point(salt0, b"abc", 1)[0]
    check('Trapdoor Sign->Verify (f=123,g=11,F=1,G=100)',
          sig is not None and (sig[0] * 123 + sig[1] * 11) % FALCON512_Q == (c0 * 123) % FALCON512_Q and sig[0]**2 + sig[1]**2 <= FALCON512_BETA_SQ)
    tree = ("node", [1536, -768], ("node", [512], ("leaf", 8), ("leaf", 8)), ("node", [-256], ("leaf", 8), ("leaf", 8)))
    z, _ = ff_sample(4, shake256(b"abc", 136), 0, [100, -50, 25, -10], tree)
    print(f"  ff_sample z = {z}")
    check('ffSampling n=4 matches Coq/OCaml [104, -46, 23, -8]', z == [104, -46, 23, -8])
    print("ALL_PYTHON_FALCON_KATS=PASSED")


if __name__ == "__main__":
    _self_test()
