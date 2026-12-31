// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Self-contained, zero-float JavaScript (ES module) port of the Coq/OCaml Falcon-512 stack
// (P09AB + P09AC + P09AD + P09AE) using BigInt for exact 64-bit Keccak lanes.

export const FALCON512_Q = 12289;
export const FALCON512_H2P_K = 61445;
export const FALCON512_BETA_SQ = 34034726n;
export const FALCON512_PSI_512 = 49;
export const FALCON512_PSI_INV = 1254;
export const FALCON512_INV_512 = 12265;
export const FALCON512_PK_HDR = 0x09;
export const FALCON512_SIG_HDR = 0x39;

const M64 = (1n << 64n) - 1n;
const RC = [
  0x0000000000000001n, 0x0000000000008082n, 0x800000000000808an, 0x8000000080008000n,
  0x000000000000808bn, 0x0000000080000001n, 0x8000000080008081n, 0x8000000000008009n,
  0x000000000000008an, 0x0000000000000088n, 0x0000000080008009n, 0x000000008000000an,
  0x000000008000808bn, 0x800000000000008bn, 0x8000000000008089n, 0x8000000000008003n,
  0x8000000000008002n, 0x8000000000000080n, 0x000000000000800an, 0x800000008000000an,
  0x8000000080008081n, 0x8000000000008080n, 0x0000000080000001n, 0x8000000080008008n,
];
const ROTC = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

const rotl64 = (x, n) => {
  const s = BigInt(n & 63);
  return s === 0n ? (x & M64) : ((x << s) | (x >> (64n - s))) & M64;
};

export function keccakF1600(state) {
  let st = state.map((x) => x & M64);
  for (let r = 0; r < 24; r++) {
    const bc = [0, 1, 2, 3, 4].map((x) => st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20]);
    for (let x = 0; x < 5; x++) {
      const d = bc[(x + 4) % 5] ^ rotl64(bc[(x + 1) % 5], 1);
      for (let y = 0; y < 25; y += 5) st[y + x] ^= d;
    }
    const t = st.map((v, i) => rotl64(v, ROTC[i]));
    const p = new Array(25);
    for (let y = 0; y < 5; y++) for (let x = 0; x < 5; x++) p[y * 5 + x] = t[x * 5 + ((x + 3 * y) % 5)];
    const nxt = new Array(25);
    for (let y = 0; y < 25; y += 5)
      for (let x = 0; x < 5; x++)
        nxt[y + x] = p[y + x] ^ ((p[y + ((x + 1) % 5)] ^ M64) & p[y + ((x + 2) % 5)]);
    nxt[0] ^= RC[r];
    st = nxt;
  }
  return st;
}

export function sponge(rate, dsep, bytes, outLen) {
  let st = new Array(25).fill(0n);
  let pos = 0;
  for (const b of bytes) {
    st[pos >> 3] ^= BigInt(b & 0xff) << BigInt((pos & 7) * 8);
    if (++pos === rate) { st = keccakF1600(st); pos = 0; }
  }
  st[pos >> 3] ^= BigInt(dsep) << BigInt((pos & 7) * 8);
  st[(rate - 1) >> 3] ^= 0x80n << BigInt(((rate - 1) & 7) * 8);
  st = keccakF1600(st);
  const out = new Uint8Array(outLen);
  let w = 0;
  while (w < outLen) {
    const take = Math.min(rate, outLen - w);
    for (let i = 0; i < take; i++)
      out[w + i] = Number((st[i >> 3] >> BigInt((i & 7) * 8)) & 0xffn);
    w += take;
    if (w < outLen) st = keccakF1600(st);
  }
  return out;
}

export const sha3_256 = (bytes) => sponge(136, 0x06, bytes, 32);
export const shake128 = (bytes, n) => sponge(168, 0x1f, bytes, n);
export const shake256 = (bytes, n) => sponge(136, 0x1f, bytes, n);

export function hashToPoint(salt, msg, n) {
  let st = new Array(25).fill(0n);
  let pos = 0;
  for (const arr of [salt, msg]) {
    for (const b of arr) {
      st[pos >> 3] ^= BigInt(b & 0xff) << BigInt((pos & 7) * 8);
      if (++pos === 136) { st = keccakF1600(st); pos = 0; }
    }
  }
  st[pos >> 3] ^= 0x1fn << BigInt((pos & 7) * 8);
  st[135 >> 3] ^= 0x80n << BigInt((135 & 7) * 8);
  st = keccakF1600(st);
  const pts = [], buf = [];
  while (pts.length < n) {
    if (buf.length < 2) {
      for (let i = 0; i < 136; i++)
        buf.push(Number((st[i >> 3] >> BigInt((i & 7) * 8)) & 0xffn));
      st = keccakF1600(st);
    }
    const t = (buf.shift() << 8) | buf.shift();
    if (t < FALCON512_H2P_K) pts.push(t % FALCON512_Q);
  }
  return pts;
}

const fqNorm = (x) => ((x % FALCON512_Q) + FALCON512_Q) % FALCON512_Q;
export const fqMul = (a, b) => fqNorm(a * b);
export function fqPow(base, exp) {
  let r = 1, b = fqNorm(base), e = exp;
  while (e > 0) { if (e & 1) r = fqMul(r, b); b = fqMul(b, b); e >>= 1; }
  return r;
}
export const fqInv = (a) => (fqNorm(a) === 0 ? 0 : fqPow(a, FALCON512_Q - 2));

export function nttEvalAll(n, psi, p) {
  return Array.from({ length: n }, (_, j) => {
    const omega = fqPow(psi, 2 * j + 1);
    let acc = 0, w = 1;
    for (const c of p) { acc = fqNorm(acc + c * w); w = fqMul(w, omega); }
    return acc;
  });
}

export function nttInvAll(n, psiInv, invN, phat) {
  return Array.from({ length: n }, (_, i) => {
    let s = 0;
    for (let k = 0; k < n; k++) s = fqNorm(s + phat[k] * fqPow(psiInv, (2 * k + 1) * i));
    return fqMul(invN, s);
  });
}

export function ntruComputePk(n, psi, psiInv, invN, f, g) {
  const fh = nttEvalAll(n, psi, f), gh = nttEvalAll(n, psi, g);
  if (fh.includes(0)) return null;
  return nttInvAll(n, psiInv, invN, fh.map((v, i) => fqMul(gh[i], fqInv(v))));
}

export function ntruCheckPkRel(n, psi, f, g, h) {
  const fh = nttEvalAll(n, psi, f), gh = nttEvalAll(n, psi, g), hh = nttEvalAll(n, psi, h);
  return fh.every((v, i) => fqMul(v, hh[i]) === gh[i]);
}

export function pkEncode(h) {
  const out = [FALCON512_PK_HDR];
  for (let i = 0; i + 3 < h.length; i += 4) {
    const x =
      (BigInt(h[i] & 0x3fff) << 42n) |
      (BigInt(h[i + 1] & 0x3fff) << 28n) |
      (BigInt(h[i + 2] & 0x3fff) << 14n) |
      BigInt(h[i + 3] & 0x3fff);
    for (let b = 6; b >= 0; b--) out.push(Number((x >> BigInt(b * 8)) & 0xffn));
  }
  return Uint8Array.from(out);
}

export function pkDecode(bs) {
  if (!bs.length || bs[0] !== FALCON512_PK_HDR) return null;
  const out = [];
  for (let i = 1; i + 6 < bs.length; i += 7) {
    let x = 0n;
    for (let b = 0; b < 7; b++) x = (x << 8n) | BigInt(bs[i + b]);
    out.push(Number((x >> 42n) & 0x3fffn), Number((x >> 28n) & 0x3fffn), Number((x >> 14n) & 0x3fffn), Number(x & 0x3fffn));
  }
  return out;
}

export function grEncodeCoeff(s) {
  const sign = s < 0 ? 1 : 0, mag = Math.abs(s), low = mag & 127, high = mag >> 7;
  const bits = [sign];
  for (let i = 6; i >= 0; i--) bits.push((low >> i) & 1);
  for (let i = 0; i < high; i++) bits.push(0);
  bits.push(1);
  return bits;
}

export function grDecodeCoeff(bits) {
  if (bits.length < 9) return null;
  const sign = bits[0];
  let low = 0;
  for (let i = 1; i < 8; i++) low = (low << 1) | bits[i];
  let idx = 8;
  while (idx < bits.length && bits[idx] === 0) idx++;
  if (idx >= bits.length) return null;
  const mag = (idx - 8) * 128 + low;
  if (sign && mag === 0) return null;
  return [sign ? -mag : mag, bits.slice(idx + 1)];
}

export const roundDivInt = (num, den) => {
  if (den <= 0) return 0;
  const n = 2 * num + den, d = 2 * den;
  return Math.floor(n / d);
};

function samplerZ(stream, state, c, sb, twoSigmaSq) {
  const span = 2 * sb + 1;
  while (state.pos + 2 < stream.length) {
    const b0 = stream[state.pos], b1 = stream[state.pos + 1], u0 = stream[state.pos + 2];
    state.pos += 3;
    const x = c + (((b0 * 256 + b1) % span) - sb);
    if ((x - c) * (x - c) <= (u0 & 15) * twoSigmaSq) return x;
  }
  return null;
}

export function trapdoorStep(q, f, g, F, G, c, dk0, dk1) {
  const k0 = roundDivInt(-(c * F), q) + dk0;
  const k1 = roundDivInt(c * f, q) + dk1;
  return [c - (k0 * g + k1 * G), k0 * f + k1 * F];
}

export function signWithShake256(salt, msg, f, g, F, G) {
  const c0 = hashToPoint(salt, msg, 1)[0];
  const cat = new Uint8Array(salt.length + msg.length);
  cat.set(salt, 0); cat.set(msg, salt.length);
  const stream = shake256(cat, 136);
  const st = { pos: 0 };
  for (let i = 0; i < 32; i++) {
    const dk0 = samplerZ(stream, st, 0, 4, 8);
    if (dk0 === null) return null;
    const dk1 = samplerZ(stream, st, 0, 4, 8);
    if (dk1 === null) return null;
    const [s1, s2] = trapdoorStep(FALCON512_Q, f, g, F, G, c0, dk0, dk1);
    if (BigInt(s1) * BigInt(s1) + BigInt(s2) * BigInt(s2) <= FALCON512_BETA_SQ) return [s1, s2];
  }
  return null;
}

export function ffSample(sb, stream, state, t, tree) {
  if (tree.type === 'leaf') {
    const z = samplerZ(stream, state, t[0], sb, tree.twoSigmaSq);
    return z === null ? null : [z];
  }
  const t0 = [], t1 = [];
  t.forEach((v, i) => (i % 2 === 0 ? t0 : t1).push(v));
  const z1 = ffSample(sb, stream, state, t1, tree.t1);
  if (z1 === null) return null;
  const t0p = t0.map((v, i) => (i < tree.l10.length ? v + roundDivInt((t1[i] - z1[i]) * tree.l10[i], FALCON512_Q) : v));
  const z0 = ffSample(sb, stream, state, t0p, tree.t0);
  if (z0 === null) return null;
  const out = [];
  for (let i = 0; i < Math.max(z0.length, z1.length); i++) {
    if (i < z0.length) out.push(z0[i]);
    if (i < z1.length) out.push(z1[i]);
  }
  return out;
}

// Self-test when executed directly via Node.js
if (typeof process !== 'undefined' && process.argv[1] && process.argv[1].endsWith('falcon512_sbp.mjs')) {
  const hex = (u8) => [...u8].map((b) => b.toString(16).padStart(2, '0')).join('');
  const check = (name, cond) => {
    if (!cond) { console.error(`FAIL: ${name}`); process.exit(1); }
    console.log(`PASS: ${name}`);
  };
  const abc = Uint8Array.from([97, 98, 99]);
  const empty = new Uint8Array(0);
  const salt0 = new Uint8Array(40);
  check('SHA3-256("")', hex(sha3_256(empty)) === 'a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a');
  check('SHAKE-128("")[32]', hex(shake128(empty, 32)) === '7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26');
  check('SHAKE-256("")[32]', hex(shake256(empty, 32)) === '46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f');
  check('SHA3-256("abc")', hex(sha3_256(abc)) === '3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532');
  check('SHAKE-128("abc")[32]', hex(shake128(abc, 32)) === '5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8');
  check('SHAKE-256("abc")[32]', hex(shake256(abc, 32)) === '483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739');
  check('SHAKE-256(0..149)[32]', hex(shake256(Uint8Array.from({ length: 150 }, (_, i) => i), 32)) === 'c9adeddb1d7c12e75577a7ba78af0b8e0e472b0a810ff2166dbd8de55e137862');
  check('HashToPoint[:8]', JSON.stringify(hashToPoint(salt0, abc, 8)) === JSON.stringify([7916, 3318, 1529, 11367, 2601, 7388, 11012, 8001]));
  const h512 = hashToPoint(salt0, abc, 512);
  check('HashToPoint_512 len=512 & bounded < 12289', h512.length === 512 && h512.every((c) => c >= 0 && c < FALCON512_Q));
  check('psi^512 = -1 mod 12289', fqPow(FALCON512_PSI_512, 512) === FALCON512_Q - 1);
  check('psi * psi_inv = 1', fqMul(FALCON512_PSI_512, FALCON512_PSI_INV) === 1);
  check('512 * inv_512 = 1', fqMul(512, FALCON512_INV_512) === 1);
  check('fq_inv(7916)*7916 = 1', fqMul(7916, fqInv(7916)) === 1);
  const f = [1, 2, 0, 1], g = [0, 1, 3, 0];
  const h = ntruComputePk(4, 7143, 8246, fqInv(4), f, g);
  check('NTRU KeyGen n=4 h=g*f^-1', h !== null && ntruCheckPkRel(4, 7143, f, g, h));
  const pkIn = Array.from({ length: 512 }, (_, i) => (i * 37) % FALCON512_Q);
  const pkWire = pkEncode(pkIn);
  check('PK encode len=897 & hdr=0x09', pkWire.length === 897 && pkWire[0] === 0x09);
  check('PK decode roundtrip (512 coeffs)', JSON.stringify(pkDecode(pkWire)) === JSON.stringify(pkIn));
  const samples = [0, 1, -1, 127, -127, 128, -128, 255, -512, 1234, -2047];
  check('Golomb-Rice roundtrip (11 values)', samples.every((s) => {
    const r = grDecodeCoeff(grEncodeCoeff(s));
    return r !== null && r[0] === s && r[1].length === 0;
  }));
  check('Golomb-Rice rejects -0', grDecodeCoeff([1, 0, 0, 0, 0, 0, 0, 0, 1]) === null);
  const sig = signWithShake256(salt0, abc, 123, 11, 1, 100);
  const c0 = hashToPoint(salt0, abc, 1)[0];
  check('Trapdoor Sign->Verify (f=123,g=11,F=1,G=100)',
    sig !== null && fqNorm(sig[0] * 123 + sig[1] * 11) === fqNorm(c0 * 123) &&
    BigInt(sig[0]) ** 2n + BigInt(sig[1]) ** 2n <= FALCON512_BETA_SQ);
  const tree = { type: 'node', l10: [1536, -768], t0: { type: 'node', l10: [512], t0: { type: 'leaf', twoSigmaSq: 8 }, t1: { type: 'leaf', twoSigmaSq: 8 } }, t1: { type: 'node', l10: [-256], t0: { type: 'leaf', twoSigmaSq: 8 }, t1: { type: 'leaf', twoSigmaSq: 8 } } };
  const z = ffSample(4, shake256(abc, 136), { pos: 0 }, [100, -50, 25, -10], tree);
  console.log(`  ff_sample z = ${JSON.stringify(z)}`);
  check('ffSampling n=4 matches Coq/OCaml [104, -46, 23, -8]', JSON.stringify(z) === JSON.stringify([104, -46, 23, -8]));
  console.log('ALL_JS_FALCON_KATS=PASSED');
}
