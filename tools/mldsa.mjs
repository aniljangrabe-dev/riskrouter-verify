#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * ML-DSA (FIPS 204), the NIST post-quantum signature, in plain JavaScript with no dependencies
 * (docs/post-quantum.md). Key generation from a 32-byte seed, signing (hedged by default,
 * deterministic on request) and verification, for ML-DSA-44, -65 and -87, pure mode with a
 * context string. Held to NIST's ACVP test vectors by tests/mldsa.test.mjs; the Python verifier
 * (tools/python/riskrouter_verify.py, verify_mldsa) is written separately and held to the same.
 *
 * It is not constant-time: sign only on a machine you control (the operator's runner), never
 * where someone else can time it. Verification handles nothing secret.
 */
import crypto from 'node:crypto';

const Q = 8380417;
const N = 256;
const D = 13;
export const PARAMS = {
  'ML-DSA-44': { k: 4, l: 4, eta: 2, tau: 39, lambda: 128, gamma1: 1 << 17, gamma2: (Q - 1) / 88, beta: 78, omega: 80 },
  'ML-DSA-65': { k: 6, l: 5, eta: 4, tau: 49, lambda: 192, gamma1: 1 << 19, gamma2: (Q - 1) / 32, beta: 196, omega: 55 },
  'ML-DSA-87': { k: 8, l: 7, eta: 2, tau: 60, lambda: 256, gamma1: 1 << 19, gamma2: (Q - 1) / 32, beta: 120, omega: 75 }
};

const mod = (a) => { const r = a % Q; return r < 0 ? r + Q : r; };
const modpm = (a, m) => { let r = a % m; if (r < 0) r += m; return r > m >> 1 ? r - m : r; };   // in (-m/2, m/2]
const centered = (a) => modpm(a, Q);
const bitlen = (x) => x.toString(2).length;
// a*b < 2^46 for a, b < 2^23, so plain Numbers are exact.
const mm = (a, b) => (a * b) % Q;

function xof(alg, data, len) { return crypto.createHash(alg, { outputLength: len }).update(data).digest(); }
const H = (data, len) => xof('shake256', data, len);
const G = (data, len) => xof('shake128', data, len);

/** Read a SHAKE stream lazily: SHAKE output is prefix-consistent, so a longer read extends a shorter one. */
function stream(alg, data, chunk) {
  let buf = xof(alg, data, chunk), pos = 0;
  return () => { if (pos >= buf.length) buf = xof(alg, data, buf.length * 2); return buf[pos++]; };
}

/* ------------------------------------------------------------------ NTT */

const ZETAS = (() => {
  const brv8 = (x) => { let r = 0; for (let i = 0; i < 8; i++) r |= ((x >> i) & 1) << (7 - i); return r; };
  const pow = (b, e) => { let r = 1n, x = BigInt(b), m = BigInt(Q), k = BigInt(e); while (k) { if (k & 1n) r = r * x % m; x = x * x % m; k >>= 1n; } return Number(r); };
  return Array.from({ length: 256 }, (_, k) => pow(1753, brv8(k)));
})();
const F = 8347681;   // 256^-1 mod q

function ntt(f) {
  const w = f.slice();
  let m = 0;
  for (let len = 128; len >= 1; len >>= 1) {
    for (let start = 0; start < N; start += 2 * len) {
      const z = ZETAS[++m];
      for (let j = start; j < start + len; j++) {
        const t = mm(z, w[j + len]);
        w[j + len] = mod(w[j] - t);
        w[j] = mod(w[j] + t);
      }
    }
  }
  return w;
}
function intt(w) {
  const f = w.slice();
  let m = 256;
  for (let len = 1; len < N; len <<= 1) {
    for (let start = 0; start < N; start += 2 * len) {
      const z = Q - ZETAS[--m];
      for (let j = start; j < start + len; j++) {
        const t = f[j];
        f[j] = mod(t + f[j + len]);
        f[j + len] = mm(z, mod(t - f[j + len]));
      }
    }
  }
  return f.map((x) => mm(x, F));
}
const pmul = (a, b) => a.map((x, i) => mm(x, b[i]));
const padd = (a, b) => a.map((x, i) => mod(x + b[i]));
const psub = (a, b) => a.map((x, i) => mod(x - b[i]));
/** Â ∘ v̂: k polynomials from a k×l matrix and l polynomials, all in the NTT domain. */
const matvec = (A, v) => A.map((row) => row.reduce((acc, a, j) => padd(acc, pmul(a, v[j])), new Array(N).fill(0)));

/* ------------------------------------------------------------- sampling */

function expandA(rho, { k, l }) {
  const A = [];
  for (let r = 0; r < k; r++) {
    A.push([]);
    for (let s = 0; s < l; s++) {
      const next = stream('shake128', Buffer.concat([rho, Buffer.from([s, r])]), 840);
      const a = [];
      while (a.length < N) {
        const c = next() | (next() << 8) | ((next() & 0x7f) << 16);
        if (c < Q) a.push(c);
      }
      A[r].push(a);
    }
  }
  return A;
}
function rejBounded(seed, eta) {
  const next = stream('shake256', seed, 272);
  const a = [];
  const take = (b) => {
    if (eta === 2 && b < 15) a.push(mod(2 - (b % 5)));
    else if (eta === 4 && b < 9) a.push(mod(4 - b));
  };
  while (a.length < N) {
    const z = next();
    take(z & 15);
    if (a.length < N) take(z >> 4);
  }
  return a;
}
function expandS(rhoPrime, { k, l, eta }) {
  const idx = (r) => Buffer.concat([rhoPrime, Buffer.from([r & 0xff, r >> 8])]);
  return [Array.from({ length: l }, (_, r) => rejBounded(idx(r), eta)), Array.from({ length: k }, (_, r) => rejBounded(idx(r + l), eta))];
}
function expandMask(rho, kappa, { l, gamma1 }) {
  const c = 1 + bitlen(gamma1 - 1);
  return Array.from({ length: l }, (_, r) => {
    const n = kappa + r;
    return bitUnpack(H(Buffer.concat([rho, Buffer.from([n & 0xff, n >> 8])]), 32 * c), gamma1 - 1, gamma1).map(mod);
  });
}
function sampleInBall(rho, tau) {
  const c = new Array(N).fill(0);
  const next = stream('shake256', rho, 136);
  const s = []; for (let i = 0; i < 8; i++) s.push(next());
  const bit = (i) => (s[i >> 3] >> (i & 7)) & 1;
  for (let i = N - tau; i < N; i++) {
    let j; do { j = next(); } while (j > i);
    c[i] = c[j];
    c[j] = bit(i + tau - N) ? Q - 1 : 1;
  }
  return c;
}

/* ------------------------------------------------------------- rounding */

function power2Round(r) {
  const rp = mod(r);
  const r0 = modpm(rp, 1 << D);
  return [(rp - r0) / (1 << D), r0];
}
function decompose(r, gamma2) {
  const rp = mod(r);
  let r0 = modpm(rp, 2 * gamma2), r1;
  if (rp - r0 === Q - 1) { r1 = 0; r0 -= 1; } else r1 = (rp - r0) / (2 * gamma2);
  return [r1, r0];
}
const highBits = (r, g2) => decompose(r, g2)[0];
const lowBits = (r, g2) => decompose(r, g2)[1];
function useHint(h, r, gamma2) {
  const m = (Q - 1) / (2 * gamma2);
  const [r1, r0] = decompose(r, gamma2);
  if (h && r0 > 0) return (r1 + 1) % m;
  if (h && r0 <= 0) return (r1 - 1 + m) % m;
  return r1;
}

/* ------------------------------------------------------------- encoding */

function packBits(values, bits) {
  const out = Buffer.alloc((values.length * bits) / 8);
  let acc = 0n, nacc = 0, pos = 0;
  for (const v of values) {
    acc |= BigInt(v) << BigInt(nacc); nacc += bits;
    while (nacc >= 8) { out[pos++] = Number(acc & 0xffn); acc >>= 8n; nacc -= 8; }
  }
  return out;
}
function unpackBits(buf, bits, count) {
  const out = []; let acc = 0, nacc = 0, pos = 0;
  const mask = (1 << bits) - 1;
  while (out.length < count) {
    while (nacc < bits) { acc += buf[pos++] * 2 ** nacc; nacc += 8; }
    out.push(acc % (mask + 1)); acc = Math.floor(acc / (mask + 1)); nacc -= bits;
  }
  return out;
}
const simpleBitPack = (w, b) => packBits(w, bitlen(b));
const bitPack = (w, a, b) => packBits(w.map((x) => b - x), bitlen(a + b));
function bitUnpack(v, a, b) { return unpackBits(v, bitlen(a + b), N).map((x) => b - x); }

function pkEncode(rho, t1) { return Buffer.concat([rho, ...t1.map((p) => simpleBitPack(p, (1 << 10) - 1))]); }
function pkDecode(pk, { k }) {
  if (pk.length !== 32 + 320 * k) return null;
  return [pk.subarray(0, 32), Array.from({ length: k }, (_, i) => unpackBits(pk.subarray(32 + 320 * i, 32 + 320 * (i + 1)), 10, N))];
}
function skEncode(rho, K, tr, s1, s2, t0, { eta }) {
  return Buffer.concat([rho, K, tr, ...s1.map((p) => bitPack(p.map(centered), eta, eta)), ...s2.map((p) => bitPack(p.map(centered), eta, eta)),
    ...t0.map((p) => bitPack(p, (1 << (D - 1)) - 1, 1 << (D - 1)))]);
}
function skDecode(sk, { k, l, eta }) {
  const e = bitlen(2 * eta) * 32, t = D * 32;
  if (sk.length !== 128 + (k + l) * e + k * t) throw new Error('the private key is the wrong length for this parameter set');
  let o = 128;
  const take = (n) => { const b = sk.subarray(o, o + n); o += n; return b; };
  const s1 = Array.from({ length: l }, () => bitUnpack(take(e), eta, eta));
  const s2 = Array.from({ length: k }, () => bitUnpack(take(e), eta, eta));
  const t0 = Array.from({ length: k }, () => bitUnpack(take(t), (1 << (D - 1)) - 1, 1 << (D - 1)));
  return { rho: sk.subarray(0, 32), K: sk.subarray(32, 64), tr: sk.subarray(64, 128), s1, s2, t0 };
}
function sigEncode(ct, z, h, { gamma1, omega, k }) {
  const y = Buffer.alloc(omega + k);
  let idx = 0;
  h.forEach((p, i) => { p.forEach((b, j) => { if (b) y[idx++] = j; }); y[omega + i] = idx; });
  return Buffer.concat([ct, ...z.map((p) => bitPack(p, gamma1 - 1, gamma1)), y]);
}
function sigDecode(sig, { k, l, lambda, gamma1, omega }) {
  const cl = lambda / 4, zl = 32 * (1 + bitlen(gamma1 - 1));
  if (sig.length !== cl + l * zl + omega + k) return null;
  const ct = sig.subarray(0, cl);
  const z = Array.from({ length: l }, (_, i) => bitUnpack(sig.subarray(cl + i * zl, cl + (i + 1) * zl), gamma1 - 1, gamma1));
  const y = sig.subarray(cl + l * zl);
  const h = Array.from({ length: k }, () => new Array(N).fill(0));
  let idx = 0;
  for (let i = 0; i < k; i++) {
    if (y[omega + i] < idx || y[omega + i] > omega) return null;
    const first = idx;
    while (idx < y[omega + i]) {
      if (idx > first && y[idx - 1] >= y[idx]) return null;
      h[i][y[idx]] = 1; idx++;
    }
  }
  for (let i = idx; i < omega; i++) if (y[i] !== 0) return null;
  return { ct, z, h };
}
const w1Encode = (w1, { gamma2 }) => Buffer.concat(w1.map((p) => simpleBitPack(p, (Q - 1) / (2 * gamma2) - 1)));
const infNorm = (vec) => Math.max(...vec.map((p) => Math.max(...p.map((x) => Math.abs(centered(x))))));

/* ----------------------------------------------------------- the scheme */

function param(set) { const p = PARAMS[set]; if (!p) throw new Error(`${set} is not ML-DSA-44, -65 or -87`); return p; }

/** ML-DSA.KeyGen_internal: the key pair a 32-byte seed gives. */
export function keyGen(set, seed) {
  const p = param(set);
  if (seed.length !== 32) throw new Error('the seed is 32 bytes');
  const e = H(Buffer.concat([seed, Buffer.from([p.k, p.l])]), 128);
  const rho = e.subarray(0, 32), rhoP = e.subarray(32, 96), K = e.subarray(96, 128);
  const A = expandA(rho, p);
  const [s1, s2] = expandS(rhoP, p);
  const t = matvec(A, s1.map(ntt)).map(intt).map((x, i) => padd(x, s2[i]));
  const t1 = [], t0 = [];
  for (const poly of t) { const a = [], b = []; for (const c of poly) { const [h, lo] = power2Round(c); a.push(h); b.push(lo); } t1.push(a); t0.push(b); }
  const publicKey = pkEncode(rho, t1);
  const tr = H(publicKey, 64);
  return { publicKey, secretKey: skEncode(rho, K, tr, s1, s2, t0, p) };
}

/** M' for pure ML-DSA: 0 || len(ctx) || ctx || M. */
export function messagePrime(message, context = Buffer.alloc(0)) {
  if (context.length > 255) throw new Error('the context is at most 255 bytes');
  return Buffer.concat([Buffer.from([0, context.length]), context, message]);
}

/** ML-DSA.Sign_internal. rnd: 32 bytes (all zero for the deterministic variant). mu, when given, replaces H(tr || M'). */
export function signInternal(set, secretKey, mPrime, rnd, { mu: muIn = null } = {}) {
  const p = param(set);
  const { rho, K, tr, s1, s2, t0 } = skDecode(Buffer.from(secretKey), p);
  const s1h = s1.map((x) => ntt(x.map(mod))), s2h = s2.map((x) => ntt(x.map(mod))), t0h = t0.map((x) => ntt(x.map(mod)));
  const A = expandA(rho, p);
  const mu = muIn ?? H(Buffer.concat([tr, mPrime]), 64);
  const rhoPP = H(Buffer.concat([K, rnd, mu]), 64);
  for (let kappa = 0; kappa < 1 << 16; kappa += p.l) {
    const y = expandMask(rhoPP, kappa, p);
    const w = matvec(A, y.map(ntt)).map(intt);
    const w1 = w.map((poly) => poly.map((c) => highBits(c, p.gamma2)));
    const ct = H(Buffer.concat([mu, w1Encode(w1, p)]), p.lambda / 4);
    const ch = ntt(sampleInBall(ct, p.tau));
    const cs1 = s1h.map((x) => intt(pmul(ch, x)));
    const cs2 = s2h.map((x) => intt(pmul(ch, x)));
    const z = y.map((x, i) => padd(x, cs1[i]));
    const wcs2 = w.map((x, i) => psub(x, cs2[i]));
    if (infNorm(z) >= p.gamma1 - p.beta) continue;
    if (Math.max(...wcs2.map((poly) => Math.max(...poly.map((c) => Math.abs(lowBits(c, p.gamma2)))))) >= p.gamma2 - p.beta) continue;
    const ct0 = t0h.map((x) => intt(pmul(ch, x)));
    if (infNorm(ct0) >= p.gamma2) continue;
    const h = ct0.map((poly, i) => poly.map((c, j) => {
      const r = mod(wcs2[i][j] + c);   // w − cs2 + ct0
      return highBits(r, p.gamma2) !== highBits(mod(r - c), p.gamma2) ? 1 : 0;   // MakeHint(−ct0, w − cs2 + ct0)
    }));
    if (h.reduce((s, poly) => s + poly.reduce((a, b) => a + b, 0), 0) > p.omega) continue;
    return sigEncode(ct, z.map((poly) => poly.map(centered)), h, p);
  }
  throw new Error('signing did not finish');
}

/** ML-DSA.Verify_internal. */
export function verifyInternal(set, publicKey, mPrime, signature, { mu: muIn = null } = {}) {
  const p = param(set);
  const pk = Buffer.from(publicKey), sig = Buffer.from(signature);
  const dec = pkDecode(pk, p);
  const s = sigDecode(sig, p);
  if (!dec || !s) return false;
  const [rho, t1] = dec;
  if (infNorm(s.z) >= p.gamma1 - p.beta) return false;
  const A = expandA(rho, p);
  const mu = muIn ?? H(Buffer.concat([H(pk, 64), mPrime]), 64);
  const ch = ntt(sampleInBall(s.ct, p.tau));
  const az = matvec(A, s.z.map((x) => ntt(x.map(mod))));
  const w = az.map((x, i) => intt(psub(x, pmul(ch, ntt(t1[i].map((c) => mod(c * (1 << D))))))));
  const w1 = w.map((poly, i) => poly.map((c, j) => useHint(s.h[i][j], c, p.gamma2)));
  const ct2 = H(Buffer.concat([mu, w1Encode(w1, p)]), p.lambda / 4);
  return crypto.timingSafeEqual(ct2, s.ct);
}

/** Sign a message (pure ML-DSA). Hedged unless deterministic is set. */
export function sign(set, secretKey, message, { context = Buffer.alloc(0), deterministic = false } = {}) {
  return signInternal(set, secretKey, messagePrime(Buffer.from(message), Buffer.from(context)), deterministic ? Buffer.alloc(32) : crypto.randomBytes(32));
}
/** Verify a pure ML-DSA signature. */
export function verify(set, publicKey, message, signature, { context = Buffer.alloc(0) } = {}) {
  if (context.length > 255) return false;
  return verifyInternal(set, publicKey, messagePrime(Buffer.from(message), Buffer.from(context)), signature);
}
