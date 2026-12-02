#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * Zero-knowledge proofs of inference for linear scoring models (docs/zk-linear.md).
 *
 * A firm commits once to a linear model, score = bias + sum(weight_i * input_i),
 * with one Pedersen commitment per weight on P-256. For each decision it proves,
 * in zero knowledge, that the committed model applied to the shown input gives
 * the shown score: the proof reveals nothing about the weights beyond that score.
 * Proving is one fixed-base scalar multiplication (well under a millisecond);
 * checking needs no secret and no trust in the firm or in us.
 *
 *   node zk.mjs commit model.json --secret <hex>           > commitment.json
 *   node zk.mjs prove  model.json --secret <hex> --input input.json   > proof.json
 *   node zk.mjs verify commitment.json proof.json
 *
 * model.json  { "features": ["income_band", ...], "weights": { "income_band": 120, ... }, "bias": -400 }
 *             or a decision tree (docs/zk-tree.md): { "features": [...], "bits": 32, "nodes": [
 *               { "feature": "income", "threshold": 30000, "left": 1, "right": 2 }, { "leaf": 200 }, ... ] }
 *             integers only (scale a real-valued model, e.g. by 10 000); a logistic model is proved on its
 *             linear score, which fixes the probability.
 *
 * Frozen (spec-vectors.json, `zk_linear`):
 *   H          the first point found by try-and-increment: x = SHA-256(UTF-8("riskrouter-zk-linear|1|H|" || counter)) as an
 *              integer, counter = 0, 1, ...; the first x < p with x^3 - 3x + b a square mod p; y = the even root
 *   r_name     HMAC-SHA256(secret, UTF-8("riskrouter-zk-linear|1|r|" || name)) mod n, name = "bias" for the bias
 *   C_name     value * G + r_name * H, value mod n, SEC1 compressed, lowercase hex
 *   commitment { "format": "riskrouter-zk-linear-model|1", "features": [...], "bias": C_bias, "weights": { name: C_name } }
 *   model_digest  SHA-256(UTF-8(RFC 8785 of the commitment))
 *   C*         C_bias + sum(input_name * C_name) = score * G + R * H, R = r_bias + sum(input_name * r_name)
 *   challenge  the first 16 bytes, as an integer, of SHA-256(UTF-8("riskrouter-zk-linear-proof|1|" || model_digest || "|" ||
 *              RFC 8785 of the input || "|" || score || "|" || T))
 *   proof      { "format": "riskrouter-zk-linear-proof|1", "model_digest", "input": {...}, "score", "t": T, "z": z }
 *              where T = k * H and z = k + challenge * R mod n (Schnorr, Fiat-Shamir); valid when
 *              z * H = T + challenge * (C* - score * G)
 *
 * What it does not hide: the input and the score are shown to whoever checks. Scores of a linear model on
 * enough different inputs (one more than its number of features) determine its weights, so a firm that
 * publishes many proofs of one model publishes the model; show proofs to the parties who need them.
 *
 * Standard-library Node only, so this file can be copied anywhere and run.
 */
import fs from 'node:fs';
import crypto from 'node:crypto';
import { canonicalRecord, RECORD_KEY } from './records.mjs';

export const MODEL_FORMAT = 'riskrouter-zk-linear-model|1';
export const PROOF_FORMAT = 'riskrouter-zk-linear-proof|1';
export const PROOF_SYSTEM = 'riskrouter-zk-linear|1';

/* ------------------------------------------------------------ P-256 */

const P = 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffffn;
const N = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551n;
const B = 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604bn;
const GX = 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296n;
const GY = 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5n;

const md = (a) => { const r = a % P; return r < 0n ? r + P : r; };
const mn = (a) => { const r = a % N; return r < 0n ? r + N : r; };
function pow(b, e, m) { let r = 1n; b %= m; while (e > 0n) { if (e & 1n) r = r * b % m; b = b * b % m; e >>= 1n; } return r; }
const inv = (a) => pow(md(a), P - 2n, P);
const onCurve = (x, y) => md(y * y - (x * x * x - 3n * x + B)) === 0n;

// Jacobian points [X, Y, Z]; Z = 0 is the point at infinity. Affine points [x, y].
const INF = [1n, 1n, 0n];
function dbl([X, Y, Z]) {
  if (Z === 0n || Y === 0n) return INF;
  const delta = Z * Z % P, gamma = Y * Y % P, beta = X * gamma % P;
  const alpha = 3n * md(X - delta) * (X + delta) % P;
  const X3 = md(alpha * alpha - 8n * beta);
  const Z3 = md((Y + Z) * (Y + Z) - gamma - delta);
  const Y3 = md(alpha * md(4n * beta - X3) - 8n * gamma * gamma % P);
  return [X3, Y3, Z3];
}
function add(p1, p2) {
  if (p1[2] === 0n) return p2;
  if (p2[2] === 0n) return p1;
  const [X1, Y1, Z1] = p1, [X2, Y2, Z2] = p2;
  const Z1Z1 = Z1 * Z1 % P, Z2Z2 = Z2 * Z2 % P;
  const U1 = X1 * Z2Z2 % P, U2 = X2 * Z1Z1 % P;
  const S1 = Y1 * Z2 % P * Z2Z2 % P, S2 = Y2 * Z1 % P * Z1Z1 % P;
  const H = md(U2 - U1), r = md(2n * (S2 - S1));
  if (H === 0n) return r === 0n ? dbl(p1) : INF;
  const I = 4n * H * H % P, J = H * I % P, V = U1 * I % P;
  const X3 = md(r * r - J - 2n * V);
  const Y3 = md(r * md(V - X3) - 2n * S1 * J);
  const Z3 = md(((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) % P * H);
  return [X3, Y3, Z3];
}
function addAffine(p1, [x2, y2]) {   // p1 Jacobian, second point affine
  if (p1[2] === 0n) return [x2, y2, 1n];
  const [X1, Y1, Z1] = p1;
  const Z1Z1 = Z1 * Z1 % P, U2 = x2 * Z1Z1 % P, S2 = y2 * Z1 % P * Z1Z1 % P;
  const H = md(U2 - X1), r = md(2n * (S2 - Y1));
  if (H === 0n) return r === 0n ? dbl(p1) : INF;
  const HH = H * H % P, I = 4n * HH % P, J = H * I % P, V = X1 * I % P;
  const X3 = md(r * r - J - 2n * V);
  const Y3 = md(r * md(V - X3) - 2n * Y1 * J);
  const Z3 = md((Z1 + H) * (Z1 + H) - Z1Z1 - HH);
  return [X3, Y3, Z3];
}
const neg = ([X, Y, Z]) => [X, md(-Y), Z];
function toAffine([X, Y, Z]) {
  if (Z === 0n) throw new Error('the point at infinity has no affine form');
  const zi = inv(Z), zi2 = zi * zi % P;
  return [X * zi2 % P, Y * zi2 % P * zi % P];
}
function equal(p1, p2) {
  if (p1[2] === 0n || p2[2] === 0n) return p1[2] === p2[2];
  const Z1Z1 = p1[2] * p1[2] % P, Z2Z2 = p2[2] * p2[2] % P;
  return p1[0] * Z2Z2 % P === p2[0] * Z1Z1 % P &&
    p1[1] * p2[2] % P * Z2Z2 % P === p2[1] * p1[2] % P * Z1Z1 % P;
}
/** k * point (Jacobian), any k: a 4-bit window. */
function mul(k, point) {
  k = mn(k);
  if (k === 0n || point[2] === 0n) return INF;
  const table = [INF, point];
  for (let i = 2; i < 16; i++) table.push(add(table[i - 1], point));
  let acc = INF;
  for (let shift = BigInt(Math.ceil(k.toString(2).length / 4) * 4 - 4); shift >= 0n; shift -= 4n) {
    acc = dbl(dbl(dbl(dbl(acc))));
    const w = Number((k >> shift) & 15n);
    if (w) acc = add(acc, table[w]);
  }
  return acc;
}
/** A fixed-base table: 32 windows of 8 bits, affine, so k * base is 32 mixed additions. */
function fixedTable(base) {
  const rows = [];
  let b = base;
  for (let w = 0; w < 32; w++) {
    const row = [INF, b];
    for (let j = 2; j < 256; j++) row.push(add(row[j - 1], b));
    rows.push(row);
    for (let d = 0; d < 8; d++) b = dbl(b);
  }
  // Batch inversion (Montgomery's trick): one inversion for all 8 160 points.
  const flat = rows.flatMap((row) => row.slice(1));
  const prefix = new Array(flat.length);
  let accZ = 1n;
  for (let i = 0; i < flat.length; i++) { prefix[i] = accZ; accZ = accZ * flat[i][2] % P; }
  let invAcc = inv(accZ);
  const affine = new Array(flat.length);
  for (let i = flat.length - 1; i >= 0; i--) {
    const zi = invAcc * prefix[i] % P;
    invAcc = invAcc * flat[i][2] % P;
    const zi2 = zi * zi % P;
    affine[i] = [flat[i][0] * zi2 % P, flat[i][1] * zi2 % P * zi % P];
  }
  return rows.map((_, w) => [null, ...affine.slice(w * 255, w * 255 + 255)]);
}
function mulFixed(k, table) {
  k = mn(k);
  let acc = INF;
  for (let w = 0; w < 32 && k > 0n; w++, k >>= 8n) {
    const d = Number(k & 255n);
    if (d) acc = addAffine(acc, table[w][d]);
  }
  return acc;
}

const hex32 = (v) => v.toString(16).padStart(64, '0');
export function encodePoint(point) {
  const [x, y] = toAffine(point);
  return (y & 1n ? '03' : '02') + hex32(x);
}
export function decodePoint(h) {
  if (typeof h !== 'string' || !/^0[23][0-9a-f]{64}$/.test(h)) throw new Error('a point is 33 bytes, SEC1 compressed, lowercase hex');
  const x = BigInt('0x' + h.slice(2));
  if (x >= P) throw new Error('a point\'s x is not below p');
  let y = pow(md(x * x * x - 3n * x + B), (P + 1n) / 4n, P);
  if (!onCurve(x, y)) throw new Error('not a point on P-256');
  if ((y & 1n) !== BigInt(h[1] === '3' ? 1 : 0)) y = P - y;
  return [x, y, 1n];
}

const G = [GX, GY, 1n];
const sha = (s) => crypto.createHash('sha256').update(s, 'utf8').digest();

/** H: a second generator whose discrete logarithm to G nobody knows (frozen). */
export function deriveH() {
  for (let counter = 0; ; counter++) {
    const x = BigInt('0x' + sha(`${PROOF_SYSTEM}|H|${counter}`).toString('hex'));
    if (x >= P) continue;
    const rhs = md(x * x * x - 3n * x + B);
    let y = pow(rhs, (P + 1n) / 4n, P);
    if (y * y % P !== rhs) continue;
    if (y & 1n) y = P - y;
    return { counter, point: [x, y, 1n] };
  }
}
const Hgen = deriveH().point;
let tables = null;
const fixed = () => (tables ||= { G: fixedTable(G), H: fixedTable(Hgen) });

/* ------------------------------------------------------------ the model */

const SAFE = BigInt(Number.MAX_SAFE_INTEGER);
function integer(v, what) {
  if (!Number.isSafeInteger(v)) throw new Error(`${what} is a whole number within ±(2^53 − 1); scale the model to integers`);
  return BigInt(v);
}
export function blinding(secretHex, name) {
  if (!/^(?:[0-9a-f]{2}){16,64}$/.test(secretHex || '')) throw new Error('the secret is 16 to 64 bytes written as lowercase hex');
  return mn(BigInt('0x' + crypto.createHmac('sha256', Buffer.from(secretHex, 'hex')).update(`${PROOF_SYSTEM}|r|${name}`, 'utf8').digest('hex')));
}
function checkModel(model) {
  const features = model?.features;
  if (!Array.isArray(features) || features.length === 0) throw new Error('features lists the model\'s inputs, at least one');
  if (new Set(features).size !== features.length) throw new Error('a feature is named twice');
  for (const f of features) if (!RECORD_KEY.test(f) || f === 'bias') throw new Error(`${JSON.stringify(f)} is not a usable feature name (^[a-z][a-z0-9_]{0,63}$, not "bias")`);
  for (const f of features) integer(model.weights?.[f], `the weight of ${f}`);
  if (Object.keys(model.weights || {}).length !== features.length) throw new Error('weights names exactly the features');
  integer(model.bias, 'the bias');
  return features;
}

/** The public commitment to a model, published or sealed once. */
export function commitModel(model, secretHex) {
  const features = checkModel(model);
  const { G: tg, H: th } = fixed();
  const c = (value, name) => encodePoint(add(mulFixed(mn(value), tg), mulFixed(blinding(secretHex, name), th)));
  return { format: MODEL_FORMAT, features: [...features],
    bias: c(BigInt(model.bias), 'bias'),
    weights: Object.fromEntries(features.map((f) => [f, c(BigInt(model.weights[f]), f)])) };
}
export const modelDigest = (commitment) => crypto.createHash('sha256').update(canonicalRecord(commitment), 'utf8').digest('hex');

function checkInput(features, input) {
  if (!input || typeof input !== 'object' || Array.isArray(input)) throw new Error('the input is an object of the model\'s features');
  const keys = Object.keys(input);
  if (keys.length !== features.length || !features.every((f) => keys.includes(f))) throw new Error('the input names exactly the model\'s features');
  return features.map((f) => integer(input[f], `input ${f}`));
}
export function challenge(digest, input, score, tHex) {
  const h = sha(`${PROOF_FORMAT}|${digest}|${canonicalRecord(input)}|${score}|${tHex}`);
  return BigInt('0x' + h.subarray(0, 16).toString('hex'));
}

/** Prove one decision: the committed model, applied to this input, gives this score. Returns the proof and its time in µs. */
export function prove(model, secretHex, commitment, input) {
  const features = checkModel(model);
  const xs = checkInput(features, input);
  fixed();   // the tables are built once per process, before any timing
  const t0 = process.hrtime.bigint();
  let score = BigInt(model.bias);
  let R = blinding(secretHex, 'bias');
  features.forEach((f, i) => { score += BigInt(model.weights[f]) * xs[i]; R = mn(R + xs[i] * blinding(secretHex, f)); });
  if (score > SAFE || score < -SAFE) throw new Error('the score is not within ±(2^53 − 1)');
  const digest = modelDigest(commitment);
  const k = mn(BigInt('0x' + crypto.createHmac('sha256', Buffer.from(secretHex, 'hex'))
    .update(`${PROOF_SYSTEM}|k|${digest}|${canonicalRecord(input)}|${score}`, 'utf8').digest('hex'))) || 1n;
  const t = encodePoint(mulFixed(k, fixed().H));
  const e = challenge(digest, input, score, t);
  const z = mn(k + e * R);
  const micros = Number(process.hrtime.bigint() - t0) / 1000;
  return { proof: { format: PROOF_FORMAT, model_digest: digest, input: { ...input }, score: Number(score), t, z: hex32(z) }, micros };
}

/** Check a proof against a model commitment. Lines of { ok } or { failed }, like the verifiers'. */
export function verify(commitment, proof) {
  const fail = (m) => [{ failed: `zk-linear: ${m}` }];
  try {
    if (commitment?.format !== MODEL_FORMAT) return fail(`the commitment is not ${MODEL_FORMAT}`);
    if (proof?.format !== PROOF_FORMAT) return fail(`the proof is not ${PROOF_FORMAT}`);
    const features = commitment.features;
    if (!Array.isArray(features) || !features.length || Object.keys(commitment.weights || {}).length !== features.length) return fail('the commitment does not name a weight per feature');
    const digest = modelDigest(commitment);
    if (proof.model_digest !== digest) return fail('the proof is for another model');
    const xs = checkInput(features, proof.input);
    const s = integer(proof.score, 'the score');
    if (!/^[0-9a-f]{64}$/.test(proof.z || '')) return fail('z is 32 bytes of lowercase hex');
    const z = BigInt('0x' + proof.z);
    if (z >= N) return fail('z is not below the group order');
    let cstar = decodePoint(commitment.bias);
    features.forEach((f, i) => { cstar = add(cstar, mul(mn(xs[i]), decodePoint(commitment.weights[f]))); });
    const T = decodePoint(proof.t);
    const e = challenge(digest, proof.input, s, proof.t);
    const { G: tg, H: th } = fixed();
    const right = add(T, mul(e, add(cstar, neg(mulFixed(mn(s), tg)))));
    return equal(mulFixed(z, th), right)
      ? [{ ok: `zk-linear: the committed model gives score ${proof.score} for this input; nothing about its weights is shown` }]
      : fail('the proof does not hold: this model does not give this score for this input, or the proof was altered');
  } catch (e) {
    return fail(e.message);
  }
}

/* ---------------------------------------------------------- decision trees */

/*
 * docs/zk-tree.md. A decision tree whose shape is public (which input each node tests) and whose thresholds and leaf
 * values are hidden in Pedersen commitments. A proof for one input shows the path the input takes and the output at
 * its leaf; each step's comparison (go left when input <= threshold) is proved by a range proof on the hidden
 * difference, bit by bit, with an OR-proof per bit; the leaf by a Schnorr proof like the linear model's.
 *
 *   commitment { "format": "riskrouter-zk-tree-model|1", "features": [...], "bits": k,
 *                "nodes": [ { "feature", "threshold": C, "left": i, "right": j } | { "leaf": C } ] }   root = node 0
 *   r          HMAC-SHA256(secret, UTF-8("riskrouter-zk-tree|1|r|" || "t" or "l" || "|" || node index)) mod n
 *   step       left:  d = threshold - input,     C_d = C_t - input*G,      blinding  r
 *              right: d = input - threshold - 1, C_d = (input-1)*G - C_t, blinding -r
 *              bits B_j = b_j*G + s_j*H (j < k) with sum 2^j*B_j = C_d; per bit an OR-proof that B_j commits to 0 or 1:
 *              a0, a1 points, c0, z0, z1 scalars, c1 = e - c0 mod 2^128; valid when z0*H = a0 + c0*B_j and
 *              z1*H = a1 + c1*(B_j - G)
 *   leaf       T = k*H, z = k + e*r_leaf mod n; valid when z*H = T + e*(C_leaf - output*G)
 *   e          the first 16 bytes of SHA-256(UTF-8("riskrouter-zk-tree-proof|1|" || model_digest || "|" || RFC 8785 of the
 *              input || "|" || path joined by "," || "|" || output || "|" || every B, a0, a1 in order, joined by "," ||
 *              "|" || T))
 */
export const TREE_MODEL_FORMAT = 'riskrouter-zk-tree-model|1';
export const TREE_PROOF_FORMAT = 'riskrouter-zk-tree-proof|1';
export const TREE_SYSTEM = 'riskrouter-zk-tree|1';
const C128 = 1n << 128n;

function treeBlinding(secretHex, kind, index) {
  if (!/^(?:[0-9a-f]{2}){16,64}$/.test(secretHex || '')) throw new Error('the secret is 16 to 64 bytes written as lowercase hex');
  return mn(BigInt('0x' + crypto.createHmac('sha256', Buffer.from(secretHex, 'hex')).update(`${TREE_SYSTEM}|r|${kind}|${index}`, 'utf8').digest('hex')));
}
function checkTreeShape(tree, needValues) {
  const { features, nodes } = tree || {};
  if (!Array.isArray(features) || !features.length || new Set(features).size !== features.length) throw new Error('features lists the inputs, each once');
  for (const f of features) if (!RECORD_KEY.test(f)) throw new Error(`${JSON.stringify(f)} is not a usable feature name`);
  const bits = tree.bits;
  if (!Number.isInteger(bits) || bits < 8 || bits > 52) throw new Error('bits is a whole number from 8 to 52: inputs and thresholds lie within ±2^(bits-1)');
  if (!Array.isArray(nodes) || !nodes.length) throw new Error('nodes lists the tree, root first');
  const seen = new Set();
  const walk = (i, depth) => {
    if (!Number.isInteger(i) || i < 0 || i >= nodes.length || seen.has(i)) throw new Error('the nodes do not form a tree from node 0');
    if (depth > 64) throw new Error('the tree is deeper than 64');
    seen.add(i);
    const n = nodes[i];
    if ('leaf' in n) { if (needValues) integer(n.leaf, `leaf ${i}`); return; }
    if (!features.includes(n.feature)) throw new Error(`node ${i} tests an input that is not a feature`);
    if (needValues) { const t = integer(n.threshold, `threshold ${i}`); if (t >= 1n << BigInt(bits - 1) || t < -(1n << BigInt(bits - 1))) throw new Error(`threshold ${i} is outside ±2^(bits-1)`); }
    walk(n.left, depth + 1); walk(n.right, depth + 1);
  };
  walk(0, 0);
  if (seen.size !== nodes.length) throw new Error('some nodes are not reachable from node 0');
  return { features, nodes, bits };
}

/** The public commitment to a tree: its shape in clear, its thresholds and leaves committed. */
export function commitTree(tree, secretHex) {
  const { features, nodes, bits } = checkTreeShape(tree, true);
  const { G: tg, H: th } = fixed();
  const c = (v, r) => encodePoint(add(mulFixed(mn(BigInt(v)), tg), mulFixed(r, th)));
  return { format: TREE_MODEL_FORMAT, features: [...features], bits,
    nodes: nodes.map((n, i) => ('leaf' in n ? { leaf: c(n.leaf, treeBlinding(secretHex, 'l', i)) }
      : { feature: n.feature, threshold: c(n.threshold, treeBlinding(secretHex, 't', i)), left: n.left, right: n.right })) };
}

function treeChallenge(digest, input, path, output, pts, tHex) {
  const h = sha(`${TREE_PROOF_FORMAT}|${digest}|${canonicalRecord(input)}|${path.join(',')}|${output}|${pts.join(',')}|${tHex}`);
  return BigInt('0x' + h.subarray(0, 16).toString('hex'));
}

/** Prove one decision of the committed tree. Returns the proof and its time in µs. */
export function proveTree(tree, secretHex, commitment, input) {
  const { features, nodes, bits } = checkTreeShape(tree, true);
  const xs = checkInput(features, input);
  const x = Object.fromEntries(features.map((f, i) => [f, xs[i]]));
  const lim = 1n << BigInt(bits - 1);
  for (const f of features) if (x[f] >= lim || x[f] < -lim) throw new Error(`input ${f} is outside ±2^(bits-1)`);
  fixed();
  const t0 = process.hrtime.bigint();
  const digest = modelDigest(commitment);
  const { G: tg, H: th } = fixed();
  const det = (label) => mn(BigInt('0x' + crypto.createHmac('sha256', Buffer.from(secretHex, 'hex'))
    .update(`${TREE_SYSTEM}|k|${digest}|${canonicalRecord(input)}|${label}`, 'utf8').digest('hex'))) || 1n;
  const det128 = (label) => det(label) % C128;
  const path = [0];
  const steps = [];
  let i = 0;
  while (!('leaf' in nodes[i])) {
    const n = nodes[i];
    const left = x[n.feature] <= BigInt(n.threshold);
    const r = treeBlinding(secretHex, 't', i);
    const d = left ? BigInt(n.threshold) - x[n.feature] : x[n.feature] - BigInt(n.threshold) - 1n;
    const rd = left ? r : mn(-r);
    // Bit blindings that add up, weighted, to the step's blinding.
    const s = [];
    let acc = 0n;
    for (let j = 0; j < bits - 1; j++) { s.push(det(`s|${i}|${j}`)); acc = mn(acc + (1n << BigInt(j)) * s[j]); }
    s.push(mn((rd - acc) * pow(1n << BigInt(bits - 1), N - 2n, N)));
    const bitsOut = [];
    for (let j = 0; j < bits; j++) {
      const b = (d >> BigInt(j)) & 1n;
      const Bj = add(b ? mulFixed(1n, tg) : INF, mulFixed(s[j], th));
      const w = det(`w|${i}|${j}`);
      const cf = det128(`c|${i}|${j}`), zf = det(`z|${i}|${j}`);
      // The real branch commits w*H; the other is simulated: a = z*H - c*P.
      const P0 = Bj, P1 = add(Bj, neg(mulFixed(1n, tg)));
      const real = mulFixed(w, th);
      const sim = add(mulFixed(zf, th), neg(mul(cf, b ? P0 : P1)));
      bitsOut.push({ j, b, s: s[j], w, cf, zf, B: encodePoint(Bj), a0: encodePoint(b ? sim : real), a1: encodePoint(b ? real : sim) });
    }
    steps.push({ node: i, bitsOut });
    i = left ? n.left : n.right;
    path.push(i);
  }
  const output = BigInt(nodes[i].leaf);
  const kLeaf = det('leaf');
  const T = encodePoint(mulFixed(kLeaf, th));
  const pts = steps.flatMap((st) => st.bitsOut.flatMap((o) => [o.B, o.a0, o.a1]));
  const e = treeChallenge(digest, input, path, output, pts, T);
  const proofSteps = steps.map((st) => ({ node: st.node, bits: st.bitsOut.map((o) => {
    // c_real = e - c_fake mod 2^128; z_real = w + c_real * s.
    const creal = ((e - o.cf) % C128 + C128) % C128;
    const zreal = mn(o.w + creal * o.s);
    const [c0, z0, z1] = o.b ? [o.cf, o.zf, zreal] : [creal, zreal, o.zf];
    return { b: o.B, a0: o.a0, a1: o.a1, c0: c0.toString(16).padStart(32, '0'), z0: hex32(z0), z1: hex32(z1) };
  }) }));
  const z = mn(kLeaf + e * treeBlinding(secretHex, 'l', i));
  const micros = Number(process.hrtime.bigint() - t0) / 1000;
  return { proof: { format: TREE_PROOF_FORMAT, model_digest: digest, input: { ...input }, path, output: Number(output),
    steps: proofSteps, leaf: { t: T, z: hex32(z) } }, micros };
}

/** Check a tree proof against a tree commitment. Lines of { ok } or { failed }. */
export function verifyTree(commitment, proof) {
  const fail = (m) => [{ failed: `zk-tree: ${m}` }];
  try {
    if (commitment?.format !== TREE_MODEL_FORMAT) return fail(`the commitment is not ${TREE_MODEL_FORMAT}`);
    if (proof?.format !== TREE_PROOF_FORMAT) return fail(`the proof is not ${TREE_PROOF_FORMAT}`);
    const { features, nodes, bits } = checkTreeShape(commitment, false);
    const digest = modelDigest(commitment);
    if (proof.model_digest !== digest) return fail('the proof is for another model');
    const xs = checkInput(features, proof.input);
    const x = Object.fromEntries(features.map((f, i) => [f, xs[i]]));
    const output = integer(proof.output, 'the output');
    const path = proof.path;
    if (!Array.isArray(path) || path[0] !== 0 || !Array.isArray(proof.steps) || proof.steps.length !== path.length - 1) return fail('the path does not start at the root or does not match the steps');
    const { G: tg, H: th } = fixed();
    const Gp = mulFixed(1n, tg);
    const pts = [];
    const checks = [];
    for (let s = 0; s < proof.steps.length; s++) {
      const n = nodes[path[s]];
      const step = proof.steps[s];
      if (!n || 'leaf' in n || step.node !== path[s]) return fail(`step ${s} is not at an inner node of the path`);
      const left = path[s + 1] === n.left;
      if (!left && path[s + 1] !== n.right) return fail(`node ${path[s]} has no child ${path[s + 1]}`);
      const Ct = decodePoint(n.threshold);
      const xg = mulFixed(mn(x[n.feature]), tg);
      const Cd = left ? add(Ct, neg(xg)) : add(add(xg, neg(Gp)), neg(Ct));
      if (!Array.isArray(step.bits) || step.bits.length !== bits) return fail(`step ${s} does not have ${bits} bits`);
      let sum = INF;
      step.bits.forEach((o, j) => {
        const B = decodePoint(o.b);
        sum = add(sum, mul(1n << BigInt(j), B));
        pts.push(o.b, o.a0, o.a1);
        if (!/^[0-9a-f]{32}$/.test(o.c0 || '') || !/^[0-9a-f]{64}$/.test(o.z0 || '') || !/^[0-9a-f]{64}$/.test(o.z1 || '')) throw new Error(`step ${s} bit ${j} is malformed`);
        checks.push({ B, a0: decodePoint(o.a0), a1: decodePoint(o.a1), c0: BigInt('0x' + o.c0), z0: BigInt('0x' + o.z0), z1: BigInt('0x' + o.z1) });
      });
      if (!equal(sum, Cd)) return fail(`step ${s}: the bits do not add up to the committed difference`);
    }
    const last = nodes[path[path.length - 1]];
    if (!last || !('leaf' in last)) return fail('the path does not end at a leaf');
    if (!/^[0-9a-f]{64}$/.test(proof.leaf?.z || '')) return fail('the leaf proof is malformed');
    const e = treeChallenge(digest, proof.input, path, output, pts, proof.leaf.t);
    for (const c of checks) {
      const c1 = ((e - c.c0) % C128 + C128) % C128;
      if (!equal(mulFixed(c.z0, th), add(c.a0, mul(c.c0, c.B)))) return fail('a comparison does not hold');
      if (!equal(mulFixed(c.z1, th), add(c.a1, mul(c1, add(c.B, neg(Gp)))))) return fail('a comparison does not hold');
    }
    const T = decodePoint(proof.leaf.t);
    const right = add(T, mul(e, add(decodePoint(last.leaf), neg(mulFixed(mn(output), tg)))));
    if (!equal(mulFixed(BigInt('0x' + proof.leaf.z), th), right)) return fail('the leaf does not hold this output');
    return [{ ok: `zk-tree: the committed tree, on this input, takes path ${path.join(' > ')} to output ${proof.output}; no threshold or other leaf is shown` }];
  } catch (err) {
    return fail(err.message);
  }
}

/* -------------------------------------------------- forests and boosted ensembles */

/*
 * docs/zk-forest.md. A forest (or a boosted ensemble) of decision trees whose output is a base score plus the leaf
 * value each tree reaches. Shapes are public; thresholds, leaf values and the base are committed. A proof shows each
 * tree's path, proves every comparison as the single-tree proof does, and proves the output equals the base plus the
 * sum of the leaves reached, without showing any one leaf value.
 *
 *   commitment { "format": "riskrouter-zk-forest-model|1", "features": [...], "bits": k, "base": C,
 *                "trees": [ { "nodes": [ ... as in a tree commitment ... ] }, ... ] }
 *   r          HMAC-SHA256(secret, UTF-8("riskrouter-zk-forest|1|r|" || kind || "|" || tree || "|" || node)) mod n,
 *              kind "t" (threshold), "l" (leaf) or "b" (the base, tree 0, node 0)
 *   sum        T = k*H, z = k + e*R, R = r_base + sum of r_leaf reached; valid when
 *              z*H = T + e*(C_base + sum of C_leaf reached - output*G)
 *   e          the first 16 bytes of SHA-256(UTF-8("riskrouter-zk-forest-proof|1|" || model_digest || "|" || RFC 8785 of
 *              the input || "|" || each tree's path joined by ",", trees joined by ";" || "|" || output || "|" || every B,
 *              a0, a1 in order, joined by "," || "|" || T))
 */
export const FOREST_MODEL_FORMAT = 'riskrouter-zk-forest-model|1';
export const FOREST_PROOF_FORMAT = 'riskrouter-zk-forest-proof|1';
export const FOREST_SYSTEM = 'riskrouter-zk-forest|1';

function forestBlinding(secretHex, kind, tree, node) {
  if (!/^(?:[0-9a-f]{2}){16,64}$/.test(secretHex || '')) throw new Error('the secret is 16 to 64 bytes written as lowercase hex');
  return mn(BigInt('0x' + crypto.createHmac('sha256', Buffer.from(secretHex, 'hex')).update(`${FOREST_SYSTEM}|r|${kind}|${tree}|${node}`, 'utf8').digest('hex')));
}
function checkForest(forest, needValues) {
  if (!Array.isArray(forest?.trees) || !forest.trees.length || forest.trees.length > 1000) throw new Error('trees lists 1 to 1000 trees');
  for (const t of forest.trees) checkTreeShape({ features: forest.features, bits: forest.bits, nodes: t?.nodes }, needValues);
  if (needValues) integer(forest.base ?? 0, 'the base');
  return { features: forest.features, bits: forest.bits, trees: forest.trees };
}

/** The public commitment to a forest. */
export function commitForest(forest, secretHex) {
  const { features, bits, trees } = checkForest(forest, true);
  const { G: tg, H: th } = fixed();
  const c = (v, r) => encodePoint(add(mulFixed(mn(BigInt(v)), tg), mulFixed(r, th)));
  return { format: FOREST_MODEL_FORMAT, features: [...features], bits, base: c(forest.base ?? 0, forestBlinding(secretHex, 'b', 0, 0)),
    trees: trees.map((t, ti) => ({ nodes: t.nodes.map((n, i) => ('leaf' in n ? { leaf: c(n.leaf, forestBlinding(secretHex, 'l', ti, i)) }
      : { feature: n.feature, threshold: c(n.threshold, forestBlinding(secretHex, 't', ti, i)), left: n.left, right: n.right })) })) };
}

function forestChallenge(digest, input, paths, output, pts, tHex) {
  const h = sha(`${FOREST_PROOF_FORMAT}|${digest}|${canonicalRecord(input)}|${paths.map((p) => p.join(',')).join(';')}|${output}|${pts.join(',')}|${tHex}`);
  return BigInt('0x' + h.subarray(0, 16).toString('hex'));
}

/** Prove one decision of the committed forest. Returns the proof and its time in µs. */
export function proveForest(forest, secretHex, commitment, input) {
  const { features, bits, trees } = checkForest(forest, true);
  const xs = checkInput(features, input);
  const x = Object.fromEntries(features.map((f, i) => [f, xs[i]]));
  const lim = 1n << BigInt(bits - 1);
  for (const f of features) if (x[f] >= lim || x[f] < -lim) throw new Error(`input ${f} is outside ±2^(bits-1)`);
  fixed();
  const t0 = process.hrtime.bigint();
  const digest = modelDigest(commitment);
  const { G: tg, H: th } = fixed();
  const Gp = mulFixed(1n, tg);
  const det = (label) => mn(BigInt('0x' + crypto.createHmac('sha256', Buffer.from(secretHex, 'hex'))
    .update(`${FOREST_SYSTEM}|k|${digest}|${canonicalRecord(input)}|${label}`, 'utf8').digest('hex'))) || 1n;
  const paths = [], allSteps = [];
  let output = BigInt(forest.base ?? 0);
  let R = forestBlinding(secretHex, 'b', 0, 0);
  trees.forEach(({ nodes }, ti) => {
    const path = [0], steps = [];
    let i = 0;
    while (!('leaf' in nodes[i])) {
      const n = nodes[i];
      const left = x[n.feature] <= BigInt(n.threshold);
      const r = forestBlinding(secretHex, 't', ti, i);
      const d = left ? BigInt(n.threshold) - x[n.feature] : x[n.feature] - BigInt(n.threshold) - 1n;
      const rd = left ? r : mn(-r);
      const s = [];
      let acc = 0n;
      for (let j = 0; j < bits - 1; j++) { s.push(det(`s|${ti}|${i}|${j}`)); acc = mn(acc + (1n << BigInt(j)) * s[j]); }
      s.push(mn((rd - acc) * pow(1n << BigInt(bits - 1), N - 2n, N)));
      const bitsOut = [];
      for (let j = 0; j < bits; j++) {
        const b = (d >> BigInt(j)) & 1n;
        const Bj = add(b ? Gp : INF, mulFixed(s[j], th));
        const w = det(`w|${ti}|${i}|${j}`);
        const cf = det(`c|${ti}|${i}|${j}`) % C128, zf = det(`z|${ti}|${i}|${j}`);
        const real = mulFixed(w, th);
        const sim = add(mulFixed(zf, th), neg(mul(cf, b ? Bj : add(Bj, neg(Gp)))));
        bitsOut.push({ b, s: s[j], w, cf, zf, B: encodePoint(Bj), a0: encodePoint(b ? sim : real), a1: encodePoint(b ? real : sim) });
      }
      steps.push({ node: i, bitsOut });
      i = left ? n.left : n.right;
      path.push(i);
    }
    output += BigInt(nodes[i].leaf);
    R = mn(R + forestBlinding(secretHex, 'l', ti, i));
    paths.push(path);
    allSteps.push(steps);
  });
  if (output > SAFE || output < -SAFE) throw new Error('the output is not within ±(2^53 − 1)');
  const k = det('sum');
  const T = encodePoint(mulFixed(k, th));
  const pts = allSteps.flatMap((steps) => steps.flatMap((st) => st.bitsOut.flatMap((o) => [o.B, o.a0, o.a1])));
  const e = forestChallenge(digest, input, paths, output, pts, T);
  const outTrees = allSteps.map((steps, ti) => ({ path: paths[ti], steps: steps.map((st) => ({ node: st.node, bits: st.bitsOut.map((o) => {
    const creal = ((e - o.cf) % C128 + C128) % C128;
    const zreal = mn(o.w + creal * o.s);
    const [c0, z0, z1] = o.b ? [o.cf, o.zf, zreal] : [creal, zreal, o.zf];
    return { b: o.B, a0: o.a0, a1: o.a1, c0: c0.toString(16).padStart(32, '0'), z0: hex32(z0), z1: hex32(z1) };
  }) })) }));
  const z = mn(k + e * R);
  const micros = Number(process.hrtime.bigint() - t0) / 1000;
  return { proof: { format: FOREST_PROOF_FORMAT, model_digest: digest, input: { ...input }, output: Number(output),
    trees: outTrees, sum: { t: T, z: hex32(z) } }, micros };
}

/** Check a forest proof against a forest commitment. Lines of { ok } or { failed }. */
export function verifyForest(commitment, proof) {
  const fail = (m) => [{ failed: `zk-forest: ${m}` }];
  try {
    if (commitment?.format !== FOREST_MODEL_FORMAT) return fail(`the commitment is not ${FOREST_MODEL_FORMAT}`);
    if (proof?.format !== FOREST_PROOF_FORMAT) return fail(`the proof is not ${FOREST_PROOF_FORMAT}`);
    const { features, bits, trees } = checkForest(commitment, false);
    const digest = modelDigest(commitment);
    if (proof.model_digest !== digest) return fail('the proof is for another model');
    const xs = checkInput(features, proof.input);
    const x = Object.fromEntries(features.map((f, i) => [f, xs[i]]));
    const output = integer(proof.output, 'the output');
    if (!Array.isArray(proof.trees) || proof.trees.length !== trees.length) return fail('the proof does not have one path per tree');
    const { G: tg, H: th } = fixed();
    const Gp = mulFixed(1n, tg);
    const pts = [], checks = [], paths = [];
    let sum = decodePoint(commitment.base);
    for (let ti = 0; ti < trees.length; ti++) {
      const nodes = trees[ti].nodes;
      const { path, steps } = proof.trees[ti] || {};
      if (!Array.isArray(path) || path[0] !== 0 || !Array.isArray(steps) || steps.length !== path.length - 1) return fail(`tree ${ti}: the path does not start at the root or does not match the steps`);
      for (let s = 0; s < steps.length; s++) {
        const n = nodes[path[s]];
        if (!n || 'leaf' in n || steps[s].node !== path[s]) return fail(`tree ${ti} step ${s} is not at an inner node of the path`);
        const left = path[s + 1] === n.left;
        if (!left && path[s + 1] !== n.right) return fail(`tree ${ti}: node ${path[s]} has no child ${path[s + 1]}`);
        const Ct = decodePoint(n.threshold);
        const xg = mulFixed(mn(x[n.feature]), tg);
        const Cd = left ? add(Ct, neg(xg)) : add(add(xg, neg(Gp)), neg(Ct));
        if (!Array.isArray(steps[s].bits) || steps[s].bits.length !== bits) return fail(`tree ${ti} step ${s} does not have ${bits} bits`);
        let acc = INF;
        steps[s].bits.forEach((o, j) => {
          const B = decodePoint(o.b);
          acc = add(acc, mul(1n << BigInt(j), B));
          pts.push(o.b, o.a0, o.a1);
          if (!/^[0-9a-f]{32}$/.test(o.c0 || '') || !/^[0-9a-f]{64}$/.test(o.z0 || '') || !/^[0-9a-f]{64}$/.test(o.z1 || '')) throw new Error(`tree ${ti} step ${s} bit ${j} is malformed`);
          checks.push({ B, a0: decodePoint(o.a0), a1: decodePoint(o.a1), c0: BigInt('0x' + o.c0), z0: BigInt('0x' + o.z0), z1: BigInt('0x' + o.z1) });
        });
        if (!equal(acc, Cd)) return fail(`tree ${ti} step ${s}: the bits do not add up to the committed difference`);
      }
      const last = nodes[path[path.length - 1]];
      if (!last || !('leaf' in last)) return fail(`tree ${ti}: the path does not end at a leaf`);
      sum = add(sum, decodePoint(last.leaf));
      paths.push(path);
    }
    if (!/^[0-9a-f]{64}$/.test(proof.sum?.z || '')) return fail('the sum proof is malformed');
    const e = forestChallenge(digest, proof.input, paths, output, pts, proof.sum.t);
    for (const c of checks) {
      const c1 = ((e - c.c0) % C128 + C128) % C128;
      if (!equal(mulFixed(c.z0, th), add(c.a0, mul(c.c0, c.B)))) return fail('a comparison does not hold');
      if (!equal(mulFixed(c.z1, th), add(c.a1, mul(c1, add(c.B, neg(Gp)))))) return fail('a comparison does not hold');
    }
    const right = add(decodePoint(proof.sum.t), mul(e, add(sum, neg(mulFixed(mn(output), tg)))));
    if (!equal(mulFixed(BigInt('0x' + proof.sum.z), th), right)) return fail('the leaves reached and the base do not add up to this output');
    return [{ ok: `zk-forest: the committed forest of ${trees.length} trees gives output ${proof.output} for this input; no threshold, leaf value or base is shown` }];
  } catch (err) {
    return fail(err.message);
  }
}

/* ------------------------------------------------------ regime predicates */

/*
 * docs/zk-regime.md. A number (or a yes/no, as 1 or 0) committed in a sealed record, and a proof that it meets a rule
 * (at most a cap, at least a floor, or equal to a value) without showing it. The commitment sits in the record as an
 * ordinary field, so the record's seal fixes it; for an audit the firm discloses that one field (selective disclosure)
 * and gives the proof, bound to the record's digest so it cannot be reused for another record.
 *
 *   value commitment  C = v*G + r*H, r = HMAC-SHA256(secret, UTF-8("riskrouter-zk-predicate|1|r|" || label)) mod n
 *   predicate proof   { "format": "riskrouter-zk-predicate|1", "commitment": C, "op": "le" | "ge" | "eq", "bound", "bits",
 *                       "context": <64-hex record digest>, and "bits_proof": [...] (le, ge) or "eq_proof": { t, z } (eq) }
 *                     le: d = bound - v >= 0, C_d = bound*G - C (blinding -r); ge: d = v - bound >= 0, C_d = C - bound*G
 *                     (blinding r); d in [0, 2^bits) by bit commitments and CDS OR-proofs, as in docs/zk-tree.md
 *                     eq: Schnorr proof of r in C - bound*G = r*H
 *   e                 the first 16 bytes of SHA-256(UTF-8("riskrouter-zk-predicate|1|" || C || "|" || op || "|" || bound ||
 *                     "|" || bits || "|" || context || "|" || every B, a0, a1 in order, joined by "," || "|" || t or ""))
 */
export const PREDICATE_FORMAT = 'riskrouter-zk-predicate|1';
export const REGIME_BATCH_FORMAT = 'riskrouter-zk-regime-batch|1';
const PREDICATE_OPS = ['le', 'ge', 'eq'];

function predicateBlinding(secretHex, label) {
  if (!/^(?:[0-9a-f]{2}){16,64}$/.test(secretHex || '')) throw new Error('the secret is 16 to 64 bytes written as lowercase hex');
  if (typeof label !== 'string' || !label || label.length > 200) throw new Error('the label names the record and field, at most 200 characters');
  return mn(BigInt('0x' + crypto.createHmac('sha256', Buffer.from(secretHex, 'hex')).update(`${PREDICATE_FORMAT}|r|${label}`, 'utf8').digest('hex')));
}

/** The commitment to put in a record, as a field: a whole number (a yes/no as 1 or 0). */
export function commitValue(value, secretHex, label) {
  const { G: tg, H: th } = fixed();
  return encodePoint(add(mulFixed(mn(integer(value, 'the value')), tg), mulFixed(predicateBlinding(secretHex, label), th)));
}

function predicateChallenge(c, op, bound, bits, context, pts, t) {
  const h = sha(`${PREDICATE_FORMAT}|${c}|${op}|${bound}|${bits}|${context}|${pts.join(',')}|${t || ''}`);
  return BigInt('0x' + h.subarray(0, 16).toString('hex'));
}

/** Prove that the committed value meets the rule. context is the digest of the sealed record the commitment sits in. */
export function provePredicate({ value, secretHex, label, op, bound, bits = 32, context }) {
  if (!PREDICATE_OPS.includes(op)) throw new Error('op is le, ge or eq');
  if (!Number.isInteger(bits) || bits < 1 || bits > 52) throw new Error('bits is a whole number from 1 to 52');
  if (!/^[0-9a-f]{64}$/.test(context || '')) throw new Error('context is the 64-hex digest of the sealed record');
  const v = integer(value, 'the value'), b = integer(bound, 'the bound');
  const r = predicateBlinding(secretHex, label);
  const commitment = commitValue(value, secretHex, label);
  const { G: tg, H: th } = fixed();
  const Gp = mulFixed(1n, tg);
  const det = (l) => mn(BigInt('0x' + crypto.createHmac('sha256', Buffer.from(secretHex, 'hex'))
    .update(`${PREDICATE_FORMAT}|k|${label}|${op}|${bound}|${context}|${l}`, 'utf8').digest('hex'))) || 1n;
  const t0 = process.hrtime.bigint();
  const base = { format: PREDICATE_FORMAT, commitment, op, bound: Number(b), bits, context };
  if (op === 'eq') {
    if (v !== b) throw new Error('the value does not meet the rule: nothing to prove');
    const k = det('eq');
    const t = encodePoint(mulFixed(k, th));
    const e = predicateChallenge(commitment, op, b, bits, context, [], t);
    return { proof: { ...base, eq_proof: { t, z: hex32(mn(k + e * r)) } }, micros: Number(process.hrtime.bigint() - t0) / 1000 };
  }
  const d = op === 'le' ? b - v : v - b;
  if (d < 0n || d >= (1n << BigInt(bits))) throw new Error('the value does not meet the rule within the bits given: nothing to prove');
  const rd = op === 'le' ? mn(-r) : r;
  const s = [];
  let acc = 0n;
  for (let j = 0; j < bits - 1; j++) { s.push(det(`s|${j}`)); acc = mn(acc + (1n << BigInt(j)) * s[j]); }
  s.push(mn((rd - acc) * pow(1n << BigInt(bits - 1), N - 2n, N)));
  const out = [];
  for (let j = 0; j < bits; j++) {
    const bit = (d >> BigInt(j)) & 1n;
    const Bj = add(bit ? Gp : INF, mulFixed(s[j], th));
    const w = det(`w|${j}`), cf = det(`c|${j}`) % C128, zf = det(`z|${j}`);
    const real = mulFixed(w, th);
    const sim = add(mulFixed(zf, th), neg(mul(cf, bit ? Bj : add(Bj, neg(Gp)))));
    out.push({ bit, s: s[j], w, cf, zf, B: encodePoint(Bj), a0: encodePoint(bit ? sim : real), a1: encodePoint(bit ? real : sim) });
  }
  const e = predicateChallenge(commitment, op, b, bits, context, out.flatMap((o) => [o.B, o.a0, o.a1]), '');
  const bitsProof = out.map((o) => {
    const creal = ((e - o.cf) % C128 + C128) % C128;
    const zreal = mn(o.w + creal * o.s);
    const [c0, z0, z1] = o.bit ? [o.cf, o.zf, zreal] : [creal, zreal, o.zf];
    return { b: o.B, a0: o.a0, a1: o.a1, c0: c0.toString(16).padStart(32, '0'), z0: hex32(z0), z1: hex32(z1) };
  });
  return { proof: { ...base, bits_proof: bitsProof }, micros: Number(process.hrtime.bigint() - t0) / 1000 };
}

/** Check a predicate proof. Lines of { ok } or { failed }. */
export function verifyPredicate(proof) {
  const fail = (m) => [{ failed: `zk-predicate: ${m}` }];
  try {
    if (proof?.format !== PREDICATE_FORMAT) return fail(`not a ${PREDICATE_FORMAT} proof`);
    const { commitment, op, bits, context } = proof;
    if (!PREDICATE_OPS.includes(op)) return fail('op is le, ge or eq');
    if (!Number.isInteger(bits) || bits < 1 || bits > 52) return fail('bits is a whole number from 1 to 52');
    if (!/^[0-9a-f]{64}$/.test(context || '')) return fail('context is not a record digest');
    const b = integer(proof.bound, 'the bound');
    const C = decodePoint(commitment);
    const { G: tg, H: th } = fixed();
    const Gp = mulFixed(1n, tg);
    const bG = mulFixed(mn(b), tg);
    const word = { le: 'at most', ge: 'at least', eq: 'equal to' }[op];
    if (op === 'eq') {
      const t = proof.eq_proof?.t, z = proof.eq_proof?.z;
      if (!/^[0-9a-f]{64}$/.test(z || '')) return fail('the equality proof is malformed');
      const e = predicateChallenge(commitment, op, b, bits, context, [], t);
      return equal(mulFixed(BigInt('0x' + z), th), add(decodePoint(t), mul(e, add(C, neg(bG)))))
        ? [{ ok: `zk-predicate: the committed value is ${word} ${proof.bound}; the value itself is not shown` }]
        : fail('the proof does not hold');
    }
    const Cd = op === 'le' ? add(bG, neg(C)) : add(C, neg(bG));
    if (!Array.isArray(proof.bits_proof) || proof.bits_proof.length !== bits) return fail(`the range proof does not have ${bits} bits`);
    let acc = INF;
    const pts = [], checks = [];
    proof.bits_proof.forEach((o, j) => {
      const B = decodePoint(o.b);
      acc = add(acc, mul(1n << BigInt(j), B));
      pts.push(o.b, o.a0, o.a1);
      if (!/^[0-9a-f]{32}$/.test(o.c0 || '') || !/^[0-9a-f]{64}$/.test(o.z0 || '') || !/^[0-9a-f]{64}$/.test(o.z1 || '')) throw new Error(`bit ${j} is malformed`);
      checks.push({ B, a0: decodePoint(o.a0), a1: decodePoint(o.a1), c0: BigInt('0x' + o.c0), z0: BigInt('0x' + o.z0), z1: BigInt('0x' + o.z1) });
    });
    if (!equal(acc, Cd)) return fail('the bits do not add up to the committed difference');
    const e = predicateChallenge(commitment, op, b, bits, context, pts, '');
    for (const c of checks) {
      const c1 = ((e - c.c0) % C128 + C128) % C128;
      if (!equal(mulFixed(c.z0, th), add(c.a0, mul(c.c0, c.B)))) return fail('the proof does not hold');
      if (!equal(mulFixed(c.z1, th), add(c.a1, mul(c1, add(c.B, neg(Gp)))))) return fail('the proof does not hold');
    }
    return [{ ok: `zk-predicate: the committed value is ${word} ${proof.bound}; the value itself is not shown` }];
  } catch (err) {
    return fail(err.message);
  }
}

/**
 * Check a regime batch: { format, rule: { field, op, bound, bits }, items: [ { disclosure, proof } ] }, where each
 * disclosure is a riskrouter-disclosure-bundle|1 showing only `field` (the commitment) of a sealed record, and each
 * proof is a predicate proof over that commitment, bound to that record's digest. With `keys`, each disclosure's log
 * proof is checked too. Returns { lines, passed, total }.
 */
export async function verifyRegimeBatch(batch, keys = null) {
  const lines = [];
  if (batch?.format !== REGIME_BATCH_FORMAT) return { lines: [{ failed: `not a ${REGIME_BATCH_FORMAT} batch` }], passed: 0, total: 0 };
  const { field, op, bound, bits } = batch.rule || {};
  const items = Array.isArray(batch.items) ? batch.items : [];
  const { checkDisclosure, recordDigest } = await import('./records.mjs');
  const { checkArtefact } = keys ? await import('./conformance.mjs') : {};
  let passed = 0;
  const seen = new Set();
  for (let i = 0; i < items.length; i++) {
    const { disclosure, proof } = items[i] || {};
    const problems = [];
    const dl = keys ? await checkArtefact(disclosure, keys) : checkDisclosure(disclosure);
    for (const l of dl) if (l.failed) problems.push(l.failed);
    const shown = disclosure?.disclosed?.[field]?.value;
    const digest = (() => { try { return recordDigest(disclosure.salt_hex, disclosure.record); } catch { return null; } })();
    if (proof?.commitment !== shown) problems.push(`the proof is not over the record's ${field}`);
    if (proof?.context !== digest) problems.push('the proof is bound to another record');
    if (proof?.op !== op || proof?.bound !== bound || proof?.bits !== bits) problems.push('the proof checks another rule');
    if (digest && seen.has(digest)) problems.push('the same record appears twice');
    if (digest) seen.add(digest);
    for (const l of verifyPredicate(proof)) if (l.failed) problems.push(l.failed);
    if (problems.length) lines.push({ failed: `item ${i + 1}: ${problems.join('; ')}` });
    else passed++;
  }
  const word = { le: 'at most', ge: 'at least', eq: 'equal to' }[op] || op;
  lines.push(passed === items.length && items.length
    ? { ok: `zk-regime: ${passed} of ${items.length} sealed records have ${field} ${word} ${bound}; no value is shown` }
    : { failed: `zk-regime: ${passed} of ${items.length} records shown meet the rule` });
  lines.push({ skipped: 'that these are all the records of the period: check a completeness statement for their chain (docs/completeness.md)' });
  if (!keys) lines.push({ skipped: 'each record\'s place in the log: pass the log\'s key to check it' });
  return { lines, passed, total: items.length };
}

/* --------------------------------------------------------- mass balance */

/*
 * Mass balance across parties (docs/mass-balance.md), 1 December 2026. Quantities are value commitments as above,
 * C = q*G + r*H (commitValue). Frozen:
 *   balance proof  { "format": "riskrouter-zk-mass-balance|1", "quantity", "context", "inputs": [C], "outputs": [C],
 *                    "losses": [C], "t", "z" }: D = sum(inputs) - sum(outputs) - sum(losses) = x*H, a Schnorr proof of x;
 *                    e = first 16 bytes of SHA-256(UTF-8("riskrouter-zk-mass-balance|1|" || quantity || "|" || context ||
 *                    "|" || inputs joined by "," || "|" || outputs || "|" || losses || "|" || t)); z*H = t + e*D
 *   share proof    { "format": "riskrouter-zk-share|1", "part": C, "whole": C, "min_bp", "bits", "context", "bits_proof" }:
 *                    d = 10000*part - min_bp*whole >= 0, C_d = 10000*C_part - min_bp*C_whole, d in [0, 2^bits) by bit
 *                    commitments and CDS OR-proofs as for predicates; e = first 16 bytes of SHA-256(UTF-8("riskrouter-zk-share|1|"
 *                    || part || "|" || whole || "|" || min_bp || "|" || bits || "|" || context || "|" || every B, a0, a1 joined by ","))
 * With range proofs that every output and loss is at least 0, a balance shows the quantities in equal those out, as
 * committed; no quantity is shown.
 */
export const BALANCE_FORMAT = 'riskrouter-zk-mass-balance|1';
export const SHARE_FORMAT = 'riskrouter-zk-share|1';
const randScalar = () => mn(BigInt('0x' + crypto.randomBytes(32).toString('hex'))) || 1n;

/** The blinding of a committed value, to hand to whoever must use the commitment next (with the goods). */
export const openingFor = (secretHex, label) => hex32(predicateBlinding(secretHex, label));

function balanceChallenge(quantity, context, ins, outs, losses, t) {
  return BigInt('0x' + sha(`${BALANCE_FORMAT}|${quantity}|${context}|${ins.join(',')}|${outs.join(',')}|${losses.join(',')}|${t}`).subarray(0, 16).toString('hex'));
}
const sumPoints = (list) => list.reduce((acc, h) => add(acc, decodePoint(h)), INF);

/** Prove a balance. Each side is [{ commitment, blinding_hex }]; the blindings are the prover's own or handed over. */
export function proveBalance({ quantity, context, inputs, outputs, losses = [], nonceHex = null }) {
  if (!RECORD_KEY.test(quantity || '')) throw new Error('quantity is a field name');
  if (typeof context !== 'string' || !context) throw new Error('context names the step');
  const r = (list) => list.reduce((a, x) => mn(a + BigInt('0x' + x.blinding_hex)), 0n);
  const x = mn(r(inputs) - r(outputs) - r(losses));
  const { H: th } = fixed();
  const k = nonceHex ? mn(BigInt('0x' + nonceHex)) : randScalar();
  const t = encodePoint(mulFixed(k, th));
  const c = (l) => l.map((v) => v.commitment);
  const e = balanceChallenge(quantity, context, c(inputs), c(outputs), c(losses), t);
  return { format: BALANCE_FORMAT, quantity, context, inputs: c(inputs), outputs: c(outputs), losses: c(losses), t, z: hex32(mn(k + e * x)) };
}
export function verifyBalance(proof) {
  const fail = (m) => [{ failed: `mass balance: ${m}` }];
  try {
    if (proof?.format !== BALANCE_FORMAT) return fail(`not a ${BALANCE_FORMAT} proof`);
    const { quantity, context, inputs, outputs, losses, t, z } = proof;
    if (![inputs, outputs, losses].every(Array.isArray) || !inputs.length || !outputs.length || !/^[0-9a-f]{64}$/.test(z || '')) return fail('the proof is malformed');
    const D = add(add(sumPoints(inputs), neg(sumPoints(outputs))), neg(sumPoints(losses)));
    const e = balanceChallenge(quantity, context, inputs, outputs, losses, t);
    const { H: th } = fixed();
    return equal(mulFixed(BigInt('0x' + z), th), add(decodePoint(t), mul(e, D)))
      ? [{ ok: `mass balance: ${quantity}: what came in equals what went out and was lost, as committed (${inputs.length} in, ${outputs.length} out, ${losses.length} lost); no quantity shown` }]
      : fail(`${quantity}: the committed quantities do not balance`);
  } catch (err) { return fail(err.message); }
}

function shareChallenge(part, whole, minBp, bits, context, pts) {
  return BigInt('0x' + sha(`${SHARE_FORMAT}|${part}|${whole}|${minBp}|${bits}|${context}|${pts.join(',')}`).subarray(0, 16).toString('hex'));
}
/** Prove part/whole >= min_bp/10000 for two committed values you hold the openings of. */
export function proveShare({ part, whole, minBp, bits = 48, context }) {
  if (!Number.isSafeInteger(minBp) || minBp < 0 || minBp > 10000) throw new Error('minBp is a whole number from 0 to 10000');
  const vp = integer(part.value, 'the part'), vw = integer(whole.value, 'the whole');
  const d = 10000n * vp - BigInt(minBp) * vw;
  if (d < 0n || d >= (1n << BigInt(bits))) throw new Error('the share is below the bound, or out of range: nothing to prove');
  const rd = mn(10000n * BigInt('0x' + part.blinding_hex) - BigInt(minBp) * BigInt('0x' + whole.blinding_hex));
  const { G: tg, H: th } = fixed();
  const Gp = mulFixed(1n, tg);
  const s = [];
  let acc = 0n;
  for (let j = 0; j < bits - 1; j++) { s.push(randScalar()); acc = mn(acc + (1n << BigInt(j)) * s[j]); }
  s.push(mn((rd - acc) * pow(1n << BigInt(bits - 1), N - 2n, N)));
  const out = [];
  for (let j = 0; j < bits; j++) {
    const bit = (d >> BigInt(j)) & 1n;
    const Bj = add(bit ? Gp : INF, mulFixed(s[j], th));
    const w = randScalar(), cf = randScalar() % C128, zf = randScalar();
    const real = mulFixed(w, th);
    const sim = add(mulFixed(zf, th), neg(mul(cf, bit ? Bj : add(Bj, neg(Gp)))));
    out.push({ bit, s: s[j], w, cf, zf, B: encodePoint(Bj), a0: encodePoint(bit ? sim : real), a1: encodePoint(bit ? real : sim) });
  }
  const e = shareChallenge(part.commitment, whole.commitment, minBp, bits, context, out.flatMap((o) => [o.B, o.a0, o.a1]));
  const bitsProof = out.map((o) => {
    const creal = ((e - o.cf) % C128 + C128) % C128;
    const zreal = mn(o.w + creal * o.s);
    const [c0, z0, z1] = o.bit ? [o.cf, o.zf, zreal] : [creal, zreal, o.zf];
    return { b: o.B, a0: o.a0, a1: o.a1, c0: c0.toString(16).padStart(32, '0'), z0: hex32(z0), z1: hex32(z1) };
  });
  return { format: SHARE_FORMAT, part: part.commitment, whole: whole.commitment, min_bp: minBp, bits, context, bits_proof: bitsProof };
}
export function verifyShare(proof) {
  const fail = (m) => [{ failed: `share: ${m}` }];
  try {
    if (proof?.format !== SHARE_FORMAT) return fail(`not a ${SHARE_FORMAT} proof`);
    const { part, whole, min_bp: minBp, bits, context } = proof;
    if (!Number.isSafeInteger(minBp) || minBp < 0 || minBp > 10000 || !Number.isInteger(bits) || bits < 1 || bits > 52) return fail('min_bp or bits is out of range');
    if (!Array.isArray(proof.bits_proof) || proof.bits_proof.length !== bits) return fail(`the range proof does not have ${bits} bits`);
    const { G: tg, H: th } = fixed();
    const Gp = mulFixed(1n, tg);
    const Cd = add(mul(10000n, decodePoint(part)), neg(mul(BigInt(minBp), decodePoint(whole))));
    let acc = INF;
    const pts = [], checks = [];
    proof.bits_proof.forEach((o, j) => {
      const B = decodePoint(o.b);
      acc = add(acc, mul(1n << BigInt(j), B));
      pts.push(o.b, o.a0, o.a1);
      if (!/^[0-9a-f]{32}$/.test(o.c0 || '') || !/^[0-9a-f]{64}$/.test(o.z0 || '') || !/^[0-9a-f]{64}$/.test(o.z1 || '')) throw new Error(`bit ${j} is malformed`);
      checks.push({ B, a0: decodePoint(o.a0), a1: decodePoint(o.a1), c0: BigInt('0x' + o.c0), z0: BigInt('0x' + o.z0), z1: BigInt('0x' + o.z1) });
    });
    if (!equal(acc, Cd)) return fail('the bits do not add up to the committed difference');
    const e = shareChallenge(part, whole, minBp, bits, context, pts);
    for (const c of checks) {
      const c1 = ((e - c.c0) % C128 + C128) % C128;
      if (!equal(mulFixed(c.z0, th), add(c.a0, mul(c.c0, c.B)))) return fail('the proof does not hold');
      if (!equal(mulFixed(c.z1, th), add(c.a1, mul(c1, add(c.B, neg(Gp)))))) return fail('the proof does not hold');
    }
    return [{ ok: `share: the committed part is at least ${(minBp / 100).toFixed(2)}% of the committed whole; neither is shown` }];
  } catch (err) { return fail(err.message); }
}

/* -------------------------------------------------------------------- cli */

function opt(args, name) {
  const i = args.indexOf(name);
  return i === -1 ? { value: undefined, rest: args } : { value: args[i + 1], rest: [...args.slice(0, i), ...args.slice(i + 2)] };
}

function main() {
  const [mode, ...argv] = process.argv.slice(2);
  const s = opt(argv, '--secret'); const inp = opt(s.rest, '--input');
  const read = (f) => JSON.parse(fs.readFileSync(f, 'utf8'));
  const out = (d) => process.stdout.write(JSON.stringify(d, null, 2) + '\n');
  try {
    if (mode === 'commit' && inp.rest[0] && s.value) {
      const m = read(inp.rest[0]);
      out(Array.isArray(m.trees) ? commitForest(m, s.value) : Array.isArray(m.nodes) ? commitTree(m, s.value) : commitModel(m, s.value));
      console.error('Publish or seal this commitment once. Keep the model and the secret; never share the secret.');
    } else if (mode === 'prove' && inp.rest[0] && s.value && inp.value) {
      const model = read(inp.rest[0]);
      const tree = Array.isArray(model.nodes);
      const { proof, micros } = Array.isArray(model.trees) ? proveForest(model, s.value, commitForest(model, s.value), read(inp.value))
        : tree ? proveTree(model, s.value, commitTree(model, s.value), read(inp.value))
        : prove(model, s.value, commitModel(model, s.value), read(inp.value));
      console.error(`proved in ${micros.toFixed(0)} µs`);
      out(proof);
    } else if (mode === 'verify' && inp.rest.length === 2) {
      const proof = read(inp.rest[1]);
      const lines = (proof.format === FOREST_PROOF_FORMAT ? verifyForest : proof.format === TREE_PROOF_FORMAT ? verifyTree : verify)(read(inp.rest[0]), proof);
      for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : `FAIL  ${l.failed}`);
      process.exit(lines.some((l) => l.failed) ? 1 : 0);
    } else {
      console.error('usage: node zk.mjs commit model.json --secret <hex> | prove model.json --secret <hex> --input input.json | verify commitment.json proof.json');
      process.exit(2);
    }
  } catch (e) {
    console.error(`FAIL  ${e.message}`);
    process.exit(1);
  }
}

if (process.argv[1] && process.argv[1].endsWith('zk.mjs')) main();
