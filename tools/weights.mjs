#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * weights: commit to a model's weights tile by tile, and check later, by spot checks, that a server holds exactly them
 * (docs/weight-spot-checks.md).
 *
 * A model's version string says nothing about what a server loaded. The model owner (or the deployer, at certification)
 * cuts each weight file into fixed tiles of 1 MiB, in the frozen order (files sorted by the UTF-8 bytes of their names,
 * then tile by tile), and seals an `ai.weights-commitment` holding the RFC 6962 Merkle root over the tiles. Later, a
 * seed the server cannot choose (a log head signed after the commitment, or the checker's own nonce) selects k tiles;
 * the server answers with those tiles and their Merkle paths; anyone checks them against the sealed root, offline.
 *
 * A swapped, re-quantised or fine-tuned model changes nearly every tile, so a single tile catches it. If a fraction f of
 * the tiles differ, k random tiles miss every one of them with probability (1 − f)^k.
 *
 * Frozen (vector `weights`):
 *   tile leaf      SHA-256(0x00 || UTF-8("riskrouter-weight-tile|1|" + name + "|" + index within the file + "|") || tile bytes)
 *   tree           RFC 6962 (node = SHA-256(0x01 || left || right)), over all tiles in order
 *   selection      SHA-256(UTF-8("riskrouter-weight-check|1|" + seed + "|" + tiles + "|" + counter)), first 8 bytes
 *                  big-endian, rejected at or above 2^64 − (2^64 mod tiles), position = x mod tiles (0-based), distinct
 *   files          riskrouter-weight-spot-check|1
 *
 * It shows the tiles answered are the committed ones. It never shows that the server computed with them (pair it with a
 * confidential-computing attestation of the loaded model, docs/verifiable-inference.md), that tiles not drawn match, or
 * that the committed weights are the ones a certification tested.
 *
 *   node tools/weights.mjs commit <weight files...> [--model-ref REF]           prints the record to seal
 *   node tools/weights.mjs respond --seed HEX --sample K <weight files...>      the server's answer
 *   node tools/weights.mjs check <spot-check.json> --key <log keys>
 */
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

export const TILE_SIZE = 1 << 20;
export const SPOT_FORMAT = 'riskrouter-weight-spot-check|1';
const TWO64 = 1n << 64n;
const sha = (...parts) => { const h = crypto.createHash('sha256'); for (const p of parts) h.update(p); return h.digest(); };
const byName = (a, b) => Buffer.compare(Buffer.from(a.name, 'utf8'), Buffer.from(b.name, 'utf8'));

export const tileLeaf = (name, index, bytes) => sha(Buffer.from([0]), Buffer.from(`riskrouter-weight-tile|1|${name}|${index}|`, 'utf8'), bytes);
const node = (l, r) => sha(Buffer.from([1]), l, r);
function root(leaves) {
  if (leaves.length === 1) return leaves[0];
  let k = 1; while (k * 2 < leaves.length) k *= 2;
  return node(root(leaves.slice(0, k)), root(leaves.slice(k)));
}
function pathOf(index, leaves) {
  if (leaves.length === 1) return [];
  let k = 1; while (k * 2 < leaves.length) k *= 2;
  return index < k ? [...pathOf(index, leaves.slice(0, k)), root(leaves.slice(k))] : [...pathOf(index - k, leaves.slice(k)), root(leaves.slice(0, k))];
}
/** RFC 9162 §2.1.3.2. */
export function verifyPath(index, size, leaf, proof, rootHex) {
  if (index < 0 || index >= size) return false;
  let fn = index, sn = size - 1, r = leaf;
  for (const p of proof.map((h) => Buffer.from(h, 'hex'))) {
    if (sn === 0) return false;
    if (fn % 2 === 1 || fn === sn) { r = node(p, r); if (fn % 2 === 0) while (fn % 2 === 0 && fn !== 0) { fn >>= 1; sn >>= 1; } }
    else r = node(r, p);
    fn >>= 1; sn >>= 1;
  }
  return sn === 0 && r.toString('hex') === rootHex;
}

/** The distinct tile positions a seed selects (0-based). */
export function selectTiles(seed, tiles, sample) {
  if (!/^[0-9a-f]{64}$/.test(seed || '')) throw new Error('the seed is 64 lowercase hex characters');
  const n = BigInt(tiles), limit = TWO64 - (TWO64 % n), want = Math.min(sample, tiles), out = [], seen = new Set();
  for (let c = 0; out.length < want; c++) {
    const x = sha(Buffer.from(`riskrouter-weight-check|1|${seed}|${tiles}|${c}`, 'utf8')).readBigUInt64BE(0);
    if (x >= limit) continue;
    const p = Number(x % n);
    if (!seen.has(p)) { seen.add(p); out.push(p); }
  }
  return out;
}

/** Read weight files into tiles: [{ name, size, tiles }] and the leaf hashes, streaming one tile at a time. */
export function tileFiles(files) {
  const list = files.map((f) => ({ name: path.basename(f), file: f })).sort(byName);
  if (new Set(list.map((f) => f.name)).size !== list.length) throw new Error('two weight files have the same name');
  const leaves = [], meta = [];
  for (const f of list) {
    const fd = fs.openSync(f.file, 'r');
    const size = fs.fstatSync(fd).size;
    const buf = Buffer.alloc(TILE_SIZE);
    let i = 0;
    for (let off = 0; off < size || (size === 0 && i === 0); off += TILE_SIZE, i++) {
      const n = fs.readSync(fd, buf, 0, TILE_SIZE, off);
      leaves.push(tileLeaf(f.name, i, buf.subarray(0, n)));
      if (size === 0) break;
    }
    fs.closeSync(fd);
    meta.push({ name: f.name, size, tiles: i || 1, file: f.file });
  }
  return { meta, leaves };
}

/** The record to seal for a model's weights. */
export function commitmentRecord(files, { modelRef, recordId, now = new Date() } = {}) {
  const { meta, leaves } = tileFiles(files);
  return {
    kind: 'ai.weights-commitment', record_id: recordId || `wc-${modelRef || 'model'}-${crypto.randomUUID().slice(0, 8)}`, model_ref: modelRef || 'model',
    tile_size: TILE_SIZE, tiles: leaves.length, weights_root: root(leaves).toString('hex'),
    files: meta.map(({ name, size, tiles }) => ({ name, size, tiles })), committed_at: new Date(now).toISOString().replace(/\.\d{3}Z$/, 'Z')
  };
}

/** Which file and tile within it a global position is. */
function locate(files, position) {
  let base = 0;
  for (const f of files) { if (position < base + f.tiles) return { name: f.name, index: position - base, size: f.size }; base += f.tiles; }
  return null;
}

/** The server's answer to a seed: the selected tiles with their paths. */
export function respond(files, { seed, sample }) {
  const { meta, leaves } = tileFiles(files);
  return selectTiles(seed, leaves.length, sample).map((p) => {
    const at = locate(meta, p);
    const f = meta.find((m) => m.name === at.name);
    const fd = fs.openSync(f.file, 'r');
    const buf = Buffer.alloc(TILE_SIZE);
    const n = fs.readSync(fd, buf, 0, TILE_SIZE, at.index * TILE_SIZE);
    fs.closeSync(fd);
    return { position: p, name: at.name, index: at.index, data_b64: buf.subarray(0, n).toString('base64'), path: pathOf(p, leaves).map((h) => h.toString('hex')) };
  });
}

/**
 * Check a spot check. checkBundle checks the commitment's receipt against the log; verifyHead(head, signature) checks a
 * seed head's signature (both against the log's keys).
 */
export async function checkSpotCheck(doc, { ring, checkBundle, verifyHead }) {
  const lines = [];
  const fail = (m) => [...lines, { failed: `weights: ${m}` }];
  if (doc?.format !== SPOT_FORMAT) return [{ failed: `not a ${SPOT_FORMAT} file` }];
  const bl = await checkBundle(doc.commitment, ring);
  lines.push(...bl);
  if (bl.some((l) => l.failed)) return lines;
  const r = doc.commitment.record || {};
  if (r.kind !== 'ai.weights-commitment' || r.tile_size !== TILE_SIZE || !Array.isArray(r.files)) return fail('the receipt is not of an ai.weights-commitment with 1 MiB tiles');
  if (r.files.reduce((a, f) => a + f.tiles, 0) !== r.tiles || r.files.some((f) => f.tiles !== Math.max(1, Math.ceil(f.size / TILE_SIZE)))) return fail('the commitment\'s file list does not add up');
  if (doc.seed_head) {
    const h = doc.seed_head;
    if (!(await verifyHead(h.head, h.signature))) return fail('the seed head\'s signature does not verify');
    if (h.head.root_hash !== doc.seed) return fail('the seed is not the root of the seed head');
    if (!(Number(h.head.tree_size) > doc.commitment.proof.entry.leaf_index + 1)) return fail('the seed head is not later than the commitment: the seed could have been known');
    lines.push({ ok: `weights: the seed is the root of the log's head at size ${h.head.tree_size}, signed after the commitment was sealed` });
  } else lines.push({ skipped: 'weights: the seed is the checker\'s own; use a fresh one, or a head signed after the commitment' });
  const want = selectTiles(doc.seed, r.tiles, doc.sample);
  const tiles = Array.isArray(doc.tiles) ? doc.tiles : [];
  if (tiles.length !== want.length || tiles.some((t, i) => t.position !== want[i])) return fail(`the answer is not the ${want.length} tile(s) the seed selects`);
  for (const t of tiles) {
    const at = locate(r.files, t.position);
    if (!at || at.name !== t.name || at.index !== t.index) return fail(`tile ${t.position} is named as another file or place`);
    const bytes = Buffer.from(String(t.data_b64 || ''), 'base64');
    const expect = Math.min(TILE_SIZE, at.size - at.index * TILE_SIZE);
    if (bytes.length !== Math.max(0, expect)) return fail(`tile ${t.position} is ${bytes.length} bytes, not ${expect}`);
    if (!verifyPath(t.position, r.tiles, tileLeaf(t.name, t.index, bytes), t.path || [], r.weights_root)) return fail(`tile ${t.position} (${t.name} #${t.index}) is not the committed one`);
  }
  lines.push({ ok: `weights: ${tiles.length} of ${r.tiles} tile(s) drawn by the seed are exactly the committed ones (${r.model_ref}); a model differing in a fraction f of tiles would pass with probability (1 - f)^${tiles.length}` });
  lines.push({ skipped: 'weights: that the server computed with these weights, or that tiles not drawn match' });
  return lines;
}

// Not awaited at the top level: conformance.mjs imports this module, so the CLI's import of it must wait until
// this module has finished evaluating, or the cycle never settles (Node exits with code 13).
if (process.argv[1] && process.argv[1].endsWith('weights.mjs')) (async () => {
  const [cmd, ...rest] = process.argv.slice(2);
  const opt = (n) => { const i = rest.indexOf(n); return i === -1 ? undefined : rest[i + 1]; };
  const files = rest.filter((a, i) => !a.startsWith('--') && !(i > 0 && rest[i - 1].startsWith('--')));
  try {
    if (cmd === 'commit' && files.length) console.log(JSON.stringify(commitmentRecord(files, { modelRef: opt('--model-ref') }), null, 2));
    else if (cmd === 'respond' && files.length && opt('--seed')) console.log(JSON.stringify(respond(files, { seed: opt('--seed'), sample: Number(opt('--sample') || 8) })));
    else if (cmd === 'check' && files.length && opt('--key')) {
      const { checkArtefact } = await import('./conformance.mjs');
      const { loadKeyring, pickKey } = await import('./keyring.mjs');
      const { headPayload } = await import('./merkle.mjs');
      const ring = loadKeyring(opt('--key'));
      const verifyHead = async (head, sig) => { try { const k = pickKey(ring, sig.key_id); return crypto.verify('sha256', Buffer.from(headPayload(head), 'utf8'), { key: crypto.createPublicKey({ key: k.public_key, format: 'jwk' }), dsaEncoding: 'ieee-p1363' }, Buffer.from(sig.signature, 'base64')); } catch { return false; } };
      const lines = await checkSpotCheck(JSON.parse(fs.readFileSync(files[0], 'utf8')), { ring, checkBundle: checkArtefact, verifyHead });
      for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
      process.exit(lines.some((l) => l.failed) ? 1 : 0);
    } else { console.error('usage: node tools/weights.mjs commit <files...> [--model-ref R] | respond --seed HEX [--sample K] <files...> | check <file> --key <keys>'); process.exit(2); }
  } catch (e) { console.error(`FAIL  ${e.message}`); process.exit(1); }
})();
