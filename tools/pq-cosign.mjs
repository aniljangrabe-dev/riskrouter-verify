#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * Post-quantum cosignatures of the evidence log's signed heads (docs/post-quantum.md).
 *
 * The log signs each head with ECDSA P-256 (rule 9). A large enough quantum computer would forge
 * that. So the operator's tooling, every two hours with the time stamps, also signs each new head
 * with ML-DSA-65 (FIPS 204) and publishes the result in anchors/pq/heads/. A head then carries two
 * signatures from two different families: one that is checked everywhere today and one that a
 * quantum computer is not known to break. A receipt whose head is cosigned, or which is consistent
 * with a cosigned head, keeps a signature that stands after ECDSA falls.
 *
 * Frozen (spec-vectors.json, `pq_head`):
 *   key file        { "format": "riskrouter-pq-key|1", "algorithm": "ML-DSA-65", "key_id", "public_key" (base64) }
 *   key_id          the first 16 hex of SHA-256 of the public key's bytes
 *   cosignature     { "format": "riskrouter-pq-head|1", "algorithm", "key_id", "head", "payload", "head_signature",
 *                     "signature", "signed_at" }
 *   signed message  pure ML-DSA-65 over UTF-8(payload), with the context UTF-8("riskrouter-pq-head|1");
 *                   payload is the frozen head payload riskrouter-evidence-head|v2|tree_size|root_hash|timestamp
 *
 *   node tools/pq-cosign.mjs keygen [--out anchors/pq]           once, on the owner's machine (docs/runbooks/pq-key.md)
 *   node tools/pq-cosign.mjs publish [--out anchors/pq]          on the runner: the public key of the seed in PQ_SIGNING_SEED
 *   node tools/pq-cosign.mjs sign [--api URL] [--key <ring>]     tooling; needs PQ_SIGNING_SEED, skips without it
 *   node tools/pq-cosign.mjs verify <cosignature.json> [--pq-key anchors/pq/log.json] [--key <ring>]
 *                            [--bundle <record-bundle.json>] [--consistency <consistency.json>]
 *
 * Tooling under rule 1: it reads the public head over the network, never on a request path.
 */
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { keyGen, sign as mldsaSign, verify as mldsaVerify } from './mldsa.mjs';
import { headPayload, verifyConsistency } from './merkle.mjs';
import { loadKeyring, pickKey } from './keyring.mjs';

export const KEY_FORMAT = 'riskrouter-pq-key|1';
export const PQ_HEAD_FORMAT = 'riskrouter-pq-head|1';
export const ALGORITHM = 'ML-DSA-65';
const CONTEXT = Buffer.from(PQ_HEAD_FORMAT, 'utf8');
export const PQ_DIR = path.join(path.dirname(fileURLToPath(import.meta.url)), '..', 'anchors', 'pq');
const HEX64 = /^[0-9a-f]{64}$/;

export const keyIdOf = (publicKey) => crypto.createHash('sha256').update(publicKey).digest('hex').slice(0, 16);

/** The key pair and the published key file a 32-byte seed gives. */
export function keyFromSeed(seed) {
  const { publicKey, secretKey } = keyGen(ALGORITHM, seed);
  return { secretKey, keyFile: { format: KEY_FORMAT, algorithm: ALGORITHM, key_id: keyIdOf(publicKey), public_key: publicKey.toString('base64') } };
}

/** Cosign a head the caller has already checked. deterministic only for the test vectors. */
export function cosign(head, headSignature, seed, { now = new Date(), deterministic = false } = {}) {
  const { secretKey, keyFile } = keyFromSeed(seed);
  const payload = headPayload(head);
  const signature = mldsaSign(ALGORITHM, secretKey, Buffer.from(payload, 'utf8'), { context: CONTEXT, deterministic });
  return {
    format: PQ_HEAD_FORMAT, algorithm: ALGORITHM, key_id: keyFile.key_id,
    head: { tree_size: head.tree_size, root_hash: head.root_hash, timestamp: head.timestamp },
    payload, head_signature: headSignature ?? null, signature: signature.toString('base64'), signed_at: now.toISOString()
  };
}

function ecdsaLine(ring, payload, sig) {
  if (!sig?.signature) return { failed: 'the head carries no ECDSA signature' };
  if (sig.signed_payload && sig.signed_payload !== payload) return { failed: 'the ECDSA signature covers a different head' };
  const key = pickKey(ring, sig.key_id);
  if (!key) return { failed: `the head is signed with key ${sig.key_id || '(unnamed)'}, which is not among the keys supplied` };
  try {
    const ok = crypto.verify('sha256', Buffer.from(payload, 'utf8'), { key: crypto.createPublicKey({ key: key.public_key, format: 'jwk' }), dsaEncoding: 'ieee-p1363' },
      Buffer.from(sig.signature, 'base64'));
    return ok ? { ok: 'the head\'s ECDSA P-256 signature verifies too: the head carries both signatures' } : { failed: 'the head\'s ECDSA signature does not verify' };
  } catch { return { failed: 'the head\'s ECDSA signature cannot be read' }; }
}

/**
 * Check one cosignature offline. pqKey: the published key file. ring: the log's ECDSA keys (optional).
 * bundle: a record bundle (or any document with proof.head) to tie to this head; consistency: the log's
 * consistency proof from the bundle's tree size to this one, when they differ. Lines of { ok | failed | skipped }.
 */
export async function verifyCosignature(doc, pqKey, { ring = null, bundle = null, consistency = null } = {}) {
  const lines = [];
  const fail = (m) => [...lines, { failed: m }];
  if (doc?.format !== PQ_HEAD_FORMAT) return fail(`not a ${PQ_HEAD_FORMAT} cosignature`);
  if (pqKey?.format !== KEY_FORMAT || pqKey.algorithm !== ALGORITHM) return fail(`the key is not a ${KEY_FORMAT} ${ALGORITHM} key`);
  if (doc.algorithm !== ALGORITHM) return fail(`the cosignature uses ${doc.algorithm}, not ${ALGORITHM}`);
  const pk = Buffer.from(String(pqKey.public_key || ''), 'base64');
  if (keyIdOf(pk) !== pqKey.key_id) return fail('the key file\'s key_id is not its key\'s');
  if (doc.key_id !== pqKey.key_id) return fail(`the cosignature names key ${doc.key_id}, not ${pqKey.key_id}`);
  const h = doc.head || {};
  if (!Number.isSafeInteger(h.tree_size) || h.tree_size < 1 || !HEX64.test(h.root_hash || '') || typeof h.timestamp !== 'string') return fail('the head is malformed');
  if (doc.payload !== headPayload(h)) return fail('the payload is not the one the head produces');
  if (!mldsaVerify(ALGORITHM, pk, Buffer.from(doc.payload, 'utf8'), Buffer.from(String(doc.signature || ''), 'base64'), { context: CONTEXT })) {
    return fail('the ML-DSA-65 signature does not verify');
  }
  lines.push({ ok: `ML-DSA-65 (FIPS 204) signature by key ${doc.key_id} on head ${h.tree_size}, root ${h.root_hash.slice(0, 16)}…: post-quantum` });
  lines.push(ring ? ecdsaLine(ring, doc.payload, doc.head_signature) : { skipped: 'the head\'s ECDSA signature: no key supplied (--key)' });
  if (bundle) {
    const bh = bundle.proof?.head || bundle.head;
    if (!bh || !Number.isSafeInteger(bh.tree_size) || !HEX64.test(bh.root_hash || '')) return fail('the bundle carries no head');
    if (bh.tree_size === h.tree_size) {
      if (bh.root_hash !== h.root_hash) return fail('the bundle\'s head has the same size and a different root: two histories');
      lines.push({ ok: 'the bundle\'s proof ends at this cosigned head' });
    } else if (bh.tree_size > h.tree_size) {
      return fail(`the bundle's head (${bh.tree_size}) is later than this cosigned head (${h.tree_size}); use a later cosignature`);
    } else {
      const c = consistency;
      if (!c) return fail(`the bundle's head is ${bh.tree_size} and this one ${h.tree_size}: pass the log's consistency proof between them (--consistency)`);
      const first = c.first ?? c.first_size, second = c.second ?? c.second_size;
      if (first !== bh.tree_size || second !== h.tree_size) return fail(`the consistency proof is from ${first} to ${second}, not from ${bh.tree_size} to ${h.tree_size}`);
      if (!Array.isArray(c.proof) || !(await verifyConsistency(first, second, bh.root_hash, h.root_hash, c.proof))) return fail('the consistency proof does not hold: the bundle\'s head is not an earlier state of the cosigned one');
      lines.push({ ok: `the bundle's head ${bh.tree_size} is an earlier state of the cosigned head ${h.tree_size} (RFC 9162 consistency)` });
    }
    lines.push({ skipped: 'that the record is in the bundle\'s head: records.mjs check on the bundle' });
  }
  return lines;
}

/** Tooling: cosign the head the API serves now, after checking its ECDSA signature. Never overwrites. */
export async function signCurrent({ fetchJson, ring, seed, dir = PQ_DIR, now = () => new Date() }) {
  const keyPath = path.join(dir, 'log.json');
  if (!fs.existsSync(keyPath)) return [{ skipped: `no ${KEY_FORMAT} key is published at anchors/pq/log.json: nothing cosigned (docs/runbooks/pq-key.md)` }];
  const published = JSON.parse(fs.readFileSync(keyPath, 'utf8'));
  const { keyFile } = keyFromSeed(seed);
  if (keyFile.key_id !== published.key_id || keyFile.public_key !== published.public_key) {
    throw new Error('PQ_SIGNING_SEED does not give the published key in anchors/pq/log.json; nothing cosigned');
  }
  const body = await fetchJson('/api/v2/evidence/head');
  if (!body?.head) return [{ warn: 'the API served no head' }];
  const payload = headPayload(body.head);
  const e = ecdsaLine(ring, payload, body.signature);
  if (e.failed) return [{ warn: `${e.failed}; nothing cosigned` }];
  const file = path.join(dir, 'heads', `evidence-head-${Number(body.head.tree_size)}.json`);
  if (fs.existsSync(file)) {
    const held = JSON.parse(fs.readFileSync(file, 'utf8'));
    if (held.head.root_hash !== body.head.root_hash) {
      const err = new Error(`ALARM: head ${body.head.tree_size} was cosigned with root ${held.head.root_hash} and is now served with ${body.head.root_hash}. Two heads for one size is a rewritten history.`);
      err.alarm = true; throw err;
    }
    return [{ skipped: `head ${body.head.tree_size}: already cosigned` }];
  }
  const doc = cosign(body.head, body.signature, seed, { now: now() });
  const check = await verifyCosignature(doc, published, { ring });
  if (check.some((l) => l.failed)) throw new Error(`the new cosignature does not verify: ${check.find((l) => l.failed).failed}`);
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, JSON.stringify(doc, null, 2) + '\n', { flag: 'wx' });
  return [{ ok: `head ${body.head.tree_size}: cosigned with ML-DSA-65` }];
}

/* ----------------------------------------------------------------- cli */

function opt(args, name) {
  const i = args.indexOf(name);
  if (i === -1) return [undefined, args];
  return [args[i + 1], [...args.slice(0, i), ...args.slice(i + 2)]];
}
const show = (l) => l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : l.warn ? `WARN  ${l.warn}` : `SKIP  ${l.skipped}`;
const readJson = (f) => JSON.parse(fs.readFileSync(f, 'utf8'));

async function main() {
  const [mode, ...argv] = process.argv.slice(2);
  try {
    if (mode === 'keygen') {
      const [out = PQ_DIR] = opt(argv, '--out');
      const file = path.join(out, 'log.json');
      if (fs.existsSync(file)) throw new Error(`${file} exists: a second key is a rotation (docs/runbooks/pq-key.md), never a rerun`);
      const seed = crypto.randomBytes(32);
      const { keyFile } = keyFromSeed(seed);
      fs.mkdirSync(out, { recursive: true });
      fs.writeFileSync(file, JSON.stringify(keyFile, null, 2) + '\n', { flag: 'wx' });
      console.error(`Wrote ${file} (key ${keyFile.key_id}). Commit it.`);
      console.error('The line below is the private seed. Save it as the GitHub Actions secret PQ_SIGNING_SEED, then clear your terminal. It is not stored anywhere else.');
      console.log(seed.toString('base64'));
    } else if (mode === 'publish') {
      // Publish the public key of the seed already in PQ_SIGNING_SEED (set by the owner in GitHub's settings), on the
      // runner of .github/workflows/pq-publish-key.yml: the seed is read from the environment and never written or shown.
      const [out = PQ_DIR] = opt(argv, '--out');
      const file = path.join(out, 'log.json');
      if (fs.existsSync(file)) throw new Error(`${file} exists: a second key is a rotation (docs/runbooks/pq-key.md), never a rerun`);
      const raw = process.env.PQ_SIGNING_SEED;
      if (!raw) throw new Error('PQ_SIGNING_SEED is not set: add the repository secret first (docs/runbooks/pq-key.md)');
      const seed = Buffer.from(raw.trim(), 'base64');
      if (seed.length !== 32 || seed.toString('base64') !== raw.trim()) throw new Error('PQ_SIGNING_SEED is not 32 bytes of base64');
      const { keyFile } = keyFromSeed(seed);
      fs.mkdirSync(out, { recursive: true });
      fs.writeFileSync(file, JSON.stringify(keyFile, null, 2) + '\n', { flag: 'wx' });
      console.log(`Wrote ${file}: key ${keyFile.key_id}`);
    } else if (mode === 'sign') {
      const [api = 'https://api.riskrouter.eu', a1] = opt(argv, '--api');
      const [keyLoc] = opt(a1, '--key');
      const raw = process.env.PQ_SIGNING_SEED;
      if (!raw) { console.log('SKIP  PQ_SIGNING_SEED is not set: no post-quantum cosignature (docs/runbooks/pq-key.md)'); return; }
      const seed = Buffer.from(raw.trim(), 'base64');
      if (seed.length !== 32) throw new Error('PQ_SIGNING_SEED is not 32 bytes of base64');
      const base = api.replace(/\/$/, '');
      const fetchJson = async (p) => {
        const r = await fetch(base + p, { headers: { Accept: 'application/json' }, signal: AbortSignal.timeout(20000) });
        if (!r.ok) throw new Error(`HTTP ${r.status}`);
        return r.json();
      };
      const lines = await signCurrent({ fetchJson, ring: loadKeyring(keyLoc), seed });
      for (const l of lines) console.log(show(l));
      for (const l of lines.filter((x) => x.warn)) console.log(`::warning::${l.warn}`);
    } else if (mode === 'verify') {
      let [pqKey, a1] = opt(argv, '--pq-key');
      const [keyLoc, a2] = opt(a1, '--key');
      const [bundle, a3] = opt(a2, '--bundle');
      const [consistency, files] = opt(a3, '--consistency');
      if (files.length !== 1) throw new Error('usage: node tools/pq-cosign.mjs verify <cosignature.json> [--pq-key log.json] [--key ring] [--bundle b.json] [--consistency c.json]');
      const lines = await verifyCosignature(readJson(files[0]), readJson(pqKey || path.join(PQ_DIR, 'log.json')), {
        ring: keyLoc ? loadKeyring(keyLoc) : null, bundle: bundle ? readJson(bundle) : null, consistency: consistency ? readJson(consistency) : null
      });
      for (const l of lines) console.log(show(l));
      process.exit(lines.some((l) => l.failed) ? 1 : 0);
    } else {
      console.error('usage: node tools/pq-cosign.mjs keygen [--out dir] | sign [--api URL] [--key ring] | verify <file> [--pq-key f] [--key ring] [--bundle f] [--consistency f]');
      process.exit(2);
    }
  } catch (e) {
    console.error(`${e.alarm ? '' : 'FAIL  '}${e.message}`);
    if (e.alarm) console.log(`::error::${e.message}`);
    process.exit(1);
  }
}

if (process.argv[1] && process.argv[1].endsWith('pq-cosign.mjs')) main();
