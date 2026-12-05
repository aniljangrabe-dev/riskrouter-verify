#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * blind-head: check the opening of a blind head (docs/blind-witnessing.md).
 *
 * For each closed epoch a log signs a blind head, riskrouter-blind-head|1|origin|epoch|commitment, and witnesses
 * cosign that commitment (riskrouter-blind-cosign|1|witness_id|origin|epoch|commitment|cosigned_at) and compare it with
 * each other, without learning the head behind it. Whoever is given the opening (riskrouter-blind-opening|1: the blind
 * head, the head's tree_size and root_hash, and the nonce; a key holder asks /api/v2/evidence/blind-opening) checks:
 *
 *   - the log's signature on the blind head, with the log's keys;
 *   - that the commitment opens to that size and root:
 *     SHA-256(UTF-8("riskrouter-blind-commit|1|" origin "|" epoch "|" nonce_hex "|" tree_size "|" root_hash));
 *   - each witness cosignature given, with witness keys the checker trusts;
 *   - optionally, that a receipt's head is that head, or (with a consistency proof) an earlier state of it.
 *
 * It shows the witnesses saw one commitment for that epoch and it opens to this head. It does not show that the head
 * extends the previous epoch's: open both and check their consistency for that.
 *
 *   node tools/blind-head.mjs check <opening.json> --key <log keys> [--witness <witness public-key.json>]...
 */
import fs from 'node:fs';
import crypto from 'node:crypto';
import { blindCommitment, blindHeadPayload, blindCosignPayload, headPayload, verifyConsistency, BLIND_HEAD_FORMAT } from './merkle.mjs';
import { signatureLine } from './chains.mjs';

export const BLIND_OPENING_FORMAT = 'riskrouter-blind-opening|1';
const HEX64 = /^[0-9a-f]{64}$/;

function verifyWitness(jwk, payload, b64) {
  try {
    return crypto.verify('sha256', Buffer.from(payload, 'utf8'), { key: crypto.createPublicKey({ key: { kty: 'EC', crv: 'P-256', x: jwk.x, y: jwk.y }, format: 'jwk' }), dsaEncoding: 'ieee-p1363' }, Buffer.from(String(b64), 'base64'));
  } catch { return false; }
}

/**
 * Check an opening. ring: the log's head-signing keys. witnesses: published witness keys ({ witness_id, public_key })
 * the checker trusts. Returns [{ ok } | { failed } | { skipped }].
 */
export async function checkBlindOpening(doc, { ring, witnesses = [] } = {}) {
  if (doc?.format !== BLIND_OPENING_FORMAT) return [{ failed: `not a ${BLIND_OPENING_FORMAT} file` }];
  const bh = doc.blind_head;
  if (bh?.format !== BLIND_HEAD_FORMAT || typeof bh.origin !== 'string' || !Number.isSafeInteger(bh.epoch) || !HEX64.test(String(bh.commitment))) return [{ failed: 'blind head: malformed' }];
  if (!Number.isSafeInteger(doc.tree_size) || doc.tree_size < 0 || !HEX64.test(String(doc.root_hash)) || !HEX64.test(String(doc.nonce_hex))) return [{ failed: 'opening: the size, root or nonce is malformed' }];
  const lines = [signatureLine(ring, blindHeadPayload(bh), bh.signature, 'blind head')];
  const opened = await blindCommitment({ origin: bh.origin, epoch: bh.epoch, nonce_hex: doc.nonce_hex, tree_size: doc.tree_size, root_hash: doc.root_hash });
  if (opened !== bh.commitment) return [...lines, { failed: 'opening: the commitment does not open to this size and root' }];
  lines.push({ ok: `opening: epoch ${bh.epoch} of ${bh.origin} commits to the head of size ${doc.tree_size}, root ${doc.root_hash.slice(0, 16)}…` });
  const cos = Array.isArray(doc.cosignatures) ? doc.cosignatures : [];
  if (!cos.length) lines.push({ skipped: 'witnesses: the opening carries no witness cosignature of this commitment' });
  else if (!witnesses.length) lines.push({ skipped: `witnesses: ${cos.length} cosignature(s) given, but no witness key supplied (--witness)` });
  else {
    const names = [];
    for (const c of cos) {
      const w = witnesses.find((x) => x.witness_id === c?.witness_id);
      if (!w) continue;
      const payload = blindCosignPayload({ witness_id: w.witness_id, origin: bh.origin, epoch: bh.epoch, commitment: bh.commitment, cosigned_at: c.cosigned_at });
      if (c.blind_head?.commitment !== bh.commitment || c.cosignature?.signed_payload !== payload || !verifyWitness(w.public_key, payload, c.cosignature?.signature)) {
        lines.push({ failed: `witnesses: witness ${w.witness_id}'s cosignature is not of this commitment, or does not verify` });
        continue;
      }
      names.push(w.name || w.witness_id);
    }
    lines.push(names.length ? { ok: `witnesses: ${names.length} witness${names.length === 1 ? '' : 'es'} you trust (${names.join(', ')}) cosigned this commitment for epoch ${bh.epoch}` }
      : { failed: 'witnesses: no witness you trust cosigned this commitment' });
  }
  if (doc.head) {
    const h = doc.head;
    if (doc.head_signature) lines.push(signatureLine(ring, headPayload(h), doc.head_signature, 'receipt head'));
    if (h.tree_size === doc.tree_size) lines.push(h.root_hash === doc.root_hash ? { ok: 'receipt: its head is the head committed for this epoch' } : { failed: 'receipt: its head has the epoch\'s size but another root: the log showed two histories' });
    else if (h.tree_size < doc.tree_size && await verifyConsistency(h.tree_size, doc.tree_size, h.root_hash, doc.root_hash, doc.consistency || [])) lines.push({ ok: `receipt: its head (size ${h.tree_size}) is an earlier state of the head committed for this epoch` });
    else lines.push({ failed: `receipt: its head (size ${h.tree_size}) is not shown to be part of the head committed for this epoch` });
  }
  lines.push({ skipped: 'that this epoch\'s head extends the previous epoch\'s: open both and check their consistency' });
  return lines;
}

if (process.argv[1] && process.argv[1].endsWith('blind-head.mjs')) (async () => {
  const [cmd, ...rest] = process.argv.slice(2);
  const file = rest.find((a, i) => !a.startsWith('--') && (i === 0 || !rest[i - 1].startsWith('--')));
  const all = (n) => rest.flatMap((a, i) => (a === n && rest[i + 1] ? [rest[i + 1]] : []));
  if (cmd !== 'check' || !file || !all('--key').length) { console.error('usage: node tools/blind-head.mjs check <opening.json> --key <log keys> [--witness <witness public-key.json>]...'); process.exit(2); }
  try {
    const { loadKeyring } = await import('./keyring.mjs');
    const witnesses = all('--witness').map((f) => JSON.parse(fs.readFileSync(f, 'utf8')));
    const lines = await checkBlindOpening(JSON.parse(fs.readFileSync(file, 'utf8')), { ring: loadKeyring(all('--key')[0]), witnesses });
    for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
    process.exit(lines.some((l) => l.failed) ? 1 : 0);
  } catch (e) { console.error(`FAIL  ${e.message}`); process.exit(1); }
})();
