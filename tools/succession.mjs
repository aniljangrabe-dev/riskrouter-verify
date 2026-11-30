#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * Log succession without handing over keys (docs/succession.md).
 *
 * If a log's operator stops, nobody should take over its signing keys: whoever held them could sign as the old log,
 * and every signature would mean less. Instead, a successor (a customer running the self-hosted log, a consortium, a
 * second operator) seals the old log's last signed head in its own log, as an ordinary `log.succession` record. A
 * holder of an old receipt then shows, with nobody's word: the receipt's head is an earlier state of that final head
 * (a consistency proof saved while the old log answered, or rebuilt from its published tiles), the final head is
 * signed by the old log's own key, and the successor sealed exactly that head, at a time its own log fixes.
 *
 *   record      { kind: "log.succession", record_id, predecessor_origin, final_head: { tree_size, root_hash, timestamp },
 *                 final_head_signature: { key_id, signature }, declared_at }
 *   file        { "format": "riskrouter-succession-file|1", "succession": <record bundle from the successor>,
 *                 "receipt": <record bundle from the old log>, "consistency": <the old log's proof, receipt size to final size> }
 *
 *   node tools/succession.mjs verify file.json --predecessor <keys> --successor <keys>
 *
 * The old log's keys stay where they were (anchors/), and no successor ever needs them.
 */
import fs from 'node:fs';
import crypto from 'node:crypto';
import { headPayload, verifyConsistency } from './merkle.mjs';
import { loadKeyring, pickKey } from './keyring.mjs';

export const SUCCESSION_FILE = 'riskrouter-succession-file|1';
export const SUCCESSION_KIND = 'log.succession';
const HEX64 = /^[0-9a-f]{64}$/;

/** The record a successor seals, from the old log's signed head as served (GET /api/v2/evidence/head). */
export function successionRecord({ predecessorOrigin, signedHead, declaredAt = new Date(), recordId }) {
  const h = signedHead?.head;
  if (!h || !Number.isSafeInteger(h.tree_size) || !HEX64.test(h.root_hash || '') || !signedHead.signature?.signature) throw new Error('a signed head, as the old log served it, is needed');
  return {
    kind: SUCCESSION_KIND, record_id: recordId || `succession-${predecessorOrigin}-${h.tree_size}`, predecessor_origin: String(predecessorOrigin),
    final_head: { tree_size: h.tree_size, root_hash: h.root_hash, timestamp: h.timestamp },
    final_head_signature: { key_id: signedHead.signature.key_id, signature: signedHead.signature.signature },
    declared_at: new Date(declaredAt).toISOString().replace(/\.\d{3}Z$/, 'Z')
  };
}

function headSigned(ring, head, sig) {
  const key = pickKey(ring, sig?.key_id);
  if (!key) return false;
  try {
    return crypto.verify('sha256', Buffer.from(headPayload(head), 'utf8'), { key: crypto.createPublicKey({ key: key.public_key, format: 'jwk' }), dsaEncoding: 'ieee-p1363' },
      Buffer.from(String(sig.signature), 'base64'));
  } catch { return false; }
}

/** Check a succession file offline. Lines of { ok | failed | skipped }. */
export async function verifySuccession(doc, { predecessorKeys, successorKeys }) {
  const { checkArtefact } = await import('./conformance.mjs');
  const lines = [];
  const fail = (m) => [...lines, { failed: m }];
  if (doc?.format !== SUCCESSION_FILE) return fail(`not a ${SUCCESSION_FILE}`);
  const s = doc.succession || {}, rec = s.record || {};
  for (const l of await checkArtefact(s, successorKeys)) lines.push(l.ok ? { ok: `successor: ${l.ok}` } : l.failed ? { failed: `successor: ${l.failed}` } : { skipped: `successor: ${l.skipped}` });
  if (lines.some((l) => l.failed)) return lines;
  if (rec.kind !== SUCCESSION_KIND || !rec.final_head || !Number.isSafeInteger(rec.final_head.tree_size) || !HEX64.test(rec.final_head.root_hash || '')) return fail('the successor\'s record is not a log.succession');
  if (!headSigned(predecessorKeys, rec.final_head, rec.final_head_signature)) return fail('the final head the successor sealed is not signed by the old log\'s key');
  lines.push({ ok: `the old log's final head, ${rec.final_head.tree_size} entries, root ${rec.final_head.root_hash.slice(0, 16)}…, is signed by its own key ${rec.final_head_signature.key_id}` });
  const r = doc.receipt || {};
  for (const l of await checkArtefact(r, predecessorKeys)) lines.push(l.ok ? { ok: `receipt: ${l.ok}` } : l.failed ? { failed: `receipt: ${l.failed}` } : { skipped: `receipt: ${l.skipped}` });
  if (lines.some((l) => l.failed)) return lines;
  const rh = r.proof?.head || {};
  const N = rec.final_head.tree_size;
  if (rh.tree_size > N) return fail('the receipt\'s head is later than the final head: it is not covered by this succession');
  if (rh.tree_size === N) {
    if (rh.root_hash !== rec.final_head.root_hash) return fail('the receipt\'s head has the final size and another root: two histories');
  } else {
    const c = doc.consistency || {};
    if (c.first !== rh.tree_size || c.second !== N || !Array.isArray(c.proof) || !(await verifyConsistency(rh.tree_size, N, rh.root_hash, rec.final_head.root_hash, c.proof))) {
      return fail(`the receipt's head (${rh.tree_size}) is not shown to be an earlier state of the final head (${N}): the consistency proof is missing or does not hold`);
    }
  }
  const se = s.proof?.entry || {};
  lines.push({ ok: `the record's entry ${r.proof?.entry?.leaf_index} is in the old log's final state, which ${rec.predecessor_origin}'s successor sealed at leaf ${se.leaf_index}, ${se.created_at}; nobody held the old log's keys` });
  lines.push({ skipped: 'that the successor is who it says: check its published keys as you would any log\'s' });
  return lines;
}

if (process.argv[1] && process.argv[1].endsWith('succession.mjs')) {
  const [cmd, file, ...rest] = process.argv.slice(2);
  const opt = (n) => { const i = rest.indexOf(n); return i === -1 ? undefined : rest[i + 1]; };
  if (cmd !== 'verify' || !file || !opt('--predecessor') || !opt('--successor')) {
    console.error('usage: node tools/succession.mjs verify <file.json> --predecessor <keys> --successor <keys>');
    process.exit(2);
  }
  const lines = await verifySuccession(JSON.parse(fs.readFileSync(file, 'utf8')), { predecessorKeys: loadKeyring(opt('--predecessor')), successorKeys: loadKeyring(opt('--successor')) });
  for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
  process.exit(lines.some((l) => l.failed) ? 1 : 0);
}
