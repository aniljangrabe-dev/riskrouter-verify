#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * Linking Signed Statements across organisations and logs (docs/scitt-links.md).
 *
 * A firm's statement often rests on another's: a vendor's release on a supplier's SBOM, an insurer's decision on a
 * broker's suitability statement, a model card on a data provider's licence. Each is registered in its own SCITT log,
 * perhaps not ours. A link makes the dependency checkable: organisation B writes a small link record naming the
 * statements it relies on (each by its log and its statement digest) and how, and registers, in its own log, a Signed
 * Statement whose hash-envelope payload is SHA-256 of that record. Anyone holding the link bundle then checks, with
 * each log's published keys and nobody's word: B's statement is registered in B's log, it commits to exactly this link
 * record, and every statement the record names is registered in the log it names.
 *
 * Frozen (spec-vectors.json, `scitt_link`):
 *   link record   { "format": "riskrouter-scitt-link|1", "relation", "targets": [{ "log", "statement_digest" }, ...],
 *                   "subject_digest" (optional: SHA-256 of B's own artifact) }, canonical under the record profile
 *   payload       SHA-256(UTF-8(canonical link record)), carried as a hash envelope (258 = -16) in B's statement
 *   bundle        { "format": "riskrouter-scitt-link-bundle|1", "link", "statement": base64 Transparent Statement,
 *                   "targets": [base64 Transparent Statement, ...] }
 *
 *   node tools/scitt-link.mjs verify bundle.json --log api.riskrouter.eu=anchors/ --log scitt.example.org=their-key.json
 *
 * What it shows: registration, in the logs named, of a statement that names the others. Not that B read them, that the
 * relation is true, or anything about when B learnt of them (a digest can be known before its statement is registered).
 */
import fs from 'node:fs';
import crypto from 'node:crypto';
import { canonicalRecord } from './records.mjs';
import { parseSign1, registeredStatement, statementDigest, verifyReceipt, LABEL } from './cose.mjs';
import { loadKeyring } from './keyring.mjs';

export const LINK_FORMAT = 'riskrouter-scitt-link|1';
export const LINK_BUNDLE_FORMAT = 'riskrouter-scitt-link-bundle|1';
export const RELATIONS = ['derived-from', 'depends-on', 'attests', 'supersedes', 'responds-to'];
const HEX64 = /^[0-9a-f]{64}$/;
const HOST = /^[a-z0-9.-]{1,253}(:\d{1,5})?$/;

/** A link record, checked. */
export function linkRecord({ relation, targets, subjectDigest = null }) {
  if (!RELATIONS.includes(relation)) throw new Error(`relation is one of ${RELATIONS.join(', ')}`);
  if (!Array.isArray(targets) || !targets.length || targets.length > 32) throw new Error('name 1 to 32 target statements');
  for (const t of targets) {
    if (!HOST.test(String(t.log)) || !HEX64.test(String(t.statement_digest))) throw new Error('each target is { log: the log\'s host, statement_digest: 64 hex }');
  }
  if (subjectDigest !== null && !HEX64.test(subjectDigest)) throw new Error('subjectDigest is 64 hex');
  return { format: LINK_FORMAT, relation, targets: targets.map((t) => ({ log: t.log, statement_digest: t.statement_digest })), ...(subjectDigest ? { subject_digest: subjectDigest } : {}) };
}

/** The 32 bytes B's statement carries as its hash-envelope payload. */
export const linkPayload = (link) => crypto.createHash('sha256').update(canonicalRecord(link), 'utf8').digest();

const b64 = (s) => new Uint8Array(Buffer.from(String(s || ''), 'base64'));
const cwtOf = (receipt) => { try { return parseSign1(receipt).protected.get(LABEL.cwt); } catch { return null; } };

/** Every receipt of a Transparent Statement that verifies with the keys of the log it names. */
async function registrations(tsBytes, keyrings, wantLog = null) {
  let s;
  try { s = parseSign1(tsBytes); } catch (e) { return { error: `not a COSE_Sign1: ${e.message}` }; }
  const receipts = s.unprotected.get(LABEL.receipts);
  if (!Array.isArray(receipts) || !receipts.length) return { error: 'carries no receipt (unprotected header 394)' };
  const statement = registeredStatement(s);
  const found = [];
  const problems = [];
  for (const rc of receipts) {
    const issuer = cwtOf(rc)?.get?.(1);
    if (wantLog && issuer !== wantLog) { problems.push(`a receipt from ${issuer}, not ${wantLog}`); continue; }
    const keys = keyrings[issuer];
    if (!keys) { problems.push(`a receipt from ${issuer}, whose keys were not given`); continue; }
    const r = await verifyReceipt(rc, keys, { statement });
    if (r.ok) found.push({ issuer, iat: r.iat, leaf_index: r.leaf_index, tree_size: r.tree_size });
    else problems.push(`${issuer}: ${r.reason}`);
  }
  return { s, digest: await statementDigest(s), found, problems };
}

/** Check a link bundle offline. keyrings: { "<log host>": [keys] }. Lines of { ok | failed | skipped }. */
export async function verifyLinkBundle(doc, keyrings) {
  const lines = [];
  const fail = (m) => [...lines, { failed: m }];
  if (doc?.format !== LINK_BUNDLE_FORMAT) return fail(`not a ${LINK_BUNDLE_FORMAT}`);
  let link;
  try { link = linkRecord({ relation: doc.link?.relation, targets: doc.link?.targets, subjectDigest: doc.link?.subject_digest ?? null }); } catch (e) { return fail(`link: ${e.message}`); }
  if (doc.link.format !== LINK_FORMAT || canonicalRecord(link) !== canonicalRecord(doc.link)) return fail('link: not a riskrouter-scitt-link|1 record, or it holds fields of its own');
  const b = await registrations(b64(doc.statement), keyrings);
  if (b.error) return fail(`linking statement: ${b.error}`);
  if (b.s.protected.get(LABEL.payloadHashAlg) !== -16 || !(b.s.payload instanceof Uint8Array) || !Buffer.from(b.s.payload).equals(linkPayload(link))) {
    return fail('linking statement: its payload is not SHA-256 of this link record');
  }
  if (!b.found.length) return fail(`linking statement: no receipt verifies (${b.problems.join('; ')})`);
  const cwt = b.s.protected.get(LABEL.cwt);
  const who = cwt instanceof Map ? `${cwt.get(1)} (${cwt.get(2)})` : '(no CWT claims)';
  lines.push({ ok: `the linking statement by ${who} is registered in ${b.found.map((f) => `${f.issuer} at leaf ${f.leaf_index}`).join(', ')}, and commits to this link record` });
  const shown = [];
  for (const t of doc.targets || []) shown.push({ bytes: b64(t) });
  for (const target of link.targets) {
    let match = null;
    for (const t of shown) {
      if (t.r === undefined) t.r = await registrations(t.bytes, keyrings, null);
      if (!t.r.error && t.r.digest === target.statement_digest) { match = t; break; }
    }
    if (!match) return fail(`target ${target.statement_digest.slice(0, 16)}… in ${target.log}: no statement with that digest is in the bundle`);
    const inLog = match.r.found.filter((f) => f.issuer === target.log);
    if (!inLog.length) return fail(`target ${target.statement_digest.slice(0, 16)}…: no receipt from ${target.log} verifies (${match.r.problems.join('; ') || 'its receipts are from other logs'})`);
    const tc = match.r.s.protected.get(LABEL.cwt);
    lines.push({ ok: `${link.relation} ${tc instanceof Map ? `${tc.get(1)} (${tc.get(2)})` : 'a statement'}, registered in ${target.log} at leaf ${inLog[0].leaf_index}` });
  }
  lines.push({ skipped: 'that the issuers are who their CWT claims say: check each statement\'s signature with the key its issuer publishes' });
  lines.push({ skipped: 'the order in time: a digest can be named before its statement is registered, so a link shows dependence, not sequence' });
  return lines;
}

if (process.argv[1] && process.argv[1].endsWith('scitt-link.mjs')) {
  const [cmd, file, ...rest] = process.argv.slice(2);
  const keyrings = {};
  for (let i = 0; i < rest.length; i++) {
    if (rest[i] === '--log' && rest[i + 1]?.includes('=')) { const [host, loc] = rest[++i].split('='); keyrings[host] = loadKeyring(loc); }
  }
  if (cmd !== 'verify' || !file || !Object.keys(keyrings).length) {
    console.error('usage: node tools/scitt-link.mjs verify <bundle.json> --log <host>=<key file or dir> [--log ...]');
    process.exit(2);
  }
  const lines = await verifyLinkBundle(JSON.parse(fs.readFileSync(file, 'utf8')), keyrings);
  for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
  process.exit(lines.some((l) => l.failed) ? 1 : 0);
}
