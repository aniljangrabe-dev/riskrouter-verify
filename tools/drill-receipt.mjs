#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * drill-receipt: a restore drill's result, sealed in the log the day it ran (docs/restore-drill-receipts.md).
 *
 * "We restore our backups every day" is a claim; a report kept in our own storage is a claim we could rewrite. The
 * daily drill (tools/restore-drill.mjs, .github/workflows/backup.yml) now seals what it found as a `backup.restore-drill`
 * record: the backup's SHA-256, the PostgreSQL it was restored into, the ledger's entries and head, the evidence log's
 * leaves and root, every check by name with pass or fail, and the result. A failed drill is sealed exactly like a
 * passed one. The receipt, `riskrouter-restore-drill|1`, is that record's bundle; anyone checks it offline:
 *
 *   - the bundle against the log's keys (the record is in the log as written, at the log's time);
 *   - that the record is a well-formed drill record whose result agrees with its checks;
 *   - with the backup itself (whoever holds it), that its SHA-256 is the one sealed.
 *
 * It shows what the drill reported, fixed when it ran. It does not show that the backup held everything the production
 * database held (the drill compares it with the heads anchored before it, and says so), and it holds nothing personal:
 * counts, digests and check names only.
 *
 *   node tools/drill-receipt.mjs record <drill.json>                       print the record the drill's report gives
 *   node tools/drill-receipt.mjs seal <drill.json> --out <receipt.json>    seal it (RISKROUTER_API_KEY), write the receipt
 *   node tools/drill-receipt.mjs check <receipt.json> --key <log keys> [--backup <backup.json>]
 */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import crypto from 'node:crypto';

export const RECEIPT_FORMAT = 'riskrouter-restore-drill|1';
export const DRILL_KIND = 'backup.restore-drill';
const HEX64 = /^[0-9a-f]{64}$/;
const DAY = /^\d{4}-\d{2}-\d{2}$/;
const count = (n) => Number.isSafeInteger(n) && n >= 0;

/** The record a drill's report (restoreDrill()'s result) gives. drilledAt: when the drill ran. */
export function drillRecord(r, drilledAt = new Date()) {
  if (!r || !r.backup || !Array.isArray(r.checks) || !r.checks.length) throw new Error('not a restore drill report');
  const at = new Date(drilledAt).toISOString().replace(/\.\d{3}Z$/, 'Z');
  const record = {
    kind: DRILL_KIND,
    record_id: `drill-${at.slice(0, 10)}`,
    drilled_at: at,
    backup_sha256: r.backup.sha256,
    backup_taken_at: String(r.backup.taken_at || ''),
    backup_source: String(r.backup.source || 'unknown'),
    postgres: String(r.postgres || ''),
    ledger_entries: Number(r.entries) || 0,
    evidence_leaves: Number(r.evidence_leaves) || 0,
    checks: r.checks.map((c) => ({ name: String(c.name), result: c.ok ? 'pass' : 'fail' })),
    result: r.ok && r.checks.every((c) => c.ok) ? 'passed' : 'failed'
  };
  if (r.head) record.ledger_head = r.head;
  if (r.evidence_root) record.evidence_root = r.evidence_root;
  return record;
}

/** What is wrong with a drill record, or null. */
export function recordProblem(r) {
  if (r?.kind !== DRILL_KIND) return `not a ${DRILL_KIND} record`;
  if (!/^drill-\d{4}-\d{2}-\d{2}$/.test(r.record_id || '') || !DAY.test(String(r.drilled_at || '').slice(0, 10)) || r.record_id !== `drill-${r.drilled_at.slice(0, 10)}`) return 'the record is not named for the day it ran';
  if (!HEX64.test(r.backup_sha256 || '')) return 'the backup digest is not SHA-256 hex';
  for (const f of ['ledger_head', 'evidence_root']) if (f in r && !HEX64.test(r[f])) return `${f} is not SHA-256 hex`;
  if (!count(r.ledger_entries) || !count(r.evidence_leaves)) return 'the counts are not whole numbers';
  if (!Array.isArray(r.checks) || !r.checks.length || r.checks.some((c) => typeof c?.name !== 'string' || !c.name || !['pass', 'fail'].includes(c.result))) return 'the checks are not a list of named passes and fails';
  if (!['passed', 'failed'].includes(r.result)) return 'the result is neither passed nor failed';
  if ((r.result === 'passed') !== r.checks.every((c) => c.result === 'pass')) return 'the result does not agree with the checks';
  return null;
}

/**
 * Check a receipt. checkBundle(bundle, ring) checks a record bundle against the log (conformance.mjs checkArtefact).
 * backup: the backup file's bytes, when the checker holds it. Returns [{ ok } | { failed } | { skipped }].
 */
export async function checkDrillReceipt(doc, { ring, checkBundle, backup = null }) {
  if (doc?.format !== RECEIPT_FORMAT) return [{ failed: `not a ${RECEIPT_FORMAT} file` }];
  const lines = [...await checkBundle(doc.bundle, ring)];
  if (lines.some((l) => l.failed)) return lines;
  const r = doc.bundle.record;
  const problem = recordProblem(r);
  if (problem) return [...lines, { failed: `drill: ${problem}` }];
  const sealedAt = doc.bundle.proof?.entry?.created_at;
  if (sealedAt && Date.parse(sealedAt) < Date.parse(r.drilled_at) - 60e3) return [...lines, { failed: 'drill: the log holds the record from before the drill says it ran' }];
  const passed = r.checks.filter((c) => c.result === 'pass').length;
  lines.push({ ok: `drill ${r.drilled_at}: ${r.checks.length} check(s), ${passed} passed; ${r.ledger_entries} ledger entries${r.ledger_head ? ` to head ${r.ledger_head}` : ''}, ${r.evidence_leaves} evidence leaves; sealed ${sealedAt || 'in the log'}` });
  if (backup) {
    const sha = crypto.createHash('sha256').update(backup).digest('hex');
    lines.push(sha === r.backup_sha256 ? { ok: `drill: the backup given is the one restored (SHA-256 ${sha})` } : { failed: `drill: the backup given is not the one restored (SHA-256 ${sha}, sealed ${r.backup_sha256})` });
  } else lines.push({ skipped: 'drill: the backup itself (whoever holds it can check its SHA-256 against the one sealed)' });
  if (r.result === 'failed') lines.push({ failed: `drill: the drill itself failed: ${r.checks.find((c) => c.result === 'fail').name}` });
  lines.push({ skipped: 'that the backup held everything the production database held: the drill compares it with the heads anchored before it, and the receipt shows only what it reported' });
  return lines;
}

/** Seal a drill record with the recorder; returns the receipt. */
export async function sealDrill(record, { apiKey, api, journal }) {
  const { createRecorder } = await import('../recorders/js/recorder.mjs');
  const errors = [];
  const rec = createRecorder({ apiKey, api, journal, flushIntervalMs: 3600e3, onError: (e) => errors.push(e.message) });
  try {
    const k = rec.record(record);
    for (let i = 0; i < 3 && rec.lookup(k.record_digest)?.state === 'pending'; i++) await rec.flush();
    const state = rec.lookup(k.record_digest)?.state;
    if (state !== 'recorded') throw new Error(`the log did not confirm the drill record (${state}${errors.length ? `: ${errors.at(-1)}` : ''})`);
    return { format: RECEIPT_FORMAT, bundle: await rec.bundle(k.record_digest) };
  } finally { await rec.close(); }
}

// Not awaited at the top level: conformance.mjs imports this module, so the CLI's import of it must wait until
// this module has finished evaluating, or the cycle never settles (Node exits with code 13).
if (process.argv[1] && process.argv[1].endsWith('drill-receipt.mjs')) (async () => {
  const [cmd, file, ...rest] = process.argv.slice(2);
  const opt = (n) => { const i = rest.indexOf(n); return i >= 0 ? rest[i + 1] : null; };
  const usage = () => { console.error('usage: node tools/drill-receipt.mjs record <drill.json> | seal <drill.json> --out <receipt.json> | check <receipt.json> --key <log keys> [--backup <file>]'); process.exit(2); };
  if (!file) usage();
  if (cmd === 'record') {
    const r = JSON.parse(fs.readFileSync(file, 'utf8'));
    console.log(JSON.stringify(drillRecord(r, r.drilled_at || new Date()), null, 2));
  } else if (cmd === 'seal' && opt('--out')) {
    const apiKey = process.env.RISKROUTER_API_KEY;
    if (!apiKey) { console.error('No receipt: RISKROUTER_API_KEY is not set, so nothing was sealed.'); process.exit(3); }
    const r = JSON.parse(fs.readFileSync(file, 'utf8'));
    const journal = path.join(fs.mkdtempSync(path.join(os.tmpdir(), 'rr-drill-')), 'journal.jsonl');
    try {
      const receipt = await sealDrill(drillRecord(r, r.drilled_at || new Date()), { apiKey, api: process.env.RISKROUTER_BASE || 'https://api.riskrouter.eu', journal });
      const out = opt('--out');
      if (fs.existsSync(out)) { console.error(`${out} exists; a receipt is never overwritten.`); process.exit(2); }
      fs.mkdirSync(path.dirname(out), { recursive: true });
      fs.writeFileSync(out, JSON.stringify(receipt, null, 2) + '\n', { flag: 'wx' });
      console.log(`Sealed: ${receipt.bundle.record.record_id} (${receipt.bundle.record.result}) at leaf ${receipt.bundle.proof.entry.leaf_index}, ${out}`);
    } catch (e) { console.error(`No receipt: ${e.message}`); process.exit(3); }
  } else if (cmd === 'check' && opt('--key')) {
    const { checkArtefact } = await import('./conformance.mjs');
    const { loadKeyring } = await import('./keyring.mjs');
    const backup = opt('--backup') ? fs.readFileSync(opt('--backup')) : null;
    const lines = await checkDrillReceipt(JSON.parse(fs.readFileSync(file, 'utf8')), { ring: loadKeyring(opt('--key')), checkBundle: checkArtefact, backup });
    for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
    process.exit(lines.some((l) => l.failed) ? 1 : 0);
  } else usage();
})();
