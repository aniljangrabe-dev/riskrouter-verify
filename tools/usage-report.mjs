#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * usage-report: check a rights holder's RAG usage report (docs/rag-usage.md).
 *
 * A riskrouter-usage-report|1 holds the log's blind statement of one source's usage chain (usage:<source_ref>) and every
 * ai.usage record in it. Checked offline:
 *
 *   - the blind completeness bundle (checkBlindCompleteness): signed by the log, every position shown once, linked, and
 *     the log holds no other record in the chain;
 *   - every record is an ai.usage of this source, naming a retrieval digest and a whole number of passages;
 *   - the count of uses and of passages, overall and, with --from and --to, by the recorder's own used_at.
 *
 * It shows the uses the log holds in the chain. It does not show that every retrieval that used the content was put in
 * the chain (an auditor with the retrieval records checks that), that the times are more than the recorder's own, or
 * anything about what a use is worth.
 *
 *   node tools/usage-report.mjs check <report.json> --key <log keys> [--from <ISO>] [--to <ISO>]
 */
import fs from 'node:fs';
import { checkBlindCompleteness } from './chains.mjs';

export const REPORT_FORMAT = 'riskrouter-usage-report|1';
const DIGEST = /^[0-9a-f]{64}$/;

/** Check a report. Returns [{ ok } | { failed } | { skipped }] and, when it holds, the counts. */
export async function checkUsageReport(doc, { ring, from = null, to = null } = {}) {
  if (doc?.format !== REPORT_FORMAT || typeof doc.source_ref !== 'string') return [{ failed: `not a ${REPORT_FORMAT} file` }];
  const lines = await checkBlindCompleteness(doc.bundle, ring);
  if (lines.some((l) => l.failed)) return lines;
  const records = (doc.bundle.records || []).map((r) => r.record).filter((r) => r?.chain_tag === doc.bundle.statement.chain_tag);
  for (const r of records) {
    if (r.kind !== 'ai.usage' || r.source_ref !== doc.source_ref || !DIGEST.test(String(r.retrieval_digest)) || !Number.isSafeInteger(r.passages) || r.passages < 1) {
      return [...lines, { failed: `usage: position ${r.chain_seq} is not an ai.usage of ${doc.source_ref}` }];
    }
  }
  const inPeriod = records.filter((r) => (!from || r.used_at >= from) && (!to || r.used_at < to));
  const passages = inPeriod.reduce((n, r) => n + r.passages, 0);
  lines.push({ ok: `usage: ${doc.source_ref} was used by ${inPeriod.length} retrieval${inPeriod.length === 1 ? '' : 's'} (${passages} passage${passages === 1 ? '' : 's'})${from || to ? ` from ${from || 'the start'} to ${to || 'the head'}, by the recorder's own times` : ''}, of ${records.length} the log holds for it` });
  lines.push({ skipped: 'that every retrieval which used this content was recorded in the chain: an auditor checks it against the retrieval records' });
  lines.push({ skipped: 'what a use is worth, or any payment: the report is evidence for a count, nothing more' });
  return lines;
}

if (process.argv[1] && process.argv[1].endsWith('usage-report.mjs')) (async () => {
  const [cmd, ...rest] = process.argv.slice(2);
  const opt = (n) => { const i = rest.indexOf(n); return i >= 0 ? rest[i + 1] : null; };
  const file = rest.find((a, i) => !a.startsWith('--') && (i === 0 || !rest[i - 1].startsWith('--')));
  if (cmd !== 'check' || !file || !opt('--key')) { console.error('usage: node tools/usage-report.mjs check <report.json> --key <log keys> [--from <ISO>] [--to <ISO>]'); process.exit(2); }
  try {
    const { loadKeyring } = await import('./keyring.mjs');
    const lines = await checkUsageReport(JSON.parse(fs.readFileSync(file, 'utf8')), { ring: loadKeyring(opt('--key')), from: opt('--from'), to: opt('--to') });
    for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
    process.exit(lines.some((l) => l.failed) ? 1 : 0);
  } catch (e) { console.error(`FAIL  ${e.message}`); process.exit(1); }
})();
