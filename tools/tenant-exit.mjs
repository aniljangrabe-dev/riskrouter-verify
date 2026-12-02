#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * tenant-exit: a tenant's whole history, taken with it when it leaves a software vendor (docs/tenant-exit.md; DORA
 * Article 28(8), exit strategies for ICT services).
 *
 * A vendor that seals its customers' records keeps one completeness chain per customer. When a customer leaves, the
 * vendor hands over a `riskrouter-tenant-exit|1` file: the log's signed statement of that customer's chain, and a full
 * receipt (record, salt, inclusion proof) for every position in it. With it, the customer can prove each record and the
 * completeness of its history to anyone, without the vendor and without the vendor's other customers:
 *
 *   - the chain statement verifies (signed by the log, links contiguous, links_digest);
 *   - every position 1..length has exactly one receipt, the record sealed there, pointing at the one before;
 *   - each receipt verifies on its own against the log (record, salt, inclusion proof, signed head);
 *   - nothing else is in the file: a receipt from another chain, or a second copy, fails it (isolation);
 *   - optionally, a `tenant.continuation` record sealed in the new provider's log names this chain's tag, length, last
 *     digest and the digest of the log's signed statement, so the new history starts where the old one ended.
 *
 * Other customers appear only as opaque sibling hashes in inclusion proofs and in the tree size; the file holds no
 * record, digest position or chain of theirs. It does not show the vendor sealed every record it should have (a chain
 * shows only what was put into it), or that the new provider's log is honest.
 *
 *   node tools/tenant-exit.mjs check <exit.json> --key <log keys> [--continuation-key <new log keys>]
 */
import fs from 'node:fs';
import crypto from 'node:crypto';
import { chainPayload } from './merkle.mjs';
import { checkCompleteness } from './chains.mjs';

export const FORMAT = 'riskrouter-tenant-exit|1';
export const CONTINUATION_KIND = 'tenant.continuation';
const sha = (s) => crypto.createHash('sha256').update(s, 'utf8').digest('hex');

/** The page of a (possibly paginated) chain statement that lists its last position. */
export function finalPage(pages) {
  const list = Array.isArray(pages) ? pages : [pages];
  return list.find((p) => p && p.to === p.length) || list.at(-1);
}
/** What a continuation must name, from the exit file's chain statement. */
export function continuationOf(doc) {
  const p = finalPage(doc.chain);
  const last = (p.links || []).at(-1);
  return {
    from_chain_tag: p.chain_tag, from_length: p.length, from_last_record_digest: last ? last.record_digest : null,
    from_tree_size: Number(p.head.tree_size), from_root_hash: p.head.root_hash, from_statement_digest: sha(chainPayload(p))
  };
}

/**
 * Check an exit file. checkBundle(receipt, ring) checks one record bundle against a log; ring is the old log's keys,
 * continuationRing the new log's. Lines of { ok | failed | skipped }.
 */
export async function checkTenantExit(doc, { ring, continuationRing = null, checkBundle }) {
  const lines = [];
  if (doc?.format !== FORMAT) return [{ failed: `not a ${FORMAT} file` }];
  const receipts = Array.isArray(doc.receipts) ? doc.receipts : [];
  const pages = Array.isArray(doc.chain) ? doc.chain : [doc.chain];
  // 1. The chain is complete, with the records the receipts carry.
  const comp = await checkCompleteness({ format: 'riskrouter-completeness-bundle|1', chain: pages, records: receipts.map((r) => ({ record: r.record, salt_hex: r.salt_hex })) }, ring);
  lines.push(...comp.map((l) => (l.ok ? { ok: `history: ${l.ok}` } : l.failed ? { failed: `history: ${l.failed}` } : { skipped: `history: ${l.skipped}` })));
  if (comp.some((l) => l.failed)) return lines;
  const last = finalPage(pages);
  const links = new Map(pages.flatMap((p) => p.links || []).map((l) => [l.chain_seq, l]));
  // 2. Isolation: exactly one receipt per position, each the one the chain lists, nothing from elsewhere.
  if (receipts.length !== last.length) return [...lines, { failed: `isolation: ${receipts.length} receipt(s) for a chain of ${last.length}: the file holds something outside this tenant's history, or misses a position` }];
  const seen = new Set();
  for (const [i, r] of receipts.entries()) {
    const e = r.proof?.entry || {};
    const link = links.get(r.record?.chain_seq);
    if (r.record?.chain_tag !== last.chain_tag || !link) return [...lines, { failed: `isolation: receipt ${i + 1} is not of this tenant's chain` }];
    if (seen.has(link.chain_seq)) return [...lines, { failed: `isolation: position ${link.chain_seq} appears twice` }];
    seen.add(link.chain_seq);
    if (e.record_digest !== link.record_digest || e.leaf_index !== link.leaf_index) return [...lines, { failed: `receipt for position ${link.chain_seq} proves another entry than the chain lists` }];
  }
  lines.push({ ok: `isolation: ${receipts.length} receipt(s), one for each position of this tenant's chain, nothing else` });
  // 3. Each receipt on its own, against the log.
  let bad = 0;
  for (const r of receipts) {
    const rl = await checkBundle(r, ring);
    if (rl.some((l) => l.failed)) { bad++; lines.push({ failed: `receipt for position ${r.record.chain_seq}: ${rl.find((l) => l.failed).failed}` }); }
  }
  if (bad) return lines;
  const distributors = new Set(receipts.map((r) => r.proof.entry.distributor_id));
  lines.push({ ok: `every receipt verifies on its own against the log (${distributors.size === 1 ? 'one recording key' : `${distributors.size} recording keys`}): the tenant needs nothing more from the vendor to prove a record` });
  // 4. The continuation in the new provider's log, if any.
  if (doc.continuation) {
    const c = doc.continuation;
    if (!continuationRing) lines.push({ skipped: 'continuation: no key given for the new log (--continuation-key)' });
    else {
      const cl = await checkBundle(c, continuationRing);
      if (cl.some((l) => l.failed)) return [...lines, { failed: `continuation: ${cl.find((l) => l.failed).failed}` }];
      const want = continuationOf(doc);
      const rec = c.record || {};
      if (rec.kind !== CONTINUATION_KIND) return [...lines, { failed: 'continuation: not a tenant.continuation record' }];
      const off = Object.keys(want).find((k) => rec[k] !== want[k]);
      if (off) return [...lines, { failed: `continuation: ${off} is not this history's (the new log continues another one)` }];
      if (!(String(c.proof?.entry?.created_at) > String((last.links || []).at(-1)?.created_at || ''))) return [...lines, { failed: 'continuation: sealed before the last record of the old history' }];
      lines.push({ ok: `continuation: the new log sealed, at ${c.proof.entry.created_at}, that this history continues there after position ${want.from_length}` });
    }
  }
  lines.push({ skipped: 'that the vendor sealed every record it should have: a chain shows only what was put into it' });
  return lines;
}

// Not awaited at the top level: conformance.mjs imports this module, so the CLI's import of it must wait until
// this module has finished evaluating, or the cycle never settles (Node exits with code 13).
if (process.argv[1] && process.argv[1].endsWith('tenant-exit.mjs')) (async () => {
  const [cmd, file, ...rest] = process.argv.slice(2);
  const opt = (n) => { const i = rest.indexOf(n); return i === -1 ? undefined : rest[i + 1]; };
  if (cmd === 'check' && file && opt('--key')) {
    const { checkArtefact } = await import('./conformance.mjs');
    const { loadKeyring } = await import('./keyring.mjs');
    const lines = await checkTenantExit(JSON.parse(fs.readFileSync(file, 'utf8')), {
      ring: loadKeyring(opt('--key')), continuationRing: opt('--continuation-key') ? loadKeyring(opt('--continuation-key')) : null, checkBundle: checkArtefact
    });
    for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
    process.exit(lines.some((l) => l.failed) ? 1 : 0);
  } else {
    console.error('usage: node tools/tenant-exit.mjs check <exit.json> --key <log keys> [--continuation-key <new log keys>]');
    process.exit(2);
  }
})();
