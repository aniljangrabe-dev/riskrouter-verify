#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * guardrail: check what a semantic guardrail computed, against what it sealed at the time (docs/guardrails.md).
 *
 * A riskrouter-guardrail-check|1 file holds the receipt of an ai.guardrail-check record, the opening (the output's
 * quantised embedding and its salt) and the quantised reference vectors. This checks, offline: the receipt against the
 * log; the embedding against its sealed digest; the references against the sealed reference-set digest; the score,
 * recomputed exactly, against the one sealed; and the result against the threshold and direction. Written separately
 * from recorders/js/guardrail.mjs, to the same frozen forms.
 *
 * It never shows that the embedding captures the output's meaning, that the model produced exactly this vector, or
 * that an output within bounds was harmless.
 *
 *   node tools/guardrail.mjs check <file.json> --key <log keys>
 */
import fs from 'node:fs';
import crypto from 'node:crypto';

export const FORMAT = 'riskrouter-guardrail-check|1';
const sha = (s) => crypto.createHash('sha256').update(s, 'utf8').digest('hex');
const ints = (v) => Array.isArray(v) && v.length > 0 && v.every(Number.isSafeInteger);

export function score(a, b) {
  let dot = 0n, na = 0n, nb = 0n;
  for (let i = 0; i < a.length; i++) { const x = BigInt(a[i]), y = BigInt(b[i]); dot += x * y; na += x * x; nb += y * y; }
  const n = na * nb;
  let r = BigInt(Math.floor(Math.sqrt(Number(n))));
  while (r * r > n) r -= 1n;
  while ((r + 1n) * (r + 1n) <= n) r += 1n;
  if (r === 0n) throw new Error('a zero vector has no direction');
  return Number((10000n * dot) / r);
}

export async function checkGuardrail(doc, { ring, checkBundle }) {
  const lines = [];
  const fail = (m) => [...lines, { failed: `guardrail: ${m}` }];
  if (doc?.format !== FORMAT) return [{ failed: `not a ${FORMAT} file` }];
  const bl = await checkBundle(doc.bundle, ring);
  lines.push(...bl);
  if (bl.some((l) => l.failed)) return lines;
  const r = doc.bundle.record || {};
  if (r.kind !== 'ai.guardrail-check') return fail('the receipt is not of an ai.guardrail-check record');
  const o = doc.opening || {}, refs = Array.isArray(doc.references) ? doc.references : [];
  if (!ints(o.embedding) || !/^[0-9a-f]{32,128}$/.test(o.salt_hex || '')) return fail('the opening is not { embedding: [whole numbers], salt_hex }');
  if (sha(`riskrouter-embedding|1|${o.salt_hex}|${o.embedding.join(',')}`) !== r.embedding_digest || o.embedding.length !== r.dimensions) return fail('the embedding is not the one sealed');
  if (!refs.length || refs.some((x) => typeof x?.ref !== 'string' || !ints(x.vector) || x.vector.length !== o.embedding.length)) return fail('the references are not [{ ref, vector }] of the embedding\'s length');
  if (sha(`riskrouter-reference-set|1\n${refs.map((x) => `${x.ref}|${x.vector.join(',')}\n`).join('')}`) !== r.reference_set_digest || refs.length !== r.references) return fail('the references are not the set sealed');
  let best = null;
  for (const x of refs) { const s = score(o.embedding, x.vector); if (!best || s > best.s) best = { s, ref: x.ref }; }
  if (best.s !== r.score_bp || best.ref !== r.nearest_ref) return fail(`recomputed, the score is ${best.s} (nearest ${best.ref}); the record sealed ${r.score_bp} (nearest ${r.nearest_ref})`);
  const within = r.direction === 'at-least' ? best.s >= r.threshold_bp : r.direction === 'at-most' ? best.s <= r.threshold_bp : null;
  if (within === null || (within ? 'within' : 'outside') !== r.result) return fail(`a score of ${best.s} ${r.direction} ${r.threshold_bp} is ${within ? 'within' : 'outside'}; the record says ${r.result}`);
  lines.push({ ok: `guardrail ${r.policy_ref}: at ${r.checked_at} the output's embedding scored ${best.s} bp against ${best.ref} (${r.direction} ${r.threshold_bp}): ${r.result}, recomputed exactly and as sealed` });
  lines.push({ skipped: 'guardrail: that the embedding captures the output\'s meaning, that the model produced exactly this vector, or that an output within bounds was harmless' });
  return lines;
}

// Not awaited at the top level: conformance.mjs imports this module, so the CLI's import of it must wait until
// this module has finished evaluating, or the cycle never settles (Node exits with code 13).
if (process.argv[1] && process.argv[1].endsWith('guardrail.mjs')) (async () => {
  const [cmd, file, ...rest] = process.argv.slice(2);
  const i = rest.indexOf('--key');
  if (cmd === 'check' && file && i >= 0) {
    const { checkArtefact } = await import('./conformance.mjs');
    const { loadKeyring } = await import('./keyring.mjs');
    const lines = await checkGuardrail(JSON.parse(fs.readFileSync(file, 'utf8')), { ring: loadKeyring(rest[i + 1]), checkBundle: checkArtefact });
    for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
    process.exit(lines.some((l) => l.failed) ? 1 : 0);
  } else { console.error('usage: node tools/guardrail.mjs check <file.json> --key <log keys>'); process.exit(2); }
})();
