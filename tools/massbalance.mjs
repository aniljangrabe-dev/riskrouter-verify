#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * massbalance: mass balance across a supply chain, without any party showing a quantity (docs/mass-balance.md).
 *
 * Each party seals a `supply.step` record for one transformation (smelting, blending, assembly): for each quantity
 * (say mass_kg and recycled_kg), a Pedersen commitment for every input batch, output batch and loss. With it, the party
 * gives proofs that need no quantity shown: per quantity, that inputs = outputs + losses (a Schnorr proof that the
 * difference commits to zero), and that every output, loss and origin input is at least 0 (range proofs, so nothing
 * negative can fake a balance). An input bought from another party is that party's output commitment, unchanged; the
 * seller hands the buyer the commitment's opening with the goods, and the buyer needs it for its own balance.
 *
 * A `riskrouter-mass-lineage|1` file gathers the steps, in order, and claims about final batches, such as "recycled_kg
 * is at least 30% of mass_kg" (a share proof). Anyone checks it offline: each step's receipt against the log; each
 * balance and range proof against the commitments sealed; each bought input equal to an earlier step's output, and no
 * output consumed twice; each claim. No quantity is shown, only that the committed ones are consistent.
 *
 * It does not show that the committed quantities were measured truly, that a party declared every input it used
 * (an undeclared input of recycled material would raise a recycled share), or which supplier sold to whom beyond what
 * the batch references in the records say.
 *
 *   node tools/massbalance.mjs check <lineage.json> --key <log keys>
 */
import fs from 'node:fs';
import crypto from 'node:crypto';
import { commitValue, openingFor, provePredicate, verifyPredicate, proveBalance, verifyBalance, proveShare, verifyShare } from './zk.mjs';

export const LINEAGE_FORMAT = 'riskrouter-mass-lineage|1';
export const STEP_KIND = 'supply.step';
const REF = /^[A-Za-z0-9][A-Za-z0-9._:/-]{0,127}$/;
const BITS = 40;

/** The context every proof of a step is bound to (frozen): SHA-256(UTF-8("riskrouter-mass-step|1|" + party + "|" + step)). */
export const stepContext = (partyRef, stepRef) => crypto.createHash('sha256').update(`riskrouter-mass-step|1|${partyRef}|${stepRef}`, 'utf8').digest('hex');

/**
 * Build one step. inputs: [{ batch_ref, bought: { q: { commitment, blinding_hex, value } } }] for bought batches (the
 * seller's handover), or [{ batch_ref, values: { q: n } }] for origin inputs this party commits itself; outputs:
 * [{ batch_ref, values }]; losses: [{ loss_ref, values }]. Returns { record, proofs, handover } — seal the record,
 * keep the proofs with it, and give each buyer handover[batch_ref] with the goods.
 */
export function buildStep({ partyRef, stepRef, secretHex, quantities, inputs, outputs, losses = [], recordId }) {
  if (!REF.test(partyRef || '') || !REF.test(stepRef || '')) throw new Error('partyRef and stepRef are references');
  const ctx = stepContext(partyRef, stepRef);
  const own = (side, ref, q, value) => {
    const label = `mass|${partyRef}|${stepRef}|${side}|${ref}|${q}`;
    return { commitment: commitValue(value, secretHex, label), blinding_hex: openingFor(secretHex, label), value, label };
  };
  const sides = { in: [], out: [], loss: [] };
  const ranges = [];
  const record = { kind: STEP_KIND, record_id: recordId || `step-${partyRef}-${stepRef}`, party_ref: partyRef, step_ref: stepRef, quantities: [...quantities], inputs: [], outputs: [], losses: [] };
  for (const i of inputs) {
    const commitments = {}, opened = {};
    for (const q of quantities) {
      if (i.bought) { if (!i.bought[q]) throw new Error(`the handover for ${i.batch_ref} has no ${q}`); opened[q] = i.bought[q]; }
      else { opened[q] = own('in', i.batch_ref, q, i.values[q]); ranges.push(provePredicate({ value: i.values[q], secretHex, label: opened[q].label, op: 'ge', bound: 0, bits: BITS, context: ctx }).proof); }
      commitments[q] = opened[q].commitment;
    }
    record.inputs.push({ batch_ref: i.batch_ref, origin: !i.bought, commitments });
    sides.in.push(opened);
  }
  const handover = {};
  for (const [side, list, key] of [['out', outputs, 'batch_ref'], ['loss', losses, 'loss_ref']]) {
    for (const o of list) {
      const commitments = {}, opened = {};
      for (const q of quantities) {
        opened[q] = own(side, o[key], q, o.values[q]);
        commitments[q] = opened[q].commitment;
        ranges.push(provePredicate({ value: o.values[q], secretHex, label: opened[q].label, op: 'ge', bound: 0, bits: BITS, context: ctx }).proof);
      }
      (side === 'out' ? record.outputs : record.losses).push({ [key]: o[key], commitments });
      sides[side].push(opened);
      if (side === 'out') handover[o[key]] = Object.fromEntries(quantities.map((q) => [q, { commitment: opened[q].commitment, blinding_hex: opened[q].blinding_hex, value: opened[q].value }]));
    }
  }
  const balance = {};
  for (const q of quantities) {
    const pick = (l) => l.map((x) => ({ commitment: x[q].commitment, blinding_hex: x[q].blinding_hex }));
    const sum = (l) => l.reduce((a, x) => a + x[q].value, 0);
    if (sum(sides.in) !== sum(sides.out) + sum(sides.loss)) throw new Error(`${q} does not balance: ${sum(sides.in)} in, ${sum(sides.out)} out, ${sum(sides.loss)} lost`);
    balance[q] = proveBalance({ quantity: q, context: ctx, inputs: pick(sides.in), outputs: pick(sides.out), losses: pick(sides.loss) });
  }
  return { record, proofs: { balance, ranges }, handover };
}

/** A claim that part/whole of a final batch is at least minBp basis points, from its handover. */
export function shareClaim({ batchRef, handover, part, whole, minBp }) {
  const h = handover[batchRef];
  if (!h) throw new Error(`no handover for ${batchRef}`);
  const proof = proveShare({ part: h[part], whole: h[whole], minBp, context: `claim|${batchRef}` });
  return { batch_ref: batchRef, part, whole, min_bp: minBp, proof };
}

/** Check a lineage file. checkBundle(bundle, ring) checks a record bundle against the log. */
export async function checkLineage(doc, { ring, checkBundle }) {
  const lines = [];
  const fail = (m) => [...lines, { failed: `lineage: ${m}` }];
  if (doc?.format !== LINEAGE_FORMAT) return [{ failed: `not a ${LINEAGE_FORMAT} file` }];
  const steps = Array.isArray(doc.steps) ? doc.steps : [];
  if (!steps.length) return fail('no step');
  const outputs = new Map();   // batch_ref -> { commitments, step, consumed }
  const parties = new Set();
  for (const [n, st] of steps.entries()) {
    const bl = await checkBundle(st.bundle, ring);
    if (bl.some((l) => l.failed)) return fail(`step ${n + 1}: ${bl.find((l) => l.failed).failed}`);
    const r = st.bundle.record;
    if (r?.kind !== STEP_KIND || !Array.isArray(r.quantities) || !r.quantities.length) return fail(`step ${n + 1} is not a ${STEP_KIND} record`);
    const ctx = stepContext(r.party_ref, r.step_ref);
    parties.add(r.party_ref);
    const needRange = [];
    for (const i of r.inputs || []) {
      if (i.origin) { needRange.push(...r.quantities.map((q) => i.commitments[q])); continue; }
      const src = outputs.get(i.batch_ref);
      if (!src) return fail(`step ${n + 1} (${r.step_ref}) uses ${i.batch_ref}, which no earlier step put out`);
      if (src.consumed) return fail(`${i.batch_ref} is used twice (steps ${src.consumed} and ${n + 1})`);
      if (r.quantities.some((q) => src.commitments[q] !== i.commitments[q])) return fail(`step ${n + 1} declares ${i.batch_ref} with other quantities than its seller sealed`);
      src.consumed = n + 1;
    }
    for (const o of r.outputs || []) needRange.push(...r.quantities.map((q) => o.commitments[q]));
    for (const o of r.losses || []) needRange.push(...r.quantities.map((q) => o.commitments[q]));
    const ranges = new Map((st.proofs?.ranges || []).map((p) => [p.commitment, p]));
    for (const c of needRange) {
      const p = ranges.get(c);
      if (!p || p.op !== 'ge' || p.bound !== 0 || p.context !== ctx) return fail(`step ${n + 1}: a committed quantity has no proof that it is at least 0`);
      const v = verifyPredicate(p);
      if (v.some((l) => l.failed)) return fail(`step ${n + 1}: ${v[0].failed}`);
    }
    for (const q of r.quantities) {
      const p = st.proofs?.balance?.[q];
      const list = (l) => (l || []).map((x) => x.commitments[q]);
      if (!p || p.context !== ctx || p.quantity !== q || JSON.stringify(p.inputs) !== JSON.stringify(list(r.inputs)) || JSON.stringify(p.outputs) !== JSON.stringify(list(r.outputs)) || JSON.stringify(p.losses) !== JSON.stringify(list(r.losses))) {
        return fail(`step ${n + 1}: the ${q} balance proof is not over the quantities sealed`);
      }
      const v = verifyBalance(p);
      if (v.some((l) => l.failed)) return fail(`step ${n + 1} (${r.step_ref}): ${v[0].failed}`);
    }
    for (const o of r.outputs || []) {
      if (outputs.has(o.batch_ref)) return fail(`${o.batch_ref} is put out twice`);
      outputs.set(o.batch_ref, { commitments: o.commitments, step: n + 1, consumed: 0 });
    }
  }
  lines.push({ ok: `${steps.length} step(s) by ${parties.size} part${parties.size === 1 ? 'y' : 'ies'}: every quantity balances, every output and loss is at least 0, every bought batch is the one its seller sealed and is used once; no quantity is shown` });
  for (const c of doc.claims || []) {
    const b = outputs.get(c.batch_ref);
    if (!b) return fail(`a claim is about ${c.batch_ref}, which no step put out`);
    if (c.proof?.part !== b.commitments[c.part] || c.proof?.whole !== b.commitments[c.whole] || c.proof?.min_bp !== c.min_bp || c.proof?.context !== `claim|${c.batch_ref}`) return fail(`the claim on ${c.batch_ref} is not over its sealed quantities`);
    const v = verifyShare(c.proof);
    if (v.some((l) => l.failed)) return fail(`claim on ${c.batch_ref}: ${v[0].failed}`);
    lines.push({ ok: `claim: in ${c.batch_ref}, ${c.part} is at least ${(c.min_bp / 100).toFixed(2)}% of ${c.whole}; neither is shown` });
  }
  lines.push({ skipped: 'that the quantities were measured truly, or that each party declared every input it used' });
  return lines;
}

// Not awaited at the top level: conformance.mjs imports this module, so the CLI's import of it must wait until
// this module has finished evaluating, or the cycle never settles (Node exits with code 13).
if (process.argv[1] && process.argv[1].endsWith('massbalance.mjs')) (async () => {
  const [cmd, file, ...rest] = process.argv.slice(2);
  const i = rest.indexOf('--key');
  if (cmd === 'check' && file && i >= 0) {
    const { checkArtefact } = await import('./conformance.mjs');
    const { loadKeyring } = await import('./keyring.mjs');
    const lines = await checkLineage(JSON.parse(fs.readFileSync(file, 'utf8')), { ring: loadKeyring(rest[i + 1]), checkBundle: checkArtefact });
    for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
    process.exit(lines.some((l) => l.failed) ? 1 : 0);
  } else { console.error('usage: node tools/massbalance.mjs check <lineage.json> --key <log keys>'); process.exit(2); }
})();
