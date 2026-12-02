#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * query: answer a supervisor's question over a whole chain of sealed records, showing only the fields the question
 * needs, and prove no matching record was left out (docs/query-dossier.md).
 *
 * "Did every credit decline between January and March have human review?" becomes a query:
 *
 *   where kind = credit.decision and outcome = declined and decided_at between 2026-01-01T00:00:00Z and 2026-03-31T23:59:59Z
 *   require human_involved = true
 *
 * The firm's records were kept field-sealed (riskrouter-disclosable|1) in one completeness chain. The dossier
 * (riskrouter-query-dossier|1) carries the log's signed statement of the chain and, for EVERY position, a disclosure
 * showing only the fields the query names. Anyone can then check, offline:
 *
 *   - the chain statement (signed, contiguous) and one disclosure per position, each the record sealed there;
 *   - each disclosure shows exactly the fields the query names that the record has, and no other (absent fields are
 *     visible as absent, since field names are part of the sealed record);
 *   - the verifier evaluates the query itself and finds the same answer the dossier states: how many records match,
 *     how many of those meet the requirement, and which positions do not.
 *
 * Every other field of every record stays a commitment. Frozen: the query form, its digest
 * SHA-256(UTF-8(canonical({"require":..., "where":...}))) under the record profile, and the dossier format.
 * It does not show that a record's sealed values were true, or that records were put in the chain in the first place.
 *
 *   node tools/query.mjs check <dossier.json> --key <log keys>
 *   node tools/query.mjs parse "<query text>"
 */
import fs from 'node:fs';
import crypto from 'node:crypto';
import { canonicalRecord } from './records.mjs';
import { verifyChainStatement } from './chains.mjs';

export const FORMAT = 'riskrouter-query-dossier|1';
export const OPS = ['eq', 'ne', 'lt', 'le', 'gt', 'ge', 'between', 'in', 'exists'];
const FIELD = /^[a-z][a-z0-9_]{0,63}$/;

/** Check a query's shape; returns it, or throws. */
export function normaliseQuery(q) {
  const conds = (list, what) => {
    if (!Array.isArray(list)) throw new Error(`${what} is a list of conditions`);
    return list.map((c) => {
      if (!c || !FIELD.test(String(c.field)) || !OPS.includes(c.op)) throw new Error(`${what}: each condition is { field, op, value } with op one of ${OPS.join(', ')}`);
      const scalar = (v) => typeof v === 'string' || typeof v === 'boolean' || Number.isSafeInteger(v) || v === null;
      if (c.op === 'between' && !(Array.isArray(c.value) && c.value.length === 2 && c.value.every(scalar))) throw new Error(`${c.field} between needs two values`);
      if (c.op === 'in' && !(Array.isArray(c.value) && c.value.length && c.value.every(scalar))) throw new Error(`${c.field} in needs a list`);
      if (c.op === 'exists' && typeof c.value !== 'boolean') throw new Error(`${c.field} exists needs true or false`);
      if (!['between', 'in', 'exists'].includes(c.op) && !scalar(c.value)) throw new Error(`${c.field}: a value is a string, a whole number, true, false or null`);
      return { field: c.field, op: c.op, value: c.value };
    });
  };
  if (!q || typeof q !== 'object') throw new Error('a query is { where, require }');
  return { where: conds(q.where ?? [], 'where'), require: conds(q.require ?? [], 'require') };
}
export const queryDigest = (q) => crypto.createHash('sha256').update(canonicalRecord(normaliseQuery(q)), 'utf8').digest('hex');
export const queryFields = (q) => [...new Set([...q.where, ...q.require].map((c) => c.field))].sort();

/** Parse the text form: where <cond> [and <cond>]... [require <cond> [and <cond>]...]. */
export function parseQuery(text) {
  const toks = String(text).match(/"(?:[^"\\]|\\.)*"|<=|>=|!=|[=<>(),]|[^\s=<>!(),"]+/g) || [];
  let i = 0;
  const peek = () => toks[i];
  const next = () => toks[i++];
  const value = () => {
    const t = next();
    if (t === undefined) throw new Error('a value is missing');
    if (t.startsWith('"')) return JSON.parse(t);
    if (t === 'true' || t === 'false') return t === 'true';
    if (t === 'null') return null;
    if (/^-?\d+$/.test(t) && Number.isSafeInteger(Number(t))) return Number(t);
    return t;
  };
  const cond = () => {
    const field = next();
    const op = next();
    const map = { '=': 'eq', '!=': 'ne', '<': 'lt', '<=': 'le', '>': 'gt', '>=': 'ge' };
    if (map[op]) return { field, op: map[op], value: value() };
    if (op === 'between') { const a = value(); if (next() !== 'and') throw new Error('between a and b'); return { field, op: 'between', value: [a, value()] }; }
    if (op === 'in') { if (next() !== '(') throw new Error('in ( a, b )'); const vs = [value()]; while (peek() === ',') { next(); vs.push(value()); } if (next() !== ')') throw new Error('in ( a, b )'); return { field, op: 'in', value: vs }; }
    if (op === 'exists') return { field, op: 'exists', value: true };
    if (op === 'missing') return { field, op: 'exists', value: false };
    throw new Error(`unknown operator ${op}`);
  };
  const out = { where: [], require: [] };
  let into = null;
  while (i < toks.length) {
    const t = next();
    if (t === 'where' || t === 'require') { into = out[t]; into.push(cond()); }
    else if (t === 'and' && into) into.push(cond());
    else throw new Error(`unexpected ${t}`);
  }
  return normaliseQuery(out);
}

const cmp = (a, b) => (typeof a === typeof b && (typeof a === 'string' || typeof a === 'number') ? (a < b ? -1 : a > b ? 1 : 0) : null);
/** One condition against the fields shown (a Map of name -> value; absent means the record has no such field). */
export function holds(c, shown) {
  if (c.op === 'exists') return shown.has(c.field) === c.value;
  if (!shown.has(c.field)) return false;
  const v = shown.get(c.field);
  switch (c.op) {
    case 'eq': return canonicalRecord({ v }) === canonicalRecord({ v: c.value });
    case 'ne': return canonicalRecord({ v }) !== canonicalRecord({ v: c.value });
    case 'in': return c.value.some((x) => canonicalRecord({ v }) === canonicalRecord({ v: x }));
    case 'between': { const lo = cmp(v, c.value[0]), hi = cmp(v, c.value[1]); return lo !== null && hi !== null && lo >= 0 && hi <= 0; }
    default: { const r = cmp(v, c.value); return r !== null && ({ lt: r < 0, le: r <= 0, gt: r > 0, ge: r >= 0 })[c.op]; }
  }
}
/** The answer a query gives over positions [{ seq, shown }]. */
export function evaluate(q, positions) {
  const matching = positions.filter((p) => q.where.every((c) => holds(c, p.shown)));
  const failing = matching.filter((p) => !q.require.every((c) => holds(c, p.shown))).map((p) => p.seq);
  return { population: positions.length, matching: matching.length, meeting_requirement: matching.length - failing.length, failing_positions: failing };
}

/**
 * Check a dossier. checkBundle(disclosure, ring) checks a disclosure bundle against the log (the conformance suite's
 * checkArtefact does). Lines of { ok | failed | skipped }.
 */
export async function checkDossier(doc, { ring, checkBundle }) {
  const lines = [];
  if (doc?.format !== FORMAT) return [{ failed: `not a ${FORMAT} file` }];
  let q;
  try { q = normaliseQuery(doc.query); } catch (e) { return [{ failed: `query: ${e.message}` }]; }
  if (doc.query_digest !== queryDigest(q)) return [{ failed: 'query: query_digest is not this query\'s' }];
  const names = queryFields(q);
  const pages = Array.isArray(doc.chain) ? doc.chain : [doc.chain];
  const links = new Map();
  let length = null, tag = null;
  for (const p of pages) {
    const r = await verifyChainStatement(p, ring);
    if (!r.ok) return [...lines, ...r.lines.filter((l) => l.failed)];
    if (tag !== null && (p.chain_tag !== tag || p.length !== length)) return [...lines, { failed: 'chain: the pages are not one statement' }];
    tag = p.chain_tag; length = p.length;
    for (const [s, l] of r.links) links.set(s, l);
  }
  for (let s = 1; s <= length; s++) if (!links.has(s)) return [...lines, { failed: `chain: position ${s} is not in the statements supplied` }];
  lines.push({ ok: `chain: the log's signed statement lists ${length} record(s)` });
  const positions = Array.isArray(doc.positions) ? doc.positions : [];
  if (positions.length !== length) return [...lines, { failed: `${positions.length} disclosure(s) for a chain of ${length}: every position must be shown, or a match could be hidden` }];
  const shown = [];
  for (const [i, b] of positions.entries()) {
    const seq = i + 1, link = links.get(seq), e = b?.proof?.entry || {};
    if (e.record_digest !== link.record_digest || e.leaf_index !== link.leaf_index) return [...lines, { failed: `position ${seq}: the disclosure is of another record than the one the chain lists there` }];
    const bl = await checkBundle(b, ring);
    if (bl.some((l) => l.failed)) return [...lines, { failed: `position ${seq}: ${bl.find((l) => l.failed).failed}` }];
    const sealedNames = Object.keys(b.record?.fields || {});
    const disclosed = Object.keys(b.disclosed || {});
    const extra = disclosed.filter((n) => !names.includes(n));
    if (extra.length) return [...lines, { failed: `position ${seq}: shows ${extra.join(', ')}, which the query does not name` }];
    const hidden = names.filter((n) => sealedNames.includes(n) && !disclosed.includes(n));
    if (hidden.length) return [...lines, { failed: `position ${seq}: keeps ${hidden.join(', ')} sealed, which the query needs` }];
    shown.push({ seq, shown: new Map(disclosed.map((n) => [n, b.disclosed[n].value])) });
  }
  lines.push({ ok: `every position shown, each the record sealed there, each showing only the ${names.length} field(s) the query names (${names.join(', ')}); every other field stays sealed` });
  const got = evaluate(q, shown);
  const said = doc.answer || {};
  if (said.population !== got.population || said.matching !== got.matching || said.meeting_requirement !== got.meeting_requirement
    || JSON.stringify(said.failing_positions || []) !== JSON.stringify(got.failing_positions)) {
    return [...lines, { failed: `answer: the dossier says ${said.matching} matching, ${said.meeting_requirement} meeting the requirement; the records give ${got.matching} and ${got.meeting_requirement}` }];
  }
  lines.push({ ok: `answer: ${got.matching} of ${got.population} record(s) match${q.require.length ? `; ${got.meeting_requirement} meet the requirement${got.failing_positions.length ? `, ${got.failing_positions.length} do not (position${got.failing_positions.length === 1 ? '' : 's'} ${got.failing_positions.join(', ')})` : ', all of them'}` : ''}; no record of the chain was left out` });
  lines.push({ skipped: 'that the sealed values were true, or that every relevant record was put in the chain in the first place' });
  return lines;
}

// Not awaited at the top level: conformance.mjs imports this module, so the CLI's import of it must wait until
// this module has finished evaluating, or the cycle never settles (Node exits with code 13).
if (process.argv[1] && process.argv[1].endsWith('query.mjs')) (async () => {
  const [cmd, arg, ...rest] = process.argv.slice(2);
  const opt = (n) => { const i = rest.indexOf(n); return i === -1 ? undefined : rest[i + 1]; };
  try {
    if (cmd === 'parse' && arg) { const q = parseQuery(arg); console.log(JSON.stringify({ ...q, query_digest: queryDigest(q) }, null, 2)); }
    else if (cmd === 'check' && arg && opt('--key')) {
      const { checkArtefact } = await import('./conformance.mjs');
      const { loadKeyring } = await import('./keyring.mjs');
      const lines = await checkDossier(JSON.parse(fs.readFileSync(arg, 'utf8')), { ring: loadKeyring(opt('--key')), checkBundle: checkArtefact });
      for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
      process.exit(lines.some((l) => l.failed) ? 1 : 0);
    } else { console.error('usage: node tools/query.mjs check <dossier.json> --key <log keys> | parse "<query>"'); process.exit(2); }
  } catch (e) { console.error(`FAIL  ${e.message}`); process.exit(1); }
})();
