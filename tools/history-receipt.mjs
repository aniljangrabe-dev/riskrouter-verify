#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * history-receipt: one fixed-size receipt for a customer's whole chain (docs/history-receipts.md).
 *
 * A completeness bundle lists every position of a chain; for a chain of a million records that is a large file. A
 * history receipt, `riskrouter-history-receipt|1`, is a few hundred bytes whatever the chain's length:
 *
 *   chain      the log's signed statement of the whole chain, positions 1 to length, as of a signed head
 *              (GET /api/v2/evidence/chain?chain_tag=...&summary=1): the same frozen chain payload as every page,
 *              riskrouter-evidence-chain|v1|chain_tag|length|tree_size|root_hash|timestamp|from|to|links_digest,
 *              with from = 1 and to = length, and without the links;
 *   witnessed  optionally, a C2SP checkpoint the witnesses cosigned at or after that head, and the consistency proof
 *              from the head to it, so the head is one the witnesses saw and not a tree made up for one customer.
 *
 * The holder checks it against their own journal: the links (chain_seq|leaf_index|created_at|record_digest) are
 * rebuilt from the journal's chained entries and must produce links_digest. A position the log lists that the journal
 * lacks, or the reverse, is found. What it is: our signed statement, backed by the witnesses that cosigned a later
 * checkpoint. What it is not: a zero-knowledge proof, or a proof that every record that should have been chained was.
 *
 *   node tools/history-receipt.mjs build --chain-tag <hex> --out <receipt.json> [--api <url>] [--cosigned <dir>]
 *   node tools/history-receipt.mjs bind <receipt.json> --cosigned <dir> --out <bound.json> [--api <url>]
 *   node tools/history-receipt.mjs check <receipt.json> --key <log keys> [--journal <journal.jsonl>] [--links <links.json>]
 *                                         [--vkey <log.vkey>] [--witnesses <witnesses.json>]
 */
import fs from 'node:fs';
import path from 'node:path';
import { CHAIN_FORMAT, verifyChainStatement, signatureLine } from './chains.mjs';
import { chainPayload, headPayload, verifyConsistency } from './merkle.mjs';
import { verifyNote, parseVkey, parseCheckpoint, ORIGIN } from './note.mjs';

export const HISTORY_FORMAT = 'riskrouter-history-receipt|1';
const HEX64 = /^[0-9a-f]{64}$/;
const CHECKPOINT_DIR = new URL('../anchors/checkpoint/', import.meta.url);

/** The links of one chain, rebuilt from a recorder journal's text: recorded entries only, in chain order. */
export function linksFromJournal(text, chainTag) {
  const byDigest = new Map();
  for (const raw of String(text).split('\n').filter(Boolean)) {
    let l;
    try { l = JSON.parse(raw); } catch { continue; }
    if (!l || !HEX64.test(String(l.record_digest || ''))) continue;
    const e = byDigest.get(l.record_digest) || { record_digest: l.record_digest };
    if (l.type === 'pending' && l.chain_tag) Object.assign(e, { chain_tag: l.chain_tag, chain_seq: l.chain_seq });
    if (l.type === 'recorded') Object.assign(e, { leaf_index: l.leaf_index, created_at: l.created_at });
    byDigest.set(l.record_digest, e);
  }
  return [...byDigest.values()]
    .filter((e) => e.chain_tag === chainTag && Number.isSafeInteger(e.leaf_index))
    .map(({ chain_seq, leaf_index, created_at, record_digest }) => ({ chain_seq, leaf_index, created_at, record_digest }))
    .sort((a, b) => a.chain_seq - b.chain_seq);
}

/** The witness trust this copy of the tools ships with (anchors/checkpoint), or none. */
export function defaultWitnessTrust() {
  try {
    const logVkey = fs.readFileSync(new URL('log.vkey', CHECKPOINT_DIR), 'utf8').trim();
    const witnessVkeys = JSON.parse(fs.readFileSync(new URL('witnesses.json', CHECKPOINT_DIR), 'utf8')).witnesses.map((w) => w.vkey);
    return { logVkey, witnessVkeys };
  } catch {
    return { logVkey: null, witnessVkeys: [] };
  }
}

/** The witnessed part: a cosigned checkpoint at or after the head, and the head's consistency with it. */
async function checkWitnessed(w, head, { logVkey, witnessVkeys }) {
  if (!w) return [{ skipped: 'witnesses: the receipt carries no cosigned checkpoint, so only our signature backs the head' }];
  if (!logVkey) return [{ skipped: 'witnesses: no checkpoint key supplied (--vkey), the cosigned checkpoint not checked' }];
  const logKey = await parseVkey(logVkey);
  const ours = await verifyNote(String(w.checkpoint || ''), [logKey]);
  if (!ours.ok) return [{ failed: `witnesses: the checkpoint: ${ours.reason}` }];
  const cp = parseCheckpoint(ours.text);
  if (cp.origin !== logKey.name) return [{ failed: `witnesses: the checkpoint names origin ${cp.origin}, not ${logKey.name}` }];
  const names = [];
  for (const v of witnessVkeys) {
    const key = await parseVkey(v);
    if (!w.checkpoint.split('\n').some((l) => l.startsWith(`— ${key.name} `))) continue;
    const r = await verifyNote(w.checkpoint, [key]);
    if (!r.ok) return [{ failed: `witnesses: ${key.name}: ${r.reason}` }];
    names.push(key.name);
  }
  if (!names.length) return [{ failed: 'witnesses: no witness you trust cosigned the checkpoint' }];
  const size = Number(head.tree_size);
  if (cp.tree_size < size) return [{ failed: `witnesses: the checkpoint (size ${cp.tree_size}) is older than the head (size ${size})` }];
  const proof = Array.isArray(w.consistency) ? w.consistency : [];
  const consistent = size === 0 ? true : await verifyConsistency(size, cp.tree_size, head.root_hash, cp.root_hash, proof);
  if (!consistent) return [{ failed: `witnesses: the head (size ${size}) is not consistent with the cosigned checkpoint (size ${cp.tree_size}): a tree made for this receipt` }];
  return [{ ok: `witnesses: ${names.length} witness${names.length === 1 ? '' : 'es'} (${names.join(', ')}) cosigned a checkpoint of size ${cp.tree_size} that extends the head` }];
}

/**
 * Check a history receipt. ring: the log's head-signing keys. links: the chain's links from the holder's journal
 * (linksFromJournal), or null. logVkey / witnessVkeys: the checkpoint key and the witnesses trusted (defaults: the
 * copies in anchors/checkpoint). Returns [{ ok } | { failed } | { skipped }].
 */
export async function checkHistoryReceipt(doc, { ring, links = null, logVkey, witnessVkeys } = {}) {
  if (doc?.format !== HISTORY_FORMAT) return [{ failed: `not a ${HISTORY_FORMAT} file` }];
  const st = doc.chain;
  if (!st || st.format !== CHAIN_FORMAT || !HEX64.test(String(st.chain_tag)) || !HEX64.test(String(st.links_digest))) return [{ failed: 'history: carries no chain statement' }];
  if (!Number.isSafeInteger(st.length) || st.length < 0 || st.from !== 1 || st.to !== st.length) {
    return [{ failed: 'history: the statement is not of the whole chain (from 1 to its length)' }];
  }
  if (!st.head || !Number.isSafeInteger(Number(st.head.tree_size)) || !HEX64.test(String(st.head.root_hash))) return [{ failed: 'history: carries no head' }];
  const lines = [];
  if (links) {
    const size = Number(st.head.tree_size);
    const within = links.filter((l) => l.leaf_index < size);
    const later = links.length - within.length;
    const have = new Set(within.map((l) => l.chain_seq));
    const missing = [];
    for (let s = 1; s <= st.length && missing.length < 5; s++) if (!have.has(s)) missing.push(s);
    const beyond = within.filter((l) => l.chain_seq > st.length).map((l) => l.chain_seq);
    if (missing.length) lines.push({ failed: `history: the log holds position${missing.length === 1 ? '' : 's'} ${missing.join(', ')}${missing.length === 5 ? ' and maybe more' : ''} that your journal does not` });
    if (beyond.length) lines.push({ failed: `history: your journal holds position${beyond.length === 1 ? '' : 's'} ${beyond.slice(0, 5).join(', ')} inside the head's tree that the log does not list` });
    if (missing.length || beyond.length) return lines;
    const r = await verifyChainStatement({ ...st, links: within.sort((a, b) => a.chain_seq - b.chain_seq) }, ring);
    lines.push(...r.lines.map((l) => (l.failed && /links_digest/.test(l.failed) ? { failed: 'history: your journal\'s links do not produce links_digest: a position differs between your journal and the log' } : l)));
    if (r.ok) lines.push({ ok: `history: your journal agrees with the log on all ${st.length} position${st.length === 1 ? '' : 's'}${later ? ` (and holds ${later} more, recorded after this head)` : ''}` });
  } else {
    lines.push(st.chain_signature ? signatureLine(ring, chainPayload(st), st.chain_signature, 'chain statement')
      : { failed: `chain statement: unsigned${st.chain_signature_unavailable ? ` (${st.chain_signature_unavailable})` : ''}` });
    lines.push(st.signature ? signatureLine(ring, headPayload(st.head), st.signature, 'evidence head') : { failed: 'evidence head: unsigned' });
    lines.push({ skipped: `history: the ${st.length} position${st.length === 1 ? '' : 's'} themselves: give the links from your journal (--journal) to check them against links_digest` });
  }
  const trust = defaultWitnessTrust();
  lines.push(...await checkWitnessed(doc.witnessed, st.head, { logVkey: logVkey ?? trust.logVkey, witnessVkeys: witnessVkeys ?? trust.witnessVkeys }));
  lines.push({ skipped: 'that every record that should have been chained was: the receipt states what the chain holds, not what was left out of it' });
  lines.push({ skipped: 'a zero-knowledge proof: this is our signed statement, backed by the witnesses that cosigned a later checkpoint' });
  return lines;
}

/** The smallest cosigned checkpoint at or after size, from a directory laid out like anchors/checkpoint/cosigned. */
export function cosignedAtOrAfter(dir, size) {
  if (!fs.existsSync(dir)) return null;
  const sizes = fs.readdirSync(dir).filter((n) => /^\d+$/.test(n)).map(Number).filter((n) => n >= size).sort((a, b) => a - b);
  for (const s of sizes) {
    const d = path.join(dir, String(s));
    const cos = fs.readdirSync(d).filter((n) => n.endsWith('.cosignature')).sort();
    if (!cos.length || !fs.existsSync(path.join(d, 'checkpoint.txt'))) continue;
    return { tree_size: s, checkpoint: fs.readFileSync(path.join(d, 'checkpoint.txt'), 'utf8') + cos.map((f) => fs.readFileSync(path.join(d, f), 'utf8')).join('') };
  }
  return null;
}

const getter = (api, fetchImpl) => async (p) => {
  const r = await fetchImpl(api.replace(/\/+$/, '') + p, { headers: { accept: 'application/json' } });
  const body = await r.json().catch(() => ({}));
  if (r.status !== 200) throw new Error(`${p.split('?')[0]} answered ${r.status}: ${body.error?.message || body.message || ''}`.trim());
  return body;
};

/**
 * Bind a receipt to the witnesses: the smallest cosigned checkpoint at or after its head, and the consistency proof
 * from the head to it. A head is usually newer than the last cosigned checkpoint, so this is done once the next
 * checkpoint has been cosigned (within two hours); until then the receipt stands on our signature alone.
 */
export async function bindWitnesses(receipt, { api = 'https://api.riskrouter.eu', cosignedDir, fetchImpl = fetch }) {
  const size = Number(receipt.chain.head.tree_size);
  const cp = cosignedDir ? cosignedAtOrAfter(cosignedDir, size) : null;
  if (!cp) return receipt;
  const consistency = cp.tree_size === size || size === 0 ? []
    : (await getter(api, fetchImpl)(`/api/v2/evidence/consistency?first=${size}&second=${cp.tree_size}`)).proof;
  return { ...receipt, witnessed: { origin: ORIGIN, checkpoint: cp.checkpoint, consistency } };
}

/** Ask the log for a whole-history statement, and bind it to the witnesses when a cosigned checkpoint is at hand. */
export async function buildHistoryReceipt({ api = 'https://api.riskrouter.eu', chainTag, cosignedDir = null, fetchImpl = fetch }) {
  const s = await getter(api, fetchImpl)(`/api/v2/evidence/chain?chain_tag=${chainTag}&summary=1`);
  if (!s.chain_signature) throw new Error(`the log did not sign the statement (${s.chain_signature_unavailable || 'no reason given'}); no receipt`);
  const chain = { format: s.format, chain_tag: s.chain_tag, length: s.length, from: s.from, to: s.to, links_digest: s.links_digest,
    head: s.head, signature: s.signature, chain_signature: s.chain_signature };
  return bindWitnesses({ format: HISTORY_FORMAT, chain }, { api, cosignedDir, fetchImpl });
}

// Not awaited at the top level: conformance.mjs imports this module (see drill-receipt.mjs).
if (process.argv[1] && process.argv[1].endsWith('history-receipt.mjs')) (async () => {
  const [cmd, ...rest] = process.argv.slice(2);
  const opt = (n) => { const i = rest.indexOf(n); return i >= 0 ? rest[i + 1] : null; };
  const file = rest.find((a, i) => !a.startsWith('--') && (i === 0 || !rest[i - 1].startsWith('--')));
  const usage = () => {
    console.error('usage: node tools/history-receipt.mjs build --chain-tag <hex> --out <receipt.json> [--api <url>] [--cosigned <dir>]\n' +
      '       node tools/history-receipt.mjs bind <receipt.json> --cosigned <dir> --out <bound.json> [--api <url>]\n' +
      '       node tools/history-receipt.mjs check <receipt.json> --key <log keys> [--journal <journal.jsonl>] [--links <links.json>] [--vkey <log.vkey>] [--witnesses <witnesses.json>]');
    process.exit(2);
  };
  try {
    if (cmd === 'build' && opt('--chain-tag') && opt('--out')) {
      const out = opt('--out');
      if (fs.existsSync(out)) { console.error(`${out} exists; a receipt is never overwritten.`); process.exit(2); }
      const receipt = await buildHistoryReceipt({ api: opt('--api') || process.env.RISKROUTER_BASE || 'https://api.riskrouter.eu', chainTag: opt('--chain-tag'), cosignedDir: opt('--cosigned') });
      fs.writeFileSync(out, JSON.stringify(receipt, null, 2) + '\n', { flag: 'wx' });
      console.log(`History receipt: ${receipt.chain.length} position(s) as of tree size ${receipt.chain.head.tree_size}${receipt.witnessed ? ', bound to a cosigned checkpoint' : ', no cosigned checkpoint at or after that head yet'}; ${out}`);
    } else if (cmd === 'bind' && file && opt('--cosigned') && opt('--out')) {
      const out = opt('--out');
      if (fs.existsSync(out)) { console.error(`${out} exists; a receipt is never overwritten.`); process.exit(2); }
      const bound = await bindWitnesses(JSON.parse(fs.readFileSync(file, 'utf8')), { api: opt('--api') || process.env.RISKROUTER_BASE || 'https://api.riskrouter.eu', cosignedDir: opt('--cosigned') });
      if (!bound.witnessed) { console.error('No cosigned checkpoint at or after this head yet; try again after the next one (every two hours).'); process.exit(3); }
      fs.writeFileSync(out, JSON.stringify(bound, null, 2) + '\n', { flag: 'wx' });
      console.log(`Bound to the checkpoint of size ${bound.witnessed.checkpoint.split('\n')[1]}; ${out}`);
    } else if (cmd === 'check' && file && opt('--key')) {
      const { loadKeyring } = await import('./keyring.mjs');
      const doc = JSON.parse(fs.readFileSync(file, 'utf8'));
      const links = opt('--journal') ? linksFromJournal(fs.readFileSync(opt('--journal'), 'utf8'), doc.chain?.chain_tag)
        : opt('--links') ? JSON.parse(fs.readFileSync(opt('--links'), 'utf8')) : null;
      const logVkey = opt('--vkey') ? fs.readFileSync(opt('--vkey'), 'utf8').trim() : undefined;
      const witnessVkeys = opt('--witnesses') ? JSON.parse(fs.readFileSync(opt('--witnesses'), 'utf8')).witnesses.map((w) => w.vkey) : undefined;
      const lines = await checkHistoryReceipt(doc, { ring: loadKeyring(opt('--key')), links, logVkey, witnessVkeys });
      for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
      process.exit(lines.some((l) => l.failed) ? 1 : 0);
    } else usage();
  } catch (e) {
    console.error(`FAIL  ${e.message}`);
    process.exit(1);
  }
})();
