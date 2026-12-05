#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * The conformance suite: does an implementation of the RiskRouter evidence
 * formats produce the same bytes the specification does?
 *
 *   node conformance.mjs cases                                   > cases.json
 *   node conformance.mjs grade  answers.json [--name "Brio 12.4"] > result.json
 *   node conformance.mjs run    --command "python3 my_impl.py" [--name ...] > result.json
 *   node conformance.mjs artefacts <file|directory>... [--key <key file or directory>] > result.json
 *   node conformance.mjs self                                    > result.json
 *
 * Every case is derived from spec-vectors.json, the same deterministic vectors
 * /spec publishes, plus a few deliberately broken proofs that must be refused.
 * An implementation in any language answers the cases (`cases` writes them,
 * the implementation writes `answers`, `grade` compares; or `run` drives a
 * command that reads one case on stdin and prints its answer) and gets back a
 * result file it can publish. `artefacts` checks what an implementation
 * produced — an export, a single-entry proof, an evidence proof, a broker-desk
 * evidence pack, a record bundle, an RFC 3161 head timestamp, a chain statement, a
 * completeness or spot-check bundle, a selective disclosure, a co-seal — with the verifiers a regulator would use. `self` runs this
 * repository's own reference code through the same cases, which is how the
 * suite is tested against the code that defines the formats.
 *
 * What a result says, exactly: this implementation, on this date, answered
 * these cases as the specification's vectors say. It is the implementer's own
 * statement about their software. RiskRouter certifies nothing and nobody;
 * the result file names the vector set it was graded against so anyone can
 * re-run it.
 *
 * Standard-library Node. Imports only the reference verifiers beside it.
 */
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { canonicalForm, verifyExport, verifyEntryProof } from './verify-ledger.mjs';
import { leafHash, leafString, rootHash, headPayload, canonicalTimestamp, verifyInclusion, verifyConsistency, claimPayload, verifyClaim } from './merkle.mjs';
import { loadKeyring, pickKey } from './keyring.mjs';
import { canonicalRecord, recordDigest, acceptableRecord, checkBundleRecord, BUNDLE_FORMAT,
  DISCLOSURE_BUNDLE_FORMAT, checkDisclosure, fieldSalt, fieldCommitment, sealedRecord, inferenceModelDigest, inferenceNonce } from './records.mjs';
import { deriveH as zkDeriveH, encodePoint as zkEncode, modelDigest as zkModelDigest, verify as zkVerify, verifyTree as zkVerifyTree, verifyForest as zkVerifyForest, commitValue as zkCommitValue, verifyPredicate as zkVerifyPredicate, verifyBalance as zkVerifyBalance } from './zk.mjs';
import { verify as mldsaVerify } from './mldsa.mjs';
import { chainPayload, linksDigest, CHAIN_FORMAT, blindDigest, blindChainPayload, blindCommitment, blindHeadPayload, blindCosignPayload } from './merkle.mjs';
import { verifyChainStatement, checkCompleteness, checkSpotCheck, checkBlindCompleteness, selectSample, COMPLETENESS_FORMAT, SPOT_CHECK_FORMAT, BLIND_COMPLETENESS_FORMAT } from './chains.mjs';
import { verifyTimestampFile, TIMESTAMP_FORMAT } from './tsa.mjs';
import { checkpointText, keyId, verifyNote, tilePath } from './note.mjs';
import { statementDigest, parseSign1, sigStructure } from './cose.mjs';
import { checkTenantExit, FORMAT as TENANT_EXIT_FORMAT } from './tenant-exit.mjs';
import { checkSpotCheck as checkWeightSpotCheck, SPOT_FORMAT as WEIGHT_SPOT_FORMAT, selectTiles } from './weights.mjs';
import { checkLineage, LINEAGE_FORMAT, stepContext as massStepContext } from './massbalance.mjs';
import { checkGuardrail, FORMAT as GUARDRAIL_FORMAT, score as guardrailScore } from './guardrail.mjs';
import { checkDossier, FORMAT as QUERY_DOSSIER_FORMAT, queryDigest, parseQuery as parseQueryText } from './query.mjs';
import { checkDrillReceipt, RECEIPT_FORMAT as RESTORE_DRILL_FORMAT } from './drill-receipt.mjs';
import { checkHistoryReceipt, HISTORY_FORMAT } from './history-receipt.mjs';
import { checkCropProof, CROP_PROOF_FORMAT } from './crop-proof.mjs';
import { checkBlindOpening, BLIND_OPENING_FORMAT } from './blind-head.mjs';
import { checkUsageReport, REPORT_FORMAT as USAGE_REPORT_FORMAT } from './usage-report.mjs';
import { checkOversight, FORMAT as OVERSIGHT_FORMAT, challenge as oversightChallenge, assertionDigest as oversightAssertionDigest, verifyAssertion } from './oversight.mjs';

export const RESULT_FORMAT = 'riskrouter-conformance-result|1';
export const ANSWERS_FORMAT = 'riskrouter-conformance-answers|1';
export const CASES_FORMAT = 'riskrouter-conformance-cases|1';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const sha = (s) => crypto.createHash('sha256').update(s).digest('hex');
const enc = (s) => new TextEncoder().encode(s);
const flipHex = (h) => h.slice(0, -1) + (h.at(-1) === '0' ? '1' : '0');

/** The vectors: beside this file (the published kit) or one level up (this repository). */
export function loadVectors(explicit) {
  const candidates = explicit ? [explicit] : [path.join(HERE, 'spec-vectors.json'), path.join(HERE, '..', 'spec-vectors.json')];
  const found = candidates.find((f) => fs.existsSync(f));
  if (!found) throw new Error(`spec-vectors.json not found (looked in ${candidates.join(', ')}); pass --vectors <file>`);
  return JSON.parse(fs.readFileSync(found, 'utf8'));
}

/* ---------------------------------------------------------------- cases */

/**
 * Every case has an operation, an input and the answer the specification
 * expects. The broken proofs are built from the good ones by changing one
 * thing, so an implementation that verifies everything passes the good cases
 * and fails these; that is the point of them.
 */
export function buildCases(v) {
  const cases = [];
  const add = (op, input, expect) => cases.push({ id: `${op}#${String(cases.filter((c) => c.op === op).length + 1).padStart(2, '0')}`, op, input, expect });

  for (const t of v.timestamps) add('timestamp.canonical', { value: t.input }, t.canonical);

  add('v1.canonical_form', { row: v.v1_entry.row, prev_hash: v.v1_entry.prev_hash }, v.v1_entry.canonical_form);
  add('v1.row_hash', { row: v.v1_entry.row, prev_hash: v.v1_entry.prev_hash }, v.v1_entry.row_hash);
  add('v1.attestation_payload', { attestation: v.v1_attestation_payload.attestation }, v.v1_attestation_payload.payload);

  for (const e of v.v2_entries) add('v2.leaf_string', { entry: e.entry }, e.leaf_string);
  for (const e of v.v2_entries) add('v2.leaf_hash', { entry: e.entry }, e.leaf_hash);
  const leaves = v.v2_entries.map((e) => e.leaf_hash);
  for (const t of v.v2_roots) add('v2.root_hash', { leaf_hashes: leaves.slice(0, t.tree_size) }, t.root_hash);
  add('v2.root_hash', { leaf_hashes: [] }, 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855');

  const inc = v.v2_inclusion;
  const incInput = { leaf_index: inc.leaf_index, tree_size: inc.tree_size, leaf_hash: inc.leaf_hash, audit_path: inc.audit_path, root_hash: inc.root_hash };
  add('v2.inclusion', incInput, true);
  add('v2.inclusion', { ...incInput, root_hash: flipHex(inc.root_hash) }, false);
  add('v2.inclusion', { ...incInput, leaf_hash: flipHex(inc.leaf_hash) }, false);
  add('v2.inclusion', { ...incInput, leaf_index: inc.leaf_index === 0 ? 1 : inc.leaf_index - 1 }, false);
  add('v2.inclusion', { ...incInput, audit_path: inc.audit_path.slice(0, -1) }, false);
  add('v2.inclusion', { ...incInput, audit_path: [...inc.audit_path, inc.audit_path[0]] }, false);

  const con = v.v2_consistency;
  const conInput = { first: con.first, second: con.second, first_root: con.first_root, second_root: con.second_root, proof: con.proof };
  add('v2.consistency', conInput, true);
  add('v2.consistency', { ...conInput, first_root: flipHex(con.first_root) }, false);
  add('v2.consistency', { ...conInput, second_root: flipHex(con.second_root) }, false);
  add('v2.consistency', { ...conInput, proof: con.proof.slice(0, -1) }, false);
  add('v2.consistency', { ...conInput, first: con.first + 1 }, false);

  add('v2.head_payload', { head: v.v2_head.head }, v.v2_head.payload);
  if (v.v3_entry) {
    add('v3.leaf_string', { entry: v.v3_entry.entry }, v.v3_entry.leaf_string);
    add('v3.leaf_hash', { entry: v.v3_entry.entry }, v.v3_entry.leaf_hash);
    add('v3.claim_payload', { entry: v.v3_claim.entry }, v.v3_claim.payload);
  }
  // Records (docs/regime-packs.md): the canonical form and the salted digest,
  // and records an implementation must refuse to canonicalise.
  for (const r of v.records || []) {
    add('record.canonical', { record: r.record }, r.canonical);
    add('record.digest', { salt_hex: r.salt_hex, record: r.record }, r.record_digest);
    add('record.acceptable', { record: r.record }, true);
  }
  for (const r of v.records_refused || []) add('record.acceptable', { record: r.record }, false);
  const cs = v.v2_cosignature;
  add('v2.cosign_payload', { witness_id: cs.witness_id, tree_size: cs.tree_size, root_hash: cs.root_hash, cosigned_at: cs.cosigned_at }, cs.payload);

  // C2SP checkpoints (docs/transparency-log.md): the frozen text, key IDs, both
  // signature types, and the same notes with one byte changed, which must fail.
  if (v.checkpoint) {
    const cp = v.checkpoint;
    const cw = v.cosignature_v1;
    const pub = (vk) => vk.split('+').slice(2).join('+');
    add('checkpoint.text', { origin: cp.origin, tree_size: cp.tree_size, root_hash: cp.root_hash }, cp.text);
    add('note.key_id', { name: cp.origin, type: 1, public_key_b64: Buffer.from(pub(cp.vkey), 'base64').subarray(1).toString('base64') }, cp.key_id);
    add('note.key_id', { name: cw.name, type: 4, public_key_b64: Buffer.from(pub(cw.vkey), 'base64').subarray(1).toString('base64') }, cw.key_id);
    add('note.verify', { note: cp.note, vkeys: [cp.vkey] }, true);
    add('note.verify', { note: cw.note, vkeys: [cw.vkey] }, true);
    add('note.verify', { note: cw.note, vkeys: [cp.vkey, cw.vkey] }, true);
    add('note.verify', { note: cp.note.replace(`\n${cp.tree_size}\n`, `\n${cp.tree_size + 1}\n`), vkeys: [cp.vkey] }, false);
    add('note.verify', { note: cw.note.replace(`${cp.tree_size}\n`, `${cp.tree_size + 1}\n`), vkeys: [cw.vkey] }, false);
    add('note.verify', { note: cp.note, vkeys: [cw.vkey] }, false);
    for (const t of v.tiles || []) add('tile.path', { level: t.level, index: t.index, width: t.width }, t.path);
  }

  // SCITT (docs/scitt.md): the statement digest, and the bytes a receipt signs.
  if (v.scitt_statement) {
    add('scitt.statement_digest', { statement_hex: v.scitt_statement.statement_hex }, v.scitt_statement.statement_digest);
    add('cose.sig_structure', { protected_hex: v.scitt_receipt.protected_hex, payload_hex: v.scitt_receipt.root_hash }, v.scitt_receipt.sig_structure_hex);
  }

  // Completeness chains (docs/completeness.md): the links digest and the signed statement's payload.
  if (v.chain) {
    add('chain.links_digest', { links: v.chain.statement.links }, v.chain.statement.links_digest);
    add('chain.links_digest', { links: [] }, 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855');
    const { links, ...statement } = v.chain.statement;
    add('chain.payload', { statement }, v.chain.payload);
  }
  // Blind heads (docs/blind-witnessing.md): the commitment, and what the log and a witness sign.
  if (v.blind_head) {
    const b = v.blind_head;
    add('blind.commitment', { origin: b.origin, epoch: b.epoch, nonce_hex: b.nonce_hex, tree_size: b.tree_size, root_hash: b.root_hash }, b.commitment);
    add('blind.head_payload', { origin: b.origin, epoch: b.epoch, commitment: b.commitment }, b.payload);
    add('blind.cosign_payload', { witness_id: b.cosign.witness_id, origin: b.origin, epoch: b.epoch, commitment: b.commitment, cosigned_at: b.cosign.cosigned_at }, b.cosign.payload);
  }
  // Without positions (docs/completeness.md): the blind digest and the blind statement's payload.
  if (v.chain_blind) {
    add('chain.blind_digest', { links: v.chain_blind.statement.links }, v.chain_blind.statement.digests_digest);
    const { links, ...statement } = v.chain_blind.statement;
    add('chain.blind_payload', { statement }, v.chain_blind.payload);
  }
  // Spot checks (docs/spot-checks.md): the positions a seed selects.
  for (const s of v.spot_checks || []) add('spot_check.select', { seed: s.seed, population: s.population, sample: s.sample }, s.positions.join(','));
  // Selective disclosure (docs/selective-disclosure.md): field salts, commitments and the sealed record.
  if (v.disclosure) {
    const d = v.disclosure;
    for (const [name, salt] of Object.entries(d.field_salts)) add('disclosure.field_salt', { secret_hex: d.secret_hex, name }, salt);
    for (const [name, c] of Object.entries(d.sealed_record.fields)) add('disclosure.commitment', { field_salt_hex: d.field_salts[name], name, value: d.record[name] }, c);
    add('disclosure.sealed_record', { record: d.record, secret_hex: d.secret_hex }, d.sealed_canonical);
    add('record.digest', { salt_hex: d.salt_hex, record: d.sealed_record }, d.record_digest);
  }
  // Zero-knowledge proofs for linear scoring models (docs/zk-linear.md).
  if (v.zk_linear) {
    const z = v.zk_linear;
    add('zk.h_point', {}, z.h.point);
    add('zk.model_digest', { commitment: z.commitment }, z.model_digest);
    add('zk.verify', { commitment: z.commitment, proof: z.proof }, true);
    add('zk.verify', { commitment: z.commitment, proof: { ...z.proof, score: z.proof.score + 1 } }, false);
    add('zk.verify', { commitment: z.commitment, proof: { ...z.proof, input: { ...z.proof.input, missed_payments: 0 } } }, false);
  }
  if (v.zk_tree) {
    const t = v.zk_tree;
    add('zk.model_digest', { commitment: t.commitment }, t.model_digest);
    add('zk.tree_verify', { commitment: t.commitment, proof: t.proof }, true);
    add('zk.tree_verify', { commitment: t.commitment, proof: { ...t.proof, output: t.proof.output - 1 } }, false);
    add('zk.tree_verify', { commitment: t.commitment, proof: { ...t.proof, input: { ...t.proof.input, income: 2000 } } }, false);
  }
  if (v.zk_forest) {
    const t = v.zk_forest;
    add('zk.model_digest', { commitment: t.commitment }, t.model_digest);
    add('zk.forest_verify', { commitment: t.commitment, proof: t.proof }, true);
    add('zk.forest_verify', { commitment: t.commitment, proof: { ...t.proof, output: t.proof.output + 1 } }, false);
  }
  if (v.zk_predicate) {
    const p = v.zk_predicate;
    add('zk.value_commitment', { value: p.le.value, secret_hex: p.secret_hex, label: p.le.label }, p.le.commitment);
    add('zk.predicate_verify', { proof: p.le.proof }, true);
    add('zk.predicate_verify', { proof: { ...p.le.proof, bound: 3000 } }, false);
    add('zk.predicate_verify', { proof: p.eq.proof }, true);
    add('zk.predicate_verify', { proof: { ...p.eq.proof, bound: 0 } }, false);
  }
  // TPM-backed checkpoints (docs/tpm-journal.md): the qualifying data a quote is made over.
  if (v.tpm_quote) add('tpm.qualifying_data', { journal_id: v.tpm_quote.journal_id, n: v.tpm_quote.n, head: v.tpm_quote.head }, v.tpm_quote.qualifying_data);
  // Links between Signed Statements (docs/scitt-links.md): the payload the linking statement carries.
  if (v.scitt_link) add('scitt.link_payload', { link: v.scitt_link.link }, v.scitt_link.payload_hex);
  // Weight spot checks (docs/weight-spot-checks.md): the tiles a seed selects.
  if (v.weights) add('weights.select', { seed: v.weights.seed, tiles: v.weights.tiles, sample: v.weights.sample }, v.weights.selected.join(','));
  // Mass balance (docs/mass-balance.md): a step's context, and a balance proof that holds, and one that does not.
  if (v.mass_balance) {
    const m = v.mass_balance;
    add('mass.step_context', { party_ref: m.party_ref, step_ref: m.step_ref }, m.context);
    add('mass.balance_verify', { proof: m.proof }, true);
    add('mass.balance_verify', { proof: { ...m.proof, losses: [] } }, false);
  }
  // Semantic guardrail checks (docs/guardrails.md): exact cosine scores in basis points.
  if (v.guardrail) v.guardrail.references.forEach((r, k) => add('guardrail.score', { a: v.guardrail.embedding, b: r.vector }, String(v.guardrail.scores_bp[k])));
  // A supervisor's question (docs/query-dossier.md): the query's digest, and its text form.
  if (v.query) { add('query.digest', { query: v.query.query }, v.query.query_digest); add('query.digest', { text: v.query.text }, v.query.query_digest); }
  // A tenant's continuation in a new log (docs/tenant-exit.md): the digest of the old chain's final statement page.
  if (v.tenant_continuation) add('tenant.statement_digest', { statement: v.tenant_continuation.statement }, v.tenant_continuation.from_statement_digest);
  // Human oversight bound to a passkey (docs/signed-oversight.md): the challenge, and a real assertion over it.
  if (v.oversight) {
    const o = v.oversight;
    add('oversight.challenge', { decision_digest: o.decision_digest, overseer_ref: o.overseer_ref, action: o.action }, o.challenge_hex);
    add('oversight.assertion_digest', { assertion: o.assertion }, o.assertion_digest);
    add('oversight.verify', { assertion: o.assertion, public_key: o.public_key, challenge_hex: o.challenge_hex, rp_id: o.rp_id, origin: o.origin }, true);
    add('oversight.verify', { assertion: o.assertion, public_key: o.public_key, challenge_hex: crypto.createHash('sha256').update(`riskrouter-oversight|1|${o.decision_digest}|${o.overseer_ref}|confirmed`, 'utf8').digest('hex'), rp_id: o.rp_id, origin: o.origin }, false);
    add('oversight.verify', { assertion: o.assertion, public_key: o.public_key, challenge_hex: o.challenge_hex, rp_id: 'example.eu', origin: o.origin }, false);
  }
  // Retrieval records (docs/verifiable-inference.md): the digest of the passages a model was handed, in order.
  if (v.retrieval) {
    add('retrieval.digest', { passages: v.retrieval.passages }, v.retrieval.retrieved_digest);
    add('retrieval.digest', { passages: [...v.retrieval.passages].reverse() }, crypto.createHash('sha256').update(`riskrouter-retrieval|1\n${[...v.retrieval.passage_digests].reverse().map((d) => `${d}\n`).join('')}`, 'utf8').digest('hex'));
  }
  // Salt recovery (docs/salt-recovery.md): derived salts and Shamir shares.
  if (v.salt_recovery) {
    const r = v.salt_recovery;
    add('recovery.salt', { secret_hex: r.secret_hex, record: r.record }, r.salt_hex);
    add('recovery.combine', { shares: [r.shares[4], r.shares[0], r.shares[2]] }, r.secret_hex);
    add('recovery.combine', { shares: [r.shares[1], r.shares[3]] }, false);
    add('recovery.combine', { shares: [r.shares[0], r.shares[1], r.shares[2].replace(/\|([0-9a-f]{8})$/, (m, c) => `|${c === '00000000' ? '00000001' : '00000000'}`)] }, false);
  }
  // Post-quantum cosignatures of heads (docs/post-quantum.md): ML-DSA-65 over the frozen head payload.
  if (v.pq_head) {
    const c = v.pq_head.cosignature, k = v.pq_head.key;
    add('pq.head_verify', { public_key: k.public_key, payload: c.payload, signature: c.signature }, true);
    add('pq.head_verify', { public_key: k.public_key, payload: c.payload.replace(/\|1204\|/, '|1205|'), signature: c.signature }, false);
    add('pq.key_id', { public_key: k.public_key }, k.key_id);
  }
  // Verifiable inference (docs/verifiable-inference.md): the model digest and the attestation nonce.
  if (v.inference) {
    add('inference.model_digest', { manifest: v.inference.manifest }, v.inference.model_digest);
    add('inference.nonce', { model_digest: v.inference.model_digest, input_digest: v.inference.input_digest }, v.inference.nonce);
  }

  return { format: CASES_FORMAT, vectors: v.format, cases_digest: sha(JSON.stringify(cases)), cases };
}

/* ------------------------------------------------------- the reference */

/** This repository's own code answering a case; `self` and the tests use it. */
// Salt recovery (docs/salt-recovery.md), kept here so the kit needs nothing from recorders/.
function deriveSalt(secretHex, record) {
  return crypto.createHmac('sha256', Buffer.from(secretHex, 'hex')).update('riskrouter-salt|1|' + canonicalRecord(record), 'utf8').digest().subarray(0, 16).toString('hex');
}
function shamirCombine(texts) {
  const mul = (a, b) => { let r = 0; while (b) { if (b & 1) r ^= a; a <<= 1; if (a & 0x100) a ^= 0x11b; b >>= 1; } return r; };
  const inv = (a) => { let r = 1, e = 254; while (e) { if (e & 1) r = mul(r, a); a = mul(a, a); e >>= 1; } return r; };
  const sha = (b) => crypto.createHash('sha256').update(b).digest('hex');
  const shares = texts.map((t) => {
    const m = String(t).trim().match(/^(riskrouter-share\|1\|([0-9a-f]{16})\|(\d{1,3})\|(\d{1,3})\|((?:[0-9a-f]{2}){16,64}))\|([0-9a-f]{8})$/);
    if (!m || sha(Buffer.from(m[1], 'utf8')).slice(0, 8) !== m[6]) throw new Error('not a valid share');
    return { id: m[2], k: Number(m[3]), x: Number(m[4]), y: Buffer.from(m[5], 'hex') };
  });
  const k = shares[0].k;
  if (shares.length < k || new Set(shares.map((s) => s.x)).size !== shares.length || shares.some((s) => s.id !== shares[0].id || s.k !== k)) throw new Error('unusable shares');
  const use = shares.slice(0, k);
  const out = Buffer.alloc(use[0].y.length);
  for (let b = 0; b < out.length; b++) {
    let acc = 0;
    for (const si of use) { let num = 1, den = 1; for (const sj of use) if (sj !== si) { num = mul(num, sj.x); den = mul(den, sj.x ^ si.x); } acc ^= mul(si.y[b], mul(num, inv(den))); }
    out[b] = acc;
  }
  if (sha(Buffer.concat([Buffer.from('riskrouter-share-secret|1|', 'utf8'), out])).slice(0, 16) !== shares[0].id) throw new Error('wrong secret');
  return out;
}

export async function referenceAnswer(c) {
  const i = c.input;
  switch (c.op) {
    case 'timestamp.canonical': return canonicalTimestamp(i.value);
    case 'v1.canonical_form': return canonicalForm(i.row, i.prev_hash);
    case 'v1.row_hash': return sha(canonicalForm(i.row, i.prev_hash));
    case 'v1.attestation_payload': return attestationPayload(i.attestation);
    case 'v2.leaf_string': return leafString(i.entry);
    case 'v2.leaf_hash': return leafHash(enc(leafString(i.entry)));
    case 'v2.root_hash': return rootHash(i.leaf_hashes);
    case 'v2.inclusion': return verifyInclusion(i.leaf_index, i.tree_size, i.leaf_hash, i.audit_path, i.root_hash);
    case 'v2.consistency': return verifyConsistency(i.first, i.second, i.first_root, i.second_root, i.proof);
    case 'v2.head_payload': return headPayload(i.head);
    case 'v3.leaf_string': return leafString(i.entry);
    case 'v3.leaf_hash': return leafHash(enc(leafString(i.entry)));
    case 'v3.claim_payload': return claimPayload(i.entry);
    case 'record.canonical': return canonicalRecord(i.record);
    case 'record.digest': return recordDigest(i.salt_hex, i.record);
    case 'record.acceptable': return acceptableRecord(i.record);
    case 'v2.cosign_payload': return ['riskrouter-evidence-cosign', 'v2', i.witness_id, String(i.tree_size), i.root_hash, i.cosigned_at].join('|');
    case 'checkpoint.text': return checkpointText(i);
    case 'note.key_id': return keyId(i.name, i.type, Buffer.from(i.public_key_b64, 'base64'));
    case 'note.verify': return (await verifyNote(i.note, i.vkeys)).ok;
    case 'tile.path': return tilePath(i.level, i.index, i.width);
    case 'scitt.statement_digest': return statementDigest(parseSign1(Buffer.from(i.statement_hex, 'hex')));
    case 'cose.sig_structure': return Buffer.from(sigStructure(Buffer.from(i.protected_hex, 'hex'), Buffer.from(i.payload_hex, 'hex'))).toString('hex');
    case 'chain.links_digest': return linksDigest(i.links);
    case 'chain.payload': return chainPayload(i.statement);
    case 'chain.blind_digest': return blindDigest(i.links);
    case 'blind.commitment': return blindCommitment(i);
    case 'blind.head_payload': return blindHeadPayload(i);
    case 'blind.cosign_payload': return blindCosignPayload(i);
    case 'chain.blind_payload': return blindChainPayload(i.statement);
    case 'spot_check.select': return selectSample(i.seed, i.population, i.sample).join(',');
    case 'disclosure.field_salt': return fieldSalt(i.secret_hex, i.name);
    case 'disclosure.commitment': return fieldCommitment(i.field_salt_hex, i.name, i.value);
    case 'disclosure.sealed_record': return canonicalRecord(sealedRecord(i.record, i.secret_hex));
    case 'zk.h_point': return zkEncode(zkDeriveH().point);
    case 'zk.model_digest': return zkModelDigest(i.commitment);
    case 'zk.verify': return !zkVerify(i.commitment, i.proof).some((l) => l.failed);
    case 'zk.tree_verify': return !zkVerifyTree(i.commitment, i.proof).some((l) => l.failed);
    case 'zk.value_commitment': return zkCommitValue(i.value, i.secret_hex, i.label);
    case 'zk.predicate_verify': return !zkVerifyPredicate(i.proof).some((l) => l.failed);
    case 'zk.forest_verify': return !zkVerifyForest(i.commitment, i.proof).some((l) => l.failed);
    case 'tpm.qualifying_data': return crypto.createHash('sha256').update(`riskrouter-tpm-checkpoint|1|${i.journal_id}|${i.n}|${i.head}`, 'utf8').digest('hex');
    case 'scitt.link_payload': return crypto.createHash('sha256').update(canonicalRecord(i.link), 'utf8').digest('hex');
    case 'weights.select': return selectTiles(i.seed, i.tiles, i.sample).join(',');
    case 'mass.step_context': return massStepContext(i.party_ref, i.step_ref);
    case 'mass.balance_verify': return !zkVerifyBalance(i.proof).some((l) => l.failed);
    case 'guardrail.score': return String(guardrailScore(i.a, i.b));
    case 'query.digest': return queryDigest(i.text ? parseQueryText(i.text) : i.query);
    case 'tenant.statement_digest': return crypto.createHash('sha256').update(chainPayload(i.statement), 'utf8').digest('hex');
    case 'oversight.challenge': return oversightChallenge(i.decision_digest, i.overseer_ref, i.action).toString('hex');
    case 'oversight.assertion_digest': return oversightAssertionDigest(i.assertion);
    case 'oversight.verify': return verifyAssertion(i.assertion, i.public_key, { challenge: Buffer.from(i.challenge_hex, 'hex'), rpId: i.rp_id, origin: i.origin }).ok;
    case 'retrieval.digest': return crypto.createHash('sha256').update(`riskrouter-retrieval|1\n${i.passages.map((p) => `${crypto.createHash('sha256').update(p, 'utf8').digest('hex')}\n`).join('')}`, 'utf8').digest('hex');
    case 'recovery.salt': return deriveSalt(i.secret_hex, i.record);
    case 'recovery.combine': try { return shamirCombine(i.shares).toString('hex'); } catch { return false; }
    case 'pq.head_verify': return mldsaVerify('ML-DSA-65', Buffer.from(i.public_key, 'base64'), Buffer.from(i.payload, 'utf8'), Buffer.from(i.signature, 'base64'), { context: Buffer.from('riskrouter-pq-head|1', 'utf8') });
    case 'pq.key_id': return crypto.createHash('sha256').update(Buffer.from(i.public_key, 'base64')).digest('hex').slice(0, 16);
    case 'inference.model_digest': return inferenceModelDigest(i.manifest);
    case 'inference.nonce': return inferenceNonce(i.model_digest, i.input_digest);
    default: throw new Error(`unknown operation ${c.op}`);
  }
}

function attestationPayload(a) {
  return ['riskrouter-ledger-attestation', 'v1', String(a.as_of ?? ''), String(a.entries ?? ''), String(a.head_hash ?? '')].join('|');
}

/* ---------------------------------------------------------------- grade */

const same = (expect, got) => typeof expect === 'boolean' ? got === expect : typeof got === 'string' && got === expect;

/**
 * Compare answers with the cases. `answers` is the implementation's file:
 * { format, implementation: {name, version}, cases_digest, answers: {id: value} },
 * or simply {id: value}. An answer that is missing is a failure, not a skip:
 * a suite an implementation can pass by leaving cases out proves nothing.
 */
export function grade(casesDoc, answersDoc, implementation = {}) {
  const answers = answersDoc && typeof answersDoc === 'object' && answersDoc.answers && typeof answersDoc.answers === 'object'
    ? answersDoc.answers : answersDoc || {};
  const failed = [];
  for (const c of casesDoc.cases) {
    const got = answers[c.id];
    if (!same(c.expect, got)) failed.push({ id: c.id, op: c.op, expected: c.expect, got: got === undefined ? null : got });
  }
  const notes = [];
  if (answersDoc?.cases_digest && answersDoc.cases_digest !== casesDoc.cases_digest) {
    notes.push(`the answers were made for cases ${answersDoc.cases_digest.slice(0, 16)}…, not these (${casesDoc.cases_digest.slice(0, 16)}…)`);
  }
  const named = { ...(answersDoc?.implementation || {}), ...implementation };
  return {
    format: RESULT_FORMAT,
    vectors: casesDoc.vectors,
    cases_digest: casesDoc.cases_digest,
    implementation: { name: named.name || 'unnamed', version: named.version || null, language: named.language || null },
    graded_at: new Date().toISOString(),
    cases: casesDoc.cases.length,
    passed: casesDoc.cases.length - failed.length,
    failed,
    notes,
    conformant: failed.length === 0 && notes.length === 0,
    statement: failed.length === 0 && notes.length === 0
      ? `${named.name || 'This implementation'} answered all ${casesDoc.cases.length} cases of the RiskRouter evidence conformance suite (${casesDoc.vectors}) as the specification expects.`
      : `${named.name || 'This implementation'} does not conform: ${failed.length} of ${casesDoc.cases.length} cases differ from the specification.`
  };
}

/** Drive a command per case: the case as JSON on stdin, its answer on stdout. */
export function runCommand(casesDoc, command, { timeout = 20000 } = {}) {
  const answers = {};
  for (const c of casesDoc.cases) {
    const r = spawnSync(command, { shell: true, input: JSON.stringify(c), encoding: 'utf8', timeout });
    const out = (r.stdout || '').trim();
    let value;
    try {
      const parsed = JSON.parse(out);
      value = parsed && typeof parsed === 'object' && !Array.isArray(parsed) && 'output' in parsed ? parsed.output : parsed;
    } catch {
      value = out === 'true' ? true : out === 'false' ? false : out;
    }
    if (r.status !== 0 && value === '') value = `(exit ${r.status}${r.stderr ? ': ' + r.stderr.trim().slice(0, 200) : ''})`;
    answers[c.id] = value;
  }
  return { format: ANSWERS_FORMAT, cases_digest: casesDoc.cases_digest, answers };
}

/* ------------------------------------------------------------ artefacts */

function verifyP256(published, payload, signatureB64) {
  try {
    const key = crypto.createPublicKey({ key: published.public_key, format: 'jwk' });
    return crypto.verify('sha256', Buffer.from(payload, 'utf8'), { key, dsaEncoding: 'ieee-p1363' }, Buffer.from(String(signatureB64), 'base64'));
  } catch {
    return false;
  }
}

function checkSignature(ring, payload, signature, what) {
  if (!ring) return { skipped: `${what}: no key supplied (--key), signature not checked` };
  if (!signature) return { failed: `${what}: carries no signature` };
  if (signature.signed_payload && signature.signed_payload !== payload) return { failed: `${what}: the signature covers different content than the file claims` };
  const published = pickKey(ring, signature.key_id);
  if (!published) return { failed: `${what}: signed with key ${signature.key_id || '(unnamed)'}, which is not among the keys supplied` };
  return verifyP256(published, payload, signature.signature) ? { ok: `${what}: signature verifies (key ${published.key_id || '(unnamed)'})` }
    : { failed: `${what}: the signature does not verify against the key supplied` };
}

export async function verifyEvidenceProof(doc, savedHead) {
  const entry = doc.entry || {};
  let leaf;
  try { leaf = await leafHash(enc(leafString(entry))); } catch { return { intact: false, reason: 'the proof carries no complete entry' }; }
  if (entry.leaf_hash && entry.leaf_hash !== leaf) return { intact: false, reason: 'the entry does not produce the leaf hash it claims' };
  const head = savedHead || doc.head;
  if (!head) return { intact: false, reason: 'no head to check against' };
  if (Number(head.tree_size) !== Number(doc.tree_size)) return { intact: false, reason: `the proof is for tree_size ${doc.tree_size} but the head is for ${head.tree_size}` };
  const ok = await verifyInclusion(Number(entry.leaf_index), Number(head.tree_size), leaf, doc.audit_path || [], head.root_hash);
  if (!ok) return { intact: false, reason: 'the audit path does not lead from this entry to the head\'s root' };
  if (Number(entry.leaf_version) === 3) {
    // A signed leaf: the decision-maker's own signature is part of what "intact" means.
    if (!doc.signer_public_key) return { intact: false, reason: 'a v3 leaf, but the proof carries no signer_public_key' };
    if (!(await verifyClaim(entry, doc.signer_public_key))) return { intact: false, reason: 'the client signature does not verify over the claim payload with the signer\'s key' };
  }
  return { intact: true, leaf_index: Number(entry.leaf_index), tree_size: Number(head.tree_size), signed_by: entry.signer_key_id };
}

/**
 * Co-sealing (docs/co-sealing.md, settled 7 October 2026 with the repository
 * owner's decision): two parties who share a record and its salt each seal
 * the same digest as a signed (v3) entry under their own key. Both entries
 * intact, the same digest, two different signers and two different
 * distributors: the record is one both of them put their name to. When the
 * holder pins each party's public key (expected_signers), the entries must be
 * signed with exactly those keys.
 */
export const COSEAL_FORMAT = 'riskrouter-coseal|1';

async function checkCoseal(doc, ring) {
  const lines = [];
  const bundles = Array.isArray(doc.bundles) ? doc.bundles : [];
  if (bundles.length < 2) return [{ failed: 'co-seal: needs the bundles of at least two parties' }];
  const entries = [];
  for (const [i, b] of bundles.entries()) {
    for (const l of await checkArtefact(b, ring)) {
      const [k, v] = Object.entries(l)[0];
      lines.push({ [k]: `party ${i + 1}: ${v}` });
    }
    entries.push({ entry: b?.proof?.entry || {}, key: b?.proof?.signer_public_key });
  }
  const digests = new Set(entries.map((e) => e.entry.record_digest));
  lines.push(digests.size === 1 ? { ok: `co-seal: every party sealed the same record digest ${[...digests][0]?.slice(0, 16)}…` }
    : { failed: 'co-seal: the parties sealed different digests; this is not one record' });
  const unsigned = entries.filter((e) => Number(e.entry.leaf_version) !== 3).length;
  if (unsigned) lines.push({ failed: `co-seal: ${unsigned} entr${unsigned === 1 ? 'y is' : 'ies are'} not signed by its party (a v3 leaf is needed)` });
  const signers = new Set(entries.map((e) => e.entry.signer_key_id));
  const distributors = new Set(entries.map((e) => e.entry.distributor_id));
  if (!unsigned) {
    lines.push(signers.size === entries.length ? { ok: `co-seal: ${entries.length} different signers (${[...signers].join(', ')})` }
      : { failed: 'co-seal: one key signed more than one of the entries; that is not two parties' });
    lines.push(distributors.size === entries.length ? { ok: `co-seal: recorded by ${entries.length} different distributors` }
      : { failed: 'co-seal: the entries were recorded by the same distributor; that is not two parties' });
  }
  if (Array.isArray(doc.expected_signers)) {
    for (const [i, want] of doc.expected_signers.entries()) {
      const got = entries[i]?.key;
      const same = got && want && got.x === want.x && got.y === want.y && got.crv === want.crv;
      lines.push(same ? { ok: `co-seal: party ${i + 1} signed with the key you pinned for it` }
        : { failed: `co-seal: party ${i + 1} did not sign with the key you pinned for it` });
    }
  } else {
    lines.push({ skipped: 'co-seal: no expected_signers pinned; check each party\'s key against one it published itself' });
  }
  return lines;
}

/** One artefact, by the format it declares (a pack declares none, so by shape). */
export async function checkArtefact(doc, ring) {
  const lines = [];
  const push = (r) => { lines.push(r); return r; };
  const fmt = typeof doc?.format === 'string' ? doc.format : '';
  if (fmt.startsWith('riskrouter-ledger-export|')) {
    const r = verifyExport(doc);
    push(r.intact ? { ok: `export: ${r.entries ?? ''} entries chain to head ${String(r.head || '').slice(0, 16)}…`.replace('  ', ' ') } : { failed: `export: ${r.reason}` });
    push(checkSignature(ring, attestationPayload(doc.attestation || {}), doc.signature, 'export attestation'));
  } else if (fmt === 'riskrouter-entry-proof|v1') {
    const r = verifyEntryProof(doc);
    push(r.intact ? { ok: `entry proof: entry ${r.index} links to the head` } : { failed: `entry proof: ${r.reason}` });
    push(checkSignature(ring, attestationPayload(doc.attestation || {}), doc.signature, 'entry proof attestation'));
  } else if (fmt === 'riskrouter-evidence-proof|v2') {
    const r = await verifyEvidenceProof(doc);
    push(r.intact ? { ok: `evidence proof: entry ${r.leaf_index} is in the tree of size ${r.tree_size}${r.signed_by ? `, signed by ${r.signed_by}` : ''}` } : { failed: `evidence proof: ${r.reason}` });
    push(doc.head ? checkSignature(ring, headPayload(doc.head), doc.signature, 'evidence head') : { failed: 'evidence proof: carries no head' });
  } else if (fmt === TIMESTAMP_FORMAT) {
    // An RFC 3161 token on one of our heads (docs/legal-time.md). Notes are information, not checks.
    for (const l of verifyTimestampFile(doc, ring)) if (!l.note) push(l);
  } else if (fmt === BUNDLE_FORMAT) {
    // A record bundle: the record half, then the proof exactly as any evidence proof.
    for (const l of checkBundleRecord(doc)) push(l);
    const r = await verifyEvidenceProof(doc.proof || {});
    push(r.intact ? { ok: `evidence proof: entry ${r.leaf_index} is in the tree of size ${r.tree_size}${r.signed_by ? `, signed by ${r.signed_by}` : ''}` } : { failed: `evidence proof: ${r.reason}` });
    push(doc.proof?.head ? checkSignature(ring, headPayload(doc.proof.head), doc.proof.signature, 'evidence head') : { failed: 'evidence proof: carries no head' });
  } else if (fmt === DISCLOSURE_BUNDLE_FORMAT) {
    // Selective disclosure: the sealed commitment record, each field shown, then the proof.
    for (const l of checkDisclosure(doc)) push(l);
    const r = await verifyEvidenceProof(doc.proof || {});
    push(r.intact ? { ok: `evidence proof: entry ${r.leaf_index} is in the tree of size ${r.tree_size}${r.signed_by ? `, signed by ${r.signed_by}` : ''}` } : { failed: `evidence proof: ${r.reason}` });
    push(doc.proof?.head ? checkSignature(ring, headPayload(doc.proof.head), doc.proof.signature, 'evidence head') : { failed: 'evidence proof: carries no head' });
  } else if (fmt === CHAIN_FORMAT) {
    for (const l of (await verifyChainStatement(doc, ring)).lines) push(l);
  } else if (fmt === COMPLETENESS_FORMAT) {
    for (const l of await checkCompleteness(doc, ring)) push(l);
  } else if (fmt === BLIND_COMPLETENESS_FORMAT) {
    for (const l of await checkBlindCompleteness(doc, ring)) push(l);
  } else if (fmt === SPOT_CHECK_FORMAT) {
    for (const l of await checkSpotCheck(doc, ring)) push(l);
  } else if (fmt === COSEAL_FORMAT) {
    for (const l of await checkCoseal(doc, ring)) push(l);
  } else if (doc?.demands_and_needs && doc?.evidence_proof && doc?.quote_proof) {
    const dn = doc.demands_and_needs;
    let digest = null;
    try { digest = crypto.createHash('sha256').update(Buffer.concat([Buffer.from(dn.salt_hex, 'hex'), Buffer.from(dn.note, 'utf8')])).digest('hex'); } catch { /* reported below */ }
    push(digest && digest === doc.evidence_proof?.entry?.record_digest ? { ok: 'pack: the note and its salt produce the recorded digest' } : { failed: 'pack: the note and its salt do not produce the recorded digest' });
    for (const r of (await checkArtefact(doc.evidence_proof, ring))) push(r);
    for (const r of (await checkArtefact(doc.quote_proof, ring))) push(r);
  } else if (fmt === 'riskrouter-escrow-file|1') {
    // Escrow evidence (docs/escrow-and-parametric.md): releases against the terms they name.
    const pre = async (b, tag) => { for (const r of await checkArtefact(b, ring)) push(r.ok ? { ok: `${tag}: ${r.ok}` } : r.failed ? { failed: `${tag}: ${r.failed}` } : { skipped: `${tag}: ${r.skipped}` }); };
    await pre(doc.terms || {}, 'terms');
    const t = doc.terms?.record || {}, te = doc.terms?.proof?.entry || {};
    if (t.kind !== 'escrow.terms' || !Number.isSafeInteger(t.amount_cents)) push({ failed: 'escrow: the terms are not an escrow.terms record' });
    else {
      const rel = [...(doc.releases || [])].sort((a, b) => (a.proof?.entry?.leaf_index ?? 0) - (b.proof?.entry?.leaf_index ?? 0));
      let paid = 0, bad = false;
      for (const b of rel) {
        await pre(b, `release ${b.record?.record_id ?? '?'}`);
        const r = b.record || {}, e = b.proof?.entry || {};
        const why = r.kind !== 'escrow.release' ? 'is not an escrow.release'
          : r.escrow_ref !== t.escrow_ref ? 'is of another escrow'
            : r.terms_digest !== te.record_digest ? 'names other terms than these'
              : e.distributor_id !== te.distributor_id ? 'was sealed under another key than the terms'
                : !(e.leaf_index > te.leaf_index) ? 'was sealed before the terms'
                  : !Number.isSafeInteger(r.amount_cents) || r.amount_cents < 0 ? 'has no whole amount in cents' : null;
        if (why) { push({ failed: `escrow: release ${r.record_id ?? '?'} ${why}` }); bad = true; continue; }
        if (r.decision === 'released' || r.decision === 'returned') paid += r.amount_cents;
        if (paid > t.amount_cents) { push({ failed: `escrow: release ${r.record_id} takes the total paid out to ${paid} cents, more than the ${t.amount_cents} held` }); bad = true; }
        else push({ ok: `escrow: ${r.decision} ${r.amount_cents} cents ${r.to_party_ref ? `to ${r.to_party_ref} ` : ''}at leaf ${e.leaf_index}, by ${r.decided_by_ref}` });
      }
      if (!bad) push({ ok: `escrow ${t.escrow_ref}: ${rel.length} decision(s) on the terms sealed at leaf ${te.leaf_index}; ${paid} of ${t.amount_cents} ${t.currency} cents paid out, never more than held` });
      push({ skipped: 'escrow: that no decision was left out: check the escrow\'s completeness chain; and that a release met its conditions: that is the agent\'s judgement, and the evidence it names' });
    }
  } else if (fmt === 'riskrouter-parametric-file|1') {
    // Parametric triggers (docs/escrow-and-parametric.md): recompute the result from the sealed observations.
    const pre = async (b, tag) => { for (const r of await checkArtefact(b, ring)) push(r.ok ? { ok: `${tag}: ${r.ok}` } : r.failed ? { failed: `${tag}: ${r.failed}` } : { skipped: `${tag}: ${r.skipped}` }); };
    await pre(doc.terms || {}, 'terms');
    for (const o of doc.observations || []) await pre(o, `observation ${o.record?.record_id ?? '?'}`);
    await pre(doc.evaluation || {}, 'evaluation');
    const t = doc.terms?.record || {}, te = doc.terms?.proof?.entry || {};
    const ev = doc.evaluation?.record || {}, ee = doc.evaluation?.proof?.entry || {};
    const obs = new Map((doc.observations || []).map((b) => [b.proof?.entry?.record_digest, b]));
    const used = Array.isArray(ev.observation_digests) ? ev.observation_digests.map((d) => obs.get(d)) : [];
    const why = t.kind !== 'parametric.terms' ? 'the terms are not a parametric.terms record'
      : ev.kind !== 'parametric.evaluation' ? 'the evaluation is not a parametric.evaluation record'
        : ev.terms_digest !== te.record_digest || ev.policy_ref !== t.policy_ref ? 'the evaluation names other terms'
          : !used.length || used.some((b) => !b) ? 'an observation the evaluation used is not in the file'
            : used.some((b) => b.record.kind !== 'parametric.observation' || b.record.policy_ref !== t.policy_ref || b.record.index_ref !== t.index_ref || b.record.unit !== t.unit) ? 'an observation is of another policy, index or unit'
              : used.some((b) => b.record.observed_at < t.window_from || b.record.observed_at > t.window_to) ? 'an observation falls outside the terms\' window'
                : [doc.terms, ...used].some((b) => b.proof?.entry?.distributor_id !== ee.distributor_id) ? 'the records were sealed under different keys'
                  : !(te.leaf_index < ee.leaf_index) || used.some((b) => !(b.proof.entry.leaf_index < ee.leaf_index)) ? 'the terms or an observation were sealed after the evaluation'
                    : null;
    if (why) push({ failed: `parametric: ${why}` });
    else {
      const vals = used.map((b) => b.record.value);
      const value = t.aggregate === 'max' ? Math.max(...vals) : t.aggregate === 'min' ? Math.min(...vals) : vals.reduce((a, b) => a + b, 0);
      const triggered = t.op === 'ge' ? value >= t.threshold : value <= t.threshold;
      if (value !== ev.value || triggered !== ev.triggered) push({ failed: `parametric: the sealed observations give ${t.aggregate} ${value}, ${triggered ? 'triggered' : 'not triggered'}; the evaluation says ${ev.value}, ${ev.triggered ? 'triggered' : 'not triggered'}` });
      else push({ ok: `parametric ${t.policy_ref}: ${t.aggregate} of ${used.length} sealed observation(s) of ${t.index_ref} is ${value} ${t.unit}, ${t.op === 'ge' ? 'at least' : 'at most'} ${t.threshold}: ${triggered ? 'triggered' : 'not triggered'}, as the evaluation sealed at leaf ${ee.leaf_index} says` });
      push({ skipped: 'parametric: that each value is the one in its source: compare the raw data file with its source_digest' });
    }
  } else if (fmt === 'riskrouter-gate|1') {
    // Seal before act (docs/seal-before-act.md): an intent sealed before its outcome, under the same key.
    const i = doc.intent || {}, o = doc.outcome || {};
    for (const r of await checkArtefact(i, ring)) push({ ...r, ...(r.ok ? { ok: `intent: ${r.ok}` } : r.failed ? { failed: `intent: ${r.failed}` } : { skipped: `intent: ${r.skipped}` }) });
    for (const r of await checkArtefact(o, ring)) push({ ...r, ...(r.ok ? { ok: `outcome: ${r.ok}` } : r.failed ? { failed: `outcome: ${r.failed}` } : { skipped: `outcome: ${r.skipped}` }) });
    const ie = i.proof?.entry || {}, oe = o.proof?.entry || {};
    if (i.record?.kind !== 'ai.action-intent' || o.record?.kind !== 'ai.action-outcome') push({ failed: 'gate: the files are not an ai.action-intent and an ai.action-outcome' });
    else if (o.record.intent_digest !== ie.record_digest) push({ failed: 'gate: the outcome does not name this intent' });
    else if (o.record.action_id !== i.record.action_id) push({ failed: 'gate: the intent and the outcome are of different actions' });
    else if (ie.distributor_id !== oe.distributor_id) push({ failed: 'gate: the intent and the outcome were recorded under different keys' });
    else if (!(Number.isSafeInteger(ie.leaf_index) && Number.isSafeInteger(oe.leaf_index) && ie.leaf_index < oe.leaf_index)) push({ failed: 'gate: the outcome is not after the intent in the log' });
    else {
      push({ ok: `gate: action ${i.record.action_id} (${i.record.tool}) was sealed as intent at leaf ${ie.leaf_index}, ${ie.created_at}, before its outcome (${o.record.status}) at leaf ${oe.leaf_index}, ${oe.created_at}` });
      push({ skipped: 'gate: that no action was taken outside the gate, or that the tool received the arguments sealed: neither can a log show' });
    }
  } else if (fmt === WEIGHT_SPOT_FORMAT) {
    // Spot-checked weight tiles against a sealed commitment (docs/weight-spot-checks.md).
    const verifyHead = async (head, sig) => { try { const k = pickKey(ring, sig.key_id); return crypto.verify('sha256', Buffer.from(headPayload(head), 'utf8'), { key: crypto.createPublicKey({ key: k.public_key, format: 'jwk' }), dsaEncoding: 'ieee-p1363' }, Buffer.from(sig.signature, 'base64')); } catch { return false; } };
    for (const l of await checkWeightSpotCheck(doc, { ring, checkBundle: checkArtefact, verifyHead })) push(l);
  } else if (fmt === USAGE_REPORT_FORMAT) {
    // One source's RAG uses, none hidden (docs/rag-usage.md).
    for (const l of await checkUsageReport(doc, { ring })) push(l);
  } else if (fmt === BLIND_OPENING_FORMAT) {
    // A blind head's opening (docs/blind-witnessing.md); witness keys are the checker's to supply, not the file's.
    for (const l of await checkBlindOpening(doc, { ring })) push(l);
  } else if (fmt === CROP_PROOF_FORMAT) {
    // Tiles of a cropped image, matched to an image sealed tile by tile (docs/crop-provenance.md).
    for (const l of await checkCropProof(doc, { ring, checkBundle: checkArtefact })) push(l);
  } else if (fmt === HISTORY_FORMAT) {
    // One fixed-size receipt for a whole chain, checked against the holder's journal (docs/history-receipts.md).
    for (const l of await checkHistoryReceipt(doc, { ring })) push(l);
  } else if (fmt === RESTORE_DRILL_FORMAT) {
    // A restore drill's result, sealed the day it ran (docs/restore-drill-receipts.md).
    for (const l of await checkDrillReceipt(doc, { ring, checkBundle: checkArtefact })) push(l);
  } else if (fmt === LINEAGE_FORMAT) {
    // Mass balance across a supply chain, no quantity shown (docs/mass-balance.md).
    for (const l of await checkLineage(doc, { ring, checkBundle: checkArtefact })) push(l);
  } else if (fmt === GUARDRAIL_FORMAT) {
    // What a semantic guardrail computed, against what it sealed (docs/guardrails.md).
    for (const l of await checkGuardrail(doc, { ring, checkBundle: checkArtefact })) push(l);
  } else if (fmt === QUERY_DOSSIER_FORMAT) {
    // A supervisor's question answered over a whole chain, showing only the fields it needs (docs/query-dossier.md).
    for (const l of await checkDossier(doc, { ring, checkBundle: checkArtefact })) push(l);
  } else if (fmt === TENANT_EXIT_FORMAT) {
    // A tenant's whole history taken to a new provider (docs/tenant-exit.md); the continuation, if any, against the same keys.
    for (const l of await checkTenantExit(doc, { ring, continuationRing: ring, checkBundle: checkArtefact })) push(l);
  } else if (fmt === OVERSIGHT_FORMAT) {
    // Human oversight bound to a passkey (docs/signed-oversight.md).
    for (const l of await checkOversight(doc, { checkBundle: (b) => checkArtefact(b, ring) })) push(l);
  } else if (fmt === 'riskrouter-evidence-cosignature|v2' || fmt === 'riskrouter-evidence-consistency|v2') {
    push({ skipped: `${fmt}: needs the head or witness key the holder saved; check it with riskrouter_verify.py` });
  } else {
    push({ failed: `not a RiskRouter artefact this suite knows (format ${JSON.stringify(doc?.format ?? null)})` });
  }
  return lines;
}

export async function checkArtefacts(files, ring, implementation = {}) {
  const results = [];
  for (const file of files) {
    let doc;
    try { doc = JSON.parse(fs.readFileSync(file, 'utf8')); } catch (e) { results.push({ file, lines: [{ failed: `not JSON: ${e.message}` }] }); continue; }
    results.push({ file, lines: await checkArtefact(doc, ring) });
  }
  const all = results.flatMap((r) => r.lines);
  const failed = all.filter((l) => l.failed).length;
  const skipped = all.filter((l) => l.skipped).length;
  return {
    format: RESULT_FORMAT,
    mode: 'artefacts',
    implementation: { name: implementation.name || 'unnamed', version: implementation.version || null },
    graded_at: new Date().toISOString(),
    files: results,
    checks: all.length,
    passed: all.filter((l) => l.ok).length,
    failed,
    skipped,
    conformant: failed === 0 && all.length > 0,
    statement: failed === 0 && all.length > 0
      ? `Every artefact checked verifies with the reference verifiers${skipped ? ` (${skipped} signature check${skipped === 1 ? '' : 's'} skipped: no key supplied)` : ''}.`
      : 'At least one artefact does not verify.'
  };
}

/* ------------------------------------------------------------------ cli */

function expandFiles(args) {
  return args.flatMap((a) => fs.statSync(a).isDirectory()
    ? fs.readdirSync(a).filter((f) => f.endsWith('.json')).sort().map((f) => path.join(a, f)) : [a]);
}

function opt(args, name) {
  const i = args.indexOf(name);
  if (i === -1) return { value: undefined, rest: args };
  return { value: args[i + 1], rest: [...args.slice(0, i), ...args.slice(i + 2)] };
}

if (process.argv[1] && process.argv[1].endsWith('conformance.mjs')) {
  const [mode, ...argv] = process.argv.slice(2);
  const name = opt(argv, '--name'); const version = opt(name.rest, '--version'); const vectorsOpt = opt(version.rest, '--vectors');
  const command = opt(vectorsOpt.rest, '--command'); const keyOpt = opt(command.rest, '--key');
  const rest = keyOpt.rest;
  const implementation = Object.fromEntries(Object.entries({ name: name.value, version: version.value }).filter(([, v]) => v !== undefined));
  const out = (doc) => process.stdout.write(JSON.stringify(doc, null, 2) + '\n');
  const usage = () => {
    console.error('usage: node conformance.mjs cases | grade <answers.json> | run --command "<cmd>" | artefacts <file|dir>... [--key <file|dir>] | self   [--name <impl> --version <v>]');
    process.exit(2);
  };
  try {
    if (mode === 'cases') {
      out(buildCases(loadVectors(vectorsOpt.value)));
    } else if (mode === 'grade') {
      if (!rest[0]) usage();
      const result = grade(buildCases(loadVectors(vectorsOpt.value)), JSON.parse(fs.readFileSync(rest[0], 'utf8')), implementation);
      out(result); process.exit(result.conformant ? 0 : 1);
    } else if (mode === 'run') {
      if (!command.value) usage();
      const cases = buildCases(loadVectors(vectorsOpt.value));
      const result = grade(cases, runCommand(cases, command.value), implementation);
      out(result); process.exit(result.conformant ? 0 : 1);
    } else if (mode === 'self') {
      const cases = buildCases(loadVectors(vectorsOpt.value));
      const answers = {};
      for (const c of cases.cases) answers[c.id] = await referenceAnswer(c);
      const result = grade(cases, { format: ANSWERS_FORMAT, cases_digest: cases.cases_digest, answers }, { name: 'RiskRouter reference (tools/)', ...implementation });
      out(result); process.exit(result.conformant ? 0 : 1);
    } else if (mode === 'artefacts') {
      if (!rest.length) usage();
      const ring = keyOpt.value ? loadKeyring(keyOpt.value) : null;
      const result = await checkArtefacts(expandFiles(rest), ring, implementation);
      out(result); process.exit(result.conformant ? 0 : 1);
    } else {
      usage();
    }
  } catch (error) {
    console.error(`FAIL  ${error.message}`);
    process.exit(1);
  }
}
