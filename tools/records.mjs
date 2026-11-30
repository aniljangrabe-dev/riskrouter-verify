#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * Records for the evidence log: one canonical form, a salted digest, the
 * regime packs that say what to put in a record, and the bundle a firm hands
 * a supervisor. Design and reasoning: docs/regime-packs.md.
 *
 *   node records.mjs packs                                   list the packs and their kinds
 *   node records.mjs validate record.json                    check a record against its pack
 *   node records.mjs digest   record.json [--salt <hex>]     canonical form, salt and record_digest
 *   node records.mjs explain  record.json                    which articles each field is mapped to
 *   node records.mjs bundle   record.json --salt <hex> --proof proof.json   > bundle.json
 *   node records.mjs check    bundle.json [--key <key file or directory>]
 *   node records.mjs seal-fields record.json [--secret <hex>] [--salt <hex>]   seal one commitment per field
 *   node records.mjs disclose record.json --secret <hex> --salt <hex> --proof proof.json --fields a,b   > disclosure.json
 *   node records.mjs redact   record.json --secret <hex> --salt <hex> --proof proof.json --erase a,b    > redacted.json
 *
 *   --packs <dir>   where the pack files are (default: ./packs beside this file, then ../packs)
 *
 * The canonical form (frozen from the first published vectors):
 *
 *   record         a JSON object; keys ^[a-z][a-z0-9_]{0,63}$ at every level; values are strings
 *                  (valid Unicode), integers within ±(2^53 − 1), true, false, null, arrays and
 *                  objects, nested at most 32 deep. No fractions: money is integer cents.
 *   canonical      RFC 8785 (JSON Canonicalization Scheme) of the record
 *   record_digest  SHA-256(salt || UTF-8(canonical)), salt 16 to 64 random bytes as lowercase hex
 *
 * A pack says, per regime, which fields to record and which article each field
 * is mapped to. It is orientation, not legal advice: the pack links the text on
 * EUR-Lex, and whether an obligation applies or was met stays with the firm.
 *
 * Standard-library Node only, so this file can be copied anywhere and run.
 */
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';

export const BUNDLE_FORMAT = 'riskrouter-record-bundle|1';
export const PACK_FORMAT = 'riskrouter-regime-pack|1';
export const RECORD_KEY = /^[a-z][a-z0-9_]{0,63}$/;
export const KIND = /^[a-z0-9][a-z0-9.-]{0,39}$/;          // the log's own kind pattern
export const MAX_DEPTH = 32;
const SALT = /^(?:[0-9a-f]{2}){16,64}$/;
const LONE_SURROGATE = /[\ud800-\udbff](?![\udc00-\udfff])|(?<![\ud800-\udbff])[\udc00-\udfff]/;

export class RecordError extends Error {}

const isObject = (v) => v !== null && typeof v === 'object' && !Array.isArray(v) &&
  (Object.getPrototypeOf(v) === Object.prototype || Object.getPrototypeOf(v) === null);

function serialise(value, depth, where) {
  if (depth > MAX_DEPTH) throw new RecordError(`${where}: nested more than ${MAX_DEPTH} deep`);
  if (value === null) return 'null';
  if (value === true) return 'true';
  if (value === false) return 'false';
  if (typeof value === 'number') {
    // RFC 8785 prints numbers as ECMAScript does. Restricting them to safe
    // integers makes that the same digits in every language; -0 prints as 0.
    if (!Number.isSafeInteger(value)) {
      throw new RecordError(`${where}: numbers must be whole and within ±(2^53 − 1); write money as integer cents`);
    }
    return String(value);
  }
  if (typeof value === 'string') {
    if (LONE_SURROGATE.test(value)) throw new RecordError(`${where}: the string is not valid Unicode (a lone surrogate)`);
    return JSON.stringify(value);     // RFC 8785 §3.2.2.2 is exactly this
  }
  if (Array.isArray(value)) return `[${value.map((v, i) => serialise(v, depth + 1, `${where}[${i}]`)).join(',')}]`;
  if (isObject(value)) {
    const keys = Object.keys(value);
    for (const k of keys) {
      if (!RECORD_KEY.test(k)) throw new RecordError(`${where}: key ${JSON.stringify(k)} is not lower-case a-z, 0-9 and _ starting with a letter`);
    }
    // The key alphabet is ASCII, so UTF-16 order (RFC 8785 §3.2.3) is plain byte order.
    keys.sort();
    return `{${keys.map((k) => `${JSON.stringify(k)}:${serialise(value[k], depth + 1, `${where}.${k}`)}`).join(',')}}`;
  }
  throw new RecordError(`${where}: ${typeof value} is not a JSON value a record may hold`);
}

/** The canonical form of a record, or a RecordError saying why it is not one. */
export function canonicalRecord(record) {
  if (!isObject(record)) throw new RecordError('a record is a JSON object');
  return serialise(record, 1, '$');
}

/** True when the record has a canonical form. */
export function acceptableRecord(record) {
  try { canonicalRecord(record); return true; } catch (e) { if (e instanceof RecordError) return false; throw e; }
}

export function newSalt(bytes = 16) {
  return crypto.randomBytes(bytes).toString('hex');
}

/** SHA-256(salt || UTF-8(canonical)), lowercase hex. */
export function recordDigest(saltHex, record) {
  if (typeof saltHex !== 'string' || !SALT.test(saltHex)) {
    throw new RecordError('the salt is 16 to 64 bytes written as lowercase hex (32 to 128 characters)');
  }
  return crypto.createHash('sha256')
    .update(Buffer.concat([Buffer.from(saltHex, 'hex'), Buffer.from(canonicalRecord(record), 'utf8')]))
    .digest('hex');
}

/* ------------------------------------------------------------------ packs */

const HERE = path.dirname(fileURLToPath(import.meta.url));

/** Where the pack files are: an explicit directory, else ./packs beside this file, else ../packs. */
export function packsDir(explicit) {
  if (explicit) return explicit;
  for (const candidate of [path.join(HERE, 'packs'), path.join(HERE, '..', 'packs')]) {
    if (fs.existsSync(candidate)) return candidate;
  }
  return path.join(HERE, '..', 'packs');
}

/** Every pack in the directory, by id. */
export function loadPacks(dir = packsDir()) {
  const packs = new Map();
  if (!fs.existsSync(dir)) return packs;
  for (const f of fs.readdirSync(dir).filter((n) => n.endsWith('.json')).sort()) {
    const pack = JSON.parse(fs.readFileSync(path.join(dir, f), 'utf8'));
    if (pack.format !== PACK_FORMAT) continue;
    packs.set(pack.id, pack);
  }
  return packs;
}

// Every record carries these; a pack's kinds add their own fields.
export const COMMON_FIELDS = [
  { name: 'pack', type: 'string', required: true, description: 'The pack id.' },
  { name: 'pack_version', type: 'integer', required: true, description: 'The pack version.' },
  { name: 'kind', type: 'string', required: true, description: 'The kind; the same tag sent to the log.' },
  { name: 'record_id', type: 'reference', required: true, description: 'Your own id for this record.' },
  { name: 'supersedes', type: 'reference', required: false, description: 'The record_id of an earlier record this one corrects. The earlier record stays.' },
  // Completeness chains (docs/completeness.md): all three or none.
  { name: 'chain_tag', type: 'digest', required: false, description: 'The chain this record belongs to: 64 hex characters derived from a secret you keep, sent to the log beside the digest.' },
  { name: 'chain_seq', type: 'integer', min: 1, required: false, description: 'This record\'s position in its chain, from 1, sent to the log beside the digest.' },
  { name: 'chain_prev', type: 'digest', required: false, description: 'The record_digest of the record before it in the chain; 64 zeros for position 1.' }
];

const REFERENCE = /^[A-Za-z0-9][A-Za-z0-9._:/-]{0,127}$/;
const TIMESTAMP = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,6})?Z$/;
const DATE = /^\d{4}-\d{2}-\d{2}$/;
const DIGEST = /^[0-9a-f]{64}$/;
const TEXT_MAX = 20000;
export const FIELD_TYPES = ['reference', 'text', 'string', 'enum', 'integer', 'boolean', 'date', 'timestamp', 'digest', 'list'];

function realDate(s) {
  const [y, m, d] = s.slice(0, 10).split('-').map(Number);
  const t = new Date(Date.UTC(y, m - 1, d));
  return t.getUTCFullYear() === y && t.getUTCMonth() === m - 1 && t.getUTCDate() === d;
}

/** Why a value does not fit a field, or null when it does. */
export function fieldProblem(field, value) {
  switch (field.type) {
    case 'reference':
      // Your own ids. The alphabet has no space and no @, so a name or an email is refused here.
      return typeof value === 'string' && REFERENCE.test(value) ? null
        : 'must be your own reference: letters, digits and . _ : / - only, at most 128, no names or emails';
    case 'text':
      return typeof value === 'string' && value.length > 0 && value.length <= (field.max_length || TEXT_MAX) ? null
        : `must be text, 1 to ${field.max_length || TEXT_MAX} characters`;
    case 'string':
      return typeof value === 'string' && value.length > 0 && value.length <= (field.max_length || 200) && !/[\u0000-\u001f]/.test(value) ? null
        : `must be a single line of 1 to ${field.max_length || 200} characters`;
    case 'enum':
      return field.values.includes(value) ? null : `must be one of ${field.values.join(', ')}`;
    case 'integer':
      return Number.isSafeInteger(value) && (field.min === undefined || value >= field.min) && (field.max === undefined || value <= field.max) ? null
        : `must be a whole number${field.min !== undefined ? ` of at least ${field.min}` : ''}`;
    case 'boolean':
      return typeof value === 'boolean' ? null : 'must be true or false';
    case 'date':
      return typeof value === 'string' && DATE.test(value) && realDate(value) ? null : 'must be a date, YYYY-MM-DD';
    case 'timestamp':
      return typeof value === 'string' && TIMESTAMP.test(value) && realDate(value) ? null : 'must be a UTC time, YYYY-MM-DDTHH:MM:SS[.ffffff]Z';
    case 'digest':
      return typeof value === 'string' && DIGEST.test(value) ? null : 'must be a lowercase hex SHA-256';
    case 'list': {
      if (!Array.isArray(value) || value.length === 0) return 'must be a non-empty list';
      for (const [i, item] of value.entries()) {
        const p = fieldProblem(field.items, item);
        if (p) return `item ${i} ${p}`;
      }
      return null;
    }
    default:
      return `has an unknown type ${field.type}`;
  }
}

/**
 * A record against its pack: the common fields, the kind's own fields,
 * nothing else except x_ extensions. Returns { ok, errors, pack, kind }.
 */
export function validateRecord(record, packs = loadPacks()) {
  const errors = [];
  try { canonicalRecord(record); } catch (e) { return { ok: false, errors: [e.message] }; }
  const pack = packs.get(record.pack);
  if (!pack) return { ok: false, errors: [`no pack ${JSON.stringify(record.pack)}; known: ${[...packs.keys()].join(', ') || 'none'}`] };
  if (record.pack_version !== pack.version) errors.push(`pack_version is ${JSON.stringify(record.pack_version)}, this pack is version ${pack.version}`);
  const kind = pack.kinds.find((k) => k.kind === record.kind);
  if (!kind) return { ok: false, errors: [...errors, `pack ${pack.id} has no kind ${JSON.stringify(record.kind)}; its kinds: ${pack.kinds.map((k) => k.kind).join(', ')}`], pack };
  const fields = [...COMMON_FIELDS, ...kind.fields];
  for (const f of fields) {
    if (!(f.name in record)) { if (f.required) errors.push(`${f.name} is required`); continue; }
    if (['pack', 'pack_version', 'kind'].includes(f.name)) continue;
    const p = fieldProblem(f, record[f.name]);
    if (p) errors.push(`${f.name} ${p}`);
  }
  const chained = ['chain_tag', 'chain_seq', 'chain_prev'].filter((n) => n in record).length;
  if (chained !== 0 && chained !== 3) errors.push('chain_tag, chain_seq and chain_prev go together, or none of them');
  const known = new Set(fields.map((f) => f.name));
  for (const k of Object.keys(record)) {
    if (!known.has(k) && !k.startsWith('x_')) errors.push(`${k} is not a field of ${kind.kind}; your own fields start with x_`);
  }
  return { ok: errors.length === 0, errors, pack, kind };
}

/** For each field present in the record, the articles its pack maps it to. */
export function explainRecord(record, packs = loadPacks()) {
  const pack = packs.get(record.pack);
  const kind = pack?.kinds.find((k) => k.kind === record.kind);
  if (!kind) return null;
  const articles = new Map(pack.articles.map((a) => [a.id, a]));
  const instruments = new Map(pack.instruments.map((i) => [i.id, i]));
  const covered = new Map();
  for (const f of kind.fields) {
    if (!(f.name in record)) continue;
    for (const id of f.evidences || []) {
      if (!covered.has(id)) covered.set(id, []);
      covered.get(id).push(f.name);
    }
  }
  return {
    pack: pack.id, kind: kind.kind, title: kind.title,
    articles: [...covered.entries()].map(([id, fieldsHere]) => {
      const a = articles.get(id);
      const inst = instruments.get(a.instrument);
      return { id, ref: `${inst.name}, ${a.ref}`, source: inst.source, fields: fieldsHere };
    })
  };
}

/* ---------------------------------------------------------------- bundles */

/** What a firm hands a supervisor: the record, its salt, and the log's proof for its digest. */
export function makeBundle(record, saltHex, proof) {
  return { format: BUNDLE_FORMAT, record, salt_hex: saltHex, proof };
}

/**
 * The record half of a bundle: the canonical form exists, the digest recomputes
 * to the entry's record_digest, and the record's kind is the entry's kind. The
 * proof half (leaf, audit path, head, signatures) is checked by the verifiers,
 * as for any evidence proof. Returns lines of { ok | failed | skipped }.
 */
export function checkBundleRecord(bundle, packs = loadPacks()) {
  const lines = [];
  const entry = bundle?.proof?.entry || {};
  let digest;
  try {
    digest = recordDigest(bundle.salt_hex, bundle.record);
  } catch (e) {
    lines.push({ failed: `record: ${e.message}` });
    return lines;
  }
  lines.push(digest === entry.record_digest
    ? { ok: `record: the record and its salt produce the recorded digest ${digest.slice(0, 16)}…` }
    : { failed: 'record: the record and its salt do not produce the digest in the proof; the record is not the one recorded' });
  if (bundle.record.kind !== undefined || entry.kind !== undefined) {
    lines.push(bundle.record.kind === entry.kind
      ? { ok: `record: its kind ${entry.kind} is the kind recorded` }
      : { failed: `record: its kind ${JSON.stringify(bundle.record.kind)} is not the kind recorded, ${JSON.stringify(entry.kind)}` });
  }
  if (bundle.record.pack !== undefined) {
    const v = validateRecord(bundle.record, packs);
    lines.push(v.ok ? { ok: `record: fits pack ${v.pack.id} v${v.pack.version}, kind ${v.kind.kind}` }
      : v.pack ? { failed: `record: does not fit pack ${v.pack.id}: ${v.errors.join('; ')}` }
        : { skipped: `record: ${v.errors[0]}` });
  }
  return lines;
}

/* ---------------------------------------------------- selective disclosure */

/**
 * docs/selective-disclosure.md, settled 7 October 2026 with the repository
 * owner's decision. A firm seals a commitment record instead of the record:
 * one salted commitment per top-level field. Later it can show what one field
 * said, and prove it is the field sealed, without revealing the others.
 *
 *   field salt     HMAC-SHA256(secret, UTF-8("riskrouter-disclosable|1|" || name)), 32 bytes
 *   commitment     SHA-256(field salt || UTF-8(canonical({name: value})))
 *   sealed record  {"format": "riskrouter-disclosable|1", "kind": <the record's kind>, "fields": {name: commitment, ...}}
 *   record_digest  SHA-256(salt || UTF-8(canonical(sealed record))), exactly as for any record
 *
 * The secret never leaves the firm: each disclosure carries only the salts of
 * the fields it reveals, so a hidden field cannot be guessed from what is
 * shown. Field names are visible in the sealed record; values are not.
 * All of it is frozen from the first published vectors.
 */
export const DISCLOSABLE_FORMAT = 'riskrouter-disclosable|1';
export const DISCLOSURE_BUNDLE_FORMAT = 'riskrouter-disclosure-bundle|1';

export function fieldSalt(secretHex, name) {
  if (typeof secretHex !== 'string' || !SALT.test(secretHex)) {
    throw new RecordError('the disclosure secret is 16 to 64 bytes written as lowercase hex');
  }
  if (!RECORD_KEY.test(name)) throw new RecordError(`field ${JSON.stringify(name)} is not a record key`);
  return crypto.createHmac('sha256', Buffer.from(secretHex, 'hex')).update(`${DISCLOSABLE_FORMAT}|${name}`, 'utf8').digest('hex');
}

export function fieldCommitment(fieldSaltHex, name, value) {
  if (typeof fieldSaltHex !== 'string' || !/^[0-9a-f]{64}$/.test(fieldSaltHex)) throw new RecordError('a field salt is 32 bytes of lowercase hex');
  return crypto.createHash('sha256')
    .update(Buffer.concat([Buffer.from(fieldSaltHex, 'hex'), Buffer.from(canonicalRecord({ [name]: value }), 'utf8')]))
    .digest('hex');
}

/** The commitment record to seal in place of `record`: send recordDigest(salt, sealed) and its kind. */
export function sealedRecord(record, secretHex) {
  canonicalRecord(record);
  const fields = {};
  for (const name of Object.keys(record).sort()) fields[name] = fieldCommitment(fieldSalt(secretHex, name), name, record[name]);
  const sealed = { format: DISCLOSABLE_FORMAT, fields };
  if (typeof record.kind === 'string') sealed.kind = record.kind;
  return sealed;
}

/** A disclosure of the named fields: the sealed record, its salt, the log's proof, and each named field with its own salt. */
export function makeDisclosure(record, secretHex, saltHex, proof, names) {
  const disclosed = {};
  for (const name of names) {
    if (!(name in record)) throw new RecordError(`the record has no field ${JSON.stringify(name)}`);
    disclosed[name] = { value: record[name], field_salt_hex: fieldSalt(secretHex, name) };
  }
  return { format: DISCLOSURE_BUNDLE_FORMAT, record: sealedRecord(record, secretHex), salt_hex: saltHex, proof, disclosed };
}

/**
 * Verifiable redaction (docs/redaction.md): the erasure of some fields of a sealed record, keeping proof of the rest.
 * It is a disclosure of every field except the erased ones, so it is an ordinary riskrouter-disclosure-bundle|1 that
 * every verifier already checks: the kept fields are shown to be exactly what was sealed, and the erased ones remain
 * only as commitments. Once the firm destroys the erased values and the disclosure secret, nobody, the firm included,
 * can recover or re-prove an erased value; the log and the rest of the chain are untouched.
 */
export function makeRedaction(record, secretHex, saltHex, proof, erase) {
  const gone = [...new Set(erase)];
  if (gone.length === 0) throw new RecordError('name at least one field to erase');
  for (const name of gone) if (!(name in record)) throw new RecordError(`the record has no field ${JSON.stringify(name)}`);
  const kept = Object.keys(record).filter((n) => !gone.includes(n));
  if (kept.length === 0) throw new RecordError('every field would be erased: delete the record, its salt and the secret instead; the digest in the log then points to nothing anyone can recover');
  return makeDisclosure(record, secretHex, saltHex, proof, kept);
}

/** The record half of a disclosure: the sealed record's digest, its shape, and every disclosed field against its commitment. */
export function checkDisclosure(bundle) {
  const lines = [];
  const sealed = bundle?.record;
  const shapeOk = isObject(sealed) && sealed.format === DISCLOSABLE_FORMAT && isObject(sealed.fields) &&
    Object.keys(sealed).every((k) => ['format', 'kind', 'fields'].includes(k)) &&
    Object.entries(sealed.fields).every(([k, c]) => RECORD_KEY.test(k) && typeof c === 'string' && DIGEST.test(c));
  if (!shapeOk) return [{ failed: `disclosure: the sealed record is not a ${DISCLOSABLE_FORMAT} commitment record` }];
  for (const l of checkBundleRecord({ ...bundle, record: sealed })) lines.push(l);
  const disclosed = isObject(bundle.disclosed) ? bundle.disclosed : {};
  const names = Object.keys(disclosed);
  if (names.length === 0) lines.push({ failed: 'disclosure: discloses no field' });
  for (const name of names) {
    const d = disclosed[name];
    let c = null;
    try { c = fieldCommitment(d?.field_salt_hex, name, d?.value); } catch (e) { lines.push({ failed: `disclosure: ${name}: ${e.message}` }); continue; }
    lines.push(sealed.fields[name] === undefined ? { failed: `disclosure: ${name} is not a field of the sealed record` }
      : c === sealed.fields[name] ? { ok: `disclosure: ${name} = ${JSON.stringify(d.value).slice(0, 80)} is the value sealed` }
        : { failed: `disclosure: ${name}: the value and its salt do not produce the sealed commitment; this is not what was sealed` });
  }
  const hidden = Object.keys(sealed.fields).filter((n) => !names.includes(n));
  if (hidden.length) lines.push({ ok: `disclosure: ${hidden.length} other field${hidden.length === 1 ? '' : 's'} stay sealed (${hidden.join(', ')})` });
  return lines;
}

/* ---------------------------------------------------- verifiable inference */

/*
 * docs/verifiable-inference.md, 29 November 2026. Two frozen strings:
 *   model digest  SHA-256(UTF-8("riskrouter-inference-model|1\n" || for each file sorted by the UTF-8 bytes of its name: "<sha256> <name>\n"))
 *   nonce         SHA-256(UTF-8("riskrouter-inference-nonce|1|" || model_digest || "|" || input_digest))
 */
export const INFERENCE_MODEL_FORMAT = 'riskrouter-inference-model|1';
export const INFERENCE_NONCE_FORMAT = 'riskrouter-inference-nonce|1';

/** The model digest from a manifest of the weight files: [{ name, sha256 }], in any order. */
export function inferenceModelDigest(manifest) {
  if (!Array.isArray(manifest) || manifest.length === 0) throw new RecordError('the manifest names at least one file');
  const names = new Set();
  for (const f of manifest) {
    if (typeof f?.name !== 'string' || !f.name || /[\n\r]/.test(f.name) || !DIGEST.test(f?.sha256 || '')) {
      throw new RecordError('each manifest entry is { name, sha256 }: a name without line breaks and a 64-hex digest');
    }
    if (names.has(f.name)) throw new RecordError(`${f.name} is named twice`);
    names.add(f.name);
  }
  const lines = [...manifest].sort((a, b) => Buffer.compare(Buffer.from(a.name, 'utf8'), Buffer.from(b.name, 'utf8'))).map((f) => `${f.sha256} ${f.name}\n`);
  return crypto.createHash('sha256').update(`${INFERENCE_MODEL_FORMAT}\n${lines.join('')}`, 'utf8').digest('hex');
}

/** The nonce an attestation for this call is requested with. */
export function inferenceNonce(modelDigestHex, inputDigestHex) {
  if (!DIGEST.test(modelDigestHex || '') || !DIGEST.test(inputDigestHex || '')) throw new RecordError('the model and input digests are 64 lowercase hex characters');
  return crypto.createHash('sha256').update(`${INFERENCE_NONCE_FORMAT}|${modelDigestHex}|${inputDigestHex}`, 'utf8').digest('hex');
}

/* -------------------------------------------------------------------- cli */

function opt(args, name) {
  const i = args.indexOf(name);
  if (i === -1) return { value: undefined, rest: args };
  return { value: args[i + 1], rest: [...args.slice(0, i), ...args.slice(i + 2)] };
}

// Run as a function, not with top-level await: `check` imports conformance.mjs,
// which imports this module, and a module still awaiting at top level would
// never finish evaluating for that import to complete.
async function main() {
  const [mode, ...argv] = process.argv.slice(2);
  const packsOpt = opt(argv, '--packs'); const saltOpt = opt(packsOpt.rest, '--salt');
  const proofOpt = opt(saltOpt.rest, '--proof'); const keyOpt = opt(proofOpt.rest, '--key');
  const secretOpt = opt(keyOpt.rest, '--secret'); const fieldsOpt = opt(secretOpt.rest, '--fields');
  const eraseOpt = opt(fieldsOpt.rest, '--erase');
  const [file] = eraseOpt.rest;
  const packs = loadPacks(packsDir(packsOpt.value));
  const read = (f) => JSON.parse(fs.readFileSync(f, 'utf8'));
  const out = (doc) => process.stdout.write(JSON.stringify(doc, null, 2) + '\n');
  const usage = () => {
    console.error('usage: node records.mjs packs | validate <record.json> | digest <record.json> [--salt hex] | explain <record.json>\n' +
      '                       | bundle <record.json> --salt <hex> --proof <proof.json> | check <bundle.json> [--key <file|dir>]\n' +
      '                       | seal-fields <record.json> [--secret hex] [--salt hex]\n' +
      '                       | disclose <record.json> --secret <hex> --salt <hex> --proof <proof.json> --fields a,b\n' +
      '                       | redact <record.json> --secret <hex> --salt <hex> --proof <proof.json> --erase a,b   [--packs <dir>]');
    process.exit(2);
  };
  try {
    if (mode === 'packs') {
      for (const p of packs.values()) {
        console.log(`${p.id} v${p.version}  ${p.title}`);
        for (const k of p.kinds) console.log(`  ${k.kind.padEnd(30)} ${k.title}`);
      }
    } else if (mode === 'validate') {
      if (!file) usage();
      const v = validateRecord(read(file), packs);
      console.log(v.ok ? `OK    fits pack ${v.pack.id} v${v.pack.version}, kind ${v.kind.kind}` : v.errors.map((e) => `FAIL  ${e}`).join('\n'));
      process.exit(v.ok ? 0 : 1);
    } else if (mode === 'digest') {
      if (!file) usage();
      const record = read(file);
      const salt = saltOpt.value || newSalt();
      out({ kind: record.kind ?? null, salt_hex: salt, record_digest: recordDigest(salt, record), canonical: canonicalRecord(record),
        keep: 'Keep the record and the salt. Send only record_digest and kind to POST /api/v2/evidence.' });
    } else if (mode === 'explain') {
      if (!file) usage();
      const e = explainRecord(read(file), packs);
      if (!e) { console.log('FAIL  the record names no pack and kind this directory knows'); process.exit(1); }
      console.log(`${e.pack} / ${e.kind}: ${e.title}`);
      for (const a of e.articles) console.log(`  ${a.ref}\n      mapped from: ${a.fields.join(', ')}\n      text: ${a.source}`);
      console.log('Orientation, not legal advice: whether an obligation applies or was met is yours and your supervisor\'s to decide.');
    } else if (mode === 'bundle') {
      if (!file || !saltOpt.value || !proofOpt.value) usage();
      const bundle = makeBundle(read(file), saltOpt.value, read(proofOpt.value));
      const lines = checkBundleRecord(bundle, packs);
      for (const l of lines) console.error(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
      if (lines.some((l) => l.failed)) process.exit(1);
      out(bundle);
    } else if (mode === 'seal-fields') {
      if (!file) usage();
      const record = read(file);
      const secret = secretOpt.value || newSalt(32);
      const salt = saltOpt.value || newSalt();
      const sealed = sealedRecord(record, secret);
      out({ kind: sealed.kind ?? null, salt_hex: salt, secret_hex: secret, record_digest: recordDigest(salt, sealed), sealed_record: sealed,
        keep: 'Keep the record, the salt and the secret, and never share the secret. Send only record_digest and kind to POST /api/v2/evidence.' });
    } else if (mode === 'disclose') {
      if (!file || !secretOpt.value || !saltOpt.value || !proofOpt.value || !fieldsOpt.value) usage();
      const bundle = makeDisclosure(read(file), secretOpt.value, saltOpt.value, read(proofOpt.value), fieldsOpt.value.split(',').map((s) => s.trim()).filter(Boolean));
      const lines = checkDisclosure(bundle);
      for (const l of lines) console.error(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
      if (lines.some((l) => l.failed)) process.exit(1);
      out(bundle);
    } else if (mode === 'redact') {
      if (!file || !secretOpt.value || !saltOpt.value || !proofOpt.value || !eraseOpt.value) usage();
      const record = read(file);
      const erase = eraseOpt.value.split(',').map((x) => x.trim()).filter(Boolean);
      const bundle = makeRedaction(record, secretOpt.value, saltOpt.value, read(proofOpt.value), erase);
      const lines = checkDisclosure(bundle);
      for (const l of lines) console.error(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
      if (lines.some((l) => l.failed)) process.exit(1);
      console.error(`\nKeep this redacted bundle in place of the record. Then destroy, in every copy and backup: the record file,\n` +
        `the erased values (${erase.join(', ')}) and the disclosure secret. Until the secret is destroyed, the erasure can be undone.\n` +
        `To record the erasure itself, seal a gdpr.erasure record (pack gdpr-accountability) listing ${recordDigest(saltOpt.value, sealedRecord(record, secretOpt.value))}\n` +
        'in erased_record_digests.');
      out(bundle);
    } else if (mode === 'check') {
      if (!file) usage();
      const { checkArtefacts } = await import('./conformance.mjs');
      const { loadKeyring } = await import('./keyring.mjs');
      const result = await checkArtefacts([file], keyOpt.value ? loadKeyring(keyOpt.value) : null);
      for (const l of result.files[0].lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
      const e = explainRecord(read(file).record || {}, packs);
      if (e && !result.failed) {
        console.log(`\nThe record's fields are mapped by pack ${e.pack} to:`);
        for (const a of e.articles) console.log(`  ${a.ref}  (${a.fields.join(', ')})`);
        console.log('Orientation, not legal advice: whether an obligation applies or was met is yours and your supervisor\'s to decide.');
      }
      process.exit(result.conformant ? 0 : 1);
    } else {
      usage();
    }
  } catch (error) {
    console.error(`FAIL  ${error.message}`);
    process.exit(1);
  }
}

if (process.argv[1] && process.argv[1].endsWith('records.mjs')) main();
