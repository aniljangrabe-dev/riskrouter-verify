#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * oversight: human oversight bound to a passkey (docs/signed-oversight.md; AI Act Article 14(4)(d)).
 *
 * A person reviewing an AI system's output approves, overrides or stops it with a passkey (WebAuthn / FIDO2). The
 * challenge the authenticator signs is derived from the sealed decision itself, the person's reference and what they
 * did, so the signature cannot be moved to another decision or turned into another verdict:
 *
 *   challenge = SHA-256( UTF-8( "riskrouter-oversight|1|" + decision_digest + "|" + overseer_ref + "|" + action ) )
 *
 * Three sealed records make the evidence: an `ai.overseer-key` enrolment (whose passkey belongs to which reference),
 * the `ai.decision` (or any sealed record) the person saw, and an `ai.signed-oversight` carrying the digest of the
 * assertion. A `riskrouter-oversight|1` file holds their bundles, the assertion and the public key, and this module
 * checks it offline:
 *
 *   - each bundle against the log; all three sealed under one key; the enrolment and the decision before the oversight;
 *   - the key is the one enrolled (RFC 7638 thumbprint), for the same reference;
 *   - the assertion: clientDataJSON type webauthn.get, our challenge, the expected origin; authenticator data for the
 *     relying party (SHA-256 of rp_id), user present AND user verified; the ES256 signature over
 *     authenticatorData || SHA-256(clientDataJSON) with the enrolled key; the digest the record sealed;
 *   - the time between the decision's seal and the oversight's seal, by the log's clock.
 *
 * It never says the person read or understood the output, that the authenticator is a genuine device (attestation is
 * not checked), or that nobody else held it.
 *
 *   node tools/oversight.mjs check <oversight.json> [--key <log keys>] [--min-seconds N]
 */
import fs from 'node:fs';
import crypto from 'node:crypto';

export const FORMAT = 'riskrouter-oversight|1';
export const CHALLENGE_PREFIX = 'riskrouter-oversight|1|';
export const ASSERTION_PREFIX = 'riskrouter-oversight-assertion|1|';
export const ACTIONS = ['confirmed', 'overridden', 'reversed', 'not-used', 'stopped'];
const b64u = (b) => Buffer.from(b).toString('base64url');
const unb64u = (s) => Buffer.from(String(s || ''), 'base64url');
const sha = (b) => crypto.createHash('sha256').update(b).digest();

/** The 32 bytes the authenticator signs over, for this decision, this person and this action. */
export function challenge(decisionDigest, overseerRef, action) {
  if (!/^[0-9a-f]{64}$/.test(decisionDigest)) throw new Error('decision_digest is a lowercase SHA-256');
  if (!ACTIONS.includes(action)) throw new Error(`action is one of ${ACTIONS.join(', ')}`);
  return sha(Buffer.from(`${CHALLENGE_PREFIX}${decisionDigest}|${overseerRef}|${action}`, 'utf8'));
}
/** RFC 7638 thumbprint of an EC P-256 JWK, base64url. */
export function thumbprint(jwk) {
  if (jwk?.kty !== 'EC' || jwk.crv !== 'P-256') throw new Error('the key is not an EC P-256 JWK');
  return b64u(sha(Buffer.from(`{"crv":"P-256","kty":"EC","x":"${jwk.x}","y":"${jwk.y}"}`, 'utf8')));
}
/** The digest a signed-oversight record seals for an assertion. */
export function assertionDigest(a) {
  return sha(Buffer.from(`${ASSERTION_PREFIX}${a.authenticator_data}|${a.client_data_json}|${a.signature}`, 'utf8')).toString('hex');
}
export const credentialRef = (credentialId) => sha(unb64u(credentialId)).toString('hex');

/**
 * Verify a WebAuthn assertion for a challenge. a: { authenticator_data, client_data_json, signature } in base64url;
 * jwk: the credential's public key; rpId, origin: what the relying party expects. Returns { ok, reason?, sign_count }.
 */
export function verifyAssertion(a, jwk, { challenge: want, rpId, origin }) {
  let cd;
  try { cd = JSON.parse(unb64u(a.client_data_json).toString('utf8')); } catch { return { ok: false, reason: 'clientDataJSON is not JSON' }; }
  if (cd.type !== 'webauthn.get') return { ok: false, reason: `clientDataJSON type is ${cd.type}, not webauthn.get` };
  if (cd.challenge !== b64u(want)) return { ok: false, reason: 'the passkey signed another challenge: another decision, person or action' };
  if (cd.origin !== origin) return { ok: false, reason: `signed on ${cd.origin}, not ${origin}` };
  if (cd.crossOrigin === true) return { ok: false, reason: 'signed in a cross-origin frame' };
  const ad = unb64u(a.authenticator_data);
  if (ad.length < 37) return { ok: false, reason: 'the authenticator data is too short' };
  if (!ad.subarray(0, 32).equals(sha(Buffer.from(rpId, 'utf8')))) return { ok: false, reason: `the authenticator data is for another relying party than ${rpId}` };
  const flags = ad[32];
  if (!(flags & 0x01)) return { ok: false, reason: 'the user was not present (UP flag not set)' };
  if (!(flags & 0x04)) return { ok: false, reason: 'the user was not verified (UV flag not set): no PIN or biometric was asked' };
  let key;
  try { key = crypto.createPublicKey({ key: { kty: 'EC', crv: 'P-256', x: jwk.x, y: jwk.y }, format: 'jwk' }); } catch { return { ok: false, reason: 'the public key cannot be read' }; }
  const signed = Buffer.concat([ad, sha(unb64u(a.client_data_json))]);
  let ok = false;
  try { ok = crypto.verify('sha256', signed, key, unb64u(a.signature)); } catch { ok = false; }
  if (!ok) return { ok: false, reason: 'the assertion\'s signature does not verify with the enrolled key' };
  return { ok: true, sign_count: ad.readUInt32BE(33), user_verified: true };
}

/**
 * Check a riskrouter-oversight|1 file. checkBundle(bundle) -> lines (against the log). Lines of { ok | failed | skipped }.
 */
export async function checkOversight(doc, { checkBundle, minSeconds = 0 } = {}) {
  const lines = [];
  const fail = (m) => [...lines, { failed: `oversight: ${m}` }];
  if (doc?.format !== FORMAT) return [{ failed: `not a ${FORMAT} file` }];
  for (const [name, b] of [['enrolment', doc.enrolment], ['decision', doc.decision], ['oversight', doc.oversight]]) {
    if (!b?.record || !b?.proof) return fail(`the ${name} bundle is missing`);
    if (checkBundle) for (const l of await checkBundle(b)) lines.push(l.ok ? { ok: `${name}: ${l.ok}` } : l.failed ? { failed: `${name}: ${l.failed}` } : { skipped: `${name}: ${l.skipped}` });
  }
  if (lines.some((l) => l.failed)) return lines;
  const en = doc.enrolment.record, ov = doc.oversight.record;
  const ee = doc.enrolment.proof.entry || {}, de = doc.decision.proof.entry || {}, oe = doc.oversight.proof.entry || {};
  if (en.kind !== 'ai.overseer-key') return fail('the enrolment is not an ai.overseer-key record');
  if (ov.kind !== 'ai.signed-oversight') return fail('the oversight is not an ai.signed-oversight record');
  if (ov.decision_digest !== de.record_digest) return fail('the oversight names another decision');
  if (ov.overseer_ref !== en.overseer_ref || ov.credential_ref !== en.credential_ref) return fail('the oversight was signed with a passkey enrolled for someone else');
  if (en.revoked === true) return fail('the enrolment record is a revocation');
  if (ee.distributor_id !== oe.distributor_id || de.distributor_id !== oe.distributor_id) return fail('the records were sealed under different keys');
  if (!(ee.leaf_index < oe.leaf_index)) return fail('the passkey was enrolled after the oversight was sealed');
  if (!(de.leaf_index < oe.leaf_index)) return fail('the decision was sealed after the oversight');
  let tp;
  try { tp = thumbprint(doc.public_key); } catch (e) { return fail(e.message); }
  if (tp !== en.key_thumbprint) return fail('the public key in the file is not the one enrolled');
  if (credentialRef(doc.assertion?.credential_id) !== en.credential_ref) return fail('the assertion names another credential');
  if (assertionDigest(doc.assertion || {}) !== ov.assertion_digest) return fail('the assertion is not the one sealed');
  let want;
  try { want = challenge(ov.decision_digest, ov.overseer_ref, ov.action); } catch (e) { return fail(e.message); }
  const v = verifyAssertion(doc.assertion, doc.public_key, { challenge: want, rpId: ov.rp_id, origin: ov.origin });
  if (!v.ok) return fail(v.reason);
  const seconds = Math.round((Date.parse(oe.created_at) - Date.parse(de.created_at)) / 1000);
  if (!(seconds >= minSeconds)) return fail(`${seconds} s between the decision's seal and the oversight's, less than the ${minSeconds} s asked for`);
  lines.push({ ok: `oversight: ${ov.overseer_ref} ${ov.action} decision ${ov.decision_digest.slice(0, 12)}… with the passkey enrolled at leaf ${ee.leaf_index}, user verified, on ${ov.origin}; sealed at leaf ${oe.leaf_index}, ${seconds} s after the decision was sealed (the log's clock)` });
  lines.push({ skipped: 'oversight: that the person read or understood the output, that the authenticator is a genuine device (no attestation), or that nobody else held it' });
  return lines;
}

// Not awaited at the top level: conformance.mjs imports this module, so the CLI's import of it must wait until
// this module has finished evaluating, or the cycle never settles (Node exits with code 13).
if (process.argv[1] && process.argv[1].endsWith('oversight.mjs')) (async () => {
  const [cmd, file, ...rest] = process.argv.slice(2);
  const opt = (n) => { const i = rest.indexOf(n); return i === -1 ? undefined : rest[i + 1]; };
  if (cmd === 'check' && file) {
    const { checkArtefact } = await import('./conformance.mjs');
    const ring = opt('--key') ? (await import('./keyring.mjs')).loadKeyring(opt('--key')) : null;
    const lines = await checkOversight(JSON.parse(fs.readFileSync(file, 'utf8')), { checkBundle: (b) => checkArtefact(b, ring), minSeconds: Number(opt('--min-seconds') || 0) });
    for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
    process.exit(lines.some((l) => l.failed) ? 1 : 0);
  } else {
    console.error('usage: node tools/oversight.mjs check <oversight.json> [--key <log keys>] [--min-seconds N]');
    process.exit(2);
  }
})();
