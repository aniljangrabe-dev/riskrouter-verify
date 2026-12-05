// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * The witness, as one portable core. docs/witness-network.md.
 *
 * WebCrypto only, no Node APIs, so the same code runs as a Cloudflare Worker
 * (witness/worker.js), as a command (witness/node.mjs) and in GitHub Actions.
 *
 * One round, for every log the witness follows: fetch the current signed head,
 * check the log's signature with a key the witness has pinned, and if the log
 * has grown since the head it saved, check a consistency proof against the
 * root IT saved, never one the log supplies. Only if every check passes does
 * it co-sign, with its own key, in the existing format:
 *
 *   riskrouter-evidence-cosign|v2|witness_id|tree_size|root_hash|cosigned_at
 *
 * If a log contradicts a head the witness saw, the witness stops co-signing
 * that log for good, and keeps both signed heads where anyone can read them.
 *
 * Storage is a small interface, get(path) and put(path, value), whose paths
 * are the paths the witness publishes:
 *
 *   cosignatures/<log>/latest.json   the latest cosignature of that log
 *   alarms/<log>.json                the evidence, if the log was caught rewriting history
 *   state/<log>.json                 the last head it saw (private working state)
 *   pinned/<log>.json                the log's keys, pinned on first sight
 *   gossip/<log>.json                how its view of the log compared with its peers' (when peers are configured)
 *   logs.json                        which logs it witnesses
 *
 * Gossip (docs/witness-network.md, "Gossip between witnesses"). A log that shows one history to one witness and
 * another to a second can fool each of them alone. So, in its own round and never on a request, a witness may read
 * the latest cosignature each configured peer publishes for a log it follows, check the peer's signature with the
 * peer's key (configured, never offered) and the head's signature with the log's pinned key, and compare: the same
 * size with another root, or a larger head the log cannot prove consistent with the smaller, is a split view and
 * raises the same alarm, with both log-signed heads as evidence. A peer whose cosignature or head does not verify is
 * ignored, never believed: a peer cannot frame a log with a head the log did not sign.
 *
 * Blind logs (docs/blind-witnessing.md). A log configured with "blind": true is witnessed by its blind heads alone:
 * for each epoch, a commitment to its head that shows nothing of its size, root or timing, signed by the log. The
 * witness checks the log's signature, keeps each epoch's commitment (never overwritten), cosigns it
 * (riskrouter-blind-cosign|1|witness_id|origin|epoch|commitment|cosigned_at) and publishes the cosignature at
 * blind/<log>/latest.json and blind/<log>/epoch-<n>.json. Gossip compares commitments epoch by epoch: two different
 * commitments for one epoch, both signed by the log, raise the alarm. Peers learn only epochs and commitments. What a
 * witness cannot check blind is that each epoch's head extends the last: whoever is given the openings checks that.
 */
import { verifyConsistency, headPayload, blindHeadPayload, blindCosignPayload, BLIND_HEAD_FORMAT } from '../tools/merkle.mjs';

export const COSIGNATURE_FORMAT = 'riskrouter-evidence-cosignature|v2';
export const LOG_ID = /^[a-z0-9][a-z0-9-]{1,39}$/;

export function cosignPayload({ witness_id, tree_size, root_hash, cosigned_at }) {
  return ['riskrouter-evidence-cosign', 'v2', witness_id, String(tree_size), root_hash, cosigned_at].join('|');
}

const bytesToB64 = (bytes) => { let s = ''; for (const b of new Uint8Array(bytes)) s += String.fromCharCode(b); return btoa(s); };
const b64ToBytes = (b64) => Uint8Array.from(atob(String(b64)), (c) => c.charCodeAt(0));
const hex = (buf) => [...new Uint8Array(buf)].map((b) => b.toString(16).padStart(2, '0')).join('');
const P256 = { name: 'ECDSA', namedCurve: 'P-256' };

/** A witness id: the first 16 hex characters of SHA-256 over JSON [x, y], as tools/witness.mjs derives it. */
export async function witnessIdOf(jwk) {
  return hex(await crypto.subtle.digest('SHA-256', new TextEncoder().encode(JSON.stringify([jwk.x, jwk.y])))).slice(0, 16);
}

/** The witness's own key, from its PKCS#8 private half (base64). Signs cosignature payloads, raw r||s. */
export async function loadSigner(pkcs8B64) {
  const der = b64ToBytes(pkcs8B64);
  const jwk = await crypto.subtle.exportKey('jwk', await crypto.subtle.importKey('pkcs8', der, P256, true, ['sign']));
  const key = await crypto.subtle.importKey('pkcs8', der, P256, false, ['sign']);
  const public_key = { kty: 'EC', crv: 'P-256', x: jwk.x, y: jwk.y };
  return {
    public_key,
    witness_id: await witnessIdOf(public_key),
    async sign(payload) {
      return bytesToB64(await crypto.subtle.sign({ name: 'ECDSA', hash: 'SHA-256' }, key, new TextEncoder().encode(payload)));
    }
  };
}

/** A new witness key: the private half to keep secret, the public half to publish. */
export async function newWitnessKey(name) {
  const pair = await crypto.subtle.generateKey(P256, true, ['sign', 'verify']);
  const jwk = await crypto.subtle.exportKey('jwk', pair.publicKey);
  const public_key = { kty: 'EC', crv: 'P-256', x: jwk.x, y: jwk.y };
  return {
    private_pkcs8_b64: bytesToB64(await crypto.subtle.exportKey('pkcs8', pair.privateKey)),
    published: { witness_id: await witnessIdOf(public_key), name, algorithm: 'ECDSA_P256_SHA256', public_key }
  };
}

async function verifyP256(jwk, payload, signatureB64) {
  try {
    const key = await crypto.subtle.importKey('jwk', { kty: 'EC', crv: 'P-256', x: jwk.x, y: jwk.y }, P256, false, ['verify']);
    return await crypto.subtle.verify({ name: 'ECDSA', hash: 'SHA-256' }, key, b64ToBytes(signatureB64), new TextEncoder().encode(payload));
  } catch {
    return false;
  }
}

/** The log's signature on a head, rebuilt from the head itself, with one of the log's keys. */
export async function verifyHead(body, keys) {
  if (!body?.head || !body?.signature?.signature) return { ok: false, reason: 'the head carries no signature' };
  const payload = headPayload(body.head);
  if (body.signature.signed_payload && body.signature.signed_payload !== payload) {
    return { ok: false, reason: 'the signature covers different content than the head claims' };
  }
  const key = keys.find((k) => k.key_id === body.signature.key_id) || (keys.length === 1 && !keys[0].key_id ? keys[0] : null);
  if (!key) return { ok: false, reason: `signed with key ${body.signature.key_id || '(unnamed)'}, which is not a key this witness holds for the log` };
  return await verifyP256(key.public_key, payload, body.signature.signature)
    ? { ok: true } : { ok: false, reason: 'the head signature does not verify with the log\'s key' };
}

const sameKey = (a, b) => a.key_id === b.key_id && a.public_key?.x === b.public_key?.x && a.public_key?.y === b.public_key?.y;
const isPrivateHost = (h) => h === 'localhost' || h.endsWith('.localhost') || h.endsWith('.internal') || h.endsWith('.local') ||
  /^127\./.test(h) || /^10\./.test(h) || /^192\.168\./.test(h) || /^172\.(1[6-9]|2\d|3[01])\./.test(h) || /^169\.254\./.test(h) ||
  /^0\./.test(h) || h.startsWith('[') || !h.includes('.');

function checkLog(log) {
  if (!log || !LOG_ID.test(String(log.id))) return 'a log needs an id: lower-case letters, digits and hyphens';
  let url;
  try { url = new URL(log.api); } catch { return `log ${log.id}: api is not a URL`; }
  // A log on a private network (the api service of a self-hosted stack) may be
  // configured by the witness itself, never offered by a registry: a registry
  // that could point a witness at private addresses could use it to probe them.
  const privateOk = log.source === 'configured' && isPrivateHost(url.hostname);
  if (url.protocol !== 'https:' && !(url.protocol === 'http:' && privateOk)) return `log ${log.id}: api must be https`;
  if (isPrivateHost(url.hostname) && !privateOk) return `log ${log.id}: a registry may not point a witness at a private address`;
  if (url.username || url.password || url.search || url.hash) return `log ${log.id}: api must be a plain base URL`;
  if (!Array.isArray(log.keys) || !log.keys.length || !log.keys.every((k) => k?.public_key?.x && k?.public_key?.y)) return `log ${log.id}: needs at least one public key`;
  return null;
}

/**
 * The logs to witness this round: those configured, and, when following a
 * registry, every log it lists. Keys are pinned on first sight; a later list
 * may add a key (a rotation) but never drop or change a pinned one.
 */
export async function resolveLogs({ configured = [], registryUrl = null, fetchImpl, store, now = () => new Date() }) {
  const results = [];
  let candidates = configured.map((l) => ({ ...l, source: 'configured' }));
  if (registryUrl) {
    try {
      const r = await fetchImpl(registryUrl, { headers: { Accept: 'application/json' } });
      if (!r.ok) throw new Error(`HTTP ${r.status}`);
      const reg = await r.json();
      for (const l of reg.logs || []) {
        if (!candidates.some((c) => c.id === l.id)) candidates.push({ id: l.id, name: l.name, api: l.api, keys: l.keys, source: 'registry' });
      }
    } catch (e) {
      results.push({ log: '(registry)', status: 'warning', reason: `the registry could not be read (${e.message}); witnessing the configured logs only` });
    }
  }
  const logs = [];
  for (const log of candidates) {
    const problem = checkLog(log);
    if (problem) { results.push({ log: log.id || '(unnamed)', status: 'refused', reason: problem }); continue; }
    const pinned = await store.get(`pinned/${log.id}.json`);
    if (!pinned) {
      await store.put(`pinned/${log.id}.json`, { keys: log.keys, pinned_at: now().toISOString(), source: log.source });
      logs.push(log);
      continue;
    }
    const dropped = pinned.keys.filter((p) => !log.keys.some((k) => sameKey(k, p)));
    if (dropped.length) {
      await raiseAlarm(store, log.id, now, `${log.source === 'registry' ? 'the registry' : 'the configuration'} dropped or changed a key this witness pinned (${dropped.map((k) => k.key_id).join(', ')})`, { pinned, offered: log.keys });
      results.push({ log: log.id, status: 'alarm', reason: 'a pinned key was dropped or changed' });
      continue;
    }
    const added = log.keys.filter((k) => !pinned.keys.some((p) => sameKey(k, p)));
    if (added.length) await store.put(`pinned/${log.id}.json`, { ...pinned, keys: [...pinned.keys, ...added] });
    logs.push({ ...log, keys: [...pinned.keys, ...added] });
  }
  return { logs, results };
}

async function raiseAlarm(store, logId, now, reason, evidence) {
  // Never overwritten: the first contradiction is the evidence.
  if (await store.get(`alarms/${logId}.json`)) return;
  await store.put(`alarms/${logId}.json`, { log: logId, raised_at: now().toISOString(), reason, evidence });
}

/** One log, one round. Returns { log, status: cosigned | refused | alarm | halted, ... }. */
export async function witnessLog({ log, fetchImpl, store, signer, now = () => new Date() }) {
  if (await store.get(`alarms/${log.id}.json`)) {
    return { log: log.id, status: 'halted', reason: 'an alarm stands for this log; this witness no longer co-signs it' };
  }
  const get = async (p) => {
    const r = await fetchImpl(log.api.replace(/\/+$/, '') + p, { headers: { Accept: 'application/json' } });
    if (!r.ok) throw new Error(`${p} answered ${r.status}`);
    return r.json();
  };
  let current;
  try { current = await get('/api/v2/evidence/head'); } catch (e) { return { log: log.id, status: 'refused', reason: `the head could not be read (${e.message})` }; }
  const sig = await verifyHead(current, log.keys);
  if (!sig.ok) return { log: log.id, status: 'refused', reason: sig.reason };
  const head = current.head;
  const state = await store.get(`state/${log.id}.json`);
  let checked = 'first head this witness has seen of this log; nothing earlier to check it against';
  if (state) {
    const last = state.head;
    const alarm = async (reason, evidence) => {
      await raiseAlarm(store, log.id, now, reason, evidence);
      return { log: log.id, status: 'alarm', reason };
    };
    if (head.tree_size < last.tree_size) return alarm('the log shrank below a head this witness saw', { saved: state, now: current });
    if (head.tree_size === last.tree_size && head.root_hash !== last.root_hash) {
      return alarm('two signed heads of the same size with different roots', { saved: state, now: current });
    }
    if (head.tree_size > last.tree_size) {
      let proof;
      try { proof = await get(`/api/v2/evidence/consistency?first=${last.tree_size}&second=${head.tree_size}`); } catch (e) {
        return { log: log.id, status: 'refused', reason: `the consistency proof could not be read (${e.message})` };
      }
      if (!await verifyConsistency(last.tree_size, head.tree_size, last.root_hash, head.root_hash, proof.proof || [])) {
        return alarm('the current head is not consistent with a head this witness saw', { saved: state, now: current, proof });
      }
    }
    checked = `consistent with tree_size ${last.tree_size} (root ${last.root_hash}), which this witness saw earlier`;
  }
  const cosigned_at = now().toISOString();
  const payload = cosignPayload({ witness_id: signer.witness_id, tree_size: head.tree_size, root_hash: head.root_hash, cosigned_at });
  const doc = {
    format: COSIGNATURE_FORMAT,
    witness_id: signer.witness_id,
    witness_name: signer.name || null,
    log: { id: log.id, api: log.api },
    head,
    head_signature: current.signature,
    cosigned_at,
    cosignature: { algorithm: 'ECDSA_P256_SHA256', signed_payload: payload, signature: await signer.sign(payload) },
    checked
  };
  await store.put(`cosignatures/${log.id}/latest.json`, doc);
  await store.put(`state/${log.id}.json`, { head, signature: current.signature, seen_at: cosigned_at });
  return { log: log.id, status: 'cosigned', tree_size: head.tree_size, checked };
}

/** The log's signature on a blind head, with one of its pinned keys. */
async function verifyBlindHead(bh, keys) {
  if (bh?.format !== BLIND_HEAD_FORMAT || typeof bh.origin !== 'string' || !Number.isSafeInteger(bh.epoch) || bh.epoch < 1 || !/^[0-9a-f]{64}$/.test(String(bh.commitment))) {
    return { ok: false, reason: 'not a blind head' };
  }
  const payload = blindHeadPayload(bh);
  if (bh.signature?.signed_payload && bh.signature.signed_payload !== payload) return { ok: false, reason: 'the signature covers different content than the blind head claims' };
  const key = keys.find((k) => k.key_id === bh.signature?.key_id) || (keys.length === 1 && !keys[0].key_id ? keys[0] : null);
  if (!key) return { ok: false, reason: `signed with key ${bh.signature?.key_id || '(unnamed)'}, which is not a key this witness holds for the log` };
  return await verifyP256(key.public_key, payload, bh.signature?.signature) ? { ok: true } : { ok: false, reason: 'the blind head signature does not verify with the log\'s key' };
}

/** One blind log, one round: the commitment for the latest epoch, checked, kept and cosigned. */
export async function witnessBlind({ log, fetchImpl, store, signer, now = () => new Date() }) {
  if (await store.get(`alarms/${log.id}.json`)) return { log: log.id, status: 'halted', reason: 'an alarm stands for this log; this witness no longer co-signs it' };
  let bh;
  try {
    const r = await fetchImpl(log.api.replace(/\/+$/, '') + '/api/v2/evidence/blind-head', { headers: { Accept: 'application/json' } });
    if (!r.ok) throw new Error(`/api/v2/evidence/blind-head answered ${r.status}`);
    const body = await r.json();
    bh = { format: body.format, origin: body.origin, epoch: body.epoch, commitment: body.commitment, signature: body.signature };
  } catch (e) { return { log: log.id, status: 'refused', reason: `the blind head could not be read (${e.message})` }; }
  const sig = await verifyBlindHead(bh, log.keys);
  if (!sig.ok) return { log: log.id, status: 'refused', reason: sig.reason };
  const state = await store.get(`state/${log.id}.json`);
  if (state?.origin && state.origin !== bh.origin) return { log: log.id, status: 'refused', reason: `the log now names origin ${bh.origin}, not ${state.origin}` };
  const kept = await store.get(`blind/${log.id}/epoch-${bh.epoch}.json`);
  if (kept && kept.blind_head.commitment !== bh.commitment) {
    await raiseAlarm(store, log.id, now, `two commitments signed for epoch ${bh.epoch}: the log equivocated`, { kept: kept.blind_head, now: bh });
    return { log: log.id, status: 'alarm', reason: `two commitments signed for epoch ${bh.epoch}` };
  }
  if (kept) return { log: log.id, status: 'cosigned', epoch: bh.epoch, checked: 'the same commitment as this witness kept for this epoch' };
  if (state?.epoch && bh.epoch < state.epoch) return { log: log.id, status: 'refused', reason: `epoch ${bh.epoch} is older than epoch ${state.epoch}, which this witness saw` };
  const cosigned_at = now().toISOString();
  const payload = blindCosignPayload({ witness_id: signer.witness_id, origin: bh.origin, epoch: bh.epoch, commitment: bh.commitment, cosigned_at });
  const doc = {
    format: 'riskrouter-blind-cosignature|1', witness_id: signer.witness_id, witness_name: signer.name || null,
    log: { id: log.id, api: log.api }, blind_head: bh, cosigned_at,
    cosignature: { algorithm: 'ECDSA_P256_SHA256', signed_payload: payload, signature: await signer.sign(payload) },
    checked: 'the log signed this commitment; this witness cannot see the head behind it, and keeps it so a second commitment for this epoch is caught'
  };
  await store.put(`blind/${log.id}/epoch-${bh.epoch}.json`, doc);
  await store.put(`blind/${log.id}/latest.json`, doc);
  await store.put(`state/${log.id}.json`, { origin: bh.origin, epoch: bh.epoch, seen_at: cosigned_at, blind: true });
  return { log: log.id, status: 'cosigned', epoch: bh.epoch, checked: 'blind: commitment kept and cosigned' };
}

/** A peer's blind cosignature, checked: its signature with its key, and the log's on the blind head. */
async function peerBlind(peer, log, path, fetchImpl) {
  const r = await fetchImpl(`${peer.url.replace(/\/+$/, '')}/blind/${log.id}/${path}.json`, { headers: { Accept: 'application/json' } });
  if (r.status === 404) return { status: 'not-following' };
  if (!r.ok) throw new Error(`HTTP ${r.status}`);
  const doc = await r.json();
  const bh = doc?.blind_head;
  const payload = bh ? blindCosignPayload({ witness_id: peer.witness_id, origin: bh.origin, epoch: bh.epoch, commitment: bh.commitment, cosigned_at: doc.cosigned_at }) : null;
  if (doc?.format !== 'riskrouter-blind-cosignature|1' || doc.witness_id !== peer.witness_id || doc.cosignature?.signed_payload !== payload ||
    !await verifyP256(peer.public_key, payload, doc.cosignature?.signature)) return { status: 'ignored', reason: 'its cosignature does not verify with its key' };
  const sig = await verifyBlindHead(bh, log.keys);
  if (!sig.ok) return { status: 'ignored', reason: `the blind head it cosigned is not the log's (${sig.reason})` };
  return { status: 'ok', doc };
}

/** Compare kept commitments with a peer's, epoch by epoch: the peer's latest, and the peer's for this witness's latest. */
async function blindGossip(peer, log, fetchImpl, store, now) {
  const view = { witness_id: peer.witness_id, url: peer.url.replace(/\/+$/, '') };
  const mine = await store.get(`blind/${log.id}/latest.json`);
  if (!mine) return null;
  const compared = [];
  for (const path of ['latest', `epoch-${mine.blind_head.epoch}`]) {
    let got;
    try { got = await peerBlind(peer, log, path, fetchImpl); } catch (e) { return { ...view, status: 'unreachable', reason: String(e.message).slice(0, 120) }; }
    if (got.status === 'not-following') continue;
    if (got.status !== 'ok') return { ...view, ...got };
    const theirs = got.doc.blind_head;
    const kept = await store.get(`blind/${log.id}/epoch-${theirs.epoch}.json`);
    if (!kept) continue;
    if (kept.blind_head.commitment !== theirs.commitment) {
      const reason = `split view: the log signed two commitments for epoch ${theirs.epoch}, one seen by this witness, one by witness ${peer.witness_id}`;
      await raiseAlarm(store, log.id, now, reason, { this_witness: kept, peer: got.doc });
      return { ...view, status: 'alarm', reason, epoch: theirs.epoch };
    }
    compared.push(theirs.epoch);
  }
  return compared.length ? { ...view, status: 'agrees', epochs: [...new Set(compared)] } : { ...view, status: 'no-common-epoch' };
}

function checkPeer(peer) {
  let url;
  try { url = new URL(peer?.url); } catch { return 'a peer needs a url'; }
  if (url.protocol !== 'https:' && !(url.protocol === 'http:' && isPrivateHost(url.hostname))) return `peer ${peer.url}: must be https`;
  if (url.username || url.password || url.search || url.hash) return `peer ${peer.url}: must be a plain base URL`;
  if (!/^[0-9a-f]{16}$/.test(String(peer.witness_id)) || !peer.public_key?.x || !peer.public_key?.y) return `peer ${peer.url}: needs its witness_id and public_key, as it publishes them`;
  return null;
}

/**
 * Compare this witness's view of each log with its peers'. Peers come only from the witness's own configuration,
 * each with the key it publishes; the key's id is checked against it. Returns one result per peer and log.
 */
export async function gossip({ peers = [], logs, fetchImpl, store, now = () => new Date() }) {
  const results = [];
  const usable = [];
  for (const peer of peers) {
    const problem = checkPeer(peer) || (await witnessIdOf(peer.public_key) !== peer.witness_id ? `peer ${peer.url}: its public key is not witness ${peer.witness_id}'s` : null);
    if (problem) results.push({ log: '(gossip)', status: 'refused', reason: problem });
    else usable.push(peer);
  }
  for (const log of logs) {
    const state = await store.get(`state/${log.id}.json`);
    if (!state || await store.get(`alarms/${log.id}.json`)) continue;
    if (log.blind) {
      const views = [];
      for (const peer of usable) { const v = await blindGossip(peer, log, fetchImpl, store, now); if (v) views.push(v); }
      const mine = await store.get(`blind/${log.id}/latest.json`);
      await store.put(`gossip/${log.id}.json`, { log: log.id, round_at: now().toISOString(), blind: true, this_witness: mine ? { epoch: mine.blind_head.epoch, commitment: mine.blind_head.commitment } : null, peers: views });
      for (const v of views) results.push({ log: log.id, status: v.status === 'alarm' ? 'alarm' : `gossip-${v.status}`, peer: v.witness_id, ...(v.reason ? { reason: v.reason } : {}) });
      continue;
    }
    const mine = state.head;
    const views = [];
    for (const peer of usable) {
      const base = peer.url.replace(/\/+$/, '');
      const view = { witness_id: peer.witness_id, url: base };
      let doc;
      try {
        const r = await fetchImpl(`${base}/cosignatures/${log.id}/latest.json`, { headers: { Accept: 'application/json' } });
        if (r.status === 404) { views.push({ ...view, status: 'not-following' }); continue; }
        if (!r.ok) throw new Error(`HTTP ${r.status}`);
        doc = await r.json();
      } catch (e) { views.push({ ...view, status: 'unreachable', reason: String(e.message).slice(0, 120) }); continue; }
      const payload = doc?.head ? cosignPayload({ witness_id: peer.witness_id, tree_size: doc.head.tree_size, root_hash: doc.head.root_hash, cosigned_at: doc.cosigned_at }) : null;
      if (doc?.format !== COSIGNATURE_FORMAT || doc.witness_id !== peer.witness_id || doc.cosignature?.signed_payload !== payload ||
        !await verifyP256(peer.public_key, payload, doc.cosignature?.signature)) {
        views.push({ ...view, status: 'ignored', reason: 'its cosignature does not verify with its key' }); continue;
      }
      const theirs = doc.head;
      const sig = await verifyHead({ head: theirs, signature: doc.head_signature }, log.keys);
      if (!sig.ok) { views.push({ ...view, status: 'ignored', reason: `the head it cosigned is not the log's (${sig.reason})` }); continue; }
      const evidence = { this_witness: state, peer: doc };
      const split = async (reason) => {
        await raiseAlarm(store, log.id, now, reason, evidence);
        views.push({ ...view, status: 'alarm', reason, tree_size: theirs.tree_size });
      };
      if (theirs.tree_size === mine.tree_size) {
        if (theirs.root_hash !== mine.root_hash) { await split(`split view: the log signed two heads of size ${mine.tree_size} with different roots, one seen by this witness, one by witness ${peer.witness_id}`); continue; }
        views.push({ ...view, status: 'agrees', tree_size: theirs.tree_size });
        continue;
      }
      const [small, large] = theirs.tree_size < mine.tree_size ? [theirs, mine] : [mine, theirs];
      let proof;
      try {
        const r = await fetchImpl(`${log.api.replace(/\/+$/, '')}/api/v2/evidence/consistency?first=${small.tree_size}&second=${large.tree_size}`, { headers: { Accept: 'application/json' } });
        if (!r.ok) throw new Error(`HTTP ${r.status}`);
        proof = await r.json();
      } catch (e) { views.push({ ...view, status: 'unresolved', reason: `the log gave no consistency proof (${String(e.message).slice(0, 80)}); asked again next round`, tree_size: theirs.tree_size }); continue; }
      if (!await verifyConsistency(small.tree_size, large.tree_size, small.root_hash, large.root_hash, proof.proof || [])) {
        evidence.proof = proof;
        await split(`split view: the head of size ${large.tree_size} is not consistent with the head of size ${small.tree_size}, one seen by this witness, one by witness ${peer.witness_id}`);
        continue;
      }
      views.push({ ...view, status: 'agrees', tree_size: theirs.tree_size });
    }
    await store.put(`gossip/${log.id}.json`, { log: log.id, round_at: now().toISOString(), this_witness: { tree_size: mine.tree_size, root_hash: mine.root_hash }, peers: views });
    for (const v of views) results.push({ log: log.id, status: v.status === 'alarm' ? 'alarm' : `gossip-${v.status}`, peer: v.witness_id, ...(v.reason ? { reason: v.reason } : {}) });
  }
  return results;
}

/** A whole round: resolve the logs, witness each, compare with peers, record which logs this witness follows. */
export async function runWitness({ configured = [], registryUrl = null, peers = [], fetchImpl, store, signer, now = () => new Date() }) {
  const { logs, results } = await resolveLogs({ configured, registryUrl, fetchImpl, store, now });
  for (const log of logs) {
    try {
      results.push(await (log.blind ? witnessBlind : witnessLog)({ log, fetchImpl, store, signer, now }));
    } catch (e) {
      results.push({ log: log.id, status: 'refused', reason: String(e?.message || e).slice(0, 200) });
    }
  }
  if (peers.length) results.push(...await gossip({ peers, logs, fetchImpl, store, now }));
  const api = new Map(logs.map((l) => [l.id, l.api]));
  await store.put('logs.json', {
    witness_id: signer.witness_id,
    round_at: now().toISOString(),
    logs: results.filter((r) => LOG_ID.test(r.log) && !r.peer).map((r) => ({ id: r.log, api: api.get(r.log) || null, status: r.status, ...(r.tree_size != null ? { tree_size: r.tree_size } : {}), ...(r.reason ? { reason: r.reason } : {}) }))
  });
  return results;
}

/**
 * The witness's HTTP side, the same for the Worker and the Node runner: it
 * serves what the witness has already stored and nothing else. It never calls
 * a log, never runs a round and never writes, so no request from anyone can
 * make the witness reach out (docs/witness-network.md, failure mode 3).
 */
export async function serveRequest(request, { store, published }) {
  const headers = { 'Content-Type': 'application/json; charset=utf-8', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store', 'X-Content-Type-Options': 'nosniff' };
  const json = (status, body) => new Response(request.method === 'HEAD' ? null : JSON.stringify(body, null, 2) + '\n', { status, headers });
  if (request.method !== 'GET' && request.method !== 'HEAD') return json(405, { error: 'this witness only serves what it has stored; it accepts no writes' });
  const { pathname } = new URL(request.url);
  if (pathname === '/public-key.json') return published ? json(200, published) : json(503, { error: 'this witness has no key configured' });
  if (pathname === '/' || pathname === '/logs.json') {
    const logs = await store.get('logs.json');
    if (pathname === '/logs.json') return logs ? json(200, logs) : json(404, { error: 'no round has run yet' });
    return json(200, {
      format: 'riskrouter-witness|1',
      witness: published || null,
      last_round: logs || null,
      paths: ['/public-key.json', '/logs.json', '/cosignatures/<log>/latest.json', '/blind/<log>/latest.json', '/blind/<log>/epoch-<n>.json', '/alarms/<log>.json', '/gossip/<log>.json'],
      about: 'An independent witness of append-only evidence logs. It co-signs a log\'s head only after checking it is consistent with every head it saw before. https://riskrouter.eu/witnesses'
    });
  }
  const b = pathname.match(/^\/(blind\/([a-z0-9-]+)\/(latest|epoch-[1-9][0-9]{0,15}))\.json$/);
  if (b && LOG_ID.test(b[2])) {
    const doc = await store.get(`${b[1]}.json`);
    return doc ? json(200, doc) : json(404, { error: 'no blind cosignature of that log for that epoch' });
  }
  const m = pathname.match(/^\/(cosignatures\/([a-z0-9-]+)\/latest|alarms\/([a-z0-9-]+)|gossip\/([a-z0-9-]+))\.json$/);
  if (m && LOG_ID.test(m[2] || m[3] || m[4])) {
    const doc = await store.get(`${m[1]}.json`);
    return doc ? json(200, doc) : json(404, { error: m[2] ? 'no cosignature of that log' : m[3] ? 'no alarm for that log' : 'no comparison with peers for that log' });
  }
  return json(404, { error: 'not found' });
}
