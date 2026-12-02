#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * trusted-lists: is a time-stamping authority listed as qualified, checked against the EU trusted lists as published
 * (docs/trusted-lists.md; CLAUDE.md rule 9).
 *
 * A time stamp is *qualified* under eIDAS (Regulation (EU) No 910/2014, Article 41(2)) only when its authority is a
 * qualified trust service on a member state's trusted list. The lists are signed XML (ETSI TS 119 612) and the EU List
 * of Trusted Lists (LOTL) says where each national list is and which certificates may sign it. This tool reads the
 * files committed by .github/workflows/trusted-lists.yml under anchors/tsa/trusted-lists/<date>/, never a summary:
 *
 *   1. each file's SHA-256 is the one SOURCES.txt recorded when it was fetched;
 *   2. each list's XML signature verifies (enveloped, exclusive canonicalisation, RSA or ECDSA, SHA-256/384/512), and
 *      the XAdES signing-certificate digest names the certificate that verified it;
 *   3. each national list was signed by a certificate the LOTL lists for that territory at that location;
 *   4. the LOTL itself was signed by a certificate its own pointer lists. That pointer is the Commission's word about
 *      itself: compare the printed fingerprint with the certificates announced in the Official Journal (C series).
 *
 * Then a time-stamping unit's certificate is looked up among the services of type TSA/QTST and their history, and its
 * status at a given time is reported: granted (qualified at that time), or not listed in the lists checked.
 *
 * It decides nothing about a list we did not fetch: "not listed" means not on the lists in this snapshot.
 *
 *   node tools/trusted-lists.mjs check [dir]                 every file, signature and pointer in a snapshot
 *   node tools/trusted-lists.mjs services [dir]              the qualified time-stamping services listed, with status
 *   node tools/trusted-lists.mjs token <timestamp.json> [dir] is the authority of a committed token listed as qualified
 *   node tools/trusted-lists.mjs authorities [dir]           the same for each authority in anchors/tsa/authorities.json
 *
 * No dependencies.
 */
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const LISTS_DIR = path.join(HERE, '..', 'anchors', 'tsa', 'trusted-lists');
export const LOTL_URL = 'https://ec.europa.eu/tools/lotl/eu-lotl.xml';
export const QTST = 'http://uri.etsi.org/TrstSvc/Svctype/TSA/QTST';
export const GRANTED = 'http://uri.etsi.org/TrstSvc/TrustedList/Svcstatus/granted';
const XML_NS = 'http://www.w3.org/XML/1998/namespace';
const DS = 'http://www.w3.org/2000/09/xmldsig#';
const EXC_C14N = 'http://www.w3.org/2001/10/xml-exc-c14n#';
const ENVELOPED = 'http://www.w3.org/2000/09/xmldsig#enveloped-signature';
const DIGESTS = {
  'http://www.w3.org/2001/04/xmlenc#sha256': 'sha256', 'http://www.w3.org/2001/04/xmldsig-more#sha384': 'sha384',
  'http://www.w3.org/2001/04/xmlenc#sha512': 'sha512'
};
const SIGNATURES = {
  'http://www.w3.org/2001/04/xmldsig-more#rsa-sha256': ['rsa', 'sha256'], 'http://www.w3.org/2001/04/xmldsig-more#rsa-sha384': ['rsa', 'sha384'],
  'http://www.w3.org/2001/04/xmldsig-more#rsa-sha512': ['rsa', 'sha512'], 'http://www.w3.org/2001/04/xmldsig-more#ecdsa-sha256': ['ec', 'sha256'],
  'http://www.w3.org/2001/04/xmldsig-more#ecdsa-sha384': ['ec', 'sha384'], 'http://www.w3.org/2001/04/xmldsig-more#ecdsa-sha512': ['ec', 'sha512']
};

/* ------------------------------------------------------------------ XML */

const ENT = { lt: '<', gt: '>', amp: '&', quot: '"', apos: "'" };
const decode = (s) => s.replace(/&(#x[0-9a-fA-F]+|#[0-9]+|[a-z]+);/g, (m, e) => {
  if (e[0] === '#') return String.fromCodePoint(e[1] === 'x' ? parseInt(e.slice(2), 16) : parseInt(e.slice(1), 10));
  if (!(e in ENT)) throw new Error(`unknown entity &${e};`);
  return ENT[e];
});

/** Parse an XML document into { name, attrs: [{name, value}], children, parent } elements and { text } nodes. */
export function parseXml(input) {
  const src = String(input).replace(/\r\n?/g, '\n');
  if (/<!DOCTYPE/i.test(src)) throw new Error('a DOCTYPE is not accepted');
  const root = { name: '#document', attrs: [], children: [], parent: null };
  let cur = root, i = 0;
  while (i < src.length) {
    if (src.startsWith('<?', i)) { i = src.indexOf('?>', i) + 2; if (i < 2) throw new Error('an unterminated processing instruction'); continue; }
    if (src.startsWith('<!--', i)) { i = src.indexOf('-->', i) + 3; if (i < 3) throw new Error('an unterminated comment'); continue; }
    if (src.startsWith('<![CDATA[', i)) {
      const e = src.indexOf(']]>', i); if (e < 0) throw new Error('an unterminated CDATA section');
      if (cur !== root) cur.children.push({ text: src.slice(i + 9, e) });
      i = e + 3; continue;
    }
    if (src.startsWith('</', i)) {
      const e = src.indexOf('>', i); const name = src.slice(i + 2, e).trim();
      if (name !== cur.name) throw new Error(`</${name}> closes <${cur.name}>`);
      cur = cur.parent; i = e + 1; continue;
    }
    if (src[i] === '<') {
      const m = /^<([A-Za-z_][\w.:-]*)/.exec(src.slice(i, i + 200));
      if (!m) throw new Error(`no element name at ${i}`);
      let j = i + m[0].length;
      const el = { name: m[1], attrs: [], children: [], parent: cur };
      for (;;) {
        while (/\s/.test(src[j])) j++;
        if (src.startsWith('/>', j)) { j += 2; cur.children.push(el); break; }
        if (src[j] === '>') { j++; cur.children.push(el); cur = el; break; }
        const a = /^([A-Za-z_][\w.:-]*)\s*=\s*(["'])/.exec(src.slice(j, j + 300));
        if (!a) throw new Error(`a malformed attribute in <${el.name}>`);
        const end = src.indexOf(a[2], j + a[0].length);
        el.attrs.push({ name: a[1], value: decode(src.slice(j + a[0].length, end).replace(/[\t\n]/g, ' ')) });
        j = end + 1;
      }
      i = j; continue;
    }
    const e = src.indexOf('<', i); const raw = src.slice(i, e < 0 ? src.length : e);
    if (cur !== root) cur.children.push({ text: decode(raw) });
    else if (raw.trim()) throw new Error('text outside the document element');
    i = e < 0 ? src.length : e;
  }
  if (cur !== root) throw new Error(`<${cur.name}> is not closed`);
  const top = root.children.filter((c) => c.name);
  if (top.length !== 1) throw new Error('not one document element');
  return top[0];
}

const localName = (n) => n.slice(n.indexOf(':') + 1);
const prefixOf = (n) => (n.includes(':') ? n.slice(0, n.indexOf(':')) : '');
/** Namespaces in scope at an element, from its ancestors' declarations and its own. */
export function inScope(el) {
  const chain = [];
  for (let e = el; e && e.name !== '#document'; e = e.parent) chain.unshift(e);
  const ns = { xml: XML_NS };
  for (const e of chain) for (const a of e.attrs) {
    if (a.name === 'xmlns') ns[''] = a.value;
    else if (a.name.startsWith('xmlns:')) ns[a.name.slice(6)] = a.value;
  }
  return ns;
}
export const nsOf = (el) => inScope(el)[prefixOf(el.name)] ?? '';
export const elements = (el, ns, local) => (el.children || []).filter((c) => c.name && localName(c.name) === local && nsOf(c) === ns);
export function* walk(el) { yield el; for (const c of el.children || []) if (c.name) yield* walk(c); }
export const textOf = (el) => (el.children || []).map((c) => (c.name ? textOf(c) : c.text)).join('');

const escText = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/\r/g, '&#xD;');
const escAttr = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/"/g, '&quot;').replace(/\t/g, '&#x9;').replace(/\n/g, '&#xA;').replace(/\r/g, '&#xD;');

/**
 * Exclusive XML Canonicalization 1.0 without comments (W3C, 2002) of an element's subtree, leaving out `omit` (the
 * enveloped signature). A namespace is written where it is visibly used and not already written above with that value.
 */
export function excC14n(el, { omit = null } = {}) {
  let out = '';
  const render = (e, scope, rendered) => {
    const ns = { ...scope };
    for (const a of e.attrs) {
      if (a.name === 'xmlns') ns[''] = a.value; else if (a.name.startsWith('xmlns:')) ns[a.name.slice(6)] = a.value;
    }
    const attrs = e.attrs.filter((a) => a.name !== 'xmlns' && !a.name.startsWith('xmlns:'));
    const used = new Set([prefixOf(e.name)]);
    for (const a of attrs) if (a.name.includes(':')) used.add(prefixOf(a.name));
    const decls = [];
    const now = { ...rendered };
    for (const p of used) {
      if (p === 'xml') continue;
      const uri = ns[p] ?? '';
      if (p !== '' && !(p in ns)) throw new Error(`prefix ${p} is not declared`);
      if ((rendered[p] ?? '') === uri) continue;
      decls.push([p, uri]); now[p] = uri;
    }
    decls.sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
    const keyed = attrs.map((a) => ({ ...a, uri: a.name.includes(':') ? (prefixOf(a.name) === 'xml' ? XML_NS : ns[prefixOf(a.name)]) : '', local: localName(a.name) }));
    keyed.sort((a, b) => (a.uri !== b.uri ? (a.uri < b.uri ? -1 : 1) : a.local < b.local ? -1 : a.local > b.local ? 1 : 0));
    out += `<${e.name}`;
    for (const [p, uri] of decls) out += p ? ` xmlns:${p}="${escAttr(uri)}"` : ` xmlns="${escAttr(uri)}"`;
    for (const a of keyed) out += ` ${a.name}="${escAttr(a.value)}"`;
    out += '>';
    for (const c of e.children) {
      if (c === omit) continue;
      if (c.name) render(c, ns, now); else out += escText(c.text);
    }
    out += `</${e.name}>`;
  };
  const parentScope = el.parent && el.parent.name !== '#document' ? inScope(el.parent) : { xml: XML_NS };
  render(el, parentScope, {});
  return Buffer.from(out, 'utf8');
}

/* ------------------------------------------------------------ signature */

const b64 = (s) => Buffer.from(String(s).replace(/\s+/g, ''), 'base64');
const fp = (der) => crypto.createHash('sha256').update(der).digest('hex');

/** Verify a trusted list's enveloped XML signature. Returns { ok, reason?, cert (X509Certificate), signing_time }. */
export function verifyXmlSignature(xml) {
  let doc;
  try { doc = parseXml(xml); } catch (e) { return { ok: false, reason: `not XML: ${e.message}` }; }
  const sigs = elements(doc, DS, 'Signature');
  if (sigs.length !== 1) return { ok: false, reason: `the list carries ${sigs.length} signatures at its top level, not one` };
  const sig = sigs[0];
  const [si] = elements(sig, DS, 'SignedInfo');
  if (!si) return { ok: false, reason: 'no SignedInfo' };
  const c14nAlg = elements(si, DS, 'CanonicalizationMethod')[0]?.attrs.find((a) => a.name === 'Algorithm')?.value;
  if (c14nAlg !== EXC_C14N) return { ok: false, reason: `canonicalisation ${c14nAlg} is not supported` };
  const sigAlg = SIGNATURES[elements(si, DS, 'SignatureMethod')[0]?.attrs.find((a) => a.name === 'Algorithm')?.value];
  if (!sigAlg) return { ok: false, reason: 'the signature algorithm is not supported' };
  const certs = [...walk(sig)].filter((e) => localName(e.name) === 'X509Certificate' && nsOf(e) === DS && elements(e.parent, DS, 'X509Certificate').length);
  const certDer = certs.length ? b64(textOf(certs[0])) : null;
  if (!certDer) return { ok: false, reason: 'the signature carries no certificate' };
  let cert;
  try { cert = new crypto.X509Certificate(certDer); } catch { return { ok: false, reason: 'the signing certificate cannot be read' }; }
  const byId = new Map();
  for (const e of walk(doc)) for (const a of e.attrs) if (/^(Id|ID|id)$/.test(a.name)) byId.set(a.value, e);
  const refs = elements(si, DS, 'Reference');
  if (!refs.some((r) => r.attrs.find((a) => a.name === 'URI')?.value === '')) return { ok: false, reason: 'the signature does not cover the whole list (no reference to "")' };
  for (const r of refs) {
    const uri = r.attrs.find((a) => a.name === 'URI')?.value;
    const transforms = (elements(r, DS, 'Transforms')[0] ? elements(elements(r, DS, 'Transforms')[0], DS, 'Transform') : []).map((t) => t.attrs.find((a) => a.name === 'Algorithm')?.value);
    if (transforms.some((t) => t !== ENVELOPED && t !== EXC_C14N)) return { ok: false, reason: `a transform is not supported (${transforms.join(', ')})` };
    if (transforms.some((t, i) => t === EXC_C14N && elements(elements(elements(r, DS, 'Transforms')[0], DS, 'Transform')[i], EXC_C14N, 'InclusiveNamespaces').length)) {
      return { ok: false, reason: 'inclusive namespace prefixes are not supported' };
    }
    const hash = DIGESTS[elements(r, DS, 'DigestMethod')[0]?.attrs.find((a) => a.name === 'Algorithm')?.value];
    if (!hash) return { ok: false, reason: 'a digest algorithm is not supported' };
    let target;
    if (uri === '') target = doc;
    else if (uri?.startsWith('#') && byId.has(uri.slice(1))) target = byId.get(uri.slice(1));
    else return { ok: false, reason: `a reference to ${uri} cannot be resolved` };
    const bytes = excC14n(target, { omit: transforms.includes(ENVELOPED) ? sig : null });
    if (!crypto.createHash(hash).update(bytes).digest().equals(b64(textOf(elements(r, DS, 'DigestValue')[0])))) {
      return { ok: false, reason: uri === '' ? 'the list was changed after it was signed' : `the signed part ${uri} was changed after it was signed` };
    }
  }
  const value = b64(textOf(elements(sig, DS, 'SignatureValue')[0]));
  const signedInfo = excC14n(si);
  let ok = false;
  try {
    ok = sigAlg[0] === 'rsa' ? crypto.verify(sigAlg[1], signedInfo, cert.publicKey, value)
      : crypto.verify(sigAlg[1], signedInfo, { key: cert.publicKey, dsaEncoding: 'ieee-p1363' }, value);
  } catch { ok = false; }
  if (!ok) return { ok: false, reason: 'the signature does not verify with the certificate it carries' };
  // XAdES: the signed properties name the signing certificate by digest, so the certificate cannot be swapped.
  const certDigest = [...walk(sig)].find((e) => localName(e.name) === 'CertDigest');
  if (certDigest) {
    const h = DIGESTS[[...walk(certDigest)].find((e) => localName(e.name) === 'DigestMethod')?.attrs.find((a) => a.name === 'Algorithm')?.value];
    const v = [...walk(certDigest)].find((e) => localName(e.name) === 'DigestValue');
    if (!h || !crypto.createHash(h).update(certDer).digest().equals(b64(textOf(v)))) return { ok: false, reason: 'the signed properties name another signing certificate' };
  }
  const st = [...walk(sig)].find((e) => localName(e.name) === 'SigningTime');
  return { ok: true, cert, cert_der: certDer, fingerprint256: fp(certDer), signing_time: st ? textOf(st).trim() : null };
}

/* ------------------------------------------------------------- the list */

const child = (el, local) => (el?.children || []).find((c) => c.name && localName(c.name) === local);
const childrenNamed = (el, local) => (el?.children || []).filter((c) => c.name && localName(c.name) === local);
const txt = (el) => (el ? textOf(el).trim() : null);
const englishName = (el) => { const names = childrenNamed(el, 'Name'); return txt(names.find((n) => n.attrs.some((a) => a.name === 'xml:lang' && a.value === 'en')) || names[0]); };

function identities(sdi) {
  const out = { certs: [], skis: [], subjects: [] };
  for (const d of [...walk(sdi)].filter((e) => localName(e.name) === 'DigitalId')) {
    const c = child(d, 'X509Certificate'), k = child(d, 'X509SKI'), s = child(d, 'X509SubjectName');
    if (c) out.certs.push(b64(textOf(c)));
    if (k) out.skis.push(b64(textOf(k)).toString('hex'));
    if (s) out.subjects.push(txt(s));
  }
  return out;
}

/** What a list says: territory, dates, the pointers (in the LOTL) and the services, with their status history. */
export function readList(xml) {
  const doc = parseXml(xml);
  const scheme = child(doc, 'SchemeInformation');
  const pointers = [...walk(child(scheme, 'PointersToOtherTSL') || { children: [] })].filter((e) => localName(e.name) === 'OtherTSLPointer').map((p) => {
    const info = [...walk(p)];
    const territory = info.find((e) => localName(e.name) === 'SchemeTerritory');
    return { location: txt(child(p, 'TSLLocation')), territory: txt(territory), ...identities(child(p, 'ServiceDigitalIdentities')) };
  });
  const services = [];
  for (const tsp of [...walk(doc)].filter((e) => localName(e.name) === 'TrustServiceProvider')) {
    const tspName = englishName(child(child(tsp, 'TSPInformation'), 'TSPName'));
    for (const svc of [...walk(tsp)].filter((e) => localName(e.name) === 'TSPService')) {
      const si = child(svc, 'ServiceInformation');
      const history = childrenNamed(child(svc, 'ServiceHistory'), 'ServiceHistoryInstance').map((h) => ({
        type: txt(child(h, 'ServiceTypeIdentifier')), status: txt(child(h, 'ServiceStatus')), from: txt(child(h, 'StatusStartingTime')), ...identities(child(h, 'ServiceDigitalIdentity'))
      }));
      services.push({
        tsp: tspName, name: englishName(child(si, 'ServiceName')), type: txt(child(si, 'ServiceTypeIdentifier')),
        status: txt(child(si, 'ServiceStatus')), from: txt(child(si, 'StatusStartingTime')), ...identities(child(si, 'ServiceDigitalIdentity')), history
      });
    }
  }
  return {
    territory: txt(child(scheme, 'SchemeTerritory')), sequence: Number(txt(child(scheme, 'TSLSequenceNumber'))),
    issued: txt(child(scheme, 'ListIssueDateTime')), next_update: txt(child(child(scheme, 'NextUpdate'), 'dateTime')), pointers, services
  };
}

/* ------------------------------------------------------------ snapshots */

/** The newest snapshot directory, or the one named. */
export function snapshotDir(dir) {
  if (dir) return dir;
  const dates = fs.existsSync(LISTS_DIR) ? fs.readdirSync(LISTS_DIR).filter((d) => /^\d{4}-\d{2}-\d{2}$/.test(d)).sort() : [];
  if (!dates.length) throw new Error('no trusted-list snapshot: run "Fetch the EU trusted lists (by hand)" first');
  return path.join(LISTS_DIR, dates.at(-1));
}
const fileFor = (url) => url.replace(/^https?:\/\//, '').replace(/[^A-Za-z0-9._-]/g, '_');

/**
 * Check a snapshot end to end. Returns { lines: [{ ok | failed | skipped }], lists: [{ url, territory, list, signer }] }.
 */
export function checkSnapshot(dir, { now = new Date() } = {}) {
  dir = snapshotDir(dir);
  const lines = [];
  const lists = [];
  const sources = fs.readFileSync(path.join(dir, 'SOURCES.txt'), 'utf8').trim().split('\n').map((l) => l.trim().split(/\s+/)).filter((p) => p.length === 2);
  if (!sources.some(([, url]) => url === LOTL_URL)) return { lines: [{ failed: 'the snapshot has no EU List of Trusted Lists' }], lists };
  for (const [sha, url] of sources) {
    const file = path.join(dir, fileFor(url));
    if (!fs.existsSync(file)) { lines.push({ failed: `${url}: the file is missing` }); continue; }
    const bytes = fs.readFileSync(file);
    if (fp(bytes) !== sha) { lines.push({ failed: `${url}: not the file fetched (its SHA-256 differs from SOURCES.txt)` }); continue; }
    const sig = verifyXmlSignature(bytes.toString('utf8'));
    if (!sig.ok) { lines.push({ failed: `${url}: ${sig.reason}` }); continue; }
    const list = readList(bytes.toString('utf8'));
    lists.push({ url, list, signer: sig });
    lines.push({ ok: `${url}: ${list.territory} list no. ${list.sequence}, issued ${list.issued}, signature verifies (signed ${sig.signing_time || 'at an unstated time'})` });
    if (list.next_update && new Date(list.next_update) < now) lines.push({ skipped: `${url}: its next update was due ${list.next_update}, so it says nothing about later times; fetch the lists again` });
  }
  const lotl = lists.find((l) => l.url === LOTL_URL);
  if (!lotl) return { lines, lists };
  const self = lotl.list.pointers.filter((p) => p.location === LOTL_URL);
  if (!self.some((p) => p.certs.some((c) => c.equals(lotl.signer.cert_der)))) lines.push({ failed: 'the EU list is not signed by a certificate its own pointer lists' });
  else lines.push({ ok: `the EU list is signed by a certificate its own pointer lists (SHA-256 ${lotl.signer.fingerprint256})` });
  lines.push({ skipped: 'that this certificate is one the Commission announced in the Official Journal (C series): compare the fingerprint above with the notice' });
  for (const l of lists.filter((x) => x !== lotl)) {
    const pointer = lotl.list.pointers.find((p) => p.location === l.url);
    if (!pointer) { lines.push({ failed: `${l.url}: the EU list does not point to it` }); l.trusted = false; continue; }
    if (pointer.territory !== l.list.territory) { lines.push({ failed: `${l.url}: the EU list says ${pointer.territory}, the list says ${l.list.territory}` }); l.trusted = false; continue; }
    if (!pointer.certs.some((c) => c.equals(l.signer.cert_der))) { lines.push({ failed: `${l.url}: signed by a certificate the EU list does not give for ${pointer.territory}` }); l.trusted = false; continue; }
    l.trusted = true;
    lines.push({ ok: `${l.url}: signed by a certificate the EU list gives for ${pointer.territory}` });
  }
  return { lines, lists };
}

/** The status of a service at a time, from its current entry and its history: the latest that started by then. */
export function statusAt(service, at) {
  const t = new Date(at).getTime();
  const entries = [{ type: service.type, status: service.status, from: service.from }, ...service.history].filter((e) => new Date(e.from).getTime() <= t);
  entries.sort((a, b) => new Date(b.from) - new Date(a.from));
  return entries[0] || null;
}

/**
 * Is a time-stamping unit's certificate (DER, or an X509Certificate) a qualified time-stamping service at a time, on
 * the trusted national lists of a checked snapshot? Matches the listed certificate itself, its key identifier, or a
 * listed certificate that issued it. Returns { qualified, reason, territory?, tsp?, service?, matched_by? }.
 */
export function qualifiedAt(checked, signerCert, at) {
  const cert = signerCert instanceof crypto.X509Certificate ? signerCert : new crypto.X509Certificate(signerCert);
  const mine = subjectKeyId(cert);
  const lists = checked.lists.filter((l) => l.trusted);
  if (!lists.length) return { qualified: false, reason: 'no national list in the snapshot checked out' };
  for (const l of lists) for (const s of l.list.services) {
    const matchIn = (ids) => {
      if (ids.certs.some((c) => c.equals(cert.raw))) return 'its certificate';
      if (mine && ids.skis.includes(mine)) return 'its key identifier';
      for (const c of ids.certs) { try { const issuer = new crypto.X509Certificate(c); if (cert.checkIssued(issuer) && cert.verify(issuer.publicKey)) return 'the certificate that issued it'; } catch { /* not a certificate */ } }
      return null;
    };
    const current = matchIn(s);
    const historic = s.history.map((h) => matchIn(h)).find(Boolean);
    const matched = current || historic;
    if (!matched) continue;
    if (l.list.next_update && new Date(at) > new Date(l.list.next_update)) {
      return { qualified: false, territory: l.list.territory, service: s.name, reason: `listed by ${l.list.territory} as ${s.name}, but the list checked was due for its next update (${l.list.next_update}) before ${at}: fetch the lists again` };
    }
    const st = statusAt(s, at);
    const base = { territory: l.list.territory, tsp: s.tsp, service: s.name, matched_by: matched, list_sequence: l.list.sequence };
    if (!st) return { ...base, qualified: false, reason: `listed by ${l.list.territory} as ${s.name}, but with no status yet at ${at}` };
    if (st.type !== QTST) return { ...base, qualified: false, reason: `listed by ${l.list.territory} as ${s.name}, of type ${st.type}, not a qualified time-stamping service` };
    if (st.status !== GRANTED) return { ...base, qualified: false, reason: `listed by ${l.list.territory} as ${s.name}, with status ${st.status.split('/').pop()} at ${at}` };
    return { ...base, qualified: true, reason: `a qualified time-stamping service at ${at}: ${s.name} (${s.tsp}), on the ${l.list.territory} list, granted from ${st.from}` };
  }
  return { qualified: false, reason: `not listed as a qualified time-stamping service on the lists checked (${lists.map((l) => l.list.territory).join(', ')})` };
}

/** A certificate's subject key identifier, lowercase hex, read from the DER (extension 2.5.29.14). */
export function subjectKeyId(cert) {
  const der = Buffer.from(cert.raw);
  const oid = Buffer.from('0603551d0e', 'hex');
  const i = der.indexOf(oid);
  if (i < 0) return null;
  let j = i + oid.length;
  if (der[j] === 0x01) j += 3;             // critical BOOLEAN
  if (der[j] !== 0x04) return null;        // extnValue OCTET STRING
  const outerLen = der[j + 1];
  const k = j + 2 + (outerLen & 0x80 ? (outerLen & 0x7f) : 0);
  if (der[k] !== 0x04) return null;
  return der.subarray(k + 2, k + 2 + der[k + 1]).toString('hex');
}

/** The signing certificate and time of a committed time-stamp file's token, after the token verifies. */
export async function tokenSigner(doc) {
  const { verifyToken } = await import('./tsa.mjs');
  const r = verifyToken(Buffer.from(String(doc.token || ''), 'base64'), crypto.createHash('sha256').update(String(doc.payload), 'utf8').digest());
  return r.ok ? { ok: true, certificate: Buffer.from(r.tsa.certificate, 'base64'), gen_time: r.gen_time, subject: r.tsa.subject } : r;
}

/**
 * For each authority in anchors/tsa/authorities.json, its newest committed token's signer against a checked snapshot,
 * and whether that agrees with what authorities.json says (qualified: true or false).
 */
export async function checkAuthorities(checked, { dir } = {}) {
  const { loadAuthorities, readTimestamps } = await import('./tsa.mjs');
  const docs = readTimestamps(dir);
  const out = [];
  for (const au of loadAuthorities(dir)) {
    const latest = docs.filter((d) => d.file.endsWith(`.${au.id}.json`)).sort((x, y) => String(x.gen_time).localeCompare(String(y.gen_time))).at(-1);
    const t = latest && await tokenSigner(latest);
    if (!t?.ok) { out.push({ id: au.id, skipped: `${au.id}: no token to check` }); continue; }
    const q = qualifiedAt(checked, t.certificate, t.gen_time);
    out.push({ id: au.id, ...q, agrees: q.qualified === Boolean(au.qualified), line: `${au.id} (authorities.json: ${au.qualified ? 'qualified' : 'not qualified'}; token of ${t.gen_time}, ${t.subject}): ${q.reason}` });
  }
  return out;
}

/* ------------------------------------------------------------------ CLI */

if (process.argv[1] && process.argv[1].endsWith('trusted-lists.mjs')) {
  const [cmd, a, b] = process.argv.slice(2);
  const show = (lines) => { for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`); };
  try {
    if (cmd === 'check') {
      const r = checkSnapshot(a); show(r.lines); process.exit(r.lines.some((l) => l.failed) ? 1 : 0);
    } else if (cmd === 'services') {
      const r = checkSnapshot(a);
      for (const l of r.lists.filter((x) => x.trusted)) for (const s of l.list.services.filter((x) => x.type === QTST)) {
        console.log(`${l.list.territory}  ${s.status.split('/').pop().padEnd(9)} from ${s.from}  ${s.name} (${s.tsp})`);
      }
      process.exit(r.lines.some((l) => l.failed) ? 1 : 0);
    } else if (cmd === 'token' && a) {
      const doc = JSON.parse(fs.readFileSync(a, 'utf8'));
      const t = await tokenSigner(doc);
      if (!t.ok) { console.log(`FAIL  ${t.reason}`); process.exit(1); }
      const r = checkSnapshot(b);
      show(r.lines);
      const q = qualifiedAt(r, t.certificate, t.gen_time);
      console.log(q.qualified ? `OK    ${q.reason}` : `NOT   ${q.reason}`);
      process.exit(r.lines.some((l) => l.failed) ? 1 : q.qualified ? 0 : 3);
    } else if (cmd === 'authorities') {
      const r = checkSnapshot(a);
      show(r.lines);
      const verdicts = await checkAuthorities(r);
      for (const v of verdicts) console.log(v.skipped ? `SKIP  ${v.skipped}` : `${v.agrees ? 'OK  ' : 'FAIL'}  ${v.line}`);
      process.exit(r.lines.some((l) => l.failed) || verdicts.some((v) => v.agrees === false) ? 1 : 0);
    } else {
      console.error('usage: node tools/trusted-lists.mjs check [dir] | services [dir] | token <timestamp.json> [dir] | authorities [dir]');
      process.exit(2);
    }
  } catch (e) { console.error(`FAIL  ${e.message}`); process.exit(1); }
}
