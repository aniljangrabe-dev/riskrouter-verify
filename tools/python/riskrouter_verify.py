#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Anil Jangra
"""
riskrouter_verify.py: an independent verifier for RiskRouter evidence.

    python3 riskrouter_verify.py FILE [--key signing-key.json | --key anchors/] [--expect-head HEX]
                                      [--saved-head HEAD.json] [--witness-key KEY.json]
    python3 riskrouter_verify.py PROOF --model commitment.json      a zero-knowledge proof (docs/zk-linear.md)
    python3 riskrouter_verify.py CALL --delegations delegations.json [--root AGENT_ID]   a tool call's delegation chain
    python3 riskrouter_verify.py PQHEAD --pq-key anchors/pq/log.json [--key anchors/] [--bundle B --consistency C]
                                                                    a post-quantum (ML-DSA-65) cosignature of a head
    python3 riskrouter_verify.py --self-test

Standard library only. Python 3.8 or later. No network access, ever.

It shares no code with the service it checks, and none with the JavaScript
verifier either: the canonical forms, the Merkle tree and ECDSA P-256 are
reimplemented here from the specification at https://riskrouter.eu/spec. Two
implementations that agree, written separately, are worth more than one that
agrees with itself; the repository's tests hold them to identical verdicts.

FILE may be any of:
    a v1 ledger export              riskrouter-ledger-export|v1
    a v1 single-entry proof         riskrouter-entry-proof|v1
    a v1 saved attestation          {"attestation": ..., "signature": ...}
    a v2 evidence proof             riskrouter-evidence-proof|v2         (a v3 signed leaf too; --signer-key optional)
    a v2 consistency proof          riskrouter-evidence-consistency|v2  (needs --saved-head)
    a v2 witness cosignature        riskrouter-evidence-cosignature|v2   (needs --witness-key)
    a record bundle                 riskrouter-record-bundle|1           (a record, its salt, and its evidence proof)
    a selective disclosure          riskrouter-disclosure-bundle|1       (some fields of a sealed record, the rest still sealed)
    a chain statement               riskrouter-evidence-chain|v1         (what the log holds in one completeness chain)
    a completeness bundle           riskrouter-completeness-bundle|1     (every record of a chain: none left out)
    the same, without positions     riskrouter-blind-completeness|1      (every record of a chain, not where it sits)
    a RAG usage report              riskrouter-usage-report|1            (one source's uses, none hidden)
    a spot-check bundle             riskrouter-spot-check-bundle|1       (the records a Bitcoin block hash selected)
    a co-sealed record              riskrouter-coseal|1                  (the same record, signed by two parties)
    an RFC 3161 head timestamp      riskrouter-head-timestamp|1          (--key checks our signature on the head too;
                                                                          --trusted-lists DIR checks a qualified claim)
    a snapshot of the EU trusted lists  a directory with SOURCES.txt     (every file, signature and pointer)
    a head anchored in Bitcoin      evidence-head-N.payload.CALENDAR.ots (binary; its payload file beside it)
    a list of v1 ledger rows
    a C2SP checkpoint (signed note)  c2sp.org/tlog-checkpoint           (needs --vkey; --witness-vkey, repeatable)
    a whole-history receipt         riskrouter-history-receipt|1        (--journal; --vkey, --witness-vkey)
    a crop proof                    riskrouter-crop-proof|1             (--image: the cropped PNG)
    a blind head's opening          riskrouter-blind-opening|1          (--witness-key, repeatable)
    a SCITT COSE Receipt, or a Transparent Statement carrying ours (binary; needs --key; --statement optional)

Exit status: 0 verified, 1 not verified, 2 usage.
"""
import base64
import hashlib
import hmac
import json
import os
import re
import sys
from datetime import datetime, timedelta, timezone
from decimal import Decimal

GENESIS = "0" * 64
HEX64 = re.compile(r"^[0-9a-f]{64}$")


def sha256_hex(data):
    return hashlib.sha256(data).hexdigest()


# --------------------------------------------------------------- ECDSA P-256
# FIPS 186-4 / SEC 2 curve secp256r1. Verification only.

P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
     0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)


def _on_curve(pt):
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + A * x + B)) % P == 0


def _add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if p1 == p2:
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return x3, (lam * (x1 - x3) - y1) % P


def _mul(k, pt):
    result = None
    addend = pt
    while k:
        if k & 1:
            result = _add(result, addend)
        addend = _add(addend, addend)
        k >>= 1
    return result


def _b64url(value):
    return base64.urlsafe_b64decode(value + "=" * (-len(value) % 4))


def ecdsa_p256_verify(jwk, message, signature_b64):
    """True only if signature_b64 (raw r||s, base64) signs message under the JWK public key."""
    try:
        if jwk.get("kty") != "EC" or jwk.get("crv") != "P-256":
            return False
        q = (int.from_bytes(_b64url(jwk["x"]), "big"), int.from_bytes(_b64url(jwk["y"]), "big"))
        if not _on_curve(q):
            return False
        raw = base64.b64decode(signature_b64, validate=True)
        if len(raw) != 64:
            return False
        r = int.from_bytes(raw[:32], "big")
        s = int.from_bytes(raw[32:], "big")
        if not (1 <= r < N and 1 <= s < N):
            return False
        e = int.from_bytes(hashlib.sha256(message).digest(), "big")
        w = pow(s, -1, N)
        point = _add(_mul(e * w % N, G), _mul(r * w % N, q))
        return point is not None and point[0] % N == r
    except Exception:
        return False


# -------------------------------------------------------------- v1 ledger

_TS = re.compile(r"^(\d{4})-(\d{2})-(\d{2})[T ](\d{2}):(\d{2}):(\d{2})(?:\.(\d{1,6}))?(?:Z|([+-])(\d{2}):?(\d{2})?)?$")


def canonical_timestamp(value):
    m = _TS.match(str(value))
    if not m:
        raise ValueError("unparseable timestamp: %s" % value)
    y, mo, d, h, mi, s, frac, sign, oh, om = m.groups()
    frac = frac or ""
    if sign:
        offset = (int(oh) * 60 + int(om or "00")) * (-1 if sign == "-" else 1)
        if offset:
            t = datetime(int(y), int(mo), int(d), int(h), int(mi), int(s), tzinfo=timezone.utc) - timedelta(minutes=offset)
            y, mo, d, h, mi, s = ("%04d" % t.year, "%02d" % t.month, "%02d" % t.day,
                                  "%02d" % t.hour, "%02d" % t.minute, "%02d" % t.second)
    return "%s-%s-%sT%s:%s:%s.%sZ" % (y, mo, d, h, mi, s, frac.ljust(6, "0"))


def _canonical_components(components):
    return ",".join("%s=%s" % (k, "true" if components[k] is True else "false") for k in sorted(components or {}))


def _canonical_premium(value):
    return "%.2f" % Decimal(str(value))


def canonical_form(row, prev_hash):
    return "|".join([
        str(row["chain_index"]), row["id"], canonical_timestamp(row["created_at"]), row["active_vertical"],
        _canonical_components(row.get("selected_components")), _canonical_premium(row["total_monthly_premium"]),
        row["compliance_status"], row.get("matrix_version") or "", row.get("distributor_id") or "", prev_hash,
    ])


def _entry_digest(row, prev_hash):
    return sha256_hex(canonical_form(row, prev_hash).encode("utf-8"))


def verify_rows(rows):
    ordered = sorted(rows, key=lambda r: int(r["chain_index"]))
    prev = GENESIS
    for i, row in enumerate(ordered):
        if int(row["chain_index"]) != i + 1:
            return {"intact": False, "checked": i, "broken_at": row["chain_index"],
                    "reason": "chain index is not contiguous, an entry is missing or duplicated"}
        if row.get("prev_hash") != prev:
            return {"intact": False, "checked": i, "broken_at": row["chain_index"],
                    "reason": "previous hash does not match the entry before it"}
        digest = _entry_digest(row, prev)
        if digest != row.get("row_hash"):
            return {"intact": False, "checked": i, "broken_at": row["chain_index"],
                    "reason": "entry content does not match its own digest"}
        prev = digest
    return {"intact": True, "checked": len(ordered), "head_hash": prev}


def position_of_head(doc, wanted):
    """Where a head recorded earlier sits in this file's chain.

    A head saved last month is an earlier link of today's chain, not today's
    head. Returns the chain_index of the entry whose digest it is (0 for the
    empty ledger's head), or None when it is not in this chain at all. Only
    meaningful on a chain already verified intact."""
    head = str(wanted or "").strip().lower()
    if len(head) != 64 or any(c not in "0123456789abcdef" for c in head):
        return None
    if head == GENESIS:
        return 0
    links = doc if isinstance(doc, list) else (doc.get("skeleton") or doc.get("rows") or [])
    for link in links:
        if link.get("row_hash") == head:
            return int(link["chain_index"])
    return None


def verify_export(doc):
    skeleton = sorted(doc.get("skeleton") or [], key=lambda r: int(r["chain_index"]))
    mine = sorted(doc.get("entries") or [], key=lambda r: int(r["chain_index"]))
    if not skeleton:
        return {"intact": False, "reason": "the export carries no chain skeleton, so nothing can be linked to the head"}
    prev_by_index = {}
    prev = GENESIS
    for i, link in enumerate(skeleton):
        if int(link["chain_index"]) != i + 1:
            return {"intact": False, "checked": i, "broken_at": link["chain_index"],
                    "reason": "chain index is not contiguous, an entry is missing or duplicated"}
        if link.get("prev_hash") != prev:
            return {"intact": False, "checked": i, "broken_at": link["chain_index"],
                    "reason": "previous hash does not match the entry before it"}
        prev_by_index[int(link["chain_index"])] = prev
        prev = link["row_hash"]
    head = prev
    proved = 0
    for row in mine:
        index = int(row["chain_index"])
        if index < 1 or index > len(skeleton):
            return {"intact": False, "broken_at": index, "reason": "one of your entries is not present in the chain skeleton"}
        if _entry_digest(row, prev_by_index[index]) != skeleton[index - 1]["row_hash"]:
            return {"intact": False, "broken_at": index, "reason": "your entry content does not match the digest published for it"}
        proved += 1
    claimed = (doc.get("attestation") or {}).get("head_hash")
    if claimed and claimed != head:
        return {"intact": False, "broken_at": len(skeleton),
                "reason": "the chain produces %s but the signed attestation claims %s" % (head, claimed)}
    return {"intact": True, "checked": len(skeleton), "proved": proved, "head_hash": head, "signed_head": claimed or None}


def verify_entry_proof(doc):
    entry = doc.get("entry")
    path = sorted(doc.get("path") or [], key=lambda r: int(r["chain_index"]))
    if not entry or not path:
        return {"intact": False, "reason": "the proof carries no entry or no path to the head"}
    index = int(entry["chain_index"])
    if int(path[0]["chain_index"]) != index:
        return {"intact": False, "broken_at": index, "reason": "the path does not start at this entry"}
    for i in range(1, len(path)):
        if int(path[i]["chain_index"]) != index + i:
            return {"intact": False, "broken_at": path[i]["chain_index"],
                    "reason": "chain index is not contiguous, an entry is missing or duplicated"}
        if path[i].get("prev_hash") != path[i - 1]["row_hash"]:
            return {"intact": False, "broken_at": path[i]["chain_index"], "reason": "previous hash does not match the entry before it"}
    if _entry_digest(entry, path[0]["prev_hash"]) != path[0]["row_hash"]:
        return {"intact": False, "broken_at": index, "reason": "the entry content does not match the digest published for it"}
    head = path[-1]["row_hash"]
    last = int(path[-1]["chain_index"])
    att = doc.get("attestation")
    if not att or not att.get("head_hash"):
        return {"intact": False, "broken_at": last, "reason": "the proof carries no attestation, so it links to nothing anyone signed"}
    if att["head_hash"] != head:
        return {"intact": False, "broken_at": last,
                "reason": "the path produces %s but the signed attestation claims %s" % (head, att["head_hash"])}
    if int(att.get("entries", -1)) != last:
        return {"intact": False, "broken_at": last,
                "reason": "the path ends at entry %d but the attestation covers %s" % (last, att.get("entries"))}
    return {"intact": True, "index": index, "links": len(path), "head_hash": head}


def attestation_payload(att):
    def s(v):
        return "" if v is None else str(v)
    return "|".join(["riskrouter-ledger-attestation", "v1", s(att.get("as_of")), s(att.get("entries")), s(att.get("head_hash"))])


def load_keyring(location):
    """A key file, or a directory of signing-key*.json files: every key we have published.

    Old keys stay published after a rotation, so a signature is checked against the
    key its own key id names, not only against whichever key is current."""
    if os.path.isdir(location):
        names = sorted(n for n in os.listdir(location) if n.startswith("signing-key") and n.endswith(".json"))
        return [_load(os.path.join(location, n)) for n in names]
    return [_load(location)]


def pick_key(published, key_id):
    """The key a signature names, from one key or a keyring; None if it is not there."""
    ring = published if isinstance(published, list) else [published]
    if key_id:
        for k in ring:
            if k.get("key_id") == key_id:
                return k
        return ring[0] if len(ring) == 1 and not ring[0].get("key_id") else None
    return ring[0] if len(ring) == 1 else None


def verify_attestation_signature(doc, published):
    att = doc.get("attestation") or doc
    sig = doc.get("signature")
    if not sig:
        return {"ok": False, "reason": "this file carries no signature, so it proves only that someone had a text editor"}
    payload = attestation_payload(att)
    if sig.get("signed_payload") and sig["signed_payload"] != payload:
        return {"ok": False, "reason": "the signature covers different content than this file claims"}
    key = pick_key(published, sig.get("key_id"))
    if key is None:
        return {"ok": False, "reason": "signed with key %s, which is not among the keys supplied" % (sig.get("key_id") or "(unnamed)")}
    if not ecdsa_p256_verify(key["public_key"], payload.encode("utf-8"), sig.get("signature", "")):
        return {"ok": False, "reason": "the signature does not verify against this key"}
    return {"ok": True}


# ------------------------------------------------------ v2 evidence log (RFC 6962)

EMPTY_ROOT = sha256_hex(b"")


def leaf_hash(leaf_bytes):
    return sha256_hex(b"\x00" + leaf_bytes)


def node_hash(left, right):
    return sha256_hex(b"\x01" + bytes.fromhex(left) + bytes.fromhex(right))


def _split(n):
    k = 1
    while k * 2 < n:
        k *= 2
    return k


def root_hash(leaves):
    if not leaves:
        return EMPTY_ROOT
    if len(leaves) == 1:
        return leaves[0]
    k = _split(len(leaves))
    return node_hash(root_hash(leaves[:k]), root_hash(leaves[k:]))


def verify_inclusion(index, size, leaf, path, root):
    """RFC 9162 section 2.1.3.2."""
    if not isinstance(index, int) or not isinstance(size, int) or index < 0 or index >= size:
        return False
    if not HEX64.match(leaf or "") or not HEX64.match(root or "") or not all(HEX64.match(p or "") for p in path):
        return False
    fn, sn, r = index, size - 1, leaf
    for p in path:
        if sn == 0:
            return False
        if fn % 2 == 1 or fn == sn:
            r = node_hash(p, r)
            if fn % 2 == 0:
                while fn % 2 == 0 and fn != 0:
                    fn >>= 1
                    sn >>= 1
        else:
            r = node_hash(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == root


def verify_consistency(first, second, first_root, second_root, path):
    """RFC 9162 section 2.1.4.2."""
    if not isinstance(first, int) or not isinstance(second, int) or first < 1 or first > second:
        return False
    if not HEX64.match(first_root or "") or not HEX64.match(second_root or "") or not all(HEX64.match(p or "") for p in path):
        return False
    if first == second:
        return not path and first_root == second_root
    proof = list(path)
    if first & (first - 1) == 0:
        proof = [first_root] + proof
    if not proof:
        return False
    fn, sn = first - 1, second - 1
    while fn % 2 == 1:
        fn >>= 1
        sn >>= 1
    fr = sr = proof[0]
    for c in proof[1:]:
        if sn == 0:
            return False
        if fn % 2 == 1 or fn == sn:
            fr = node_hash(c, fr)
            sr = node_hash(c, sr)
            if fn % 2 == 0:
                while fn % 2 == 0 and fn != 0:
                    fn >>= 1
                    sn >>= 1
        else:
            sr = node_hash(sr, c)
        fn >>= 1
        sn >>= 1
    return sn == 0 and fr == first_root and sr == second_root


def leaf_string(entry):
    """The frozen leaf string: v2, or v3 when the entry carries the decision-maker's own signature."""
    if int(entry.get("leaf_version") or 2) == 3 or entry.get("signer_key_id"):
        return "|".join(["riskrouter-evidence-leaf", "v3", str(entry["leaf_index"]), entry["created_at"],
                         entry["distributor_id"], entry["kind"], entry["record_digest"],
                         entry["signer_key_id"], entry["claimed_at"], entry["client_signature"]])
    return "|".join(["riskrouter-evidence-leaf", "v2", str(entry["leaf_index"]), entry["created_at"],
                     entry["distributor_id"], entry["kind"], entry["record_digest"]])


def claim_payload(entry):
    """Frozen: what the client signed, before the log assigned anything."""
    return "|".join(["riskrouter-evidence-claim", "v3", entry["kind"], entry["record_digest"],
                     entry["signer_key_id"], entry["claimed_at"]])


def signer_key_id(jwk):
    """A signer's key id, derived as a witness id is: SHA-256 over JSON [x, y], first 16 hex."""
    return hashlib.sha256(json.dumps([jwk["x"], jwk["y"]], separators=(",", ":")).encode("utf-8")).hexdigest()[:16]


def verify_claim(entry, jwk):
    """True only if the entry's client_signature verifies over its claim payload under the signer's JWK."""
    try:
        if signer_key_id(jwk) != entry["signer_key_id"]:
            return False
        return ecdsa_p256_verify(jwk, claim_payload(entry).encode("utf-8"), entry["client_signature"])
    except (KeyError, TypeError):
        return False


# ------------------------------------------------------------ records

# A record is a JSON object whose canonical form is RFC 8785 under a narrow
# profile (docs/regime-packs.md, /spec): keys ^[a-z][a-z0-9_]{0,63}$, integers
# within +/-(2^53 - 1), valid Unicode strings, nesting at most 32 deep. The
# digest is SHA-256(salt || UTF-8(canonical)). Reimplemented here, not shared.

_RECORD_KEY = re.compile(r"^[a-z][a-z0-9_]{0,63}\Z")
_SAFE = 2 ** 53 - 1
_SALT = re.compile(r"^(?:[0-9a-f]{2}){16,64}\Z")


def _record_value(v, depth, where):
    if depth > 32:
        raise ValueError("%s: nested more than 32 deep" % where)
    if v is None:
        return "null"
    if v is True:
        return "true"
    if v is False:
        return "false"
    if isinstance(v, float):
        # JSON "1.0" is the number 1, as it is in JavaScript; a fraction is refused.
        if v != v or v in (float("inf"), float("-inf")) or not v.is_integer():
            raise ValueError("%s: numbers must be whole; write money as integer cents" % where)
        v = int(v)
    if isinstance(v, int):
        if abs(v) > _SAFE:
            raise ValueError("%s: integers must be within +/-(2^53 - 1)" % where)
        return str(v)
    if isinstance(v, str):
        if any(0xD800 <= ord(c) <= 0xDFFF for c in v):
            raise ValueError("%s: the string is not valid Unicode (a lone surrogate)" % where)
        # Escapes exactly the characters ECMAScript's JSON.stringify escapes, as RFC 8785 requires.
        return json.dumps(v, ensure_ascii=False)
    if isinstance(v, list):
        return "[" + ",".join(_record_value(x, depth + 1, "%s[%d]" % (where, i)) for i, x in enumerate(v)) + "]"
    if isinstance(v, dict):
        for k in v:
            if not isinstance(k, str) or not _RECORD_KEY.match(k):
                raise ValueError("%s: key %r is not lower-case a-z, 0-9 and _ starting with a letter" % (where, k))
        return "{" + ",".join(json.dumps(k) + ":" + _record_value(v[k], depth + 1, "%s.%s" % (where, k)) for k in sorted(v)) + "}"
    raise ValueError("%s: %s is not a JSON value a record may hold" % (where, type(v).__name__))


def canonical_record(record):
    """The canonical form of a record, or ValueError saying why it has none."""
    if not isinstance(record, dict):
        raise ValueError("a record is a JSON object")
    return _record_value(record, 1, "$")


def acceptable_record(record):
    try:
        canonical_record(record)
        return True
    except ValueError:
        return False


def record_digest(salt_hex, record):
    if not isinstance(salt_hex, str) or not _SALT.match(salt_hex):
        raise ValueError("the salt is 16 to 64 bytes written as lowercase hex")
    return sha256_hex(bytes.fromhex(salt_hex) + canonical_record(record).encode("utf-8"))


def verify_record_bundle(doc, published=None):
    """A record, its salt and the evidence proof for its digest. Returns [(ok, line), ...]."""
    lines = []
    record, proof = doc.get("record"), doc.get("proof") or {}
    entry = proof.get("entry") or {}
    try:
        digest = record_digest(doc.get("salt_hex"), record)
    except ValueError as e:
        return [(False, "record: %s" % e)]
    lines.append((digest == entry.get("record_digest"),
                  "the record and its salt produce the recorded digest" if digest == entry.get("record_digest")
                  else "the record and its salt do NOT produce the digest in the proof: this is not the record that was recorded"))
    if "kind" in record or "kind" in entry:
        same = record.get("kind") == entry.get("kind")
        lines.append((same, "its kind %s is the kind recorded" % entry.get("kind") if same
                      else "its kind %r is not the kind recorded, %r" % (record.get("kind"), entry.get("kind"))))
    r = verify_evidence_proof(proof)
    lines.append((r["intact"], "entry %d is in the tree of %d leaves with root %s" % (r["leaf_index"], r["tree_size"], r["root_hash"])
                  if r["intact"] else r["reason"]))
    if r["intact"] and r.get("signer_key_id"):
        lines.append((True, "the signer %s asserted it at %s; its own signature verifies" % (r["signer_key_id"], r["claimed_at"])))
    if published is not None and proof.get("head"):
        sig = verify_head_signature(proof["head"], proof.get("signature"), published)
        lines.append((sig["ok"], "we signed that head" if sig["ok"] else sig["reason"]))
    return lines


# -------------------------------- completeness chains, spot checks, disclosure, co-sealing
# docs/completeness.md, docs/spot-checks.md, docs/selective-disclosure.md and
# docs/co-sealing.md, settled 7 October 2026. Reimplemented here from the
# specification, not shared with the JavaScript; the tests hold them equal.

CHAIN_GENESIS = "0" * 64
_TIME6 = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{6}Z\Z")


def _whole_number(v):
    return isinstance(v, int) and not isinstance(v, bool)


def chain_links_digest(links):
    """SHA-256 over the link lines chain_seq|leaf_index|created_at|record_digest, each ending in a newline."""
    text = "".join("%d|%d|%s|%s\n" % (l["chain_seq"], l["leaf_index"], l["created_at"], l["record_digest"]) for l in links)
    return sha256_hex(text.encode("utf-8"))


def chain_payload(st):
    """Frozen: what the log signs about a chain, as of a signed head."""
    h = st["head"]
    return "|".join(["riskrouter-evidence-chain", "v1", st["chain_tag"], str(st["length"]), str(h["tree_size"]),
                     h["root_hash"], h["timestamp"], str(st["from"]), str(st["to"]), st["links_digest"]])


def select_sample(seed, population, sample):
    """The positions (from 1) a seed selects, in draw order. Frozen; see docs/spot-checks.md."""
    if not isinstance(seed, str) or not HEX64.match(seed):
        raise ValueError("the seed is a block hash: 64 lowercase hex characters")
    if not _whole_number(population) or population < 1 or not _whole_number(sample) or sample < 1:
        raise ValueError("the population and the sample are whole numbers of at least 1")
    limit = (1 << 64) - ((1 << 64) % population)
    want = min(sample, population)
    drawn, counter = [], 0
    while len(drawn) < want:
        h = hashlib.sha256(("riskrouter-spot-check|v1|%s|%d|%d" % (seed, population, counter)).encode("utf-8")).digest()
        counter += 1
        x = int.from_bytes(h[:8], "big")
        if x >= limit:
            continue
        position = x % population + 1
        if position not in drawn:
            drawn.append(position)
    return drawn


def _signed_line(payload, signature, published, what):
    if published is None:
        return (None, "%s: no key supplied (--key), signature not checked" % what)
    if not signature:
        return (False, "%s: carries no signature" % what)
    if signature.get("signed_payload") and signature["signed_payload"] != payload:
        return (False, "%s: the signature covers different content than the file claims" % what)
    key = pick_key(published, signature.get("key_id"))
    if key is None:
        return (False, "%s: signed with key %s, which is not among the keys supplied" % (what, signature.get("key_id") or "(unnamed)"))
    if not ecdsa_p256_verify(key["public_key"], payload.encode("utf-8"), signature.get("signature", "")):
        return (False, "%s: the signature does not verify against the key supplied" % what)
    return (True, "%s: we signed it" % what)


def verify_chain_statement(doc, published=None):
    """One chain statement: contiguous, well-formed links that produce links_digest, signed by us. Returns (lines, links)."""
    lines, links = [], {}
    try:
        if doc.get("format") != "riskrouter-evidence-chain|v1":
            return [(False, "chain: not a riskrouter-evidence-chain|v1 statement")], None
        tag, length, first, last = doc["chain_tag"], doc["length"], doc["from"], doc["to"]
        head = doc["head"]
        size = int(head["tree_size"])
        if not HEX64.match(str(tag)) or not HEX64.match(str(head["root_hash"])):
            return [(False, "chain: the tag or the head is malformed")], None
        if not all(_whole_number(v) for v in (length, first, last)) or length < 0 or first < 1 or last < first - 1 or last > length:
            return [(False, "chain: length, from and to are not a range within the chain")], None
        listed = doc.get("links") or []
        if len(listed) != last - first + 1:
            return [(False, "chain: lists %d links for positions %d to %d" % (len(listed), first, last))], None
        previous_leaf = -1
        for i, l in enumerate(listed):
            if l.get("chain_seq") != first + i:
                return [(False, "chain: the links are not contiguous at position %d" % (first + i))], None
            if not _whole_number(l.get("leaf_index")) or not 0 <= l["leaf_index"] < size or l["leaf_index"] <= previous_leaf:
                return [(False, "chain: position %d names a leaf outside the head's tree, or out of order" % l["chain_seq"])], None
            if not _TIME6.match(str(l.get("created_at"))) or not HEX64.match(str(l.get("record_digest"))):
                return [(False, "chain: position %d is not a well-formed link" % l["chain_seq"])], None
            previous_leaf = l["leaf_index"]
            links[l["chain_seq"]] = l
        if chain_links_digest(listed) != doc.get("links_digest"):
            return [(False, "chain: the links do not produce links_digest: the list was changed")], None
    except (KeyError, TypeError, ValueError, AttributeError):
        return [(False, "chain: not a complete statement")], None
    lines.append((True, "chain %s... has %d records as of tree size %d; positions %d to %d listed and intact" % (tag[:12], length, size, first, last)))
    if doc.get("chain_signature"):
        lines.append(_signed_line(chain_payload(doc), doc["chain_signature"], published, "chain statement"))
    else:
        lines.append((False, "chain statement: unsigned"))
    if doc.get("signature"):
        lines.append(_signed_line(head_payload(head), doc["signature"], published, "evidence head"))
    return lines, links


def _read_statements(pages, published):
    pages = pages if isinstance(pages, list) else ([pages] if pages else [])
    if not pages:
        return [(False, "carries no chain statement")], None
    lines, links = [], {}
    first = pages[0]
    for d in pages:
        l, got = verify_chain_statement(d, published)
        lines.extend(l)
        if got is None:
            return lines, None
        if (d.get("chain_tag"), d.get("length"), d["head"].get("tree_size"), d["head"].get("root_hash")) != \
           (first.get("chain_tag"), first.get("length"), first["head"].get("tree_size"), first["head"].get("root_hash")):
            lines.append((False, "chain: the pages are not one statement (another tag, head or length)"))
            return lines, None
        links.update(got)
    if any(ok is False for ok, _ in lines):
        return lines, None
    return lines, {"links": links, "tag": first["chain_tag"], "length": first["length"], "head": first["head"]}


def _records_by_digest(records, lines):
    found = {}
    for i, r in enumerate(records if isinstance(records, list) else []):
        try:
            found[record_digest(r.get("salt_hex"), r.get("record"))] = r.get("record")
        except (ValueError, AttributeError) as e:
            lines.append((False, "record %d: %s" % (i, e)))
    return found


def _check_position(seq, link, tag, found, previous):
    record = found.get(link["record_digest"])
    if record is None:
        return (False, "position %d: NOT shown. The log holds a record here (leaf %d, sealed %s)" % (seq, link["leaf_index"], link["created_at"]))
    if record.get("chain_tag") != tag or record.get("chain_seq") != seq:
        return (False, "position %d: the record shown says it is elsewhere in the chain, or in another chain" % seq)
    if previous is not None and record.get("chain_prev") != previous:
        return (False, "position %d: chain_prev is not the digest of position %d" % (seq, seq - 1))
    return (True, "position %d: shown, and it is the record sealed (leaf %d)" % (seq, link["leaf_index"]))


def check_completeness(doc, published=None):
    lines, s = _read_statements(doc.get("chain"), published)
    if s is None:
        return lines
    last = s["length"]
    as_of = doc.get("as_of")
    if as_of is not None:
        if not _TIME6.match(str(as_of)):
            return lines + [(False, "as_of is not a time in the form 2026-10-07T12:00:00.000000Z")]
        last = max([seq for seq, l in s["links"].items() if l["created_at"] <= as_of] or [0])
    for seq in range(1, last + 1):
        if seq not in s["links"]:
            return lines + [(False, "chain: position %d is not in the statements supplied" % seq)]
    found = _records_by_digest(doc.get("records"), lines)
    previous, gaps = CHAIN_GENESIS, 0
    for seq in range(1, last + 1):
        link = s["links"][seq]
        line = _check_position(seq, link, s["tag"], found, previous)
        gaps += 0 if line[0] else 1
        lines.append(line)
        previous = link["record_digest"]
    lines.append((True, "complete: all %d records of the chain are shown, in order, none missing" % last) if gaps == 0
                 else (False, "NOT complete: %d of %d positions not shown or not the record sealed" % (gaps, last)))
    return lines


def chain_blind_digest(links):
    """Without positions: SHA-256 over chain_seq|record_digest, each line ending in a newline."""
    return sha256_hex("".join("%d|%s\n" % (l["chain_seq"], l["record_digest"]) for l in links).encode("utf-8"))


def blind_chain_payload(st):
    """Frozen: what the log signs about a chain without positions."""
    h = st["head"]
    return "|".join(["riskrouter-evidence-chain-blind", "v1", st["chain_tag"], str(st["length"]), str(h["tree_size"]),
                     h["root_hash"], h["timestamp"], st["digests_digest"]])


def check_blind_completeness(doc, published=None):
    """Every record of a chain without where or when each sits in the log (docs/completeness.md)."""
    st = doc.get("statement") if isinstance(doc, dict) else None
    if not isinstance(st, dict) or st.get("format") != "riskrouter-evidence-chain-blind|v1" \
            or not HEX64.match(str(st.get("chain_tag"))) or not HEX64.match(str(st.get("digests_digest"))):
        return [(False, "blind chain: carries no blind statement")]
    head = st.get("head")
    if not _whole_number(st.get("length")) or st["length"] < 0 or not isinstance(head, dict) or not HEX64.match(str(head.get("root_hash"))):
        return [(False, "blind chain: the length or the head is malformed")]
    lines = []
    if st.get("chain_signature"):
        lines.append(_signed_line(blind_chain_payload(st), st["chain_signature"], published, "blind chain statement"))
    else:
        lines.append((False, "blind chain statement: unsigned"))
    if st.get("signature"):
        lines.append(_signed_line(head_payload(head), st["signature"], published, "evidence head"))
    found = _records_by_digest(doc.get("records"), lines)
    by_seq = {}
    for digest, record in found.items():
        if not isinstance(record, dict) or record.get("chain_tag") != st["chain_tag"]:
            lines.append((None, "a record shown is in another chain, and is left aside"))
            continue
        if record.get("chain_seq") in by_seq:
            return lines + [(False, "blind chain: two records shown say they are position %s" % record.get("chain_seq"))]
        by_seq[record.get("chain_seq")] = (digest, record)
    previous, links = CHAIN_GENESIS, []
    for seq in range(1, st["length"] + 1):
        if seq not in by_seq:
            return lines + [(False, "NOT complete: position %d of %d is not shown" % (seq, st["length"]))]
        digest, record = by_seq[seq]
        if record.get("chain_prev") != previous:
            return lines + [(False, "position %d: chain_prev is not the digest of position %d" % (seq, seq - 1))]
        links.append({"chain_seq": seq, "record_digest": digest})
        previous = digest
    if chain_blind_digest(links) != st["digests_digest"]:
        return lines + [(False, "NOT complete: the records shown are not the ones the log holds in this chain (digests_digest differs)")]
    lines.append((True, "complete: all %d records of the chain as of tree size %s are shown, in order, and the log holds no other; their places in the log are not shown"
                  % (st["length"], head.get("tree_size"))))
    lines.append((None, "each record's own inclusion proof: it would show its place in the log; the log's signature on the statement stands for it"))
    return lines


def check_usage_report(doc, published=None):
    """A rights holder's RAG usage report (docs/rag-usage.md): a blind completeness bundle of ai.usage records."""
    if not isinstance(doc, dict) or doc.get("format") != "riskrouter-usage-report|1" or not isinstance(doc.get("source_ref"), str):
        return [(False, "not a riskrouter-usage-report|1 file")]
    bundle = doc.get("bundle") or {}
    lines = check_blind_completeness(bundle, published)
    if any(ok is False for ok, _ in lines):
        return lines
    tag = (bundle.get("statement") or {}).get("chain_tag")
    records = [r.get("record") for r in bundle.get("records") or [] if isinstance(r, dict) and isinstance(r.get("record"), dict) and r["record"].get("chain_tag") == tag]
    for r in records:
        if r.get("kind") != "ai.usage" or r.get("source_ref") != doc["source_ref"] or not HEX64.match(str(r.get("retrieval_digest"))) \
                or not _whole_number(r.get("passages")) or r["passages"] < 1:
            return lines + [(False, "usage: position %s is not an ai.usage of %s" % (r.get("chain_seq"), doc["source_ref"]))]
    passages = sum(r["passages"] for r in records)
    lines.append((True, "usage: %s was used by %d retrieval(s) (%d passage(s)), all the log holds for it" % (doc["source_ref"], len(records), passages)))
    lines.append((None, "that every retrieval which used this content was recorded in the chain: an auditor checks it against the retrieval records"))
    return lines


def check_spot_check(doc, published=None):
    lines, s = _read_statements(doc.get("chain"), published)
    if s is None:
        return lines
    try:
        selected = select_sample(doc.get("seed"), s["length"], doc.get("sample_size"))
    except ValueError as e:
        return lines + [(False, "spot check: %s" % e)]
    lines.append((True, "spot check: the seed selects %d of %d positions: %s" % (len(selected), s["length"], ", ".join(str(p) for p in sorted(selected)))))
    lines.append((None, "spot check: confirm yourself that block %s has hash %s, and that its height was announced before it was mined"
                  % (doc.get("bitcoin_height", "(height not given)"), doc.get("seed"))))
    found = _records_by_digest(doc.get("records"), lines)
    missing = 0
    for seq in selected:
        link = s["links"].get(seq)
        if link is None:
            lines.append((False, "position %d: not in the statements supplied" % seq))
            missing += 1
            continue
        before = s["links"].get(seq - 1)
        previous = CHAIN_GENESIS if seq == 1 else (before["record_digest"] if before else None)
        line = _check_position(seq, link, s["tag"], found, previous)
        missing += 0 if line[0] else 1
        lines.append(line)
    lines.append((True, "spot check passed: all %d selected records are shown and are the records sealed" % len(selected)) if missing == 0
                 else (False, "spot check FAILED: %d of %d selected records not shown or not the record sealed" % (missing, len(selected))))
    return lines


def field_salt(secret_hex, name):
    """HMAC-SHA256(secret, "riskrouter-disclosable|1|" || name): one salt per field, from a secret that never leaves the firm."""
    if not isinstance(secret_hex, str) or not _SALT.match(secret_hex):
        raise ValueError("the disclosure secret is 16 to 64 bytes written as lowercase hex")
    if not _RECORD_KEY.match(name):
        raise ValueError("field %r is not a record key" % name)
    return hmac.new(bytes.fromhex(secret_hex), ("riskrouter-disclosable|1|" + name).encode("utf-8"), hashlib.sha256).hexdigest()


def field_commitment(field_salt_hex, name, value):
    if not isinstance(field_salt_hex, str) or not HEX64.match(field_salt_hex):
        raise ValueError("a field salt is 32 bytes of lowercase hex")
    return sha256_hex(bytes.fromhex(field_salt_hex) + canonical_record({name: value}).encode("utf-8"))


# Verifiable inference (docs/verifiable-inference.md): two frozen strings.
INFERENCE_MODEL_FORMAT = "riskrouter-inference-model|1"
INFERENCE_NONCE_FORMAT = "riskrouter-inference-nonce|1"


def inference_model_digest(manifest):
    """SHA-256(UTF-8(format + "\\n" + for each file sorted by the UTF-8 bytes of its name: "<sha256> <name>\\n"))."""
    if not isinstance(manifest, list) or not manifest:
        raise ValueError("the manifest names at least one file")
    names = set()
    for f in manifest:
        name, digest = (f or {}).get("name"), (f or {}).get("sha256")
        if not isinstance(name, str) or not name or "\n" in name or "\r" in name or not isinstance(digest, str) or not HEX64.match(digest):
            raise ValueError("each manifest entry is {name, sha256}: a name without line breaks and a 64-hex digest")
        if name in names:
            raise ValueError("%s is named twice" % name)
        names.add(name)
    body = "".join("%s %s\n" % (f["sha256"], f["name"]) for f in sorted(manifest, key=lambda f: f["name"].encode("utf-8")))
    return sha256_hex((INFERENCE_MODEL_FORMAT + "\n" + body).encode("utf-8"))


def inference_nonce(model_digest_hex, input_digest_hex):
    """SHA-256(UTF-8("riskrouter-inference-nonce|1|" + model_digest + "|" + input_digest))."""
    for v in (model_digest_hex, input_digest_hex):
        if not isinstance(v, str) or not HEX64.match(v):
            raise ValueError("the model and input digests are 64 lowercase hex characters")
    return sha256_hex(("%s|%s|%s" % (INFERENCE_NONCE_FORMAT, model_digest_hex, input_digest_hex)).encode("utf-8"))


# Zero-knowledge proofs of inference for linear scoring models (docs/zk-linear.md).
ZK_MODEL_FORMAT = "riskrouter-zk-linear-model|1"
ZK_PROOF_FORMAT = "riskrouter-zk-linear-proof|1"
ZK_SYSTEM = "riskrouter-zk-linear|1"
_ZK_POINT = re.compile(r"^0[23][0-9a-f]{64}$")


def zk_h_point():
    """H by try-and-increment (frozen): returns (counter, point)."""
    counter = 0
    while True:
        x = int(hashlib.sha256(("%s|H|%d" % (ZK_SYSTEM, counter)).encode("utf-8")).hexdigest(), 16)
        if x < P:
            rhs = (x * x * x + A * x + B) % P
            y = pow(rhs, (P + 1) // 4, P)
            if y * y % P == rhs:
                return counter, (x, P - y if y & 1 else y)
        counter += 1


def _zk_decode(h):
    if not isinstance(h, str) or not _ZK_POINT.match(h):
        raise ValueError("a point is 33 bytes, SEC1 compressed, lowercase hex")
    x = int(h[2:], 16)
    if x >= P:
        raise ValueError("a point's x is not below p")
    y = pow((x * x * x + A * x + B) % P, (P + 1) // 4, P)
    if not _on_curve((x, y)):
        raise ValueError("not a point on P-256")
    if (y & 1) != (1 if h[1] == "3" else 0):
        y = P - y
    return x, y


def _zk_int(v, what):
    if isinstance(v, bool) or not isinstance(v, int) or abs(v) > _SAFE:
        raise ValueError("%s is a whole number within +-(2^53 - 1)" % what)
    return v


def zk_model_digest(commitment):
    return sha256_hex(canonical_record(commitment).encode("utf-8"))


def zk_challenge(digest, inputs, score, t_hex):
    h = hashlib.sha256(("%s|%s|%s|%d|%s" % (ZK_PROOF_FORMAT, digest, canonical_record(inputs), score, t_hex)).encode("utf-8")).digest()
    return int.from_bytes(h[:16], "big")


def verify_zk_linear(commitment, proof):
    """True when the committed linear model gives proof["score"] for proof["input"]; otherwise (False, reason)."""
    try:
        if not isinstance(commitment, dict) or commitment.get("format") != ZK_MODEL_FORMAT:
            return False, "the commitment is not %s" % ZK_MODEL_FORMAT
        if not isinstance(proof, dict) or proof.get("format") != ZK_PROOF_FORMAT:
            return False, "the proof is not %s" % ZK_PROOF_FORMAT
        features = commitment.get("features")
        weights = commitment.get("weights") or {}
        if not isinstance(features, list) or not features or len(weights) != len(features):
            return False, "the commitment does not name a weight per feature"
        digest = zk_model_digest(commitment)
        if proof.get("model_digest") != digest:
            return False, "the proof is for another model"
        inputs = proof.get("input")
        if not isinstance(inputs, dict) or sorted(inputs) != sorted(features):
            return False, "the input names exactly the model's features"
        score = _zk_int(proof.get("score"), "the score")
        z_hex = proof.get("z")
        if not isinstance(z_hex, str) or not HEX64.match(z_hex) or int(z_hex, 16) >= N:
            return False, "z is 32 bytes of lowercase hex below the group order"
        cstar = _zk_decode(commitment.get("bias"))
        for f in features:
            cstar = _add(cstar, _mul(_zk_int(inputs[f], "input %s" % f) % N, _zk_decode(weights[f])))
        t = _zk_decode(proof.get("t"))
        e = zk_challenge(digest, inputs, score, proof["t"])
        sg = _mul(score % N, G)
        minus_sg = None if sg is None else (sg[0], (-sg[1]) % P)
        right = _add(t, _mul(e, _add(cstar, minus_sg)))
        left = _mul(int(z_hex, 16), zk_h_point()[1])
        if left == right:
            return True, "the committed model gives score %d for this input; nothing about its weights is shown" % score
        return False, "the proof does not hold: this model does not give this score for this input, or the proof was altered"
    except ValueError as e:
        return False, str(e)


# Zero-knowledge proofs for decision trees (docs/zk-tree.md).
ZK_TREE_MODEL_FORMAT = "riskrouter-zk-tree-model|1"
ZK_TREE_PROOF_FORMAT = "riskrouter-zk-tree-proof|1"
_C128 = 1 << 128


def _neg(pt):
    return None if pt is None else (pt[0], (-pt[1]) % P)


def verify_zk_tree(commitment, proof):
    """(True, why) when the committed tree takes proof["path"] on proof["input"] to proof["output"]; else (False, why)."""
    try:
        if not isinstance(commitment, dict) or commitment.get("format") != ZK_TREE_MODEL_FORMAT:
            return False, "the commitment is not %s" % ZK_TREE_MODEL_FORMAT
        if not isinstance(proof, dict) or proof.get("format") != ZK_TREE_PROOF_FORMAT:
            return False, "the proof is not %s" % ZK_TREE_PROOF_FORMAT
        features, nodes, bits = commitment.get("features"), commitment.get("nodes"), commitment.get("bits")
        if not isinstance(features, list) or not isinstance(nodes, list) or not nodes or not isinstance(bits, int) or not 8 <= bits <= 52:
            return False, "the commitment is not a tree"
        digest = zk_model_digest(commitment)
        if proof.get("model_digest") != digest:
            return False, "the proof is for another model"
        inputs = proof.get("input")
        if not isinstance(inputs, dict) or sorted(inputs) != sorted(features):
            return False, "the input names exactly the model's features"
        x = {f: _zk_int(inputs[f], "input %s" % f) for f in features}
        output = _zk_int(proof.get("output"), "the output")
        path, steps = proof.get("path"), proof.get("steps")
        if not isinstance(path, list) or not path or path[0] != 0 or not isinstance(steps, list) or len(steps) != len(path) - 1:
            return False, "the path does not start at the root or does not match the steps"
        H = zk_h_point()[1]
        pts, checks = [], []
        for si, step in enumerate(steps):
            node = nodes[path[si]] if isinstance(path[si], int) and 0 <= path[si] < len(nodes) else None
            if not isinstance(node, dict) or "leaf" in node or step.get("node") != path[si]:
                return False, "step %d is not at an inner node of the path" % si
            left = path[si + 1] == node.get("left")
            if not left and path[si + 1] != node.get("right"):
                return False, "node %d has no child %s" % (path[si], path[si + 1])
            if node.get("feature") not in x:
                return False, "node %d tests an input that is not a feature" % path[si]
            ct = _zk_decode(node["threshold"])
            xg = _mul(x[node["feature"]] % N, G)
            cd = _add(ct, _neg(xg)) if left else _add(_add(xg, _neg(G)), _neg(ct))
            bl = step.get("bits")
            if not isinstance(bl, list) or len(bl) != bits:
                return False, "step %d does not have %d bits" % (si, bits)
            total = None
            for j, o in enumerate(bl):
                b = _zk_decode(o["b"])
                total = _add(total, _mul(1 << j, b))
                pts += [o["b"], o["a0"], o["a1"]]
                if not re.match(r"^[0-9a-f]{32}$", o.get("c0") or "") or not HEX64.match(o.get("z0") or "") or not HEX64.match(o.get("z1") or ""):
                    return False, "step %d bit %d is malformed" % (si, j)
                checks.append((b, _zk_decode(o["a0"]), _zk_decode(o["a1"]), int(o["c0"], 16), int(o["z0"], 16), int(o["z1"], 16)))
            if total != cd:
                return False, "step %d: the bits do not add up to the committed difference" % si
        last = nodes[path[-1]] if isinstance(path[-1], int) and 0 <= path[-1] < len(nodes) else None
        if not isinstance(last, dict) or "leaf" not in last:
            return False, "the path does not end at a leaf"
        leaf = proof.get("leaf") or {}
        if not HEX64.match(leaf.get("z") or ""):
            return False, "the leaf proof is malformed"
        h = hashlib.sha256(("%s|%s|%s|%s|%d|%s|%s" % (ZK_TREE_PROOF_FORMAT, digest, canonical_record(inputs),
                                                      ",".join(str(i) for i in path), output, ",".join(pts), leaf["t"])).encode("utf-8")).digest()
        e = int.from_bytes(h[:16], "big")
        minus_g = _neg(G)
        for b, a0, a1, c0, z0, z1 in checks:
            c1 = (e - c0) % _C128
            if _mul(z0, H) != _add(a0, _mul(c0, b)) or _mul(z1, H) != _add(a1, _mul(c1, _add(b, minus_g))):
                return False, "a comparison does not hold"
        t = _zk_decode(leaf["t"])
        right = _add(t, _mul(e, _add(_zk_decode(last["leaf"]), _neg(_mul(output % N, G)))))
        if _mul(int(leaf["z"], 16), H) != right:
            return False, "the leaf does not hold this output"
        return True, "the committed tree, on this input, takes path %s to output %d; no threshold or other leaf is shown" % (" > ".join(str(i) for i in path), output)
    except (ValueError, KeyError, TypeError) as err:
        return False, str(err)


# Zero-knowledge proofs for forests and boosted ensembles (docs/zk-forest.md).
ZK_FOREST_MODEL_FORMAT = "riskrouter-zk-forest-model|1"
ZK_FOREST_PROOF_FORMAT = "riskrouter-zk-forest-proof|1"


def verify_zk_forest(commitment, proof):
    """(True, why) when the committed forest gives proof["output"] for proof["input"]; else (False, why)."""
    try:
        if not isinstance(commitment, dict) or commitment.get("format") != ZK_FOREST_MODEL_FORMAT:
            return False, "the commitment is not %s" % ZK_FOREST_MODEL_FORMAT
        if not isinstance(proof, dict) or proof.get("format") != ZK_FOREST_PROOF_FORMAT:
            return False, "the proof is not %s" % ZK_FOREST_PROOF_FORMAT
        features, trees, bits = commitment.get("features"), commitment.get("trees"), commitment.get("bits")
        if not isinstance(features, list) or not isinstance(trees, list) or not trees or not isinstance(bits, int) or not 8 <= bits <= 52:
            return False, "the commitment is not a forest"
        digest = zk_model_digest(commitment)
        if proof.get("model_digest") != digest:
            return False, "the proof is for another model"
        inputs = proof.get("input")
        if not isinstance(inputs, dict) or sorted(inputs) != sorted(features):
            return False, "the input names exactly the model's features"
        x = {f: _zk_int(inputs[f], "input %s" % f) for f in features}
        output = _zk_int(proof.get("output"), "the output")
        ptrees = proof.get("trees")
        if not isinstance(ptrees, list) or len(ptrees) != len(trees):
            return False, "the proof does not have one path per tree"
        H = zk_h_point()[1]
        pts, checks, paths = [], [], []
        total = _zk_decode(commitment["base"])
        for ti, tree in enumerate(trees):
            nodes = tree.get("nodes") if isinstance(tree, dict) else None
            path, steps = ptrees[ti].get("path"), ptrees[ti].get("steps")
            if not isinstance(nodes, list) or not isinstance(path, list) or not path or path[0] != 0 or not isinstance(steps, list) or len(steps) != len(path) - 1:
                return False, "tree %d: the path does not start at the root or does not match the steps" % ti
            for si, step in enumerate(steps):
                node = nodes[path[si]] if isinstance(path[si], int) and 0 <= path[si] < len(nodes) else None
                if not isinstance(node, dict) or "leaf" in node or step.get("node") != path[si]:
                    return False, "tree %d step %d is not at an inner node of the path" % (ti, si)
                left = path[si + 1] == node.get("left")
                if not left and path[si + 1] != node.get("right"):
                    return False, "tree %d: node %d has no child %s" % (ti, path[si], path[si + 1])
                if node.get("feature") not in x:
                    return False, "tree %d: a node tests an input that is not a feature" % ti
                ct = _zk_decode(node["threshold"])
                xg = _mul(x[node["feature"]] % N, G)
                cd = _add(ct, _neg(xg)) if left else _add(_add(xg, _neg(G)), _neg(ct))
                bl = step.get("bits")
                if not isinstance(bl, list) or len(bl) != bits:
                    return False, "tree %d step %d does not have %d bits" % (ti, si, bits)
                acc = None
                for j, o in enumerate(bl):
                    b = _zk_decode(o["b"])
                    acc = _add(acc, _mul(1 << j, b))
                    pts += [o["b"], o["a0"], o["a1"]]
                    if not re.match(r"^[0-9a-f]{32}$", o.get("c0") or "") or not HEX64.match(o.get("z0") or "") or not HEX64.match(o.get("z1") or ""):
                        return False, "tree %d step %d bit %d is malformed" % (ti, si, j)
                    checks.append((b, _zk_decode(o["a0"]), _zk_decode(o["a1"]), int(o["c0"], 16), int(o["z0"], 16), int(o["z1"], 16)))
                if acc != cd:
                    return False, "tree %d step %d: the bits do not add up to the committed difference" % (ti, si)
            last = nodes[path[-1]] if isinstance(path[-1], int) and 0 <= path[-1] < len(nodes) else None
            if not isinstance(last, dict) or "leaf" not in last:
                return False, "tree %d: the path does not end at a leaf" % ti
            total = _add(total, _zk_decode(last["leaf"]))
            paths.append(path)
        sm = proof.get("sum") or {}
        if not HEX64.match(sm.get("z") or ""):
            return False, "the sum proof is malformed"
        h = hashlib.sha256(("%s|%s|%s|%s|%d|%s|%s" % (ZK_FOREST_PROOF_FORMAT, digest, canonical_record(inputs),
                                                      ";".join(",".join(str(i) for i in p) for p in paths), output, ",".join(pts), sm["t"])).encode("utf-8")).digest()
        e = int.from_bytes(h[:16], "big")
        minus_g = _neg(G)
        for b, a0, a1, c0, z0, z1 in checks:
            c1 = (e - c0) % _C128
            if _mul(z0, H) != _add(a0, _mul(c0, b)) or _mul(z1, H) != _add(a1, _mul(c1, _add(b, minus_g))):
                return False, "a comparison does not hold"
        right = _add(_zk_decode(sm["t"]), _mul(e, _add(total, _neg(_mul(output % N, G)))))
        if _mul(int(sm["z"], 16), H) != right:
            return False, "the leaves reached and the base do not add up to this output"
        return True, "the committed forest of %d trees gives output %d for this input; no threshold, leaf value or base is shown" % (len(trees), output)
    except (ValueError, KeyError, TypeError, AttributeError) as err:
        return False, str(err)


# Multi-agent delegation chains (docs/delegation.md).
DELEGATION_FORMAT = "riskrouter-delegation|1"
TOOL_CALL_FORMAT = "riskrouter-tool-call|1"
_AGENT = re.compile(r"^[0-9a-f]{16}\Z")
_TOOL = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:/-]{0,127}\Z")
_DTS = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z\Z")


def _unsigned(obj):
    return {k: v for k, v in obj.items() if k != "signature"}


def delegation_digest(obj):
    """SHA-256 of the RFC 8785 form of a delegation or tool call, signature included."""
    return sha256_hex(canonical_record(obj).encode("utf-8"))


def _signed_by(obj, jwk):
    try:
        return ecdsa_p256_verify(jwk, canonical_record(_unsigned(obj)).encode("utf-8"), obj.get("signature", ""))
    except Exception:
        return False


def verify_delegation_chain(call, delegations, roots=None):
    """(True, chain, why) when the tool call rests on a chain of delegations back to a root (in roots, when given)."""
    def no(why):
        return False, [], why
    try:
        if not isinstance(call, dict) or call.get("format") != TOOL_CALL_FORMAT:
            return no("not a %s statement" % TOOL_CALL_FORMAT)
        key = call.get("agent_key") or {}
        if not _AGENT.match(call.get("agent") or "") or signer_key_id(key) != call["agent"]:
            return no("the call names an agent its key is not")
        if not _signed_by(call, key):
            return no("the call is not signed by the agent it names")
        if not _TOOL.match(call.get("tool") or "") or not HEX64.match(call.get("arguments_digest") or "") \
                or not HEX64.match(call.get("result_digest") or "") or not _DTS.match(call.get("called_at") or ""):
            return no("the call is malformed")
        by_digest = {delegation_digest(d): d for d in (delegations or [])}
        chain, want, holder, tool, at, child = [], call.get("delegation"), call["agent"], call["tool"], call["called_at"], None
        for hop in range(34):
            if hop > 32:
                return no("the chain is deeper than allowed or loops")
            d = by_digest.get(want)
            if d is None:
                return no("delegation %s... is not among those shown" % str(want)[:16])
            if d.get("format") != DELEGATION_FORMAT:
                return no("a link is not a delegation")
            if signer_key_id(d.get("issuer_key") or {"x": "", "y": ""}) != d.get("issuer") or not _signed_by(d, d.get("issuer_key") or {}):
                return no("delegation %s... is not signed by the issuer it names" % want[:16])
            if d.get("subject") != holder:
                return no("delegation %s... was given to %s, not to %s" % (want[:16], d.get("subject"), holder))
            scope = d.get("scope")
            if not isinstance(scope, list) or tool not in scope:
                return no("delegation %s... does not allow %s" % (want[:16], tool))
            if child is not None and not all(t in scope for t in child["scope"]):
                return no("a delegation below %s... allows tools this one does not" % want[:16])
            if not _DTS.match(d.get("issued_at") or "") or not _DTS.match(d.get("not_after") or "") \
                    or at < d["issued_at"] or at > d["not_after"]:
                return no("%s falls outside the window of delegation %s..." % ("a delegation below" if child else "the call", want[:16]))
            if child is not None and child["not_after"] > d["not_after"]:
                return no("a delegation below %s... outlives it" % want[:16])
            if child is not None and child.get("depth") != d.get("depth", -2) + 1:
                return no("the depths do not follow each other")
            chain.insert(0, {"digest": want, "issuer": d["issuer"], "subject": d["subject"], "depth": d.get("depth")})
            if d.get("parent") == "root":
                if d.get("depth") != 0:
                    return no("a root delegation has depth 0")
                if roots is not None and d["issuer"] not in roots:
                    return no("the chain starts at %s, which is not a root you trust" % d["issuer"])
                return True, chain, "%d delegation(s) back to root %s%s" % (len(chain), d["issuer"], "" if roots is not None else " (root not checked: pass --root)")
            if not HEX64.match(d.get("parent") or ""):
                return no("a parent is not a digest")
            holder, at, child, want = d["issuer"], d["issued_at"], d, d["parent"]
        return no("the chain is deeper than allowed or loops")
    except (ValueError, KeyError, TypeError, AttributeError) as err:
        return no(str(err))


# Zero-knowledge regime checks (docs/zk-regime.md).
PREDICATE_FORMAT = "riskrouter-zk-predicate|1"
REGIME_BATCH_FORMAT = "riskrouter-zk-regime-batch|1"
_WORD = {"le": "at most", "ge": "at least", "eq": "equal to"}


# ------------------------------------------------------ ML-DSA (FIPS 204), verification only
# Written separately from tools/mldsa.mjs and held to NIST's ACVP vectors (tests/mldsa.test.mjs).

_MLDSA_Q = 8380417
_MLDSA_PARAMS = {
    "ML-DSA-44": dict(k=4, l=4, tau=39, lam=128, g1=1 << 17, g2=(8380417 - 1) // 88, beta=78, omega=80),
    "ML-DSA-65": dict(k=6, l=5, tau=49, lam=192, g1=1 << 19, g2=(8380417 - 1) // 32, beta=196, omega=55),
    "ML-DSA-87": dict(k=8, l=7, tau=60, lam=256, g1=1 << 19, g2=(8380417 - 1) // 32, beta=120, omega=75),
}


def _mldsa_zetas():
    q = _MLDSA_Q
    return [pow(1753, int("{:08b}".format(i)[::-1], 2), q) for i in range(256)]


_MLDSA_Z = _mldsa_zetas()


def _mldsa_ntt(a):
    q, w, m, ln = _MLDSA_Q, list(a), 0, 128
    while ln >= 1:
        for start in range(0, 256, 2 * ln):
            m += 1
            z = _MLDSA_Z[m]
            for j in range(start, start + ln):
                t = z * w[j + ln] % q
                w[j + ln] = (w[j] - t) % q
                w[j] = (w[j] + t) % q
        ln //= 2
    return w


def _mldsa_intt(a):
    q, w, m, ln = _MLDSA_Q, list(a), 256, 1
    while ln < 256:
        for start in range(0, 256, 2 * ln):
            m -= 1
            z = q - _MLDSA_Z[m]
            for j in range(start, start + ln):
                t = w[j]
                w[j] = (t + w[j + ln]) % q
                w[j + ln] = z * (t - w[j + ln]) % q
        ln *= 2
    return [x * 8347681 % q for x in w]


def _mldsa_bits_to_ints(data, width, count):
    v = int.from_bytes(data, "little")
    mask = (1 << width) - 1
    return [(v >> (width * i)) & mask for i in range(count)]


def _mldsa_ints_to_bits(values, width):
    v = 0
    for i, x in enumerate(values):
        v |= x << (width * i)
    return v.to_bytes(len(values) * width // 8, "little")


def _mldsa_sample_in_ball(seed, tau):
    out = hashlib.shake_256(seed).digest(8 + 1024)
    signs = int.from_bytes(out[:8], "little")
    c, pos = [0] * 256, 8
    for i in range(256 - tau, 256):
        while True:
            if pos >= len(out):
                out = hashlib.shake_256(seed).digest(len(out) * 2)
            j = out[pos]
            pos += 1
            if j <= i:
                break
        c[i] = c[j]
        c[j] = _MLDSA_Q - 1 if (signs >> (i + tau - 256)) & 1 else 1
    return c


def _mldsa_matrix_entry(rho, r, s):
    seed = rho + bytes([s, r])
    n, out, coeffs, pos = 840, None, [], 0
    out = hashlib.shake_128(seed).digest(n)
    while len(coeffs) < 256:
        if pos + 3 > len(out):
            out = hashlib.shake_128(seed).digest(len(out) * 2)
        c = out[pos] | (out[pos + 1] << 8) | ((out[pos + 2] & 0x7F) << 16)
        pos += 3
        if c < _MLDSA_Q:
            coeffs.append(c)
    return coeffs


def _mldsa_decompose(r, g2):
    q = _MLDSA_Q
    r = r % q
    r0 = r % (2 * g2)
    if r0 > g2:
        r0 -= 2 * g2
    if r - r0 == q - 1:
        return 0, r0 - 1
    return (r - r0) // (2 * g2), r0


def verify_mldsa(parameter_set, public_key, message, signature, context=b"", mu=None, internal=False):
    """Pure ML-DSA verification (FIPS 204, Algorithms 3 and 8). internal=True takes message as M'
    itself; mu, when given, replaces H(tr || M')."""
    p = _MLDSA_PARAMS.get(parameter_set)
    if p is None or len(context) > 255:
        return False
    q, k, l = _MLDSA_Q, p["k"], p["l"]
    g1, g2, omega = p["g1"], p["g2"], p["omega"]
    if len(public_key) != 32 + 320 * k:
        return False
    cl = p["lam"] // 4
    zw = 1 + (g1 - 1).bit_length()
    if len(signature) != cl + l * 32 * zw + omega + k:
        return False
    rho = public_key[:32]
    t1 = [_mldsa_bits_to_ints(public_key[32 + 320 * i:32 + 320 * (i + 1)], 10, 256) for i in range(k)]
    c_tilde = signature[:cl]
    z = []
    for i in range(l):
        raw = _mldsa_bits_to_ints(signature[cl + i * 32 * zw:cl + (i + 1) * 32 * zw], zw, 256)
        z.append([g1 - x for x in raw])
    y = signature[cl + l * 32 * zw:]
    h, idx = [[0] * 256 for _ in range(k)], 0
    for i in range(k):
        end = y[omega + i]
        if end < idx or end > omega:
            return False
        first = idx
        while idx < end:
            if idx > first and y[idx - 1] >= y[idx]:
                return False
            h[i][y[idx]] = 1
            idx += 1
    if any(y[i] for i in range(idx, omega)):
        return False
    if max(abs(c) for poly in z for c in poly) >= g1 - p["beta"]:
        return False
    if mu is None:
        m_prime = message if internal else bytes([0, len(context)]) + context + message
        mu = hashlib.shake_256(hashlib.shake_256(public_key).digest(64) + m_prime).digest(64)
    c_hat = _mldsa_ntt(_mldsa_sample_in_ball(c_tilde, p["tau"]))
    z_hat = [_mldsa_ntt([c % q for c in poly]) for poly in z]
    m = (q - 1) // (2 * g2)
    w1_bytes = b""
    for r in range(k):
        acc = [0] * 256
        for s in range(l):
            a = _mldsa_matrix_entry(rho, r, s)
            acc = [(acc[j] + a[j] * z_hat[s][j]) % q for j in range(256)]
        t1_hat = _mldsa_ntt([(c << 13) % q for c in t1[r]])
        w = _mldsa_intt([(acc[j] - c_hat[j] * t1_hat[j]) % q for j in range(256)])
        w1 = []
        for j in range(256):
            r1, r0 = _mldsa_decompose(w[j], g2)
            if h[r][j]:
                r1 = (r1 + 1) % m if r0 > 0 else (r1 - 1) % m
            w1.append(r1)
        w1_bytes += _mldsa_ints_to_bits(w1, (m - 1).bit_length())
    return hmac.compare_digest(hashlib.shake_256(mu + w1_bytes).digest(cl), c_tilde)


PQ_KEY_FORMAT = "riskrouter-pq-key|1"
PQ_HEAD_FORMAT = "riskrouter-pq-head|1"


def verify_pq_head(doc, pq_key, published=None, bundle=None, consistency=None):
    """A post-quantum cosignature of a head (docs/post-quantum.md). Returns a list of (ok, line);
    ok is None for a line that was not checked."""
    out = []
    if not isinstance(doc, dict) or doc.get("format") != PQ_HEAD_FORMAT:
        return [(False, "not a %s cosignature" % PQ_HEAD_FORMAT)]
    if not isinstance(pq_key, dict) or pq_key.get("format") != PQ_KEY_FORMAT or pq_key.get("algorithm") != "ML-DSA-65":
        return [(False, "the key is not a %s ML-DSA-65 key" % PQ_KEY_FORMAT)]
    if doc.get("algorithm") != "ML-DSA-65":
        return [(False, "the cosignature does not use ML-DSA-65")]
    try:
        pk = base64.b64decode(pq_key.get("public_key", ""), validate=True)
        sig = base64.b64decode(doc.get("signature", ""), validate=True)
    except (ValueError, TypeError):
        return [(False, "the key or the signature is not base64")]
    if hashlib.sha256(pk).hexdigest()[:16] != pq_key.get("key_id"):
        return [(False, "the key file's key_id is not its key's")]
    if doc.get("key_id") != pq_key.get("key_id"):
        return [(False, "the cosignature names another key")]
    h = doc.get("head") or {}
    if not isinstance(h.get("tree_size"), int) or isinstance(h.get("tree_size"), bool) or h["tree_size"] < 1 \
            or not HEX64.match(str(h.get("root_hash", ""))) or not isinstance(h.get("timestamp"), str):
        return [(False, "the head is malformed")]
    if doc.get("payload") != head_payload(h):
        return [(False, "the payload is not the one the head produces")]
    if not verify_mldsa("ML-DSA-65", pk, doc["payload"].encode("utf-8"), sig, context=PQ_HEAD_FORMAT.encode("utf-8")):
        return [(False, "the ML-DSA-65 signature does not verify")]
    out.append((True, "pq-head: ML-DSA-65 (FIPS 204) signature by key %s on head %d: post-quantum" % (doc["key_id"], h["tree_size"])))
    if published is not None:
        r = verify_head_signature(h, doc.get("head_signature"), published)
        out.append((r["ok"], "pq-head: the head's ECDSA P-256 signature verifies too" if r["ok"] else "pq-head: " + r["reason"]))
    if bundle is not None:
        bh = (bundle.get("proof") or {}).get("head") or bundle.get("head") or {}
        if not isinstance(bh.get("tree_size"), int) or not HEX64.match(str(bh.get("root_hash", ""))):
            out.append((False, "pq-head: the bundle carries no head"))
        elif bh["tree_size"] == h["tree_size"]:
            same = bh["root_hash"] == h["root_hash"]
            out.append((same, "pq-head: the bundle's proof ends at this cosigned head" if same
                        else "pq-head: the bundle's head has the same size and a different root: two histories"))
        elif bh["tree_size"] > h["tree_size"]:
            out.append((False, "pq-head: the bundle's head is later than this cosigned head; use a later cosignature"))
        elif consistency is None:
            out.append((False, "pq-head: the bundle's head is earlier: pass the log's consistency proof between them (--consistency)"))
        else:
            first, second = consistency.get("first"), consistency.get("second")
            ok = first == bh["tree_size"] and second == h["tree_size"] and isinstance(consistency.get("proof"), list) \
                and verify_consistency(first, second, bh["root_hash"], h["root_hash"], consistency["proof"])
            out.append((bool(ok), "pq-head: the bundle's head %d is an earlier state of the cosigned head %d" % (bh["tree_size"], h["tree_size"]) if ok
                        else "pq-head: the consistency proof does not tie the bundle's head to the cosigned one"))
    return out


GATE_FORMAT = "riskrouter-gate|1"


def verify_gate(doc, published=None):
    """Seal before act (docs/seal-before-act.md): the intent's receipt, the outcome's, and that the
    intent was in the log before the outcome, under the same key. Returns [(ok, line), ...]."""
    i, o = doc.get("intent") or {}, doc.get("outcome") or {}
    lines = [(ok, "intent: " + line) for ok, line in verify_record_bundle(i, published)]
    lines += [(ok, "outcome: " + line) for ok, line in verify_record_bundle(o, published)]
    ie, oe = (i.get("proof") or {}).get("entry") or {}, (o.get("proof") or {}).get("entry") or {}
    ir, orec = i.get("record") or {}, o.get("record") or {}
    if ir.get("kind") != "ai.action-intent" or orec.get("kind") != "ai.action-outcome":
        lines.append((False, "gate: the files are not an ai.action-intent and an ai.action-outcome"))
    elif orec.get("intent_digest") != ie.get("record_digest"):
        lines.append((False, "gate: the outcome does not name this intent"))
    elif orec.get("action_id") != ir.get("action_id"):
        lines.append((False, "gate: the intent and the outcome are of different actions"))
    elif ie.get("distributor_id") != oe.get("distributor_id"):
        lines.append((False, "gate: the intent and the outcome were recorded under different keys"))
    elif not (isinstance(ie.get("leaf_index"), int) and isinstance(oe.get("leaf_index"), int) and ie["leaf_index"] < oe["leaf_index"]):
        lines.append((False, "gate: the outcome is not after the intent in the log"))
    else:
        lines.append((True, "gate: action %s was sealed as intent at leaf %d before its outcome (%s) at leaf %d"
                      % (ir.get("action_id"), ie["leaf_index"], orec.get("status"), oe["leaf_index"])))
    return lines


OVERSIGHT_FORMAT = "riskrouter-oversight|1"
_OVERSIGHT_ACTIONS = ("confirmed", "overridden", "reversed", "not-used", "stopped")


def _b64u_dec(s):
    s = str(s or "")
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def _b64u_enc(b):
    return base64.urlsafe_b64encode(b).decode().rstrip("=")


def _parse_iso(t):
    """An RFC 3339 UTC time as the log writes it (Z, optional fraction)."""
    m = re.match(r"^(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2})(\.\d+)?(Z|\+00:00)$", str(t or ""))
    if not m:
        raise ValueError("not an RFC 3339 UTC time: %r" % t)
    return datetime.strptime(m.group(1), "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc) + timedelta(microseconds=int(float(m.group(2) or 0) * 1e6))


def oversight_challenge(decision_digest, overseer_ref, action):
    """The 32 bytes the passkey signs (docs/signed-oversight.md, frozen)."""
    return hashlib.sha256(("riskrouter-oversight|1|%s|%s|%s" % (decision_digest, overseer_ref, action)).encode("utf-8")).digest()


def verify_oversight(doc, published=None, min_seconds=0):
    """Human oversight bound to a passkey: [(ok, line), ...]; ok None is a note."""
    lines = []
    parts = [("enrolment", doc.get("enrolment") or {}), ("decision", doc.get("decision") or {}), ("oversight", doc.get("oversight") or {})]
    for name, b in parts:
        lines += [(ok, "%s: %s" % (name, line)) for ok, line in verify_record_bundle(b, published)]
    if any(ok is False for ok, _ in lines):
        return lines
    en, ov = parts[0][1].get("record") or {}, parts[2][1].get("record") or {}
    ee, de, oe = [((b.get("proof") or {}).get("entry") or {}) for _, b in parts]

    def fail(m):
        return lines + [(False, "oversight: " + m)]
    if en.get("kind") != "ai.overseer-key" or ov.get("kind") != "ai.signed-oversight":
        return fail("the records are not an ai.overseer-key and an ai.signed-oversight")
    if ov.get("decision_digest") != de.get("record_digest"):
        return fail("the oversight names another decision")
    if ov.get("overseer_ref") != en.get("overseer_ref") or ov.get("credential_ref") != en.get("credential_ref"):
        return fail("signed with a passkey enrolled for someone else")
    if not (ee.get("distributor_id") == de.get("distributor_id") == oe.get("distributor_id")):
        return fail("the records were sealed under different keys")
    if not (ee.get("leaf_index", 1 << 62) < oe.get("leaf_index", -1) and de.get("leaf_index", 1 << 62) < oe.get("leaf_index", -1)):
        return fail("the enrolment or the decision was sealed after the oversight")
    pk = doc.get("public_key") or {}
    if pk.get("kty") != "EC" or pk.get("crv") != "P-256":
        return fail("the key is not a P-256 JWK")
    tp = _b64u_enc(hashlib.sha256(('{"crv":"P-256","kty":"EC","x":"%s","y":"%s"}' % (pk.get("x"), pk.get("y"))).encode("utf-8")).digest())
    if tp != en.get("key_thumbprint"):
        return fail("the public key in the file is not the one enrolled")
    a = doc.get("assertion") or {}
    if hashlib.sha256(_b64u_dec(a.get("credential_id"))).hexdigest() != en.get("credential_ref"):
        return fail("the assertion names another credential")
    adig = hashlib.sha256(("riskrouter-oversight-assertion|1|%s|%s|%s" % (a.get("authenticator_data"), a.get("client_data_json"), a.get("signature"))).encode("utf-8")).hexdigest()
    if adig != ov.get("assertion_digest"):
        return fail("the assertion is not the one sealed")
    if ov.get("action") not in _OVERSIGHT_ACTIONS:
        return fail("the action is not one the pack names")
    try:
        cd = json.loads(_b64u_dec(a.get("client_data_json")).decode("utf-8"))
    except ValueError:
        return fail("clientDataJSON is not JSON")
    want = _b64u_enc(oversight_challenge(ov["decision_digest"], ov["overseer_ref"], ov["action"]))
    if cd.get("type") != "webauthn.get":
        return fail("clientDataJSON is not a webauthn.get")
    if cd.get("challenge") != want:
        return fail("the passkey signed another challenge: another decision, person or action")
    if cd.get("origin") != ov.get("origin") or cd.get("crossOrigin") is True:
        return fail("signed on another origin than %s" % ov.get("origin"))
    ad = _b64u_dec(a.get("authenticator_data"))
    if len(ad) < 37 or ad[:32] != hashlib.sha256(str(ov.get("rp_id")).encode("utf-8")).digest():
        return fail("the authenticator data is for another relying party")
    if not ad[32] & 0x01 or not ad[32] & 0x04:
        return fail("the user was not present and verified (UP and UV flags)")
    sig = _b64u_dec(a.get("signature"))
    try:
        r, s_ = _kids(sig, _tlv(sig))
        raw = int.from_bytes(_val(sig, r), "big").to_bytes(32, "big") + int.from_bytes(_val(sig, s_), "big").to_bytes(32, "big")
    except (ValueError, IndexError, OverflowError):
        return fail("the signature is not a DER ECDSA signature")
    if not ecdsa_p256_verify(pk, ad + hashlib.sha256(_b64u_dec(a.get("client_data_json"))).digest(), base64.b64encode(raw).decode()):
        return fail("the assertion's signature does not verify with the enrolled key")
    secs = int(round((_parse_iso(oe.get("created_at")) - _parse_iso(de.get("created_at"))).total_seconds()))
    if secs < min_seconds:
        return fail("%d s between the decision's seal and the oversight's, less than %d" % (secs, min_seconds))
    lines.append((True, "oversight: %s %s the decision with the enrolled passkey, user verified, %d s after the decision was sealed"
                   % (ov["overseer_ref"], ov["action"], secs)))
    lines.append((None, "not shown: that the person read or understood the output, that the authenticator is genuine, or that nobody else held it"))
    return lines


TENANT_EXIT_FORMAT = "riskrouter-tenant-exit|1"
_CONT_FIELDS = ("from_chain_tag", "from_length", "from_last_record_digest", "from_tree_size", "from_root_hash", "from_statement_digest")


def verify_tenant_exit(doc, published=None, continuation_keys=None):
    """A tenant's whole history taken to a new provider (docs/tenant-exit.md): [(ok, line), ...]; ok None is a note."""
    pages = doc.get("chain") if isinstance(doc.get("chain"), list) else [doc.get("chain")]
    receipts = doc.get("receipts") or []
    comp = check_completeness({"chain": pages, "records": [{"record": r.get("record"), "salt_hex": r.get("salt_hex")} for r in receipts]}, published)
    lines = [(ok, "history: " + line) for ok, line in comp]
    if any(ok is False for ok, _ in comp):
        return lines
    last = next((p for p in pages if p.get("to") == p.get("length")), pages[-1])
    links = {l["chain_seq"]: l for p in pages for l in (p.get("links") or [])}
    if len(receipts) != last["length"]:
        return lines + [(False, "isolation: %d receipts for a chain of %d" % (len(receipts), last["length"]))]
    seen = set()
    for r in receipts:
        rec, e = r.get("record") or {}, (r.get("proof") or {}).get("entry") or {}
        link = links.get(rec.get("chain_seq"))
        if rec.get("chain_tag") != last["chain_tag"] or link is None or link["chain_seq"] in seen:
            return lines + [(False, "isolation: a receipt is not of this tenant's chain, or appears twice")]
        seen.add(link["chain_seq"])
        if e.get("record_digest") != link["record_digest"] or e.get("leaf_index") != link["leaf_index"]:
            return lines + [(False, "the receipt for position %d proves another entry than the chain lists" % link["chain_seq"])]
        bad = [line for ok, line in verify_record_bundle(r, published) if ok is False]
        if bad:
            return lines + [(False, "receipt for position %d: %s" % (link["chain_seq"], bad[0]))]
    lines.append((True, "isolation: one receipt per position of this tenant's chain, nothing else; each verifies on its own"))
    c = doc.get("continuation")
    if c:
        if continuation_keys is None:
            lines.append((None, "continuation: no key given for the new log (--continuation-key)"))
        else:
            bad = [line for ok, line in verify_record_bundle(c, continuation_keys) if ok is False]
            if bad:
                return lines + [(False, "continuation: " + bad[0])]
            final_links = last.get("links") or []
            want = {"from_chain_tag": last["chain_tag"], "from_length": last["length"],
                    "from_last_record_digest": final_links[-1]["record_digest"] if final_links else None,
                    "from_tree_size": int(last["head"]["tree_size"]), "from_root_hash": last["head"]["root_hash"],
                    "from_statement_digest": hashlib.sha256(chain_payload(last).encode("utf-8")).hexdigest()}
            rec = c.get("record") or {}
            if rec.get("kind") != "tenant.continuation" or any(rec.get(k) != want[k] for k in _CONT_FIELDS):
                return lines + [(False, "continuation: it does not continue this history")]
            if not str((c.get("proof") or {}).get("entry", {}).get("created_at")) > str(final_links[-1]["created_at"] if final_links else ""):
                return lines + [(False, "continuation: sealed before the last record of the old history")]
            lines.append((True, "continuation: the new log sealed that this history continues there after position %d" % last["length"]))
    lines.append((None, "not shown: that the vendor sealed every record it should have"))
    return lines


QUERY_DOSSIER_FORMAT = "riskrouter-query-dossier|1"
_QUERY_OPS = ("eq", "ne", "lt", "le", "gt", "ge", "between", "in", "exists")


def _q_scalar(v):
    return isinstance(v, (str, bool)) or v is None or (isinstance(v, int) and abs(v) <= 2 ** 53 - 1)


def query_digest(q):
    """SHA-256 of the query's canonical form under the record profile (docs/query-dossier.md, frozen)."""
    return hashlib.sha256(canonical_record({"require": q["require"], "where": q["where"]}).encode("utf-8")).hexdigest()


def _q_same(a, b):
    return canonical_record({"v": a}) == canonical_record({"v": b})


def _q_cmp(a, b):
    if isinstance(a, bool) or isinstance(b, bool):
        return None
    if isinstance(a, str) and isinstance(b, str):
        ua, ub = a.encode("utf-16-be"), b.encode("utf-16-be")  # code-unit order, as JavaScript compares strings
        return (ua > ub) - (ua < ub)
    if isinstance(a, int) and isinstance(b, int):
        return (a > b) - (a < b)
    return None


def _q_holds(c, shown):
    f, op, v = c["field"], c["op"], c["value"]
    if op == "exists":
        return (f in shown) == v
    if f not in shown:
        return False
    x = shown[f]
    if op == "eq":
        return _q_same(x, v)
    if op == "ne":
        return not _q_same(x, v)
    if op == "in":
        return any(_q_same(x, y) for y in v)
    if op == "between":
        lo, hi = _q_cmp(x, v[0]), _q_cmp(x, v[1])
        return lo is not None and hi is not None and lo >= 0 and hi <= 0
    r = _q_cmp(x, v)
    return r is not None and {"lt": r < 0, "le": r <= 0, "gt": r > 0, "ge": r >= 0}[op]


def verify_query_dossier(doc, published=None):
    """A supervisor's question answered over a whole chain (docs/query-dossier.md): [(ok, line), ...]; ok None is a note."""
    q = doc.get("query") or {}
    try:
        conds = list(q.get("where", [])) + list(q.get("require", []))
        for c in conds:
            if not re.match(r"^[a-z][a-z0-9_]{0,63}$", str(c.get("field"))) or c.get("op") not in _QUERY_OPS:
                raise ValueError("a condition is not { field, op, value }")
            v = c.get("value")
            if c["op"] in ("between", "in"):
                if not isinstance(v, list) or not v or not all(_q_scalar(x) for x in v) or (c["op"] == "between" and len(v) != 2):
                    raise ValueError("%s %s needs a list" % (c["field"], c["op"]))
            elif c["op"] == "exists":
                if not isinstance(v, bool):
                    raise ValueError("exists needs true or false")
            elif not _q_scalar(v):
                raise ValueError("a value is a string, a whole number, true, false or null")
        q = {"where": [{"field": c["field"], "op": c["op"], "value": c["value"]} for c in q.get("where", [])],
             "require": [{"field": c["field"], "op": c["op"], "value": c["value"]} for c in q.get("require", [])]}
    except (ValueError, AttributeError, TypeError) as e:
        return [(False, "query: %s" % e)]
    if doc.get("query_digest") != query_digest(q):
        return [(False, "query: query_digest is not this query's")]
    names = sorted({c["field"] for c in q["where"] + q["require"]})
    pages = doc.get("chain") if isinstance(doc.get("chain"), list) else [doc.get("chain")]
    links, length, tag, lines = {}, None, None, []
    for p in pages:
        r_lines, r_links = verify_chain_statement(p, published)
        bad = [l for l in r_lines if l[0] is False]
        if bad or r_links is None:
            return bad or [(False, "chain: the statement cannot be read")]
        if tag is not None and (p.get("chain_tag") != tag or p.get("length") != length):
            return [(False, "chain: the pages are not one statement")]
        tag, length = p.get("chain_tag"), p.get("length")
        for l in p.get("links") or []:
            links[l["chain_seq"]] = l
    if any(s not in links for s in range(1, length + 1)):
        return [(False, "chain: a position is not in the statements supplied")]
    positions = doc.get("positions") or []
    if len(positions) != length:
        return [(False, "%d disclosures for a chain of %d: every position must be shown" % (len(positions), length))]
    shown = []
    for i, b in enumerate(positions):
        seq, link, e = i + 1, links[i + 1], (b.get("proof") or {}).get("entry") or {}
        if e.get("record_digest") != link["record_digest"] or e.get("leaf_index") != link["leaf_index"]:
            return [(False, "position %d: the disclosure is of another record than the chain lists" % seq)]
        bad = [line for ok, line in verify_disclosure(b, published) if ok is False]
        if bad:
            return [(False, "position %d: %s" % (seq, bad[0]))]
        sealed = list(((b.get("record") or {}).get("fields") or {}).keys())
        disclosed = list((b.get("disclosed") or {}).keys())
        if any(n not in names for n in disclosed):
            return [(False, "position %d: shows a field the query does not name" % seq)]
        if any(n in sealed and n not in disclosed for n in names):
            return [(False, "position %d: keeps sealed a field the query needs" % seq)]
        shown.append((seq, {n: b["disclosed"][n]["value"] for n in disclosed}))
    lines.append((True, "every position of the chain shown, each the record sealed there, each showing only %s" % ", ".join(names)))
    matching = [(s, f) for s, f in shown if all(_q_holds(c, f) for c in q["where"])]
    failing = [s for s, f in matching if not all(_q_holds(c, f) for c in q["require"])]
    a = doc.get("answer") or {}
    got = {"population": length, "matching": len(matching), "meeting_requirement": len(matching) - len(failing), "failing_positions": failing}
    if any(a.get(k) != got[k] for k in got):
        return lines + [(False, "answer: the dossier says %s matching, the records give %d" % (a.get("matching"), len(matching)))]
    lines.append((True, "answer: %d of %d match; %d meet the requirement%s" % (len(matching), length, got["meeting_requirement"],
                  "" if not failing else "; positions %s do not" % ", ".join(str(x) for x in failing))))
    lines.append((None, "not shown: that the sealed values were true, or that every relevant record was put in the chain"))
    return lines


GUARDRAIL_FORMAT = "riskrouter-guardrail-check|1"


def guardrail_score(a, b):
    """Cosine similarity in basis points, exact: trunc(10000 * dot / isqrt(|a|^2 |b|^2)) (docs/guardrails.md)."""
    import math
    dot = sum(x * y for x, y in zip(a, b))
    den = math.isqrt(sum(x * x for x in a) * sum(y * y for y in b))
    if den == 0:
        raise ValueError("a zero vector has no direction")
    q = abs(10000 * dot) // den
    return q if dot >= 0 else -q


def verify_guardrail_check(doc, published=None):
    """What a semantic guardrail computed, against what it sealed: [(ok, line), ...]; ok None is a note."""
    lines = list(verify_record_bundle(doc.get("bundle") or {}, published))
    if any(ok is False for ok, _ in lines):
        return lines
    r = (doc.get("bundle") or {}).get("record") or {}
    o, refs = doc.get("opening") or {}, doc.get("references") or []

    def ints(v):
        return isinstance(v, list) and v and all(isinstance(x, int) and not isinstance(x, bool) for x in v)
    if r.get("kind") != "ai.guardrail-check":
        return lines + [(False, "guardrail: not an ai.guardrail-check record")]
    if not ints(o.get("embedding")) or not re.match(r"^[0-9a-f]{32,128}$", str(o.get("salt_hex"))):
        return lines + [(False, "guardrail: the opening is not an embedding of whole numbers and a salt")]
    e = o["embedding"]
    if hashlib.sha256(("riskrouter-embedding|1|%s|%s" % (o["salt_hex"], ",".join(str(x) for x in e))).encode()).hexdigest() != r.get("embedding_digest") or len(e) != r.get("dimensions"):
        return lines + [(False, "guardrail: the embedding is not the one sealed")]
    if not refs or any(not isinstance(x.get("ref"), str) or not ints(x.get("vector")) or len(x["vector"]) != len(e) for x in refs):
        return lines + [(False, "guardrail: the references are not of the embedding's length")]
    ref_text = "riskrouter-reference-set|1\n" + "".join("%s|%s\n" % (x["ref"], ",".join(str(v) for v in x["vector"])) for x in refs)
    if hashlib.sha256(ref_text.encode()).hexdigest() != r.get("reference_set_digest") or len(refs) != r.get("references"):
        return lines + [(False, "guardrail: the references are not the set sealed")]
    best = None
    for x in refs:
        s = guardrail_score(e, x["vector"])
        if best is None or s > best[0]:
            best = (s, x["ref"])
    if best[0] != r.get("score_bp") or best[1] != r.get("nearest_ref"):
        return lines + [(False, "guardrail: recomputed, the score is %d; the record sealed %s" % (best[0], r.get("score_bp")))]
    d = r.get("direction")
    within = best[0] >= r.get("threshold_bp") if d == "at-least" else best[0] <= r.get("threshold_bp") if d == "at-most" else None
    if within is None or ("within" if within else "outside") != r.get("result"):
        return lines + [(False, "guardrail: the result does not follow from the score and the threshold")]
    lines.append((True, "guardrail %s: score %d bp against %s (%s %d): %s, recomputed exactly and as sealed" % (r.get("policy_ref"), best[0], best[1], d, r["threshold_bp"], r["result"])))
    lines.append((None, "not shown: that the embedding captures the output's meaning, or that an output within bounds was harmless"))
    return lines


MASS_LINEAGE_FORMAT = "riskrouter-mass-lineage|1"
BALANCE_FORMAT = "riskrouter-zk-mass-balance|1"
SHARE_FORMAT = "riskrouter-zk-share|1"


def _sum_points(hexes):
    acc = None
    for h in hexes:
        acc = _add(acc, _zk_decode(h))
    return acc


def verify_zk_balance(p):
    """(True, why) when the committed inputs equal outputs plus losses (docs/mass-balance.md)."""
    try:
        if p.get("format") != BALANCE_FORMAT:
            return False, "not a balance proof"
        ins, outs, losses = p.get("inputs"), p.get("outputs"), p.get("losses")
        if not all(isinstance(x, list) for x in (ins, outs, losses)) or not ins or not outs or not HEX64.match(p.get("z") or ""):
            return False, "the balance proof is malformed"
        d = _add(_add(_sum_points(ins), _neg(_sum_points(outs))), _neg(_sum_points(losses)))
        text = "%s|%s|%s|%s|%s|%s|%s" % (BALANCE_FORMAT, p["quantity"], p["context"], ",".join(ins), ",".join(outs), ",".join(losses), p["t"])
        e = int.from_bytes(hashlib.sha256(text.encode("utf-8")).digest()[:16], "big")
        H = zk_h_point()[1]
        ok = _mul(int(p["z"], 16), H) == _add(_zk_decode(p["t"]), _mul(e, d))
        return (True, "%s balances" % p["quantity"]) if ok else (False, "%s: the committed quantities do not balance" % p["quantity"])
    except (ValueError, KeyError, TypeError, AttributeError) as err:
        return False, str(err)


def verify_zk_share(p):
    """(True, why) when 10000*part - min_bp*whole >= 0 for the committed values."""
    try:
        if p.get("format") != SHARE_FORMAT:
            return False, "not a share proof"
        mb, bits = p.get("min_bp"), p.get("bits")
        if not isinstance(mb, int) or not 0 <= mb <= 10000 or not isinstance(bits, int) or not 1 <= bits <= 52:
            return False, "min_bp or bits is out of range"
        bl = p.get("bits_proof")
        if not isinstance(bl, list) or len(bl) != bits:
            return False, "the range proof has the wrong number of bits"
        H = zk_h_point()[1]
        cd = _add(_mul(10000, _zk_decode(p["part"])), _neg(_mul(mb, _zk_decode(p["whole"]))))
        acc, pts, checks = None, [], []
        for j, o in enumerate(bl):
            b = _zk_decode(o["b"])
            acc = _add(acc, _mul(1 << j, b))
            pts += [o["b"], o["a0"], o["a1"]]
            checks.append((b, _zk_decode(o["a0"]), _zk_decode(o["a1"]), int(o["c0"], 16), int(o["z0"], 16), int(o["z1"], 16)))
        if acc != cd:
            return False, "the bits do not add up to the committed difference"
        text = "%s|%s|%s|%d|%d|%s|%s" % (SHARE_FORMAT, p["part"], p["whole"], mb, bits, p["context"], ",".join(pts))
        e = int.from_bytes(hashlib.sha256(text.encode("utf-8")).digest()[:16], "big")
        for b, a0, a1, c0, z0, z1 in checks:
            c1 = (e - c0) % _C128
            if _mul(z0, H) != _add(a0, _mul(c0, b)) or _mul(z1, H) != _add(a1, _mul(c1, _add(b, _neg(G)))):
                return False, "the proof does not hold"
        return True, "the part is at least %.2f%% of the whole" % (mb / 100)
    except (ValueError, KeyError, TypeError, AttributeError) as err:
        return False, str(err)


def verify_mass_lineage(doc, published=None):
    """Mass balance across a supply chain (docs/mass-balance.md): [(ok, line), ...]; ok None is a note."""
    steps = doc.get("steps") or []
    if not steps:
        return [(False, "lineage: no step")]
    outputs, parties, lines = {}, set(), []
    for n, st in enumerate(steps, 1):
        bad = [line for ok, line in verify_record_bundle(st.get("bundle") or {}, published) if ok is False]
        if bad:
            return [(False, "step %d: %s" % (n, bad[0]))]
        r = st["bundle"]["record"]
        qs = r.get("quantities") or []
        if r.get("kind") != "supply.step" or not qs:
            return [(False, "step %d is not a supply.step record" % n)]
        ctx = hashlib.sha256(("riskrouter-mass-step|1|%s|%s" % (r.get("party_ref"), r.get("step_ref"))).encode("utf-8")).hexdigest()
        parties.add(r.get("party_ref"))
        need = []
        for i in r.get("inputs") or []:
            if i.get("origin"):
                need += [i["commitments"][q] for q in qs]
                continue
            src = outputs.get(i.get("batch_ref"))
            if src is None or src["used"] or any(src["c"].get(q) != i["commitments"].get(q) for q in qs):
                return [(False, "step %d: %s is not an earlier output, is used twice, or is declared with other quantities" % (n, i.get("batch_ref")))]
            src["used"] = True
        for o in (r.get("outputs") or []) + (r.get("losses") or []):
            need += [o["commitments"][q] for q in qs]
        ranges = {p.get("commitment"): p for p in (st.get("proofs") or {}).get("ranges") or []}
        for c in need:
            p = ranges.get(c)
            if p is None or p.get("op") != "ge" or p.get("bound") != 0 or p.get("context") != ctx or not verify_zk_predicate(p)[0]:
                return [(False, "step %d: a committed quantity has no valid proof that it is at least 0" % n)]
        for q in qs:
            p = ((st.get("proofs") or {}).get("balance") or {}).get(q) or {}
            lst = lambda key: [x["commitments"][q] for x in (r.get(key) or [])]
            if p.get("context") != ctx or p.get("quantity") != q or p.get("inputs") != lst("inputs") or p.get("outputs") != lst("outputs") or p.get("losses") != lst("losses"):
                return [(False, "step %d: the %s balance proof is not over the quantities sealed" % (n, q))]
            ok, why = verify_zk_balance(p)
            if not ok:
                return [(False, "step %d: %s" % (n, why))]
        for o in r.get("outputs") or []:
            if o["batch_ref"] in outputs:
                return [(False, "%s is put out twice" % o["batch_ref"])]
            outputs[o["batch_ref"]] = {"c": o["commitments"], "used": False}
    lines.append((True, "%d steps by %d parties: every quantity balances, every output and loss is at least 0, every bought batch is its seller's, used once" % (len(steps), len(parties))))
    for c in doc.get("claims") or []:
        b = outputs.get(c.get("batch_ref"))
        p = c.get("proof") or {}
        if b is None or p.get("part") != b["c"].get(c.get("part")) or p.get("whole") != b["c"].get(c.get("whole")) or p.get("min_bp") != c.get("min_bp") or p.get("context") != "claim|%s" % c.get("batch_ref"):
            return lines + [(False, "the claim on %s is not over its sealed quantities" % c.get("batch_ref"))]
        ok, why = verify_zk_share(p)
        if not ok:
            return lines + [(False, "claim on %s: %s" % (c["batch_ref"], why))]
        lines.append((True, "claim: in %s, %s is at least %.2f%% of %s" % (c["batch_ref"], c["part"], c["min_bp"] / 100, c["whole"])))
    lines.append((None, "not shown: that the quantities were measured truly, or that every input was declared"))
    return lines


WEIGHT_SPOT_FORMAT = "riskrouter-weight-spot-check|1"
_TILE = 1 << 20


def weight_tile_leaf(name, index, data):
    """SHA-256(0x00 || "riskrouter-weight-tile|1|name|index|" || bytes), hex (docs/weight-spot-checks.md)."""
    return hashlib.sha256(b"\x00" + ("riskrouter-weight-tile|1|%s|%d|" % (name, index)).encode("utf-8") + data).hexdigest()


def select_tiles(seed, tiles, sample):
    if not HEX64.match(seed or ""):
        raise ValueError("the seed is 64 lowercase hex characters")
    limit = (1 << 64) - ((1 << 64) % tiles)
    out, seen, c = [], set(), 0
    while len(out) < min(sample, tiles):
        x = int.from_bytes(hashlib.sha256(("riskrouter-weight-check|1|%s|%d|%d" % (seed, tiles, c)).encode("utf-8")).digest()[:8], "big")
        c += 1
        if x >= limit:
            continue
        if x % tiles not in seen:
            seen.add(x % tiles)
            out.append(x % tiles)
    return out


def verify_weight_spot_check(doc, published=None):
    """Spot-checked weight tiles against a sealed commitment: [(ok, line), ...]; ok None is a note."""
    lines = list(verify_record_bundle(doc.get("commitment") or {}, published))
    if any(ok is False for ok, _ in lines):
        return lines
    r = doc["commitment"]["record"]
    files = r.get("files") or []
    if r.get("kind") != "ai.weights-commitment" or r.get("tile_size") != _TILE or sum(f["tiles"] for f in files) != r.get("tiles") \
            or any(f["tiles"] != max(1, -(-f["size"] // _TILE)) for f in files):
        return lines + [(False, "weights: not an ai.weights-commitment whose files add up")]
    sh = doc.get("seed_head")
    if sh:
        sig = verify_head_signature(sh.get("head") or {}, sh.get("signature"), published) if published is not None else {"ok": False, "reason": "no key"}
        if not sig.get("ok") or sh["head"].get("root_hash") != doc.get("seed") or not int(sh["head"]["tree_size"]) > doc["commitment"]["proof"]["entry"]["leaf_index"] + 1:
            return lines + [(False, "weights: the seed head does not verify, is not the seed, or is not later than the commitment")]
        lines.append((True, "weights: the seed is the root of a head signed after the commitment"))
    else:
        lines.append((None, "weights: the seed is the checker's own"))
    want = select_tiles(doc.get("seed"), r["tiles"], doc.get("sample") or 0)
    tiles = doc.get("tiles") or []
    if [t.get("position") for t in tiles] != want:
        return lines + [(False, "weights: the answer is not the tiles the seed selects")]
    for t in tiles:
        base, at = 0, None
        for f in files:
            if t["position"] < base + f["tiles"]:
                at = (f["name"], t["position"] - base, f["size"])
                break
            base += f["tiles"]
        if at is None or at[0] != t.get("name") or at[1] != t.get("index"):
            return lines + [(False, "weights: tile %d is named as another file or place" % t["position"])]
        data = base64.b64decode(t.get("data_b64") or "")
        if len(data) != max(0, min(_TILE, at[2] - at[1] * _TILE)):
            return lines + [(False, "weights: tile %d has the wrong length" % t["position"])]
        if not verify_inclusion(t["position"], r["tiles"], weight_tile_leaf(at[0], at[1], data), t.get("path") or [], r["weights_root"]):
            return lines + [(False, "weights: tile %d is not the committed one" % t["position"])]
    lines.append((True, "weights: %d of %d tiles drawn by the seed are exactly the committed ones" % (len(tiles), r["tiles"])))
    lines.append((None, "not shown: that the server computed with these weights, or that tiles not drawn match"))
    return lines


RESTORE_DRILL_FORMAT = "riskrouter-restore-drill|1"


def _drill_time(t):
    """Seconds since the epoch for an RFC 3339 UTC time ("...Z", with or without a fraction)."""
    import datetime as _dt
    base, _, frac = t.rstrip("Z").partition(".")
    return _dt.datetime.strptime(base, "%Y-%m-%dT%H:%M:%S").replace(tzinfo=_dt.timezone.utc).timestamp() + (float("0." + frac) if frac else 0)


def verify_drill_receipt(doc, published=None):
    """A restore drill's sealed result (docs/restore-drill-receipts.md): [(ok, line), ...]; ok None is a note."""
    import re as _re
    lines = list(verify_record_bundle(doc.get("bundle") or {}, published))
    if any(ok is False for ok, _ in lines):
        return lines
    r = doc["bundle"]["record"]
    hx = _re.compile(r"^[0-9a-f]{64}$")
    checks = r.get("checks")
    is_count = lambda n: isinstance(n, int) and not isinstance(n, bool) and n >= 0
    if r.get("kind") != "backup.restore-drill":
        return lines + [(False, "drill: not a backup.restore-drill record")]
    if not isinstance(r.get("drilled_at"), str) or r.get("record_id") != "drill-" + r["drilled_at"][:10] or not _re.match(r"^\d{4}-\d{2}-\d{2}$", r["drilled_at"][:10]):
        return lines + [(False, "drill: the record is not named for the day it ran")]
    if not hx.match(r.get("backup_sha256") or "") or any(f in r and not hx.match(str(r[f])) for f in ("ledger_head", "evidence_root")):
        return lines + [(False, "drill: a digest is not SHA-256 hex")]
    if not is_count(r.get("ledger_entries")) or not is_count(r.get("evidence_leaves")):
        return lines + [(False, "drill: the counts are not whole numbers")]
    if not isinstance(checks, list) or not checks or any(not isinstance(c, dict) or not isinstance(c.get("name"), str) or not c["name"] or c.get("result") not in ("pass", "fail") for c in checks):
        return lines + [(False, "drill: the checks are not a list of named passes and fails")]
    if r.get("result") not in ("passed", "failed") or (r["result"] == "passed") != all(c["result"] == "pass" for c in checks):
        return lines + [(False, "drill: the result does not agree with the checks")]
    sealed = ((doc["bundle"].get("proof") or {}).get("entry") or {}).get("created_at")
    if sealed and _drill_time(sealed) < _drill_time(r["drilled_at"]) - 60:
        return lines + [(False, "drill: the log holds the record from before the drill says it ran")]
    passed = sum(1 for c in checks if c["result"] == "pass")
    lines.append((True, "drill %s: %d check(s), %d passed; %d ledger entries, %d evidence leaves; sealed %s" % (r["drilled_at"], len(checks), passed, r["ledger_entries"], r["evidence_leaves"], sealed or "in the log")))
    lines.append((None, "drill: the backup itself (whoever holds it can check its SHA-256 against the one sealed)"))
    if r["result"] == "failed":
        lines.append((False, "drill: the drill itself failed: " + next(c["name"] for c in checks if c["result"] == "fail")))
    lines.append((None, "not shown: that the backup held everything the production database held"))
    return lines

HISTORY_FORMAT = "riskrouter-history-receipt|1"


def history_links_from_journal(text, tag):
    """The links of one chain, rebuilt from a recorder journal: recorded entries only, in chain order."""
    entries = {}
    for raw in text.split("\n"):
        if not raw.strip():
            continue
        try:
            l = json.loads(raw)
        except ValueError:
            continue
        d = l.get("record_digest") if isinstance(l, dict) else None
        if not isinstance(d, str) or not HEX64.match(d):
            continue
        e = entries.setdefault(d, {"record_digest": d})
        if l.get("type") == "pending" and l.get("chain_tag"):
            e["chain_tag"], e["chain_seq"] = l["chain_tag"], l.get("chain_seq")
        if l.get("type") == "recorded":
            e["leaf_index"], e["created_at"] = l.get("leaf_index"), l.get("created_at")
    out = [{"chain_seq": e["chain_seq"], "leaf_index": e["leaf_index"], "created_at": e["created_at"], "record_digest": e["record_digest"]}
           for e in entries.values() if e.get("chain_tag") == tag and _whole_number(e.get("leaf_index"))]
    return sorted(out, key=lambda e: e["chain_seq"])


def _default_witness_trust():
    here = os.path.dirname(os.path.abspath(__file__))
    for base in (os.path.join(here, "..", "..", "anchors", "checkpoint"), os.path.join(here, "anchors", "checkpoint")):
        try:
            vkey = open(os.path.join(base, "log.vkey"), "r", encoding="utf-8").read().strip()
            witnesses = [w["vkey"] for w in _load(os.path.join(base, "witnesses.json"))["witnesses"]]
            return vkey, witnesses
        except (OSError, ValueError, KeyError, TypeError):
            continue
    return None, []


def verify_history_receipt(doc, published=None, links=None, log_vkey=None, witness_vkeys=None):
    """A fixed-size receipt for a whole chain (docs/history-receipts.md): [(ok, line), ...]; ok None is a note."""
    st = doc.get("chain") if isinstance(doc, dict) else None
    if not isinstance(st, dict) or st.get("format") != "riskrouter-evidence-chain|v1" \
            or not HEX64.match(str(st.get("chain_tag"))) or not HEX64.match(str(st.get("links_digest"))):
        return [(False, "history: carries no chain statement")]
    length = st.get("length")
    if not _whole_number(length) or length < 0 or st.get("from") != 1 or st.get("to") != length:
        return [(False, "history: the statement is not of the whole chain (from 1 to its length)")]
    head = st.get("head")
    try:
        size = int(head["tree_size"])
        assert HEX64.match(str(head["root_hash"]))
    except (TypeError, KeyError, ValueError, AssertionError):
        return [(False, "history: carries no head")]
    lines = []
    if links is not None:
        within = [l for l in links if _whole_number(l.get("leaf_index")) and l["leaf_index"] < size]
        later = len(links) - len(within)
        have = set(l.get("chain_seq") for l in within)
        missing = [p for p in range(1, length + 1) if p not in have][:5]
        beyond = [l["chain_seq"] for l in within if _whole_number(l.get("chain_seq")) and l["chain_seq"] > length]
        if missing:
            lines.append((False, "history: the log holds position(s) %s that your journal does not" % ", ".join(str(p) for p in missing)))
        if beyond:
            lines.append((False, "history: your journal holds position(s) %s inside the head's tree that the log does not list" % ", ".join(str(p) for p in beyond[:5])))
        if missing or beyond:
            return lines
        got, _ = verify_chain_statement(dict(st, links=sorted(within, key=lambda l: l["chain_seq"])), published)
        for ok, line in got:
            if ok is False and "links_digest" in line:
                line = "history: your journal's links do not produce links_digest: a position differs between your journal and the log"
            lines.append((ok, line))
        if all(ok is not False for ok, _ in got):
            lines.append((True, "history: your journal agrees with the log on all %d positions%s"
                          % (length, " (and holds %d more, recorded after this head)" % later if later else "")))
    else:
        lines.append(_signed_line(chain_payload(st), st.get("chain_signature"), published, "chain statement"))
        lines.append(_signed_line(head_payload(head), st.get("signature"), published, "evidence head"))
        lines.append((None, "history: the %d positions themselves: give your journal (--journal) to check them against links_digest" % length))
    if log_vkey is None:
        log_vkey, default_witnesses = _default_witness_trust()
        if witness_vkeys is None:
            witness_vkeys = default_witnesses
    w = doc.get("witnessed")
    if not w:
        lines.append((None, "witnesses: the receipt carries no cosigned checkpoint, so only our signature backs the head"))
    elif not log_vkey:
        lines.append((None, "witnesses: no checkpoint key supplied (--vkey), the cosigned checkpoint not checked"))
    else:
        lines.append(_history_witnessed(w, size, head["root_hash"], log_vkey, witness_vkeys or []))
    lines.append((None, "not shown: that every record that should have been chained was; the receipt states what the chain holds"))
    lines.append((None, "not a zero-knowledge proof: our signed statement, backed by the witnesses that cosigned a later checkpoint"))
    return lines


def _history_witnessed(w, size, root, log_vkey, witness_vkeys):
    try:
        log_key = parse_vkey(log_vkey)
        note = str(w.get("checkpoint") or "")
        ours = verify_note(note, [log_key])
        if not ours["ok"]:
            return (False, "witnesses: the checkpoint: " + ours["reason"])
        cp = parse_checkpoint(ours["text"])
    except ValueError as e:
        return (False, "witnesses: the checkpoint: %s" % e)
    if cp["origin"] != log_key["name"]:
        return (False, "witnesses: the checkpoint names origin %s, not %s" % (cp["origin"], log_key["name"]))
    names = []
    for v in witness_vkeys:
        wk = parse_vkey(v)
        if not any(l.startswith("\u2014 %s " % wk["name"]) for l in note.split("\n")):
            continue
        r = verify_note(note, [wk])
        if not r["ok"]:
            return (False, "witnesses: %s: %s" % (wk["name"], r["reason"]))
        names.append(wk["name"])
    if not names:
        return (False, "witnesses: no witness you trust cosigned the checkpoint")
    if cp["tree_size"] < size:
        return (False, "witnesses: the checkpoint (size %d) is older than the head (size %d)" % (cp["tree_size"], size))
    proof = w.get("consistency") if isinstance(w.get("consistency"), list) else []
    if size and not verify_consistency(size, cp["tree_size"], root, cp["root_hash"], proof):
        return (False, "witnesses: the head (size %d) is not consistent with the cosigned checkpoint (size %d)" % (size, cp["tree_size"]))
    return (True, "witnesses: %d witness(es) (%s) cosigned a checkpoint of size %d that extends the head" % (len(names), ", ".join(names), cp["tree_size"]))

CROP_PROOF_FORMAT = "riskrouter-crop-proof|1"


def read_png_rgba(data):
    """An 8-bit, non-interlaced PNG as (width, height, RGBA bytes). Standard library only (zlib)."""
    import zlib as _zlib
    if data[:8] != b"\x89PNG\r\n\x1a\n":
        raise ValueError("not a PNG")
    pos, ihdr, plte, trns, idat = 8, None, None, None, []
    while pos + 12 <= len(data):
        n = int.from_bytes(data[pos:pos + 4], "big")
        kind, body = data[pos + 4:pos + 8], data[pos + 8:pos + 8 + n]
        if kind == b"IHDR":
            ihdr = (int.from_bytes(body[0:4], "big"), int.from_bytes(body[4:8], "big"), body[8], body[9], body[12])
        elif kind == b"PLTE":
            plte = body
        elif kind == b"tRNS":
            trns = body
        elif kind == b"IDAT":
            idat.append(body)
        elif kind == b"IEND":
            break
        pos += n + 12
    if ihdr is None:
        raise ValueError("a PNG without IHDR")
    w, h, depth, color, interlace = ihdr
    ch = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}.get(color)
    if depth != 8 or interlace or ch is None:
        raise ValueError("only 8-bit, non-interlaced PNGs are read")
    raw = _zlib.decompress(b"".join(idat))
    stride = w * ch
    if len(raw) != h * (stride + 1):
        raise ValueError("the PNG image data is not the size its header says")
    px = bytearray(h * stride)
    prev = bytearray(stride)
    for y in range(h):
        ft = raw[y * (stride + 1)]
        line = raw[y * (stride + 1) + 1:(y + 1) * (stride + 1)]
        cur = bytearray(stride)
        for x in range(stride):
            a = cur[x - ch] if x >= ch else 0
            b = prev[x]
            c = prev[x - ch] if x >= ch else 0
            if ft == 0:
                pr = 0
            elif ft == 1:
                pr = a
            elif ft == 2:
                pr = b
            elif ft == 3:
                pr = (a + b) >> 1
            elif ft == 4:
                q = a + b - c
                pa, pb, pc = abs(q - a), abs(q - b), abs(q - c)
                pr = a if pa <= pb and pa <= pc else (b if pb <= pc else c)
            else:
                raise ValueError("an unknown PNG filter")
            cur[x] = (line[x] + pr) & 255
        px[y * stride:(y + 1) * stride] = cur
        prev = cur
    out = bytearray(w * h * 4)
    for i in range(w * h):
        v = px[i * ch:i * ch + ch]
        alpha = 255
        if color == 0:
            r = g = bl = v[0]
            if trns is not None and len(trns) >= 2 and int.from_bytes(trns[0:2], "big") == v[0]:
                alpha = 0
        elif color == 2:
            r, g, bl = v[0], v[1], v[2]
            if trns is not None and len(trns) >= 6 and (int.from_bytes(trns[0:2], "big"), int.from_bytes(trns[2:4], "big"), int.from_bytes(trns[4:6], "big")) == (r, g, bl):
                alpha = 0
        elif color == 3:
            k = v[0]
            if plte is None or k * 3 + 2 >= len(plte):
                raise ValueError("a palette index past the palette")
            r, g, bl = plte[k * 3], plte[k * 3 + 1], plte[k * 3 + 2]
            if trns is not None and k < len(trns):
                alpha = trns[k]
        elif color == 4:
            r = g = bl = v[0]
            alpha = v[1]
        else:
            r, g, bl, alpha = v[0], v[1], v[2], v[3]
        out[i * 4:i * 4 + 4] = bytes((r, g, bl, alpha))
    return w, h, bytes(out)


def verify_crop_proof(doc, published=None, image=None):
    """Tiles of a crop against an image sealed tile by tile (docs/crop-provenance.md): [(ok, line), ...]; None is a note."""
    lines = list(verify_record_bundle(doc.get("bundle") or {}, published))
    if any(ok is False for ok, _ in lines):
        return lines
    r = doc["bundle"]["record"]
    whole = lambda n, lo=0: isinstance(n, int) and not isinstance(n, bool) and n >= lo
    if r.get("kind") != "ai.content-tiles":
        return lines + [(False, "crop: not an ai.content-tiles record")]
    if not all(whole(r.get(f), 1) for f in ("image_width", "image_height", "tile_cols", "tile_rows")) or not whole(r.get("tile_size"), 8):
        return lines + [(False, "crop: the image size or the grid is not whole numbers")]
    t = r["tile_size"]
    if r["tile_cols"] != r["image_width"] // t or r["tile_rows"] != r["image_height"] // t:
        return lines + [(False, "crop: the grid does not fit the image")]
    if not HEX64.match(str(r.get("tiles_root"))):
        return lines + [(False, "crop: tiles_root is not SHA-256 hex")]
    if image is None and isinstance(doc.get("crop_png_b64"), str):
        image = base64.b64decode(doc["crop_png_b64"])
    if image is None:
        return lines + [(None, "crop: the cropped image itself (--image): without it no tile is checked")]
    try:
        w, h, rgba = read_png_rgba(image)
    except (ValueError, Exception) as e:
        return lines + [(False, "crop: %s" % e)]
    c = doc.get("crop") or {}
    ox, oy = c.get("offset_x"), c.get("offset_y")
    if not whole(ox) or not whole(oy) or ox + w > r["image_width"] or oy + h > r["image_height"]:
        return lines + [(False, "crop: the crop does not fit inside the sealed image at that offset")]
    tiles = doc.get("tiles") if isinstance(doc.get("tiles"), list) else []
    if not tiles:
        return lines + [(False, "crop: the proof lists no tile")]
    size, seen = r["tile_cols"] * r["tile_rows"], set()
    for tl in tiles:
        index = tl.get("index") if isinstance(tl, dict) else None
        if not whole(index) or index >= size or index in seen:
            return lines + [(False, "crop: tile %s is outside the grid, or listed twice" % index)]
        seen.add(index)
        x = (index % r["tile_cols"]) * t - ox
        y = (index // r["tile_cols"]) * t - oy
        if x < 0 or y < 0 or x + t > w or y + t > h:
            return lines + [(False, "crop: tile %d does not lie inside the crop at that offset" % index)]
        digest = hashlib.sha256(b"".join(rgba[((y + k) * w + x) * 4:((y + k) * w + x + t) * 4] for k in range(t))).digest()
        proof = tl.get("proof")
        if not isinstance(proof, list) or not verify_inclusion(index, size, leaf_hash(digest), proof, r["tiles_root"]):
            return lines + [(False, "crop: tile %d of the crop is not the tile sealed there: the pixels differ" % index)]
    share = int(round(len(tiles) * t * t * 100.0 / (w * h)))
    lines.append((True, "crop: %d tile(s) of the %d by %d crop (%d%% of it) are, pixel for pixel, tiles of the %d by %d image sealed as %s, from (%d, %d)"
                  % (len(tiles), w, h, share, r["image_width"], r["image_height"], r.get("record_id"), ox, oy)))
    lines.append((None, "crop: the rest of the crop (its edges, cut through tiles) is not covered by the proof"))
    lines.append((None, "crop: a resized, recompressed, recoloured or rotated image is not recognised; only a lossless crop is"))
    return lines

BLIND_OPENING_FORMAT = "riskrouter-blind-opening|1"


def blind_commitment(origin, epoch, nonce_hex, tree_size, root_hash):
    """Frozen (docs/blind-witnessing.md): what a blind head commits to."""
    return sha256_hex(("riskrouter-blind-commit|1|%s|%d|%s|%d|%s" % (origin, epoch, nonce_hex, tree_size, root_hash)).encode("utf-8"))


def blind_head_payload(origin, epoch, commitment):
    return "riskrouter-blind-head|1|%s|%d|%s" % (origin, epoch, commitment)


def blind_cosign_payload(witness_id, origin, epoch, commitment, cosigned_at):
    return "riskrouter-blind-cosign|1|%s|%s|%d|%s|%s" % (witness_id, origin, epoch, commitment, cosigned_at)


def verify_blind_opening(doc, published=None, witnesses=()):
    """A blind head and its opening (docs/blind-witnessing.md): [(ok, line), ...]; None is a note."""
    bh = doc.get("blind_head") if isinstance(doc, dict) else None
    if not isinstance(bh, dict) or bh.get("format") != "riskrouter-blind-head|1" or not isinstance(bh.get("origin"), str) \
            or not _whole_number(bh.get("epoch")) or not HEX64.match(str(bh.get("commitment"))):
        return [(False, "blind head: malformed")]
    if not _whole_number(doc.get("tree_size")) or not HEX64.match(str(doc.get("root_hash"))) or not HEX64.match(str(doc.get("nonce_hex"))):
        return [(False, "opening: the size, root or nonce is malformed")]
    lines = [_signed_line(blind_head_payload(bh["origin"], bh["epoch"], bh["commitment"]), bh.get("signature"), published, "blind head")]
    if blind_commitment(bh["origin"], bh["epoch"], doc["nonce_hex"], doc["tree_size"], doc["root_hash"]) != bh["commitment"]:
        return lines + [(False, "opening: the commitment does not open to this size and root")]
    lines.append((True, "opening: epoch %d of %s commits to the head of size %d" % (bh["epoch"], bh["origin"], doc["tree_size"])))
    cos = doc.get("cosignatures") if isinstance(doc.get("cosignatures"), list) else []
    if not cos:
        lines.append((None, "witnesses: the opening carries no witness cosignature of this commitment"))
    elif not witnesses:
        lines.append((None, "witnesses: %d cosignature(s) given, but no witness key supplied (--witness-key)" % len(cos)))
    else:
        names = []
        for c in cos:
            w = next((x for x in witnesses if x.get("witness_id") == (c or {}).get("witness_id")), None)
            if w is None:
                continue
            payload = blind_cosign_payload(w["witness_id"], bh["origin"], bh["epoch"], bh["commitment"], c.get("cosigned_at"))
            sig = c.get("cosignature") or {}
            if (c.get("blind_head") or {}).get("commitment") != bh["commitment"] or sig.get("signed_payload") != payload \
                    or not ecdsa_p256_verify(w["public_key"], payload.encode("utf-8"), sig.get("signature", "")):
                lines.append((False, "witnesses: witness %s's cosignature is not of this commitment, or does not verify" % w["witness_id"]))
                continue
            names.append(w.get("name") or w["witness_id"])
        lines.append((True, "witnesses: %d witness(es) you trust (%s) cosigned this commitment" % (len(names), ", ".join(names))) if names
                     else (False, "witnesses: no witness you trust cosigned this commitment"))
    h = doc.get("head")
    if isinstance(h, dict):
        if doc.get("head_signature"):
            lines.append(_signed_line(head_payload(h), doc["head_signature"], published, "receipt head"))
        if h.get("tree_size") == doc["tree_size"]:
            lines.append((True, "receipt: its head is the head committed for this epoch") if h.get("root_hash") == doc["root_hash"]
                         else (False, "receipt: its head has the epoch's size but another root: the log showed two histories"))
        elif _whole_number(h.get("tree_size")) and 1 <= h["tree_size"] < doc["tree_size"] and verify_consistency(h["tree_size"], doc["tree_size"], h.get("root_hash"), doc["root_hash"], doc.get("consistency") or []):
            lines.append((True, "receipt: its head is an earlier state of the head committed for this epoch"))
        else:
            lines.append((False, "receipt: its head is not shown to be part of the head committed for this epoch"))
    lines.append((None, "that this epoch's head extends the previous epoch's: open both and check their consistency"))
    return lines

SCITT_LINK_FORMAT = "riskrouter-scitt-link|1"
SCITT_LINK_BUNDLE_FORMAT = "riskrouter-scitt-link-bundle|1"
_RELATIONS = ("derived-from", "depends-on", "attests", "supersedes", "responds-to")


def _registrations(ts_bytes, keyrings, want_log=None):
    """Receipts of a Transparent Statement that verify with the keys of the log each names."""
    _, prot, unprot, payload, _ = _sign1(ts_bytes)
    receipts = unprot.get(394) if isinstance(unprot, dict) else None
    if not isinstance(receipts, list) or not receipts:
        raise ValueError("carries no receipt (unprotected header 394)")
    found, problems = [], []
    for rc in receipts:
        try:
            issuer = (_sign1(rc)[1].get(15) or {}).get(1)
        except ValueError:
            issuer = None
        if want_log and issuer != want_log:
            problems.append("a receipt from %s, not %s" % (issuer, want_log))
            continue
        if issuer not in keyrings:
            problems.append("a receipt from %s, whose keys were not given" % issuer)
            continue
        r = verify_receipt(rc, keyrings[issuer], ts_bytes)
        if r["ok"]:
            found.append((issuer, r["leaf_index"]))
        else:
            problems.append("%s: %s" % (issuer, r["reason"]))
    return prot, payload, statement_digest(ts_bytes), found, problems


def verify_scitt_link(doc, keyrings):
    """A link between Signed Statements across logs (docs/scitt-links.md). keyrings: {log host: keys}."""
    out = []
    link = doc.get("link") or {}
    targets = link.get("targets")
    if doc.get("format") != SCITT_LINK_BUNDLE_FORMAT or link.get("format") != SCITT_LINK_FORMAT or link.get("relation") not in _RELATIONS \
            or not isinstance(targets, list) or not 1 <= len(targets) <= 32 \
            or not all(isinstance(t, dict) and set(t) == {"log", "statement_digest"} and HEX64.match(str(t["statement_digest"])) for t in targets) \
            or set(link) - {"format", "relation", "targets", "subject_digest"}:
        return [(False, "scitt-link: not a well-formed riskrouter-scitt-link-bundle|1")]
    try:
        prot, payload, _, found, problems = _registrations(base64.b64decode(doc.get("statement", "")), keyrings)
    except ValueError as e:
        return [(False, "scitt-link: the linking statement: %s" % e)]
    want = hashlib.sha256(canonical_record(link).encode("utf-8")).digest()
    if prot.get(258) != -16 or payload != want:
        return [(False, "scitt-link: the linking statement's payload is not SHA-256 of this link record")]
    if not found:
        return [(False, "scitt-link: no receipt of the linking statement verifies (%s)" % "; ".join(problems))]
    out.append((True, "scitt-link: the linking statement is registered in %s and commits to this link record"
                 % ", ".join("%s at leaf %d" % f for f in found)))
    shown = []
    for t in doc.get("targets") or []:
        try:
            shown.append(_registrations(base64.b64decode(t), keyrings))
        except ValueError:
            continue
    for target in targets:
        match = next((r for r in shown if r[2] == target["statement_digest"]), None)
        if match is None:
            out.append((False, "scitt-link: no statement with digest %s... is in the bundle" % target["statement_digest"][:16]))
            continue
        in_log = [f for f in match[3] if f[0] == target["log"]]
        out.append((bool(in_log), "scitt-link: %s a statement registered in %s at leaf %d" % (link["relation"], target["log"], in_log[0][1]) if in_log
                    else "scitt-link: no receipt from %s verifies for statement %s..." % (target["log"], target["statement_digest"][:16])))
    return out


TPM_QUOTE_FORMAT = "riskrouter-tpm-quote|1"
TPM_QUOTE_SET_FORMAT = "riskrouter-tpm-quotes|1"


def _tpm_attest(buf):
    """TPMS_ATTEST of a quote (TPM 2.0 Part 2, 10.12.12): (extra_data, clock, reset_count, restart_count, safe)."""
    import struct
    o = [0]

    def take(n):
        if o[0] + n > len(buf):
            raise ValueError("the attestation ends early")
        v = buf[o[0]:o[0] + n]
        o[0] += n
        return v

    def b2():
        return take(struct.unpack(">H", take(2))[0])
    if struct.unpack(">I", take(4))[0] != 0xFF544347 or struct.unpack(">H", take(2))[0] != 0x8018:
        raise ValueError("not a TPM quote")
    b2()                                       # qualified signer
    extra = b2()
    clock, reset, restart, safe = struct.unpack(">QIIB", take(17))
    take(8)                                    # firmware version
    for _ in range(struct.unpack(">I", take(4))[0]):
        take(2)
        take(take(1)[0])
    b2()                                       # PCR digest
    if o[0] != len(buf):
        raise ValueError("the attestation has bytes after its end")
    return extra, clock, reset, restart, safe


def _tpm_signature(buf):
    import struct
    if len(buf) < 8 or struct.unpack(">HH", buf[:4]) != (0x0018, 0x000B):
        raise ValueError("not an ECDSA SHA-256 TPM signature")
    rl = struct.unpack(">H", buf[4:6])[0]
    r = buf[6:6 + rl]
    sl = struct.unpack(">H", buf[6 + rl:8 + rl])[0]
    s = buf[8 + rl:8 + rl + sl]
    if 8 + rl + sl != len(buf) or rl > 32 or sl > 32:
        raise ValueError("the signature is malformed")
    return r.rjust(32, b"\0") + s.rjust(32, b"\0")


def verify_tpm_quotes(quotes, ak):
    """A run of TPM quotes over journal checkpoints (docs/tpm-journal.md): each by the pinned AK, each over the head it
    names, the TPM's clock only moving forward in line order. Returns [(ok, line)]."""
    out, prev = [], None
    for q in sorted(quotes, key=lambda x: x.get("n", -1)):
        n = q.get("n")
        if q.get("format") != TPM_QUOTE_FORMAT:
            return out + [(False, "tpm: not a riskrouter-tpm-quote|1 file")]
        if (q.get("ak") or {}).get("x") != ak.get("x") or (q.get("ak") or {}).get("y") != ak.get("y"):
            return out + [(False, "tpm: the quote of line %s names another AK than the one pinned" % n)]
        try:
            attest = base64.b64decode(q.get("attest", ""), validate=True)
            extra, clock, reset, restart, safe = _tpm_attest(attest)
            sig = _tpm_signature(base64.b64decode(q.get("signature", ""), validate=True))
        except ValueError as e:
            return out + [(False, "tpm: the quote of line %s: %s" % (n, e))]
        if not ecdsa_p256_verify(ak, attest, base64.b64encode(sig).decode("ascii")):
            return out + [(False, "tpm: the quote of line %s is not signed by the pinned AK" % n)]
        want = hashlib.sha256(("riskrouter-tpm-checkpoint|1|%s|%s|%s" % (q.get("journal_id"), n, q.get("head"))).encode("utf-8")).digest()
        if extra != want:
            return out + [(False, "tpm: the quote of line %s is over another head than the one it names" % n)]
        if prev is not None and (reset < prev[0] or (reset == prev[0] and clock <= prev[1])):
            return out + [(False, "tpm: the TPM's clock ran backwards between the quotes of lines %s and %s" % (prev[2], n))]
        out.append((True, "tpm: line %s quoted by the TPM at clock %d ms (reset %d, restart %d)" % (n, clock, reset, restart)))
        prev = (reset, clock, n)
    if not out:
        return [(False, "tpm: no quote")]
    return out


def _bundle_lines(b, tag, published):
    return [(ok, "%s: %s" % (tag, line)) for ok, line in verify_record_bundle(b or {}, published)]


def _entry(b):
    return ((b or {}).get("proof") or {}).get("entry") or {}


def verify_escrow_file(doc, published=None):
    """Escrow evidence (docs/escrow-and-parametric.md): every release against the terms it names."""
    out = _bundle_lines(doc.get("terms"), "terms", published)
    t, te = (doc.get("terms") or {}).get("record") or {}, _entry(doc.get("terms"))
    if t.get("kind") != "escrow.terms" or not isinstance(t.get("amount_cents"), int):
        return out + [(False, "escrow: the terms are not an escrow.terms record")]
    paid, bad = 0, False
    for b in sorted(doc.get("releases") or [], key=lambda x: _entry(x).get("leaf_index", 0)):
        r, e = b.get("record") or {}, _entry(b)
        out += _bundle_lines(b, "release %s" % r.get("record_id"), published)
        why = ("is not an escrow.release" if r.get("kind") != "escrow.release"
               else "is of another escrow" if r.get("escrow_ref") != t.get("escrow_ref")
               else "names other terms than these" if r.get("terms_digest") != te.get("record_digest")
               else "was sealed under another key than the terms" if e.get("distributor_id") != te.get("distributor_id")
               else "was sealed before the terms" if not e.get("leaf_index", -1) > te.get("leaf_index", 0)
               else "has no whole amount in cents" if not isinstance(r.get("amount_cents"), int) or r["amount_cents"] < 0 else None)
        if why:
            out.append((False, "escrow: release %s %s" % (r.get("record_id"), why)))
            bad = True
            continue
        if r.get("decision") in ("released", "returned"):
            paid += r["amount_cents"]
        if paid > t["amount_cents"]:
            out.append((False, "escrow: release %s takes the total paid out to %d cents, more than the %d held" % (r.get("record_id"), paid, t["amount_cents"])))
            bad = True
    if not bad:
        out.append((True, "escrow %s: %d of %d %s cents paid out, never more than held" % (t.get("escrow_ref"), paid, t["amount_cents"], t.get("currency"))))
    return out


def verify_parametric_file(doc, published=None):
    """Parametric triggers (docs/escrow-and-parametric.md): the result recomputed from the sealed observations."""
    out = _bundle_lines(doc.get("terms"), "terms", published)
    for o in doc.get("observations") or []:
        out += _bundle_lines(o, "observation", published)
    out += _bundle_lines(doc.get("evaluation"), "evaluation", published)
    t, te = (doc.get("terms") or {}).get("record") or {}, _entry(doc.get("terms"))
    ev, ee = (doc.get("evaluation") or {}).get("record") or {}, _entry(doc.get("evaluation"))
    obs = {_entry(b).get("record_digest"): b for b in doc.get("observations") or []}
    used = [obs.get(d) for d in ev.get("observation_digests") or []]
    if t.get("kind") != "parametric.terms" or ev.get("kind") != "parametric.evaluation":
        return out + [(False, "parametric: not a parametric.terms and a parametric.evaluation")]
    if ev.get("terms_digest") != te.get("record_digest") or ev.get("policy_ref") != t.get("policy_ref"):
        return out + [(False, "parametric: the evaluation names other terms")]
    if not used or any(b is None for b in used):
        return out + [(False, "parametric: an observation the evaluation used is not in the file")]
    recs = [b.get("record") or {} for b in used]
    if any(r.get("kind") != "parametric.observation" or r.get("policy_ref") != t.get("policy_ref") or r.get("index_ref") != t.get("index_ref")
           or r.get("unit") != t.get("unit") for r in recs):
        return out + [(False, "parametric: an observation is of another policy, index or unit")]
    if any(not (t.get("window_from") <= r.get("observed_at", "") <= t.get("window_to")) for r in recs):
        return out + [(False, "parametric: an observation falls outside the terms' window")]
    if any(_entry(b).get("distributor_id") != ee.get("distributor_id") for b in [doc.get("terms")] + used):
        return out + [(False, "parametric: the records were sealed under different keys")]
    if not te.get("leaf_index", 1 << 62) < ee.get("leaf_index", -1) or any(not _entry(b).get("leaf_index", 1 << 62) < ee.get("leaf_index", -1) for b in used):
        return out + [(False, "parametric: the terms or an observation were sealed after the evaluation")]
    vals = [r["value"] for r in recs]
    value = max(vals) if t.get("aggregate") == "max" else min(vals) if t.get("aggregate") == "min" else sum(vals)
    triggered = value >= t["threshold"] if t.get("op") == "ge" else value <= t["threshold"]
    if value != ev.get("value") or triggered != ev.get("triggered"):
        return out + [(False, "parametric: the sealed observations give %s, %s; the evaluation says %s, %s" % (value, triggered, ev.get("value"), ev.get("triggered")))]
    return out + [(True, "parametric %s: %s of %d sealed observation(s) is %d %s: %s, as the evaluation says"
                   % (t.get("policy_ref"), t.get("aggregate"), len(used), value, t.get("unit"), "triggered" if triggered else "not triggered"))]


def verify_succession(doc, predecessor, successor):
    """Log succession without handing over keys (docs/succession.md). Returns [(ok, line)]."""
    if doc.get("format") != "riskrouter-succession-file|1":
        return [(False, "succession: not a riskrouter-succession-file|1")]
    s = doc.get("succession") or {}
    out = [(ok, "successor: " + line) for ok, line in verify_record_bundle(s, successor)]
    if not all(ok for ok, _ in out):
        return out
    rec = s.get("record") or {}
    fh = rec.get("final_head") or {}
    if rec.get("kind") != "log.succession" or not isinstance(fh.get("tree_size"), int) or not HEX64.match(str(fh.get("root_hash", ""))):
        return out + [(False, "succession: the successor's record is not a log.succession")]
    sig = verify_head_signature(fh, rec.get("final_head_signature"), predecessor)
    if not sig["ok"]:
        return out + [(False, "succession: the final head is not signed by the old log's key (%s)" % sig["reason"])]
    out.append((True, "succession: the old log's final head of %d entries is signed by its own key" % fh["tree_size"]))
    r = doc.get("receipt") or {}
    lines = [(ok, "receipt: " + line) for ok, line in verify_record_bundle(r, predecessor)]
    out += lines
    if not all(ok for ok, _ in lines):
        return out
    rh = (r.get("proof") or {}).get("head") or {}
    n = fh["tree_size"]
    if rh.get("tree_size", n + 1) > n:
        return out + [(False, "succession: the receipt's head is later than the final head")]
    if rh["tree_size"] == n:
        if rh.get("root_hash") != fh["root_hash"]:
            return out + [(False, "succession: the receipt's head has the final size and another root: two histories")]
    else:
        c = doc.get("consistency") or {}
        if c.get("first") != rh["tree_size"] or c.get("second") != n or not isinstance(c.get("proof"), list) \
                or not verify_consistency(rh["tree_size"], n, rh.get("root_hash"), fh["root_hash"], c["proof"]):
            return out + [(False, "succession: the receipt's head is not shown to be an earlier state of the final head")]
    return out + [(True, "succession: the record is in the old log's final state, which the successor sealed; nobody held the old log's keys")]


def _b64u_decode(s):
    s = str(s)
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def _b64u_sha(text):
    return base64.urlsafe_b64encode(hashlib.sha256(text.encode("ascii")).digest()).rstrip(b"=").decode("ascii")


def _es256(jwk, signing_input, sig_b64u):
    try:
        raw = _b64u_decode(sig_b64u)
    except ValueError:
        return False
    return len(raw) == 64 and ecdsa_p256_verify({"kty": "EC", "crv": "P-256", "x": jwk.get("x"), "y": jwk.get("y")},
                                                signing_input.encode("ascii"), base64.b64encode(raw).decode("ascii"))


STATUS_NAMES = {0: "valid", 1: "invalid", 2: "suspended"}


def verify_status_list(ref, token, keys, at, max_age=86400):
    """A credential's entry in a Token Status List (draft-ietf-oauth-status-list; docs/eudi.md). Returns (ok, status_or_reason)."""
    import zlib as _zlib
    if not isinstance(ref, dict) or not _whole_number(ref.get("idx")) or not isinstance(ref.get("uri"), str):
        return False, "the credential carries no status.status_list { idx, uri }"
    try:
        h64, p64, s64 = str(token).split(".")
        h, p = json.loads(_b64u_decode(h64)), json.loads(_b64u_decode(p64))
    except ValueError:
        return False, "the status list is not a JWS of JSON"
    if h.get("typ") != "statuslist+jwt" or h.get("alg") != "ES256":
        return False, "the status list is not an ES256 statuslist+jwt"
    if not any(_es256(k, h64 + "." + p64, s64) for k in keys if not h.get("kid") or not k.get("kid") or k.get("kid") == h.get("kid")):
        return False, "the status list's signature does not verify with a key you trust"
    if p.get("sub") != ref["uri"]:
        return False, "the status list is for %s, not %s" % (p.get("sub"), ref["uri"])
    iat = p.get("iat")
    if not isinstance(iat, int) or iat > at + 60:
        return False, "the status list has no issue time, or one in the future"
    if "exp" in p and at >= p["exp"]:
        return False, "the status list has expired"
    if "exp" not in p and at - iat > (p["ttl"] if _whole_number(p.get("ttl")) else max_age):
        return False, "the status list is older than it may be used"
    sl = p.get("status_list") or {}
    bits = sl.get("bits")
    if bits not in (1, 2, 4, 8) or not isinstance(sl.get("lst"), str):
        return False, "status_list is not { bits: 1, 2, 4 or 8, lst }"
    try:
        data = _zlib.decompress(_b64u_decode(sl["lst"]))
    except (ValueError, _zlib.error):
        return False, "lst is not zlib-compressed bytes"
    pos = ref["idx"] * bits
    if pos + bits > len(data) * 8:
        return False, "index %d is past the end of the list" % ref["idx"]
    value = (data[pos // 8] >> (pos % 8)) & ((1 << bits) - 1)
    return True, STATUS_NAMES.get(value, "application-specific (%d)" % value)


def verify_sd_jwt_presentation(presentation, issuer_keys, nonce, aud, at, max_age=300, types=("dc+sd-jwt", "vc+sd-jwt")):
    """An SD-JWT presentation with key binding (RFC 9901), as the EUDI wallet makes them (docs/eudi.md).
    Returns (ok, reason_or_names)."""
    parts = str(presentation).split("~")
    if len(parts) < 2 or not parts[-1]:
        return False, "no key-binding JWT"
    kb, jwt, disclosures = parts[-1], parts[0], parts[1:-1]
    try:
        h64, p64, s64 = jwt.split(".")
        header, payload = json.loads(_b64u_decode(h64)), json.loads(_b64u_decode(p64))
    except ValueError:
        return False, "the issuer-signed part is not a JWS of JSON"
    if header.get("alg") != "ES256" or (types and header.get("typ") not in types):
        return False, "not an ES256 SD-JWT of an accepted type"
    if not any(_es256(k, h64 + "." + p64, s64) for k in issuer_keys if not header.get("kid") or not k.get("kid") or k.get("kid") == header.get("kid")):
        return False, "the issuer's signature does not verify with a key you trust"
    if "exp" in payload and at >= payload["exp"]:
        return False, "the credential has expired"
    if payload.get("_sd_alg", "sha-256") != "sha-256":
        return False, "_sd_alg is not sha-256"
    table = {}
    for d in disclosures:
        try:
            arr = json.loads(_b64u_decode(d))
        except ValueError:
            return False, "a disclosure is not JSON"
        if not isinstance(arr, list) or len(arr) not in (2, 3) or not isinstance(arr[0], str):
            return False, "a disclosure is malformed"
        dg = _b64u_sha(d)
        if dg in table:
            return False, "a disclosure is given twice"
        table[dg] = [arr, False]
    names = []

    def take(dg):
        e = table.get(dg)
        if e is None:
            return None
        if e[1]:
            raise ValueError("a disclosure digest is referenced twice")
        e[1] = True
        return e[0]

    def walk(node, path):
        if isinstance(node, list):
            out = []
            for item in node:
                if isinstance(item, dict) and list(item) == ["..."]:
                    arr = take(item["..."])
                    if arr is not None:
                        if len(arr) != 2:
                            raise ValueError("an array element disclosure has a name")
                        names.append(path + "[]")
                        out.append(walk(arr[1], path + "[]"))
                else:
                    out.append(walk(item, path + "[]"))
            return out
        if isinstance(node, dict):
            out = {k: walk(v, (path + "." + k) if path else k) for k, v in node.items() if k not in ("_sd", "_sd_alg")}
            for dg in node.get("_sd") or []:
                arr = take(dg)
                if arr is None:
                    continue
                if len(arr) != 3 or arr[1] in ("_sd", "..."):
                    raise ValueError("an object property disclosure is malformed")
                if arr[1] in out:
                    raise ValueError("claim %s is both plain and disclosed" % arr[1])
                name = (path + "." + arr[1]) if path else arr[1]
                names.append(name)
                out[arr[1]] = walk(arr[2], name)
            return out
        return node
    try:
        walk(payload, "")
    except ValueError as e:
        return False, str(e)
    if any(not used for _, used in table.values()):
        return False, "a disclosure is not referenced by the issuer-signed claims"
    try:
        kh64, kp64, ks64 = kb.split(".")
        kh, kp = json.loads(_b64u_decode(kh64)), json.loads(_b64u_decode(kp64))
    except ValueError:
        return False, "the key-binding JWT is not a JWS of JSON"
    holder = (payload.get("cnf") or {}).get("jwk")
    if kh.get("typ") != "kb+jwt" or kh.get("alg") != "ES256" or not holder or not _es256(holder, kh64 + "." + kp64, ks64):
        return False, "the key-binding JWT is not signed by the holder's key"
    if kp.get("sd_hash") != _b64u_sha("~".join(parts[:-1]) + "~"):
        return False, "the key-binding JWT is over another presentation"
    if kp.get("aud") != aud or kp.get("nonce") != nonce:
        return False, "the presentation was made for another verifier or request"
    if not isinstance(kp.get("iat"), int) or abs(at - kp["iat"]) > max_age:
        return False, "the key-binding JWT is not recent"
    return True, sorted(names)


def _telemetry_streams(data, protocol):
    import struct
    frames, o, wrap = [], 0, 16384 if protocol == "ccsds" else 256
    if protocol == "opcua":
        # IEC 62541-6 7.1: a 3-letter type, a chunk letter and a little-endian size; OPN, MSG and CLO carry the
        # secure channel and, after their security header, the sequence number.
        wrap = 1 << 32
        while o + 8 <= len(data):
            kind, chunk = data[o:o + 3].decode("latin-1"), data[o + 3:o + 4].decode("latin-1")
            size = struct.unpack("<I", data[o + 4:o + 8])[0]
            if kind not in ("HEL", "ACK", "ERR", "RHE", "OPN", "MSG", "CLO") or chunk not in ("F", "C", "A") or size < 8:
                raise ValueError("no OPC UA chunk at byte %d" % o)
            if o + size > len(data):
                break
            if kind in ("OPN", "MSG", "CLO"):
                channel = struct.unpack("<I", data[o + 8:o + 12])[0]
                at = o + 12
                if kind == "OPN":
                    for _ in range(3):
                        n = struct.unpack("<i", data[at:at + 4])[0]
                        at += 4 + max(0, n)
                else:
                    at += 4
                if at + 8 > o + size:
                    raise ValueError("an OPC UA %s chunk at byte %d is too short for its sequence header" % (kind, o))
                frames.append(("channel:%d" % channel, struct.unpack("<I", data[at:at + 4])[0]))
            else:
                frames.append(("control:%s" % kind, None))
            o += size
    elif protocol == "hsms":
        # SEMI E37: no sequence numbers; counted per message type, system bytes kept as first and last.
        wrap = None
        names = {1: "select.req", 2: "select.rsp", 3: "deselect.req", 4: "deselect.rsp", 5: "linktest.req", 6: "linktest.rsp", 7: "reject.req", 9: "separate.req"}
        while o + 14 <= len(data):
            length = struct.unpack(">I", data[o:o + 4])[0]
            if length < 10:
                raise ValueError("no HSMS message at byte %d" % o)
            if o + 4 + length > len(data):
                break
            h = o + 4
            if data[h + 4] != 0:
                raise ValueError("an HSMS message at byte %d is not SECS-II" % o)
            stype = data[h + 5]
            name = "S%dF%d" % (data[h + 2] & 0x7F, data[h + 3]) if stype == 0 else "control:%s" % names.get(stype, "stype-%d" % stype)
            frames.append((name, struct.unpack(">I", data[h + 6:h + 10])[0]))
            o += 4 + length
    elif protocol == "ccsds":
        while o + 6 <= len(data):
            w0, w1, dlen = struct.unpack(">HHH", data[o:o + 6])
            if w0 >> 13:
                raise ValueError("no CCSDS version-1 packet at byte %d" % o)
            if o + 7 + dlen > len(data):
                break
            frames.append(("apid:%d" % (w0 & 0x7FF), w1 & 0x3FFF))
            o += 7 + dlen
    else:
        tlog = protocol == "mavlink-tlog"
        while o < len(data):
            if tlog:
                if o + 8 > len(data):
                    break
                o += 8
            stx = data[o]
            if stx == 0xFD and o + 10 <= len(data):
                ln, inc, seq, sysid, comp = data[o + 1], data[o + 2], data[o + 4], data[o + 5], data[o + 6]
                total = 12 + ln + (13 if inc & 1 else 0)
            elif stx == 0xFE and o + 6 <= len(data):
                ln, seq, sysid, comp = data[o + 1], data[o + 2], data[o + 3], data[o + 4]
                total = 8 + ln
            else:
                if tlog:
                    raise ValueError("no MAVLink frame at byte %d" % o)
                o += 1
                continue
            if o + total > len(data):
                break
            frames.append(("%d:%d" % (sysid, comp), seq))
            o += total
    streams = {}
    for name, seq in frames:
        st = streams.get(name)
        if st is None:
            streams[name] = st = {"stream": name, "frames": 0, "first_seq": seq, "last_seq": seq, "missing": 0}
        elif wrap and seq is not None:
            st["missing"] += (seq - st["last_seq"] - 1) % wrap
        st["frames"] += 1
        st["last_seq"] = seq
    return len(frames), [streams[k] for k in sorted(streams)]


def verify_telemetry_segment(record, data):
    """A telemetry segment against its sealed record (docs/telemetry.md)."""
    if record.get("kind") != "telemetry.segment":
        return [(False, "telemetry: not a telemetry.segment record")]
    if hashlib.sha256(data).hexdigest() != record.get("segment_digest"):
        return [(False, "telemetry: the segment is not the one sealed: changed, trimmed or extended since")]
    try:
        n, streams = _telemetry_streams(data, record.get("protocol"))
    except ValueError as e:
        return [(False, "telemetry: %s" % e)]
    if n != record.get("frames") or streams != record.get("streams"):
        return [(False, "telemetry: the record does not describe this segment")]
    gaps = ["%s missing %d" % (x["stream"], x["missing"]) for x in streams if x["missing"]]
    return [(True, "telemetry: the segment is the one sealed: %d frame(s) in %d stream(s); %s" % (n, len(streams), "gaps when sealed: " + "; ".join(gaps) if gaps else "no gap when sealed"))]


def verify_ring_batch(record, archived):
    """A device ring's sealed batch against the archive seal() wrote (docs/telemetry.md, "On the device")."""
    if not isinstance(record, dict) or record.get("kind") != "telemetry.ring-batch":
        return [(False, "ring: not a telemetry.ring-batch record")]
    try:
        entries = [json.loads(l) for l in str(archived).split("\n") if l.strip()]
        for e in entries:
            if hashlib.sha256(base64.b64decode(e["payload_b64"])).hexdigest() != e["sha256"]:
                return [(False, "ring: reading %s is not the one kept: its payload was changed" % e.get("seq"))]
    except (ValueError, KeyError, TypeError):
        return [(False, "ring: the archive is not a ring batch")]
    if len(entries) != record.get("entries") or any(e.get("seq") != record.get("first_seq", 0) + i for i, e in enumerate(entries)):
        return [(False, "ring: the archive does not hold the readings the record names, in order")]
    if hashlib.sha256("".join("%d|%s\n" % (e["seq"], e["sha256"]) for e in entries).encode("utf-8")).hexdigest() != record.get("batch_digest"):
        return [(False, "ring: the archive is not the batch sealed")]
    out = [(True, "ring: readings %s to %s are the ones sealed (%d)" % (record.get("first_seq"), record.get("last_seq"), len(entries)))]
    if record.get("dropped_count"):
        out.append((True, "ring: %d reading(s) overwritten before they could be sealed, %s to %s, on the record since this batch"
                    % (record["dropped_count"], record.get("dropped_first_seq"), record.get("dropped_last_seq"))))
    return out


def verify_zk_predicate(proof):
    """(True, why) when the committed value meets the rule the proof states; else (False, why)."""
    try:
        if not isinstance(proof, dict) or proof.get("format") != PREDICATE_FORMAT:
            return False, "not a %s proof" % PREDICATE_FORMAT
        op, bits, context = proof.get("op"), proof.get("bits"), proof.get("context")
        if op not in _WORD:
            return False, "op is le, ge or eq"
        if not isinstance(bits, int) or isinstance(bits, bool) or not 1 <= bits <= 52:
            return False, "bits is a whole number from 1 to 52"
        if not isinstance(context, str) or not HEX64.match(context):
            return False, "context is not a record digest"
        bound = _zk_int(proof.get("bound"), "the bound")
        c_hex = proof.get("commitment")
        C = _zk_decode(c_hex)
        H = zk_h_point()[1]
        bG = _mul(bound % N, G)
        if op == "eq":
            eq = proof.get("eq_proof") or {}
            if not HEX64.match(eq.get("z") or ""):
                return False, "the equality proof is malformed"
            h = hashlib.sha256(("%s|%s|%s|%d|%d|%s||%s" % (PREDICATE_FORMAT, c_hex, op, bound, bits, context, eq.get("t"))).encode("utf-8")).digest()
            e = int.from_bytes(h[:16], "big")
            ok = _mul(int(eq["z"], 16), H) == _add(_zk_decode(eq["t"]), _mul(e, _add(C, _neg(bG))))
            return (True, "the committed value is %s %d; the value itself is not shown" % (_WORD[op], bound)) if ok else (False, "the proof does not hold")
        cd = _add(bG, _neg(C)) if op == "le" else _add(C, _neg(bG))
        bl = proof.get("bits_proof")
        if not isinstance(bl, list) or len(bl) != bits:
            return False, "the range proof does not have %d bits" % bits
        acc, pts, checks = None, [], []
        for j, o in enumerate(bl):
            b = _zk_decode(o["b"])
            acc = _add(acc, _mul(1 << j, b))
            pts += [o["b"], o["a0"], o["a1"]]
            if not re.match(r"^[0-9a-f]{32}$", o.get("c0") or "") or not HEX64.match(o.get("z0") or "") or not HEX64.match(o.get("z1") or ""):
                return False, "bit %d is malformed" % j
            checks.append((b, _zk_decode(o["a0"]), _zk_decode(o["a1"]), int(o["c0"], 16), int(o["z0"], 16), int(o["z1"], 16)))
        if acc != cd:
            return False, "the bits do not add up to the committed difference"
        h = hashlib.sha256(("%s|%s|%s|%d|%d|%s|%s|" % (PREDICATE_FORMAT, c_hex, op, bound, bits, context, ",".join(pts))).encode("utf-8")).digest()
        e = int.from_bytes(h[:16], "big")
        for b, a0, a1, c0, z0, z1 in checks:
            c1 = (e - c0) % _C128
            if _mul(z0, H) != _add(a0, _mul(c0, b)) or _mul(z1, H) != _add(a1, _mul(c1, _add(b, _neg(G)))):
                return False, "the proof does not hold"
        return True, "the committed value is %s %d; the value itself is not shown" % (_WORD[op], bound)
    except (ValueError, KeyError, TypeError, AttributeError) as err:
        return False, str(err)


def verify_regime_batch(batch, published=None):
    """(passed, total, [failure lines]) for a regime batch: each item a disclosure of one commitment field and its proof."""
    if not isinstance(batch, dict) or batch.get("format") != REGIME_BATCH_FORMAT:
        return 0, 0, ["not a %s batch" % REGIME_BATCH_FORMAT]
    rule = batch.get("rule") or {}
    field, op, bound, bits = rule.get("field"), rule.get("op"), rule.get("bound"), rule.get("bits")
    items = batch.get("items") if isinstance(batch.get("items"), list) else []
    passed, failures, seen = 0, [], set()
    for i, item in enumerate(items):
        problems = []
        disclosure, proof = (item or {}).get("disclosure") or {}, (item or {}).get("proof") or {}
        for ok, line in verify_disclosure(disclosure, published):
            if not ok:
                problems.append(line)
        shown = ((disclosure.get("disclosed") or {}).get(field) or {}).get("value")
        try:
            digest = record_digest(disclosure.get("salt_hex"), disclosure.get("record"))
        except (ValueError, TypeError):
            digest = None
        if proof.get("commitment") != shown:
            problems.append("the proof is not over the record's %s" % field)
        if proof.get("context") != digest:
            problems.append("the proof is bound to another record")
        if proof.get("op") != op or proof.get("bound") != bound or proof.get("bits") != bits:
            problems.append("the proof checks another rule")
        if digest and digest in seen:
            problems.append("the same record appears twice")
        if digest:
            seen.add(digest)
        ok, why = verify_zk_predicate(proof)
        if not ok:
            problems.append(why)
        if problems:
            failures.append("item %d: %s" % (i + 1, "; ".join(str(p) for p in problems)))
        else:
            passed += 1
    return passed, len(items), failures


def sealed_record(record, secret_hex):
    canonical_record(record)
    sealed = {"format": "riskrouter-disclosable|1",
              "fields": {k: field_commitment(field_salt(secret_hex, k), k, record[k]) for k in sorted(record)}}
    if isinstance(record.get("kind"), str):
        sealed["kind"] = record["kind"]
    return sealed


def verify_disclosure(doc, published=None):
    """A selective disclosure: the sealed record and its proof, and each field shown against its commitment."""
    sealed = doc.get("record")
    ok_shape = (isinstance(sealed, dict) and sealed.get("format") == "riskrouter-disclosable|1"
                and isinstance(sealed.get("fields"), dict) and set(sealed) <= {"format", "kind", "fields"}
                and all(_RECORD_KEY.match(k) and isinstance(c, str) and HEX64.match(c) for k, c in sealed["fields"].items()))
    if not ok_shape:
        return [(False, "disclosure: the sealed record is not a riskrouter-disclosable|1 commitment record")]
    lines = verify_record_bundle(doc, published)
    shown = doc.get("disclosed") if isinstance(doc.get("disclosed"), dict) else {}
    if not shown:
        lines.append((False, "disclosure: discloses no field"))
    for name, d in shown.items():
        try:
            c = field_commitment((d or {}).get("field_salt_hex"), name, (d or {}).get("value"))
        except ValueError as e:
            lines.append((False, "disclosure: %s: %s" % (name, e)))
            continue
        if name not in sealed["fields"]:
            lines.append((False, "disclosure: %s is not a field of the sealed record" % name))
        elif c == sealed["fields"][name]:
            lines.append((True, "disclosure: %s = %s is the value sealed" % (name, json.dumps(d["value"], ensure_ascii=False)[:80])))
        else:
            lines.append((False, "disclosure: %s: the value and its salt do NOT produce the sealed commitment" % name))
    hidden = sorted(set(sealed["fields"]) - set(shown))
    if hidden:
        lines.append((True, "disclosure: %d other fields stay sealed (%s)" % (len(hidden), ", ".join(hidden))))
    return lines


def verify_coseal(doc, published=None):
    """Two or more parties sealed the same digest, each as a signed entry under its own key and its own account."""
    bundles = doc.get("bundles") if isinstance(doc.get("bundles"), list) else []
    if len(bundles) < 2:
        return [(False, "co-seal: needs the bundles of at least two parties")]
    lines, entries = [], []
    for i, b in enumerate(bundles):
        check = verify_disclosure if (b or {}).get("format") == "riskrouter-disclosure-bundle|1" else verify_record_bundle
        for ok, line in check(b or {}, published):
            lines.append((ok, "party %d: %s" % (i + 1, line)))
        proof = (b or {}).get("proof") or {}
        entries.append((proof.get("entry") or {}, proof.get("signer_public_key")))
    digests = {e.get("record_digest") for e, _ in entries}
    lines.append((len(digests) == 1, "co-seal: every party sealed the same record digest" if len(digests) == 1
                   else "co-seal: the parties sealed different digests; this is not one record"))
    unsigned = sum(1 for e, _ in entries if int(e.get("leaf_version") or 2) != 3)
    if unsigned:
        lines.append((False, "co-seal: %d entries are not signed by their party (a v3 leaf is needed)" % unsigned))
    else:
        signers = {e.get("signer_key_id") for e, _ in entries}
        owners = {e.get("distributor_id") for e, _ in entries}
        lines.append((len(signers) == len(entries), "co-seal: %d different signers" % len(signers) if len(signers) == len(entries)
                      else "co-seal: one key signed more than one of the entries; that is not two parties"))
        lines.append((len(owners) == len(entries), "co-seal: recorded by %d different distributors" % len(owners) if len(owners) == len(entries)
                      else "co-seal: the entries were recorded by the same distributor; that is not two parties"))
    pinned = doc.get("expected_signers")
    if isinstance(pinned, list):
        for i, want in enumerate(pinned):
            got = entries[i][1] if i < len(entries) else None
            same = bool(got and want and got.get("x") == want.get("x") and got.get("y") == want.get("y") and got.get("crv") == want.get("crv"))
            lines.append((same, "co-seal: party %d signed with the key you pinned for it" % (i + 1) if same
                          else "co-seal: party %d did NOT sign with the key you pinned for it" % (i + 1)))
    else:
        lines.append((None, "co-seal: no expected_signers pinned; check each party's key against one it published itself"))
    return lines


# ------------------------------------------------ RFC 3161 time-stamp tokens
# docs/legal-time.md. A token is the authority's signed statement that it saw
# SHA-256(UTF-8(our signed payload)) at genTime. Checked here with our own DER
# reader, X.509 parsing, RSA PKCS#1 v1.5 and ECDSA P-256: nothing is shared
# with the JavaScript verifier, and no network is used.

_OID_SIGNED_DATA = "1.2.840.113549.1.7.2"
_OID_TST_INFO = "1.2.840.113549.1.9.16.1.4"
_OID_CONTENT_TYPE = "1.2.840.113549.1.9.3"
_OID_MESSAGE_DIGEST = "1.2.840.113549.1.9.4"
_OID_SIGNING_CERT = "1.2.840.113549.1.9.16.2.12"
_OID_SIGNING_CERT_V2 = "1.2.840.113549.1.9.16.2.47"
_OID_TIME_STAMPING = "1.3.6.1.5.5.7.3.8"
_OID_EKU = "2.5.29.37"
_HASH_OIDS = {"2.16.840.1.101.3.4.2.1": "sha256", "2.16.840.1.101.3.4.2.2": "sha384", "2.16.840.1.101.3.4.2.3": "sha512"}
_SIG_OIDS = {
    "1.2.840.113549.1.1.1": ("rsa", None), "1.2.840.113549.1.1.11": ("rsa", "sha256"),
    "1.2.840.113549.1.1.12": ("rsa", "sha384"), "1.2.840.113549.1.1.13": ("rsa", "sha512"),
    "1.2.840.10045.4.3.2": ("ecdsa", "sha256"),
}
_DIGEST_INFO = {  # DER DigestInfo prefixes, with and without the NULL parameters
    "sha256": (bytes.fromhex("3031300d060960864801650304020105000420"), bytes.fromhex("302f300b0609608648016503040201")),
    "sha384": (bytes.fromhex("3041300d060960864801650304020205000430"), bytes.fromhex("303f300b0609608648016503040202")),
    "sha512": (bytes.fromhex("3051300d060960864801650304020305000440"), bytes.fromhex("304f300b0609608648016503040203")),
}
_NAME_OIDS = {"2.5.4.3": "CN", "2.5.4.6": "C", "2.5.4.7": "L", "2.5.4.8": "ST", "2.5.4.10": "O", "2.5.4.11": "OU",
              "2.5.4.5": "serialNumber", "2.5.4.97": "organizationIdentifier"}


def _tlv(buf, pos=0):
    """(tag, start, value_start, end) of the DER element at pos."""
    tag = buf[pos]
    if tag & 0x1F == 0x1F:
        raise ValueError("high tag numbers are not used here")
    length = buf[pos + 1]
    p = pos + 2
    if length & 0x80:
        n = length & 0x7F
        if n == 0 or n > 4:
            raise ValueError("indefinite or oversized length")
        length = int.from_bytes(buf[p:p + n], "big")
        p += n
    if p + length > len(buf):
        raise ValueError("truncated")
    return tag, pos, p, p + length


def _kids(buf, node):
    out, p = [], node[2]
    while p < node[3]:
        c = _tlv(buf, p)
        out.append(c)
        p = c[3]
    return out


def _val(buf, node):
    return buf[node[2]:node[3]]


def _whole(buf, node):
    return buf[node[1]:node[3]]


def _oid(b):
    parts, v = [b[0] // 40, b[0] % 40], 0
    for x in b[1:]:
        v = (v << 7) | (x & 0x7F)
        if not x & 0x80:
            parts.append(v)
            v = 0
    return ".".join(str(p) for p in parts)


def _need(node, tag, what):
    if node is None or node[0] != tag:
        raise ValueError("%s is not where RFC 3161 puts it" % what)
    return node


def _der_time(tag, raw):
    s = raw.decode("ascii")
    if tag == 0x17:  # UTCTime, YYMMDDHHMMSSZ
        s = ("19" if int(s[:2]) >= 50 else "20") + s
    m = re.match(r"^(\d{4})(\d{2})(\d{2})(\d{2})(\d{2})(\d{2})(\.\d+)?Z$", s)
    if not m:
        raise ValueError("time %s is not UTC" % s)
    return "%s-%s-%sT%s:%s:%s%sZ" % (m.group(1), m.group(2), m.group(3), m.group(4), m.group(5), m.group(6), m.group(7) or "")


def _name(buf, node):
    parts = []
    for rdn in _kids(buf, node):
        for atv in _kids(buf, rdn):
            t, v = _kids(buf, atv)
            parts.append("%s=%s" % (_NAME_OIDS.get(_oid(_val(buf, t)), _oid(_val(buf, t))), _val(buf, v).decode("utf-8", "replace")))
    return ", ".join(parts)


class _Cert(object):
    def __init__(self, der):
        self.der = bytes(der)
        b = self.der
        top = _kids(b, _tlv(b))
        self.tbs = _whole(b, top[0])
        self.sig_alg = _oid(_val(b, _kids(b, top[1])[0]))
        self.sig = _val(b, top[2])[1:]  # BIT STRING, no unused bits
        t = _kids(b, top[0])
        if t[0][0] == 0xA0:
            t = t[1:]
        self.serial = _val(b, t[0]).hex().lstrip("0") or "0"
        self.issuer_der, self.subject_der = _whole(b, t[2]), _whole(b, t[4])
        self.issuer, self.subject = _name(b, t[2]), _name(b, t[4])
        nb, na = _kids(b, t[3])
        self.not_before, self.not_after = _der_time(nb[0], _val(b, nb)), _der_time(na[0], _val(b, na))
        spki = _kids(b, t[5])
        alg = _kids(b, spki[0])
        key_bits = _val(b, spki[1])[1:]
        self.key_type = _oid(_val(b, alg[0]))
        if self.key_type == "1.2.840.113549.1.1.1":
            n, e = _kids(key_bits, _tlv(key_bits))
            self.rsa = (int.from_bytes(_val(key_bits, n), "big"), int.from_bytes(_val(key_bits, e), "big"))
        elif self.key_type == "1.2.840.10045.2.1" and len(alg) > 1 and _oid(_val(b, alg[1])) == "1.2.840.10045.3.1.7" and key_bits[:1] == b"\x04":
            self.ec = (int.from_bytes(key_bits[1:33], "big"), int.from_bytes(key_bits[33:65], "big"))
        self.eku = []
        for ext in t[6:]:
            if ext[0] != 0xA3:
                continue
            for e in _kids(b, _kids(b, ext)[0]):
                ek = _kids(b, e)
                if _oid(_val(b, ek[0])) == _OID_EKU:
                    inner = _val(b, ek[-1])
                    self.eku = [_oid(_val(inner, o)) for o in _kids(inner, _tlv(inner))]
        self.fingerprint256 = ":".join("%02X" % x for x in hashlib.sha256(self.der).digest())

    def verify(self, kind, hash_name, message, signature):
        digest = hashlib.new(hash_name, message).digest()
        if kind == "rsa" and hasattr(self, "rsa"):
            n, e = self.rsa
            k = (n.bit_length() + 7) // 8
            if len(signature) != k:
                return False
            em = pow(int.from_bytes(signature, "big"), e, n).to_bytes(k, "big")
            for prefix in _DIGEST_INFO[hash_name]:
                t = prefix + digest
                if em == b"\x00\x01" + b"\xff" * (k - 3 - len(t)) + b"\x00" + t:
                    return True
            return False
        if kind == "ecdsa" and hasattr(self, "ec") and hash_name == "sha256":
            r, s = _kids(signature, _tlv(signature))
            raw = int.from_bytes(_val(signature, r), "big").to_bytes(32, "big") + int.from_bytes(_val(signature, s), "big").to_bytes(32, "big")
            jwk = {"kty": "EC", "crv": "P-256",
                   "x": base64.urlsafe_b64encode(self.ec[0].to_bytes(32, "big")).decode().rstrip("="),
                   "y": base64.urlsafe_b64encode(self.ec[1].to_bytes(32, "big")).decode().rstrip("=")}
            return ecdsa_p256_verify(jwk, message, base64.b64encode(raw).decode())
        return False

    def issued(self, issuer):
        if self.issuer_der != issuer.subject_der or self.sig_alg not in _SIG_OIDS:
            return False
        kind, h = _SIG_OIDS[self.sig_alg]
        return h is not None and issuer.verify(kind, h, self.tbs, self.sig)


def verify_tst_token(token, imprint, nonce=None):
    """A DER TimeStampToken against the imprint it should carry: {"ok": True, ...} or {"ok": False, "reason"}."""
    try:
        b = bytes(token)
        ci = _kids(b, _need(_tlv(b), 0x30, "the token"))
        if _oid(_val(b, ci[0])) != _OID_SIGNED_DATA:
            return {"ok": False, "reason": "the token is not CMS SignedData"}
        sd = _kids(b, _need(_kids(b, _need(ci[1], 0xA0, "the signed data"))[0], 0x30, "the signed data"))
        encap = _kids(b, sd[2])
        if _oid(_val(b, encap[0])) != _OID_TST_INFO:
            return {"ok": False, "reason": "the signed content is not a TSTInfo"}
        econtent = _val(b, _need(_kids(b, _need(encap[1], 0xA0, "the content"))[0], 0x04, "the content"))
        certs = [_Cert(_whole(b, c)) for n in sd[3:-1] if n[0] == 0xA0 for c in _kids(b, n) if c[0] == 0x30]
        tb = econtent
        tst = _kids(tb, _need(_tlv(tb), 0x30, "the TSTInfo"))
        mi = _kids(tb, tst[2])
        if _oid(_val(tb, _kids(tb, mi[0])[0])) != "2.16.840.1.101.3.4.2.1":
            return {"ok": False, "reason": "the imprint does not use SHA-256"}
        if _val(tb, mi[1]) != bytes(imprint):
            return {"ok": False, "reason": "the token is for a different digest: it does not timestamp this payload"}
        gen_time = _der_time(0x18, _val(tb, _need(tst[4], 0x18, "genTime")))
        token_nonce = next((_val(tb, n).hex().lstrip("0") or "0" for n in tst[5:] if n[0] == 0x02), None)
        if nonce is not None and token_nonce != (nonce.hex().lstrip("0") or "0"):
            return {"ok": False, "reason": "the token does not carry the nonce that was sent"}
        infos = _kids(b, _need(sd[-1], 0x31, "the signer infos"))
        if len(infos) != 1:
            return {"ok": False, "reason": "the token has %d signers, not one" % len(infos)}
        si = _kids(b, infos[0])
        digest_oid = _oid(_val(b, _kids(b, si[2])[0]))
        if digest_oid not in _HASH_OIDS:
            return {"ok": False, "reason": "SHA-1 is not accepted" if digest_oid == "1.3.14.3.2.26" else "unsupported digest %s" % digest_oid}
        h = _HASH_OIDS[digest_oid]
        attrs_node = _need(si[3], 0xA0, "the signed attributes")
        attrs = {}
        for a in _kids(b, attrs_node):
            t, vals = _kids(b, a)
            attrs[_oid(_val(b, t))] = _kids(b, vals)
        if _OID_CONTENT_TYPE not in attrs or _oid(_val(b, attrs[_OID_CONTENT_TYPE][0])) != _OID_TST_INFO:
            return {"ok": False, "reason": "the signed attributes do not say the content is a TSTInfo"}
        if _OID_MESSAGE_DIGEST not in attrs or _val(b, attrs[_OID_MESSAGE_DIGEST][0]) != hashlib.new(h, econtent).digest():
            return {"ok": False, "reason": "the signed attributes do not bind this TSTInfo: it was changed after signing"}
        sig_oid = _oid(_val(b, _kids(b, si[4])[0]))
        if sig_oid not in _SIG_OIDS:
            return {"ok": False, "reason": "unsupported signature algorithm %s" % sig_oid}
        kind, sig_hash = _SIG_OIDS[sig_oid]
        signed = b"\x31" + bytes(_whole(b, attrs_node))[1:]
        signature = _val(b, _need(si[5], 0x04, "the signature"))
        sid = si[1]
        want = (_val(b, _kids(b, sid)[1]).hex().lstrip("0") or "0") if sid[0] == 0x30 else None
        signer = next((c for c in certs if (want is None or c.serial == want) and c.verify(kind, sig_hash or h, signed, signature)), None)
        if signer is None:
            return {"ok": False, "reason": "the authority's signature does not verify with the certificate the token carries"
                    if certs else "the token carries no certificate to check its signature with"}
        ess = attrs.get(_OID_SIGNING_CERT_V2) or attrs.get(_OID_SIGNING_CERT)
        if ess:
            first = _kids(b, _kids(b, ess[0])[0])[0]
            cid = _kids(b, first)
            ess_hash, hash_node = ("sha256" if _OID_SIGNING_CERT_V2 in attrs else "sha1"), cid[0]
            if _OID_SIGNING_CERT_V2 in attrs and cid[0][0] == 0x30:
                ess_hash, hash_node = _HASH_OIDS.get(_oid(_val(b, _kids(b, cid[0])[0]))), cid[1]
            if not ess_hash or _val(b, hash_node) != hashlib.new(ess_hash, signer.der).digest():
                return {"ok": False, "reason": "the signing-certificate attribute names a different certificate"}
        if _OID_TIME_STAMPING not in signer.eku:
            return {"ok": False, "reason": "the signing certificate is not for time-stamping (no id-kp-timeStamping)"}
        if not (signer.not_before <= gen_time[:19] + "Z" <= signer.not_after):
            return {"ok": False, "reason": "genTime is outside the signing certificate's validity"}
        chain = [signer]
        while len(chain) < 8 and not chain[-1].issued(chain[-1]):
            up = next((c for c in certs if c not in chain and chain[-1].issued(c)), None)
            if up is None:
                break
            chain.append(up)
        return {"ok": True, "gen_time": gen_time, "tsa": signer.subject, "tsa_der": signer.der, "root": chain[-1].subject,
                "root_fingerprint256": chain[-1].fingerprint256, "root_self_signed": chain[-1].issued(chain[-1])}
    except (ValueError, IndexError, KeyError) as e:
        return {"ok": False, "reason": "the token cannot be read: %s" % e}


_QUALIFIED_LIST = re.compile(r"^https://(eidas\.ec\.europa\.eu|esignature\.ec\.europa\.eu)/")


def verify_head_timestamp(doc, published=None, trusted=None):
    """A riskrouter-head-timestamp|1 file: [(ok, line), ...]; ok None is a note. trusted: check_trusted_lists() of a
    snapshot of the EU trusted lists, to decide whether a token the file calls qualified really is."""
    lines = []
    signed = doc.get("signed") or {}
    if "head" in signed:
        subject, payload = "riskrouter-evidence-head|v2", head_payload(signed["head"])
    elif "attestation" in signed:
        subject, payload = "riskrouter-ledger-attestation|v1", attestation_payload(signed["attestation"])
    else:
        return [(False, "the file carries no head")]
    if doc.get("subject") != subject or doc.get("payload") != payload:
        return [(False, "the payload is not the one the head it carries produces")]
    if published is not None:
        sig = doc.get("signature") or {}
        key = pick_key(published, sig.get("key_id"))
        ok = key is not None and ecdsa_p256_verify(key["public_key"], payload.encode("utf-8"), sig.get("signature", ""))
        lines.append((ok, "our signature on the head verifies" if ok else "our signature on the head does not verify"))
    r = verify_tst_token(base64.b64decode(doc.get("token", "")), hashlib.sha256(payload.encode("utf-8")).digest())
    if not r["ok"]:
        return lines + [(False, "RFC 3161 token: %s" % r["reason"])]
    if doc.get("gen_time") and doc["gen_time"] != r["gen_time"]:
        lines.append((False, "the file says %s but the token says %s" % (doc["gen_time"], r["gen_time"])))
    tsa = doc.get("tsa") or {}
    lines.append((True, "RFC 3161 token: %s states it saw this head at %s" % (tsa.get("name") or r["tsa"], r["gen_time"])))
    lines.append((None, "chain carried in the token ends at %s%s (SHA-256 %s); compare it with the root the authority publishes"
                  % (r["root"], ", self-signed" if r["root_self_signed"] else "", r["root_fingerprint256"])))
    if trusted is not None:
        q = qualified_tsa(trusted, r["tsa_der"], r["gen_time"])
        if tsa.get("qualified") is True:
            lines.append((q["qualified"], ("qualified eIDAS time stamp, checked against the EU trusted lists: " if q["qualified"]
                          else "the file calls this a qualified time stamp, but the EU trusted lists do not: ") + q["reason"]))
        else:
            lines.append((None, "not a qualified eIDAS time stamp (%s)" % q["reason"]))
    elif tsa.get("qualified") is True:
        if _QUALIFIED_LIST.match(str(tsa.get("trusted_list") or "")):
            lines.append((None, "listed by the operator as a qualified eIDAS time stamp; check the entry: %s" % tsa["trusted_list"]))
        else:
            lines.append((False, "the file calls this a qualified time stamp but names no EU Trusted List entry"))
    else:
        lines.append((None, "not a qualified eIDAS time stamp: evidence of time, without the presumption a qualified one carries"))
    return lines


# ---------------------------------------------------------------------------------------------- EU trusted lists
# Written separately from tools/trusted-lists.mjs (docs/trusted-lists.md): expat for parsing, this file's own
# exclusive canonicalisation and its own RSA check, so the two agree only if both read the lists correctly.

_TL_DS = "http://www.w3.org/2000/09/xmldsig#"
_TL_XML_NS = "http://www.w3.org/XML/1998/namespace"
_TL_EXC = "http://www.w3.org/2001/10/xml-exc-c14n#"
_TL_ENV = "http://www.w3.org/2000/09/xmldsig#enveloped-signature"
_TL_DIGESTS = {"http://www.w3.org/2001/04/xmlenc#sha256": "sha256", "http://www.w3.org/2001/04/xmldsig-more#sha384": "sha384",
               "http://www.w3.org/2001/04/xmlenc#sha512": "sha512"}
_TL_SIGS = {"http://www.w3.org/2001/04/xmldsig-more#rsa-sha256": "sha256", "http://www.w3.org/2001/04/xmldsig-more#rsa-sha384": "sha384",
            "http://www.w3.org/2001/04/xmldsig-more#rsa-sha512": "sha512"}
TL_LOTL_URL = "https://ec.europa.eu/tools/lotl/eu-lotl.xml"
TL_QTST = "http://uri.etsi.org/TrstSvc/Svctype/TSA/QTST"
TL_GRANTED = "http://uri.etsi.org/TrstSvc/TrustedList/Svcstatus/granted"


class _El(object):
    __slots__ = ("name", "attrs", "kids", "up")

    def __init__(self, name, attrs, up):
        self.name, self.attrs, self.kids, self.up = name, attrs, [], up


def _tl_parse(data):
    import xml.parsers.expat
    p = xml.parsers.expat.ParserCreate()
    p.ordered_attributes = True
    p.buffer_text = True
    top = _El("#document", [], None)
    stack = [top]

    def doctype(*_):
        raise ValueError("a DOCTYPE is not accepted")

    def start(name, attrs):
        el = _El(name, [(attrs[i], attrs[i + 1]) for i in range(0, len(attrs), 2)], stack[-1])
        stack[-1].kids.append(el)
        stack.append(el)

    def end(_):
        stack.pop()

    def chars(t):
        if len(stack) > 1:
            k = stack[-1].kids
            if k and isinstance(k[-1], str):
                k[-1] += t
            else:
                k.append(t)

    p.StartDoctypeDeclHandler = doctype
    p.StartElementHandler, p.EndElementHandler, p.CharacterDataHandler = start, end, chars
    p.Parse(data, True)
    roots = [k for k in top.kids if isinstance(k, _El)]
    if len(roots) != 1:
        raise ValueError("not one document element")
    return roots[0]


def _tl_scope(el):
    chain = []
    while el is not None and el.name != "#document":
        chain.insert(0, el)
        el = el.up
    ns = {"xml": _TL_XML_NS}
    for e in chain:
        for k, v in e.attrs:
            if k == "xmlns":
                ns[""] = v
            elif k.startswith("xmlns:"):
                ns[k[6:]] = v
    return ns


def _tl_local(n):
    return n.split(":", 1)[-1]


def _tl_prefix(n):
    return n.split(":", 1)[0] if ":" in n else ""


def _tl_exc_c14n(el, omit=None):
    out = []

    def esc_t(t):
        return t.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace("\r", "&#xD;")

    def esc_a(t):
        return (t.replace("&", "&amp;").replace("<", "&lt;").replace('"', "&quot;")
                .replace("\t", "&#x9;").replace("\n", "&#xA;").replace("\r", "&#xD;"))

    def render(e, scope, done):
        ns = dict(scope)
        for k, v in e.attrs:
            if k == "xmlns":
                ns[""] = v
            elif k.startswith("xmlns:"):
                ns[k[6:]] = v
        attrs = [(k, v) for k, v in e.attrs if k != "xmlns" and not k.startswith("xmlns:")]
        used = {_tl_prefix(e.name)} | {_tl_prefix(k) for k, _ in attrs if ":" in k}
        now = dict(done)
        decls = []
        for pfx in used:
            if pfx == "xml":
                continue
            uri = ns.get(pfx, "")
            if done.get(pfx, "") != uri:
                decls.append((pfx, uri))
                now[pfx] = uri
        decls.sort()
        keyed = sorted(attrs, key=lambda kv: ((_TL_XML_NS if _tl_prefix(kv[0]) == "xml" else ns.get(_tl_prefix(kv[0]), "")) if ":" in kv[0] else "",
                                              _tl_local(kv[0])))
        out.append("<" + e.name)
        for pfx, uri in decls:
            out.append(' xmlns%s="%s"' % ((":" + pfx) if pfx else "", esc_a(uri)))
        for k, v in keyed:
            out.append(' %s="%s"' % (k, esc_a(v)))
        out.append(">")
        for k in e.kids:
            if k is omit:
                continue
            if isinstance(k, str):
                out.append(esc_t(k))
            else:
                render(k, ns, now)
        out.append("</%s>" % e.name)

    render(el, _tl_scope(el.up) if el.up is not None and el.up.name != "#document" else {"xml": _TL_XML_NS}, {})
    return "".join(out).encode("utf-8")


def _tl_all(el):
    yield el
    for k in el.kids:
        if isinstance(k, _El):
            for x in _tl_all(k):
                yield x


def _tl_kid(el, local):
    return next((k for k in (el.kids if el is not None else []) if isinstance(k, _El) and _tl_local(k.name) == local), None)


def _tl_kids(el, local):
    return [k for k in (el.kids if el is not None else []) if isinstance(k, _El) and _tl_local(k.name) == local]


def _tl_text(el):
    return "".join(k if isinstance(k, str) else _tl_text(k) for k in el.kids) if el is not None else ""


def _tl_attr(el, name):
    return next((v for k, v in (el.attrs if el is not None else []) if k == name), None)


def _tl_b64(t):
    return base64.b64decode(re.sub(r"\s+", "", t))


def verify_trusted_list_signature(data):
    """A trusted list's enveloped XML signature: {"ok": True, "cert_der", "fingerprint256", "signing_time"} or a reason."""
    try:
        doc = _tl_parse(data)
    except Exception as e:  # expat raises its own error type
        return {"ok": False, "reason": "not XML: %s" % e}
    sigs = [k for k in _tl_kids(doc, "Signature") if _tl_scope(k).get(_tl_prefix(k.name)) == _TL_DS]
    if len(sigs) != 1:
        return {"ok": False, "reason": "the list carries %d signatures at its top level, not one" % len(sigs)}
    sig = sigs[0]
    si = _tl_kid(sig, "SignedInfo")
    if _tl_attr(_tl_kid(si, "CanonicalizationMethod"), "Algorithm") != _TL_EXC:
        return {"ok": False, "reason": "the canonicalisation is not exclusive XML canonicalisation"}
    sig_hash = _TL_SIGS.get(_tl_attr(_tl_kid(si, "SignatureMethod"), "Algorithm"))
    if not sig_hash:
        return {"ok": False, "reason": "the signature algorithm is not supported here (RSA only)"}
    x509 = next((e for e in _tl_all(_tl_kid(sig, "KeyInfo")) if _tl_local(e.name) == "X509Certificate"), None) if _tl_kid(sig, "KeyInfo") else None
    if x509 is None:
        return {"ok": False, "reason": "the signature carries no certificate"}
    der = _tl_b64(_tl_text(x509))
    cert = _Cert(der)
    ids = {}
    for e in _tl_all(doc):
        for k, v in e.attrs:
            if k in ("Id", "ID", "id"):
                ids[v] = e
    refs = _tl_kids(si, "Reference")
    if not any(_tl_attr(r, "URI") == "" for r in refs):
        return {"ok": False, "reason": "the signature does not cover the whole list"}
    for r in refs:
        uri = _tl_attr(r, "URI")
        ts = [_tl_attr(t, "Algorithm") for t in _tl_kids(_tl_kid(r, "Transforms"), "Transform")]
        if any(t not in (_TL_ENV, _TL_EXC) for t in ts):
            return {"ok": False, "reason": "a transform is not supported"}
        if any(_tl_kid(t, "InclusiveNamespaces") is not None for t in _tl_kids(_tl_kid(r, "Transforms"), "Transform")):
            return {"ok": False, "reason": "inclusive namespace prefixes are not supported"}
        h = _TL_DIGESTS.get(_tl_attr(_tl_kid(r, "DigestMethod"), "Algorithm"))
        if not h:
            return {"ok": False, "reason": "a digest algorithm is not supported"}
        if uri == "":
            target = doc
        elif uri and uri.startswith("#") and uri[1:] in ids:
            target = ids[uri[1:]]
        else:
            return {"ok": False, "reason": "a reference to %s cannot be resolved" % uri}
        got = hashlib.new(h, _tl_exc_c14n(target, sig if _TL_ENV in ts else None)).digest()
        if got != _tl_b64(_tl_text(_tl_kid(r, "DigestValue"))):
            return {"ok": False, "reason": "the list was changed after it was signed" if uri == "" else "the signed part %s was changed after it was signed" % uri}
    if not cert.verify("rsa", sig_hash, _tl_exc_c14n(si), _tl_b64(_tl_text(_tl_kid(sig, "SignatureValue")))):
        return {"ok": False, "reason": "the signature does not verify with the certificate it carries"}
    cd = next((e for e in _tl_all(sig) if _tl_local(e.name) == "CertDigest"), None)
    if cd is not None:
        h = _TL_DIGESTS.get(_tl_attr(_tl_kid(cd, "DigestMethod"), "Algorithm"))
        if not h or hashlib.new(h, der).digest() != _tl_b64(_tl_text(_tl_kid(cd, "DigestValue"))):
            return {"ok": False, "reason": "the signed properties name another signing certificate"}
    st = next((e for e in _tl_all(sig) if _tl_local(e.name) == "SigningTime"), None)
    return {"ok": True, "cert_der": der, "fingerprint256": hashlib.sha256(der).hexdigest(), "signing_time": _tl_text(st).strip() if st is not None else None}


def _tl_ids(el):
    out = {"certs": [], "skis": []}
    for d in (e for e in (_tl_all(el) if el is not None else []) if _tl_local(e.name) == "DigitalId"):
        c, k = _tl_kid(d, "X509Certificate"), _tl_kid(d, "X509SKI")
        if c is not None:
            out["certs"].append(_tl_b64(_tl_text(c)))
        if k is not None:
            out["skis"].append(_tl_b64(_tl_text(k)).hex())
    return out


def read_trusted_list(data):
    """Territory, sequence, next update, the LOTL's pointers and the services with their history."""
    doc = _tl_parse(data)
    scheme = _tl_kid(doc, "SchemeInformation")
    pointers = []
    for ptr in (e for e in _tl_all(scheme) if _tl_local(e.name) == "OtherTSLPointer"):
        terr = next((e for e in _tl_all(ptr) if _tl_local(e.name) == "SchemeTerritory"), None)
        pointers.append(dict(location=_tl_text(_tl_kid(ptr, "TSLLocation")).strip(), territory=_tl_text(terr).strip(), **_tl_ids(_tl_kid(ptr, "ServiceDigitalIdentities"))))
    services = []
    for svc in (e for e in _tl_all(doc) if _tl_local(e.name) == "TSPService"):
        info = _tl_kid(svc, "ServiceInformation")
        names = _tl_kids(_tl_kid(info, "ServiceName"), "Name")
        name = next((_tl_text(n) for n in names if _tl_attr(n, "xml:lang") == "en"), _tl_text(names[0]) if names else "")
        hist = [dict(type=_tl_text(_tl_kid(h, "ServiceTypeIdentifier")).strip(), status=_tl_text(_tl_kid(h, "ServiceStatus")).strip(),
                     start=_tl_text(_tl_kid(h, "StatusStartingTime")).strip(), **_tl_ids(_tl_kid(h, "ServiceDigitalIdentity")))
                for h in _tl_kids(_tl_kid(svc, "ServiceHistory"), "ServiceHistoryInstance")]
        services.append(dict(name=name, type=_tl_text(_tl_kid(info, "ServiceTypeIdentifier")).strip(), status=_tl_text(_tl_kid(info, "ServiceStatus")).strip(),
                             start=_tl_text(_tl_kid(info, "StatusStartingTime")).strip(), history=hist, **_tl_ids(_tl_kid(info, "ServiceDigitalIdentity"))))
    nu = _tl_kid(_tl_kid(scheme, "NextUpdate"), "dateTime")
    return {"territory": _tl_text(_tl_kid(scheme, "SchemeTerritory")).strip(), "sequence": int(_tl_text(_tl_kid(scheme, "TSLSequenceNumber")).strip()),
            "next_update": _tl_text(nu).strip() if nu is not None else None, "pointers": pointers, "services": services}


def check_trusted_lists(directory):
    """A snapshot directory (SOURCES.txt and the lists): {"lines": [(ok, line)], "lists": [...]}, national lists marked trusted."""
    lines, lists = [], []
    with open(os.path.join(directory, "SOURCES.txt"), "r", encoding="utf-8") as fh:
        sources = [l.split() for l in fh.read().strip().splitlines() if len(l.split()) == 2]
    for sha, url in sources:
        path = os.path.join(directory, re.sub(r"[^A-Za-z0-9._-]", "_", re.sub(r"^https?://", "", url)))
        if not os.path.exists(path):
            lines.append((False, "%s: the file is missing" % url))
            continue
        with open(path, "rb") as fh:
            data = fh.read()
        if hashlib.sha256(data).hexdigest() != sha:
            lines.append((False, "%s: not the file fetched (its SHA-256 differs from SOURCES.txt)" % url))
            continue
        v = verify_trusted_list_signature(data)
        if not v["ok"]:
            lines.append((False, "%s: %s" % (url, v["reason"])))
            continue
        lst = read_trusted_list(data)
        lists.append({"url": url, "list": lst, "signer": v, "trusted": False})
        lines.append((True, "%s: %s list no. %d, signature verifies" % (url, lst["territory"], lst["sequence"])))
    lotl = next((l for l in lists if l["url"] == TL_LOTL_URL), None)
    if lotl is None:
        lines.append((False, "the snapshot has no verified EU List of Trusted Lists"))
        return {"lines": lines, "lists": lists}
    own = [p for p in lotl["list"]["pointers"] if p["location"] == TL_LOTL_URL]
    ok = any(lotl["signer"]["cert_der"] in p["certs"] for p in own)
    lines.append((ok, "the EU list is signed by a certificate its own pointer lists (SHA-256 %s); compare it with the Official Journal"
                  % lotl["signer"]["fingerprint256"] if ok else "the EU list is not signed by a certificate its own pointer lists"))
    for l in lists:
        if l is lotl:
            continue
        ptr = next((p for p in lotl["list"]["pointers"] if p["location"] == l["url"]), None)
        if ptr is None or ptr["territory"] != l["list"]["territory"] or l["signer"]["cert_der"] not in ptr["certs"]:
            lines.append((False, "%s: not signed by a certificate the EU list gives for that territory at that address" % l["url"]))
            continue
        l["trusted"] = True
        lines.append((True, "%s: signed by a certificate the EU list gives for %s" % (l["url"], ptr["territory"])))
    return {"lines": lines, "lists": lists}


def _tl_ski(der):
    i = der.find(bytes.fromhex("0603551d0e"))
    if i < 0:
        return None
    j = i + 5
    if der[j] == 0x01:
        j += 3
    if der[j] != 0x04:
        return None
    k = j + 2 + ((der[j + 1] & 0x7F) if der[j + 1] & 0x80 else 0)
    return der[k + 2:k + 2 + der[k + 1]].hex() if der[k] == 0x04 else None


def qualified_tsa(checked, cert_der, at):
    """Is this time-stamping unit certificate a granted TSA/QTST service at `at` on the trusted national lists?"""
    cert = _Cert(cert_der)
    ski = _tl_ski(bytes(cert_der))
    trusted = [l for l in checked["lists"] if l["trusted"]]
    if not trusted:
        return {"qualified": False, "reason": "no national list in the snapshot checked out"}

    def match(ids):
        if bytes(cert_der) in ids["certs"] or (ski and ski in ids["skis"]):
            return True
        return any(cert.issued(_Cert(c)) for c in ids["certs"])

    when = at[:19] + "Z"
    for l in trusted:
        for s in l["list"]["services"]:
            if not (match(s) or any(match(h) for h in s["history"])):
                continue
            nu = l["list"]["next_update"]
            if nu and nu[:19] + "Z" < when:
                return {"qualified": False, "reason": "listed by %s as %s, but the list checked was due for its next update (%s) before %s: fetch the lists again" % (l["list"]["territory"], s["name"], nu, at)}
            entries = sorted([dict(type=s["type"], status=s["status"], start=s["start"])] + s["history"], key=lambda e: e["start"], reverse=True)
            cur = next((e for e in entries if e["start"][:19] + "Z" <= when), None)
            where = "listed by %s as %s" % (l["list"]["territory"], s["name"])
            if cur is None:
                return {"qualified": False, "reason": "%s, with no status yet at %s" % (where, at)}
            if cur["type"] != TL_QTST or cur["status"] != TL_GRANTED:
                return {"qualified": False, "reason": "%s, %s at %s" % (where, cur["status"].rsplit("/", 1)[-1] if cur["type"] == TL_QTST else "not a qualified time-stamping service", at)}
            return {"qualified": True, "reason": "a qualified time-stamping service at %s: %s, on the %s list, granted from %s" % (at, s["name"], l["list"]["territory"], cur["start"])}
    return {"qualified": False, "reason": "not listed as a qualified time-stamping service on the lists checked (%s)" % ", ".join(l["list"]["territory"] for l in trusted)}


def head_payload(head):
    return "|".join(["riskrouter-evidence-head", "v2", str(head["tree_size"]), head["root_hash"], head["timestamp"]])


def cosign_payload(witness_id, tree_size, root, cosigned_at):
    return "|".join(["riskrouter-evidence-cosign", "v2", witness_id, str(tree_size), root, cosigned_at])


def verify_head_signature(head, signature, published):
    if not signature:
        return {"ok": False, "reason": "the head carries no signature"}
    payload = head_payload(head)
    if signature.get("signed_payload") and signature["signed_payload"] != payload:
        return {"ok": False, "reason": "the signature covers different content than the head claims"}
    key = pick_key(published, signature.get("key_id"))
    if key is None:
        return {"ok": False, "reason": "signed with key %s, which is not among the keys supplied" % (signature.get("key_id") or "(unnamed)")}
    if not ecdsa_p256_verify(key["public_key"], payload.encode("utf-8"), signature.get("signature", "")):
        return {"ok": False, "reason": "the head signature does not verify against the published key"}
    return {"ok": True}


def verify_evidence_proof(doc, saved_head=None, signer_public_key=None):
    """A v2 proof, against the head it carries or a head the holder saved; a v3 leaf's client signature is checked too."""
    entry = doc.get("entry") or {}
    try:
        leaf = leaf_hash(leaf_string(entry).encode("utf-8"))
    except (KeyError, TypeError):
        return {"intact": False, "reason": "the proof carries no complete entry"}
    if entry.get("leaf_hash") and entry["leaf_hash"] != leaf:
        return {"intact": False, "reason": "the entry does not produce the leaf hash it claims"}
    head = saved_head or doc.get("head")
    if not head:
        return {"intact": False, "reason": "no head to check against: pass the head you saved with --saved-head"}
    if int(head["tree_size"]) != int(doc.get("tree_size", -1)):
        return {"intact": False, "reason": "the proof is for tree_size %s but the head is for %s" % (doc.get("tree_size"), head["tree_size"])}
    if not verify_inclusion(int(entry["leaf_index"]), int(head["tree_size"]), leaf, doc.get("audit_path") or [], head["root_hash"]):
        return {"intact": False, "reason": "the audit path does not lead from this entry to the head's root"}
    result = {"intact": True, "leaf_index": int(entry["leaf_index"]), "tree_size": int(head["tree_size"]), "root_hash": head["root_hash"]}
    if int(entry.get("leaf_version") or 2) == 3:
        # A v3 leaf carries the decision-maker's own signature; a proof of one is
        # not intact unless that signature verifies too. The key comes with the
        # proof (signer_public_key); pass --signer-key to use one the signer
        # published instead, which is the stronger check.
        key = signer_public_key or doc.get("signer_public_key")
        if not key:
            return {"intact": False, "reason": "a v3 leaf, but no signer key to verify the client signature with"}
        if not verify_claim(entry, key):
            return {"intact": False, "reason": "the client signature does not verify over the claim payload with the signer's key"}
        result["signer_key_id"] = entry["signer_key_id"]
        result["claimed_at"] = entry["claimed_at"]
    return result


def verify_consistency_doc(doc, saved_head):
    head = doc.get("head")
    if not head:
        return {"intact": False, "reason": "the proof carries no current head"}
    if int(saved_head["tree_size"]) != int(doc.get("first", -1)):
        return {"intact": False, "reason": "the proof starts at %s but the head you saved has %s leaves" % (doc.get("first"), saved_head["tree_size"])}
    if int(head["tree_size"]) != int(doc.get("second", -1)):
        return {"intact": False, "reason": "the proof ends at a different size than its head"}
    ok = verify_consistency(int(saved_head["tree_size"]), int(head["tree_size"]), saved_head["root_hash"], head["root_hash"], doc.get("proof") or [])
    if not ok:
        return {"intact": False, "reason": "the current head is NOT consistent with the head you saved: history was rewritten"}
    return {"intact": True, "first": int(saved_head["tree_size"]), "second": int(head["tree_size"])}


def verify_cosignature(doc, witness_key, published=None):
    if doc.get("format") != "riskrouter-evidence-cosignature|v2":
        return {"ok": False, "reason": "not a cosignature file"}
    if doc.get("witness_id") != witness_key.get("witness_id"):
        return {"ok": False, "reason": "signed by %s, not %s" % (doc.get("witness_id"), witness_key.get("witness_id"))}
    head = doc["head"]
    payload = cosign_payload(doc["witness_id"], head["tree_size"], head["root_hash"], doc["cosigned_at"])
    sig = doc.get("cosignature") or {}
    if sig.get("signed_payload") and sig["signed_payload"] != payload:
        return {"ok": False, "reason": "the cosignature covers different content than the file claims"}
    if not ecdsa_p256_verify(witness_key["public_key"], payload.encode("utf-8"), sig.get("signature", "")):
        return {"ok": False, "reason": "the witness signature does not verify"}
    if published is not None:
        ours = verify_head_signature(head, doc.get("head_signature"), published)
        if not ours["ok"]:
            return {"ok": False, "reason": "the head it witnessed is not one we signed: " + ours["reason"]}
    return {"ok": True, "tree_size": head["tree_size"], "root_hash": head["root_hash"]}


# ------------------------------------ C2SP checkpoints and cosignatures (Ed25519)
# c2sp.org/signed-note, tlog-checkpoint and tlog-cosignature, as the public
# witness network speaks them (docs/transparency-log.md). Ed25519 verification
# from RFC 8032, section 5.1.7, in plain integers.

_ED_P = 2 ** 255 - 19
_ED_L = 2 ** 252 + 27742317777372353535851937790883648493
_ED_D = -121665 * pow(121666, _ED_P - 2, _ED_P) % _ED_P
_ED_I = pow(2, (_ED_P - 1) // 4, _ED_P)


def _ed_add(p, q):
    a = (p[1] - p[0]) * (q[1] - q[0]) % _ED_P
    b = (p[1] + p[0]) * (q[1] + q[0]) % _ED_P
    c = 2 * p[3] * q[3] * _ED_D % _ED_P
    d = 2 * p[2] * q[2] % _ED_P
    e, f, g, h = b - a, d - c, d + c, b + a
    return (e * f % _ED_P, g * h % _ED_P, f * g % _ED_P, e * h % _ED_P)


def _ed_mul(s, p):
    q = (0, 1, 1, 0)
    while s > 0:
        if s & 1:
            q = _ed_add(q, p)
        p = _ed_add(p, p)
        s >>= 1
    return q


def _ed_equal(p, q):
    return (p[0] * q[2] - q[0] * p[2]) % _ED_P == 0 and (p[1] * q[2] - q[1] * p[2]) % _ED_P == 0


def _ed_recover_x(y, sign):
    if y >= _ED_P:
        return None
    x2 = (y * y - 1) * pow(_ED_D * y * y + 1, _ED_P - 2, _ED_P) % _ED_P
    if x2 == 0:
        return None if sign else 0
    x = pow(x2, (_ED_P + 3) // 8, _ED_P)
    if (x * x - x2) % _ED_P != 0:
        x = x * _ED_I % _ED_P
    if (x * x - x2) % _ED_P != 0:
        return None
    if (x & 1) != sign:
        x = _ED_P - x
    return x


def _ed_decompress(b):
    if len(b) != 32:
        return None
    y = int.from_bytes(b, "little")
    sign = y >> 255
    y &= (1 << 255) - 1
    x = _ed_recover_x(y, sign)
    return None if x is None else (x, y, 1, x * y % _ED_P)


_ED_GY = 4 * pow(5, _ED_P - 2, _ED_P) % _ED_P
_ED_G = (_ed_recover_x(_ED_GY, 0), _ED_GY, 1, _ed_recover_x(_ED_GY, 0) * _ED_GY % _ED_P)


def ed25519_verify(public, message, signature):
    if len(public) != 32 or len(signature) != 64:
        return False
    a = _ed_decompress(public)
    r = _ed_decompress(signature[:32])
    if a is None or r is None:
        return False
    s = int.from_bytes(signature[32:], "little")
    if s >= _ED_L:
        return False
    h = int.from_bytes(hashlib.sha512(signature[:32] + public + message).digest(), "little") % _ED_L
    return _ed_equal(_ed_mul(s, _ED_G), _ed_add(r, _ed_mul(h, a)))


def note_key_id(name, sig_type, public):
    return hashlib.sha256(name.encode("utf-8") + b"\n" + bytes([sig_type]) + public).digest()[:4].hex()


def parse_vkey(vkey):
    # The key material is base64, which may itself contain "+": split at the first two only.
    parts = vkey.strip().split("+", 2)
    if len(parts) != 3 or not parts[0] or re.search(r"\s", parts[0]):
        raise ValueError("a vkey is name+keyid+key")
    name, kid, material = parts
    raw = base64.b64decode(material, validate=True)
    if raw[0] not in (0x01, 0x04) or len(raw) != 33:
        raise ValueError("only Ed25519 note keys (0x01) and cosignature/v1 keys (0x04) are supported")
    if note_key_id(name, raw[0], raw[1:]) != kid:
        raise ValueError("the vkey's key ID does not match its name and key")
    return {"name": name, "id": kid, "type": raw[0], "public": raw[1:]}


def parse_note(note):
    if re.search(r"[\x00-\x09\x0b-\x1f]", note):
        raise ValueError("a note may contain no control characters other than newline")
    split = note.rfind("\n\n")
    if split < 0 or not note.endswith("\n"):
        raise ValueError("a note has a text, a blank line, then signatures")
    text = note[:split + 1]
    sigs = []
    for line in note[split + 2:-1].split("\n"):
        m = re.match(r"^— (\S+) ([A-Za-z0-9+/]+={0,2})$", line)
        if not m:
            raise ValueError("not a signature line: " + line[:80])
        raw = base64.b64decode(m.group(2), validate=True)
        sigs.append({"name": m.group(1), "id": raw[:4].hex(), "sig": raw[4:]})
    return text, sigs


def verify_note(note, vkeys):
    """c2sp.org/signed-note: unknown keys are ignored, a known key that fails rejects the note, one must verify."""
    try:
        text, sigs = parse_note(note)
    except ValueError as e:
        return {"ok": False, "reason": str(e)}
    verified = []
    for s in sigs:
        k = next((k for k in vkeys if k["name"] == s["name"] and k["id"] == s["id"]), None)
        if k is None:
            continue
        if k["type"] == 0x01:
            ok, ts = len(s["sig"]) == 64 and ed25519_verify(k["public"], text.encode("utf-8"), s["sig"]), None
        else:
            ts = int.from_bytes(s["sig"][:8], "big") if len(s["sig"]) == 72 else None
            message = ("cosignature/v1\ntime %d\n" % ts + text).encode("utf-8") if ts is not None else b""
            ok = ts is not None and ed25519_verify(k["public"], message, s["sig"][8:])
        if not ok:
            return {"ok": False, "reason": "the signature by %s (%s) does not verify" % (s["name"], s["id"])}
        verified.append({"name": k["name"], "type": k["type"], "timestamp": ts})
    if not verified:
        return {"ok": False, "reason": "no signature from a key you trust"}
    return {"ok": True, "text": text, "verified": verified}


def parse_checkpoint(text):
    lines = text.split("\n")
    if lines.pop() != "" or len(lines) < 3 or any(not l for l in lines):
        raise ValueError("a checkpoint has an origin, a size and a root, each on its own line")
    if not re.match(r"^(0|[1-9][0-9]*)$", lines[1]):
        raise ValueError("the size is a decimal with no leading zeroes")
    root = base64.b64decode(lines[2], validate=True)
    if len(root) != 32:
        raise ValueError("the root is 32 bytes")
    return {"origin": lines[0], "tree_size": int(lines[1]), "root_hash": root.hex(), "extensions": lines[3:]}


def verify_checkpoint(note, log_vkey, witness_vkeys=()):
    """Our signature must verify; each known witness's cosignature is checked and reported."""
    log_key = parse_vkey(log_vkey)
    results = []
    ours = verify_note(note, [log_key])
    if not ours["ok"]:
        return [(False, ours["reason"])]
    cp = parse_checkpoint(ours["text"])
    if cp["origin"] != log_key["name"]:
        return [(False, "the checkpoint names origin %s, not %s" % (cp["origin"], log_key["name"]))]
    results.append((True, "our signature holds: tree_size %d, root %s, origin %s" % (cp["tree_size"], cp["root_hash"], cp["origin"])))
    for wv in witness_vkeys:
        wk = parse_vkey(wv)
        if not any(l.startswith("— %s " % wk["name"]) for l in note.split("\n")):
            continue
        w = verify_note(note, [wk])
        results.append((w["ok"], "%s cosigned it at %s" % (wk["name"], datetime.fromtimestamp(w["verified"][0]["timestamp"], timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
                        if w["ok"] else "%s: %s" % (wk["name"], w["reason"])))
    return results


# ------------------------------------------------------ SCITT COSE Receipts
# RFC 9942 receipts from the log (docs/scitt.md): COSE_Sign1, ES256, vds 395 = 1
# (RFC9162_SHA256), inclusion proof at vdp 396 / -1, detached payload = the root.
# A small strict CBOR reader and writer, enough for these structures.

class _Tag(object):
    def __init__(self, tag, value):
        self.tag, self.value = tag, value


def cbor_decode(data):
    pos = [0]

    def need(n):
        if pos[0] + n > len(data):
            raise ValueError("CBOR ends early")

    def arg(info):
        if info < 24:
            return info
        size = {24: 1, 25: 2, 26: 4, 27: 8}.get(info)
        if size is None:
            raise ValueError("indefinite lengths are not accepted")
        need(size)
        v = int.from_bytes(data[pos[0]:pos[0] + size], "big")
        pos[0] += size
        return v

    def item(depth):
        if depth > 16:
            raise ValueError("CBOR nested too deep")
        need(1)
        ib = data[pos[0]]
        pos[0] += 1
        major, info = ib >> 5, ib & 0x1F
        if major == 7:
            simple = {20: False, 21: True, 22: None}
            if info not in simple:
                raise ValueError("floats and simple values are not accepted")
            return simple[info]
        n = arg(info)
        if major == 0:
            return n
        if major == 1:
            return -1 - n
        if major in (2, 3):
            need(n)
            v = data[pos[0]:pos[0] + n]
            pos[0] += n
            return bytes(v) if major == 2 else v.decode("utf-8")
        if major == 4:
            return [item(depth + 1) for _ in range(n)]
        if major == 5:
            m = {}
            for _ in range(n):
                k = item(depth + 1)
                if k in m:
                    raise ValueError("a map key appears twice")
                m[k] = item(depth + 1)
            return m
        if major == 6:
            return _Tag(n, item(depth + 1))
        raise ValueError("unknown CBOR major type")

    v = item(0)
    if pos[0] != len(data):
        raise ValueError("bytes after the CBOR item")
    return v


def _cbor_head(major, n):
    if n < 24:
        return bytes([(major << 5) | n])
    for size, info in ((1, 24), (2, 25), (4, 26), (8, 27)):
        if n < 256 ** size:
            return bytes([(major << 5) | info]) + n.to_bytes(size, "big")
    raise ValueError("too large")


def cbor_encode(v):
    """Enough for Sig_structure and a registered statement: text, bytes, arrays, maps, tags, small ints."""
    if isinstance(v, _Tag):
        return _cbor_head(6, v.tag) + cbor_encode(v.value)
    if isinstance(v, bytes):
        return _cbor_head(2, len(v)) + v
    if isinstance(v, str):
        b = v.encode("utf-8")
        return _cbor_head(3, len(b)) + b
    if isinstance(v, list):
        return _cbor_head(4, len(v)) + b"".join(cbor_encode(x) for x in v)
    if isinstance(v, dict):
        return _cbor_head(5, len(v)) + b"".join(cbor_encode(k) + cbor_encode(x) for k, x in v.items())
    if isinstance(v, int) and not isinstance(v, bool):
        return _cbor_head(0, v) if v >= 0 else _cbor_head(1, -1 - v)
    raise ValueError("cannot encode %r" % (v,))


def _sign1(data):
    t = cbor_decode(data)
    if not isinstance(t, _Tag) or t.tag != 18 or not isinstance(t.value, list) or len(t.value) != 4:
        raise ValueError("not a tagged COSE_Sign1")
    prot_bytes, unprot, payload, sig = t.value
    return prot_bytes, (cbor_decode(prot_bytes) if prot_bytes else {}), unprot, payload, sig


def statement_digest(data):
    """SHA-256 of the Signed Statement with its unprotected header emptied: its record_digest in the log."""
    prot_bytes, _, _, payload, sig = _sign1(data)
    return hashlib.sha256(cbor_encode(_Tag(18, [prot_bytes, {}, payload, sig]))).hexdigest()


def _root_from_path(index, size, leaf, path):
    if index < 0 or index >= size:
        return None
    fn, sn, r = index, size - 1, leaf
    for p in path:
        if sn == 0:
            return None
        if fn % 2 == 1 or fn == sn:
            r = node_hash(p, r)
            if fn % 2 == 0:
                while fn % 2 == 0 and fn != 0:
                    fn //= 2
                    sn //= 2
        else:
            r = node_hash(r, p)
        fn //= 2
        sn //= 2
    return r if sn == 0 else None


def verify_receipt(data, published, statement=None):
    """Rebuild the leaf from the receipt, walk the inclusion proof to a root, check our ES256 signature over it."""
    try:
        prot_bytes, prot, unprot, _, sig = _sign1(data)
    except ValueError as e:
        return {"ok": False, "reason": "not a receipt: %s" % e}
    if prot.get(1) != -7 or prot.get(395) != 1 or prot.get("riskrouter-profile") != "riskrouter-scitt-receipt|1":
        return {"ok": False, "reason": "not an ES256 RFC9162_SHA256 riskrouter-scitt-receipt|1"}
    cwt, fields = prot.get(15) or {}, prot.get("riskrouter-leaf")
    digest = cwt.get(2)
    if not isinstance(digest, str) or not HEX64.match(digest) or not isinstance(fields, list) or len(fields) != 4:
        return {"ok": False, "reason": "the receipt does not carry the leaf it proves"}
    proofs = (unprot.get(396) or {}).get(-1) if isinstance(unprot, dict) else None
    if not isinstance(proofs, list) or len(proofs) != 1:
        return {"ok": False, "reason": "the receipt carries no single inclusion proof"}
    tree_size, proof_index, path = cbor_decode(proofs[0])
    leaf_index, created_at, distributor_id, kind = fields
    if proof_index != leaf_index:
        return {"ok": False, "reason": "the inclusion proof is for another leaf than the receipt names"}
    leaf = leaf_hash(leaf_string({"leaf_index": leaf_index, "created_at": created_at, "distributor_id": distributor_id,
                                  "kind": kind, "record_digest": digest}).encode("utf-8"))
    root = _root_from_path(leaf_index, tree_size, leaf, [p.hex() for p in path])
    if root is None:
        return {"ok": False, "reason": "the inclusion proof does not lead to a root"}
    key = pick_key(published, prot.get(4, b"").decode("utf-8", "replace"))
    if key is None:
        return {"ok": False, "reason": "signed with a key that is not among the keys you trust"}
    tbs = cbor_encode(["Signature1", prot_bytes, b"", bytes.fromhex(root)])
    if not ecdsa_p256_verify(key["public_key"], tbs, base64.b64encode(sig).decode("ascii")):
        return {"ok": False, "reason": "our signature over the root does not verify: the receipt was changed, or is not for this leaf"}
    if statement is not None and statement_digest(statement) != digest:
        return {"ok": False, "reason": "the receipt is for another statement"}
    return {"ok": True, "tree_size": tree_size, "leaf_index": leaf_index, "root_hash": root, "statement_digest": digest, "kind": kind}


def _cose_main(path, argv):
    with open(path, "rb") as fh:
        data = fh.read()
    key_path = _arg(argv, "--key")
    if not key_path:
        print("a receipt is checked against our published key: pass --key (a key file, or anchors/)", file=sys.stderr)
        return 2
    published = load_keyring(key_path)
    try:
        _, prot, unprot, _, _ = _sign1(data)
    except ValueError as e:
        print("FAIL  not a COSE_Sign1: %s" % e)
        return 1
    failed = False
    statement_path = _arg(argv, "--statement")
    if isinstance(unprot, dict) and 394 in unprot:
        results = [verify_receipt(r, published, data) for r in unprot[394]]   # a Transparent Statement
    else:
        stmt = open(statement_path, "rb").read() if statement_path else None
        results = [verify_receipt(data, published, stmt)]
    for r in results:
        print(("OK    statement %s is leaf %d in a tree of %d leaves with root %s; we signed that root"
               % (r["statement_digest"], r["leaf_index"], r["tree_size"], r["root_hash"])) if r["ok"] else "FAIL  " + r["reason"])
        failed = failed or not r["ok"]
    return 1 if failed else 0


# ----------------------------------------------------------------- self-test

def self_test():
    """RFC 6962 reference roots, and one known ECDSA P-256 signature."""
    leaves = [leaf_hash(bytes.fromhex(h)) for h in
              ["", "00", "10", "2021", "3031", "40414243", "5051525354555657", "606162636465666768696a6b6c6d6e6f"]]
    roots = ["6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d",
             "fac54203e7cc696cf0dfcb42c92a1d9dbaf70ad9e621f4bd8d98662f00e3c125",
             "aeb6bcfe274b70a14fb067a5e5578264db0fa9b51af5e0ba159158f329e06e77",
             "d37ee418976dd95753c1c73862b9398fa2a2cf9b4ff0fdfe8b30cd95209614b7",
             "4e3bbb1f7b478dcfe71fb631631519a3bca12c9aefca1612bfce4c13a86264d4",
             "76e67dadbcdf1e10e1b74ddc608abd2f98dfb16fbce75277b5232a127f2087ef",
             "ddb89be403809e325750d3d263cd78929c2942b7942a34b77e122c9594a74c8c",
             "5dc9da79a70659a9ad559cb701ded9a2ab9d823aad2f4960cfe370eff4604328"]
    for n in range(1, 9):
        assert root_hash(leaves[:n]) == roots[n - 1], "RFC 6962 root %d" % n
    assert root_hash([]) == EMPTY_ROOT
    assert _on_curve(G)
    # RFC 8032, section 7.1, test 2: one byte, and the same byte changed.
    pub = bytes.fromhex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")
    sig = bytes.fromhex("92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
                        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00")
    assert ed25519_verify(pub, bytes([0x72]), sig)
    assert not ed25519_verify(pub, bytes([0x73]), sig)
    return True


# ---------------------------------------------------------------------- CLI

def _arg(argv, name):
    if name in argv:
        i = argv.index(name)
        if i + 1 < len(argv):
            return argv[i + 1]
    return None


def _load(path):
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def _args(argv, name):
    return [argv[i + 1] for i, a in enumerate(argv) if a == name and i + 1 < len(argv)]


def _vkey(value):
    return open(value, "r", encoding="utf-8").read().strip() if os.path.isfile(value) else value.strip()


def _checkpoint_main(path, argv):
    """A C2SP checkpoint note; beside checkpoint.txt, any *.cosignature lines are read too."""
    with open(path, "r", encoding="utf-8") as fh:
        note = fh.read()
    if os.path.basename(path) == "checkpoint.txt":
        folder = os.path.dirname(path) or "."
        for f in sorted(os.listdir(folder)):
            if f.endswith(".cosignature"):
                with open(os.path.join(folder, f), "r", encoding="utf-8") as fh:
                    note += fh.read()
    vkey = _arg(argv, "--vkey")
    if not vkey:
        print("a checkpoint is checked against the log's published key: pass --vkey (the vkey, or a file holding it)", file=sys.stderr)
        return 2
    failed = False
    for ok, line in verify_checkpoint(note, _vkey(vkey), [_vkey(v) for v in _args(argv, "--witness-vkey")]):
        print(("OK    " if ok else "FAIL  ") + line)
        failed = failed or not ok
    return 1 if failed else 0


# ------------------------------------------------- heads anchored in Bitcoin
# anchors/ots/evidence-head-N.payload holds a v2 head's frozen payload, UTF-8,
# and nothing else; each evidence-head-N.payload.CALENDAR.ots beside it is an
# OpenTimestamps proof that starts from its SHA-256, the imprint the RFC 3161
# tokens carry. Checked here without a Bitcoin node: the payload, the binding,
# and the proof's state. `ots verify` checks the block header itself.

OTS_MAGIC = bytes.fromhex("004f70656e54696d657374616d7073000050726f6f6600bf89e2e884e89294")
OTS_PENDING = bytes.fromhex("83dfe30d2ef90c8e")
OTS_BITCOIN = bytes.fromhex("0588960d73d71901")
HEAD_PAYLOAD_RE = re.compile(r"^riskrouter-evidence-head\|v2\|(0|[1-9][0-9]*)\|([0-9a-f]{64})\|"
                             r"([0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{1,6})?Z)$")


def _ots_states(proof):
    """(pending count, block heights) from the attestation tags the format fixes."""
    pending, blocks, at = proof.count(OTS_PENDING), [], proof.find(OTS_BITCOIN)
    while at != -1:
        i = at + len(OTS_BITCOIN)
        values = []
        for _ in range(2):           # payload length, then the block height, each a varuint
            v, shift = 0, 0
            while True:
                b = proof[i]
                i += 1
                v += (b & 0x7f) << shift
                shift += 7
                if not b & 0x80:
                    break
            values.append(v)
        blocks.append(values[1])
        at = proof.find(OTS_BITCOIN, at + 1)
    return pending, blocks


def verify_head_anchor(payload, proof, calendar="the calendar"):
    """[(ok, line), ...]; ok None is a note. The verdicts tools/head-anchor.mjs gives."""
    try:
        text = payload.decode("utf-8")
    except UnicodeDecodeError:
        text = ""
    m = HEAD_PAYLOAD_RE.match(text) if text and not text.endswith("\n") else None
    if not m:
        return [(False, "the anchored file is not exactly one evidence-head payload")]
    out = [(True, "the anchored file is the head payload for tree size %s, root %s, signed for %s" % (m.group(1), m.group(2), m.group(3)))]
    if len(proof) < len(OTS_MAGIC) + 34:
        return out + [(False, "too short to be an OpenTimestamps proof")]
    if proof[:len(OTS_MAGIC)] != OTS_MAGIC:
        return out + [(False, "not an OpenTimestamps proof (header magic)")]
    if proof[len(OTS_MAGIC)] != 0x01:
        return out + [(False, "unknown proof version %d" % proof[len(OTS_MAGIC)])]
    if proof[len(OTS_MAGIC) + 1] != 0x08:
        return out + [(False, "the proof does not start from a SHA-256 digest")]
    committed = proof[len(OTS_MAGIC) + 2:len(OTS_MAGIC) + 34].hex()
    want = sha256_hex(payload)
    if committed != want:
        return out + [(False, "the proof commits to %s, not to this payload (%s)" % (committed, want))]
    out.append((True, "the proof commits to the SHA-256 of that payload, the same imprint the RFC 3161 tokens carry"))
    pending, blocks = _ots_states(proof)
    if blocks:
        out.append((True, "the proof carries a Bitcoin attestation: block %s" % ", ".join(str(b) for b in blocks)))
        out.append((None, "that the block header really carries the committed root is what the standard client checks: ots verify <proof> <payload>"))
    elif pending:
        out.append((None, "submitted to %s, not yet in a Bitcoin block; it becomes one after the next upgrade" % calendar))
    else:
        out.append((False, "the proof carries no attestation at all"))
    return out


def _ots_main(path):
    m = re.match(r"^(evidence-head-[0-9]+\.payload)\.([a-z0-9-]+)\.ots$", os.path.basename(path))
    if not m:
        print("FAIL  not named <evidence-head-N.payload>.<calendar>.ots, so its payload cannot be found")
        return 1
    target = os.path.join(os.path.dirname(path), m.group(1))
    if not os.path.exists(target):
        print("FAIL  %s is missing" % target)
        return 1
    with open(target, "rb") as fh:
        payload = fh.read()
    with open(path, "rb") as fh:
        proof = fh.read()
    failed = False
    for ok, line in verify_head_anchor(payload, proof, m.group(2)):
        print(("NOTE  " if ok is None else "OK    " if ok else "FAIL  ") + line)
        failed = failed or ok is False
    return 1 if failed else 0


def main(argv):
    if "--self-test" in argv:
        self_test()
        print("OK    RFC 6962 reference roots, the P-256 curve and RFC 8032 Ed25519 check out")
        return 0
    files = [a for i, a in enumerate(argv) if not a.startswith("--") and (i == 0 or not argv[i - 1].startswith("--"))]
    if not files:
        print(__doc__.strip(), file=sys.stderr)
        return 2
    if os.path.isdir(files[0]) and os.path.exists(os.path.join(files[0], "SOURCES.txt")):
        checked = check_trusted_lists(files[0])
        for ok, line in checked["lines"]:
            print(("OK    " if ok else "FAIL  ") + line)
        return 0 if all(ok for ok, _ in checked["lines"]) else 1
    with open(files[0], "rb") as fh:
        first = fh.read(len(OTS_MAGIC))
    if first[:1] == b"\xd2":            # a tagged COSE_Sign1: a receipt or a Transparent Statement
        return _cose_main(files[0], argv)
    if first == OTS_MAGIC:               # an OpenTimestamps proof of an anchored head
        return _ots_main(files[0])
    with open(files[0], "r", encoding="utf-8") as fh:
        head = fh.read(4096)
    if not head.lstrip().startswith(("{", "[")) and "\n\n\u2014 " in open(files[0], "r", encoding="utf-8").read():
        return _checkpoint_main(files[0], argv)
    doc = _load(files[0])
    key_path = _arg(argv, "--key")
    published = load_keyring(key_path) if key_path else None
    fmt = doc.get("format", "") if isinstance(doc, dict) else ""
    failed = False

    def report(ok, line):
        nonlocal failed
        print(("OK    " if ok else "FAIL  ") + line)
        failed = failed or not ok

    if isinstance(doc, list):
        r = verify_rows(doc)
        report(r["intact"], "%d entries, each rebuilt from its content; head %s" % (r["checked"], r["head_hash"]) if r["intact"]
               else "broken at entry %s: %s" % (r.get("broken_at"), r["reason"]))
    elif fmt.startswith("riskrouter-ledger-export|"):
        r = verify_export(doc)
        report(r["intact"], "%d links to the head; %d of your entries rebuilt from content, the rest followed by digest only"
               % (r["checked"], r["proved"]) if r["intact"] else "broken at entry %s: %s" % (r.get("broken_at"), r["reason"]))
    elif fmt == "riskrouter-entry-proof|v1":
        r = verify_entry_proof(doc)
        report(r["intact"], "entry %d rebuilt from its content; %d links to the head, followed by digest only"
               % (r["index"], r["links"]) if r["intact"] else "broken at %s: %s" % (r.get("broken_at"), r["reason"]))
    elif fmt == "riskrouter-evidence-proof|v2":
        saved = _arg(argv, "--saved-head")
        signer = _arg(argv, "--signer-key")
        r = verify_evidence_proof(doc, _load(saved).get("head", _load(saved)) if saved else None, _load(signer) if signer else None)
        report(r["intact"], "entry %d is in the tree of %d leaves with root %s" % (r["leaf_index"], r["tree_size"], r["root_hash"])
               if r["intact"] else r["reason"])
        if r["intact"] and r.get("signer_key_id"):
            report(True, "the signer %s asserted this claim at %s; its own signature verifies%s"
                   % (r["signer_key_id"], r["claimed_at"], " against the key you supplied" if signer else " against the key the proof carries"))
        if published is not None and not saved and doc.get("head"):
            s = verify_head_signature(doc["head"], doc.get("signature"), published)
            report(s["ok"], "we signed that head" if s["ok"] else s["reason"])
    elif fmt == "riskrouter-zk-linear-proof|1":
        model_path = _arg(argv, "--model")
        if not model_path:
            print("a zero-knowledge proof is checked against the model's commitment: pass --model commitment.json", file=sys.stderr)
            return 2
        ok, why = verify_zk_linear(_load(model_path), doc)
        report(ok, "zk-linear: " + why)
    elif fmt == "riskrouter-zk-tree-proof|1":
        model_path = _arg(argv, "--model")
        if not model_path:
            print("a zero-knowledge proof is checked against the model's commitment: pass --model commitment.json", file=sys.stderr)
            return 2
        ok, why = verify_zk_tree(_load(model_path), doc)
        report(ok, "zk-tree: " + why)
    elif fmt == "riskrouter-zk-regime-batch|1":
        passed, total, failures = verify_regime_batch(doc, published)
        for f in failures:
            report(False, "zk-regime: " + f)
        rule = doc.get("rule") or {}
        report(passed == total and total > 0, "zk-regime: %d of %d sealed records have %s %s %s; no value is shown"
               % (passed, total, rule.get("field"), _WORD.get(rule.get("op"), rule.get("op")), rule.get("bound")))
    elif fmt == SCITT_LINK_BUNDLE_FORMAT:
        keyrings = {}
        for spec in _args(argv, "--log"):
            host, _, loc = spec.partition("=")
            keyrings[host] = load_keyring(loc)
        if not keyrings:
            print("a link is checked against each log's keys: pass --log <host>=<key file or dir> for every log", file=sys.stderr)
            return 2
        for ok, line in verify_scitt_link(doc, keyrings):
            report(ok, line)
    elif fmt == TPM_QUOTE_SET_FORMAT:
        ak_path = _arg(argv, "--ak")
        if not ak_path:
            print("TPM quotes are checked against the AK you pinned at enrollment: pass --ak ak.json (a P-256 JWK)", file=sys.stderr)
            return 2
        for ok, line in verify_tpm_quotes(doc.get("quotes") or [], _load(ak_path)):
            report(ok, line)
    elif fmt in ("riskrouter-escrow-file|1", "riskrouter-parametric-file|1"):
        check = verify_escrow_file if fmt == "riskrouter-escrow-file|1" else verify_parametric_file
        for ok, line in check(doc, published):
            report(ok, line)
    elif fmt == "riskrouter-succession-file|1":
        pred, succ = _arg(argv, "--predecessor"), _arg(argv, "--successor")
        if not pred or not succ:
            print("a succession is checked with both logs' keys: pass --predecessor <keys> --successor <keys>", file=sys.stderr)
            return 2
        for ok, line in verify_succession(doc, load_keyring(pred), load_keyring(succ)):
            report(ok, line)
    elif fmt == "riskrouter-eudi-check|1":
        ok, why = verify_sd_jwt_presentation(doc.get("presentation"), doc.get("issuer_keys") or [], doc.get("nonce"), doc.get("aud"), int(doc.get("at") or 0))
        report(ok, "eudi: the presentation verifies, key-bound; disclosed: %s" % ", ".join(why) if ok else "eudi: " + why)
        sl = doc.get("status_list")
        if ok and isinstance(sl, dict):
            issuer_payload = json.loads(_b64u_decode(str(doc.get("presentation")).split("~")[0].split(".")[1]))
            ref = (issuer_payload.get("status") or {}).get("status_list")
            good, status = verify_status_list(ref, sl.get("token"), sl.get("keys") or doc.get("issuer_keys") or [], int(doc.get("at") or 0), int(sl.get("max_age") or 86400))
            report(good and status == "valid", "eudi status: %s" % status if good else "eudi status: " + status)
    elif fmt == "riskrouter-ring-batch-check|1":
        for ok, line in verify_ring_batch(doc.get("record") or {}, doc.get("archive") or ""):
            report(ok, line)
    elif fmt == "riskrouter-telemetry-check|1":
        for ok, line in verify_telemetry_segment(doc.get("record") or {}, base64.b64decode(doc.get("segment_b64", ""))):
            report(ok, line)
    elif fmt == BLIND_OPENING_FORMAT:
        trusted = [_load(f) for f in _args(argv, "--witness-key")]
        for ok, line in verify_blind_opening(doc, published, trusted):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == CROP_PROOF_FORMAT:
        img = _arg(argv, "--image")
        for ok, line in verify_crop_proof(doc, published, open(img, "rb").read() if img else None):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == HISTORY_FORMAT:
        journal = _arg(argv, "--journal")
        links = history_links_from_journal(open(journal, "r", encoding="utf-8").read(), (doc.get("chain") or {}).get("chain_tag")) if journal else None
        vk = _arg(argv, "--vkey")
        wv = _args(argv, "--witness-vkey")
        for ok, line in verify_history_receipt(doc, published, links, _vkey(vk) if vk else None, [_vkey(v) for v in wv] if vk else None):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == RESTORE_DRILL_FORMAT:
        for ok, line in verify_drill_receipt(doc, published):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == WEIGHT_SPOT_FORMAT:
        for ok, line in verify_weight_spot_check(doc, published):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == MASS_LINEAGE_FORMAT:
        for ok, line in verify_mass_lineage(doc, published):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == GUARDRAIL_FORMAT:
        for ok, line in verify_guardrail_check(doc, published):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == QUERY_DOSSIER_FORMAT:
        for ok, line in verify_query_dossier(doc, published):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == TENANT_EXIT_FORMAT:
        ck = _arg(argv, "--continuation-key")
        for ok, line in verify_tenant_exit(doc, published, load_keyring(ck) if ck else None):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == OVERSIGHT_FORMAT:
        for ok, line in verify_oversight(doc, published, int(_arg(argv, "--min-seconds") or 0)):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == GATE_FORMAT:
        for ok, line in verify_gate(doc, published):
            report(ok, line)
    elif fmt == PQ_HEAD_FORMAT:
        pq_path = _arg(argv, "--pq-key")
        if not pq_path:
            print("a post-quantum cosignature is checked against the published key: pass --pq-key anchors/pq/log.json", file=sys.stderr)
            return 2
        b, c = _arg(argv, "--bundle"), _arg(argv, "--consistency")
        for ok, line in verify_pq_head(doc, _load(pq_path), published, _load(b) if b else None, _load(c) if c else None):
            report(ok, line)
    elif fmt == "riskrouter-zk-predicate|1":
        ok, why = verify_zk_predicate(doc)
        report(ok, "zk-predicate: " + why)
    elif fmt == "riskrouter-tool-call|1":
        chain_path = _arg(argv, "--delegations")
        if not chain_path:
            print("a tool call is checked against its delegations: pass --delegations delegations.json [--root AGENT_ID]", file=sys.stderr)
            return 2
        root = _arg(argv, "--root")
        ok, chain, why = verify_delegation_chain(doc, _load(chain_path), [root] if root else None)
        report(ok, "delegation: " + why)
    elif fmt == "riskrouter-zk-forest-proof|1":
        model_path = _arg(argv, "--model")
        if not model_path:
            print("a zero-knowledge proof is checked against the model's commitment: pass --model commitment.json", file=sys.stderr)
            return 2
        ok, why = verify_zk_forest(_load(model_path), doc)
        report(ok, "zk-forest: " + why)
    elif fmt == "riskrouter-evidence-consistency|v2":
        saved = _arg(argv, "--saved-head")
        if not saved:
            print("a consistency proof is checked against a head YOU saved: pass --saved-head", file=sys.stderr)
            return 2
        saved_doc = _load(saved)
        r = verify_consistency_doc(doc, saved_doc.get("head", saved_doc))
        report(r["intact"], "the head of %d leaves you saved is a prefix of the head of %d" % (r["first"], r["second"])
               if r["intact"] else r["reason"])
        if published is not None:
            s = verify_head_signature(doc["head"], doc.get("signature"), published)
            report(s["ok"], "we signed the current head" if s["ok"] else s["reason"])
    elif fmt == "riskrouter-evidence-cosignature|v2":
        wk = _arg(argv, "--witness-key")
        if not wk:
            print("a cosignature is checked against the witness's own published key: pass --witness-key", file=sys.stderr)
            return 2
        r = verify_cosignature(doc, _load(wk), published)
        report(r["ok"], "witnessed tree_size %s, root %s" % (r["tree_size"], r["root_hash"]) if r["ok"] else r["reason"])
    elif fmt == "riskrouter-head-timestamp|1":
        tl = _arg(argv, "--trusted-lists")
        trusted = None
        if tl:
            trusted = check_trusted_lists(tl)
            for ok, line in trusted["lines"]:
                report(ok, line)
        for ok, line in verify_head_timestamp(doc, published, trusted):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif fmt == "riskrouter-record-bundle|1":
        for ok, line in verify_record_bundle(doc, published):
            report(ok, line)
    elif fmt in ("riskrouter-disclosure-bundle|1", "riskrouter-evidence-chain|v1", "riskrouter-completeness-bundle|1",
                 "riskrouter-spot-check-bundle|1", "riskrouter-coseal|1", "riskrouter-blind-completeness|1", "riskrouter-usage-report|1"):
        check = {"riskrouter-disclosure-bundle|1": verify_disclosure,
                 "riskrouter-evidence-chain|v1": lambda d, p: verify_chain_statement(d, p)[0],
                 "riskrouter-completeness-bundle|1": check_completeness,
                 "riskrouter-spot-check-bundle|1": check_spot_check,
                 "riskrouter-blind-completeness|1": check_blind_completeness,
                 "riskrouter-usage-report|1": check_usage_report,
                 "riskrouter-coseal|1": verify_coseal}[fmt]
        for ok, line in check(doc, published):
            if ok is None:
                print("NOTE  " + line)
            else:
                report(ok, line)
    elif isinstance(doc, dict) and doc.get("attestation") and doc.get("signature"):
        if published is None:
            print("an attestation is checked against a published key: pass --key", file=sys.stderr)
            return 2
        r = verify_attestation_signature(doc, published)
        report(r["ok"], "we signed head %s over %s entries" % (doc["attestation"].get("head_hash"), doc["attestation"].get("entries"))
               if r["ok"] else r["reason"])
    else:
        print("not a file this verifier recognises", file=sys.stderr)
        return 2

    if published is not None and (fmt.startswith("riskrouter-ledger-export|") or fmt == "riskrouter-entry-proof|v1"):
        s = verify_attestation_signature(doc, published)
        report(s["ok"], "we signed the head it links to" if s["ok"] else s["reason"])
    expect = _arg(argv, "--expect-head")
    if expect and fmt.startswith("riskrouter-ledger-export|"):
        r = verify_export(doc)
        at = position_of_head(doc, expect) if r.get("intact") else None
        if at is None:
            report(False, "the head you recorded earlier is NOT in this chain: history changed, this is another ledger, "
                          "or the head is newer than this file")
        elif at == r["checked"]:
            report(True, "matches the head you recorded earlier: history is unchanged")
        else:
            report(True, "the head you recorded earlier was the head after entry %d: history up to it is unchanged, "
                         "%d added since" % (at, r["checked"] - at))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
