#!/usr/bin/env node
// SPDX-License-Identifier: Apache-2.0
// Copyright 2026 Anil Jangra
/**
 * crop-proof: check that tiles of a cropped image are tiles of an image sealed in the log (docs/crop-provenance.md).
 *
 * A riskrouter-crop-proof|1 holds the bundle of an ai.content-tiles record (pack ai-act: the image's size, its tile
 * grid and the RFC 6962 root over its tiles, riskrouter-tiles|1), where the crop sits in that image, and for each whole
 * tile of the image inside the crop its index and inclusion proof. With the crop's PNG (given, or embedded as
 * crop_png_b64) this checks, without the original:
 *
 *   - the bundle against the log's keys (the record is in the log as written, at the log's time);
 *   - for every tile listed: it lies inside the crop at that offset, its pixels (8-bit RGBA, row by row) hash to a
 *     leaf, and the leaf is at its index in the sealed tree.
 *
 * It shows those tiles of the crop are pixel for pixel tiles of the image sealed. It does not show anything about
 * the rest of the crop, and a resized, recompressed, recoloured or rotated image is not recognised at all.
 * This file reads PNGs itself (8-bit, not interlaced), apart from recorders/js/tiles.mjs, so it runs on its own.
 *
 *   node tools/crop-proof.mjs check <proof.json> --key <log keys> [--image <crop.png>]
 */
import fs from 'node:fs';
import zlib from 'node:zlib';
import crypto from 'node:crypto';

export const CROP_PROOF_FORMAT = 'riskrouter-crop-proof|1';
const KIND = 'ai.content-tiles';
const HEX64 = /^[0-9a-f]{64}$/;
const sha = (...parts) => { const h = crypto.createHash('sha256'); for (const p of parts) h.update(p); return h.digest(); };
const whole = (n, min = 0) => Number.isSafeInteger(n) && n >= min;

/** 8-bit, non-interlaced PNG to RGBA. */
function readPng(bytes) {
  const b = Buffer.from(bytes);
  if (b.readUInt32BE(0) !== 0x89504e47 || b.readUInt32BE(4) !== 0x0d0a1a0a) throw new Error('not a PNG');
  let w = 0, h = 0, depth = 0, color = -1, lace = 0, plte = null, trns = null; const data = [];
  for (let i = 8; i + 12 <= b.length; ) {
    const n = b.readUInt32BE(i), t = b.toString('latin1', i + 4, i + 8), d = b.subarray(i + 8, i + 8 + n);
    if (t === 'IHDR') { w = d.readUInt32BE(0); h = d.readUInt32BE(4); depth = d[8]; color = d[9]; lace = d[12]; }
    if (t === 'PLTE') plte = d;
    if (t === 'tRNS') trns = d;
    if (t === 'IDAT') data.push(d);
    if (t === 'IEND') break;
    i += n + 12;
  }
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[color];
  if (depth !== 8 || lace !== 0 || !ch) throw new Error('only 8-bit, non-interlaced PNGs are read');
  const z = zlib.inflateSync(Buffer.concat(data)), row = w * ch;
  if (z.length !== h * (row + 1)) throw new Error('the PNG image data is not the size its header says');
  const p = Buffer.alloc(h * row);
  for (let y = 0; y < h; y++) {
    const ft = z[y * (row + 1)];
    for (let x = 0; x < row; x++) {
      const raw = z[y * (row + 1) + 1 + x];
      const L = x >= ch ? p[y * row + x - ch] : 0, U = y ? p[(y - 1) * row + x] : 0, C = x >= ch && y ? p[(y - 1) * row + x - ch] : 0;
      let pred = 0;
      if (ft === 1) pred = L; else if (ft === 2) pred = U; else if (ft === 3) pred = (L + U) >> 1;
      else if (ft === 4) { const q = L + U - C; const a = Math.abs(q - L), bb = Math.abs(q - U), c = Math.abs(q - C); pred = a <= bb && a <= c ? L : bb <= c ? U : C; }
      else if (ft !== 0) throw new Error('an unknown PNG filter');
      p[y * row + x] = (raw + pred) & 255;
    }
  }
  const out = Buffer.alloc(w * h * 4);
  for (let i = 0; i < w * h; i++) {
    const v = [...p.subarray(i * ch, i * ch + ch)];
    let r, g, bl, a = 255;
    if (color === 0) { r = g = bl = v[0]; if (trns && trns.length >= 2 && trns.readUInt16BE(0) === v[0]) a = 0; }
    else if (color === 2) { [r, g, bl] = v; if (trns && trns.length >= 6 && trns.readUInt16BE(0) === r && trns.readUInt16BE(2) === g && trns.readUInt16BE(4) === bl) a = 0; }
    else if (color === 3) { if (!plte || v[0] * 3 + 2 >= plte.length) throw new Error('a palette index past the palette'); [r, g, bl] = plte.subarray(v[0] * 3, v[0] * 3 + 3); if (trns && v[0] < trns.length) a = trns[v[0]]; }
    else if (color === 4) { r = g = bl = v[0]; a = v[1]; }
    else [r, g, bl, a] = v;
    out[i * 4] = r; out[i * 4 + 1] = g; out[i * 4 + 2] = bl; out[i * 4 + 3] = a;
  }
  return { width: w, height: h, rgba: out };
}

function tileHash(img, x, y, t) {
  const h = crypto.createHash('sha256');
  for (let r = 0; r < t; r++) { const s = ((y + r) * img.width + x) * 4; h.update(img.rgba.subarray(s, s + t * 4)); }
  return h.digest();
}

/** RFC 9162 §2.1.3.2 inclusion check, over Buffers. */
function included(index, size, leafHash, proof, root) {
  if (!whole(index) || !whole(size, 1) || index >= size || !Array.isArray(proof) || !proof.every((p) => HEX64.test(p))) return false;
  let fn = index, sn = size - 1, r = leafHash;
  for (const p of proof.map((x) => Buffer.from(x, 'hex'))) {
    if (sn === 0) return false;
    if (fn % 2 === 1 || fn === sn) { r = sha(Buffer.from([1]), p, r); if (fn % 2 === 0) while (fn % 2 === 0 && fn !== 0) { fn >>= 1; sn >>= 1; } }
    else r = sha(Buffer.from([1]), r, p);
    fn >>= 1; sn >>= 1;
  }
  return sn === 0 && r.toString('hex') === root;
}

/** What is wrong with a tiles record, or null. */
function recordProblem(r) {
  if (r?.kind !== KIND) return `not an ${KIND} record`;
  for (const f of ['image_width', 'image_height', 'tile_cols', 'tile_rows']) if (!whole(r[f], 1)) return `${f} is not a whole number of at least 1`;
  if (!whole(r.tile_size, 8)) return 'tile_size is not a whole number of at least 8';
  if (r.tile_cols !== Math.floor(r.image_width / r.tile_size) || r.tile_rows !== Math.floor(r.image_height / r.tile_size)) return 'the grid does not fit the image';
  if (!HEX64.test(r.tiles_root || '')) return 'tiles_root is not SHA-256 hex';
  return null;
}

/**
 * Check a crop proof. checkBundle(bundle, ring): the record bundle against the log (conformance.mjs checkArtefact).
 * image: the crop's PNG bytes, or null to use crop_png_b64. Returns [{ ok } | { failed } | { skipped }].
 */
export async function checkCropProof(doc, { ring, checkBundle, image = null }) {
  if (doc?.format !== CROP_PROOF_FORMAT) return [{ failed: `not a ${CROP_PROOF_FORMAT} file` }];
  const lines = [...await checkBundle(doc.bundle, ring)];
  if (lines.some((l) => l.failed)) return lines;
  const r = doc.bundle.record;
  const problem = recordProblem(r);
  if (problem) return [...lines, { failed: `crop: ${problem}` }];
  const bytes = image ?? (typeof doc.crop_png_b64 === 'string' ? Buffer.from(doc.crop_png_b64, 'base64') : null);
  if (!bytes) return [...lines, { skipped: 'crop: the cropped image itself (--image): without it no tile is checked' }];
  let crop;
  try { crop = readPng(bytes); } catch (e) { return [...lines, { failed: `crop: ${e.message}` }]; }
  const c = doc.crop || {};
  if (c.file_digest && sha(Buffer.from(bytes)).toString('hex') !== c.file_digest) lines.push({ skipped: 'crop: the image given is not the file the proof was made from (its bytes differ); its pixels are checked all the same' });
  const t = r.tile_size, size = r.tile_cols * r.tile_rows;
  if (!whole(c.offset_x) || !whole(c.offset_y) || c.offset_x + crop.width > r.image_width || c.offset_y + crop.height > r.image_height) return [...lines, { failed: 'crop: the crop does not fit inside the sealed image at that offset' }];
  const list = Array.isArray(doc.tiles) ? doc.tiles : [];
  if (!list.length) return [...lines, { failed: 'crop: the proof lists no tile' }];
  const seen = new Set();
  for (const { index, proof } of list) {
    if (!whole(index) || index >= size || seen.has(index)) return [...lines, { failed: `crop: tile ${index} is outside the grid, or listed twice` }];
    seen.add(index);
    const x = (index % r.tile_cols) * t - c.offset_x, y = Math.floor(index / r.tile_cols) * t - c.offset_y;
    if (x < 0 || y < 0 || x + t > crop.width || y + t > crop.height) return [...lines, { failed: `crop: tile ${index} does not lie inside the crop at that offset` }];
    const leafHash = sha(Buffer.from([0]), tileHash(crop, x, y, t));
    if (!included(index, size, leafHash, proof, r.tiles_root)) return [...lines, { failed: `crop: tile ${index} of the crop is not the tile sealed there: the pixels differ` }];
  }
  const share = Math.round((list.length * t * t * 100) / (crop.width * crop.height));
  lines.push({ ok: `crop: ${list.length} tile${list.length === 1 ? '' : 's'} of the ${crop.width} by ${crop.height} crop (${share}% of it) are, pixel for pixel, tiles of the ${r.image_width} by ${r.image_height} image sealed as ${r.record_id}, from (${c.offset_x}, ${c.offset_y})` });
  lines.push({ skipped: 'the rest of the crop (its edges, cut through tiles): not covered by the proof' });
  lines.push({ skipped: 'a resized, recompressed, recoloured or rotated image: not recognised; only a lossless crop is' });
  return lines;
}

if (process.argv[1] && process.argv[1].endsWith('crop-proof.mjs')) (async () => {
  const [cmd, ...rest] = process.argv.slice(2);
  const opt = (n) => { const i = rest.indexOf(n); return i >= 0 ? rest[i + 1] : null; };
  const file = rest.find((a, i) => !a.startsWith('--') && (i === 0 || !rest[i - 1].startsWith('--')));
  if (cmd !== 'check' || !file || !opt('--key')) { console.error('usage: node tools/crop-proof.mjs check <proof.json> --key <log keys> [--image <crop.png>]'); process.exit(2); }
  try {
    const { checkArtefact } = await import('./conformance.mjs');
    const { loadKeyring } = await import('./keyring.mjs');
    const lines = await checkCropProof(JSON.parse(fs.readFileSync(file, 'utf8')), { ring: loadKeyring(opt('--key')), checkBundle: checkArtefact, image: opt('--image') ? fs.readFileSync(opt('--image')) : null });
    for (const l of lines) console.log(l.ok ? `OK    ${l.ok}` : l.failed ? `FAIL  ${l.failed}` : `SKIP  ${l.skipped}`);
    process.exit(lines.some((l) => l.failed) ? 1 : 0);
  } catch (e) { console.error(`FAIL  ${e.message}`); process.exit(1); }
})();
