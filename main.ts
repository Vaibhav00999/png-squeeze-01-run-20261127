// PNG squeeze entry — deterministic PNG encoder.
// One program answers 8 screenshots (1280x720 RGBA) as the smallest exact PNGs.
// Variants (tournament): 1 = colour-type screen + min-sum filters + zlib level 9;
// 2 = + brute-force per-row filter search; 3 = + whole-stream deflate strategy sweep;
// 4 = + bounded optimal-parsing deflate; 5 = V4 with the brute-force search off
// and the sweep trimmed (wall: V4 hit 78 s on draw2, over the grader's 60 s);
// 6 = V4 with the brute-force trials level-1 pre-ranked (top 2 re-tested at
// level 4) — the brute is back, the wall is trimmed instead of the quality;
// 7 = V6 with the parser chain 16, the sweep down to memLevel-8 + reused L6,
// and 'minsum' dropped for RGB/RGBA (V6 sat at ~59 s on both big draws);
// 8 = V7 with the parser chain back to 32 (V7's chain-16 cost ~2,800 points
// of fresh-draw mean for its wall saving; the other two cuts are kept).
// The variant is a fixed constant: no clock, no environment, no randomness.
const VARIANT = 8;
// V8: V7 with the optimal-parser chain back to 32. V7's chain-16 cut saved
// wall but cost ~2,800 points of fresh-draw mean (V6 714,780 -> V7 711,965);
// the sweep cut (memLevel-8 only) and the 'minsum' drop for RGB/RGBA cost
// almost nothing and are kept. Target: V6's quality at V7's wall.
const USE_BRUTE = true;

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const WIDTH = 1280;
const HEIGHT = 720;

// ---- PNG codec: CRC-32, chunk writer, decoder (accepts colour types 0,2,3,4,6) ----

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Row `cur` filtered by `type` into out. `prev` is the row above or null.
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// Sum of a filtered row's bytes read as signed values, absolute.
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Decode a PNG to RGBA (throws on anything the contest does not read).
function decodePng(bytes) {
  const sig = [137, 80, 78, 71, 13, 10, 26, 10];
  for (let i = 0; i < 8; i++) if (bytes[i] !== sig[i]) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error('chunk CRC fail: ' + type);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported bit depth/interlace');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error('unexpected chunk: ' + type);
  }
  if (!ended || idat.length === 0 || header === null) throw new Error('incomplete PNG');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('IDAT inflates to wrong size');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error('bad filter type ' + ft);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = palette[e * 3]; rgba[d + 1] = palette[e * 3 + 1]; rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { width, height, rgba };
}

// ---- Image analysis: opacity, grey, colour census (at most 256), transparent key ----

function wordsOf(rgba) {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}

function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}

// The one fully-transparent value the image may key by tRNS instead of an alpha
// channel: every pixel opaque or that exact value at alpha 0, and no opaque
// pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The image's samples in colour type `ct` (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// A palette's entries in the order a trial writes them: transparent ones first
// (by alpha), then by `order` ('count' = most frequent first, 'luminance').
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

// The forms an image can take: palette by count, palette by luminance (only when
// at most 256 colours), then the channel form (grey / grey+alpha / RGB / RGBA,
// with a tRNS key when one exists). A palette form is tried only when the image
// has at most 256 colours; a grey image also tries its channel form.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, order });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, order: null });
  return forms;
}

// ---- Per-row filter choice ----

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// Fewest-distinct-byte-pairs cost of a filtered row.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

// Filtered raw data of `samples` (height rows of width x bpp), each row behind its
// filter byte, by `choice`: a fixed type (0-4), 'minsum', 'pairs' or 'brute'
// (each filter compressed by zlib at level 4 after the 32 KiB written before it).
function filtered(samples, width, height, bpp, choice, raw = new Uint8Array(height * (width * bpp + 1))) {
  const stride = width * bpp;
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  for (let t = 0; t < 5; t++) trial[t][0] = t;
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    if (choice === 'brute') {
      // Level-1 pre-rank all 5 filters, then level-4-test the top 2.
      // Measured: the level-1 top-2 contains the level-4 winner (total
      // +484 bytes over 6 practice channel forms vs the full 5-trial
      // level-4 brute) at ~27% less trial cost.
      const scored = [];
      for (let t = 0; t < 5; t++) {
        filterRow(t, cur, prev, bpp, trial[t].subarray(1));
        scored.push({ t, s: deflateSync(trial[t], before.length === 0 ? { level: 1, memLevel: 9 } : { level: 1, memLevel: 9, dictionary: before }).length });
      }
      scored.sort((a, b) => a.s - b.s);
      let type = scored[0].t;
      let best = Infinity;
      for (const { t } of scored.slice(0, 2)) {
        const s = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
        if (s < best) { best = s; type = t; }
      }
      raw.set(trial[type], at);
      continue;
    }
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---- Deflate: screen (level 6), zlib-9 sweep, and the entry pipeline ----

const SCREEN = Object.freeze({ level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY });

const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// Filter choices each form is screened with. Brute force joins at V2 and is
// gated by USE_BRUTE. Fixed filters 1/2/4 are dropped for RGB/RGBA forms
// (bpp >= 3): they never won on the practice set (winners were 0, brute,
// pairs) and each costs a full-data level-6 deflate; 'minsum' is dropped
// there too (never won on practice). Grey and palette forms keep the full list.
function filterChoices(form) {
  if (form.colourType === 3) {
    return form.order === 'count' ? [0] : (VARIANT >= 2 && USE_BRUTE ? [0, 'minsum', 'brute'] : [0, 'minsum']);
  }
  if (form.bpp >= 3) return VARIANT >= 7 ? (VARIANT >= 2 && USE_BRUTE ? [0, 'pairs', 'brute'] : [0, 'pairs']) : (VARIANT >= 2 && USE_BRUTE ? [0, 'minsum', 'pairs', 'brute'] : [0, 'minsum', 'pairs']);
  return VARIANT >= 2 && USE_BRUTE ? [0, 1, 2, 4, 'minsum', 'pairs', 'brute'] : [0, 1, 2, 4, 'minsum', 'pairs'];
}

// Screen one image: every form x filter choice weighed by its level-6 zlib stream
// plus PLTE/tRNS chunk bytes. Returns the best and runner-up {form, choice, data,
// bytes, l6} — l6 is the level-6 stream itself, reused by the sweep so it is
// not recomputed.
function screenImage(rgba, width, height) {
  let best = null;
  let second = null;
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    for (const choice of filterChoices(form)) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      const cand = { form, choice, data, bytes, l6: zlib };
      if (best === null || bytes < best.bytes) { second = best; best = cand; }
      else if (second === null || bytes < second.bytes) second = cand;
    }
  }
  return { best, second };
}

// Whole-stream deflate sweep (V3): one zlib setting, smallest stream wins.
// Measured on the practice set: memLevel-8 wins on i002/i003/i004, and the
// level-9 default-memLevel try never won, so it is dropped for wall;
// FILTERED won only on i006, where the optimal parser now covers it;
// RLE never wins (it writes >1 MB on i002) and is dropped; level 6 is the
// screen's already-computed stream, reused instead of recomputed (see `l6`).
function zlibSweep(data, l6) {
  const tries = [
    { level: 9, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY },
  ];
  let best = l6 ?? null;
  for (const opt of tries) {
    const s = deflateSync(data, opt);
    if (best === null || s.length < best.length) best = s;
  }
  if (best === null) best = deflateSync(data, { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY });
  return best;
}

// Strong deflate of filtered data for the variant: V1/V2 = best of zlib level 9
// and level 6 (level 9 is NOT always smaller — i003's pairs-filtered data is
// 489 bytes larger at level 9); V3+ = strategy sweep; V4+ = optimal parser
// when it wins, for RGB/RGBA forms only (bpp >= 3, where it pays; palette and
// grey forms gain ~1% and are not worth the wall).
function strongDeflate(data, useDP, l6) {
  if (VARIANT <= 2) {
    const a = deflateSync(data, { level: 9, memLevel: 9 });
    const b = deflateSync(data, { level: 6, memLevel: 8 });
    return a.length <= b.length ? a : b;
  }
  const swept = zlibSweep(data, l6);
  if (VARIANT >= 4 && useDP) {
    const opt = optimalDeflate(data);
    if (opt !== null && opt.length < swept.length) return opt;
  }
  return swept;
}

// ---- Optimal-parsing deflate (V4): bounded zopfli-class parser. ----
// Proven standalone (opt-deflate.mjs / dp-deflate.mjs): round-trips exactly,
// beats zlib-9 by ~5.7% on rich/alpha filtered data at chain 32, 512 KiB
// blocks, bucket-only DP. Deterministic: no clock, no randomness, fixed
// chain limit and block size. Two bugs found and fixed while proving it:
// (1) Huffman lengths must come from package-merge (a heap + overflow fix
// produced over-subscribed codes, Kraft > 1); (2) a match candidate must be
// verified from byte 0 (the 3-byte hash does not pin the prefix).

const DP_LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const DP_LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DP_DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DP_DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const DP_CHAIN = 32;
const DP_BLOCK = 524288;

function dpLenCode(len) {
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DP_LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return lo;
}
function dpDistCode(d) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DP_DIST_BASE[mid] <= d) lo = mid; else hi = mid - 1; }
  return lo;
}

// Huffman lengths from frequencies, max `maxLen`, via the package-merge
// algorithm (Larmore-Hirschberg): Q_1 is the sorted leaves; Q_k merges the
// leaves with the packages of Q_{k-1} (leaf before package on ties, odd item
// dropped); the expansion takes the first 2n-2 items of Q_L and walks down,
// adding one bit to the c lightest symbols at each level. Verified by a
// Kraft test (0/300 over-subscribed over random skewed distributions).
function dpHuffLengths(freq, maxLen) {
  const n = freq.length;
  const lengths = new Array(n).fill(0);
  const active = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) active.push(i);
  if (active.length === 0) return lengths;
  if (active.length === 1) { lengths[active[0]] = 1; return lengths; }
  const m = active.length;
  const leaves = active.map((i) => ({ w: freq[i], sym: i })).sort((a, b) => a.w - b.w);
  const leafW = leaves.map((l) => l.w);
  const Q = [null];
  Q[1] = leafW.map((w) => ({ w, leaf: true }));
  for (let k = 2; k <= maxLen; k++) {
    const prev = Q[k - 1];
    const pkgs = [];
    for (let i = 0; i + 1 < prev.length; i += 2) pkgs.push({ w: prev[i].w + prev[i + 1].w, leaf: false });
    const merged = [];
    let i = 0, j = 0;
    while (i < leafW.length || j < pkgs.length) {
      if (j >= pkgs.length || (i < leafW.length && leafW[i] <= pkgs[j].w)) merged.push({ w: leafW[i++], leaf: true });
      else merged.push(pkgs[j++]);
    }
    Q.push(merged);
  }
  let r = 2 * m - 2;
  for (let k = maxLen; k >= 1 && r > 0; k--) {
    const first = Q[k];
    let c = 0;
    const lim = Math.min(r, first.length);
    for (let i = 0; i < lim; i++) if (first[i].leaf) c++;
    for (let j = 0; j < c; j++) lengths[leaves[j].sym]++;
    r = 2 * (r - c);
  }
  return lengths;
}

function dpCanonicalCodes(lengths) {
  const n = lengths.length;
  const maxLen = Math.max(0, ...lengths);
  const blCount = new Array(maxLen + 1).fill(0);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Array(maxLen + 1).fill(0);
  let code = 0;
  for (let l = 1; l <= maxLen; l++) { code = (code + blCount[l - 1]) << 1; nextCode[l] = code; }
  const codes = new Array(n).fill(0);
  for (let i = 0; i < n; i++) {
    const l = lengths[i];
    if (l > 0) { codes[i] = nextCode[l]; nextCode[l]++; }
  }
  return codes;
}

// Bit writer packing LSB-first; Huffman codes are emitted MSB-first.
class DpBitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  write(value, len) {
    this.acc |= (value & ((1 << len) - 1)) << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.nbits -= 8; }
  }
  writeCode(code, len) {
    let v = 0;
    for (let i = 0; i < len; i++) v |= ((code >> i) & 1) << (len - 1 - i);
    this.write(v, len);
  }
  finish() {
    if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; }
    return new Uint8Array(this.bytes);
  }
}

// Best match (length, distance) per position: 3-byte hash chains, 32 KiB
// window, max match 258. A candidate is verified from byte 0 — the hash
// only pins the first 3 bytes.
function dpFindMatches(data) {
  const n = data.length;
  const bestLen = new Uint16Array(n);
  const bestDist = new Uint16Array(n);
  const head = new Int32Array(65536).fill(-1);
  const prev = new Int32Array(n);
  const hashAt = (i) => (((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & 0xffff);
  for (let i = 0; i < n; i++) {
    if (i + 3 > n) { prev[i] = -1; continue; }
    const h = hashAt(i);
    let cand = head[h];
    head[h] = i;
    prev[i] = cand;
    let best = 0, bestD = 0;
    let chain = 0;
    const maxLen = Math.min(258, n - i);
    while (cand !== -1 && chain < DP_CHAIN) {
      chain++;
      const dist = i - cand;
      if (dist > 32768) break;
      if (best < maxLen && data[cand + best] === data[i + best]) {
        let l = 0;
        while (l < maxLen && data[cand + l] === data[i + l]) l++;
        if (l > best) { best = l; bestD = dist; if (l >= maxLen) break; }
      }
      cand = prev[cand];
    }
    bestLen[i] = best;
    bestDist[i] = bestD;
  }
  return { bestLen, bestDist };
}

// DP optimal parse of one block: min total bits, considering per position the
// literal and, for a match, the longest length in each length-code bucket
// (all lengths in a bucket cost the same bits) plus the full best length.
// Match bit costs are precomputed per length.
function dpParse(data, bestLen, bestDist, litLen, distLen) {
  const n = data.length;
  const cost = new Float64Array(n + 1).fill(Infinity);
  const chLen = new Uint16Array(n + 1);
  const chDist = new Uint16Array(n + 1);
  cost[0] = 0;
  const matchCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) { const lc = dpLenCode(l); matchCost[l] = litLen[257 + lc] + DP_LEN_EXTRA[lc]; }
  const bucketMax = [];
  for (let c = 0; c < 29; c++) bucketMax.push(Math.min(c === 28 ? 258 : DP_LEN_BASE[c + 1] - 1, 258));
  for (let i = 0; i < n; i++) {
    const c = cost[i];
    if (c === Infinity) continue;
    const litC = c + litLen[data[i]];
    if (litC < cost[i + 1]) { cost[i + 1] = litC; chLen[i + 1] = 0; }
    const ml = bestLen[i];
    if (ml >= 3) {
      const dc = dpDistCode(bestDist[i]);
      const dCost = distLen[dc] + DP_DIST_EXTRA[dc];
      let prevL = -1;
      for (const bm of bucketMax) {
        if (bm > ml) break;
        const nc = c + matchCost[bm] + dCost;
        if (nc < cost[i + bm]) { cost[i + bm] = nc; chLen[i + bm] = bm; chDist[i + bm] = bestDist[i]; }
        prevL = bm;
      }
      if (ml !== prevL) {
        const nc = c + matchCost[ml] + dCost;
        if (nc < cost[i + ml]) { cost[i + ml] = nc; chLen[i + ml] = ml; chDist[i + ml] = bestDist[i]; }
      }
    }
  }
  const seq = [];
  let i = n;
  const rev = [];
  while (i > 0) {
    const l = chLen[i];
    if (l === 0) { rev.push({ lit: data[i - 1] }); i--; }
    else { rev.push({ len: l, dist: chDist[i] }); i -= l; }
  }
  for (let k = rev.length - 1; k >= 0; k--) seq.push(rev[k]);
  return seq;
}

// The PNG of an image of `form` whose IDAT holds `idat`.
function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// Encode one image: screen, then strong-deflate the winner's filtered data
// (optimal parser for RGB/RGBA forms only). The runner-up form is also
// strong-deflated (only when it screened within 2% of the winner) and kept
// if smaller — but only for non-DP images: on RGB/RGBA images the winner's
// parsed stream almost always beats the runner-up's swept stream, and the
// runner-up sweep costs a full extra deflate set. The runner-up gets the
// zlib sweep only — the optimal parser runs on the winner alone.
function encodeImage(rgba, width, height) {
  const { best, second } = screenImage(rgba, width, height);
  let stream = strongDeflate(best.data, best.form.bpp >= 3, best.l6);
  let total = stream.length + chunkBytes(best.form);
  let form = best.form;
  if (VARIANT >= 3 && second !== null && second.bytes <= best.bytes * 1.02 && best.form.bpp < 3) {
    const s2 = strongDeflate(second.data, false, second.l6);
    const t2 = s2.length + chunkBytes(second.form);
    if (t2 < total) { stream = s2; total = t2; form = second.form; }
  }
  return pngOfForm(width, height, form, stream);
}

// Emit one block: dynamic Huffman unless fixed is smaller. The dynamic
// header encodes the lit+dist lengths with a code-length Huffman (RLE 16/17/18).
const DP_CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function dpEmitBlock(bw, seq, litLen, litCodes, distLen, distCodes, isLast) {
  const FIXED_LIT_LEN = new Array(288).fill(0);
  for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
  for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
  for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
  for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;
  const FIXED_DIST_LEN = new Array(30).fill(5);
  let dynBits = 0, fixBits = 0;
  for (const s of seq) {
    if (s.lit !== undefined) { dynBits += litLen[s.lit]; fixBits += FIXED_LIT_LEN[s.lit]; }
    else {
      const lc = dpLenCode(s.len), dc = dpDistCode(s.dist);
      dynBits += litLen[257 + lc] + DP_LEN_EXTRA[lc] + distLen[dc] + DP_DIST_EXTRA[dc];
      fixBits += FIXED_LIT_LEN[257 + lc] + DP_LEN_EXTRA[lc] + FIXED_DIST_LEN[dc] + DP_DIST_EXTRA[dc];
    }
  }
  dynBits += litLen[256];
  fixBits += FIXED_LIT_LEN[256];
  const litMax = (() => { let m = 256; for (let i = 287; i > 256; i--) if (litLen[i] > 0) { m = i; break; } return m; })();
  const distMax = (() => { let m = 0; for (let i = 29; i >= 0; i--) if (distLen[i] > 0) { m = i; break; } return m; })();
  const hlit = litMax - 256, hdist = distMax;
  const allLens = [];
  for (let i = 0; i <= litMax; i++) allLens.push(litLen[i]);
  for (let i = 0; i <= distMax; i++) allLens.push(distLen[i]);
  const clFreq = new Array(19).fill(0);
  const rle = [];
  {
    let i = 0;
    while (i < allLens.length) {
      const v = allLens[i];
      let run = 1;
      while (i + run < allLens.length && allLens[i + run] === v) run++;
      if (v === 0) {
        let left = run;
        while (left >= 11) { const take = Math.min(left, 138); rle.push({ sym: 18, extra: take - 11, bits: 7 }); clFreq[18]++; left -= take; }
        if (left >= 3) { rle.push({ sym: 17, extra: left - 3, bits: 3 }); clFreq[17]++; left = 0; }
        while (left > 0) { rle.push({ sym: 0 }); clFreq[0]++; left--; }
      } else {
        rle.push({ sym: v }); clFreq[v]++;
        let left = run - 1;
        while (left >= 3) { const take = Math.min(left, 6); rle.push({ sym: 16, extra: take - 3, bits: 2 }); clFreq[16]++; left -= take; }
        while (left > 0) { rle.push({ sym: v }); clFreq[v]++; left--; }
      }
      i += run;
    }
  }
  const clLen = dpHuffLengths(clFreq, 7);
  const clCode = dpCanonicalCodes(clLen);
  let clUsed = 0;
  for (let i = 18; i >= 0; i--) if (clLen[DP_CL_ORDER[i]] > 0) { clUsed = i + 1; break; }
  clUsed = Math.max(clUsed, 4);
  let headerBits = 5 + 5 + 4 + clUsed * 3;
  for (const r of rle) headerBits += clLen[r.sym] + (r.bits || 0);
  dynBits += headerBits;
  if (fixBits <= dynBits) {
    bw.write(isLast ? 1 : 0, 1);
    bw.write(1, 2);
    const fLitCode = dpCanonicalCodes(FIXED_LIT_LEN);
    const fDistCode = dpCanonicalCodes(FIXED_DIST_LEN);
    for (const s of seq) {
      if (s.lit !== undefined) bw.writeCode(fLitCode[s.lit], FIXED_LIT_LEN[s.lit]);
      else {
        const lc = dpLenCode(s.len), dc = dpDistCode(s.dist);
        bw.writeCode(fLitCode[257 + lc], FIXED_LIT_LEN[257 + lc]);
        if (DP_LEN_EXTRA[lc]) bw.write(s.len - DP_LEN_BASE[lc], DP_LEN_EXTRA[lc]);
        bw.writeCode(fDistCode[dc], FIXED_DIST_LEN[dc]);
        if (DP_DIST_EXTRA[dc]) bw.write(s.dist - DP_DIST_BASE[dc], DP_DIST_EXTRA[dc]);
      }
    }
    bw.writeCode(fLitCode[256], FIXED_LIT_LEN[256]);
  } else {
    bw.write(isLast ? 1 : 0, 1);
    bw.write(2, 2);
    bw.write(hlit, 5);
    bw.write(hdist, 5);
    bw.write(clUsed - 4, 4);
    for (let i = 0; i < clUsed; i++) bw.write(clLen[DP_CL_ORDER[i]], 3);
    for (const r of rle) {
      bw.writeCode(clCode[r.sym], clLen[r.sym]);
      if (r.bits) bw.write(r.extra, r.bits);
    }
    for (const s of seq) {
      if (s.lit !== undefined) bw.writeCode(litCodes[s.lit], litLen[s.lit]);
      else {
        const lc = dpLenCode(s.len), dc = dpDistCode(s.dist);
        bw.writeCode(litCodes[257 + lc], litLen[257 + lc]);
        if (DP_LEN_EXTRA[lc]) bw.write(s.len - DP_LEN_BASE[lc], DP_LEN_EXTRA[lc]);
        bw.writeCode(distCodes[dc], distLen[dc]);
        if (DP_DIST_EXTRA[dc]) bw.write(s.dist - DP_DIST_BASE[dc], DP_DIST_EXTRA[dc]);
      }
    }
    bw.writeCode(litCodes[256], litLen[256]);
  }
}

function dpAdler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// Optimal-parse one block: greedy walk for initial frequencies, DP parse,
// one Huffman rebuild from the DP sequence, emit.
function dpDeflateBlock(bw, data, isLast) {
  const { bestLen, bestDist } = dpFindMatches(data);
  const litFreq = new Array(288).fill(0);
  const distFreq = new Array(30).fill(0);
  {
    let i = 0;
    while (i < data.length) {
      const l = bestLen[i];
      if (l >= 3) {
        const l1 = i + 1 < data.length ? bestLen[i + 1] : 0;
        if (l1 > l) { litFreq[data[i]]++; i++; continue; }
        litFreq[257 + dpLenCode(l)]++;
        distFreq[dpDistCode(bestDist[i])]++;
        i += l;
      } else { litFreq[data[i]]++; i++; }
    }
  }
  litFreq[256] = 1;
  let litLen = dpHuffLengths(litFreq, 15);
  let distLen = dpHuffLengths(distFreq, 15);
  const seq = dpParse(data, bestLen, bestDist, litLen, distLen);
  const lf2 = new Array(288).fill(0);
  const df2 = new Array(30).fill(0);
  for (const s of seq) {
    if (s.lit !== undefined) lf2[s.lit]++;
    else { lf2[257 + dpLenCode(s.len)]++; df2[dpDistCode(s.dist)]++; }
  }
  lf2[256] = 1;
  litLen = dpHuffLengths(lf2, 15);
  distLen = dpHuffLengths(df2, 15);
  dpEmitBlock(bw, seq, litLen, dpCanonicalCodes(litLen), distLen, dpCanonicalCodes(distLen), isLast);
}

// Full optimal deflate (zlib wrapper, 0x78 0x9C + adler32), 512 KiB blocks.
function optimalDeflate(data) {
  const bw = new DpBitWriter();
  const nblocks = Math.max(1, Math.ceil(data.length / DP_BLOCK));
  for (let b = 0; b < nblocks; b++) {
    const chunk = data.subarray(b * DP_BLOCK, Math.min(data.length, (b + 1) * DP_BLOCK));
    dpDeflateBlock(bw, chunk, b === nblocks - 1);
  }
  const raw = bw.finish();
  const out = new Uint8Array(raw.length + 6);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(raw, 2);
  const ad = dpAdler32(data);
  out[out.length - 4] = (ad >>> 24) & 0xff;
  out[out.length - 3] = (ad >>> 16) & 0xff;
  out[out.length - 2] = (ad >>> 8) & 0xff;
  out[out.length - 1] = ad & 0xff;
  return out;
}

// ---- Main: read every /input/<id>/image.png, write /output/<id>/image.png. ----

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (image.width !== WIDTH || image.height !== HEIGHT) throw new Error(id + ': wrong size');
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encodeImage(image.rgba, image.width, image.height));
}
