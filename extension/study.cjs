'use strict';
// Node 24. All inputs are local. This rebuilds the result from the original starts.
const { family, replay } = require('../replay.cjs');
const { find } = require('../core.js');
const { near } = require('./near.cjs');
const { far } = require('./far.cjs');

const norm = ([x, y]) => Math.max(Math.abs(x), Math.abs(y));
const check = (ok, why) => { if (!ok) throw Error(why); };
function bases(k) {
  const { parents, masks, decode } = family();
  const p = parents[0];
  const selected = masks.filter(m => (m & p) === m && decode(m).length === k);
  check((k === 3 && selected.length === 220) || (k === 10 && selected.length === 66),
        'Expected the Cai triples or ten-cell subsets');
  return selected.map(mask => ({ mask, black: decode(mask) }));
}

function certify({ mask, black }) {
  const t = find(black);
  check(t !== null, 'Base highway unproved');
  const { dx, dy } = replay(black, t, replay([], 9977).word);
  const { depth, shift, channels } = far(black, t, mask);
  check(depth === 60 && dx === shift[0] && dy === shift[1] && channels.length === 22,
        'Unexpected geometry for ' + mask);
  for (const c of channels) {
    check(c.q.every((x, i) => x * shift[i] > 0), 'Radius may not increase linearly');
    check(c.movesPerDepth === 104 * (1 + c.insertions.length), 'Bad onset law');
  }
  const cutoff = t + 104 * depth;
  return { mask, black, t, cutoff, shift, channels, rows: near(black, cutoff) };
}

function summarise(k) {
  const population = bases(k);
  let count = 0, radius = 0, maxBase = 0;
  const maxima = [], rays = [], modes = {}, special = [];
  function record(mask, q, onset) {
    const r = norm(q);
    if (!maxima[r] || maxima[r].onset < onset) maxima[r] = { mask, q, onset };
  }
  for (const base of population) {
    const { mask, black, t, shift, channels, rows } = certify(base);
    count += rows.length;
    maxBase = Math.max(maxBase, t);
    for (const [x, y, u] of rows) record(mask, [x, y], u);
    for (const c of channels) {
      const r = norm(c.q);
      modes[c.mode] = (modes[c.mode] || 0) + 1;
      if (c.movesPerDepth > 208) special.push({ mask, shift, ...c });
      rays.push({ mask, q: c.q, r, shift, start: c.anchorOnset, a: c.movesPerDepth / 2 });
      radius = Math.max(radius, r);
    }

    // The earliest box permitting an unvisited, initially white cell.
    // Count every initial black and every distinct possible first encounter.
    let used = 0;
    const occupied = new Map();
    for (const q of [...black, ...rows]) {
      const r = norm(q);
      occupied.set(r, (occupied.get(r) || 0) + 1);
    }
    for (let r = 0; ; r++) {
      used += occupied.get(r) || 0;
      const deep = channels.reduce((s, c) =>
        s + Math.max(0, 1 + Math.floor((r - norm(c.q)) / 2)), 0);
      if (used + deep < (2 * r + 1) ** 2) {
        if (!maxima[r] || maxima[r].onset < t) maxima[r] = { mask, q: null, onset: t };
        break;
      }
    }
  }
  const limit = Math.max(radius, maxima.length - 1);
  const finite = maxima.filter(Boolean).reduce((a, b) => a.onset > b.onset ? a : b);
  check(finite.onset > maxBase, 'No finite maximiser');
  const slopes = [...new Set(rays.map(h => h.a))].sort((x, y) => x - y);
  const a = slopes[slopes.length - 1];
  const lines = slopes.map(s => [0, 1].map(e => {
    let best;
    for (const h of rays) if (h.a === s) {
      const b = h.start - s * (h.r + ((e - h.r) & 1));
      if (!best || b > best.b) best = { a: s, b, mask: h.mask, q: h.q, shift: h.shift };
    }
    return best;
  }));
  const tail = lines[lines.length - 1];
  const C = Math.max(...maxima.map((w, r) => w ? w.onset - a * r : -Infinity).filter(Number.isFinite),
                     ...rays.map(h => h.start - a * h.r));

  // Beyond a computed threshold the largest slope dominates every other line.
  let threshold = limit;
  for (const e of [0, 1]) {
    threshold = Math.max(threshold, Math.ceil((finite.onset - tail[e].b) / a));
    for (const l of lines) if (l[e].a < a)
      threshold = Math.max(threshold, Math.ceil((l[e].b - tail[e].b) / (a - l[e].a)));
  }
  const records = [];
  let best = -1, lastDifferent = -1;
  for (let r = 0; r <= threshold; r++) {
    let next = Math.max(best, maxima[r]?.onset ?? -1);
    if (r >= limit) {
      for (const l of lines) next = Math.max(next, l[r & 1].a * r + l[r & 1].b);
    } else {
      for (const h of rays) if (r >= h.r)
        next = Math.max(next, h.start + 2 * h.a * Math.floor((r - h.r) / 2));
    }
    check(next >= 0, 'Empty box');
    if (next > best) records.push([r, next]);
    if (next !== a * r + tail[r & 1].b) lastDifferent = r;
    best = next;
  }
  check(lastDifferent < threshold, 'Threshold failure');
  return { size: k + 1, bases: population.length, firstEncounters: count,
    modes, maxBase, finite, linesValidFrom: limit, lines, special,
    sharpBound: { a, C }, tailFrom: lastDifferent + 1,
    tailIntercepts: tail.map(h => h.b), earlierRecords: records.filter(([r]) => r <= lastDifferent) };
}

if (require.main === module) console.log(JSON.stringify([summarise(3), summarise(10)], null, 2));
module.exports = { bases, certify, summarise };
