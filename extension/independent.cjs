'use strict';
// Run from the extension folder with Node 24. See README.md.
// The project modules supply proposed answers only. This audit checks them
// independently from time zero and against separate all-depth geometry.
const { find } = require('../core.js');
const { near } = require('./near.cjs');
const { far } = require('./far.cjs');
const twelve = require('../twelve.json');
const results = require('./results.json');
const check = (v, k = 'Assertion failed') => {
  if (!v) throw Error(k);
};
const example = process.argv[2] === '--example';
check(process.argv.length === (example ? 3 : 2), 'Usage: node independent.cjs [--example]');
check(twelve.starts[0].by === 'Peiyuan Cai' && twelve.starts[0].black.length === 12);
const coords = [...new Set(twelve.starts.flatMap((s) => s.black.map(String)))]
  .map((s) => s.split(',').map(Number))
  .sort((u, v) => u[0] - v[0] || u[1] - v[1]);
let bases = [];
for (let m = 1; m < 4096; m++) {
  const black = twelve.starts[0].black.filter((_, i) => (m >> i) & 1);
  if (![3, 10].includes(black.length)) continue;
  bases.push({
    black,
    mask: black.reduce((m, p) => m + 2 ** coords.findIndex((r) => String(r) === String(p)), 0),
  });
}

check(bases.length === 286 && new Set(bases.map((b) => b.mask)).size === 286);
if (example) bases = bases.filter((b) => b.mask === 318772675);
const cases = new Map();
for (const { mask, black } of bases) {
  const t = find(black);
  check(t !== null);
  const f = far(black, t, mask),
    rows = near(black, t + 6240);
  check(f.depth === 60);
  cases.set(mask, { t, f, rows });
}

function directReplays() {
  // Trial simulation with Cartesian velocity and direct per-cell ray comparison.
  const W = 2048,
    L = 1024,
    o = L * W + L;
  const key = ([x, y]) => o + y * W + x;
  const radius = ([x, y]) => Math.max(Math.abs(x), Math.abs(y));
  const grid = new Uint8Array(W * W),
    odd = new Uint8Array(W * W);
  const history = new Int32Array(600000),
    tail = new Uint8Array(104);
  let standard = null,
    trials = 0,
    moves = 0,
    largest = 0;
  function trial(black, q, a, expectRead = -1, out = null) {
    const obstacle = q ? key(q) : -1;
    let x = 0,
      y = 0,
      u = 0,
      v = 1,
      x0,
      y0,
      u0,
      v0,
      prev,
      r = 0,
      first = -1;
    for (const p of black) {
      grid[key(p)] = 1;
      r = Math.max(r, radius(p));
    }
    if (q) {
      check(!grid[obstacle]);
      grid[obstacle] = 1;
      r = Math.max(r, radius(q));
    }
    check(Number.isInteger(a) && a >= 0 && a + 104 < history.length);
    for (let i = 0; i < a + 104; i++) {
      if (i === a) {
        x0 = x;
        y0 = y;
        u0 = u;
        v0 = v;
      }
      if (Math.abs(x) > r) r = Math.abs(x);
      if (Math.abs(y) > r) r = Math.abs(y);
      if (r > L - 6) throw Error('Range exceeded');
      const p = o + x + y * W;
      if (p === obstacle && first < 0) first = i;
      history[i] = p;
      const c = grid[p];
      if (i === a - 1) prev = c;
      if (i >= a) {
        tail[i - a] = c;
        odd[p] ^= 1;
      }
      grid[p] = 1 - c;
      const z = v;
      v = c ? u : -u;
      u = c ? -z : z;
      x += u;
      y += v;
    }
    check(a === 0 || prev !== tail[103], 'Onset too late');
    if (first !== expectRead) throw Error('Contact mismatch ' + [black, q, a, expectRead, first]);
    const dx = x - x0,
      dy = y - y0;
    check(u === u0 && v === v0 && Math.abs(dx) === 2 && Math.abs(dy) === 2, 'Drift');
    if (out) check(dx === out[0] && dy === out[1], 'Outgoing shift mismatch');
    let wd = tail.join('');
    if (standard === null) standard = wd + wd;
    check(standard.includes(wd), 'Wrong word');
    const d = dx + W * dy;
    for (let i = a; i < a + 104; i++) {
      let j = history[i],
        col = (j & (W - 1)) - L;
      while (Math.abs(col) <= r) {
        // Monotone y ensures no wrapped array access.
        if ((grid[j] ^ odd[j]) !== grid[j + d]) throw Error('Unstable block');
        j += d;
        col += dx;
        const row = (j >> 11) - L;
        if (Math.abs(row) > r) break;
      }
    }
    for (let i = a; i < a + 104; i++) odd[history[i]] = 0;
    for (let i = 0; i < a + 104; i++) grid[history[i]] = 0;
    for (const p of black) grid[key(p)] = 0;
    if (q) grid[obstacle] = 0;
    trials++;
    moves += a + 104;
    largest = Math.max(largest, r);
  }
  trial([], null, 9977, -1, [-2, -2]);
  check(standard.indexOf(standard.slice(0, 104), 1) === 104);

  let bnum = 0,
    counts = {};
  for (const { mask, black } of bases) {
    const {
      t,
      f: { shift, channels },
      rows,
    } = cases.get(mask);
    trial(black, null, t, -1, shift);
    counts[black.length + 1] = (counts[black.length + 1] || 0) + rows.length;
    for (const [x, y, a, first] of rows) trial(black, [x, y], a, first);
    for (const c of channels) {
      for (const n of c.mode === 'ordinary' ? [0, 7] : [0, 7, 331]) {
        const q = c.q.map((z, i) => z + n * shift[i]);
        trial(
          black,
          q,
          c.anchorOnset + n * c.movesPerDepth,
          t + 6240 + c.phase + n * 104,
          c.outgoingShift,
        );
      }
    }
    bnum++;
  }
  console.log({ bnum, trials, moves, largest, counts });
}

function geometry() {
  // Use x+y and x-y coordinates. Every displacement changes one by four
  // and fixes the other. The low coordinate is always within (-4096,4096).

  const W = 8192;
  const pk = ([x, y]) => (x + y) * W + (x - y),
    u = (p) => Math.round(p / W),
    v = (p) => p - W * u(p);
  const flip = (b, p) => {
    if (b.has(p)) b.delete(p);
    else b.add(p);
  };
  function walk(black, end, keep = []) {
    const b = new Set(black.map(pk)),
      history = new Int32Array(end),
      poses = new Int32Array(end + 1),
      snap = new Map();
    let p = 0,
      h = 0;
    const step = [W - 1, W + 1, 1 - W, -1 - W];
    for (let t = 0; t < end; t++) {
      if (keep.includes(t)) snap.set(t, new Set(b));
      poses[t] = h;
      check(Math.abs(v(p)) < 4000 && Math.abs(u(p)) < 4000, 'Geometry range');
      history[t] = p;
      h = (h + (b.has(p) ? -1 : 1) + 4) % 4;
      flip(b, p);
      p += step[h];
    }
    poses[end] = h;
    return { history, poses, snap, b, p };
  }
  function line(d) {
    const a = u(d),
      z = v(d);
    check(Math.abs(a) + Math.abs(z) === 4 && (a === 0 || z === 0), 'Invalid shift');
    const sign = Math.sign(a + z),
      axis = a === 0 ? v : u,
      fixed = a === 0 ? u : v;
    const project = (p) => sign * axis(p);
    const group = (p) => fixed(p) * 4 + (axis(p) & 3);
    function make(cells) {
      const mins = new Map();
      for (const p of cells) {
        const k = group(p);
        if (!mins.has(k) || project(p) < project(mins.get(k))) mins.set(k, p);
      }
      const has = (p) => {
        const q = mins.get(group(p));
        return q !== undefined && project(q) <= project(p);
      };
      function disjoint(q, step) {
        // Compare a ray from q with each fibre of the difference support.
        if (step === d) return !mins.has(group(q));
        if (step === -d) return !has(q);
        check(Math.abs(fixed(step)) === 4 && axis(step) === 0);
        for (const p of mins.values()) {
          const k = (fixed(p) - fixed(q)) / fixed(step);
          if (
            Number.isInteger(k) &&
            k >= 0 &&
            project(p) <= project(q) &&
            ((axis(q) - axis(p)) & 3) === 0
          )
            return false;
        }
        return true;
      }
      return { has, disjoint, mins };
    }
    return { make, group, project };
  }
  const stats = { prefix: 0, channels: 0, insertions: 0, special: 0 };
  function audit({ mask, black }) {
    const {
        t,
        f: { channels, shift },
        rows,
      } = cases.get(mask),
      T = t + 6240,
      d = pk(shift);
    const { history, snap, b, p } = walk(black, T + 104, [T]);
    check(p - history[T] === d);
    const prefix = new Set(history.slice(0, T));
    const past = new Set(black.map(pk)),
      F = new Set(history.slice(T));
    let i = 0;
    for (let a = 0; a < T; a++) {
      const z = history[a];
      if (!past.has(z)) {
        const [x, y, _, contact] = rows[i++];
        check(pk([x, y]) === z && a === contact);
      }
      past.add(z);
    }
    check(i === rows.length);
    stats.prefix += i;
    const heads = new Map(channels.map((c) => [pk(c.q), c.phase]));
    check(heads.size === 22);
    const late = line(d).make(heads.keys());
    check(late.mins.size === 22);
    for (const z of past) check(!late.has(z));
    for (const [z, phase] of heads) check(history.indexOf(z) === T + phase);
    for (const z of F) {
      let z1 = z;
      while (!heads.has(z1)) {
        check(prefix.has(z1), 'Unclassified footprint');
        z1 += d;
      }
    }
    const diff = new Set(snap.get(T));
    for (const z of b) flip(diff, z - d);
    const d0 = line(-d).make(diff);
    for (const c of channels) {
      const { q, anchorOnset: a, insertions: plan, outgoingShift: final } = c;
      check(a > T && c.movesPerDepth === 104 * (plan.length + 1));
      const anchor = walk(
        [...black, q],
        a + 104,
        plan.map((s) => s.time),
      );
      let start = T,
        s = -d,
        arc = diff,
        rays = d0;
      for (let j = 0; j < plan.length; j++) {
        const { time: w, shift: step } = plan[j];
        check(pk(step) === s && w >= start + (j ? 104 : 0) && w + 104 <= a);
        check(
          anchor.history[w + 104] - anchor.history[w] === s &&
            anchor.poses[w + 104] === anchor.poses[w],
        );
        for (let k = start; k < w + 104; k++) check(!rays.has(anchor.history[k]));
        const C = anchor.snap.get(w);
        const next = new Set(C);
        for (const z of C) flip(next, z - s);
        for (const z of arc) flip(next, z - s);
        for (let k = w; k < w + 104; k++) flip(next, anchor.history[k] - s);
        // Literal comparison with the depth-one trajectory at the inserted block boundary.
        const depth1 = walk([...black, q.map((x, k) => x + shift[k])], w + 104 * (j + 2));
        const offset = (j % 2) * d;
        check(
          depth1.p - offset === anchor.history[w] &&
            depth1.poses[w + 104 * (j + 2)] === anchor.poses[w],
        );
        for (const z of C) flip(depth1.b, z + offset);
        check(depth1.b.size === next.size);
        for (const z of next) check(depth1.b.has(z + offset));
        start = w;
        s = -s;
        arc = next;
        rays = line(s).make(arc);
        stats.insertions++;
      }
      for (let i = start; i < a; i++) check(!rays.has(anchor.history[i]), 'Partial obstruction');
      for (let i = a; i < a + 104; i++)
        check(rays.disjoint(anchor.history[i], pk(final)), 'Future obstruction');
      stats.channels++;
      if (plan.length === 2) stats.special++;
    }
  }

  for (const b of bases) audit(b);
  console.log(stats);
  check(
    stats.channels === 22 * bases.length &&
      stats.special === 1 &&
      stats.insertions === (example ? 2 : 16),
  );
}

function envelope() {
  // On either parity, at least one term of each ray is available by R=1600.
  // The affine comparison there and the ordered slopes settle every larger R.

  check(results.length === 2 && results[0].size === 4 && results[1].size === 11);
  for (const r of results) {
    const len = r.size,
      A = r.sharpBound.a;
    const best = new Int32Array(1601),
      peaks = new Map(),
      counts = {};
    let mbase = 0,
      nfinite = 0,
      finiteMax = 0,
      nray = 0,
      reach = 0,
      cmax = 0,
      smax = 0,
      nb = 0;
    function update(x, y, a) {
      const k = Math.max(Math.abs(x), Math.abs(y));
      if (k >= best.length) return;
      best[k] = Math.max(best[k], a);
      cmax = Math.max(cmax, a - A * k);
    }
    for (const { mask, black } of bases.filter((b) => b.black.length === len - 1)) {
      const {
        t,
        f: { shift, channels },
        rows,
      } = cases.get(mask);
      nb++;
      mbase = Math.max(mbase, t);
      nfinite += rows.length;
      nray += channels.length;
      for (const [x, y, a] of rows) {
        update(x, y, a);
        finiteMax = Math.max(finiteMax, a);
        reach = Math.max(reach, Math.abs(x), Math.abs(y));
      }
      for (const c of channels) {
        const s = c.movesPerDepth / 2;
        smax = Math.max(smax, s);
        counts[c.mode] = (counts[c.mode] || 0) + 1;
        let [x, y] = c.q,
          a = c.anchorOnset;
        let d = Math.max(Math.abs(x), Math.abs(y));
        reach = Math.max(reach, d);
        check(x * shift[0] > 0 && y * shift[1] > 0);
        for (let n = 0; n <= 800; n++) {
          update(x, y, a);
          x += shift[0];
          y += shift[1];
          a += c.movesPerDepth;
        }
        for (let k = 0; k < 2; k++) {
          const z = s + '-' + ((d + k) % 2);
          peaks.set(z, Math.max(peaks.get(z) || 0, c.anchorOnset - s * (d + k)));
        }
      }
    }
    check(reach <= 1600 && best[0] > mbase, 'Never-read check');
    const { mask, q: [x, y], onset } = r.finite;
    check(finiteMax === onset && onset - A * Math.max(Math.abs(x), Math.abs(y)) === cmax);
    check(cases.get(mask).rows.some(([i, j, t]) => i === x && j === y && t === onset));
    check(
      nb === r.bases &&
        mbase === r.maxBase &&
        nfinite === r.firstEncounters &&
        reach === r.linesValidFrom,
    );
    for (const e of [0, 1]) check(peaks.get(A + '-' + e) === r.tailIntercepts[e]);
    check(smax === A && cmax === r.sharpBound.C && peaks.size === r.lines.length * 2);
    for (const k of Object.keys(counts)) check(counts[k] === r.modes[k]);
    for (const line of r.lines)
      for (let e = 0; e < 2; e++) {
        const { a, b, mask, q, shift } = line[e];
        const f = cases.get(mask).f;
        const c = f.channels.find((c) => String(c.q) === String(q));
        const radius = Math.max(Math.abs(q[0]), Math.abs(q[1]));
        check(String(shift) === String(f.shift) && c.movesPerDepth === 2 * a);
        check(c.anchorOnset - a * (radius + ((radius + e) % 2)) === b);
        check(peaks.get(a + '-' + e) === b);
        check(a <= A && a * 1600 + b <= A * 1600 + r.tailIntercepts[e]);
        check(finiteMax <= A * 1600 + r.tailIntercepts[e]);
      }
    let lastWrong = -1,
      records = [];
    for (let i = 0; i < best.length; i++) {
      if (i && best[i] <= best[i - 1]) best[i] = best[i - 1];
      else if (i < r.tailFrom) records.push([i, best[i]]);
      if (best[i] !== i * A + r.tailIntercepts[i % 2]) lastWrong = i;
    }
    check(
      lastWrong === r.tailFrom - 1 && JSON.stringify(records) === JSON.stringify(r.earlierRecords),
    );
    console.log({
      len,
      nb,
      mbase,
      nfinite,
      nray,
      reach,
      cmax,
      smax,
      counts,
      records,
      lastWrong,
      peaks: [...peaks],
    });
  }
}

directReplays();
geometry();
if (!example) envelope();
console.log(example ? 'PASS: mask 318772675 only' : 'PASS: both families');
