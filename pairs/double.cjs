'use strict';
// A second independent, unbounded distance on each forward-going first channel.
// The two individual scatter certificates come from extension/far.cjs.
const { far, olderPlan } = require('../extension/far.cjs');
const { returns: joint } = require('./results.json');
const { check } = require('./source.cjs');

const W = 2 ** 21, dx = k => Math.floor((k + W / 2) / W), dy = k => k - W * dx(k);
const key = ([x,y]) => W * x + y;
const moves = [1,W,-1,-W];
function flip(B,p) { if (!B.delete(p)) B.add(p); }
function trace(black, t) {
  check(Number.isSafeInteger(t) && t >= 0 && t <= 510000, 'Trace length');
  const B = new Set(black.map(key));
  let p = 0, h = 0;
  for (let i = 0; i < t; i++) {
    h = (h + (B.has(p) ? 3 : 1)) % 4;
    flip(B,p);
    p += moves[h];
  }
  return { B,p,h };
}

// Union of backward rays from the original mismatch D. In signed x,y coordinates
// the step is (-2,-2), so we need only the largest x per diagonal and parity.
function archive(black, T, d) {
  let { B,p,h } = trace(black,T);
  const a = p, D = new Set(B), sx = dx(d)/2, sy = dy(d)/2;
  let front = -Infinity;
  for (let i = 0; i < 104; i++) {
    front = Math.max(front,sx * dx(p));
    h = (h + (B.has(p) ? 3 : 1)) % 4;
    flip(B,p);
    p += moves[h];
  }
  check(p - a === d && Math.abs(sx) === 1 && Math.abs(sy) === 1, 'Wrong shift');
  for (const q of B) flip(D,q-d);
  const bounds = new Map();
  function group(x,y) { return 2 * (x-y) + (x & 1); }
  for (const q of D) {
    const x = sx*dx(q), y = sy*dy(q), g = group(x,y);
    bounds.set(g, Math.max(x,bounds.get(g) ?? -Infinity));
  }

  function hits(p) {
    const x = sx*dx(p), y = sy*dy(p);
    return x <= (bounds.get(group(x,y)) ?? -Infinity);
  }

  // Does any p+k*e (k>=0) hit a backward ray? Signed coordinates use
  // increments (u,v) with each entry ±2. Off parallel lines solve for k.
  function crosses(p,e) {
    const u = sx*dx(e), v = sy*dy(e), x = sx*dx(p), y = sy*dy(p);
    check(Math.abs(u) === 2 && Math.abs(v) === 2, 'Outgoing shift');
    if (u === v) return u > 0 ? hits(p) : bounds.has(group(x,y));
    for (const [g,max] of bounds) {
      if ((g & 1) !== (x & 1)) continue;
      const k = (Math.floor(g/2) - x + y)/(u-v);
      if (Number.isInteger(k) && k >= 0 && x + k*u <= max) return true;
    }
    return false;
  }

  // The already certified second scattering is valid with n extra incoming
  // blocks if D stays clear of the complete second anchor suffix.
  function clears(state,V,c) {
    const { q, anchorOnset: end, outgoingShift } = c;
    check(dx(key(q))*sx > front, 'The second addition might pre-empt the first');
    const B = new Set(state.B);
    let {p,h} = state;
    check(!B.has(key(q)) && end > V && end <= 500000, 'Bad second anchor');
    B.add(key(q));
    for (let i = V; i < end + 104; i++) {
      if (i < end ? hits(p) : crosses(p,key(outgoingShift))) return false;
      h = (h + (B.has(p) ? 3 : 1)) % 4;
      flip(B,p);
      p += moves[h];
    }
    return true;
  }
  return clears;
}

function doubles(base, data, emit = () => {}) {
  const { mask, black } = base;
  const { T, shift, channels } = data;
  const d = key(shift), clears = archive(black,T,d);
  const forward = channels.filter(c => key(c.outgoingShift) === d);
  check(forward.length === 9, 'Forward count');
  const matrix = Array(9).fill(0), returns = [];
  let best = null, bestTriple = null;
  for (const f of forward) {
    check(f.mode === 'ordinary', 'First return needs a separate argument');
    const first = [...black,f.q], V = f.anchorOnset + 6240;
    const later = far(first, f.anchorOnset, mask + '/' + f.phase);
    check(key(later.shift) === d && later.depth === 60, 'Second cut');
    const state = trace(first,V);
    for (const c of later.channels) {
      const example = { mask, shift, p: f.q, q: c.q, T, V,
        first: T + f.phase, second: V + c.phase, onset: c.anchorOnset,
        slope: c.movesPerDepth, insertions: c.insertions };
      const expected = joint.find(r => r.mask === mask && key(r.p) === key(f.q) &&
        key(r.q) === key(c.q));
      const clear = clears(state,V,c);
      check(clear === !expected, 'Unexpected return classification');
      const nPlan = clear ? [] :
        olderPlan(black,example,expected.nInsertions.map(j=>j.time));
      check(nPlan !== null, 'Missing older plan');
      example.nSlope = 104 * (1 + nPlan.length);
      example.nInsertions = nPlan;
      if (nPlan.length) {
        // Consume m before n on return, and n before m on the way out.
        // The relative ray offsets must never change sign. See Pairs.md.
        check(c.insertions.length > 0 && c.insertions[0].time === nPlan[0].time,
          'Return blocks must agree');
        if (c.insertions.length === 2) {
          check(nPlan.length === 2 && nPlan[1].time <= c.insertions[1].time,
            'Second insertions out of order');
        }
        returns.push(example);
      }
      emit(example);
      matrix[3*nPlan.length + c.insertions.length]++;
      if (!best || best.onset < example.onset) best = example;
      if (c.movesPerDepth === 312 && (!bestTriple || bestTriple.onset < example.onset))
        bestTriple = example;
    }
  }
  return { mask, matrix, returns, best, bestTriple };
}

module.exports = { doubles };
