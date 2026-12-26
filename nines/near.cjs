'use strict';
// Finite placements, with no hash-based acceptance. See ../extension/Near.md and ../Window.md.
const core = require('../core.js');
const P = 104, CAP = 500000;
const word = '10110000110110000110000110100001011110000100100001111010000100001111010000101100111100110000110010110110';
const bits = Uint8Array.from(word + word, Number);
const lookup = new Int16Array(1 << 20).fill(-1);
for (let j = 0; j < P; j++) {
  const tag = parseInt((word + word).slice(j, j + 20), 2);
  if (lookup[tag] !== -1) throw Error('Repeated phase');
  lookup[tag] = j;
}

function phaseAt(log, t) {
  let code = 0;
  for (let i = 0; i < 20; i++) code = (code << 1) + log[t + i];
  const phase = lookup[code];
  if (phase < 0) return -1;
  for (let i = 20; i < P; i++) if (log[t + i] !== bits[phase + i]) return -1;
  return phase;
}

class Boundary extends Error {}

function workspace(width) {
  const mid = width / 2, mask = width - 1, size = width * width;
  const start = mid * (width + 1), moves = [width, 1, -width, -1];
  const base = new Uint8Array(size), seen = new Uint8Array(size);
  const grid = new Uint8Array(size), log = new Uint8Array(CAP);
  function valid(p) {
    // Column 0 is a sentinel on both left and right moves. Never accept a wrap.
    if (p < 0 || p >= size || (p & mask) === 0) throw new Boundary();
  }

  function trial(pos, h, contact, low, high, limit) {
    grid.set(base);
    grid[pos] = 1;
    let anchor = -1, phase = -1, finish = -1;
    for (let t = contact; t + P <= limit; t += P) {
      const point = pos, heading = h;
      let left = pos & mask, right = left;
      for (let i = t; i < t + P; i++) {
        valid(pos);
        const col = pos & mask;
        if (col < left) left = col;
        if (col > right) right = col;
        const c = grid[pos];
        log[i] = c;
        grid[pos] = 1 - c;
        h = (h + 1 + 2 * c) & 3;
        pos += moves[h];
      }
      valid(pos);
      low = Math.min(low, left);
      high = Math.max(high, right);
      const dx = (pos & mask) - (point & mask);
      const dy = (pos - point - dx) / width;
      const ph = h === heading && Math.abs(dx) === 2 && Math.abs(dy) === 2
        ? phaseAt(log, t) : -1;
      if (ph < 0) {
        anchor = -1;
      } else if (anchor < 0 || ph !== phase) {
        phase = ph;
        anchor = t;
        const reach = dx > 0 ? high - left : right - low;
        finish = t + (Math.floor(reach / 2) + 1) * P;
      } else if (t === finish) {
        let first = anchor;
        while (first > 0 && log[first - 1] === log[first + P - 1]) first--;
        return first;
      }
    }
    return null;
  }

  function run(black, cutoff, omit, limit, emit) {
    base.fill(0);
    seen.fill(0);
    let low = mid, high = mid, pos = start, h = 0;
    for (const [x, y] of black) {
      if (!Number.isInteger(x) || !Number.isInteger(y) || Math.abs(x) >= mid || Math.abs(y) >= mid)
        throw new Boundary();
      const p = start + y * width + x;
      if (base[p]) throw Error('Repeated seed');
      base[p] = 1;
      low = Math.min(low, x + mid);
      high = Math.max(high, x + mid);
    }
    for (let t = 0; t < cutoff; t++) {
      valid(pos);
      const col = pos & mask, c = base[pos];
      low = Math.min(low, col);
      high = Math.max(high, col);
      if (!seen[pos] && !c) {
        const x = col - mid, y = (pos - col) / width - mid;
        if (!omit.has(`${x},${y}`)) {
          emit(x, y, trial(pos, h, t, low, high, limit), t);
        }
      }
      seen[pos] = 1;
      log[t] = c;
      base[pos] = 1 - c;
      h = (h + 1 + 2 * c) & 3;
      pos += moves[h];
    }
  }
  return run;
}

const small = workspace(512), large = workspace(1024);
function sparse(black, cutoff, omit, limit) {
  const rows = [];
  const board = new Set(black.map(String)), seen = new Set();
  const moves = [[0, 1], [1, 0], [0, -1], [-1, 0]];
  let x = 0, y = 0, heading = 0;
  for (let t = 0; t < cutoff; t++) {
    const key = `${x},${y}`;
    const c = board.delete(key);
    if (!c) {
      board.add(key);
      if (!seen.has(key) && !omit.has(key)) {
        rows.push([x, y, core.find([...black, [x, y]], limit), t]);
      }
    }
    seen.add(key);
    heading = (heading + (c ? 3 : 1)) & 3;
    x += moves[heading][0];
    y += moves[heading][1];
  }
  return rows;
}

function near(black, cutoff, omit, limit) {
  if (!Number.isInteger(cutoff) || cutoff < 0 || cutoff > limit ||
      !Number.isInteger(limit) || limit > CAP) throw Error('Bad cutoff or move budget');
  function collect(run) {
    const rows = [];
    run(black, cutoff, omit, limit, (x, y, t, at) => rows.push([x, y, t, at]));
    return rows;
  }
  try { return collect(small); }
  catch (err) {
    if (!(err instanceof Boundary)) throw err;
  }
  try { return collect(large); }
  catch (err) {
    if (!(err instanceof Boundary)) throw err;
  }
  return sparse(black, cutoff, omit, limit);
}
module.exports = { near };
