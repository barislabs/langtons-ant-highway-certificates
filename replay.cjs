'use strict';
// Independent verifier. No search code, external packages or network access.
const fs = require('node:fs');
const crypto = require('node:crypto');
const path = require('node:path');
const SOURCE = '0a24ab473a7d0ac6aa78d21a5f1f2072230cce0e80fcbf2e1dfdaa3375e290df';
const read = name => fs.readFileSync(path.join(__dirname, name), 'utf8');

function check(ok, message) {
  if (!ok) throw new Error(message);
}

function family() {
  const raw = read('twelve.json');
  check(crypto.createHash('sha256').update(raw).digest('hex') === SOURCE,
        'Expected the pinned twelve.json, with LF endings');
  const rows = JSON.parse(raw).starts.map(s => s.black);
  const xy = Array.from(new Set(rows.flat().map(String)), k => k.split(',').map(Number))
    .sort(([a, b], [c, d]) => a - c || b - d);
  check(xy.length === 31, 'Unexpected alphabet');
  const bit = new Map(xy.map((p, i) => [String(p), 1 << i]));
  const encode = board => board.reduce((m, p) => {
    const b = bit.get(String(p));
    check(b && !(b & m), 'Unexpected or duplicate point');
    return m | b;
  }, 0);
  const parents = rows.map(encode);
  const domain = new Set();
  for (const p of parents) {
    // All proper submasks, including the empty board. Bit 31 is never set.
    for (let m = (p - 1) & p; ; m = (m - 1) & p) {
      domain.add(m);
      if (m === 0) break;
    }
  }
  const masks = [...domain].sort((a, b) => a - b);
  const decode = m => xy.filter((_, i) => m & (1 << i));
  return { xy, parents, masks, encode, decode };
}

// Verify the proposed FIRST periodic turn by exhausting the finite interaction
// window. See Window.md. Boundary checks reject instead of wrapping the board.
const W = 512, grid = new Uint8Array(W * W);
function index(x, y) {
  x += W / 2;
  y += W / 2;
  if (x < 0 || x >= W || y < 0 || y >= W) throw new Error('Outside replay grid');
  return x + W * y;
}
function replay(black, t, standard) {
  check(Number.isSafeInteger(t) && t >= 0 && t <= 500000, 'Invalid onset');
  grid.fill(0);
  let x = 0, y = 0, u = 0, v = 1, low = 0, high = 0;
  for (const [a, b] of black) {
    check(Number.isInteger(a) && Number.isInteger(b), 'Non-integral coordinate');
    grid[index(a, b)] = 1;
    low = Math.min(low, a);
    high = Math.max(high, a);
  }
  function step() {
    const i = index(x, y), colour = grid[i];
    grid[i] ^= 1;
    const nextU = colour ? -v : v;
    v = colour ? u : -u;
    u = nextU;
    x += u;
    y += v;
    return colour;
  }
  let prev;
  for (let i = 0; i < t; i++) {
    low = Math.min(low, x);
    high = Math.max(high, x);
    prev = step();
  }

  const x0 = x, y0 = y, u0 = u, v0 = v;
  let left = x, right = x;
  const w = [];
  for (let i = 0; i < 104; i++) {
    left = Math.min(left, x);
    right = Math.max(right, x);
    w.push(step());
  }
  const dx = x - x0, dy = y - y0;
  check(u === u0 && v === v0 && Math.abs(dx) === 2 && Math.abs(dy) === 2, 'Wrong drift');
  check(t === 0 || prev !== w[103], 'Not the first periodic turn');
  const word = w.join('');
  if (standard !== undefined) check((standard + standard).includes(word), 'Wrong word');

  // By this last block the translated read set is beyond both the entire
  // preperiod and block zero. Only the recent, repeated blocks can affect it.
  const reach = dx > 0 ? Math.max(high, right) - left : right - Math.min(low, left);
  const last = Math.floor(reach / 2) + 1;
  for (let k = 1; k <= last; k++) {
    for (const bit of w) if (step() !== bit) throw new Error('Period interrupted');
  }
  return { word, dx, dy, last, moves: t + 104 * (last + 1) };
}

module.exports = { family, replay };
