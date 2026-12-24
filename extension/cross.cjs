'use strict';
// Optional second calculation for the finite cases. It starts from time zero
// for each q and checks the infinite footprint directly, without a window bound.
const { bases } = require('./study.cjs');
const { near } = require('./near.cjs');
const { find } = require('../core.js');
const { replay } = require('../replay.cjs');
const word = replay([], 9977).word.repeat(2);
const cells = new Int32Array(1024 * 1024);
const parity = new Uint8Array(cells.length);
const fx = new Int32Array(104), fy = new Int32Array(104);
let serial = 0;
function address(x, y) {
  if (Math.abs(x) > 511 || Math.abs(y) > 511) throw Error('Grid exhausted');
  return (x + 512) * 1024 + y + 512;
}
function direct(b, qx, qy, t, expected) {
  if (++serial >= 2 ** 31) throw Error('Counter overflow');
  for (const p of b) cells[address(...p)] = serial;
  cells[address(qx, qy)] = serial;
  let x = 0, y = 0, u = 0, v = 1, last = 0, read = -1;
  let lo = Math.min(qx, -11), hi = Math.max(qx, 11);
  for (const [a] of b) { lo = Math.min(lo, a); hi = Math.max(hi, a); }
  for (let i = 0; i < t; i++) {
    if (x === qx && y === qy && read < 0) read = i;
    lo = Math.min(lo, x);
    hi = Math.max(hi, x);
    const j = address(x, y);
    last = cells[j] === serial ? 1 : 0;
    cells[j] = last ? 0 : serial;
    const tmp = u;
    u = last ? -v : v;
    v = last ? tmp : -tmp;
    x += u;
    y += v;
  }
  const u0 = u, v0 = v;
  let block = '';
  for (let i = 0; i < 104; i++) {
    if (x === qx && y === qy && read < 0) read = t + i;
    fx[i] = x;
    fy[i] = y;
    lo = Math.min(lo, x);
    hi = Math.max(hi, x);
    const j = address(x, y);
    const c = cells[j] === serial;
    block += c ? '1' : '0';
    cells[j] = c ? 0 : serial;
    parity[j] ^= 1;
    const tmp = u;
    u = c ? -v : v;
    v = c ? tmp : -tmp;
    x += u;
    y += v;
  }
  const dx = x - fx[0], dy = y - fy[0];
  if (u !== u0 || v !== v0 || Math.abs(dx) !== 2 || Math.abs(dy) !== 2 ||
      !word.includes(block) || (t && last === Number(block[103]))) throw Error('Block mismatch');
  if (expected < t + 104 && read !== expected) throw Error('First read mismatch');
  for (let i = 0; i < 104; i++) {
    // After the x support is passed both sides are permanently white.
    for (x = fx[i], y = fy[i]; lo <= x && x <= hi; x += dx, y += dy) {
      if (Math.abs(y) > 511) break;
      const j = address(x, y);
      const before = Number(cells[j] === serial) ^ parity[j];
      const after = Math.abs(y + dy) <= 511 && Math.abs(x + dx) <= 511 &&
                    cells[address(x + dx, y + dy)] === serial;
      if (before !== Number(after)) throw Error('Footprint mismatch');
    }
  }
  for (let i = 0; i < 104; i++) parity[address(fx[i], fy[i])] = 0;
}

function cross(k, offset = 0, stride = 1) {
  let checks = 0, moves = 0;
  for (const [i, { mask, black }] of bases(k).entries()) {
    if (i % stride !== offset) continue;
    const cutoff = find(black) + 6240;
    const rows = near(black, cutoff);
    for (const [x, y, t, hit] of rows) {
      try { direct(black, x, y, t, hit); }
      catch (e) { throw Error([mask, x, y, t, hit, e.message].join(' ')); }
      checks++;
      moves += t + 104;
    }
  }
  return { checks, moves };
}
if (require.main === module) console.log([cross(3), cross(10)]);
module.exports = { cross };
