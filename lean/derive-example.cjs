'use strict';

// Reproduce the source of the literal example in Langton/Example.lean.
const assert = require('node:assert/strict');

const moves = [[0, 1], [1, 0], [0, -1], [-1, 0]];
const black = new Set();
let x = 0;
let y = 0;
let heading = 0;

function step() {
  const key = [x, y].join(',');
  const wasBlack = black.delete(key);
  if (!wasBlack) black.add(key);
  heading = (heading + (wasBlack ? 3 : 1)) % 4;
  x += moves[heading][0];
  y += moves[heading][1];
  return wasBlack ? '1' : '0';
}

for (let i = 0; i < 9977; i++) step();
const origin = [x, y, heading];
assert.deepEqual(origin, [-15, 10, 3]);
const board = Array.from(black, key => key.split(',').map(Number));
const reads = [];
let word = '';
for (let i = 0; i < 104; i++) {
  reads.push([x, y]);
  word += step();
}
assert.deepEqual([x - origin[0], y - origin[1], heading], [-2, -2, origin[2]]);
assert.equal(word,
  '1011000011011000011000011010000101111000010010000111' +
  '1010000100001111010000101100111100110000110010110110');

const seed = board.filter(([a, b]) => reads.some(([u, v]) => (
  a <= u && (a - u) % 2 === 0 && a - u === b - v
))).map(([a, b]) => [b - origin[1], origin[0] - a])
  .sort(([a, b], [c, d]) => a - c || b - d);

console.log(JSON.stringify({origin, originalBlackCount: board.length, seed}));
