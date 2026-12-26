'use strict';
const assert = require('node:assert/strict');
const { createHash } = require('node:crypto');
const { analyse, verify } = require('./check.cjs');
const { verify: exact } = require('../core.js');
const seeds = require('./seeds.json');
const example = require('./example.json');
const triple = require('./triple.json').black;
const args = process.argv.slice(2);
assert(args.length === 0 || (args.length === 1 && ['--all','--416'].includes(args[0])),
  'Usage: node nines/replay.cjs [--all|--416]');
const key = black => JSON.stringify([...black].sort(([x,y],[u,v]) => x-u || y-v));
const digest = value => createHash('sha256').update(JSON.stringify(value)).digest('hex');

// Enumerate subsets separately within each named nine, then take their union.
function bases(k) {
  const result = new Set();
  for (const board of Object.values(seeds)) {
    assert.equal(new Set(board.map(String)).size, 9);
    for (let mask = 0; mask < 512; mask++) {
      const black = board.filter((_,i) => mask & (1 << i));
      if (black.length === k) result.add(key(black));
    }
  }
  return result;
}

function check(black) {
  const r = analyse({black});
  assert.equal(r.status, 'certified', 'Incomplete proof for ' + key(black));
  assert.deepEqual(r.input.omit, []);
  assert.equal(r.depth, 60);
  assert.equal(r.counts.certifiedRays, 22);
  return r;
}

function sample(receipt, head, onset, stride) {
  const row = receipt.channels.find(c => String(c.q) === String(head));
  assert(row, 'Missing ray head');
  assert.equal(row.anchorOnset, onset);
  assert.equal(row.movesPerDepth, stride);
  for (const n of [0,1,16]) {
    const point = head.map((x,i) => x + n * receipt.shift[i]);
    assert(exact([...receipt.input.black,point], onset + n * stride));
  }
  return row;
}

// Verify the specific three insertions requested by Aussiemini, even if the
// automatic search finds a different valid plan on the same ray.
function check416() {
  const r = check([[2,7],[4,4],[5,8],[6,11]]);
  assert.equal(r.cutoff, 25003);
  assert.deepEqual(r.shift, [-2,-2]);
  const c = sample(r, [-148,-117], 174207, 416);
  assert.deepEqual(c.outgoingShift, [2,-2]);
  c.insertions = [
    { time: 82839, shift: [2,2] },
    { time: 92673, shift: [-2,-2] },
    { time: 127334, shift: [2,2] }
  ];
  verify(r);
  c.insertions[1].time++;
  assert.throws(() => verify(r));
  console.log('PASS | 174207 + 416n, outgoing (2,-2), insertions 82839, 92673, 127334');
}

function replay() {
  assert.equal(digest(seeds), '030a14e011ddd72b013449bb773df3881ac69091f51ae938f8408864736e0cdb');
  const threes = bases(3), sevens = bases(7);
  assert.equal(threes.size, 182);
  assert.equal(sevens.size, 106);
  const known = new Map();
  function tested(black, domain) {
    assert(domain.has(key(black)));
    const r = check(black);
    known.set(key(black), r);
    return r;
  }
  const four = tested(triple, threes);
  assert.deepEqual(four.shift, [2,-2]);
  sample(four, [124,-140], 68130, 104);
  const other = tested([[3,4],[5,5],[7,11]], threes);
  assert.deepEqual(other.shift, [-2,2]);
  sample(other, [-119,132], 7154, 104);
  const eight = tested(example.black.slice(0,-1), sevens);
  assert.deepEqual(eight.shift, [-2,2]);
  const c = sample(eight, [-131,145], 96766, 208);
  assert.deepEqual(example, {
    ant: [0,0], heading: 0, black: [...eight.input.black,c.q], T: 96766, shift: c.outgoingShift
  });
  const damaged = structuredClone(eight);
  damaged.channels.find(row => row.phase === 72).insertions[0].time = 66363;
  assert.throws(() => verify(damaged), /Invalid insertion pose or word/);
  const incomplete = structuredClone(four);
  incomplete.channels.pop();
  assert.throws(() => verify(incomplete));
  console.log('PASS | catalogue, two triples, one seven-cell reference and rejection tests');
  if (args[0] !== '--all') return;

  for (const [domain, expected] of [[threes,352919],[sevens,191186]]) {
    let early = 0, rays = 0;
    for (const id of domain) {
      const r = known.get(id) ?? check(JSON.parse(id));
      early += r.early.length;
      rays += r.channels.length;
      console.log(JSON.stringify({black:r.input.black, early:r.early.length, sha256:digest(r)}));
    }
    assert.equal(early, expected);
    assert.equal(rays, 22 * domain.size);
    console.log(`PASS | ${domain.size} references, ${early} early placements, ${rays} rays, no omissions`);
  }
}

if (args[0] === '--416') check416();
else replay();
