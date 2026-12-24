'use strict';
const assert = require('node:assert/strict');
const { execFileSync } = require('node:child_process');
const { join } = require('node:path');

function run(file,...args) {
  return execFileSync(process.execPath,[join(__dirname,file),...args],{ encoding:'utf8' });
}
const mode = process.argv.slice(2);
if (mode.length > 1 || (mode.length && mode[0] !== '--all'))
  throw Error('Use node check.cjs [--all]');

const tables = require('./certificates/channels.json');
assert.equal(Object.keys(tables).length,2486);
for (const table of Object.values(tables)) {
  assert.equal(table.length,22);
  assert.equal(new Set(table.map(row => row[0])).size,22);
  assert(table.every(row=>row.length>=2 && row.length<=4 && row.every(Number.isSafeInteger)));
}
console.log('PASS | 2,486 tables of 22 channels');
require('./extension/test.cjs');
require('./pairs/test.cjs');
const added = JSON.parse(run('extension/predict.cjs','318772675','-129','151'));
assert.equal(added.onset,'117053');
assert.deepEqual(JSON.parse(run('pairs/example.cjs','39','2','5')),
  require('./pairs/examples/125182.json'));

// A broken insertion and a wrong phase must fail even if the rest of the data match.
const { bases, certify } = require('./extension/study.cjs');
const base = bases(10).find(b=>b.mask===318772675);
const row = tables[base.mask].find(row=>row.length===4);
const saved = row.slice();
try {
  row[2] = 0;
  assert.throws(()=>certify(base),/Insertion outside/);
  row[2] = saved[2];
  row[0] = -1;
  assert.throws(()=>certify(base),/Missing channel/);
} finally {
  row.splice(0,row.length,...saved);
}
console.log('PASS | both CLIs and rejection of damaged certificates');
if (mode.length) {
  const { summarise } = require('./extension/study.cjs');
  assert.deepEqual([summarise(3),summarise(10)],require('./extension/results.json'));
  console.log('PASS | 286 bases, 577,170 finite first visits, 6,292 channels');
  const pairs = require('./pairs/study.cjs').verify();
  assert.equal(pairs.count,43560);
  console.log('PASS | all 43,560 two-distance families including 94 joint returns');
}
