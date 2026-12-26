'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const core = require('../core.js');
const { far, CutoffError } = require('./far.cjs');
const { near } = require('./near.cjs');

const coordinateLimit = 2 ** 20 - 16;
const defaults = { limit: 500000, depths: [60, 120, 240], maxInsertions: 3 };
const format = 'langton-one-addition-v1';

function points(xs, label) {
  assert(Array.isArray(xs), `Expected a list of ${label}`);
  const seen = new Set();
  for (const q of xs) {
    assert(Array.isArray(q) && q.length === 2 &&
      q.every(x => Number.isSafeInteger(x) && Math.abs(x) <= coordinateLimit),
    `Invalid coordinate in ${label}`);
    const key = String(q);
    assert(!seen.has(key), `Repeated coordinate in ${label}`);
    seen.add(key);
  }
  return seen;
}

function analyse(input, prior) {
  assert(input && typeof input === 'object' && !Array.isArray(input), 'Expected an input object');
  const { black, omit = [] } = input;
  const seed = points(black, 'black cells'), excluded = points(omit, 'exclusions');
  for (const key of excluded) assert(!seed.has(key), 'An exclusion is already black');
  const options = { ...defaults, ...input.options };
  const { limit, depths, maxInsertions } = options;
  assert(Object.keys(options).every(k => Object.hasOwn(defaults, k)), 'Unknown search option');
  assert(Number.isInteger(limit) && limit >= 104 && limit <= 500000, 'Invalid move budget');
  assert(Array.isArray(depths) && depths.length > 0 &&
    depths.every(d => Number.isInteger(d) && d >= 1 && d <= 4800), 'Invalid depths');
  assert(Number.isInteger(maxInsertions) && maxInsertions >= 0 && maxInsertions <= 6,
    'Invalid plan search depth');

  const result = { format, input: { black, omit, options }, status: 'unresolved-base' };
  const baseOnset = prior && prior.baseOnset !== null
    ? prior.baseOnset : core.find(black, limit);
  result.baseOnset = baseOnset;
  if (baseOnset === null) return result;

  const attempts = [];
  let rays;
  for (const depth of depths) {
    try {
      rays = far(black, baseOnset, depth, options,
        prior?.depth === depth ? prior.channels : undefined);
      break;
    } catch (error) {
      if (!(error instanceof CutoffError)) throw error;
      attempts.push({ depth, reason: error.message });
    }
  }
  result.failedCutoffs = attempts;
  if (!rays) {
    result.status = 'unresolved-cutoff';
    return result;
  }
  Object.assign(result, rays);
  const cutoff = baseOnset + 104 * rays.depth;
  const early = near(black, cutoff, excluded, limit);
  const certRays = rays.channels.filter(c => c.status === 'certified').length;
  const openEarly = early.filter(r => r[2] === null).length;
  Object.assign(result, {
    status: certRays === 22 && openEarly === 0 ? 'certified' : 'partial',
    cutoff,
    counts: { certifiedRays: certRays, openRays: 22 - certRays,
      certifiedEarly: early.length - openEarly, openEarly },
    early,
  });
  return result;
}

function verify(receipt) {
  assert(receipt && receipt.format === format, 'Unsupported receipt format');
  const checked = analyse(receipt.input, receipt);
  assert.deepStrictEqual(checked, receipt, 'Receipt differs from replay');
  return checked;
}

function read(path) {
  return JSON.parse(fs.readFileSync(path, 'utf8'));
}

if (require.main === module) {
  try {
    const args = process.argv.slice(2);
    if (args.length === 2 && args[0] === '--verify') {
      const { status, counts } = verify(read(args[1]));
      console.log(JSON.stringify({ replayed: true, status, counts }));
      if (status !== 'certified') process.exitCode = 2;
    } else if (args.length === 1) {
      console.log(JSON.stringify(analyse(read(args[0])), null, 2));
    } else {
      throw Error('Usage: node check.cjs INPUT.json  or  node check.cjs --verify RECEIPT.json');
    }
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}

module.exports = { analyse, verify };
