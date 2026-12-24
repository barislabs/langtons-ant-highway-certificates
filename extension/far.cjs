'use strict';

const core = require('../core.js');

const PERIOD = 104;
const tables = require('../certificates/channels.json');
const DEPTH = 60;
const STRIDE = 2 ** 21;
const MOVES = [1, STRIDE, -1, -STRIDE];
const WORD =
  '10110000110110000110000110100001011110000100100001111010000100001111010000101100111100110000110010110110';

function check(condition, message) {
  if (!condition) throw new Error(message);
}

const pack = ([x, y]) => x * STRIDE + y;
const column = key => Math.floor((key + STRIDE / 2) / STRIDE);
const row = key => key - column(key) * STRIDE;
const point = key => [column(key), row(key)];
const diagonal = shift => Math.abs(column(shift)) === 2 && Math.abs(row(shift)) === 2;

function toggle(board, key) {
  if (!board.delete(key)) board.add(key);
}

class Replay {
  constructor(board, position = 0, heading = 0) {
    this.board = new Set(board);
    this.position = position;
    this.heading = heading;
  }

  step() {
    const black = this.board.delete(this.position);
    if (!black) this.board.add(this.position);
    this.heading = (this.heading + (black ? 3 : 1)) & 3;
    this.position += MOVES[this.heading];
    return Number(black);
  }
}

// Keep the first point of each directed ray. Reflecting the coordinates takes
// the step to (2,2), where the ray keys are the diagonal and the x parity.
class Rays {
  constructor(points, shift) {
    check(diagonal(shift), 'Invalid ray step');
    this.shift = shift;
    this.signX = column(shift) / 2;
    this.signY = row(shift) / 2;
    this.heads = new Map();
    for (const key of points) {
      const group = this.group(key);
      const old = this.heads.get(group);
      if (old === undefined || this.signX * column(key) < this.signX * column(old)) {
        this.heads.set(group, key);
      }
    }
  }

  group(key) {
    const a = this.signX * column(key);
    const b = this.signY * row(key);
    return 2 * (a - b) + (a & 1);
  }

  head(key) {
    return this.heads.get(this.group(key));
  }

  contains(key) {
    const head = this.head(key);
    return head !== undefined && this.signX * (column(key) - column(head)) >= 0;
  }

  hits(points) {
    for (const key of points) if (this.contains(key)) return true;
    return false;
  }

  firstHit(positions, start, end) {
    for (let i = start; i < end; i++) if (this.contains(positions[i])) return i;
    return end;
  }

  intersects(other) {
    if (this.shift === other.shift || this.shift === -other.shift) {
      for (const b of other.heads.values()) {
        if (this.shift === other.shift ? this.head(b) !== undefined : this.contains(b)) {
          return true;
        }
      }
      return false;
    }

    // For nonparallel steps u and v, solve a + k u = b + l v by determinants.
    const [ux, uy] = point(this.shift);
    const [vx, vy] = point(other.shift);
    const det = ux * vy - uy * vx;
    for (const a of this.heads.values()) {
      for (const b of other.heads.values()) {
        const dx = column(b) - column(a);
        const dy = row(b) - row(a);
        const k = (dx * vy - dy * vx) / det;
        const l = (dx * uy - dy * ux) / det;
        if (Number.isInteger(k) && k >= 0 && Number.isInteger(l) && l >= 0) return true;
      }
    }
    return false;
  }
}

// B xor the pullback by shift of the board after the prescribed block.
function blockDifference(board, positions, start, shift) {
  const difference = new Set(board);
  for (const key of board) toggle(difference, key - shift);
  for (let i = start; i < start + PERIOD; i++) toggle(difference, positions[i] - shift);
  return difference;
}

function standardBlock(colours, start) {
  return (WORD + WORD).includes(colours.slice(start, start + PERIOD).join(''));
}

function clearsTail(rays, trace, from) {
  return rays.firstHit(trace.positions, from, trace.onset) === trace.onset &&
    !rays.intersects(trace.outgoingRays);
}

// Replay the supplied times. Each segment is checked against both incoming
// and outgoing translated differences before it is used in the induction.
function checkPlan(state, trace, archive, shift, times) {
  check(Array.isArray(times) && times.length <= 2, 'Bad insertion count');
  const { positions, headings, colours, onset, start } = trace;
  const replay = new Replay(state.board, state.position, state.heading);
  let from = 0;
  const plan = [];
  for (const time of times) {
    const i = time - start;
    check(Number.isSafeInteger(time) && i >= from && i + PERIOD <= onset,
      'Insertion outside its segment');
    const incoming = new Rays(archive, shift);
    check(incoming.firstHit(positions, from, i + PERIOD) === i + PERIOD,
      'Incoming difference hits block');
    check(positions[i + PERIOD] - positions[i] === shift &&
      headings[i] === headings[i + PERIOD] && standardBlock(colours, i),
      'Bad insertion pose or word');
    while (from < i) { replay.step(); from++; }
    const next = blockDifference(replay.board, positions, i, shift);
    for (const key of archive) toggle(next, key - shift);
    plan.push({ time, shift: point(shift) });
    archive = next;
    shift = -shift;
    // The following segment includes the original copy of this block.
    if (plan.length < times.length) {
      const out = new Rays(archive, shift);
      check(out.firstHit(positions, i, i + PERIOD) === i + PERIOD,
        'Outgoing difference hits block');
      while (from < i + PERIOD) { replay.step(); from++; }
    }
  }
  check(clearsTail(new Rays(archive, shift), trace, from), 'Unstable copied tail');
  return plan;
}

function certifyChannel(black, state, start, q, phase, difference, shift, row) {
  const xy = point(q);
  check(row && row[0] === phase, 'Missing channel or incorrect phase');
  const [, anchorOnset, ...times] = row;
  check(Number.isSafeInteger(anchorOnset) && anchorOnset > start &&
    anchorOnset <= 500000 - PERIOD, 'Invalid anchor time');
  const onset = anchorOnset - start;
  const replay = new Replay(state.board, state.position, state.heading);
  check(!replay.board.has(q), `Anchor obstacle is already black at ${xy}`);
  replay.board.add(q);
  const anchor = new Replay(replay.board, replay.position, replay.heading);
  const positions = [];
  const headings = [];
  const colours = [];
  for (let i = 0; i < onset + PERIOD; i++) {
    positions.push(replay.position);
    headings.push(replay.heading);
    colours.push(replay.step());
  }
  positions.push(replay.position);
  headings.push(replay.heading);

  const outgoingShift = positions[onset + PERIOD] - positions[onset];
  const outgoingRays = new Rays(positions.slice(onset, onset + PERIOD), outgoingShift);
  check(standardBlock(colours, onset) && headings[onset] === replay.heading &&
    colours[onset - 1] !== colours[onset + PERIOD - 1], `Incorrect exact anchor onset for ${xy}`);
  // The block difference can equivalently be formed using the terminal board.
  const outgoingDifference = new Set(replay.board);
  for (let i = onset; i < onset + PERIOD; i++) toggle(outgoingDifference, positions[i]);
  for (const key of replay.board) toggle(outgoingDifference, key - outgoingShift);
  check(!outgoingRays.hits(outgoingDifference), `Unstable anchor highway for ${xy}`);

  const trace = { positions, colours, headings, onset, start, outgoingRays };
  const plan = checkPlan(anchor, trace, difference, -shift, times);
  return {
    q: xy,
    phase,
    mode: ['ordinary', 'reverse', 'reverse-forward'][plan.length],
    anchorOnset,
    movesPerDepth: PERIOD * (plan.length + 1),
    outgoingShift: point(outgoingShift),
    insertions: plan,
  };
}

function far(black, t, tag) {
  const depth = DEPTH;
  const table = tables[tag];
  check(Array.isArray(table) && table.length === 22, 'Expected a 22-row table');
  check(core.verify(black, t), 'Invalid base highway onset');
  const start = t + PERIOD * depth;
  const initial = black.map(pack);
  const replay = new Replay(initial);
  const past = new Set();
  for (let i = 0; i < start; i++) {
    past.add(replay.position);
    replay.step();
  }

  const state = new Replay(replay.board, replay.position, replay.heading);
  const footprint = [];
  const colours = [];
  for (let i = 0; i < PERIOD; i++) {
    footprint.push(replay.position);
    colours.push(replay.step());
  }
  const shift = replay.position - state.position;
  check(replay.heading === state.heading && standardBlock(colours, 0), 'Wrong base block');
  const future = new Rays(footprint, shift);
  const difference = blockDifference(state.board, footprint, 0, shift);
  check(!future.hits(difference), 'Unstable base highway');

  const forwardmost = new Rays(footprint, -shift);
  const heads = [...forwardmost.heads.values()];
  const fresh = new Rays(heads, shift);
  check(heads.length === 22 && !fresh.hits(past) && !fresh.hits(initial),
    'Expected 22 fresh channels beyond the checked prefix');
  for (const key of footprint) {
    const head = forwardmost.head(key);
    for (let back = key; back !== head; back += shift) {
      check(past.has(back), 'Gap in the translated footprint before the anchor');
    }
  }

  const channels = heads.map(q =>
    certifyChannel(black, state, start, q, footprint.indexOf(q), difference, shift,
      table.find(r => r[0] === footprint.indexOf(q))));
  channels.sort((a, b) => a.phase - b.phase);
  return { depth, shift: point(shift), channels };
}

// Extra n layers of the first highway at the second cut, with m = 0.
// The independent m calculation is obtained by calling far(first, onset, tag).
function olderPlan(black, r, times) {
  const d = pack(r.shift);
  const a = new Replay(black.map(pack));
  for (let i = 0; i < r.T; i++) a.step();
  const prev = new Set(a.board);
  for (let i = 0; i < PERIOD; i++) a.step();
  for (const p of a.board) toggle(prev, p - d);

  const b = new Replay([...black, r.p, r.q].map(pack));
  for (let i = 0; i < r.V; i++) b.step();
  const anchor = new Replay(b.board, b.position, b.heading);
  const onset = r.onset - r.V;
  const positions = [], headings = [], colours = [];
  for (let i = 0; i < onset + PERIOD; i++) {
    positions.push(b.position);
    headings.push(b.heading);
    colours.push(b.step());
  }
  positions.push(b.position);
  headings.push(b.heading);
  const outgoingRays = new Rays(positions.slice(onset, onset + PERIOD),
    b.position - positions[onset]);
  const trace = { positions, headings, colours, onset, start: r.V, outgoingRays };
  return checkPlan(anchor, trace, prev, -d, times);
}

module.exports = { far, olderPlan };
