'use strict';

const core = require('../core.js');

const PERIOD = 104;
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

// The incoming difference is a finite XOR of copies of archive in direction
// shift. Try eliminating one copy per extra block with displacement shift.
function insertions(state, trace, from, archive, shift, remaining) {
  const { positions, headings, colours, onset } = trace;
  const rays = new Rays(archive, shift);
  const latest = rays.firstHit(positions, from, onset) - PERIOD;
  const replay = new Replay(state.board, state.position, state.heading);
  for (let i = from; i <= latest; i++) {
    if (positions[i + PERIOD] - positions[i] === shift &&
        headings[i] === headings[i + PERIOD] && standardBlock(colours, i)) {
      const next = blockDifference(replay.board, positions, i, shift);
      for (const key of archive) toggle(next, key - shift);
      const insertion = { time: trace.start + i, shift: point(shift) };
      const nextRays = new Rays(next, -shift);
      if (clearsTail(nextRays, trace, i)) return [insertion];

      // The next layer must also miss the original copy of this block.
      if (remaining > 1 && nextRays.firstHit(positions, i, i + PERIOD) === i + PERIOD) {
        const after = new Replay(replay.board, replay.position, replay.heading);
        for (let j = 0; j < PERIOD; j++) after.step();
        const rest = insertions(after, trace, i + PERIOD, next, -shift, remaining - 1);
        if (rest !== null) return [insertion, ...rest];
      }
    }
    replay.step();
  }
  return null;
}

// A replay checks a supplied witness without running the plan search again.
function checkPlan(state, trace, archive, shift, times, maxInsertions) {
  check(Array.isArray(times) && times.length <= maxInsertions, 'Invalid insertion count');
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
    'Invalid insertion pose or word');
    while (from < i) {
      replay.step();
      from++;
    }
    const next = blockDifference(replay.board, positions, i, shift);
    for (const key of archive) toggle(next, key - shift);
    plan.push({ time, shift: point(shift) });
    archive = next;
    shift = -shift;
    if (plan.length < times.length) {
      const out = new Rays(archive, shift);
      check(out.firstHit(positions, i, i + PERIOD) === i + PERIOD,
        'Outgoing difference hits block');
      while (from < i + PERIOD) {
        replay.step();
        from++;
      }
    }
  }
  check(clearsTail(new Rays(archive, shift), trace, from), 'Unstable copied tail');
  return plan;
}

function certifyChannel(black, state, start, q, phase, difference, shift, options, row) {
  const { limit, maxInsertions } = options;
  const xy = point(q);
  const anchorOnset = row && row.status === 'certified'
    ? row.anchorOnset : core.find([...black, xy], limit);
  if (anchorOnset === null || anchorOnset <= start) {
    return { q: xy, phase, status: 'unresolved-anchor', anchorOnset };
  }
  check(Number.isSafeInteger(anchorOnset) && anchorOnset + PERIOD <= limit,
    'Invalid anchor time');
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
  let times;
  if (row && row.status === 'certified') {
    times = row.insertions.map(insertion => insertion.time);
  } else if (clearsTail(new Rays(difference, -shift), trace, 0)) {
    times = [];
  } else if (maxInsertions > 0) {
    times = insertions(anchor, trace, 0, difference, -shift, maxInsertions)
      ?.map(insertion => insertion.time);
  }
  if (!times) return { q: xy, phase, status: 'unresolved-plan', anchorOnset };
  const plan = checkPlan(anchor, trace, difference, -shift, times, maxInsertions);
  return {
    q: xy,
    phase,
    status: 'certified',
    anchorOnset,
    movesPerDepth: PERIOD * (plan.length + 1),
    outgoingShift: point(outgoingShift),
    insertions: plan,
  };
}

class CutoffError extends Error {}

function far(black, t, depth, options, rows) {
  check(t + PERIOD <= options.limit && core.verify(black, t), 'Invalid base highway onset');
  const start = t + PERIOD * depth;
  if (start + PERIOD >= options.limit) throw new CutoffError('No room for anchor replay');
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
  check(heads.length === 22, 'Expected 22 footprint classes');
  if (fresh.hits(past) || fresh.hits(initial)) {
    throw new CutoffError('A late ray meets the prefix or the initial black set');
  }
  for (const key of footprint) {
    const head = forwardmost.head(key);
    for (let back = key; back !== head; back += shift) {
      if (!past.has(back)) throw new CutoffError('Gap in the prefix on a late ray');
    }
  }

  const channels = heads.map(q =>
    certifyChannel(black, state, start, q, footprint.indexOf(q), difference, shift, options,
      rows?.find(row => row.phase === footprint.indexOf(q))));
  channels.sort((a, b) => a.phase - b.phase);
  return { depth, shift: point(shift), channels };
}

module.exports = { far, CutoffError };
