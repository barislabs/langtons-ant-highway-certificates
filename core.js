'use strict';

const PERIOD = 104;
const MAX_MOVES = 500000;
const TRACE_MASK = 127;
const STRIDE = 2 ** 21;
const HALF_STRIDE = STRIDE / 2;
const SEED_COORD_LIMIT = HALF_STRIDE - 4;
const MOVES = [1, STRIDE, -1, -STRIDE]; // north, east, south, west
const SHIFTS = new Set([-2 * STRIDE - 2, -2 * STRIDE + 2, 2 * STRIDE - 2, 2 * STRIDE + 2]);

// The colours read in moves 9977 through 10080 of the empty-board run.
const WORD =
  '10110000110110000110000110100001011110000100100001111010000100001111010000101100111100110000110010110110';
const CYCLIC_WORD = Uint8Array.from(WORD + WORD, Number);
const WINDOW = 20;
const WINDOW_MASK = (1 << WINDOW) - 1;
const WINDOW_PHASE = new Uint8Array(1 << WINDOW);
for (let phase = 0; phase < PERIOD; phase++) {
  const end = phase + PERIOD;
  const window = Number.parseInt((WORD + WORD).slice(end - WINDOW, end), 2);
  if (WINDOW_PHASE[window] !== 0) throw new Error('Non-unique highway word window');
  WINDOW_PHASE[window] = phase + 1;
}

// This packing is exact for the accepted seeds, the bounded trajectory, and shifts by d.
function column(key) {
  return Math.floor((key + HALF_STRIDE) / STRIDE);
}

function seedBoard(black) {
  if (!Array.isArray(black)) return null;
  const board = new Set();
  for (const point of black) {
    if (!Array.isArray(point) || point.length !== 2) return null;
    const [x, y] = point;
    if (!Number.isSafeInteger(x) || !Number.isSafeInteger(y)) return null;
    if (Math.abs(x) > SEED_COORD_LIMIT || Math.abs(y) > SEED_COORD_LIMIT) return null;
    const key = x * STRIDE + y;
    if (board.has(key)) return null;
    board.add(key);
  }
  return board;
}

function comparePoints(left, right) {
  return left[0] - right[0] || left[1] - right[1];
}

function compareBoards(left, right) {
  if (left.length !== right.length) return left.length - right.length;
  for (let i = 0; i < left.length; i++) {
    const order = comparePoints(left[i], right[i]);
    if (order !== 0) return order;
  }
  return 0;
}

function enumerate(starts) {
  const distinct = new Map();
  for (const start of starts) {
    const black = Array.isArray(start) ? start : start.black;
    if (seedBoard(black) === null) throw new TypeError('Invalid atlas seed');
    const points = black.map(([x, y]) => [x || 0, y || 0]).sort(comparePoints);
    const subset = [];
    function includeSubsets(index) {
      if (index === points.length) {
        if (subset.length === points.length) return;
        const key = JSON.stringify(subset);
        if (!distinct.has(key)) distinct.set(key, subset.map(point => point.slice()));
        return;
      }
      includeSubsets(index + 1);
      subset.push(points[index]);
      includeSubsets(index + 1);
      subset.pop();
    }
    includeSubsets(0);
  }
  return Array.from(distinct.values()).sort(compareBoards);
}

// Reflect the axes so the shift is (+2,+2). A ray then has constant
// x-y and x parity, and includes exactly the entries at or above its first x.
function rayContains(rays, key, signX, signY) {
  const x = column(key);
  const a = signX * x;
  const b = signY * (key - x * STRIDE);
  const first = rays.get(2 * (a - b) + (a & 1));
  return first !== undefined && first <= a;
}

function futureRaysClear(board, positions, onset, shift) {
  const signX = Math.sign(column(shift));
  const signY = Math.sign(shift - column(shift) * STRIDE);
  const oddVisits = new Set();
  const rays = new Map();
  for (let time = onset; time < onset + PERIOD; time++) {
    const key = positions[time & TRACE_MASK];
    if (!oddVisits.delete(key)) oddVisits.add(key);
    const x = column(key);
    const a = signX * x;
    const b = signY * (key - x * STRIDE);
    const ray = 2 * (a - b) + (a & 1);
    const first = rays.get(ray);
    if (first === undefined || a < first) rays.set(ray, a);
  }

  // board is B1. The start is B1 xor oddVisits. Equality is required
  // between that start and B1 pulled back by shift on every future ray.
  for (const key of oddVisits) {
    if (board.has(key) === board.has(key + shift)) return false;
  }
  for (const key of board) {
    if (!oddVisits.has(key) && !board.has(key + shift) && rayContains(rays, key, signX, signY)) {
      return false;
    }
    const pulledBack = key - shift;
    if (!oddVisits.has(pulledBack) && !board.has(pulledBack) && rayContains(rays, pulledBack, signX, signY)) {
      return false;
    }
  }
  return true;
}

class Replay {
  constructor(board) {
    this.board = board;
    this.key = 0;
    this.direction = 0;
    this.time = 0;
    this.window = 0;
    this.colours = new Uint8Array(TRACE_MASK + 1);
    this.directions = new Uint8Array(TRACE_MASK + 1);
    this.positions = new Float64Array(TRACE_MASK + 1);
  }

  advance() {
    const index = this.time & TRACE_MASK;
    const black = this.board.delete(this.key);
    if (!black) this.board.add(this.key);
    this.colours[index] = Number(black);
    this.directions[index] = this.direction;
    this.positions[index] = this.key;
    this.direction = (this.direction + (black ? 3 : 1)) & 3;
    this.key += MOVES[this.direction];
    this.window = ((this.window << 1) | Number(black)) & WINDOW_MASK;
    this.time++;
  }

  certifiesExactOnset(encodedPhase) {
    const onset = this.time - PERIOD;
    const lastColour = this.colours[(this.time - 1) & TRACE_MASK];
    if (onset > 0 && this.colours[(onset - 1) & TRACE_MASK] === lastColour) return false;
    const shift = this.key - this.positions[onset & TRACE_MASK];
    if (!SHIFTS.has(shift) || this.directions[onset & TRACE_MASK] !== this.direction) return false;
    const phase = encodedPhase - 1;
    for (let offset = 0; offset < PERIOD - WINDOW; offset++) {
      if (this.colours[(onset + offset) & TRACE_MASK] !== CYCLIC_WORD[phase + offset]) return false;
    }
    return futureRaysClear(this.board, this.positions, onset, shift);
  }
}

function find(black, limit = MAX_MOVES) {
  if (!Number.isInteger(limit) || limit < 0 || limit > MAX_MOVES) {
    throw new RangeError('Move limit must be an integer from 0 to 500000');
  }
  const board = seedBoard(black);
  if (board === null) throw new TypeError('Invalid seed');
  const replay = new Replay(board);
  while (replay.time < limit) {
    replay.advance();
    const phase = WINDOW_PHASE[replay.window];
    if (phase !== 0 && replay.time >= PERIOD && replay.certifiesExactOnset(phase)) {
      return replay.time - PERIOD;
    }
  }
  return null;
}

function verify(black, onset) {
  if (!Number.isInteger(onset) || onset < 0 || onset > MAX_MOVES - PERIOD) return false;
  const board = seedBoard(black);
  if (board === null) return false;
  const replay = new Replay(board);
  while (replay.time < onset + PERIOD) replay.advance();
  const phase = WINDOW_PHASE[replay.window];
  return phase !== 0 && replay.certifiesExactOnset(phase);
}

module.exports = { enumerate, find, verify };
