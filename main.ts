// Nonogram solver — original implementation written from scratch for the
// make.fun nonogram-solver-01 bounty. Plain JavaScript (runs as main.ts on
// Node 22 type-stripping). No clock, no randomness: all budgets are counts
// of work (line solves / search nodes / probe trials), so two runs on the
// same input write byte-identical output.
//
// Method: exact line solving (forward/backward DP over block placements,
// keep the cells every placement agrees on) propagated to a fixed point,
// then full probing at the root, then depth-first backtracking search
// branching on the cell of the most constrained line whose fill frequency
// (counting DP) is closest to a half, most likely value first.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNK = 0;
const FIL = 1;
const EMP = 2;
const DEBUG = false;

// ---------------------------------------------------------------------------
// Exact line solving: given the current states of one line and its clue,
// write into `out` the cells forced by every placement consistent with the
// states; return false when no placement fits (contradiction).
// Scratch buffers (fwd/bwd feasibility tables, prefix sums, diff array) are
// passed in and reused by the caller to avoid allocation in hot loops.
function solveLineCore(s, clue, out, fwd, bwd, empPref, filPref, diff) {
  const L = s.length;
  const k = clue.length;
  const W = L + 1;
  empPref[0] = 0;
  filPref[0] = 0;
  for (let i = 0; i < L; i++) {
    empPref[i + 1] = empPref[i] + (s[i] === EMP ? 1 : 0);
    filPref[i + 1] = filPref[i] + (s[i] === FIL ? 1 : 0);
  }
  // fwd[j][i]: the first j blocks fit inside the first i cells.
  for (let i = 0; i <= L; i++) fwd[i] = filPref[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) fwd[j * W] = 0; // j blocks never fit in 0 cells
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (s[i - 1] !== FIL && fwd[base + i - 1]) {
        v = 1;
      } else {
        const st = i - len;
        if (st >= 0 && empPref[i] - empPref[st] === 0) {
          if (j === 1) {
            if (fwd[st]) v = 1;
          } else if (st >= 1 && s[st - 1] !== FIL && fwd[prev + st - 1]) {
            v = 1;
          }
        }
      }
      fwd[base + i] = v;
    }
  }
  if (!fwd[k * W + L]) return false;
  // bwd[j][i]: blocks j..k-1 fit inside cells i..L-1.
  for (let i = 0; i <= L; i++) bwd[k * W + i] = filPref[L] - filPref[i] === 0 ? 1 : 0;
  for (let j = 0; j < k; j++) bwd[j * W + L] = 0; // blocks never fit in 0 cells
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let v = 0;
      if (s[i] !== FIL && bwd[base + i + 1]) {
        v = 1;
      } else {
        const e = i + len;
        if (e <= L && empPref[e] - empPref[i] === 0) {
          if (j === k - 1) {
            if (bwd[k * W + e]) v = 1;
          } else if (e < L && s[e] !== FIL && bwd[next + e + 1]) {
            v = 1;
          }
        }
      }
      bwd[base + i] = v;
    }
  }
  // canEmpty[c]: some placement leaves c empty.
  // canFill[c]: some placement fills c (via a difference array over the
  // placements of each block).
  diff.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let st = 0; st + len <= L; st++) {
      if (empPref[st + len] - empPref[st] !== 0) continue;
      let left;
      if (j === 0) left = fwd[st] === 1;
      else left = st >= 1 && s[st - 1] !== FIL && fwd[base + st - 1] === 1;
      if (!left) continue;
      const e = st + len;
      let right;
      if (j === k - 1) right = bwd[k * W + e] === 1;
      else right = e < L && s[e] !== FIL && bwd[next + e + 1] === 1;
      if (!right) continue;
      diff[st]++;
      diff[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += diff[c];
    const canFill = run > 0;
    let canEmpty = false;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
        canEmpty = true;
        break;
      }
    }
    if (s[c] === FIL) {
      if (!canFill) return false;
      out[c] = FIL;
    } else if (s[c] === EMP) {
      if (!canEmpty) return false;
      out[c] = EMP;
    } else {
      if (!canFill && !canEmpty) return false;
      out[c] = canFill ? (canEmpty ? UNK : FIL) : EMP;
    }
  }
  return true;
}

// Count the placements of a line (capped) and the fill frequency of every
// cell across them, by counting DP. Returns { total, freq } where freq[c] is
// the fraction of placements that fill c (0 when total is 0).
function lineFrequencies(s, clue, fwdC, bwdC, empPref, filPref) {
  const L = s.length;
  const k = clue.length;
  const W = L + 1;
  const CAP = 1e15;
  empPref[0] = 0;
  filPref[0] = 0;
  for (let i = 0; i < L; i++) {
    empPref[i + 1] = empPref[i] + (s[i] === EMP ? 1 : 0);
    filPref[i + 1] = filPref[i] + (s[i] === FIL ? 1 : 0);
  }
  for (let i = 0; i <= L; i++) fwdC[i] = filPref[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) fwdC[j * W] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (s[i - 1] !== FIL) v += fwdC[base + i - 1];
      const st = i - len;
      if (st >= 0 && empPref[i] - empPref[st] === 0) {
        if (j === 1) v += fwdC[st];
        else if (st >= 1 && s[st - 1] !== FIL) v += fwdC[prev + st - 1];
      }
      fwdC[base + i] = v > CAP ? CAP : v;
    }
  }
  const total = fwdC[k * W + L];
  const freq = new Float64Array(L);
  if (total === 0) return { total: 0, freq };
  for (let i = 0; i <= L; i++) bwdC[k * W + i] = filPref[L] - filPref[i] === 0 ? 1 : 0;
  for (let j = 0; j < k; j++) bwdC[j * W + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let v = 0;
      if (s[i] !== FIL) v += bwdC[base + i + 1];
      const e = i + len;
      if (e <= L && empPref[e] - empPref[i] === 0) {
        if (j === k - 1) v += bwdC[k * W + e];
        else if (e < L && s[e] !== FIL) v += bwdC[next + e + 1];
      }
      bwdC[base + i] = v > CAP ? CAP : v;
    }
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let st = 0; st + len <= L; st++) {
      if (empPref[st + len] - empPref[st] !== 0) continue;
      let left;
      if (j === 0) left = fwdC[st];
      else left = st >= 1 && s[st - 1] !== FIL ? fwdC[base + st - 1] : 0;
      if (!left) continue;
      const e = st + len;
      let right;
      if (j === k - 1) right = bwdC[k * W + e];
      else right = e < L && s[e] !== FIL ? bwdC[next + e + 1] : 0;
      if (!right) continue;
      const ways = left * right;
      for (let c = st; c < e; c++) freq[c] += ways;
    }
  }
  for (let c = 0; c < L; c++) freq[c] /= total;
  return { total, freq };
}

// ---------------------------------------------------------------------------
// One puzzle's solver.
class PuzzleSolver {
  constructor(width, height, rows, cols) {
    this.W = width;
    this.H = height;
    this.rows = rows;
    this.cols = cols;
    const maxL = Math.max(width, height);
    let maxK = 0;
    for (const c of rows) maxK = Math.max(maxK, c.length);
    for (const c of cols) maxK = Math.max(maxK, c.length);
    this.maxK = maxK;
    this.maxL = maxL;
    const cells = (maxK + 1) * (maxL + 1);
    this.fwd = new Uint8Array(cells);
    this.bwd = new Uint8Array(cells);
    this.fwdC = new Float64Array(cells);
    this.bwdC = new Float64Array(cells);
    this.empPref = new Int32Array(maxL + 1);
    this.filPref = new Int32Array(maxL + 1);
    this.diff = new Int32Array(maxL + 1);
    this.lineBuf = new Int8Array(maxL);
    this.lineOut = new Int8Array(maxL);
    this.changed = new Int32Array(maxL);
    this.rq = [];
    this.cq = [];
    // Work counters (the only budgets; no clock anywhere).
    this.lineSolves = 0;
    this.nodes = 0;
    this.trials = 0;
    this.maxLineSolves = Infinity;
    this.maxNodes = Infinity;
    this.maxTrials = Infinity;
  }

  // Solve one row of `grid` exactly; returns -1 contradiction, 0 no change,
  // 1 changed (changed cell columns in this.changed, count in this.nChanged).
  // A line with no unknown cell is already consistent and is skipped.
  solveRow(grid, y) {
    const W = this.W;
    const buf = this.lineBuf.subarray(0, W);
    let unk = 0;
    for (let x = 0; x < W; x++) {
      buf[x] = grid[y * W + x];
      if (buf[x] === UNK) unk++;
    }
    if (unk === 0) return 0;
    if (!solveLineCore(buf, this.rows[y], this.lineOut, this.fwd, this.bwd, this.empPref, this.filPref, this.diff)) return -1;
    let n = 0;
    for (let x = 0; x < W; x++) {
      if (this.lineOut[x] !== buf[x]) {
        grid[y * W + x] = this.lineOut[x];
        this.changed[n++] = x;
      }
    }
    this.nChanged = n;
    return n > 0 ? 1 : 0;
  }

  solveCol(grid, x) {
    const W = this.W;
    const H = this.H;
    const buf = this.lineBuf.subarray(0, H);
    let unk = 0;
    for (let y = 0; y < H; y++) {
      buf[y] = grid[y * W + x];
      if (buf[y] === UNK) unk++;
    }
    if (unk === 0) return 0;
    if (!solveLineCore(buf, this.cols[x], this.lineOut, this.fwd, this.bwd, this.empPref, this.filPref, this.diff)) return -1;
    let n = 0;
    for (let y = 0; y < H; y++) {
      if (this.lineOut[y] !== buf[y]) {
        grid[y * W + x] = this.lineOut[y];
        this.changed[n++] = y;
      }
    }
    this.nChanged = n;
    return n > 0 ? 1 : 0;
  }

  // Propagate exact line solving to a fixed point. rDirty/cDirty are flag
  // arrays marking the lines to (re)check. `limit` is the absolute cap on
  // this.lineSolves for this call. Returns 'ok' | 'contra' | 'budget'.
  propagate(grid, rDirty, cDirty, limit) {
    const rq = this.rq;
    const cq = this.cq;
    rq.length = 0;
    cq.length = 0;
    let rh = 0;
    let ch = 0;
    for (let y = 0; y < this.H; y++) if (rDirty[y]) rq.push(y);
    for (let x = 0; x < this.W; x++) if (cDirty[x]) cq.push(x);
    while (rh < rq.length || ch < cq.length) {
      while (rh < rq.length) {
        const y = rq[rh++];
        rDirty[y] = 0;
        if (++this.lineSolves > limit) return 'budget';
        const r = this.solveRow(grid, y);
        if (r === -1) return 'contra';
        if (r === 1) {
          for (let i = 0; i < this.nChanged; i++) {
            const x = this.changed[i];
            if (!cDirty[x]) {
              cDirty[x] = 1;
              cq.push(x);
            }
          }
        }
      }
      while (ch < cq.length) {
        const x = cq[ch++];
        cDirty[x] = 0;
        if (++this.lineSolves > limit) return 'budget';
        const r = this.solveCol(grid, x);
        if (r === -1) return 'contra';
        if (r === 1) {
          for (let i = 0; i < this.nChanged; i++) {
            const y = this.changed[i];
            if (!rDirty[y]) {
              rDirty[y] = 1;
              rq.push(y);
            }
          }
        }
      }
    }
    return 'ok';
  }

  // Fresh dirty-flag arrays with every line dirty.
  allDirty() {
    const r = new Uint8Array(this.H).fill(1);
    const c = new Uint8Array(this.W).fill(1);
    return [r, c];
  }

  // Dirty-flag arrays with just one cell's row and column dirty.
  cellDirty(cell) {
    const r = new Uint8Array(this.H);
    const c = new Uint8Array(this.W);
    r[(cell / this.W) | 0] = 1;
    c[cell % this.W] = 1;
    return [r, c];
  }

  unknowns(grid) {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNK) n++;
    return n;
  }

  // Direct check that a full grid satisfies every clue.
  verify(grid) {
    const W = this.W;
    const H = this.H;
    for (let y = 0; y < H; y++) {
      if (!this.lineMatches(grid, y * W, 1, this.rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      if (!this.lineMatches(grid, x, W, this.cols[x])) return false;
    }
    return true;
  }

  lineMatches(grid, start, step, clue) {
    let bi = 0;
    let run = 0;
    const len = step === 1 ? this.W : this.H;
    for (let i = 0; i < len; i++) {
      const v = grid[start + i * step];
      if (v === FIL) {
        run++;
      } else {
        if (run > 0) {
          if (bi >= clue.length || clue[bi] !== run) return false;
          bi++;
          run = 0;
        }
      }
    }
    if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
    }
    return bi === clue.length;
  }

  // One probing pass over the unknown cells: try each cell both ways with
  // propagation only; a value that contradicts is ruled out, and cells both
  // trials agree on are kept. Returns 'ok' | 'solved' | 'contra' | 'budget'.
  // `trialCap` caps the line solves spent inside one trial.
  probePass(grid, trialCap) {
    const W = this.W;
    const H = this.H;
    // Candidate order: cells of the most constrained lines first.
    const rowUnk = new Int32Array(H);
    const colUnk = new Int32Array(W);
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNK) n++;
      rowUnk[y] = n;
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNK) n++;
      colUnk[x] = n;
    }
    const cands = [];
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNK) continue;
      const y = (i / W) | 0;
      const x = i % W;
      cands.push([Math.min(rowUnk[y], colUnk[x]), y, x, i]);
    }
    cands.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]);
    let changed = false;
    for (const [, , , cell] of cands) {
      if (grid[cell] !== UNK) continue;
      if (this.trials >= this.maxTrials) return changed ? 'ok' : 'budget';
      if (this.lineSolves >= this.maxLineSolves) return changed ? 'ok' : 'budget';
      const results = [];
      for (const v of [FIL, EMP]) {
        if (this.trials >= this.maxTrials) return changed ? 'ok' : 'budget';
        if (this.lineSolves >= this.maxLineSolves) return changed ? 'ok' : 'budget';
        this.trials++;
        const g = grid.slice();
        g[cell] = v;
        const [r, c] = this.cellDirty(cell);
        const st = this.propagate(g, r, c, Math.min(this.lineSolves + trialCap, this.maxLineSolves));
        if (st === 'budget') {
          results.push(null);
        } else if (st === 'contra') {
          results.push('contra');
        } else if (this.unknowns(g) === 0) {
          if (!this.verify(g)) results.push('contra');
          else {
            grid.set(g);
            return 'solved';
          }
        } else {
          results.push(g);
        }
      }
      const [a, b] = results;
      if (a === 'contra' && b === 'contra') return 'contra';
      // One side contradicted: that value is forced. Adopt the other
      // trial's propagated grid (sound: every cell it set is forced given
      // the forced value), or, when that trial ran out of budget, set just
      // the forced cell and propagate the main grid.
      if (a === 'contra') {
        if (b && b !== 'contra') {
          grid.set(b);
        } else {
          grid[cell] = EMP;
          const [r, c] = this.cellDirty(cell);
          const st = this.propagate(grid, r, c, Math.min(this.lineSolves + trialCap, this.maxLineSolves));
          if (st === 'contra') return 'contra';
          if (st === 'ok' && this.unknowns(grid) === 0) {
            return this.verify(grid) ? 'solved' : 'contra';
          }
        }
        changed = true;
        continue;
      }
      if (b === 'contra') {
        if (a && a !== 'contra') {
          grid.set(a);
        } else {
          grid[cell] = FIL;
          const [r, c] = this.cellDirty(cell);
          const st = this.propagate(grid, r, c, Math.min(this.lineSolves + trialCap, this.maxLineSolves));
          if (st === 'contra') return 'contra';
          if (st === 'ok' && this.unknowns(grid) === 0) {
            return this.verify(grid) ? 'solved' : 'contra';
          }
        }
        changed = true;
        continue;
      }
      if (a && a !== 'contra' && b && b !== 'contra') {
        let any = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNK && a[i] !== UNK && a[i] === b[i]) {
            grid[i] = a[i];
            any = true;
          }
        }
        if (any) {
          changed = true;
          const [r, c] = this.allDirty();
          const st = this.propagate(grid, r, c, Math.min(this.lineSolves + trialCap, this.maxLineSolves));
          if (st === 'contra') return 'contra';
          if (st === 'ok' && this.unknowns(grid) === 0) {
            return this.verify(grid) ? 'solved' : 'contra';
          }
        }
      }
    }
    return changed ? 'ok-changed' : 'ok';
  }

  // Depth-first search from a propagated grid. `seedCell` is the cell just
  // set by the parent (-1 at the root: propagate everything). Returns
  // 'solved' | 'contra' | 'budget'. On 'solved', `grid` holds the solution.
  dfs(grid, seedCell) {
    let st;
    if (seedCell < 0) {
      const [r, c] = this.allDirty();
      st = this.propagate(grid, r, c, this.maxLineSolves);
    } else {
      const [r, c] = this.cellDirty(seedCell);
      st = this.propagate(grid, r, c, this.maxLineSolves);
    }
    if (st === 'contra' || st === 'budget') return st;
    if (this.unknowns(grid) === 0) return this.verify(grid) ? 'solved' : 'contra';
    if (++this.nodes > this.maxNodes) return 'budget';
    // Branch line: the row or column with the fewest unknown cells.
    const W = this.W;
    const H = this.H;
    let bestIsRow = true;
    let bestIdx = 0;
    let bestUnk = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNK) {
          n++;
          if (first < 0) first = x;
        }
      }
      if (n > 0 && n < bestUnk) {
        bestUnk = n;
        bestIsRow = true;
        bestIdx = y;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNK) n++;
      if (n > 0 && n < bestUnk) {
        bestUnk = n;
        bestIsRow = false;
        bestIdx = x;
      }
    }
    // Fill frequencies on that line; branch on the unknown cell closest to
    // a half, most likely value first.
    let cell = -1;
    let firstVal = FIL;
    if (bestIsRow) {
      const buf = this.lineBuf;
      for (let x = 0; x < W; x++) buf[x] = grid[bestIdx * W + x];
      const sub = buf.subarray(0, W);
      const { freq } = lineFrequencies(sub, this.rows[bestIdx], this.fwdC, this.bwdC, this.empPref, this.filPref);
      let bestScore = Infinity;
      for (let x = 0; x < W; x++) {
        if (grid[bestIdx * W + x] !== UNK) continue;
        const d = Math.abs(freq[x] - 0.5);
        if (d < bestScore) {
          bestScore = d;
          cell = bestIdx * W + x;
          firstVal = freq[x] >= 0.5 ? FIL : EMP;
        }
      }
    } else {
      const buf = this.lineBuf;
      for (let y = 0; y < H; y++) buf[y] = grid[y * W + bestIdx];
      const sub = buf.subarray(0, H);
      const { freq } = lineFrequencies(sub, this.cols[bestIdx], this.fwdC, this.bwdC, this.empPref, this.filPref);
      let bestScore = Infinity;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + bestIdx] !== UNK) continue;
        const d = Math.abs(freq[y] - 0.5);
        if (d < bestScore) {
          bestScore = d;
          cell = y * W + bestIdx;
          firstVal = freq[y] >= 0.5 ? FIL : EMP;
        }
      }
    }
    if (cell < 0) return 'contra';
    for (const v of [firstVal, firstVal === FIL ? EMP : FIL]) {
      const g = grid.slice();
      g[cell] = v;
      const r = this.dfs(g, cell);
      if (r === 'solved') {
        grid.set(g);
        return 'solved';
      }
      if (r === 'budget') return 'budget';
    }
    return 'contra';
  }

  // Solve one puzzle. Returns { status, grid } where status is
  // 'solved' | 'partial' (budget spent; grid is a propagated partial grid,
  // unknowns read as empty) | 'contra' (should not happen: every puzzle
  // has a solution; falls back to the partial grid).
  solve() {
    const grid = new Int8Array(this.W * this.H);
    const [r, c] = this.allDirty();
    let st = this.propagate(grid, r, c, this.maxLineSolves);
    if (st === 'budget') return { status: 'partial', grid };
    if (st === 'contra') return { status: 'contra', grid };
    if (this.unknowns(grid) === 0) {
      return { status: this.verify(grid) ? 'solved' : 'contra', grid };
    }
    // Full probing passes at the root until one moves nothing (or moves
    // almost nothing: on large dense puzzles probing barely bites, so stop
    // rather than burn the work budget on it).
    for (let pass = 0; pass < 8; pass++) {
      const before = this.unknowns(grid);
      const pr = this.probePass(grid, 1500);
      if (pr === 'solved') return { status: 'solved', grid };
      if (pr === 'contra') return { status: 'contra', grid };
      if (pr === 'budget') break;
      if (this.unknowns(grid) === 0) {
        return { status: this.verify(grid) ? 'solved' : 'contra', grid };
      }
      const after = this.unknowns(grid);
      if (after === before) break;
      if (before - after < Math.max(2, (before / 200) | 0)) break;
    }
    const d = this.dfs(grid, -1);
    if (d === 'solved') return { status: 'solved', grid };
    if (d === 'budget') return { status: 'partial', grid };
    return { status: 'contra', grid };
  }
}

// ---------------------------------------------------------------------------
// Puzzle file parsing.
function parsePuzzle(text) {
  const lines = text.split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(grid, width, height) {
  const out = [];
  for (let y = 0; y < height; y++) {
    let s = '';
    for (let x = 0; x < width; x++) s += grid[y * width + x] === FIL ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

// Budgets (counts of work, never time). The shared pool across the set is
// the binding constraint: at the measured rate (~30k line solves a second
// on this machine) it keeps a whole-set run around 15 seconds, well inside
// the 60-second wall even on a slower grader.
const POOL_LINE_SOLVES = 400000;
const PER_PUZZLE_NODES = 200000;
const PER_PUZZLE_TRIALS = 60000;

// Per-puzzle line-solve cap by size: the small and medium puzzles solve
// far below these caps, and the large ones get a fair share each.
function perPuzzleCap(width, height) {
  const m = Math.max(width, height);
  if (m <= 30) return 40000;
  if (m <= 50) return 150000;
  return 80000;
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  // Shared line-solve pool across the whole set.
  let pool = POOL_LINE_SOLVES;
  for (const id of ids) {
    let puzzle;
    try {
      puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    } catch {
      continue;
    }
    const solver = new PuzzleSolver(puzzle.width, puzzle.height, puzzle.rows, puzzle.cols);
    solver.maxLineSolves = Math.min(perPuzzleCap(puzzle.width, puzzle.height), pool);
    solver.maxNodes = PER_PUZZLE_NODES;
    solver.maxTrials = PER_PUZZLE_TRIALS;
    const { status, grid } = solver.solve();
    pool -= solver.lineSolves;
    if (pool < 0) pool = 0;
    if (DEBUG) {
      console.error(
        `${id} ${puzzle.width}x${puzzle.height} ${status} ` +
          `lineSolves=${solver.lineSolves} nodes=${solver.nodes} trials=${solver.trials} ` +
          `unknowns=${solver.unknowns(grid)} poolLeft=${pool}`,
      );
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(grid, puzzle.width, puzzle.height));
  }
}

main();
