// A Rubik's Cube solver for make.fun's rubiks-cube-solver-01 (29 November 2026).
//
// Own implementation of Herbert Kociemba's two-phase algorithm: phase 1 drives the
// cube into the subgroup <U,D,R2,L2,F2,B2> (no quarter turns of F, B, R or L), phase 2
// solves inside that subgroup. Coordinates, move tables and pruning tables are all
// generated at runtime from the cube's own move definitions, so the repository ships
// no lookup data at all. The search is budgeted by a fixed node count per cube, never
// by the wall clock, so the same input always yields the same output.
//
// The cube model is the standard cubie model (corners cp/co, edges ep/eo) with the
// facelet string in Kociemba order U,R,F,D,L,B; a move is a face letter, optionally
// with 2 or ', and the half-turn metric counts each as one move.
//
// Usage: node main.ts  (reads /input/<id>/cube.txt, writes /output/<id>/solution.txt)
//   MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override the directories, as the kit's
//   starter does, for local runs.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';

// Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
const URF = 0, UFL = 1, ULB = 2, UBR = 3, DFR = 4, DLF = 5, DBL = 6, DRB = 7;
const UR = 0, UF = 1, UL = 2, UB = 3, DR = 4, DF = 5, DL = 6, DB = 7, FR = 8, FL = 9, BL = 10, BR = 11;

// The six face quarter-turns as cubie permutations and orientation changes. Applying
// a move m to a cube gives, at each position `to`, the cubie that was at m.cp[to]
// (corners) / m.ep[to] (edges), with orientation shifted by m.co[to] / m.eo[to].
// U R F D L B, in that order.
const BASIC = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Compose two moves: the move that applies `a` and then `b`.
function mulMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) {
    cp[to] = a.cp[b.cp[to]];
    co[to] = (a.co[b.cp[to]] + b.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    ep[to] = a.ep[b.ep[to]];
    eo[to] = (a.eo[b.ep[to]] + b.eo[to]) % 2;
  }
  return { cp, co, ep, eo };
}

// The 18 moves (face * 3 + power: 0 quarter, 1 half, 2 counter-quarter) as full
// cubie transforms, plus the same split into per-array tables for the coordinates.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  MOVES.push(BASIC[f]);
  MOVES.push(mulMove(BASIC[f], BASIC[f]));
  MOVES.push(mulMove(MOVES[f * 3 + 1], BASIC[f]));
}
const MCP = MOVES.map((m) => m.cp);
const MCO = MOVES.map((m) => m.co);
const MEP = MOVES.map((m) => m.ep);
const MEO = MOVES.map((m) => m.eo);

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// The facelet positions of each cubie, from the net in the format's definition:
// facelet f(face, n) = 9 * (face index) + n - 1.
const fl = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_FACELET = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

class Cube {
  constructor(o) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone() { return new Cube(this); }
  turn(m) {
    const mv = MOVES[m];
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let to = 0; to < 8; to++) {
      cp[to] = this.cp[mv.cp[to]];
      co[to] = (this.co[mv.cp[to]] + mv.co[to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      ep[to] = this.ep[mv.ep[to]];
      eo[to] = (this.eo[mv.ep[to]] + mv.eo[to]) % 2;
    }
    this.cp = cp; this.co = co; this.ep = ep; this.eo = eo;
    return this;
  }
  apply(moves) { for (const m of moves) this.turn(m); return this; }
  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j);
      c.cp[i] = j;
      c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]];
      const b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) {
        j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
        o = 1;
      }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j);
      c.ep[i] = j;
      c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

// ---- Coordinates ----
// Phase 1: twist (corner orientation, 3^7 = 2187), flip (edge orientation, 2^11 = 2048),
// slice (which 4 of the 12 edge slots hold the UD-slice edges FR FL BL BR, C(12,4) = 495).
// Phase 2: cperm (corner permutation, 8! = 40320), eperm (permutation of the 8
// non-slice edges, 8! = 40320), sperm (permutation of the 4 slice edges, 4! = 24).
// A cube is in the phase-1 subgroup exactly when twist = flip = slice = 0; inside
// it, it is solved exactly when cperm = eperm = sperm = 0.

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}

const TWIST_N = 2187, FLIP_N = 2048, SLICE_N = 495;
const CPERM_N = 40320, EPERM_N = 40320, SPERM_N = 24;

function twistIndex(co) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = v * 3 + co[i];
  return v;
}
function twistFromIndex(v, co) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = v % 3; s += co[i]; v = (v / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
function flipIndex(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = v * 2 + eo[i];
  return v;
}
function flipFromIndex(v, eo) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = v % 2; s += eo[i]; v = (v / 2) | 0; }
  eo[11] = s % 2;
}
// Combinadic over the positions of the 4 slice edges; the solved cube is index 0.
function sliceIndex(ep) {
  let v = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { k++; v += CNK[i][k]; }
  return 494 - v;
}
function sliceFromIndex(v, ep) {
  let rem = 494 - v;
  const pos = [];
  let need = 4;
  for (let p = 11; p >= 0 && need > 0; p--) {
    if (CNK[p][need] <= rem) { pos.push(p); rem -= CNK[p][need]; need--; }
  }
  pos.reverse();
  let s = 0, n = 0;
  for (let i = 0; i < 12; i++) {
    if (s < 4 && pos[s] === i) { ep[i] = 8 + s; s++; }
    else { ep[i] = n; n++; }
  }
}
function permIndex8(p) {
  let v = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (p[j] < p[i]) c++;
    v = v * (8 - i) + c;
  }
  return v;
}
function permFromIndex8(v, p, base) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i];
    const c = (v / f) | 0;
    p[i] = base + avail.splice(c, 1)[0];
    v -= c * f;
  }
}
const cpermIndex = (cp) => permIndex8(cp);
function cpermFromIndex(v, cp) { permFromIndex8(v, cp, 0); }
const epermIndex = (ep) => permIndex8(ep);
function epermFromIndex(v, ep) { permFromIndex8(v, ep, 0); for (let i = 8; i < 12; i++) ep[i] = i; }
function spermIndex(ep) {
  let v = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) c++;
    v = v * (4 - i) + c;
  }
  return v;
}
function spermFromIndex(v, ep) {
  const avail = [8, 9, 10, 11];
  for (let i = 0; i < 4; i++) {
    const f = FACT[3 - i];
    const c = (v / f) | 0;
    ep[8 + i] = avail.splice(c, 1)[0];
    v -= c * f;
  }
  for (let i = 0; i < 8; i++) ep[i] = i;
}

// ---- Coordinate move tables (generated at runtime) ----
// twistMove / flipMove / sliceMove: 18 moves; cpermMove / epermMove / spermMove:
// the 10 moves of the subgroup (U U2 U' D D2 D' R2 L2 F2 B2), in that order.
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const G1_FACE = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];

let twistMove, flipMove, sliceMove, cpermMove, epermMove, spermMove;

function buildCoordMoveTables() {
  twistMove = new Int32Array(TWIST_N * 18);
  flipMove = new Int32Array(FLIP_N * 18);
  sliceMove = new Int32Array(SLICE_N * 18);
  cpermMove = new Int32Array(CPERM_N * 10);
  epermMove = new Int32Array(EPERM_N * 10);
  spermMove = new Int32Array(SPERM_N * 10);
  const co = new Array(8), nco = new Array(8);
  for (let v = 0; v < TWIST_N; v++) {
    twistFromIndex(v, co);
    for (let m = 0; m < 18; m++) {
      for (let to = 0; to < 8; to++) nco[to] = (co[MCP[m][to]] + MCO[m][to]) % 3;
      twistMove[v * 18 + m] = twistIndex(nco);
    }
  }
  const eo = new Array(12), neo = new Array(12);
  for (let v = 0; v < FLIP_N; v++) {
    flipFromIndex(v, eo);
    for (let m = 0; m < 18; m++) {
      for (let to = 0; to < 12; to++) neo[to] = (eo[MEP[m][to]] + MEO[m][to]) % 2;
      flipMove[v * 18 + m] = flipIndex(neo);
    }
  }
  const ep = new Array(12), nep = new Array(12);
  for (let v = 0; v < SLICE_N; v++) {
    sliceFromIndex(v, ep);
    for (let m = 0; m < 18; m++) {
      for (let to = 0; to < 12; to++) nep[to] = ep[MEP[m][to]];
      sliceMove[v * 18 + m] = sliceIndex(nep);
    }
  }
  const cp = new Array(8), ncp = new Array(8);
  for (let v = 0; v < CPERM_N; v++) {
    cpermFromIndex(v, cp);
    for (let i = 0; i < 10; i++) {
      const m = G1[i];
      for (let to = 0; to < 8; to++) ncp[to] = cp[MCP[m][to]];
      cpermMove[v * 10 + i] = cpermIndex(ncp);
    }
  }
  for (let v = 0; v < EPERM_N; v++) {
    epermFromIndex(v, ep);
    for (let i = 0; i < 10; i++) {
      const m = G1[i];
      for (let to = 0; to < 8; to++) nep[to] = ep[MEP[m][to]];
      epermMove[v * 10 + i] = epermIndex(nep);
    }
  }
  for (let v = 0; v < SPERM_N; v++) {
    spermFromIndex(v, ep);
    for (let i = 0; i < 10; i++) {
      const m = G1[i];
      for (let to = 0; to < 12; to++) nep[to] = ep[MEP[m][to]];
      spermMove[v * 10 + i] = spermIndex(nep);
    }
  }
}

// ---- Pruning tables (breadth-first from solved, generated at runtime) ----
// sliceTwistPrun[slice*2187+twist] and sliceFlipPrun[slice*2048+flip] bound phase 1;
// cpermSlicePrun[cperm*24+sperm] and epermSlicePrun[eperm*24+sperm] bound phase 2.
let sliceTwistPrun, sliceFlipPrun, cpermSlicePrun, epermSlicePrun;

function buildPrunTable(moveA, nA, moveB, nB, nMoves) {
  const N = nA * nB;
  const dist = new Int8Array(N).fill(-1);
  const q = new Int32Array(N);
  let head = 0, tail = 0;
  dist[0] = 0;
  q[tail++] = 0;
  while (head < tail) {
    const x = q[head++];
    const d = dist[x] + 1;
    const a = (x / nB) | 0, b = x % nB;
    const baseA = a * nMoves, baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const nx = moveA[baseA + m] * nB + moveB[baseB + m];
      if (dist[nx] < 0) { dist[nx] = d; q[tail++] = nx; }
    }
  }
  return dist;
}

function buildPrunTables() {
  sliceTwistPrun = buildPrunTable(sliceMove, SLICE_N, twistMove, TWIST_N, 18);
  sliceFlipPrun = buildPrunTable(sliceMove, SLICE_N, flipMove, FLIP_N, 18);
  cpermSlicePrun = buildPrunTable(cpermMove, CPERM_N, spermMove, SPERM_N, 10);
  epermSlicePrun = buildPrunTable(epermMove, EPERM_N, spermMove, SPERM_N, 10);
}

function initTables() {
  buildCoordMoveTables();
  buildPrunTables();
}

// ---- Search ----
// Fixed work budget per cube (node visits), never the clock, so the same input
// always yields the same output. One pass over the phase-1 tree: a solution found
// is recorded and the bound tightens, and the search keeps going until the budget
// runs out or the tree is exhausted (which proves the best two-phase solution).
// Phase-1 depth is capped at 12, the subgroup's diameter; phase 2 is searched by
// increasing depth, so the first solution for a prefix is its shortest.

const NODES_PER_CUBE = 30000000;

let nodes = 0, nodeLimit = 0, budgetOut = false;
let foundLen = 0;
// Best solution found by the current search, and its length (the bound phase 2
// must beat). The search records a solution when it finds one and keeps going
// instead of stopping, so one pass over the phase-1 tree serves every round.
let bestSol = null, curBestLen = Infinity;
const path1 = new Int8Array(20);
const path2 = new Int8Array(19);

function h1(twist, flip, slice) {
  const a = sliceTwistPrun[slice * 2187 + twist];
  const b = sliceFlipPrun[slice * 2048 + flip];
  return a > b ? a : b;
}
function h2(cperm, eperm, sperm) {
  const a = cpermSlicePrun[cperm * 24 + sperm];
  const b = epermSlicePrun[eperm * 24 + sperm];
  return a > b ? a : b;
}

// Depth-limited phase-2 search inside the subgroup; on success foundLen is the
// phase-2 length and path2 holds its moves.
function dfs2(cperm, eperm, sperm, depth, maxDepth, prevFace) {
  if (++nodes > nodeLimit) { budgetOut = true; return false; }
  if (cperm === 0 && eperm === 0 && sperm === 0) { foundLen = depth; return true; }
  if (depth === maxDepth) return false;
  if (depth + h2(cperm, eperm, sperm) > maxDepth) return false;
  for (let i = 0; i < 10; i++) {
    const f = G1_FACE[i];
    if (f === prevFace) continue;
    if (f === ((prevFace + 3) % 6) && f < prevFace) continue;
    path2[depth] = G1[i];
    if (dfs2(cpermMove[cperm * 10 + i], epermMove[eperm * 10 + i], spermMove[sperm * 10 + i], depth + 1, maxDepth, f)) return true;
    if (budgetOut) return false;
  }
  return false;
}

// Phase 2 by increasing depth, so the first solution for a prefix is its shortest.
function tryPhase2(cperm, eperm, sperm, maxDepth, prevFace) {
  if (maxDepth < 0) return false;
  const h = h2(cperm, eperm, sperm);
  for (let d = h; d <= maxDepth; d++) {
    if (dfs2(cperm, eperm, sperm, 0, d, prevFace)) return true;
    if (budgetOut) return false;
  }
  return false;
}

// Depth-limited phase-1 search. At every node inside the subgroup, phase 2 is
// tried with the remaining length; a solution found is recorded and the search
// continues (the bound tightens) instead of stopping, so the phase-1 tree is
// walked once, not once per improvement round.
function dfs1(twist, flip, slice, depth, limit1, prevFace, root) {
  if (++nodes > nodeLimit) { budgetOut = true; return; }
  if (twist === 0 && flip === 0 && slice === 0) {
    const maxD2 = curBestLen - 1 - depth;
    if (maxD2 >= 0) {
      const c = root.clone();
      for (let i = 0; i < depth; i++) c.turn(path1[i]);
      if (tryPhase2(cpermIndex(c.cp), epermIndex(c.ep), spermIndex(c.ep), maxD2, prevFace)) {
        const sol = [];
        for (let i = 0; i < depth; i++) sol.push(path1[i]);
        for (let i = 0; i < foundLen; i++) sol.push(path2[i]);
        if (sol.length < curBestLen) { bestSol = sol; curBestLen = sol.length; }
      }
      if (budgetOut) return;
    }
  }
  if (depth === limit1) return;
  if (depth + h1(twist, flip, slice) > limit1) return;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (f === ((prevFace + 3) % 6) && f < prevFace) continue;
    path1[depth] = m;
    dfs1(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], depth + 1, limit1, f, root);
    if (budgetOut) return;
  }
}

// Finds the best solution shorter than bestLen in one pass over the phase-1
// tree (or null when the search proves none exists, or the budget runs out).
function searchBelow(root, bestLen) {
  bestSol = null;
  curBestLen = bestLen;
  const twist = twistIndex(root.co), flip = flipIndex(root.eo), slice = sliceIndex(root.ep);
  const h = h1(twist, flip, slice);
  for (let limit1 = h; limit1 <= 12 && limit1 < curBestLen; limit1++) {
    dfs1(twist, flip, slice, 0, limit1, -1, root);
    if (budgetOut) break;
  }
  return bestSol;
}

function solveCube(cube) {
  nodes = 0;
  budgetOut = false;
  nodeLimit = NODES_PER_CUBE;
  let best = searchBelow(cube, 23);
  if (!best) best = searchBelow(cube, 27);
  if (!best) best = searchBelow(cube, 31);
  if (!best) throw new Error('no solution found within the node budget');
  return best;
}

// ---- Driver ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
for (const id of readdirSync(I).sort()) {
  const cube = Cube.fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(id + '/cube.txt names no cube');
  const moves = solveCube(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
