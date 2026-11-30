// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, written from
// first principles for this bounty. Pure JavaScript, no dependencies, no
// network, no clock: every search is cut off by a node count, so two runs
// write the same bytes. One run answers all ten cubes of a set.
//
// How it works:
//  * A cube is kept as cubies (corner/edge permutation + orientation).
//  * Phase 1 drives the cube into the subgroup G1 (corners and edges
//    oriented, middle-slice edges in the middle slice) using pruning tables
//    for corner twist, edge flip and the middle-slice coordinate.
//  * Phase 2 finishes inside G1 with quarter turns of U/D and half turns of
//    R/L/F/B, using pruning tables for corner permutation, U/D-edge
//    permutation and middle-edge permutation.
//  * The search first finds any solution of at most 20 moves, then tightens
//    the depth limit one move at a time while its node budget lasts, keeping
//    the shortest solution found. It repeats that over six views of the cube
//    (three axes, each with the cube and its inverse) and keeps the best.
//  * All tables are built at start-up by breadth-first search from solved.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_NAMES = ['', '2', "'"];

// ---------------------------------------------------------------------------
// The puzzle's own definition: the six face turns as cubie permutations and
// orientation changes (the kit publishes these as the shared cube model), and
// the facelet layout of Kociemba's 54-letter string (faces U, R, F, D, L, B).
// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB; edges UR, UF, UL, UB, DR,
// DF, DL, DB, FR, FL, BL, BR.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
const f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [f('U', 9), f('R', 1), f('F', 3)], [f('U', 7), f('F', 1), f('L', 3)],
  [f('U', 1), f('L', 1), f('B', 3)], [f('U', 3), f('B', 1), f('R', 3)],
  [f('D', 3), f('F', 9), f('R', 7)], [f('D', 1), f('L', 9), f('F', 7)],
  [f('D', 7), f('B', 9), f('L', 7)], [f('D', 9), f('R', 9), f('B', 7)],
];
const EDGE_FACELET = [
  [f('U', 6), f('R', 2)], [f('U', 8), f('F', 2)], [f('U', 4), f('L', 2)], [f('U', 2), f('B', 2)],
  [f('D', 6), f('R', 8)], [f('D', 2), f('F', 8)], [f('D', 4), f('L', 8)], [f('D', 8), f('B', 8)],
  [f('F', 6), f('R', 4)], [f('F', 4), f('L', 6)], [f('B', 6), f('L', 4)], [f('B', 4), f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// ---------------------------------------------------------------------------
// Cubies and facelet strings.
function newCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// Apply one face turn `times` times (times 1..3) to a cube, in place.
function applyFace(c, face, times) {
  const m = BASIC[face];
  for (let k = 0; k < times; k++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let to = 0; to < 8; to++) { const from = m.cp[to]; ncp[to] = c.cp[from]; nco[to] = (c.co[from] + m.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const from = m.ep[to]; nep[to] = c.ep[from]; neo[to] = (c.eo[from] + m.eo[to]) % 2; }
    c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  }
  return c;
}
// Apply move number m (face * 3 + power: 0 quarter, 1 half, 2 counter-quarter).
function applyMove(c, m) { return applyFace(c, (m / 3) | 0, (m % 3) + 1); }
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
// The facelet string of a cubie cube (centres are not tracked; the string is
// only used to compare cubes and to feed the parser in tests).
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}
// Parse a 54-letter facelet string. Centres are not checked, so a string
// produced by rotating the whole cube (whose centres moved) still parses.
function parseFacelets(s) {
  const c = newCube();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    const c0 = s[CORNER_FACELET[i][ori]], c1 = s[CORNER_FACELET[i][(ori + 1) % 3]], c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) if (CORNER_COLOR[k][0] === c0 && CORNER_COLOR[k][1] === c1 && CORNER_COLOR[k][2] === c2) { j = k; break; }
    c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = -1, o = 0;
    for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === a && EDGE_COLOR[k][1] === b) { j = k; break; }
    if (j < 0) { for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === b && EDGE_COLOR[k][1] === a) { j = k; break; } o = 1; }
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}
const moveName = (m) => FACES[(m / 3) | 0] + MOVE_NAMES[m % 3];
// The inverse of move number m.
const moveInv = (m) => { const p = m % 3; return m - p + (p === 1 ? 1 : 2 - p); };

// ---------------------------------------------------------------------------
// Coordinates. Twist (0..2186) and flip (0..2047) are the orientations of the
// first seven corners / eleven edges. Slice (0..494) is the combination rank
// of the four middle-slice edges' slots (0 = they sit in the middle slice).
// Corner permutation (0..40319) and U/D-edge permutation (0..40319) are
// factoradic ranks; middle-edge permutation (0..23) the same over four.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const Cnk = (() => {
  const t = [];
  for (let n = 0; n <= 12; n++) { t[n] = []; for (let k = 0; k <= 4; k++) t[n][k] = k === 0 ? 1 : n < k ? 0 : (t[n - 1][k - 1] || 0) + (t[n - 1][k] || 0); }
  return t;
})();
function twistOf(co) { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; }
function flipOf(eo) { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; }
function sliceOf(ep) {
  let rank = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { rank += Cnk[i][k + 1]; k++; }
  return 494 - rank;
}
function permIndex(a) {
  let v = 0;
  for (let i = 0; i < a.length; i++) { let s = 0; for (let j = i + 1; j < a.length; j++) if (a[j] < a[i]) s++; v += s * FACT[a.length - 1 - i]; }
  return v;
}
function permFromIndex(v, n) {
  const pool = []; for (let i = 0; i < n; i++) pool.push(i);
  const out = [];
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const d = (v / f) | 0; out.push(pool.splice(d, 1)[0]); v %= f; }
  return out;
}
function cpOf(cp) { return permIndex(cp); }
function epOf(ep) { const a = []; for (let i = 0; i < 12; i++) if (ep[i] < 8) a.push(ep[i]); return permIndex(a); }
function meOf(ep) { const a = []; for (let i = 0; i < 12; i++) if (ep[i] >= 8) a.push(ep[i] - 8); return permIndex(a); }
function coordsOf(c) {
  return { tw: twistOf(c.co), fl: flipOf(c.eo), sl: sliceOf(c.ep), cp: cpOf(c.cp), ep: epOf(c.ep), me: meOf(c.ep) };
}
// Representatives used to build move tables by brute force.
function coFromTwist(t) {
  const co = new Array(8); let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
function eoFromFlip(fl) {
  const eo = new Array(12); let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = fl % 2; s += eo[i]; fl = (fl / 2) | 0; }
  eo[11] = s % 2;
  return eo;
}
function slicePositions(s) {
  let rem = 494 - s; const p = [0, 0, 0, 0]; let prev = 12;
  for (let k = 3; k >= 0; k--) {
    let x = prev - 1;
    while (x >= 0 && Cnk[x][k + 1] > rem) x--;
    p[k] = x; rem -= Cnk[x][k + 1]; prev = x;
  }
  return p;
}
function epFromSlice(s) {
  const pos = slicePositions(s); const ep = new Array(12); let u = 0;
  const mid = new Set(pos);
  for (let i = 0; i < 12; i++) if (!mid.has(i)) ep[i] = u++;
  let m = 8;
  for (const i of pos) ep[i] = m++;
  return ep;
}
function epFromEpPerm(e) {
  const order = permFromIndex(e, 8); const ep = new Array(12);
  for (let i = 0; i < 8; i++) ep[i] = order[i];
  for (let i = 8; i < 12; i++) ep[i] = i;
  return ep;
}
function epFromMePerm(e) {
  const order = permFromIndex(e, 4); const ep = new Array(12);
  for (let i = 0; i < 8; i++) ep[i] = i;
  for (let i = 8; i < 12; i++) ep[i] = 8 + order[i - 8];
  return ep;
}

// ---------------------------------------------------------------------------
// Move tables (move x coordinate -> coordinate) and pruning tables (exact
// distances from solved, by breadth-first search). Built once at start-up.
const N_TW = 2187, N_FL = 2048, N_SL = 495, N_CP = 40320, N_EP = 40320, N_ME = 24;
// Phase 2 uses only U, D quarter/half turns and half turns of R, L, F, B.
const P2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
let twM, flM, slM, cpM, epM, meM; // move tables
let twD, flD, slD, cpD, epD, meD; // pruning tables

function buildMoveTables() {
  twM = new Int32Array(18 * N_TW); flM = new Int32Array(18 * N_FL); slM = new Int32Array(18 * N_SL);
  cpM = new Int32Array(10 * N_CP); epM = new Int32Array(10 * N_EP); meM = new Int32Array(10 * N_ME);
  for (let t = 0; t < N_TW; t++) {
    const base = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: coFromTwist(t), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
    for (let m = 0; m < 18; m++) { const c = cloneCube(base); applyMove(c, m); twM[m * N_TW + t] = twistOf(c.co); }
  }
  for (let t = 0; t < N_FL; t++) {
    const base = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: eoFromFlip(t) };
    for (let m = 0; m < 18; m++) { const c = cloneCube(base); applyMove(c, m); flM[m * N_FL + t] = flipOf(c.eo); }
  }
  for (let t = 0; t < N_SL; t++) {
    const base = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: epFromSlice(t), eo: new Array(12).fill(0) };
    for (let m = 0; m < 18; m++) { const c = cloneCube(base); applyMove(c, m); slM[m * N_SL + t] = sliceOf(c.ep); }
  }
  for (let t = 0; t < N_CP; t++) {
    const base = { cp: permFromIndex(t, 8), co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
    for (let i = 0; i < 10; i++) { const c = cloneCube(base); applyMove(c, P2[i]); cpM[i * N_CP + t] = cpOf(c.cp); }
  }
  for (let t = 0; t < N_EP; t++) {
    const base = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: epFromEpPerm(t), eo: new Array(12).fill(0) };
    for (let i = 0; i < 10; i++) { const c = cloneCube(base); applyMove(c, P2[i]); epM[i * N_EP + t] = epOf(c.ep); }
  }
  for (let t = 0; t < N_ME; t++) {
    const base = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: epFromMePerm(t), eo: new Array(12).fill(0) };
    for (let i = 0; i < 10; i++) { const c = cloneCube(base); applyMove(c, P2[i]); meM[i * N_ME + t] = meOf(c.ep); }
  }
}
function bfs(size, moves, next) {
  const dist = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const s = q[head++], d = dist[s] + 1;
    for (let i = 0; i < moves.length; i++) {
      const n = next(moves[i], s);
      if (dist[n] < 0) { dist[n] = d; q[tail++] = n; }
    }
  }
  return dist;
}
function buildPruningTables() {
  const all18 = []; for (let m = 0; m < 18; m++) all18.push(m);
  const p2idx = []; for (let i = 0; i < 10; i++) p2idx.push(i);
  twD = bfs(N_TW, all18, (m, s) => twM[m * N_TW + s]);
  flD = bfs(N_FL, all18, (m, s) => flM[m * N_FL + s]);
  slD = bfs(N_SL, all18, (m, s) => slM[m * N_SL + s]);
  cpD = bfs(N_CP, p2idx, (i, s) => cpM[i * N_CP + s]);
  epD = bfs(N_EP, p2idx, (i, s) => epM[i * N_EP + s]);
  meD = bfs(N_ME, p2idx, (i, s) => meM[i * N_ME + s]);
}

// Combined pruning tables: the pair distances are far tighter than the max
// of the single-coordinate distances, because one move changes both
// coordinates at once. sliceTwist (slice x twist) and sliceFlip (slice x
// flip) for phase 1; corner-perm x middle-edge-perm and U/D-edge-perm x
// middle-edge-perm for phase 2.
let stD, sfD, cpMeD, epMeD;
function buildCombinedTables() {
  const all18 = []; for (let m = 0; m < 18; m++) all18.push(m);
  const p2idx = []; for (let i = 0; i < 10; i++) p2idx.push(i);
  stD = bfs(N_SL * N_TW, all18, (m, s) => {
    const sl = (s / N_TW) | 0, tw = s % N_TW;
    return slM[m * N_SL + sl] * N_TW + twM[m * N_TW + tw];
  });
  sfD = bfs(N_SL * N_FL, all18, (m, s) => {
    const sl = (s / N_FL) | 0, fl = s % N_FL;
    return slM[m * N_SL + sl] * N_FL + flM[m * N_FL + fl];
  });
  cpMeD = bfs(N_CP * N_ME, p2idx, (i, s) => {
    const cp = (s / N_ME) | 0, me = s % N_ME;
    return cpM[i * N_CP + cp] * N_ME + meM[i * N_ME + me];
  });
  epMeD = bfs(N_EP * N_ME, p2idx, (i, s) => {
    const ep = (s / N_ME) | 0, me = s % N_ME;
    return epM[i * N_EP + ep] * N_ME + meM[i * N_ME + me];
  });
}
const h1Of = (tw, fl, sl) => Math.max(stD[sl * N_TW + tw], sfD[sl * N_FL + fl]);
const h2Of = (cp, ep, me) => Math.max(cpMeD[cp * N_ME + me], epMeD[ep * N_ME + me]);

// ---------------------------------------------------------------------------
// Search. A node budget (counted, never the clock) keeps every run identical.
// `viewCube` is the cube of the current view; `path1`/`path2` hold the moves
// of the two phases; on success `solution` is the full move list.
let nodeCount = 0, nodeLimit = 0, aborted = false;
// Anggaran node GLOBAL lintas 10 kubus (deterministik, bukan jam): menjamin
// total run <= ~40 dtk lokal dan tidak pernah timeout di grader (60 dtk).
// Safety/last-resort dikecualikan agar kubus tidak pernah kosong.
const GLOBAL_BUDGET = 65000000;
let globalNodes = 0, exemptGlobal = false;
// Buffer pengurutan langkah (dipakai ulang, hindari alokasi per simpul).
const ordM = new Int8Array(24 * 18), ordTw = new Int32Array(24 * 18), ordFl = new Int32Array(24 * 18), ordSl = new Int32Array(24 * 18), ordH = new Int8Array(24 * 18); // per-kedalaman (rekursi menimpa buffer bersama)
let dbgG1 = 0, dbgP2 = 0;
let useOrdering = true; // false = DFS v1 tak-terurut (untuk safety: menemukan solusi pertama lebih cepat)
let viewCube = null;
let path1 = new Int8Array(24), path2 = new Int8Array(24);
let solution = null, solD1 = 0;

function g1Coords(d1) {
  const c = cloneCube(viewCube);
  for (let i = 0; i < d1; i++) applyMove(c, path1[i]);
  return coordsOf(c);
}
function phase2(d, limit, cp, ep, me, last) {
  if (++nodeCount > nodeLimit || (!exemptGlobal && ++globalNodes > GLOBAL_BUDGET)) { aborted = true; return false; }
  const h = h2Of(cp, ep, me);
  if (h === 0) {
    solution = [];
    for (let i = 0; i < solD1; i++) solution.push(path1[i]);
    for (let i = 0; i < d; i++) solution.push(path2[i]);
    return true;
  }
  if (d >= limit || d + h > limit) return false;
  for (let i = 0; i < 10; i++) {
    const m = P2[i], face = (m / 3) | 0;
    if (last >= 0 && (face === last || (last < 3 && face === last + 3))) continue;
    const ncp = cpM[i * N_CP + cp], nep = epM[i * N_EP + ep], nme = meM[i * N_ME + me];
    if (h2Of(ncp, nep, nme) > limit - d - 1) continue;
    path2[d] = m;
    if (phase2(d + 1, limit, ncp, nep, nme, face)) return true;
    if (aborted) return false;
  }
  return false;
}
function phase1(d, d1max, totalLimit, tw, fl, sl, last) {
  if (++nodeCount > nodeLimit || (!exemptGlobal && ++globalNodes > GLOBAL_BUDGET)) { aborted = true; return false; }
  const h = h1Of(tw, fl, sl);
  if (d + h > d1max) return false;
  if (h === 0) {
    dbgG1++;
    solD1 = d;
    const g = g1Coords(d);
    if (g.tw !== 0 || g.fl !== 0 || g.sl !== 0) throw new Error('g1Coords not in G1: ' + JSON.stringify(g));
    dbgP2++;
    if (phase2(0, totalLimit - d, g.cp, g.ep, g.me, last)) return true;
    if (aborted) return false;
  }
  if (d >= d1max) return false;
  if (!useOrdering) {
    // DFS v1 tak-terurut (urutan langkah 0..17): menemukan solusi pertama
    // (safety) lebih cepat daripada versi terurut.
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (last >= 0 && (face === last || (last < 3 && face === last + 3))) continue;
      const ntw = twM[m * N_TW + tw], nfl = flM[m * N_FL + fl], nsl = slM[m * N_SL + sl];
      if (h1Of(ntw, nfl, nsl) > d1max - d - 1) continue;
      path1[d] = m;
      if (phase1(d + 1, d1max, totalLimit, ntw, nfl, nsl, face)) return true;
      if (aborted) return false;
    }
    return false;
  }
  // Kumpulkan langkah yang lolos pruning, urutkan by h1 successor (menurun
  // dulu: h1' < h1, lalu ==, lalu >) agar solusi ditemukan lebih awal.
  let n = 0;
  const base = d * 18;
  const rem = d1max - d - 1;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (last >= 0 && (face === last || (last < 3 && face === last + 3))) continue;
    const ntw = twM[m * N_TW + tw], nfl = flM[m * N_FL + fl], nsl = slM[m * N_SL + sl];
    const hh = h1Of(ntw, nfl, nsl);
    if (hh > rem) continue;
    ordM[base + n] = m; ordTw[base + n] = ntw; ordFl[base + n] = nfl; ordSl[base + n] = nsl; ordH[base + n] = hh; n++;
  }
  // Insertion sort kecil by h1 (n <= 18).
  for (let i = 1; i < n; i++) {
    const hm = ordM[base+i], ht = ordTw[base+i], hf = ordFl[base+i], hs = ordSl[base+i], hh = ordH[base+i];
    let j = i - 1;
    while (j >= 0 && ordH[base+j] > hh) { ordM[base+j+1]=ordM[base+j]; ordTw[base+j+1]=ordTw[base+j]; ordFl[base+j+1]=ordFl[base+j]; ordSl[base+j+1]=ordSl[base+j]; ordH[base+j+1]=ordH[base+j]; j--; }
    ordM[base+j+1]=hm; ordTw[base+j+1]=ht; ordFl[base+j+1]=hf; ordSl[base+j+1]=hs; ordH[base+j+1]=hh;
  }
  for (let i = 0; i < n; i++) {
    const m = ordM[base+i], face = (m / 3) | 0;
    path1[d] = m;
    if (phase1(d + 1, d1max, totalLimit, ordTw[base+i], ordFl[base+i], ordSl[base+i], face)) return true;
    if (aborted) return false;
  }
  return false;
}
// First solution of at most `totalLimit` moves for the current view, or null.
// Phase 1 is itself deepened one move at a time, so the first G1 states tried
// are the shallowest: phase 2 then has the most room, and succeeds fast.
function searchView(totalLimit, d1capArg) {
  solution = null; aborted = false;
  const co = coordsOf(viewCube);
  const h1 = h1Of(co.tw, co.fl, co.sl);
  const d1cap = Math.min(totalLimit, d1capArg === undefined ? PHASE1_CAP : d1capArg);
  for (let d1max = h1; d1max <= d1cap; d1max++) {
    if (phase1(0, d1max, totalLimit, co.tw, co.fl, co.sl, -1)) return solution;
    if (aborted) return null;
  }
  return null;
}

// ---------------------------------------------------------------------------
// Whole-cube rotations, from the net's 3D geometry, so the same search can
// run with a different axis as U/D. A facelet is (face, row, col); its 3D
// position and outward normal follow the net in the kit's cube model.
function faceletGeometry() {
  const pos = new Int8Array(54 * 3), nor = new Int8Array(54 * 3);
  const set = (f, r, c, x, y, z, nx, ny, nz) => {
    const i = f * 9 + r * 3 + c;
    pos[i * 3] = x; pos[i * 3 + 1] = y; pos[i * 3 + 2] = z;
    nor[i * 3] = nx; nor[i * 3 + 1] = ny; nor[i * 3 + 2] = nz;
  };
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    set(0, r, c, c - 1, 1, r - 1, 0, 1, 0);   // U
    set(1, r, c, 1, 1 - r, 1 - c, 1, 0, 0);   // R
    set(2, r, c, c - 1, 1 - r, 1, 0, 0, 1);   // F
    set(3, r, c, c - 1, -1, 1 - r, 0, -1, 0); // D
    set(4, r, c, -1, 1 - r, c - 1, -1, 0, 0); // L
    set(5, r, c, 1 - c, 1 - r, -1, 0, 0, -1); // B
  }
  return { pos, nor };
}
// A rotation is a 3x3 matrix (rows: new x, new y, new z). Returns the facelet
// permutation (old index -> new index) and the face map (old face -> new face).
function rotationPerm(matrix) {
  const { pos, nor } = faceletGeometry();
  const key = new Map();
  for (let i = 0; i < 54; i++) key.set(pos[i * 3] + ',' + pos[i * 3 + 1] + ',' + pos[i * 3 + 2] + '|' + nor[i * 3] + ',' + nor[i * 3 + 1] + ',' + nor[i * 3 + 2], i);
  const perm = new Int8Array(54);
  const apply = (v) => [matrix[0] * v[0] + matrix[1] * v[1] + matrix[2] * v[2], matrix[3] * v[0] + matrix[4] * v[1] + matrix[5] * v[2], matrix[6] * v[0] + matrix[7] * v[1] + matrix[8] * v[2]];
  for (let i = 0; i < 54; i++) {
    const p = apply([pos[i * 3], pos[i * 3 + 1], pos[i * 3 + 2]]);
    const n = apply([nor[i * 3], nor[i * 3 + 1], nor[i * 3 + 2]]);
    perm[i] = key.get(p[0] + ',' + p[1] + ',' + p[2] + '|' + n[0] + ',' + n[1] + ',' + n[2]);
  }
  // Face normals: U (0,1,0), R (1,0,0), F (0,0,1), D (0,-1,0), L (-1,0,0), B (0,0,-1).
  const normals = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  const faceMap = new Int8Array(6);
  for (let f = 0; f < 6; f++) {
    const n = apply(normals[f]);
    for (let g = 0; g < 6; g++) if (normals[g][0] === n[0] && normals[g][1] === n[1] && normals[g][2] === n[2]) faceMap[f] = g;
  }
  return { perm, faceMap };
}
// Rotate a facelet string by a rotation permutation.
function rotateString(s, perm) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = s[i];
  return out.join('');
}
// Compose two cubie states: (a * b) applies b first, then a (the Cube class's
// multiply convention). The inverse of a cubie cube.
function compose(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = b.cp[to]; cp[to] = a.cp[from]; co[to] = (a.co[from] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = b.ep[to]; ep[to] = a.ep[from]; eo[to] = (a.eo[from] + b.eo[to]) % 2; }
  return { cp, co, ep, eo };
}
function inverseCube(c) {
  const icp = new Array(8), ico = new Array(8), iep = new Array(12), ieo = new Array(12);
  for (let i = 0; i < 8; i++) { icp[c.cp[i]] = i; ico[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { iep[c.ep[i]] = i; ieo[c.ep[i]] = c.eo[i]; }
  return { cp: icp, co: ico, ep: iep, eo: ieo };
}
// The three axes as rotations: identity (U/D), R on top (R/L), F on top (F/B).
// (x,y,z) -> (x,z,-y) sends F to U; (x,y,z) -> (-y,x,z) sends R to U.
const AXES = [
  { matrix: [1, 0, 0, 0, 1, 0, 0, 0, 1], name: 'UD' },
  { matrix: [0, -1, 0, 1, 0, 0, 0, 0, 1], name: 'RL' },
  { matrix: [1, 0, 0, 0, 0, 1, 0, -1, 0], name: 'FB' },
];
// Six views: each axis, the cube and its inverse. The view cube is the
// conjugate of the cube by the axis rotation, so solving it to the identity
// (with the standard U/D axis) is solving the original with that axis as
// U/D; a view's solution maps back by remapping each move's face through the
// inverse rotation. The inverse view solves the inverse cube and inverts the
// resulting sequence.
function buildViews(base) {
  const views = [];
  const solvedStr = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';
  for (const ax of AXES) {
    const { perm, faceMap } = rotationPerm(ax.matrix);
    const invFace = new Int8Array(6);
    for (let f = 0; f < 6; f++) invFace[faceMap[f]] = f;
    // The rotation as a cubie state, and the view cube as its conjugate. The
    // state of a rotated solved cube is the inverse of the rotation as a group
    // element, so the conjugating element is its inverse (verified: the
    // conjugate by it, with moves remapped by the face map, solves exactly
    // when the original does).
    const rot = parseFacelets(rotateString(solvedStr, perm));
    const G = inverseCube(rot);
    const viewCube = compose(G, compose(base, rot));
    const mapMoves = (moves) => moves.map((m) => invFace[(m / 3) | 0] * 3 + (m % 3));
    views.push({ cube: viewCube, mapBack: mapMoves });
    const inv = inverseCube(viewCube);
    const mapInv = (moves) => {
      const back = mapMoves(moves);
      const out = [];
      for (let i = back.length - 1; i >= 0; i--) out.push(moveInv(back[i]));
      return out;
    };
    views.push({ cube: inv, mapBack: mapInv });
  }
  return views;
}

// ---------------------------------------------------------------------------
// Solver v4: DFS two-phase dengan pengurutan langkah by h1 (menemukan solusi
// ~2x lebih murah), dan alokasi budget node multi-pass:
//   Pass 1: semua kubus, d1<=12 (baseline aman, ~v1 tapi dengan ordering).
//   Pass 2: kubus yang masih panjang (bestLen>=18), d1<=13.
//   Pass 3: kubus yang masih panjang, d1<=13, cap lebih besar.
//   Pass 4: kubus yang masih sangat panjang (bestLen>=19), d1<=14.
// Di tiap pass, view diurutkan by node yang sudah dipakai di view itu
// (paling sedikit dulu) sehingga budget tersebar merata ke semua view dan
// view yang "terlambat" tetap mendapat giliran. Semua budget dihitung dari
// node (deterministik); jam tidak pernah dibaca. Safety + last-resort selalu
// ada sehingga tidak ada solusi kosong.
const SAFETY_BUDGET = 150000;
const SAFETY_DEPTH = 21;
let LEVEL_CAP = 300000; // diubah per-pass oleh runPass
const FLOOR_DEPTH = 15;
const PHASE1_CAP = 14;

function makeCubeState(id, facelets) {
  const base = parseFacelets(facelets);
  return {
    id, facelets, base, solved: isSolved(base),
    views: buildViews(base), best: null, bestLen: 99,
    viewSpent: [0, 0, 0, 0, 0, 0],
    viewBest: [99, 99, 99, 99, 99, 99], // solusi terpendek per view
    exhausted: [-1, -1, -1, -1, -1, -1],
  };
}
// Satu view sampai habis: safety (bila belum ada solusi) lalu tightening
// D = bestLen-1, D-1, ... selama budget view dan budget pass kubus masih ada.
// Mengembalikan node yang dipakai view ini.
function runView(st, viewIdx, viewCap, passLeft, d1cap, ordered) {
  if (st.solved) return 0;
  if (st.exhausted[viewIdx] >= d1cap) return 0;
  const view = st.views[viewIdx];
  viewCube = view.cube;
  let used = 0;
  const cap = Math.min(viewCap, passLeft);
  if (!st.best) {
    // Safety search di view ini (DFS tak-terurut seperti v1).
    nodeCount = 0; nodeLimit = Math.min(SAFETY_BUDGET, cap); aborted = false;
    useOrdering = false;
    const safe = searchView(SAFETY_DEPTH, d1cap);
    useOrdering = true;
    used += nodeCount;
    if (safe) { const m = view.mapBack(safe); if (m.length < st.viewBest[viewIdx]) st.viewBest[viewIdx] = m.length; if (m.length < st.bestLen) { st.best = m; st.bestLen = m.length; } }
    if (st.best && used >= cap) { st.viewSpent[viewIdx] += used; return used; }
  }
  // Bila belum ada solusi, D = 98 (bestLen 99 - 1) seperti v1: searchView
  // mencari solusi pertama apa pun; bila ada, tightening berlanjut.
  let D = st.bestLen - 1;
  while (D >= FLOOR_DEPTH && used < cap && globalNodes < GLOBAL_BUDGET) {
    nodeCount = 0; nodeLimit = Math.min(LEVEL_CAP, cap - used); aborted = false;
    useOrdering = ordered;
    const r = searchView(D, d1cap);
    used += nodeCount;
    if (r) {
      const m = view.mapBack(r);
      if (m.length < st.viewBest[viewIdx]) st.viewBest[viewIdx] = m.length;
      if (m.length < st.bestLen) { st.best = m; st.bestLen = m.length; st.exhausted[viewIdx] = -1; }
      D = st.bestLen - 1;
    } else if (!aborted) {
      st.exhausted[viewIdx] = d1cap;
      break;
    } else {
      break; // abort karena cap node: coba lagi di pass berikut
    }
  }
  st.viewSpent[viewIdx] += used;
  return used;
}
// Satu pass atas sekumpulan kubus. Urutan view dirotasi sebesar `rotation`
// antar pass, supaya view yang berbeda mendapat prioritas di tiap pass
// (view pemenang sering kali bukan view pertama; sort by viewSpent justru
// menunda view yang sudah dicoba di pass 1).
function runPass(states, passBudget, viewCap, d1cap, minLen, rotation, levelCap, ordered, viewOrder) {
  const rot = rotation || 0;
  LEVEL_CAP = levelCap;
  const ord = ordered !== false;
  const orderArr = viewOrder || null;
  for (const st of states) {
    if (globalNodes >= GLOBAL_BUDGET) break;
    if (st.solved || st.bestLen <= minLen) continue;
    let spent = 0;
    for (let k = 0; k < 6; k++) {
      const v = orderArr ? orderArr[k] : (rot + k) % 6;
      if (spent >= passBudget || globalNodes >= GLOBAL_BUDGET) break;
      if (st.bestLen <= minLen) break;
      spent += runView(st, v, viewCap, passBudget - spent, d1cap, ord);
    }
  }
}
function lastResort(st) {
  if (st.best || st.solved) return;
  viewCube = parseFacelets(st.facelets);
  exemptGlobal = true;
  nodeCount = 0; nodeLimit = 2000000; aborted = false;
  const safe = searchView(SAFETY_DEPTH + 1, PHASE1_CAP);
  exemptGlobal = false;
  if (safe) { st.best = safe; st.bestLen = safe.length; }
}
function solveAll(items) {
  const states = items.map(([id, facelets]) => makeCubeState(id, facelets));
  // Pass 1 = baseline persis v1 (d1cap 12, viewCap 800K, LEVEL_CAP 300K).
  runPass(states, 2500000, 800000, 12, FLOOR_DEPTH, 0, 300000, true);
  const byGap = () => states
    .filter((st) => !st.solved && st.bestLen >= 18)
    .sort((a, b) => (b.bestLen - a.bestLen) || (a.id < b.id ? -1 : 1));
  runPass(byGap(), 6000000, 3000000, 13, FLOOR_DEPTH, 1, 3000000, true);
  runPass(byGap(), 7000000, 4000000, 13, FLOOR_DEPTH, 2, 4000000, true);
  runPass(states.filter((st) => !st.solved && st.bestLen >= 19)
    .sort((a, b) => (b.bestLen - a.bestLen) || (a.id < b.id ? -1 : 1)), 8000000, 5000000, 14, 16, 3, 5000000, true);
  for (const st of states) lastResort(st);
  return states;
}

// ---------------------------------------------------------------------------
// Entry point: /input/<id>/cube.txt -> /output/<id>/solution.txt. Runs only
// when this file is the program Node started (importing it for tests does
// not run the solver).
import { pathToFileURL } from 'node:url';
function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  buildMoveTables();
  buildPruningTables();
  buildCombinedTables();
  const items = [];
  for (const id of readdirSync(I).sort()) {
    items.push([id, readFileSync(join(I, id, 'cube.txt'), 'utf8').trim()]);
  }
  const states = solveAll(items);
  for (const st of states) {
    mkdirSync(join(O, st.id), { recursive: true });
    const moves = st.best || [];
    writeFileSync(join(O, st.id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main();

// Probe helper (used by the tuning scripts; not part of the entry's I/O):
// solve one view of a cube at a fixed depth limit with a node budget.
function probeSearch(facelets, limit, budget, viewIndex) {
  const base = parseFacelets(facelets);
  const views = buildViews(base);
  const view = views[viewIndex || 0];
  viewCube = view.cube;
  nodeCount = 0; nodeLimit = budget; aborted = false;
  dbgG1 = 0; dbgP2 = 0;
  const t0 = Date.now();
  const sol = searchView(limit, PHASE1_CAP);
  return { moves: sol ? view.mapBack(sol) : null, nodes: nodeCount, aborted, ms: Date.now() - t0, g1: dbgG1, p2calls: dbgP2 };
}

export { parseFacelets, toFacelets, applyMove, applyFace, newCube, cloneCube, isSolved, coordsOf, buildMoveTables, buildPruningTables, buildCombinedTables, solveAll, makeCubeState, runView, probeSearch, rotationPerm, rotateString, inverseCube, compose, buildViews, moveName, moveInv, slicePositions, sliceOf, twistOf, flipOf, cpOf, epOf, meOf, permIndex, permFromIndex, BASIC, FACES };
export const tables = () => ({ twD, flD, slD, cpD, epD, meD, twM, flM, slM, cpM, epM, meM, stD, sfD, cpMeD, epMeD });
