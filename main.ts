// 3x3x3 ルービックキューブ短手数ソルバー (Node 22 ネイティブ TypeScript, 外部依存なし)
// 1. 3D回転・鏡映行列から48対称性 (O_h) および 16対称性 (D_4h) / 8対称性 (C_4v) を自動生成
// 2. 対称性縮約済み Phase 1 / Phase 2 座標テーブルおよび枝刈りテーブルを構築
// 3. 複数ビュー（3軸 × 順/逆 + Pre-move）で完全決定的なノード予算制御 IDA* 探索を実行

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// 基本定数・フェイスレット記法（Kociemba 順序: U, R, F, D, L, B）
// ---------------------------------------------------------------------------

const FACE_CHARS = 'URFDLB';
const POWER_SUFFIX = ['', '2', "'"];

const NUM_CORNERS = 8;
const NUM_EDGES = 12;
const NUM_MOVES = 18;
const NUM_P2_MOVES = 10;

// Phase 2 で許可される 10 手のインデックス（U, U2, U', R2, F2, D, D2, D', L2, B2）
const P2_TO_ALL = new Int32Array([0, 1, 2, 4, 7, 9, 10, 11, 13, 16]);
// Phase 1 の G1 外の 8 手（R, R', F, F', L, L', B, B'）— 最終手フィルタ・Pre-move ビュー生成に使用
const NON_G1_MOVES = new Int32Array([3, 5, 6, 8, 12, 14, 15, 17]);
const ALL_TO_P2 = new Int32Array(NUM_MOVES).fill(-1);
for (let i = 0; i < NUM_P2_MOVES; i++) {
  ALL_TO_P2[P2_TO_ALL[i]] = i;
}

// コーナー・エッジのフェイスレット配置
const faceletIdx = (face: number, pos1to9: number): number => face * 9 + (pos1to9 - 1);

const CORNER_FACELETS: readonly (readonly [number, number, number])[] = [
  [faceletIdx(0, 9), faceletIdx(1, 1), faceletIdx(2, 3)], // URF (0)
  [faceletIdx(0, 7), faceletIdx(2, 1), faceletIdx(4, 3)], // UFL (1)
  [faceletIdx(0, 1), faceletIdx(4, 1), faceletIdx(5, 3)], // ULB (2)
  [faceletIdx(0, 3), faceletIdx(5, 1), faceletIdx(1, 3)], // UBR (3)
  [faceletIdx(3, 3), faceletIdx(2, 9), faceletIdx(1, 7)], // DFR (4)
  [faceletIdx(3, 1), faceletIdx(4, 9), faceletIdx(2, 7)], // DLF (5)
  [faceletIdx(3, 7), faceletIdx(5, 9), faceletIdx(4, 7)], // DBL (6)
  [faceletIdx(3, 9), faceletIdx(1, 9), faceletIdx(5, 7)], // DRB (7)
];

const EDGE_FACELETS: readonly (readonly [number, number])[] = [
  [faceletIdx(0, 6), faceletIdx(1, 2)], // UR (0)
  [faceletIdx(0, 8), faceletIdx(2, 2)], // UF (1)
  [faceletIdx(0, 4), faceletIdx(4, 2)], // UL (2)
  [faceletIdx(0, 2), faceletIdx(5, 2)], // UB (3)
  [faceletIdx(3, 6), faceletIdx(1, 8)], // DR (4)
  [faceletIdx(3, 2), faceletIdx(2, 8)], // DF (5)
  [faceletIdx(3, 4), faceletIdx(4, 8)], // DL (6)
  [faceletIdx(3, 8), faceletIdx(5, 8)], // DB (7)
  [faceletIdx(2, 6), faceletIdx(1, 4)], // FR (8)
  [faceletIdx(2, 4), faceletIdx(4, 6)], // FL (9)
  [faceletIdx(5, 6), faceletIdx(4, 4)], // BL (10)
  [faceletIdx(5, 4), faceletIdx(1, 6)], // BR (11)
];

const CORNER_COLORS: readonly (readonly [number, number, number])[] = [
  [0, 1, 2], [0, 2, 4], [0, 4, 5], [0, 5, 1],
  [3, 2, 1], [3, 4, 2], [3, 5, 4], [3, 1, 5],
];

const EDGE_COLORS: readonly (readonly [number, number])[] = [
  [0, 1], [0, 2], [0, 4], [0, 5],
  [3, 1], [3, 2], [3, 4], [3, 5],
  [2, 1], [2, 4], [5, 4], [5, 1],
];

// ---------------------------------------------------------------------------
// キュービー表現
// ---------------------------------------------------------------------------

interface Cubie {
  cp: Uint8Array;
  co: Uint8Array;
  ep: Uint8Array;
  eo: Uint8Array;
}

function createSolvedCubie(): Cubie {
  const cp = new Uint8Array(NUM_CORNERS);
  const co = new Uint8Array(NUM_CORNERS);
  const ep = new Uint8Array(NUM_EDGES);
  const eo = new Uint8Array(NUM_EDGES);
  for (let i = 0; i < NUM_CORNERS; i++) cp[i] = i;
  for (let i = 0; i < NUM_EDGES; i++) ep[i] = i;
  return { cp, co, ep, eo };
}

function cloneCubie(a: Cubie): Cubie {
  return {
    cp: new Uint8Array(a.cp),
    co: new Uint8Array(a.co),
    ep: new Uint8Array(a.ep),
    eo: new Uint8Array(a.eo),
  };
}

// 群乗算 C = A * B (cube.mjs の乗算規約と完全一致)
function mulCubie(a: Cubie, b: Cubie, out?: Cubie): Cubie {
  const res = out ?? createSolvedCubie();
  for (let i = 0; i < NUM_CORNERS; i++) {
    const src = b.cp[i];
    res.cp[i] = a.cp[src];
    let o = a.co[src] + b.co[i];
    if (o >= 3) o -= 3;
    res.co[i] = o;
  }
  for (let i = 0; i < NUM_EDGES; i++) {
    const src = b.ep[i];
    res.ep[i] = a.ep[src];
    res.eo[i] = a.eo[src] ^ b.eo[i];
  }
  return res;
}

// 逆元 A^{-1}
function invertCubie(a: Cubie): Cubie {
  const res = createSolvedCubie();
  for (let i = 0; i < NUM_CORNERS; i++) {
    const p = a.cp[i];
    res.cp[p] = i;
    const o = a.co[i];
    res.co[p] = o === 0 ? 0 : 3 - o;
  }
  for (let i = 0; i < NUM_EDGES; i++) {
    const p = a.ep[i];
    res.ep[p] = i;
    res.eo[p] = a.eo[i];
  }
  return res;
}

function isCubieSolved(a: Cubie): boolean {
  for (let i = 0; i < NUM_CORNERS; i++) {
    if (a.cp[i] !== i || a.co[i] !== 0) return false;
  }
  for (let i = 0; i < NUM_EDGES; i++) {
    if (a.ep[i] !== i || a.eo[i] !== 0) return false;
  }
  return true;
}

function cubieToFaceletColors(a: Cubie): Uint8Array {
  const out = new Uint8Array(54);
  for (let f = 0; f < 6; f++) out[f * 9 + 4] = f;
  for (let i = 0; i < NUM_CORNERS; i++) {
    const flets = CORNER_FACELETS[i];
    const cols = CORNER_COLORS[a.cp[i]];
    const o = a.co[i];
    for (let k = 0; k < 3; k++) {
      out[flets[(k + o) % 3]] = cols[k];
    }
  }
  for (let i = 0; i < NUM_EDGES; i++) {
    const flets = EDGE_FACELETS[i];
    const cols = EDGE_COLORS[a.ep[i]];
    const o = a.eo[i];
    out[flets[o]] = cols[0];
    out[flets[o ^ 1]] = cols[1];
  }
  return out;
}

function faceletColorsToCubie(cols: Uint8Array): Cubie {
  const res = createSolvedCubie();
  for (let i = 0; i < NUM_CORNERS; i++) {
    const flets = CORNER_FACELETS[i];
    let ori = 0;
    while (ori < 3 && cols[flets[ori]] !== 0 && cols[flets[ori]] !== 3) ori++;
    const c0 = cols[flets[ori]];
    const c1 = cols[flets[(ori + 1) % 3]];
    const c2 = cols[flets[(ori + 2) % 3]];
    let matched = -1;
    for (let j = 0; j < NUM_CORNERS; j++) {
      const cc = CORNER_COLORS[j];
      if (cc[0] === c0 && cc[1] === c1 && cc[2] === c2) {
        matched = j;
        break;
      }
    }
    if (matched < 0) throw new Error(`Invalid corner at slot ${i}`);
    res.cp[i] = matched;
    res.co[i] = ori;
  }
  for (let i = 0; i < NUM_EDGES; i++) {
    const flets = EDGE_FACELETS[i];
    const a = cols[flets[0]];
    const b = cols[flets[1]];
    let matched = -1;
    let ori = 0;
    for (let j = 0; j < NUM_EDGES; j++) {
      const ec = EDGE_COLORS[j];
      if (ec[0] === a && ec[1] === b) {
        matched = j;
        ori = 0;
        break;
      }
      if (ec[0] === b && ec[1] === a) {
        matched = j;
        ori = 1;
        break;
      }
    }
    if (matched < 0) throw new Error(`Invalid edge at slot ${i}`);
    res.ep[i] = matched;
    res.eo[i] = ori;
  }
  return res;
}

function parseFaceletString(s: string): Cubie {
  const trimmed = s.trim();
  if (trimmed.length !== 54) throw new Error(`Expected 54 facelets, got ${trimmed.length}`);
  const cols = new Uint8Array(54);
  for (let i = 0; i < 54; i++) {
    const idx = FACE_CHARS.indexOf(trimmed[i]);
    if (idx < 0) throw new Error(`Invalid facelet char: ${trimmed[i]}`);
    cols[i] = idx;
  }
  return faceletColorsToCubie(cols);
}

// 6基本面の時計回り90度回転 (U, R, F, D, L, B)
const BASIC_FACE_CUBIES: readonly Cubie[] = [
  { cp: new Uint8Array([3, 0, 1, 2, 4, 5, 6, 7]), co: new Uint8Array([0, 0, 0, 0, 0, 0, 0, 0]), ep: new Uint8Array([3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]), eo: new Uint8Array([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) },
  { cp: new Uint8Array([4, 1, 2, 0, 7, 5, 6, 3]), co: new Uint8Array([2, 0, 0, 1, 1, 0, 0, 2]), ep: new Uint8Array([8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0]), eo: new Uint8Array([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) },
  { cp: new Uint8Array([1, 5, 2, 3, 0, 4, 6, 7]), co: new Uint8Array([1, 2, 0, 0, 2, 1, 0, 0]), ep: new Uint8Array([0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11]), eo: new Uint8Array([0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]) },
  { cp: new Uint8Array([0, 1, 2, 3, 5, 6, 7, 4]), co: new Uint8Array([0, 0, 0, 0, 0, 0, 0, 0]), ep: new Uint8Array([0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]), eo: new Uint8Array([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) },
  { cp: new Uint8Array([0, 2, 6, 3, 4, 1, 5, 7]), co: new Uint8Array([0, 1, 2, 0, 0, 2, 1, 0]), ep: new Uint8Array([0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11]), eo: new Uint8Array([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) },
  { cp: new Uint8Array([0, 1, 3, 7, 4, 5, 2, 6]), co: new Uint8Array([0, 0, 1, 2, 0, 0, 2, 1]), ep: new Uint8Array([0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7]), eo: new Uint8Array([0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]) },
];

// 18手すべてのキュービー表現
const MOVE_CUBIES: Cubie[] = [];
for (let f = 0; f < 6; f++) {
  const m1 = cloneCubie(BASIC_FACE_CUBIES[f]);
  const m2 = mulCubie(m1, m1);
  const m3 = mulCubie(m2, m1);
  MOVE_CUBIES.push(m1, m2, m3);
}

function moveToString(m: number): string {
  return FACE_CHARS[(m / 3) | 0] + POWER_SUFFIX[m % 3];
}

function invertMove(m: number): number {
  const f = (m / 3) | 0;
  const p = m % 3;
  return f * 3 + (2 - p);
}

// ---------------------------------------------------------------------------
// 3D回転・鏡映行列による 48 対称性 (O_h) の構築
// s = urf3 * 16 + f2 * 8 + u4 * 2 + lr2
//   s in 0..15: U-D 軸保存の 16 対称性 (D_4h)
//   s in 0..7 : U/D 面固定の  8 対称性 (C_4v)
// ---------------------------------------------------------------------------

type Mat3 = readonly [
  readonly [number, number, number],
  readonly [number, number, number],
  readonly [number, number, number],
];
type Vec3 = readonly [number, number, number];

const MAT_ID: Mat3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
const MAT_URF3: Mat3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]];
const MAT_F2: Mat3 = [[-1, 0, 0], [0, -1, 0], [0, 0, 1]];
const MAT_U4: Mat3 = [[0, 0, -1], [0, 1, 0], [1, 0, 0]];
const MAT_LR2: Mat3 = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]];

function mulMat3(a: Mat3, b: Mat3): Mat3 {
  const r: [number, number, number][] = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
  for (let i = 0; i < 3; i++) {
    for (let j = 0; j < 3; j++) {
      r[i][j] = a[i][0] * b[0][j] + a[i][1] * b[1][j] + a[i][2] * b[2][j];
    }
  }
  return r as unknown as Mat3;
}

function applyMat3(m: Mat3, v: Vec3): Vec3 {
  return [
    m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2],
    m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2],
    m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2],
  ];
}

function mat3Key(m: Mat3): string {
  return `${m[0][0]},${m[0][1]},${m[0][2]},${m[1][0]},${m[1][1]},${m[1][2]},${m[2][0]},${m[2][1]},${m[2][2]}`;
}

// 54 フェイスレットの 3D 表現 (法線, 位置)
const FACE_NORMALS: readonly Vec3[] = [
  [0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1],
];

const FACELET_3D: { n: Vec3; p: Vec3 }[] = [];
const FACELET_3D_MAP = new Map<string, number>();

function facelet3DKey(n: Vec3, p: Vec3): string {
  return `${n[0]},${n[1]},${n[2]}|${p[0]},${p[1]},${p[2]}`;
}

for (let f = 0; f < 6; f++) {
  const n = FACE_NORMALS[f];
  for (let r = 0; r < 3; r++) {
    for (let c = 0; c < 3; c++) {
      let p: Vec3;
      if (f === 0) p = [c - 1, 1, r - 1];
      else if (f === 1) p = [1, 1 - r, 1 - c];
      else if (f === 2) p = [c - 1, 1 - r, 1];
      else if (f === 3) p = [c - 1, -1, 1 - r];
      else if (f === 4) p = [-1, 1 - r, c - 1];
      else p = [1 - c, 1 - r, -1];
      const idx = f * 9 + r * 3 + c;
      FACELET_3D.push({ n, p });
      FACELET_3D_MAP.set(facelet3DKey(n, p), idx);
    }
  }
}

const SYM_MATS: Mat3[] = [];
const SYM_MAT_MAP = new Map<string, number>();
for (let urf3 = 0; urf3 < 3; urf3++) {
  for (let f2 = 0; f2 < 2; f2++) {
    for (let u4 = 0; u4 < 4; u4++) {
      for (let lr2 = 0; lr2 < 2; lr2++) {
        let m: Mat3 = MAT_ID;
        for (let i = 0; i < urf3; i++) m = mulMat3(m, MAT_URF3);
        if (f2) m = mulMat3(m, MAT_F2);
        for (let i = 0; i < u4; i++) m = mulMat3(m, MAT_U4);
        if (lr2) m = mulMat3(m, MAT_LR2);
        const s = SYM_MATS.length;
        SYM_MATS.push(m);
        SYM_MAT_MAP.set(mat3Key(m), s);
      }
    }
  }
}

const SYM_MUL = new Uint8Array(48 * 48);
const SYM_INV = new Uint8Array(48);
const SYM_FACELET = new Uint8Array(48 * 54);
const SYM_COLOR = new Uint8Array(48 * 6);
const SYM_MOVE = new Uint8Array(48 * 18);

for (let s1 = 0; s1 < 48; s1++) {
  for (let s2 = 0; s2 < 48; s2++) {
    const prod = SYM_MAT_MAP.get(mat3Key(mulMat3(SYM_MATS[s1], SYM_MATS[s2])));
    if (prod === undefined) throw new Error('Symmetry group closure failed');
    SYM_MUL[s1 * 48 + s2] = prod;
    if (prod === 0) SYM_INV[s1] = s2;
  }
  const mat = SYM_MATS[s1];
  for (let f = 0; f < 6; f++) {
    const nn = applyMat3(mat, FACE_NORMALS[f]);
    let nf = -1;
    for (let g = 0; g < 6; g++) {
      if (FACE_NORMALS[g][0] === nn[0] && FACE_NORMALS[g][1] === nn[1] && FACE_NORMALS[g][2] === nn[2]) {
        nf = g;
        break;
      }
    }
    SYM_COLOR[s1 * 6 + f] = nf;
  }
  for (let i = 0; i < 54; i++) {
    const { n, p } = FACELET_3D[i];
    const dst = FACELET_3D_MAP.get(facelet3DKey(applyMat3(mat, n), applyMat3(mat, p)));
    if (dst === undefined) throw new Error('Facelet symmetry mapping failed');
    SYM_FACELET[s1 * 54 + i] = dst;
  }
}

// 任意のキューブに対称共役 phi_s(C) を適用する（フェイスレット経由で鏡映含め完全厳密）
function conjugateCubie(c: Cubie, s: number): Cubie {
  if (s === 0) return cloneCubie(c);
  const src = cubieToFaceletColors(c);
  const dst = new Uint8Array(54);
  const fOff = s * 54;
  const cOff = s * 6;
  for (let i = 0; i < 54; i++) {
    dst[SYM_FACELET[fOff + i]] = SYM_COLOR[cOff + src[i]];
  }
  return faceletColorsToCubie(dst);
}

// 18 手の対称共役表 SYM_MOVE[s * 18 + m] を構築
for (let s = 0; s < 48; s++) {
  for (let m = 0; m < 18; m++) {
    const conj = conjugateCubie(MOVE_CUBIES[m], s);
    let found = -1;
    for (let m2 = 0; m2 < 18; m2++) {
      const target = MOVE_CUBIES[m2];
      let eq = true;
      for (let i = 0; i < 8; i++) {
        if (conj.cp[i] !== target.cp[i] || conj.co[i] !== target.co[i]) {
          eq = false;
          break;
        }
      }
      if (eq) {
        for (let i = 0; i < 12; i++) {
          if (conj.ep[i] !== target.ep[i] || conj.eo[i] !== target.eo[i]) {
            eq = false;
            break;
          }
        }
      }
      if (eq) {
        found = m2;
        break;
      }
    }
    if (found < 0) throw new Error(`SYM_MOVE lookup failed for s=${s}, m=${m}`);
    SYM_MOVE[s * 18 + m] = found;
  }
}

// Phase 2 の 10 手に対する 16 対称共役表 SYM_P2_MOVE[s * 10 + p2m]
const SYM_P2_MOVE = new Uint8Array(16 * NUM_P2_MOVES);
const SYM_MUL16 = new Uint8Array(16 * 16);
for (let s = 0; s < 16; s++) {
  for (let s2 = 0; s2 < 16; s2++) {
    SYM_MUL16[s * 16 + s2] = SYM_MUL[s * 48 + s2];
  }
  for (let i = 0; i < NUM_P2_MOVES; i++) {
    const mapped = SYM_MOVE[s * 18 + P2_TO_ALL[i]];
    const p2 = ALL_TO_P2[mapped];
    if (p2 < 0) throw new Error('Phase 2 move symmetry not closed');
    SYM_P2_MOVE[s * NUM_P2_MOVES + i] = p2;
  }
}

// 16 対称性 (D_4h) によるエッジスロットの写像（高速 FlipSlice 対称変換用）
// symEdgeDst[s * 12 + srcSlot] = dstSlot（スロット srcSlot にあるエッジの移動先）
const SYM_EDGE_DST = new Uint8Array(16 * NUM_EDGES);
const SYM_CORNER_DST = new Uint8Array(16 * NUM_CORNERS);
const SYM_IS_U4_ODD = new Uint8Array(16);
for (let s = 0; s < 16; s++) {
  const u4 = (s >> 1) & 3;
  SYM_IS_U4_ODD[s] = u4 & 1;
  for (let e = 0; e < NUM_EDGES; e++) {
    const f0 = SYM_FACELET[s * 54 + EDGE_FACELETS[e][0]];
    const f1 = SYM_FACELET[s * 54 + EDGE_FACELETS[e][1]];
    let dst = -1;
    for (let e2 = 0; e2 < NUM_EDGES; e2++) {
      const ef = EDGE_FACELETS[e2];
      if ((ef[0] === f0 && ef[1] === f1) || (ef[0] === f1 && ef[1] === f0)) {
        dst = e2;
        break;
      }
    }
    if (dst < 0) throw new Error('Edge symmetry mapping failed');
    SYM_EDGE_DST[s * NUM_EDGES + e] = dst;
  }
  for (let c = 0; c < NUM_CORNERS; c++) {
    const f0 = SYM_FACELET[s * 54 + CORNER_FACELETS[c][0]];
    const f1 = SYM_FACELET[s * 54 + CORNER_FACELETS[c][1]];
    const f2 = SYM_FACELET[s * 54 + CORNER_FACELETS[c][2]];
    let dst = -1;
    for (let c2 = 0; c2 < NUM_CORNERS; c2++) {
      const cf = CORNER_FACELETS[c2];
      const has0 = cf[0] === f0 || cf[1] === f0 || cf[2] === f0;
      const has1 = cf[0] === f1 || cf[1] === f1 || cf[2] === f1;
      const has2 = cf[0] === f2 || cf[1] === f2 || cf[2] === f2;
      if (has0 && has1 && has2) {
        dst = c2;
        break;
      }
    }
    if (dst < 0) throw new Error('Corner symmetry mapping failed');
    SYM_CORNER_DST[s * NUM_CORNERS + c] = dst;
  }
}

// ---------------------------------------------------------------------------
// 座標エンコード・デコードユーティリティ
// ---------------------------------------------------------------------------

const N_TWIST = 2187; // 3^7
const N_FLIP = 2048;  // 2^11
const N_SLICE = 495;  // C(12, 4)
const N_RAW_FS = N_SLICE * N_FLIP; // 1,013,760
const N_FS_CLS = 64430;            // 16 対称性 (D_4h) 縮約後の FlipSlice クラス数
const N_CPERM = 40320; // 8!
const N_EPERM = 40320; // 8!
const N_MPERM = 24;    // 4!
const N_U4 = 1680;     // C(8, 4) * 4! = 70 * 24 (U 層 4 ピースの位置・順序)

// 二項係数テーブル C(n, k)
const C_NK = new Int32Array(13 * 5);
for (let n = 0; n <= 12; n++) {
  C_NK[n * 5 + 0] = 1;
  for (let k = 1; k <= 4 && k <= n; k++) {
    C_NK[n * 5 + k] = C_NK[(n - 1) * 5 + (k - 1)] + C_NK[(n - 1) * 5 + k];
  }
}
const cnk = (n: number, k: number): number => (k < 0 || k > n ? 0 : C_NK[n * 5 + k]);

function getTwist(c: Cubie): number {
  let v = 0;
  for (let i = 0; i < 7; i++) v = v * 3 + c.co[i];
  return v;
}

function setTwist(c: Cubie, twist: number): void {
  let parity = 0;
  let v = twist;
  for (let i = 6; i >= 0; i--) {
    const r = v % 3;
    c.co[i] = r;
    parity += r;
    v = (v / 3) | 0;
  }
  c.co[7] = (3 - (parity % 3)) % 3;
}

function getFlip(c: Cubie): number {
  let v = 0;
  for (let i = 0; i < 11; i++) v = (v << 1) | c.eo[i];
  return v;
}

function setFlip(c: Cubie, flip: number): void {
  let parity = 0;
  let v = flip;
  for (let i = 10; i >= 0; i--) {
    const r = v & 1;
    c.eo[i] = r;
    parity ^= r;
    v >>= 1;
  }
  c.eo[11] = parity;
}

// UD-slice エッジ (8, 9, 10, 11) の組合せインデックス (Solved = 0)
function getSlice(c: Cubie): number {
  let idx = 0;
  let k = 0;
  for (let i = 11; i >= 0; i--) {
    if (c.ep[i] >= 8) {
      idx += cnk(11 - i, k + 1);
      k++;
    }
  }
  return idx;
}

function setSlice(c: Cubie, slice: number): void {
  let idx = slice;
  let sliceEdge = 11;
  let otherEdge = 7;
  let k = 4;
  for (let i = 0; i < 12; i++) {
    const rem = 11 - i;
    const comb = cnk(rem, k);
    if (idx >= comb) {
      idx -= comb;
      c.ep[i] = sliceEdge--;
      k--;
    } else {
      c.ep[i] = otherEdge--;
    }
  }
}

function encodePerm(arr: Uint8Array, offset: number, len: number): number {
  let idx = 0;
  for (let i = len - 1; i >= 1; i--) {
    let cnt = 0;
    const vi = arr[offset + i];
    for (let j = i - 1; j >= 0; j--) {
      if (arr[offset + j] > vi) cnt++;
    }
    idx = (idx + cnt) * i;
  }
  return idx;
}

function decodePerm(arr: Uint8Array, offset: number, len: number, idx: number, baseVal: number): void {
  const used = new Uint8Array(len);
  const digits = new Uint8Array(len);
  let v = idx;
  for (let i = 1; i < len; i++) {
    digits[i] = v % (i + 1);
    v = (v / (i + 1)) | 0;
  }
  for (let i = len - 1; i >= 0; i--) {
    let skip = digits[i];
    let val = len - 1;
    while (val >= 0) {
      if (!used[val]) {
        if (skip === 0) break;
        skip--;
      }
      val--;
    }
    used[val] = 1;
    arr[offset + i] = baseVal + val;
  }
}

const getCPerm = (c: Cubie): number => encodePerm(c.cp, 0, 8);
const setCPerm = (c: Cubie, idx: number): void => decodePerm(c.cp, 0, 8, idx, 0);
const getEPerm = (c: Cubie): number => encodePerm(c.ep, 0, 8);
const setEPerm = (c: Cubie, idx: number): void => decodePerm(c.ep, 0, 8, idx, 0);
const getMPerm = (c: Cubie): number => encodePerm(c.ep, 8, 4);
const setMPerm = (c: Cubie, idx: number): void => decodePerm(c.ep, 8, 4, idx, 8);

// 8 ピース配列 (値 0..7) から U 層 4 ピース (0, 1, 2, 3) の位置・順序座標 (0..1679, Solved = 0) を計算
function encodeU4(arr: Uint8Array): number {
  let comb = 0;
  let k = 0;
  const sub = new Uint8Array(4);
  for (let i = 0; i < 8; i++) {
    const v = arr[i];
    if (v < 4) {
      comb += cnk(i, k + 1);
      sub[k++] = v;
    }
  }
  return comb * 24 + encodePerm(sub, 0, 4);
}

// ---------------------------------------------------------------------------
// 遷移テーブルとプルーニングテーブル（Phase B: 対称縮約 FSTPrun 4-bit + 多段キャッシュ）
// ---------------------------------------------------------------------------

interface Tables {
  twistMove: Uint16Array;      // [m * N_TWIST + t] 順（キャッシュ局所性最適化）
  twistMoveByT: Uint16Array;   // [t * 18 + m] 順
  twistConj: Uint16Array;      // [s * N_TWIST + t] 順
  flipMove: Uint16Array;
  sliceMove: Uint16Array;
  fsClass: Int32Array;         // [rawFS] -> (cls << 4) | s (phi_s(rawFS) = rep[cls])
  fsMove: Int32Array;          // [cls * 18 + m] -> (nextCls << 4) | s_step
  fsDist: Uint8Array;          // [cls] -> G1 への FlipSlice 下界 (64 KB, L1/L2 常駐)
  twistDist: Uint8Array;       // [t] -> G1 への Twist 下界 (2.2 KB, L1 常駐)
  sliceDist: Uint8Array;       // [sl] -> G1 への Slice 下界 (495 B, L1 常駐)
  sliceTwistPrun: Uint8Array;  // [slice * N_TWIST + twist] (1.08 MB)
  fstPrun: Uint8Array;         // 4-bit パック [cls * N_TWIST + conjTwist] (67.2 MiB, 距離 0..9 厳密)
  cpermMove18: Uint16Array;
  cpermMove10: Uint16Array;
  epermMove10: Uint16Array;
  mpermMove10: Uint8Array;
  cpermMpermPrun: Uint8Array;
  epermMpermPrun: Uint8Array;
  cpermMinDist: Uint8Array;    // [cp] -> min_mp cpermMpermPrun[cp, mp] (40 KB, ep 復元前カット用)
  // Phase C: 8 対称性縮約 + 12 ピース結合 Phase 2 テーブル（4-bit パック）
  cpermF2: Uint16Array;        // f2 (U<->D) 反転後の cperm
  epermF2: Uint16Array;        // f2 (U<->D) 反転後の eperm
  cpermToU4C: Uint16Array;     // cperm -> u4c (0..1679)
  epermToU4E: Uint16Array;     // eperm -> u4e (0..1679)
  u4cConj8: Uint16Array;       // [s * N_U4 + u4c] (s in 0..7)
  u4eConj8: Uint16Array;       // [s * N_U4 + u4e] (s in 0..7)
  cp8Class: Int32Array;        // [cperm] -> (cls << 3) | s
  ep8Class: Int32Array;        // [eperm] -> (cls << 3) | s
  cpermU4EPrun4: Uint8Array;   // 4-bit パック [cp8Cls * N_U4 + conjU4E] (約 4.36 MB, 距離 0..11 厳密)
  epermU4CPrun4: Uint8Array;   // 4-bit パック [ep8Cls * N_U4 + conjU4C] (約 4.36 MB, 距離 0..11 厳密)
}

function buildTables(): Tables {
  const tmp = createSolvedCubie();
  const out = createSolvedCubie();

  // Phase 1 基本遷移テーブル
  const twistMove = new Uint16Array(NUM_MOVES * N_TWIST);
  const twistMoveByT = new Uint16Array(N_TWIST * NUM_MOVES);
  const twistConj = new Uint16Array(16 * N_TWIST);
  for (let t = 0; t < N_TWIST; t++) {
    setTwist(tmp, t);
    for (let m = 0; m < NUM_MOVES; m++) {
      mulCubie(tmp, MOVE_CUBIES[m], out);
      const nt = getTwist(out);
      twistMove[m * N_TWIST + t] = nt;
      twistMoveByT[t * NUM_MOVES + m] = nt;
    }
    for (let s = 0; s < 16; s++) {
      twistConj[s * N_TWIST + t] = getTwist(conjugateCubie(tmp, s));
    }
  }

  const flipMove = new Uint16Array(N_FLIP * NUM_MOVES);
  const tmpF = createSolvedCubie();
  for (let f = 0; f < N_FLIP; f++) {
    setFlip(tmpF, f);
    for (let m = 0; m < NUM_MOVES; m++) {
      mulCubie(tmpF, MOVE_CUBIES[m], out);
      flipMove[f * NUM_MOVES + m] = getFlip(out);
    }
  }

  const sliceMove = new Uint16Array(N_SLICE * NUM_MOVES);
  const tmpS = createSolvedCubie();
  for (let sl = 0; sl < N_SLICE; sl++) {
    setSlice(tmpS, sl);
    for (let m = 0; m < NUM_MOVES; m++) {
      mulCubie(tmpS, MOVE_CUBIES[m], out);
      sliceMove[sl * NUM_MOVES + m] = getSlice(out);
    }
  }

  // 高速 FlipSlice 対称共役用テーブル（Slice の 16 対称性 + U4 奇数回転時の Flip 反転マスク）
  // sliceMask[sl] の bit e (0..11) はスロット e に UD-slice エッジ (8..11) があることを示す
  const sliceConj = new Uint16Array(N_SLICE * 16);
  const sliceU4FlipXor = new Uint16Array(N_SLICE);
  const flipSymPerm = new Uint16Array(N_FLIP * 16);
  const eoArr = new Uint8Array(12);
  const eoDst = new Uint8Array(12);
  for (let f = 0; f < N_FLIP; f++) {
    let v = f;
    let par = 0;
    for (let i = 10; i >= 0; i--) {
      const bit = v & 1;
      eoArr[i] = bit;
      par ^= bit;
      v >>= 1;
    }
    eoArr[11] = par;
    for (let s = 0; s < 16; s++) {
      const off = s * 12;
      for (let i = 0; i < 12; i++) eoDst[SYM_EDGE_DST[off + i]] = eoArr[i];
      let nf = 0;
      for (let i = 0; i < 11; i++) nf = (nf << 1) | eoDst[i];
      flipSymPerm[f * 16 + s] = nf;
    }
  }

  for (let sl = 0; sl < N_SLICE; sl++) {
    setSlice(tmpS, sl);
    // U4 奇数回転で共役すると「スロットが UD(0..7) かつエッジが Slice(8..11)」または
    // 「スロットが Slice(8..11) かつエッジが UD(0..7)」の位置の eo が反転する
    let xorBits = 0;
    for (let i = 0; i < 11; i++) {
      const inSliceSlot = i >= 8;
      const isSliceEdge = tmpS.ep[i] >= 8;
      if (inSliceSlot !== isSliceEdge) xorBits |= 1 << (10 - i);
    }
    sliceU4FlipXor[sl] = xorBits;

    for (let s = 0; s < 16; s++) {
      // slice はエッジ位置の集合のみで決まる
      const off = s * 12;
      let idx = 0;
      let k = 0;
      // 移動先スロット d に UD-slice エッジが入るかを判定
      let dstMask = 0;
      for (let i = 0; i < 12; i++) {
        if (tmpS.ep[i] >= 8) dstMask |= 1 << SYM_EDGE_DST[off + i];
      }
      for (let d = 11; d >= 0; d--) {
        if ((dstMask >>> d) & 1) {
          idx += cnk(11 - d, k + 1);
          k++;
        }
      }
      sliceConj[sl * 16 + s] = idx;
    }
  }

  // FlipSlice 対称計算の整合性自己検証（代表サンプルで conjugateCubie と厳密比較）
  for (const testSl of [0, 1, 77, 321, 494]) {
    for (const testFl of [0, 1, 513, 1365, 2047]) {
      setSlice(tmp, testSl);
      setFlip(tmp, testFl);
      for (let s = 0; s < 16; s++) {
        const conj = conjugateCubie(tmp, s);
        const expectedSl = getSlice(conj);
        const expectedFl = getFlip(conj);
        const fastSl = sliceConj[testSl * 16 + s];
        const fastFl = flipSymPerm[(SYM_IS_U4_ODD[s] ? (testFl ^ sliceU4FlipXor[testSl]) : testFl) * 16 + s];
        if (fastSl !== expectedSl || fastFl !== expectedFl) {
          throw new Error(`FlipSlice symmetry mismatch at sl=${testSl}, fl=${testFl}, s=${s}`);
        }
      }
    }
  }

  // FlipSlice 16 対称性縮約（64,430 クラス）を構築
  const fsClass = new Int32Array(N_RAW_FS).fill(-1);
  const fsRep = new Int32Array(N_FS_CLS);
  const fsSelfSym = new Uint16Array(N_FS_CLS);
  let clsCount = 0;
  for (let sl = 0; sl < N_SLICE; sl++) {
    const slOff = sl * 16;
    const u4Xor = sliceU4FlipXor[sl];
    for (let fl = 0; fl < N_FLIP; fl++) {
      const raw = sl * N_FLIP + fl;
      if (fsClass[raw] !== -1) continue;
      const cls = clsCount++;
      fsRep[cls] = raw;
      let selfMask = 0;
      const flXor = fl ^ u4Xor;
      for (let s = 0; s < 16; s++) {
        // cRaw = phi_s(raw) なので、phi_{inv(s)}(cRaw) = raw (代表元)
        const cSl = sliceConj[slOff + s];
        const cFl = flipSymPerm[(SYM_IS_U4_ODD[s] ? flXor : fl) * 16 + s];
        const cRaw = cSl * N_FLIP + cFl;
        if (cRaw === raw) {
          selfMask |= 1 << s;
        }
        if (fsClass[cRaw] === -1) {
          fsClass[cRaw] = (cls << 4) | SYM_INV[s];
        }
      }
      fsSelfSym[cls] = selfMask;
    }
  }
  if (clsCount !== N_FS_CLS) {
    throw new Error(`Expected ${N_FS_CLS} FlipSlice classes, got ${clsCount}`);
  }

  // FlipSlice クラス遷移表 fsMove[cls * 18 + m] = (nextCls << 4) | s_step
  const fsMove = new Int32Array(N_FS_CLS * NUM_MOVES);
  for (let cls = 0; cls < N_FS_CLS; cls++) {
    const raw = fsRep[cls];
    const sl = raw >>> 11;
    const fl = raw & 0x7ff;
    const slOff = sl * NUM_MOVES;
    const flOff = fl * NUM_MOVES;
    const dstOff = cls * NUM_MOVES;
    for (let m = 0; m < NUM_MOVES; m++) {
      const nRaw = sliceMove[slOff + m] * N_FLIP + flipMove[flOff + m];
      fsMove[dstOff + m] = fsClass[nRaw];
    }
  }

  // L1 キャッシュ常駐テーブル: twistDist (2.2 KB), fsDist (64 KB)
  const twistDist = new Uint8Array(N_TWIST).fill(0xff);
  {
    const q = new Int32Array(N_TWIST);
    let h = 0, t = 0;
    twistDist[0] = 0;
    q[t++] = 0;
    while (h < t) {
      const cur = q[h++];
      const d = twistDist[cur] + 1;
      const off = cur * NUM_MOVES;
      for (let m = 0; m < NUM_MOVES; m++) {
        const nxt = twistMoveByT[off + m];
        if (twistDist[nxt] === 0xff) {
          twistDist[nxt] = d;
          q[t++] = nxt;
        }
      }
    }
  }

  const sliceDist = new Uint8Array(N_SLICE).fill(0xff);
  {
    const q = new Int32Array(N_SLICE);
    let h = 0, t = 0;
    sliceDist[0] = 0;
    q[t++] = 0;
    while (h < t) {
      const cur = q[h++];
      const d = sliceDist[cur] + 1;
      const off = cur * NUM_MOVES;
      for (let m = 0; m < NUM_MOVES; m++) {
        const nxt = sliceMove[off + m];
        if (sliceDist[nxt] === 0xff) {
          sliceDist[nxt] = d;
          q[t++] = nxt;
        }
      }
    }
  }

  const fsDist = new Uint8Array(N_FS_CLS).fill(0xff);
  {
    const q = new Int32Array(N_FS_CLS);
    let h = 0, t = 0;
    fsDist[0] = 0;
    q[t++] = 0;
    while (h < t) {
      const cur = q[h++];
      const d = fsDist[cur] + 1;
      const off = cur * NUM_MOVES;
      for (let m = 0; m < NUM_MOVES; m++) {
        const nxt = fsMove[off + m] >>> 4;
        if (fsDist[nxt] === 0xff) {
          fsDist[nxt] = d;
          q[t++] = nxt;
        }
      }
    }
  }

  // 巨大 4-bit プルーニングテーブル FSTPrun（64,430 * 2,187 / 2 ≒ 67.2 MiB）
  // 初期値 10 (0xAA)、深さ 0..8 の部分 BFS により距離 0..9 を厳密記録・10 以上を 10 とする
  const totalFST = N_FS_CLS * N_TWIST;
  const fstPrun = new Uint8Array((totalFST + 1) >>> 1);
  fstPrun.fill(0xaa);
  fstPrun[0] = 0xa0; // index 0 (low nibble) = 0, index 1 (high nibble) = 10

  // 距離 0..5 は BFS キューで高速展開（合計約 40 万状態）
  const smallQueue = new Int32Array(600_000);
  let qHead = 0;
  let qTail = 0;
  smallQueue[qTail++] = 0;
  while (qHead < qTail) {
    const idx = smallQueue[qHead++];
    const curD = (fstPrun[idx >>> 1] >>> ((idx & 1) << 2)) & 0xf;
    if (curD >= 5) continue;
    const nxtD = curD + 1;
    const cls = (idx / N_TWIST) | 0;
    const tw = idx - cls * N_TWIST;
    const fsOff = cls * NUM_MOVES;
    const twOff = tw * NUM_MOVES;
    for (let m = 0; m < NUM_MOVES; m++) {
      const packed = fsMove[fsOff + m];
      const nc = packed >>> 4;
      const sym = packed & 15;
      const nt = twistConj[sym * N_TWIST + twistMoveByT[twOff + m]];
      const nIdx = nc * N_TWIST + nt;
      const byteIdx = nIdx >>> 1;
      const shift = (nIdx & 1) << 2;
      if (((fstPrun[byteIdx] >>> shift) & 0xf) !== 10) continue;
      fstPrun[byteIdx] = (fstPrun[byteIdx] & (0xf0 >>> shift)) | (nxtD << shift);
      if (nxtD < 5) smallQueue[qTail++] = nIdx;
      const ss = fsSelfSym[nc];
      if (ss > 1) {
        for (let s = 1; s < 16; s++) {
          if ((ss >>> s) & 1) {
            const nt2 = twistConj[s * N_TWIST + nt];
            const nIdx2 = nc * N_TWIST + nt2;
            const bi2 = nIdx2 >>> 1;
            const sh2 = (nIdx2 & 1) << 2;
            if (((fstPrun[bi2] >>> sh2) & 0xf) === 10) {
              fstPrun[bi2] = (fstPrun[bi2] & (0xf0 >>> sh2)) | (nxtD << sh2);
              if (nxtD < 5) smallQueue[qTail++] = nIdx2;
            }
          }
        }
      }
    }
  }

  // 距離 5, 6, 7, 8 はクラス単位のバッチ処理でキャッシュ局所性を最大化して距離 6..9 を構築
  const activeTwists = new Uint16Array(N_TWIST);
  for (let d = 5; d <= 8; d++) {
    const nxtD = d + 1;
    for (let cls = 0; cls < N_FS_CLS; cls++) {
      // fsDist[cls] > d ならこのクラスに距離 d の状態は存在しない
      if (fsDist[cls] > d) continue;
      const base = cls * N_TWIST;
      let cnt = 0;
      let t = 0;
      if ((base & 1) === 1) {
        if ((fstPrun[base >>> 1] >>> 4) === d) activeTwists[cnt++] = 0;
        t = 1;
      }
      let bi = (base + t) >>> 1;
      const limitT = N_TWIST - 1;
      while (t < limitT) {
        const b = fstPrun[bi++];
        if ((b & 0xf) === d) activeTwists[cnt++] = t;
        if ((b >>> 4) === d) activeTwists[cnt++] = t + 1;
        t += 2;
      }
      if (t < N_TWIST) {
        if ((fstPrun[bi] & 0xf) === d) activeTwists[cnt++] = t;
      }
      if (cnt === 0) continue;

      const fsOff = cls * NUM_MOVES;
      for (let m = 0; m < NUM_MOVES; m++) {
        const packed = fsMove[fsOff + m];
        const nc = packed >>> 4;
        const sym = packed & 15;
        const ncBase = nc * N_TWIST;
        const tmOff = m * N_TWIST;
        const tcOff = sym * N_TWIST;
        const ss = fsSelfSym[nc];

        if (ss === 1) {
          for (let i = 0; i < cnt; i++) {
            const nt = twistConj[tcOff + twistMove[tmOff + activeTwists[i]]];
            const nIdx = ncBase + nt;
            const bi = nIdx >>> 1;
            const b = fstPrun[bi];
            if ((nIdx & 1) === 0) {
              if ((b & 0x0f) === 10) fstPrun[bi] = (b & 0xf0) | nxtD;
            } else {
              if ((b & 0xf0) === 0xa0) fstPrun[bi] = (b & 0x0f) | (nxtD << 4);
            }
          }
        } else {
          for (let i = 0; i < cnt; i++) {
            const nt = twistConj[tcOff + twistMove[tmOff + activeTwists[i]]];
            const nIdx = ncBase + nt;
            const bi = nIdx >>> 1;
            const sh = (nIdx & 1) << 2;
            if (((fstPrun[bi] >>> sh) & 0xf) !== 10) continue;
            fstPrun[bi] = (fstPrun[bi] & (0xf0 >>> sh)) | (nxtD << sh);
            for (let s = 1; s < 16; s++) {
              if ((ss >>> s) & 1) {
                const nt2 = twistConj[s * N_TWIST + nt];
                const nIdx2 = ncBase + nt2;
                const bi2 = nIdx2 >>> 1;
                const sh2 = (nIdx2 & 1) << 2;
                if (((fstPrun[bi2] >>> sh2) & 0xf) === 10) {
                  fstPrun[bi2] = (fstPrun[bi2] & (0xf0 >>> sh2)) | (nxtD << sh2);
                }
              }
            }
          }
        }
      }
    }
  }

  // Phase 2 遷移テーブル
  const cpermMove18 = new Uint16Array(N_CPERM * NUM_MOVES);
  const cpermMove10 = new Uint16Array(N_CPERM * NUM_P2_MOVES);
  const tmpC = createSolvedCubie();
  for (let cp = 0; cp < N_CPERM; cp++) {
    setCPerm(tmpC, cp);
    for (let m = 0; m < NUM_MOVES; m++) {
      mulCubie(tmpC, MOVE_CUBIES[m], out);
      cpermMove18[cp * NUM_MOVES + m] = getCPerm(out);
    }
    for (let p2 = 0; p2 < NUM_P2_MOVES; p2++) {
      cpermMove10[cp * NUM_P2_MOVES + p2] = cpermMove18[cp * NUM_MOVES + P2_TO_ALL[p2]];
    }
  }

  const epermMove10 = new Uint16Array(N_EPERM * NUM_P2_MOVES);
  const tmpE = createSolvedCubie();
  for (let ep = 0; ep < N_EPERM; ep++) {
    setEPerm(tmpE, ep);
    for (let p2 = 0; p2 < NUM_P2_MOVES; p2++) {
      mulCubie(tmpE, MOVE_CUBIES[P2_TO_ALL[p2]], out);
      epermMove10[ep * NUM_P2_MOVES + p2] = getEPerm(out);
    }
  }

  const mpermMove10 = new Uint8Array(N_MPERM * NUM_P2_MOVES);
  const tmpM = createSolvedCubie();
  for (let mp = 0; mp < N_MPERM; mp++) {
    setMPerm(tmpM, mp);
    for (let p2 = 0; p2 < NUM_P2_MOVES; p2++) {
      mulCubie(tmpM, MOVE_CUBIES[P2_TO_ALL[p2]], out);
      mpermMove10[mp * NUM_P2_MOVES + p2] = getMPerm(out);
    }
  }

  // BFS 汎用ヘルパー（2次元テーブル）
  const build2DPrun = (
    n1: number,
    n2: number,
    move1: Uint16Array | Uint8Array,
    move2: Uint16Array | Uint8Array,
    numMoves: number,
  ): Uint8Array => {
    const total = n1 * n2;
    const dist = new Uint8Array(total).fill(0xff);
    const queue = new Int32Array(total);
    let head = 0;
    let tail = 0;
    dist[0] = 0;
    queue[tail++] = 0;
    while (head < tail) {
      const idx = queue[head++];
      const d = dist[idx] + 1;
      const a = (idx / n2) | 0;
      const b = idx - a * n2;
      const aOff = a * numMoves;
      const bOff = b * numMoves;
      for (let m = 0; m < numMoves; m++) {
        const na = move1[aOff + m];
        const nb = move2[bOff + m];
        const nIdx = na * n2 + nb;
        if (dist[nIdx] === 0xff) {
          dist[nIdx] = d;
          queue[tail++] = nIdx;
        }
      }
    }
    return dist;
  };

  const sliceTwistPrun = build2DPrun(N_SLICE, N_TWIST, sliceMove, twistMoveByT, NUM_MOVES);
  const cpermMpermPrun = build2DPrun(N_CPERM, N_MPERM, cpermMove10, mpermMove10, NUM_P2_MOVES);
  const epermMpermPrun = build2DPrun(N_EPERM, N_MPERM, epermMove10, mpermMove10, NUM_P2_MOVES);

  // cperm のみで決まる Phase 2 下界（tryPhase2 での ep 復元前フィルタ用）
  const cpermMinDist = new Uint8Array(N_CPERM);
  for (let cp = 0; cp < N_CPERM; cp++) {
    let mn = 255;
    const off = cp * N_MPERM;
    for (let mp = 0; mp < N_MPERM; mp++) {
      const v = cpermMpermPrun[off + mp];
      if (v < mn) mn = v;
    }
    cpermMinDist[cp] = mn;
  }

  // -------------------------------------------------------------------------
  // Phase C: 8 対称性縮約 (C_4v) による 12 ピース結合 Phase 2 テーブルの構築
  // -------------------------------------------------------------------------
  const cpermToU4C = new Uint16Array(N_CPERM);
  const epermToU4E = new Uint16Array(N_EPERM);
  const cpermF2 = new Uint16Array(N_CPERM);
  const epermF2 = new Uint16Array(N_EPERM);
  const cpConj8 = new Uint16Array(N_CPERM * 8);
  const epConj8 = new Uint16Array(N_EPERM * 8);

  const permBuf = new Uint8Array(8);
  const permDst = new Uint8Array(8);

  // 8 対称性 + f2 (s=8) の共役・U4 射影を一括構築
  for (let p = 0; p < N_CPERM; p++) {
    decodePerm(permBuf, 0, 8, p, 0);
    cpermToU4C[p] = encodeU4(permBuf);
    epermToU4E[p] = cpermToU4C[p]; // 8 ピース配列上の定義は同一

    // コーナー共役 (s = 0..7 および f2 = 8)
    for (let s = 0; s < 8; s++) {
      const off = s * 8;
      for (let i = 0; i < 8; i++) permDst[SYM_CORNER_DST[off + i]] = SYM_CORNER_DST[off + permBuf[i]];
      cpConj8[p * 8 + s] = encodePerm(permDst, 0, 8);
    }
    {
      const off = 8 * 8;
      for (let i = 0; i < 8; i++) permDst[SYM_CORNER_DST[off + i]] = SYM_CORNER_DST[off + permBuf[i]];
      cpermF2[p] = encodePerm(permDst, 0, 8);
    }

    // UD エッジ共役 (s = 0..7 および f2 = 8)
    for (let s = 0; s < 8; s++) {
      const off = s * 12;
      for (let i = 0; i < 8; i++) permDst[SYM_EDGE_DST[off + i]] = SYM_EDGE_DST[off + permBuf[i]];
      epConj8[p * 8 + s] = encodePerm(permDst, 0, 8);
    }
    {
      const off = 8 * 12;
      for (let i = 0; i < 8; i++) permDst[SYM_EDGE_DST[off + i]] = SYM_EDGE_DST[off + permBuf[i]];
      epermF2[p] = encodePerm(permDst, 0, 8);
    }
  }

  // 8 対称性および f2 共役の整合性を代表サンプルで自己検証
  for (const tp of [0, 1, 1234, 25000, 40319]) {
    setCPerm(tmpC, tp);
    setEPerm(tmpC, tp);
    for (const s of [0, 1, 2, 5, 7, 8]) {
      const conj = conjugateCubie(tmpC, s);
      const expC = getCPerm(conj);
      const expE = getEPerm(conj);
      const fastC = s === 8 ? cpermF2[tp] : cpConj8[tp * 8 + s];
      const fastE = s === 8 ? epermF2[tp] : epConj8[tp * 8 + s];
      if (fastC !== expC || fastE !== expE) {
        throw new Error(`Phase 2 symmetry mismatch at p=${tp}, s=${s}`);
      }
    }
  }

  // U4C / U4E の 10 手遷移表および 8 対称共役表
  const u4cMove10 = new Uint16Array(NUM_P2_MOVES * N_U4);
  const u4eMove10 = new Uint16Array(NUM_P2_MOVES * N_U4);
  const u4cConj8 = new Uint16Array(8 * N_U4);
  const u4eConj8 = new Uint16Array(8 * N_U4);
  const u4Seen = new Uint8Array(N_U4);
  for (let p = 0; p < N_CPERM; p++) {
    const u4 = cpermToU4C[p];
    if (u4Seen[u4]) continue;
    u4Seen[u4] = 1;
    const pOff = p * NUM_P2_MOVES;
    for (let m = 0; m < NUM_P2_MOVES; m++) {
      u4cMove10[m * N_U4 + u4] = cpermToU4C[cpermMove10[pOff + m]];
      u4eMove10[m * N_U4 + u4] = epermToU4E[epermMove10[pOff + m]];
    }
    const cOff = p * 8;
    for (let s = 0; s < 8; s++) {
      u4cConj8[s * N_U4 + u4] = cpermToU4C[cpConj8[cOff + s]];
      u4eConj8[s * N_U4 + u4] = epermToU4E[epConj8[cOff + s]];
    }
  }

  // 8 対称性 (C_4v) 縮約テーブル構築ヘルパー
  const buildPermSym8 = (
    conj8: Uint16Array,
    move10: Uint16Array,
  ): {
    clsCount: number;
    permClass: Int32Array;
    clsMove10: Int32Array;
    clsSelfSym: Uint8Array;
  } => {
    const permClass = new Int32Array(N_CPERM).fill(-1);
    const reps: number[] = [];
    const selfSyms: number[] = [];
    for (let p = 0; p < N_CPERM; p++) {
      if (permClass[p] !== -1) continue;
      const cls = reps.length;
      reps.push(p);
      let ss = 0;
      const off = p * 8;
      for (let s = 0; s < 8; s++) {
        const cp = conj8[off + s];
        if (cp === p) ss |= 1 << s;
        if (permClass[cp] === -1) {
          permClass[cp] = (cls << 3) | SYM_INV[s];
        }
      }
      selfSyms.push(ss);
    }
    const clsCount = reps.length;
    const clsMove10 = new Int32Array(clsCount * NUM_P2_MOVES);
    for (let cls = 0; cls < clsCount; cls++) {
      const rep = reps[cls];
      const rOff = rep * NUM_P2_MOVES;
      const dstOff = cls * NUM_P2_MOVES;
      for (let m = 0; m < NUM_P2_MOVES; m++) {
        clsMove10[dstOff + m] = permClass[move10[rOff + m]];
      }
    }
    return {
      clsCount,
      permClass,
      clsMove10,
      clsSelfSym: Uint8Array.from(selfSyms),
    };
  };

  const cp8 = buildPermSym8(cpConj8, cpermMove10);
  const ep8 = buildPermSym8(epConj8, epermMove10);

  // 12 ピース結合 4-bit プルーニングテーブルのバッチ BFS 構築（距離 0..10 厳密、11 以上を 11）
  const build12PiecePrun4 = (
    clsCount: number,
    clsMove10: Int32Array,
    clsSelfSym: Uint8Array,
    u4Move10: Uint16Array,
    u4Conj8: Uint16Array,
  ): Uint8Array => {
    const total = clsCount * N_U4;
    const prun = new Uint8Array((total + 1) >>> 1);
    prun.fill(0xbb); // 初期値 11
    prun[0] = 0xb0;  // index 0 = 0

    // 距離 0..5 は BFS キューで高速展開
    const q = new Int32Array(250_000);
    let qh = 0, qt = 0;
    q[qt++] = 0;
    while (qh < qt) {
      const idx = q[qh++];
      const d = (prun[idx >>> 1] >>> ((idx & 1) << 2)) & 0xf;
      if (d >= 5) continue;
      const nd = d + 1;
      const cls = (idx / N_U4) | 0;
      const u4 = idx - cls * N_U4;
      const cOff = cls * NUM_P2_MOVES;
      for (let m = 0; m < NUM_P2_MOVES; m++) {
        const packed = clsMove10[cOff + m];
        const nc = packed >>> 3;
        const sym = packed & 7;
        const nu4 = u4Conj8[sym * N_U4 + u4Move10[m * N_U4 + u4]];
        const nIdx = nc * N_U4 + nu4;
        const bi = nIdx >>> 1;
        const sh = (nIdx & 1) << 2;
        if (((prun[bi] >>> sh) & 0xf) !== 11) continue;
        prun[bi] = (prun[bi] & (0xf0 >>> sh)) | (nd << sh);
        if (nd < 5) q[qt++] = nIdx;
        const ss = clsSelfSym[nc];
        if (ss > 1) {
          for (let s = 1; s < 8; s++) {
            if ((ss >>> s) & 1) {
              const nu42 = u4Conj8[s * N_U4 + nu4];
              const nIdx2 = nc * N_U4 + nu42;
              const bi2 = nIdx2 >>> 1;
              const sh2 = (nIdx2 & 1) << 2;
              if (((prun[bi2] >>> sh2) & 0xf) === 11) {
                prun[bi2] = (prun[bi2] & (0xf0 >>> sh2)) | (nd << sh2);
                if (nd < 5) q[qt++] = nIdx2;
              }
            }
          }
        }
      }
    }

    // 距離 5..9 をクラス単位バッチ BFS で展開（距離 6..10 を厳密記録）
    const activeU4 = new Uint16Array(N_U4);
    for (let d = 5; d <= 9; d++) {
      const nd = d + 1;
      for (let cls = 0; cls < clsCount; cls++) {
        const base = cls * N_U4;
        let cnt = 0;
        for (let u = 0; u < N_U4; u++) {
          const idx = base + u;
          if (((prun[idx >>> 1] >>> ((idx & 1) << 2)) & 0xf) === d) {
            activeU4[cnt++] = u;
          }
        }
        if (cnt === 0) continue;

        const cOff = cls * NUM_P2_MOVES;
        for (let m = 0; m < NUM_P2_MOVES; m++) {
          const packed = clsMove10[cOff + m];
          const nc = packed >>> 3;
          const sym = packed & 7;
          const ncBase = nc * N_U4;
          const umOff = m * N_U4;
          const ucOff = sym * N_U4;
          const ss = clsSelfSym[nc];
          if (ss === 1) {
            for (let i = 0; i < cnt; i++) {
              const nu4 = u4Conj8[ucOff + u4Move10[umOff + activeU4[i]]];
              const nIdx = ncBase + nu4;
              const bi = nIdx >>> 1;
              const b = prun[bi];
              if ((nIdx & 1) === 0) {
                if ((b & 0x0f) === 11) prun[bi] = (b & 0xf0) | nd;
              } else {
                if ((b & 0xf0) === 0xb0) prun[bi] = (b & 0x0f) | (nd << 4);
              }
            }
          } else {
            for (let i = 0; i < cnt; i++) {
              const nu4 = u4Conj8[ucOff + u4Move10[umOff + activeU4[i]]];
              const nIdx = ncBase + nu4;
              const bi = nIdx >>> 1;
              const sh = (nIdx & 1) << 2;
              if (((prun[bi] >>> sh) & 0xf) !== 11) continue;
              prun[bi] = (prun[bi] & (0xf0 >>> sh)) | (nd << sh);
              for (let s = 1; s < 8; s++) {
                if ((ss >>> s) & 1) {
                  const nu42 = u4Conj8[s * N_U4 + nu4];
                  const nIdx2 = ncBase + nu42;
                  const bi2 = nIdx2 >>> 1;
                  const sh2 = (nIdx2 & 1) << 2;
                  if (((prun[bi2] >>> sh2) & 0xf) === 11) {
                    prun[bi2] = (prun[bi2] & (0xf0 >>> sh2)) | (nd << sh2);
                  }
                }
              }
            }
          }
        }
      }
    }
    return prun;
  };

  const cpermU4EPrun4 = build12PiecePrun4(cp8.clsCount, cp8.clsMove10, cp8.clsSelfSym, u4eMove10, u4eConj8);
  const epermU4CPrun4 = build12PiecePrun4(ep8.clsCount, ep8.clsMove10, ep8.clsSelfSym, u4cMove10, u4cConj8);

  return {
    twistMove,
    twistMoveByT,
    twistConj,
    flipMove,
    sliceMove,
    fsClass,
    fsMove,
    fsDist,
    twistDist,
    sliceDist,
    sliceTwistPrun,
    fstPrun,
    cpermMove18,
    cpermMove10,
    epermMove10,
    mpermMove10,
    cpermMpermPrun,
    epermMpermPrun,
    cpermMinDist,
    cpermF2,
    epermF2,
    cpermToU4C,
    epermToU4E,
    u4cConj8,
    u4eConj8,
    cp8Class: cp8.permClass,
    ep8Class: ep8.permClass,
    cpermU4EPrun4,
    epermU4CPrun4,
  };
}

// ---------------------------------------------------------------------------
// 探索エンジン（Phase D: 54 ビュー階層探索 + 遅延 ep/cp 復元 + 10 問動的ノード予算配分）
// ---------------------------------------------------------------------------

// 同一面の連続・可換面の順序制約（D の後に U、L の後に R、B の後に F を禁止）
function canFollowFace(prevFace: number, nextFace: number): boolean {
  if (prevFace < 0) return true;
  if (nextFace === prevFace) return false;
  if (prevFace >= 3 && nextFace === prevFace - 3) return false;
  return true;
}

// 18手の手順縮約（同面の結合・相殺、および可換な対面を跨いだ同面結合に対応）
function simplifyMoves(moves: number[]): number[] {
  const st = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i < st.length; i++) {
      const f1 = (st[i] / 3) | 0;
      const opp = f1 < 3 ? f1 + 3 : f1 - 3;
      // 可換な対面 (opp) を跨いで次の同面 (f1) を探す
      for (let j = i + 1; j < st.length; j++) {
        const f2 = (st[j] / 3) | 0;
        if (f2 === f1) {
          const p = ((st[i] % 3) + 1 + (st[j] % 3) + 1) % 4;
          st.splice(j, 1);
          if (p === 0) {
            st.splice(i, 1);
          } else {
            st[i] = f1 * 3 + (p - 1);
          }
          changed = true;
          break;
        }
        if (f2 !== opp) break;
      }
      if (changed) break;
    }
  }
  return st;
}

// 解がキューブを正しく揃えるか自己検証
function verifySolution(initial: Cubie, moves: number[]): boolean {
  const c = cloneCubie(initial);
  const next = createSolvedCubie();
  for (const m of moves) {
    mulCubie(c, MOVE_CUBIES[m], next);
    c.cp.set(next.cp);
    c.co.set(next.co);
    c.ep.set(next.ep);
    c.eo.set(next.eo);
  }
  return isCubieSolved(c);
}

// 探索制御パラメータ（完全決定的・時刻/乱数不使用・展開ノードベース）
const TOTAL_NODE_BUDGET = 40_000_000;
const INITIAL_NODES_PER_CUBE = 350_000;
const SLICE_NODES = 180_000;

// 現在の最良手数に応じた予算配分重み（長いキューブほど優先的に短縮）
function lengthWeight(bestLen: number): number {
  if (bestLen <= 14) return 0; // par は 14..16 のため 14 手以下は確定 1,000 点満点
  if (bestLen === 15) return 1;
  if (bestLen === 16) return 3;
  if (bestLen === 17) return 8;
  if (bestLen === 18) return 16;
  if (bestLen === 19) return 28;
  return 44;
}

// 多段左掛け Pre-move 階層スケジュール (preLen = 0..5, minD1..maxD1 の 1 パス範囲統合)
interface TierSpec {
  preLen: number;
  minD1: number;
  maxD1: number;
}

const TIERS: readonly TierSpec[] = [
  // 極浅・一瞬（合計数万ノード）
  { preLen: 0, minD1: 0, maxD1: 10 },
  { preLen: 1, minD1: 0, maxD1: 10 },
  { preLen: 2, minD1: 0, maxD1: 8 },
  { preLen: 3, minD1: 0, maxD1: 7 },
  { preLen: 4, minD1: 0, maxD1: 6 },
  // 中規模帯（10万〜60万ノード/Tier: 解中央に G1 を持つ 15〜16 手解を量産）
  { preLen: 0, minD1: 11, maxD1: 11 },
  { preLen: 1, minD1: 11, maxD1: 11 },
  { preLen: 2, minD1: 9, maxD1: 9 },
  { preLen: 3, minD1: 8, maxD1: 8 },
  { preLen: 4, minD1: 7, maxD1: 7 },
  { preLen: 5, minD1: 0, maxD1: 6 },
  // 本格深掘り帯（高多様性な多段 Pre-move を優先配置）
  { preLen: 0, minD1: 12, maxD1: 12 },
  { preLen: 2, minD1: 10, maxD1: 10 },
  { preLen: 3, minD1: 9, maxD1: 9 },
  { preLen: 4, minD1: 8, maxD1: 8 },
  { preLen: 1, minD1: 12, maxD1: 12 },
  // 最深帯（18〜19 手が残った超難問向け）
  { preLen: 2, minD1: 11, maxD1: 11 },
  { preLen: 5, minD1: 7, maxD1: 7 },
  { preLen: 0, minD1: 13, maxD1: 13 },
  { preLen: 3, minD1: 10, maxD1: 10 },
  { preLen: 4, minD1: 9, maxD1: 9 },
  { preLen: 1, minD1: 13, maxD1: 13 },
];

// 左掛け専用インライン乗算 dst = mCubie * cur
function mulLeftFast(mCubie: Cubie, cur: Cubie, dst: Cubie): void {
  const mco = mCubie.co, mcp = mCubie.cp;
  const cco = cur.co, ccp = cur.cp;
  const dco = dst.co, dcp = dst.cp;
  for (let i = 0; i < 8; i++) {
    const src = ccp[i];
    dcp[i] = mcp[src];
    let o = mco[src] + cco[i];
    if (o >= 3) o -= 3;
    dco[i] = o;
  }
  const mep = mCubie.ep, meo = mCubie.eo;
  const cep = cur.ep, ceo = cur.eo;
  const dep = dst.ep, deo = dst.eo;
  for (let i = 0; i < 12; i++) {
    const src = cep[i];
    dep[i] = mep[src];
    deo[i] = meo[src] ^ ceo[i];
  }
}

interface BaseView {
  sym: number;
  inverse: boolean;
  cubie: Cubie;
}

interface CubeSearchState {
  id: string;
  initial: Cubie;
  bases: BaseView[]; // 6 基本ビュー (3 軸 × 順/逆)
  bestMoves: number[] | null;
  bestLen: number;
  spentNodes: number;
  done: boolean;
  // 階層スケジュール進捗カーソル（無損失中断・再開用）
  tierIdx: number;
  bucketIdx: number;
  subRootIdx: number;
}

function createCubeSearchState(id: string, initial: Cubie): CubeSearchState {
  if (isCubieSolved(initial)) {
    return {
      id,
      initial,
      bases: [],
      bestMoves: [],
      bestLen: 0,
      spentNodes: 0,
      done: true,
      tierIdx: TIERS.length,
      bucketIdx: 0,
      subRootIdx: 0,
    };
  }
  const invInitial = invertCubie(initial);
  const bases: BaseView[] = [];
  for (const sym of [0, 16, 32]) {
    for (const inverse of [false, true]) {
      bases.push({ sym, inverse, cubie: conjugateCubie(inverse ? invInitial : initial, sym) });
    }
  }
  return {
    id,
    initial,
    bases,
    bestMoves: null,
    bestLen: 99,
    spentNodes: 0,
    done: false,
    tierIdx: 0,
    bucketIdx: 0,
    subRootIdx: 0,
  };
}

// 10 問共通の探索コンテキスト（ワーク配列を再利用して GC 負荷をゼロに抑える）
class SearchEngine {
  private tbl: Tables;
  private p1Moves = new Int32Array(24);
  private p2Moves = new Int32Array(24);
  private preMoves = new Int32Array(8);
  private curPreLen = 0;
  private curSym = 0;
  private curInverse = false;
  private curEp0 = new Uint8Array(12);
  private curCperm0 = 0;

  private epWorkA = new Uint8Array(12);
  private epWorkB = new Uint8Array(12);
  private cubieBufs: Cubie[] = [];
  private sliceLimit = 0;
  private curState!: CubeSearchState;

  constructor(tbl: Tables) {
    this.tbl = tbl;
    for (let i = 0; i < 8; i++) this.cubieBufs.push(createSolvedCubie());
  }

  // Phase 2 の下界関数（従来の MPerm 2 表 + 12 ピース結合 4 通りの最大値）
  private p2LowerBound(cp: number, ep: number, mp: number, limit: number): number {
    const t = this.tbl;
    let h = t.cpermMpermPrun[cp * N_MPERM + mp];
    if (h > limit) return h;
    const h2 = t.epermMpermPrun[ep * N_MPERM + mp];
    if (h2 > h) {
      h = h2;
      if (h > limit) return h;
    }

    const cpPack = t.cp8Class[cp];
    const idx1 = (cpPack >>> 3) * N_U4 + t.u4eConj8[(cpPack & 7) * N_U4 + t.epermToU4E[ep]];
    const h3 = (t.cpermU4EPrun4[idx1 >>> 1] >>> ((idx1 & 1) << 2)) & 0xf;
    if (h3 > h) {
      h = h3;
      if (h > limit) return h;
    }

    const epPack = t.ep8Class[ep];
    const idx2 = (epPack >>> 3) * N_U4 + t.u4cConj8[(epPack & 7) * N_U4 + t.cpermToU4C[cp]];
    const h4 = (t.epermU4CPrun4[idx2 >>> 1] >>> ((idx2 & 1) << 2)) & 0xf;
    if (h4 > h) {
      h = h4;
      if (h > limit) return h;
    }

    const cpF = t.cpermF2[cp];
    const epF = t.epermF2[ep];
    const cpFPack = t.cp8Class[cpF];
    const idx3 = (cpFPack >>> 3) * N_U4 + t.u4eConj8[(cpFPack & 7) * N_U4 + t.epermToU4E[epF]];
    const h5 = (t.cpermU4EPrun4[idx3 >>> 1] >>> ((idx3 & 1) << 2)) & 0xf;
    if (h5 > h) {
      h = h5;
      if (h > limit) return h;
    }

    const epFPack = t.ep8Class[epF];
    const idx4 = (epFPack >>> 3) * N_U4 + t.u4cConj8[(epFPack & 7) * N_U4 + t.cpermToU4C[cpF]];
    const h6 = (t.epermU4CPrun4[idx4 >>> 1] >>> ((idx4 & 1) << 2)) & 0xf;
    if (h6 > h) h = h6;
    return h;
  }

  private searchP2(cp: number, ep: number, mp: number, rem: number, prevFace: number, depth2: number): boolean {
    if (rem === 0) {
      return cp === 0 && ep === 0 && mp === 0;
    }
    if (this.p2LowerBound(cp, ep, mp, rem) > rem) return false;

    const t = this.tbl;
    const cpOff = cp * NUM_P2_MOVES;
    const epOff = ep * NUM_P2_MOVES;
    const mpOff = mp * NUM_P2_MOVES;
    const st = this.curState;
    for (let i = 0; i < NUM_P2_MOVES; i++) {
      const allM = P2_TO_ALL[i];
      const f = (allM / 3) | 0;
      if (depth2 === 0) {
        if (f === prevFace) continue;
      } else if (!canFollowFace(prevFace, f)) {
        continue;
      }
      st.spentNodes++;
      this.p2Moves[depth2] = allM;
      if (this.searchP2(t.cpermMove10[cpOff + i], t.epermMove10[epOff + i], t.mpermMove10[mpOff + i], rem - 1, f, depth2 + 1)) {
        return true;
      }
      if (st.spentNodes >= this.sliceLimit && st.bestMoves !== null) return false;
    }
    return false;
  }

  private decodeSolution(d1: number, d2: number): number[] {
    const seq: number[] = [];
    for (let i = 0; i < d1; i++) seq.push(this.p1Moves[i]);
    for (let i = 0; i < d2; i++) seq.push(this.p2Moves[i]);
    for (let i = 0; i < this.curPreLen; i++) seq.push(this.preMoves[i]);

    const invS = SYM_INV[this.curSym];
    const mapped = new Array<number>(seq.length);
    for (let i = 0; i < seq.length; i++) {
      mapped[i] = SYM_MOVE[invS * 18 + seq[i]];
    }
    if (this.curInverse) {
      mapped.reverse();
      for (let i = 0; i < mapped.length; i++) mapped[i] = invertMove(mapped[i]);
    }
    return simplifyMoves(mapped);
  }

  // Phase 1 の葉（G1 到達時）のみ cp と ep を遅延復元して Phase 2 を起動
  private tryPhase2(d1: number): void {
    const st = this.curState;
    const maxD2 = st.bestLen - 1 - d1 - this.curPreLen;
    if (maxD2 < 0) return;

    const t = this.tbl;
    let cp = this.curCperm0;
    for (let i = 0; i < d1; i++) {
      cp = t.cpermMove18[cp * NUM_MOVES + this.p1Moves[i]];
    }
    if (t.cpermMinDist[cp] > maxD2) return;

    let srcEp = this.epWorkA;
    let dstEp = this.epWorkB;
    srcEp.set(this.curEp0);
    for (let i = 0; i < d1; i++) {
      const moveEp = MOVE_CUBIES[this.p1Moves[i]].ep;
      for (let e = 0; e < 12; e++) dstEp[e] = srcEp[moveEp[e]];
      const tmp = srcEp;
      srcEp = dstEp;
      dstEp = tmp;
    }

    const ep = encodePerm(srcEp, 0, 8);
    const mp = encodePerm(srcEp, 8, 4);
    const minP2 = this.p2LowerBound(cp, ep, mp, maxD2);
    if (minP2 > maxD2) return;

    const lastFace = d1 > 0 ? (this.p1Moves[d1 - 1] / 3) | 0 : -1;
    for (let d2 = minP2; d2 <= maxD2; d2++) {
      if (this.searchP2(cp, ep, mp, d2, lastFace, 0)) {
        const cand = this.decodeSolution(d1, d2);
        if (cand.length < st.bestLen && verifySolution(st.initial, cand)) {
          st.bestLen = cand.length;
          st.bestMoves = cand;
          if (st.bestLen <= 14) {
            st.done = true;
          }
        }
        break;
      }
      if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) return;
    }
  }

  private searchP1(
    fsCls: number,
    fsSym: number,
    twist: number,
    slice: number,
    rem: number,
    prevFace: number,
    depth1: number,
  ): void {
    const st = this.curState;
    if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) return;
    st.spentNodes++;

    const t = this.tbl;
    const tOff = twist * NUM_MOVES;
    const fsOff = fsCls * NUM_MOVES;
    const symMOff = fsSym * NUM_MOVES;

    if (rem === 1) {
      for (let i = 0; i < 8; i++) {
        const m = NON_G1_MOVES[i];
        const f = (m / 3) | 0;
        if (!canFollowFace(prevFace, f)) continue;
        if (t.twistMoveByT[tOff + m] !== 0) continue;
        if ((t.fsMove[fsOff + SYM_MOVE[symMOff + m]] >>> 4) !== 0) continue;
        this.p1Moves[depth1] = m;
        this.tryPhase2(depth1 + 1);
        if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) return;
        if (depth1 + 1 + this.curPreLen >= st.bestLen) return;
      }
      return;
    }

    const sOff = slice * NUM_MOVES;
    const nrem = rem - 1;
    const twistMoveByT = t.twistMoveByT;
    const twistDist = t.twistDist;
    const fsDist = t.fsDist;
    const sliceMove = t.sliceMove;
    const sliceTwistPrun = t.sliceTwistPrun;
    const fstPrun = t.fstPrun;
    const twistConj = t.twistConj;
    const fsMove = t.fsMove;

    for (let m = 0; m < NUM_MOVES; m++) {
      const f = (m / 3) | 0;
      if (!canFollowFace(prevFace, f)) continue;
      const nt = twistMoveByT[tOff + m];
      if (nrem <= 6 && twistDist[nt] > nrem) continue;
      const mappedM = SYM_MOVE[symMOff + m];
      const packed = fsMove[fsOff + mappedM];
      const nc = packed >>> 4;
      if (nrem <= 8 && fsDist[nc] > nrem) continue;
      const nsl = sliceMove[sOff + m];
      if (nrem <= 9 && sliceTwistPrun[nsl * N_TWIST + nt] > nrem) continue;
      const ns = SYM_MUL16[(packed & 15) * 16 + fsSym];
      if (nrem <= 9) {
        const fstIdx = nc * N_TWIST + twistConj[ns * N_TWIST + nt];
        if (((fstPrun[fstIdx >>> 1] >>> ((fstIdx & 1) << 2)) & 0xf) > nrem) continue;
      }

      this.p1Moves[depth1] = m;
      this.searchP1(nc, ns, nt, nsl, nrem, f, depth1 + 1);
      if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) return;
      if (depth1 + rem + this.curPreLen >= st.bestLen) return;
    }
  }

  // 最内層ゼロコピー判定を通過したごく少数のビューに対して minD1..maxD1 の探索を実行
  private runFilteredViewRange(
    mInner: number,
    curC: Cubie,
    cls: number,
    fsSym: number,
    tw: number,
    sl: number,
    h0: number,
    minD1: number,
    maxD1: number,
  ): void {
    const st = this.curState;
    const startD1 = h0 > minD1 ? h0 : minD1;
    const endD1 = maxD1 < st.bestLen - 1 - this.curPreLen ? maxD1 : st.bestLen - 1 - this.curPreLen;
    if (startD1 > endD1) return;

    const dstC = this.cubieBufs[0];
    mulLeftFast(MOVE_CUBIES[mInner], curC, dstC);
    this.curEp0.set(dstC.ep);
    this.curCperm0 = getCPerm(dstC);
    this.preMoves[0] = mInner;

    for (let d1 = startD1; d1 <= endD1; d1++) {
      if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) return;
      if (d1 + this.curPreLen >= st.bestLen) return;
      if (d1 === 0) {
        if (cls === 0 && tw === 0) this.tryPhase2(0);
      } else {
        this.searchP1(cls, fsSym, tw, sl, d1, -1, 0);
      }
    }
  }

  // preLen = 0 または 1 の単一ビューを 2 手展開カーソル (subRootIdx) 付きで実行
  private runViewWithSubCursor(st: CubeSearchState, c: Cubie, d1: number, addNodes: number): boolean {
    if (d1 + this.curPreLen >= st.bestLen) return true;
    const t = this.tbl;
    const tw = getTwist(c);
    if (d1 <= 6 && t.twistDist[tw] > d1) return true;
    const sl = getSlice(c);
    const fl = getFlip(c);
    const pk = t.fsClass[sl * N_FLIP + fl];
    const cls = pk >>> 4;
    if (d1 <= 8 && t.fsDist[cls] > d1) return true;
    if (d1 <= 9 && t.sliceTwistPrun[sl * N_TWIST + tw] > d1) return true;
    const fsSym = pk & 15;
    if (d1 <= 9) {
      const idx = cls * N_TWIST + t.twistConj[fsSym * N_TWIST + tw];
      if (((t.fstPrun[idx >>> 1] >>> ((idx & 1) << 2)) & 0xf) > d1) return true;
    }

    this.curEp0.set(c.ep);
    this.curCperm0 = getCPerm(c);

    if (d1 === 0) {
      if (cls === 0 && tw === 0) this.tryPhase2(0);
      return true;
    }
    if (d1 <= 2) {
      this.searchP1(cls, fsSym, tw, sl, d1, -1, 0);
      return true;
    }

    const tOff0 = tw * NUM_MOVES;
    const sOff0 = sl * NUM_MOVES;
    const fsOff0 = cls * NUM_MOVES;
    const symMOff0 = fsSym * NUM_MOVES;
    const nrem1 = d1 - 1;
    const nrem2 = d1 - 2;
    let rIdx = st.subRootIdx;

    while (rIdx < 324) {
      if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) break;
      if (d1 + this.curPreLen >= st.bestLen) { rIdx = 324; break; }
      const m0 = (rIdx / NUM_MOVES) | 0;
      const m1 = rIdx - m0 * NUM_MOVES;
      const f0 = (m0 / 3) | 0;
      const f1 = (m1 / 3) | 0;
      if (!canFollowFace(f0, f1)) { rIdx++; continue; }

      const nt1 = t.twistMoveByT[tOff0 + m0];
      if (nrem1 <= 6 && t.twistDist[nt1] > nrem1) { rIdx = (m0 + 1) * 18; continue; }
      const pk1 = t.fsMove[fsOff0 + SYM_MOVE[symMOff0 + m0]];
      const nc1 = pk1 >>> 4;
      if (nrem1 <= 8 && t.fsDist[nc1] > nrem1) { rIdx = (m0 + 1) * 18; continue; }
      const nsl1 = t.sliceMove[sOff0 + m0];
      if (nrem1 <= 9 && t.sliceTwistPrun[nsl1 * N_TWIST + nt1] > nrem1) { rIdx = (m0 + 1) * 18; continue; }
      const ns1 = SYM_MUL16[(pk1 & 15) * 16 + fsSym];
      if (nrem1 <= 9) {
        const i1 = nc1 * N_TWIST + t.twistConj[ns1 * N_TWIST + nt1];
        if (((t.fstPrun[i1 >>> 1] >>> ((i1 & 1) << 2)) & 0xf) > nrem1) { rIdx = (m0 + 1) * 18; continue; }
      }

      const nt2 = t.twistMoveByT[nt1 * NUM_MOVES + m1];
      if (nrem2 > 6 || t.twistDist[nt2] <= nrem2) {
        const pk2 = t.fsMove[nc1 * NUM_MOVES + SYM_MOVE[ns1 * NUM_MOVES + m1]];
        const nc2 = pk2 >>> 4;
        if (nrem2 > 8 || t.fsDist[nc2] <= nrem2) {
          const nsl2 = t.sliceMove[nsl1 * NUM_MOVES + m1];
          if (nrem2 > 9 || t.sliceTwistPrun[nsl2 * N_TWIST + nt2] <= nrem2) {
            const ns2 = SYM_MUL16[(pk2 & 15) * 16 + ns1];
            let ok2 = true;
            if (nrem2 <= 9) {
              const i2 = nc2 * N_TWIST + t.twistConj[ns2 * N_TWIST + nt2];
              if (((t.fstPrun[i2 >>> 1] >>> ((i2 & 1) << 2)) & 0xf) > nrem2) ok2 = false;
            }
            if (ok2) {
              this.p1Moves[0] = m0;
              this.p1Moves[1] = m1;
              const prev = st.spentNodes;
              this.searchP1(nc2, ns2, nt2, nsl2, nrem2, f1, 2);
              if (st.spentNodes >= this.sliceLimit && st.bestMoves !== null && !st.done) {
                if (st.spentNodes - prev >= (addNodes >>> 1)) rIdx++;
                break;
              }
            }
          }
        }
      }
      rIdx++;
    }
    st.subRootIdx = rIdx;
    return rIdx >= 324;
  }

  // 再帰的に残り idx..0 の左掛け Pre-move を展開
  // 最内層 idx === 0 (G1 外 8 手) はゼロコピー・レジスタ直計算で tw/sl/fl/h0 を算出し、通過ビューのみ Cubie 構築
  private enumInnerPre(idx: number, prevOuterFace: number, curC: Cubie, minD1: number, maxD1: number): void {
    const st = this.curState;
    if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) return;
    const effMaxD1 = maxD1 < st.bestLen - 1 - this.curPreLen ? maxD1 : st.bestLen - 1 - this.curPreLen;
    if (minD1 > effMaxD1) return;

    if (idx === 0) {
      const t = this.tbl;
      const ccp = curC.cp, cco = curC.co, cep = curC.ep, ceo = curC.eo;
      const twistDist = t.twistDist;
      const sliceDist = t.sliceDist;
      const fsClass = t.fsClass;
      const fsDist = t.fsDist;
      const sliceTwistPrun = t.sliceTwistPrun;
      const twistConj = t.twistConj;
      const fstPrun = t.fstPrun;

      for (let i = 0; i < 8; i++) {
        const m = NON_G1_MOVES[i];
        const f = (m / 3) | 0;
        if (!canFollowFace(f, prevOuterFace)) continue;

        const mc = MOVE_CUBIES[m];
        const mco = mc.co;
        let tw = 0;
        for (let c = 0; c < 7; c++) {
          let o = mco[ccp[c]] + cco[c];
          if (o >= 3) o -= 3;
          tw = tw * 3 + o;
        }
        if (effMaxD1 <= 5 && twistDist[tw] > effMaxD1) continue;

        const mep = mc.ep;
        const meo = mc.eo;
        let sl = 0;
        let k = 0;
        for (let e = 11; e >= 0; e--) {
          if (mep[cep[e]] >= 8) {
            k++;
            sl += C_NK[(11 - e) * 5 + k];
          }
        }
        if (effMaxD1 <= 6 && sliceDist[sl] > effMaxD1) continue;
        if (effMaxD1 <= 9 && sliceTwistPrun[sl * N_TWIST + tw] > effMaxD1) continue;

        let fl = 0;
        for (let e = 0; e < 11; e++) {
          fl = (fl << 1) | (meo[cep[e]] ^ ceo[e]);
        }

        const pk = fsClass[(sl << 11) | fl];
        const cls = pk >>> 4;
        if (effMaxD1 <= 8 && fsDist[cls] > effMaxD1) continue;
        const fsSym = pk & 15;
        let h0 = 0;
        if (effMaxD1 <= 9) {
          const fIdx = cls * N_TWIST + twistConj[fsSym * N_TWIST + tw];
          h0 = (fstPrun[fIdx >>> 1] >>> ((fIdx & 1) << 2)) & 0xf;
          if (h0 > effMaxD1) continue;
        }

        this.runFilteredViewRange(m, curC, cls, fsSym, tw, sl, h0, minD1, effMaxD1);
        if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) return;
        if (minD1 + this.curPreLen >= st.bestLen) return;
      }
      return;
    }

    const dstC = this.cubieBufs[idx];
    for (let m = 0; m < NUM_MOVES; m++) {
      const f = (m / 3) | 0;
      if (!canFollowFace(f, prevOuterFace)) continue;
      this.preMoves[idx] = m;
      mulLeftFast(MOVE_CUBIES[m], curC, dstC);
      this.enumInnerPre(idx - 1, f, dstC, minD1, effMaxD1);
      if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) return;
      if (minD1 + this.curPreLen >= st.bestLen) return;
    }
  }

  // 指定キューブに対して追加ノードスライスを実行（6 方向均等インターリーブ・バケット単位中断対応）
  public runSlice(st: CubeSearchState, addNodes: number): void {
    if (st.done) return;
    this.curState = st;
    this.sliceLimit = st.spentNodes + addNodes;

    while (!st.done) {
      if (st.spentNodes >= this.sliceLimit && st.bestMoves !== null) break;
      if (st.tierIdx >= TIERS.length) {
        st.done = true;
        break;
      }

      const tier = TIERS[st.tierIdx];
      const preLen = tier.preLen;
      const minD1 = tier.minD1;
      const maxD1 = tier.maxD1;
      if (minD1 + preLen >= st.bestLen) {
        st.tierIdx++;
        st.bucketIdx = 0;
        st.subRootIdx = 0;
        continue;
      }

      this.curPreLen = preLen;
      const maxBuckets = preLen === 0 ? 6 : preLen === 1 ? 48 : preLen === 2 ? 108 : 6 * 18 * 18;

      if (preLen <= 1 && minD1 < maxD1) {
        for (let d1 = minD1; d1 <= maxD1; d1++) {
          if (st.done || d1 + preLen >= st.bestLen) break;
          if (preLen === 0) {
            for (let bIdx = 0; bIdx < 6; bIdx++) {
              const b = st.bases[bIdx];
              this.curSym = b.sym;
              this.curInverse = b.inverse;
              st.subRootIdx = 0;
              this.runViewWithSubCursor(st, b.cubie, d1, addNodes);
            }
          } else {
            for (let bIdx = 0; bIdx < 48; bIdx++) {
              const pIdx = (bIdx / 6) | 0;
              const baseIdx = bIdx - pIdx * 6;
              const b = st.bases[baseIdx];
              const pMove = NON_G1_MOVES[pIdx];
              this.curSym = b.sym;
              this.curInverse = b.inverse;
              this.preMoves[0] = pMove;
              mulLeftFast(MOVE_CUBIES[pMove], b.cubie, this.cubieBufs[0]);
              st.subRootIdx = 0;
              this.runViewWithSubCursor(st, this.cubieBufs[0], d1, addNodes);
            }
          }
        }
        st.tierIdx++;
        st.bucketIdx = 0;
        st.subRootIdx = 0;
        continue;
      }

      while (st.bucketIdx < maxBuckets) {
        if (st.done || (st.spentNodes >= this.sliceLimit && st.bestMoves !== null)) break;
        if (minD1 + preLen >= st.bestLen) { st.bucketIdx = maxBuckets; break; }

        const bIdx = st.bucketIdx;
        if (preLen === 0) {
          const b = st.bases[bIdx];
          this.curSym = b.sym;
          this.curInverse = b.inverse;
          const finished = this.runViewWithSubCursor(st, b.cubie, minD1, addNodes);
          if (!finished) break;
          st.subRootIdx = 0;
        } else if (preLen === 1) {
          const pIdx = (bIdx / 6) | 0;
          const baseIdx = bIdx - pIdx * 6;
          const b = st.bases[baseIdx];
          const pMove = NON_G1_MOVES[pIdx];
          this.curSym = b.sym;
          this.curInverse = b.inverse;
          this.preMoves[0] = pMove;
          mulLeftFast(MOVE_CUBIES[pMove], b.cubie, this.cubieBufs[0]);
          const finished = this.runViewWithSubCursor(st, this.cubieBufs[0], minD1, addNodes);
          if (!finished) break;
          st.subRootIdx = 0;
        } else if (preLen === 2) {
          const baseIdx = bIdx % 6;
          const pOuter = (bIdx / 6) | 0;
          const b = st.bases[baseIdx];
          this.curSym = b.sym;
          this.curInverse = b.inverse;
          this.preMoves[1] = pOuter;
          mulLeftFast(MOVE_CUBIES[pOuter], b.cubie, this.cubieBufs[1]);
          this.enumInnerPre(0, (pOuter / 3) | 0, this.cubieBufs[1], minD1, maxD1);
          if (st.spentNodes >= this.sliceLimit && st.bestMoves !== null && !st.done) {
            st.bucketIdx++;
            break;
          }
        } else {
          // 6 方向均等インターリーブ (baseIdx = bIdx % 6)
          const baseIdx = bIdx % 6;
          const rem = (bIdx / 6) | 0;
          const pOut1 = rem % 18;
          const pOut2 = (rem / 18) | 0;
          const fOut1 = (pOut1 / 3) | 0;
          const fOut2 = (pOut2 / 3) | 0;
          if (!canFollowFace(fOut2, fOut1)) {
            st.bucketIdx++;
            continue;
          }
          const b = st.bases[baseIdx];
          this.curSym = b.sym;
          this.curInverse = b.inverse;
          this.preMoves[preLen - 1] = pOut1;
          this.preMoves[preLen - 2] = pOut2;
          mulLeftFast(MOVE_CUBIES[pOut1], b.cubie, this.cubieBufs[preLen - 1]);
          mulLeftFast(MOVE_CUBIES[pOut2], this.cubieBufs[preLen - 1], this.cubieBufs[preLen - 2]);
          if (preLen === 4) st.spentNodes += 25;
          else if (preLen === 5) st.spentNodes += 320;
          this.enumInnerPre(preLen - 3, fOut2, this.cubieBufs[preLen - 2], minD1, maxD1);
          if (st.spentNodes >= this.sliceLimit && st.bestMoves !== null && !st.done) {
            st.bucketIdx++;
            break;
          }
        }
        st.bucketIdx++;
      }

      if (st.bucketIdx >= maxBuckets) {
        st.tierIdx++;
        st.bucketIdx = 0;
        st.subRootIdx = 0;
      }
    }
  }
}

// ---------------------------------------------------------------------------
// エントリーポイント（10 問全体の完全決定的ノード予算スケジューリング）
// ---------------------------------------------------------------------------

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const tables = buildTables();
  const engine = new SearchEngine(tables);

  // 1 問の読み込み・探索・出力の失敗が他の問の出力を巻き込まないよう、問ごとに例外を隔離する
  // （正常時の探索順・ノード消費・出力バイトは従来と同一）
  let failures = 0;
  const reportFailure = (id: string, what: string, err: unknown): void => {
    failures++;
    process.stderr.write(`[${id}] ${what}: ${err instanceof Error ? err.message : String(err)}\n`);
  };
  const runSliceSafe = (st: CubeSearchState, addNodes: number): void => {
    try {
      engine.runSlice(st, addNodes);
    } catch (err) {
      st.done = true;
      reportFailure(st.id, 'search aborted', err);
    }
  };

  const ids = readdirSync(inputDir).sort();
  const states: CubeSearchState[] = [];
  for (const id of ids) {
    let facelets: string;
    try {
      facelets = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8');
    } catch {
      continue; // cube.txt を持たない項目（インスタンス以外）は対象外
    }
    try {
      states.push(createCubeSearchState(id, parseFaceletString(facelets)));
    } catch (err) {
      reportFailure(id, 'invalid cube.txt', err);
    }
  }

  // 1. 初期フェーズ: すべてのキューブに均等初期予算を割り当てて確実な解を確保
  let totalSpent = 0;
  for (const st of states) {
    const before = st.spentNodes;
    runSliceSafe(st, INITIAL_NODES_PER_CUBE);
    totalSpent += st.spentNodes - before;
  }

  // 2. 重み付き動的配分フェーズ: spentNodes / lengthWeight(bestLen) 最小のキューブへ配分
  while (totalSpent < TOTAL_NODE_BUDGET) {
    let bestIdx = -1;
    let bestScore = Infinity;
    for (let i = 0; i < states.length; i++) {
      const st = states[i];
      if (st.done) continue;
      const w = lengthWeight(st.bestLen);
      if (w <= 0) {
        st.done = true;
        continue;
      }
      const ratio = st.spentNodes / w;
      if (ratio < bestScore) {
        bestScore = ratio;
        bestIdx = i;
      }
    }
    if (bestIdx < 0) break;
    const st = states[bestIdx];
    const remain = TOTAL_NODE_BUDGET - totalSpent;
    const grant = remain < SLICE_NODES ? remain : SLICE_NODES;
    const before = st.spentNodes;
    runSliceSafe(st, grant);
    const used = st.spentNodes - before;
    totalSpent += used;
    if (used === 0) st.done = true;
  }

  // 3. 出力と最終自己検証（検証に通らない問は書かずに残りの問の出力を続ける）
  for (const st of states) {
    try {
      if (st.bestMoves === null || !verifySolution(st.initial, st.bestMoves)) {
        throw new Error('invalid or missing solution');
      }
      const outPath = join(outputDir, st.id);
      mkdirSync(outPath, { recursive: true });
      writeFileSync(join(outPath, 'solution.txt'), st.bestMoves.map(moveToString).join(' ') + '\n');
    } catch (err) {
      reportFailure(st.id, 'no answer written', err);
    }
  }
  if (failures > 0) process.stderr.write(`${failures} failure(s); every other instance was answered\n`);
}

main();
