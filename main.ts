import fs from 'fs';
const IN = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const DBG = !!process.env.DEBUG;

// grid: 0 unassigned (init only), 1 empty, 2 filled. Rows always satisfy row clues.
let g, lines, Wd, Ht, work, budget, t0g;
let Fb, Bb, parS, parV;

function trans(runs) {
  const m = runs.length;
  const M = m ? Math.max(...runs) : 0;
  const S = (m + 1) * (M + 1);
  const TE = new Int32Array(S).fill(-1);
  const TF = new Int32Array(S).fill(-1);
  const acc = new Uint8Array(S);
  for (let j = 0; j <= m; j++) {
    for (let k = 0; k <= M; k++) {
      const s = j * (M + 1) + k;
      if (k === 0) TE[s] = s;
      else if (j < m && k === runs[j]) TE[s] = (j + 1) * (M + 1);
      if (j < m && k < runs[j]) TF[s] = s + 1;
    }
  }
  acc[m * (M + 1)] = 1;
  if (m) acc[(m - 1) * (M + 1) + runs[m - 1]] = 1;
  return [TE, TF, S, acc];
}

// min-flips DP for a line; returns total cost; fix[p*2+v] = min flips with cell p fixed to v (v:0 empty,1 filled)
function lineFix(l, fix) {
  work++;
  const [n, pos, TE, TF, S, acc] = lines[l];
  const F = Fb, B = Bb;
  F.fill(Infinity, 0, (n + 1) * S);
  B.fill(Infinity, 0, (n + 1) * S);
  F[0] = 0;
  for (let p = 0; p < n; p++) {
    const gv = g[pos[p]];
    const cE = gv === 0 || gv === 1 ? 0 : 1;
    const cF = gv === 0 || gv === 2 ? 0 : 1;
    for (let s = 0; s < S; s++) {
      const c = F[p * S + s];
      if (c === Infinity) continue;
      const te = TE[s];
      if (te >= 0) { const ix = (p + 1) * S + te; if (c + cE < F[ix]) F[ix] = c + cE; }
      const tf = TF[s];
      if (tf >= 0) { const ix = (p + 1) * S + tf; if (c + cF < F[ix]) F[ix] = c + cF; }
    }
  }
  for (let s = 0; s < S; s++) if (acc[s]) B[n * S + s] = 0;
  for (let p = n - 1; p >= 0; p--) {
    const gv = g[pos[p]];
    const cE = gv === 0 || gv === 1 ? 0 : 1;
    const cF = gv === 0 || gv === 2 ? 0 : 1;
    for (let s = 0; s < S; s++) {
      let mx = Infinity;
      const te = TE[s];
      if (te >= 0) mx = Math.min(mx, cE + B[(p + 1) * S + te]);
      const tf = TF[s];
      if (tf >= 0) mx = Math.min(mx, cF + B[(p + 1) * S + tf]);
      B[p * S + s] = mx;
    }
  }
  let total = Infinity;
  for (let s = 0; s < S; s++) if (acc[s]) total = Math.min(total, F[n * S + s]);
  for (let p = 0; p < n; p++) {
    const gv = g[pos[p]];
    const cE = gv === 0 || gv === 1 ? 0 : 1;
    const cF = gv === 0 || gv === 2 ? 0 : 1;
    let fE = Infinity, fF = Infinity;
    for (let s = 0; s < S; s++) {
      const c = F[p * S + s];
      if (c === Infinity) continue;
      const te = TE[s];
      if (te >= 0) fE = Math.min(fE, c + cE + B[(p + 1) * S + te]);
      const tf = TF[s];
      if (tf >= 0) fF = Math.min(fF, c + cF + B[(p + 1) * S + tf]);
    }
    fix[p * 2] = fE;
    fix[p * 2 + 1] = fF;
  }
  return total;
}

// best placement for row y given per-cell costs cost[x*2+v]; optional forced cell fx with value fv (0/1), -1 = none
function bestRow(y, cost, fx, fv) {
  work++;
  const [n, pos, TE, TF, S, acc] = lines[y];
  const F = Fb;
  F.fill(Infinity, 0, (n + 1) * S);
  F[0] = 0;
  for (let p = 0; p < n; p++) {
    for (let s = 0; s < S; s++) {
      const c = F[p * S + s];
      if (c === Infinity) continue;
      const te = TE[s];
      if (te >= 0 && !(p === fx && fv === 1)) {
        const ix = (p + 1) * S + te;
        const nc = c + cost[p * 2];
        if (nc < F[ix]) { F[ix] = nc; parS[ix] = s; parV[ix] = 1; }
      }
      const tf = TF[s];
      if (tf >= 0 && !(p === fx && fv === 0)) {
        const ix = (p + 1) * S + tf;
        const nc = c + cost[p * 2 + 1];
        if (nc < F[ix]) { F[ix] = nc; parS[ix] = s; parV[ix] = 2; }
      }
    }
  }
  let bs = -1, bc = Infinity;
  for (let s = 0; s < S; s++) if (acc[s] && F[n * S + s] < bc) { bc = F[n * S + s]; bs = s; }
  const pl = new Array(n);
  let s = bs;
  for (let p = n; p >= 1; p--) {
    pl[p - 1] = parV[p * S + s];
    s = parS[p * S + s];
  }
  return [pl, bc];
}

// column fix costs for row y: cost[x*2+v]
function rowCosts(y, cost) {
  const fix = new Float64Array(Ht * 2);
  let total = 0;
  for (let x = 0; x < Wd; x++) {
    total += lineFix(Ht + x, fix);
    cost[x * 2] = fix[y * 2];
    cost[x * 2 + 1] = fix[y * 2 + 1];
  }
  return total;
}

function totalCost() {
  const fix = new Float64Array(Ht * 2);
  let t = 0;
  for (let x = 0; x < Wd; x++) t += lineFix(Ht + x, fix);
  return t;
}

function solveInstance() {
  g = new Int8Array(Wd * Ht);
  const cost = new Float64Array(Wd * 2);
  // sequential init
  for (let y = 0; y < Ht; y++) {
    rowCosts(y, cost);
    const [pl] = bestRow(y, cost, -1, 0);
    for (let x = 0; x < Wd; x++) g[y * Wd + x] = pl[x];
  }
  let tc = totalCost();
  if (DBG) console.error(`init cost=${tc} work=${work} ms=${Date.now() - t0g}`);
  let perturb = 0;
  for (let sweep = 0; sweep < 400 && tc > 0 && work <= budget; sweep++) {
    let changed = false;
    for (let y = 0; y < Ht; y++) {
      rowCosts(y, cost);
      const [pl] = bestRow(y, cost, -1, 0);
      let diff = false;
      for (let x = 0; x < Wd; x++) if (g[y * Wd + x] !== pl[x]) { diff = true; break; }
      if (diff) {
        for (let x = 0; x < Wd; x++) g[y * Wd + x] = pl[x];
        changed = true;
      }
      if (work > budget) break;
    }
    tc = totalCost();
    if (DBG) console.error(`sweep ${sweep} cost=${tc} changed=${changed} work=${work} ms=${Date.now() - t0g}`);
    if (tc === 0) break;
    if (!changed) {
      // local minimum: perturb via violated column, cheapest row flip
      perturb++;
      const fix = new Float64Array(Ht * 2);
      const bad = [];
      for (let x = 0; x < Wd; x++) {
        const t = lineFix(Ht + x, fix);
        if (t > 0) bad.push(x);
      }
      if (!bad.length) break;
      const x = bad[perturb % bad.length];
      let bestY = -1, bestInc = Infinity, bestPl = null;
      for (let y = 0; y < Ht; y++) {
        rowCosts(y, cost);
        const [, base] = bestRow(y, cost, -1, 0);
        const fv = g[y * Wd + x] === 2 ? 0 : 1;
        const [pl, fc] = bestRow(y, cost, x, fv);
        const inc = fc - base;
        if (inc < bestInc) { bestInc = inc; bestY = y; bestPl = pl; }
      }
      for (let xx = 0; xx < Wd; xx++) g[bestY * Wd + xx] = bestPl[xx];
      tc = totalCost();
      if (DBG) console.error(`perturb ${perturb} col=${x} row=${bestY} inc=${bestInc} cost=${tc} work=${work} ms=${Date.now() - t0g}`);
    }
  }
  return tc === 0;
}

for (const d of fs.readdirSync(IN).sort()) {
  const txt = fs.readFileSync(IN + '/' + d + '/puzzle.txt', 'utf8').trim().split('\n').map(s => s.trim().split(/\s+/).map(Number));
  Wd = txt[0][0]; Ht = txt[0][1];
  const rc = txt.slice(1, 1 + Ht);
  const cc = txt.slice(1 + Ht, 1 + Ht + Wd);
  lines = [];
  let maxS = 0;
  for (let l = 0; l < Ht + Wd; l++) {
    const n = l < Ht ? Wd : Ht;
    let r = l < Ht ? rc[l] : cc[l - Ht];
    r = r[0] ? r : [];
    const pos = [];
    for (let i = 0; i < n; i++) pos[i] = l < Ht ? l * Wd + i : i * Wd + (l - Ht);
    lines[l] = [n, pos, ...trans(r)];
    if (lines[l][4] > maxS) maxS = lines[l][4];
  }
  Fb = new Float64Array((Math.max(Wd, Ht) + 1) * maxS);
  Bb = new Float64Array((Math.max(Wd, Ht) + 1) * maxS);
  parS = new Int32Array((Math.max(Wd, Ht) + 1) * maxS);
  parV = new Uint8Array((Math.max(Wd, Ht) + 1) * maxS);
  work = 0;
  budget = 3000000;
  t0g = Date.now();
  const ok = solveInstance();
  if (DBG) console.error(`${d} ${Wd}x${Ht} solved=${ok} work=${work} ms=${Date.now() - t0g}`);
  let s = '';
  for (let y = 0; y < Ht; y++) {
    for (let x = 0; x < Wd; x++) s += g[y * Wd + x] === 2 ? '#' : '.';
    s += '\n';
  }
  fs.mkdirSync(OUT + '/' + d, { recursive: true });
  fs.writeFileSync(OUT + '/' + d + '/solution.txt', s);
}
