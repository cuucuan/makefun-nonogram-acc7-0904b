import fs from 'fs';
const IN = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR || '/output';

// grid encoding: 0 unknown, 1 empty, 2 filled
let g, lines, cnt, queue, budget, best, bestU, sol, Wd, Ht;

function trans(runs) {
  const m = runs.length;
  const M = m ? Math.max(...runs) : 0;
  const S = (m + 1) * (M + 1);
  const TE = new Array(S).fill(-1);
  const TF = new Array(S).fill(-1);
  const acc = new Array(S).fill(0);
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

function lineSolve(l) {
  const [n, pos, TE, TF, S, acc] = lines[l];
  const a = pos.map(i => g[i]);
  const f = new Float64Array((n + 1) * S);
  f[0] = 1;
  for (let p = 0; p < n; p++) {
    for (let s = 0; s < S; s++) {
      const c = f[p * S + s];
      if (!c) continue;
      if (a[p] !== 2 && TE[s] >= 0) {
        const t = (p + 1) * S + TE[s];
        f[t] = Math.min(1e9, f[t] + c);
      }
      if (a[p] !== 1 && TF[s] >= 0) {
        const t = (p + 1) * S + TF[s];
        f[t] = Math.min(1e9, f[t] + c);
      }
    }
  }
  let total = 0;
  for (let s = 0; s < S; s++) if (acc[s]) total = Math.min(1e9, total + f[n * S + s]);
  if (!total) return 0;
  const b = new Uint8Array((n + 1) * S);
  for (let s = 0; s < S; s++) if (acc[s] && f[n * S + s]) b[n * S + s] = 1;
  for (let p = n - 1; p >= 0; p--) {
    for (let s = 0; s < S; s++) {
      if (!f[p * S + s]) continue;
      if (a[p] !== 2 && TE[s] >= 0 && b[(p + 1) * S + TE[s]]) b[p * S + s] = 1;
      if (a[p] !== 1 && TF[s] >= 0 && b[(p + 1) * S + TF[s]]) b[p * S + s] = 1;
    }
  }
  for (let p = 0; p < n; p++) {
    if (a[p]) continue;
    let ce = 0, cf = 0;
    for (let s = 0; s < S; s++) {
      if (!b[p * S + s]) continue;
      if (TE[s] >= 0 && b[(p + 1) * S + TE[s]]) ce = 1;
      if (TF[s] >= 0 && b[(p + 1) * S + TF[s]]) cf = 1;
    }
    if (cf && !ce) g[pos[p]] = 2;
    else if (ce && !cf) g[pos[p]] = 1;
    else continue;
    const perp = l < Ht ? Ht + p : p;
    if (!queue.includes(perp)) queue.push(perp);
  }
  cnt[l] = total;
  return total;
}

function propagate(init) {
  queue = init.slice();
  while (queue.length) {
    const l = queue.pop();
    if (!lineSolve(l)) return false;
  }
  return true;
}

function dfs(init) {
  if (budget-- < 0) return false;
  if (!propagate(init)) return false;
  let u = 0;
  for (let i = 0; i < g.length; i++) if (!g[i]) u++;
  if (u < bestU) { bestU = u; best = g.slice(); }
  let bl = -1, bc = Infinity;
  for (let l = 0; l < lines.length; l++) {
    if (cnt[l] > 1 && cnt[l] < bc) { bc = cnt[l]; bl = l; }
  }
  if (bl < 0) { sol = g.slice(); return true; }
  const pos = lines[bl][1];
  let pi = -1;
  for (let i = 0; i < pos.length; i++) if (!g[pos[i]]) { pi = i; break; }
  const cell = pos[pi];
  const perp = bl < Ht ? Ht + pi : pi;
  for (const v of [2, 1]) {
    const g0 = g.slice();
    const c0 = cnt.slice();
    g[cell] = v;
    if (dfs([bl, perp])) return true;
    g = g0; cnt = c0;
  }
  return false;
}

for (const d of fs.readdirSync(IN).sort()) {
  const txt = fs.readFileSync(IN + '/' + d + '/puzzle.txt', 'utf8').trim().split('\n').map(s => s.trim().split(/\s+/).map(Number));
  Wd = txt[0][0]; Ht = txt[0][1];
  const rc = txt.slice(1, 1 + Ht);
  const cc = txt.slice(1 + Ht, 1 + Ht + Wd);
  lines = [];
  for (let l = 0; l < Ht + Wd; l++) {
    const n = l < Ht ? Wd : Ht;
    let r = l < Ht ? rc[l] : cc[l - Ht];
    r = r[0] ? r : [];
    const pos = [];
    for (let i = 0; i < n; i++) pos[i] = l < Ht ? l * Wd + i : i * Wd + (l - Ht);
    lines[l] = [n, pos, ...trans(r)];
  }
  g = new Int8Array(Wd * Ht);
  cnt = new Array(lines.length).fill(0);
  budget = Math.floor(20000000 / (Wd * Ht)) + 2000;
  best = null; bestU = Infinity; sol = null;
  const all = lines.map((_, i) => i);
  dfs(all);
  const out = sol || best || g;
  let s = '';
  for (let y = 0; y < Ht; y++) {
    for (let x = 0; x < Wd; x++) s += out[y * Wd + x] === 2 ? '#' : '.';
    s += '\n';
  }
  fs.mkdirSync(OUT + '/' + d, { recursive: true });
  fs.writeFileSync(OUT + '/' + d + '/solution.txt', s);
}
