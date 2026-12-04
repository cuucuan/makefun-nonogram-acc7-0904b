import fs from 'fs';
const IN = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const DBG = !!process.env.DEBUG;
let W, H, lines, fx, mR, mC, work, budget, trail, bestFx, bestCnt;
let D, B, uu, vv, ff, extB, rUT, inQ, queue, qh, Lz, Lff, rowF, colF;
const sig = e => 1 / (1 + Math.exp(-e));
const clamp = (x, a, b) => x < a ? a : x > b ? b : x;
function fix(c, v) { fx[c] = v; trail.push(c); markCell(c); }
function undoTo(len) { while (trail.length > len) { const c = trail.pop(); fx[c] = -1; markCell(c); } }
function lineDP(L, useMsg) {
  work++;
  const n = L.n, runs = L.runs, pos = L.pos, m = runs.length, S = n + 1;
  const msg = L.row ? mC : mR;
  let nuf = 0;
  if (useMsg) {
    for (let p = 0; p < n; p++) {
      const f = fx[pos[p]];
      if (f === 1) { uu[p] = 1; vv[p] = 0; } else if (f === 0) { uu[p] = 0; vv[p] = 1; }
      else { const e = msg[pos[p]]; uu[p] = sig(e); vv[p] = 1 - uu[p]; extB[p] = e; nuf++; }
    }
  } else {
    for (let p = 0; p < n; p++) {
      const f = fx[pos[p]];
      if (f === 1) { uu[p] = 1; vv[p] = 0; } else if (f === 0) { uu[p] = 0; vv[p] = 1; } else { uu[p] = 1; vv[p] = 1; nuf++; }
    }
  }
  for (let i = 0; i < m; i++) {
    const Ln = runs[i]; let prod = 1, zc = 0;
    for (let p = 0; p < Ln; p++) { if (uu[p] === 0) zc++; else prod *= uu[p]; }
    rUT[i * S] = zc ? 0 : prod;
    for (let s = 1; s + Ln <= n; s++) {
      const o = uu[s - 1], nw = uu[s + Ln - 1];
      if (o === 0) zc--; else if (useMsg) prod /= o;
      if (nw === 0) zc++; else if (useMsg) prod *= nw;
      rUT[i * S + s] = zc ? 0 : prod;
    }
  }
  for (let i = 1; i <= m; i++) D[i * S] = 0;
  for (let i = 0; i < m; i++) B[i * S + n] = 0;
  D[0] = 1;
  for (let p = 1; p <= n; p++) D[p] = D[p - 1] * vv[p - 1];
  for (let i = 1; i <= m; i++) {
    const Ln = runs[i - 1], b = i * S, pb = (i - 1) * S;
    for (let p = 1; p <= Ln; p++) D[b + p] = vv[p - 1] * D[b + p - 1];
    for (let p = Ln + 1; p <= n; p++) D[b + p] = vv[p - 1] * (D[b + p - 1] + D[pb + p - 1 - Ln] * rUT[pb + p - 1 - Ln]);
  }
  let Z = D[m * S + n];
  if (m >= 1) Z += D[(m - 1) * S + n - runs[m - 1]] * rUT[(m - 1) * S + n - runs[m - 1]];
  if (Z <= 0) return 0;
  if (!nuf) return Z;
  for (let p = 0; p < n; p++) ff[p] = 0;
  B[m * S + n] = 1;
  for (let p = n - 1; p >= 0; p--) {
    B[m * S + p] = vv[p] * B[m * S + p + 1];
    let d2 = D[m * S + p];
    if (m >= 1) { const Ln = runs[m - 1]; if (p >= Ln) d2 += D[(m - 1) * S + p - Ln] * rUT[(m - 1) * S + p - Ln]; }
    ff[p] += d2 * B[m * S + p + 1];
  }
  for (let i = m - 1; i >= 0; i--) {
    const Ln = runs[i], b = i * S, nb = (i + 1) * S;
    for (let p = n - 1; p >= 0; p--) {
      let t = vv[p] * B[b + p + 1];
      if (p + Ln <= n) {
        const tail = p + Ln < n ? vv[p + Ln] * B[nb + p + Ln + 1] : (i + 1 === m ? 1 : 0);
        t += rUT[b + p] * tail;
      }
      B[b + p] = t;
      let d2 = D[b + p];
      if (i >= 1) { const L2 = runs[i - 1]; if (p >= L2) d2 += D[b - S + p - L2] * rUT[b - S + p - L2]; }
      ff[p] += d2 * B[b + p + 1];
    }
  }
  for (let p = 0; p < n; p++) { let q = 1 - vv[p] * ff[p] / Z; ff[p] = q < 0 ? 0 : q > 1 ? 1 : q; }
  return Z;
}
function markDirty(li) { if (!inQ[li]) { inQ[li] = 1; queue.push(li); } }
function markCell(c) { markDirty((c / W) | 0); markDirty(H + (c % W)); }
function qReset() { queue.length = 0; qh = 0; inQ.fill(0); }
function bp(damp, cap) {
  let cnt = 0;
  while (qh < queue.length && cnt < cap && work <= budget) {
    const li = queue[qh++]; inQ[li] = 0; cnt++;
    const L = lines[li];
    if (lineDP(L, true) <= 0) { qReset(); return false; }
    const tgt = L.row ? mR : mC;
    const mf = L.row ? rowF : colF;
    for (let p = 0; p < L.n; p++) {
      const c = L.pos[p]; mf[c] = ff[p]; if (fx[c] >= 0) continue;
      const f = clamp(ff[p], 1e-12, 1 - 1e-12);
      const out = clamp(Math.log(f / (1 - f)) - extB[p], -25, 25);
      const nv = damp * tgt[c] + (1 - damp) * out;
      if (Math.abs(nv - tgt[c]) > 0.1) { tgt[c] = nv; markDirty(L.row ? H + (c % W) : (c / W) | 0); }
      else tgt[c] = nv;
    }
  }
  qReset(); return true;
}
function propagate() {
  while (qh < queue.length && work <= budget) {
    const li = queue[qh++]; inQ[li] = 0;
    const L = lines[li];
    const Z = lineDP(L, false); if (Z <= 0) { qReset(); return false; }
    Lz[li] = Z; Lff[li].set(ff.subarray(0, L.n));
    for (let p = 0; p < L.n; p++) {
      const c = L.pos[p]; if (fx[c] >= 0) continue;
      if (ff[p] < 1e-13) fix(c, 0); else if (ff[p] > 1 - 1e-13) fix(c, 1);
    }
  }
  qReset(); return true;
}
function allDirty() { for (let i = 0; i < lines.length; i++) markDirty(i); }
function probe(c, v) {
  const tl = trail.length;
  fix(c, v);
  const ok = propagate();
  let forced = null;
  if (ok) { forced = []; for (let i = tl + 1; i < trail.length; i++) { const d = trail[i]; forced.push([d, fx[d]]); } }
  undoTo(tl); qReset();
  return { contra: !ok, forced };
}
function coreSolve() {
  const N = W * H; const st = [];
  function backtrack() {
    while (st.length) {
      const t = st[st.length - 1]; undoTo(t.tl);
      if (!t.tried) { t.tried = true; fix(t.cell, 1 - t.val); return true; }
      st.pop();
    }
    return false;
  }
  while (work <= budget) {
    if (!propagate()) { if (!backtrack()) return false; continue; }
    let unfixed = 0; for (let i = 0; i < N; i++) if (fx[i] < 0) unfixed++;
    if (!unfixed) return true;
    const cand = [];
    for (let c = 0; c < N; c++) {
      if (fx[c] >= 0) continue;
      const y = (c / W) | 0, x = c % W;
      const fr = Lff[y][x], fc = Lff[H + x][y];
      const f = (fr * fc) / ((fr * fc) + ((1 - fr) * (1 - fc)) + 1e-300);
      cand.push([Math.min(f, 1 - f), c, f]);
    }
    cand.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
    const K = Math.min(5, cand.length);
    let best = null, forcedMove = false;
    for (let ki = 0; ki < K; ki++) {
      const [, c, f] = cand[ki];
      const r0 = probe(c, 0), r1 = probe(c, 1);
      if (r0.contra && r1.contra) { if (!backtrack()) return false; forcedMove = true; break; }
      if (r0.contra) { fix(c, 1); for (const [d, v] of r1.forced) fix(d, v); forcedMove = true; break; }
      if (r1.contra) { fix(c, 0); for (const [d, v] of r0.forced) fix(d, v); forcedMove = true; break; }
      const set1 = new Map(r1.forced);
      const common = r0.forced.filter(([d, v]) => set1.get(d) === v);
      const score = Math.min(r0.forced.length, r1.forced.length) * 1000 + common.length;
      if (!best || score > best.score) best = { c, f, common, score };
      if (work > budget) break;
    }
    if (forcedMove) continue;
    if (!best) return false;
    const tl = trail.length;
    for (const [d, v] of best.common) fix(d, v);
    const v = best.f > .5 ? 1 : 0;
    st.push({ tl, cell: best.c, val: v, tried: false });
    fix(best.c, v);
  }
  return false;
}
function solve() {
  const N = W * H;
  fx = new Int8Array(N); mR = new Float64Array(N); mC = new Float64Array(N);
  rowF = new Float64Array(N); colF = new Float64Array(N);
  trail = []; bestFx = new Int8Array(N).fill(-1); bestCnt = -1;
  const attempts = [[.5, 500, 0], [.5, 1200, 1], [.35, 900, 0], [.65, 1600, 1], [.2, 350, 0]];
  let ai = 0;
  for (const [damp, THa, mode] of attempts) {
    const attLim = ai === 0 ? Math.floor(budget * 0.45) : ai === 1 ? Math.floor(budget * 0.75) : budget;
    ai++;
    const saveB = budget; budget = attLim;
    fx.fill(-1); mR.fill(0); mC.fill(0); rowF.fill(.5); colF.fill(.5); trail.length = 0;
    const st = []; let nodes = 0, ok = true, bpCalls = 0;
    allDirty();
    function applyTry(fr) { undoTo(fr.tl); for (const [c, v] of fr.tries[fr.idx]) fix(c, v); }
    function backtrack() {
      while (st.length) {
        const fr = st[st.length - 1]; fr.idx++;
        if (fr.idx < fr.tries.length) { applyTry(fr); return true; }
        st.pop();
      }
      return false;
    }
    while (work <= budget && nodes < 40000) {
      if (!propagate()) { if (!backtrack()) { ok = false; break; } continue; }
      let unfixed = 0; for (let i = 0; i < N; i++) if (fx[i] < 0) unfixed++;
      if (N - unfixed > bestCnt) { bestCnt = N - unfixed; bestFx.set(fx); }
      if (!unfixed) { budget = saveB; return true; }
      nodes++;
      if (unfixed > THa) {
        allDirty();
        if (!bp(damp, lines.length * (bpCalls++ < 1 ? 24 : 3))) { if (!backtrack()) { ok = false; break; } continue; }
        const cand = [];
        for (let i = 0; i < N; i++) if (fx[i] < 0) {
          if (mode === 1) {
            const fr = rowF[i], fc = colF[i];
            const conf = fr > .5 && fc > .5 ? Math.min(fr, fc) : fr < .5 && fc < .5 ? 1 - Math.max(fr, fc) : 0;
            cand.push([conf, i, fr > .5 ? 1 : 0]);
          } else {
            const b = sig(mR[i] + mC[i]); cand.push([Math.abs(b - .5), i, b > .5 ? 1 : 0]);
          }
        }
        cand.sort((a, b) => b[0] - a[0] || a[1] - b[1]);
        const thr = mode === 1 ? 0.995 : 0.49;
        let kc = 0; while (kc < cand.length && cand[kc][0] > thr) kc++;
        if (kc === 0) { if (coreSolve()) { budget = saveB; return true; } if (!backtrack()) { ok = false; break; } continue; }
        let k = Math.min(kc, Math.max(10, Math.ceil(unfixed * 0.08)));
        let placed = false;
        while (k >= 1 && !placed) {
          const tl0 = trail.length;
          const batch = cand.slice(0, k).map(([, c, v]) => [c, v]);
          for (const [c, v] of batch) fix(c, v);
          if (propagate()) {
            const [c0, v0] = batch[0];
            st.push({ tl: tl0, tries: [batch, [[c0, 1 - v0]], [[c0, v0]]], idx: 0 });
            placed = true;
          } else {
            undoTo(tl0); qReset();
            if (k === 1) { const [c0, v0] = batch[0]; fix(c0, 1 - v0); placed = true; }
            k >>= 1;
          }
        }
        if (!placed) { if (!backtrack()) { ok = false; break; } }
      } else {
        if (coreSolve()) { budget = saveB; return true; }
        if (!backtrack()) { ok = false; break; }
      }
    }
    budget = saveB;
    if (DBG) console.error(`attempt damp=${damp} TH=${THa} mode=${mode} ok=${ok} nodes=${nodes} work=${work}`);
    if (work > budget) break;
  }
  return false;
}
for (const d of fs.readdirSync(IN).sort()) {
  const txt = fs.readFileSync(IN + '/' + d + '/puzzle.txt', 'utf8').trim().split('\n').map(s => s.trim().split(/\s+/).map(Number));
  W = txt[0][0]; H = txt[0][1];
  const rc = txt.slice(1, 1 + H), cc = txt.slice(1 + H, 1 + H + W);
  lines = []; let maxS = 0;
  for (let l = 0; l < H + W; l++) {
    const n = l < H ? W : H; let r = l < H ? rc[l] : cc[l - H]; r = r[0] ? r : [];
    const pos = []; for (let i = 0; i < n; i++) pos[i] = l < H ? l * W + i : i * W + (l - H);
    lines[l] = { n, runs: r, pos, row: l < H }; maxS = Math.max(maxS, (r.length + 1) * (n + 1));
  }
  const MN = Math.max(W, H);
  D = new Float64Array(maxS); B = new Float64Array(maxS); rUT = new Float64Array(maxS);
  uu = new Float64Array(MN); vv = new Float64Array(MN); ff = new Float64Array(MN); extB = new Float64Array(MN);
  inQ = new Uint8Array(lines.length); queue = []; qh = 0;
  Lz = new Float64Array(lines.length).fill(1e300); Lff = lines.map(L => new Float64Array(L.n));
  work = 0; budget = 16 * W * H + 5000;
  const t0 = Date.now();
  const ok = solve();
  if (DBG) console.error(`${d} ${W}x${H} ok=${ok} work=${work} ms=${Date.now() - t0}`);
  const srcFx = ok ? fx : bestFx;
  let s = '';
  for (let y = 0; y < H; y++) { for (let x = 0; x < W; x++) { const c = y * W + x; s += (srcFx[c] >= 0 ? srcFx[c] : (sig(mR[c] + mC[c]) > .5 ? 1 : 0)) ? '#' : '.'; } s += '\n'; }
  fs.mkdirSync(OUT + '/' + d, { recursive: true });
  fs.writeFileSync(OUT + '/' + d + '/solution.txt', s);
}
