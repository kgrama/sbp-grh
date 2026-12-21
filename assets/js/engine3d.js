// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// 3D view: every Coq module on layered rings; a lit set (from the fractal) is highlighted.
const D3_LAYERS = [
  { id: 0, name: "P00 Word & Foundations", color: "#0284c7" },
  { id: 1, name: "N* 1D Number Lines", color: "#4f46e5" },
  { id: 2, name: "P00H–P00Z Core Cylinders", color: "#0d9488" },
  { id: 3, name: "P01–P03 Master & Polyhedra", color: "#059669" },
  { id: 4, name: "P85–P87 Analytic, CF & Leray", color: "#d97706" },
  { id: 5, name: "P108–P115 Arithmetic & ERH", color: "#e11d48" },
  { id: 6, name: "P116–P119 NS & Open Problems", color: "#9333ea" },
  { id: 7, name: "P120–P204 Universal & Closures", color: "#6366f1" }
];

function d3LayerOf(name) {
  if (name === "P00_NumberLine" || /^P00[A-G]/.test(name)) return 0;
  if (/^N\d/.test(name)) return 1;
  if (/^P00[H-Z]/.test(name)) return 2;
  if (/^P0[123]/.test(name)) return 3;
  if (/^P8[57]/.test(name)) return 4;
  if (/^P10\d|^P11[0-5]/.test(name)) return 5;
  if (/^P11[6-9]/.test(name)) return 6;
  return 7;
}

const d3State = {
  ready: false, active: false, raf: 0,
  yaw: 0.55, pitch: 0.24, zoom: 1.0,
  autoRot: false, labelMode: "key", edgeMode: "reduced",
  dragging: false, moved: false, lastX: 0, lastY: 0,
  nodes: [], nodeMap: new Map(), edges: [], redEdges: [], rings: [],
  lit: null, focus: null, hoverId: null, proj: [], onPick: null
};

/** Place every module on its layer ring and collect import edges. */
function d3BuildAll() {
  const byLayer = D3_LAYERS.map(() => []);
  DATA.modules.forEach((m) => byLayer[d3LayerOf(m.name)].push(m.name));
  byLayer.forEach((a) => a.sort());
  const used = byLayer.map((mods, idx) => ({ mods, idx })).filter((x) => x.mods.length);
  const nodes = [];
  d3State.rings = used.map((al, ai) => {
    const t = (ai + 0.5) / used.length;
    const y = -1 + 2 * t, r = Math.max(0.3, 1.0 * Math.sin(Math.PI * (0.12 + 0.76 * t)));
    d3PlaceLayer(al, ai, y, r, nodes);
    return { y, r, color: D3_LAYERS[al.idx].color };
  });
  const nodeMap = new Map(nodes.map((n) => [n.id, n]));
  const edges = [], rev = new Map(nodes.map((n) => [n.id, []]));
  for (const n of nodes) {
    for (const d of MODS.get(n.id).imports) if (nodeMap.has(d)) { edges.push([d, n.id]); rev.get(n.id).push(d); }
  }
  Object.assign(d3State, { nodes, nodeMap, edges, redEdges: d3Reduce(edges, rev) });
}

// One layer: modules spread over one or more concentric rings at height y.
function d3PlaceLayer(al, ai, y, r, out) {
  const n = al.mods.length, rings = Math.max(1, Math.ceil(n / 48));
  al.mods.forEach((m, i) => {
    const ring = i % rings, k = Math.floor(i / rings), tot = Math.ceil(n / rings);
    const ang = (2 * Math.PI * k) / Math.max(1, tot) + ring * 0.37 + ai * 0.52;
    const rad = n === 1 ? 0 : r * (rings === 1 ? 1 : 0.62 + (0.38 * ring) / (rings - 1));
    out.push({ id: m, layer: al.idx, color: D3_LAYERS[al.idx].color, sub: MODS.get(m).title,
      x: rad * Math.cos(ang), y: y + (ring - (rings - 1) / 2) * 0.035, z: rad * Math.sin(ang) });
  });
}

// Transitive reduction: drop u->v when u already reaches v through another parent of v.
function d3Reduce(edges, rev) {
  const anc = new Map();
  const ancOf = (x) => {
    if (anc.has(x)) return anc.get(x);
    anc.set(x, new Set());
    const s = new Set();
    for (const p of (rev.get(x) || [])) { s.add(p); ancOf(p).forEach((a) => s.add(a)); }
    anc.set(x, s);
    return s;
  };
  return edges.filter(([u, v]) => !(rev.get(v) || []).some((w) => w !== u && ancOf(w).has(u)));
}

/** Set the lit module set (null = all) and the focused module, then redraw. */
function d3SetLit(lit, focus) {
  d3State.lit = lit && lit.size ? lit : null;
  d3State.focus = focus || null;
  const st = $("#d3-stats");
  if (st) st.textContent = d3State.lit ? `${d3State.lit.size} of ${DATA.modules.length} modules lit` : `${DATA.modules.length} modules`;
  d3Draw();
}

function d3Project(x, y, z, w, h) {
  const cy = Math.cos(d3State.yaw), sy = Math.sin(d3State.yaw);
  const cp = Math.cos(d3State.pitch), sp = Math.sin(d3State.pitch);
  const x1 = x * cy - z * sy, z1 = x * sy + z * cy;
  const y2 = y * cp - z1 * sp, z2 = y * sp + z1 * cp;
  const fov = 3.2;
  const scale = (Math.min(w, h) * 0.4 * d3State.zoom * fov) / Math.max(0.4, fov - z2);
  return { sx: w * 0.5 + x1 * scale, sy: h * 0.5 - y2 * scale, z: z2 };
}

function d3Palette() {
  const dark = window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches;
  return { dark, wire: dark ? "rgba(148,163,184,0.16)" : "rgba(100,116,139,0.18)",
    base: dark ? "rgba(148,163,184,0.10)" : "rgba(100,116,139,0.10)",
    lit: dark ? "rgba(45,212,191,0.75)" : "rgba(15,118,110,0.65)",
    txt: dark ? "#e5e7eb" : "#1f2937", sub: dark ? "#94a3b8" : "#6b7280" };
}

function d3Draw() {
  const canvas = $("#d3-canvas");
  if (!canvas || !d3State.nodes.length) return;
  const { ctx, w, h } = frResize(canvas);
  if (w < 10 || h < 10) return;
  ctx.clearRect(0, 0, w, h);
  const col = d3Palette();
  d3DrawRings(ctx, w, h, col);
  const projMap = new Map();
  d3State.proj = d3State.nodes.map((nd) => {
    const p = d3Project(nd.x, nd.y, nd.z, w, h);
    const it = { nd, sx: p.sx, sy: p.sy, z: p.z, r: Math.max(2.2, 4.2 * (0.7 + 0.3 * d3State.zoom) * (0.8 + 0.16 * p.z)) };
    projMap.set(nd.id, it);
    return it;
  });
  d3DrawEdges(ctx, projMap, col);
  d3DrawNodes(ctx, col);
  ctx.font = "600 11px system-ui,sans-serif";
  ctx.fillStyle = col.sub;
  ctx.fillText("Drag to orbit · scroll to zoom · click a node to open it in the fractal", 12, h - 10);
}

function d3DrawRings(ctx, w, h, col) {
  ctx.lineWidth = 1;
  ctx.strokeStyle = col.wire;
  for (const rg of d3State.rings) {
    ctx.beginPath();
    for (let k = 0; k <= 48; k++) {
      const a = (2 * Math.PI * k) / 48;
      const p = d3Project(rg.r * Math.cos(a), rg.y, rg.r * Math.sin(a), w, h);
      if (k === 0) ctx.moveTo(p.sx, p.sy); else ctx.lineTo(p.sx, p.sy);
    }
    ctx.stroke();
  }
}

// Edges batched into two paths: background and edges inside the lit set.
function d3DrawEdges(ctx, projMap, col) {
  const list = d3State.edgeMode === "all" ? d3State.edges : d3State.redEdges;
  const lit = d3State.lit, base = new Path2D(), hot = new Path2D();
  for (const [u, v] of list) {
    const pu = projMap.get(u), pv = projMap.get(v);
    const isHot = lit && lit.has(u) && lit.has(v);
    if (d3State.edgeMode === "lit" && !isHot) continue;
    const p = isHot ? hot : base;
    p.moveTo(pu.sx, pu.sy);
    p.lineTo(pv.sx, pv.sy);
  }
  ctx.strokeStyle = col.base; ctx.lineWidth = 0.6; ctx.stroke(base);
  ctx.strokeStyle = col.lit; ctx.lineWidth = 1.4; ctx.stroke(hot);
}

function d3DrawNodes(ctx, col) {
  const lit = d3State.lit, labels = [];
  for (const it of [...d3State.proj].sort((a, b) => a.z - b.z)) {
    const nd = it.nd, on = !lit || lit.has(nd.id);
    const isFocus = nd.id === d3State.focus, isHov = nd.id === d3State.hoverId;
    ctx.globalAlpha = on || isHov ? 1 : 0.16;
    ctx.beginPath();
    ctx.arc(it.sx, it.sy, isFocus ? it.r + 3 : (lit && on ? it.r + 1 : it.r), 0, Math.PI * 2);
    ctx.fillStyle = nd.color;
    ctx.fill();
    if (isFocus || isHov) { ctx.lineWidth = 2.2; ctx.strokeStyle = col.dark ? "#fff" : "#111827"; ctx.stroke(); }
    const mode = d3State.labelMode;
    if (isFocus || isHov || (mode === "all" && on && it.z > -0.25) || (mode === "key" && lit && on)) {
      labels.push({ it, txt: nd.id, pri: isFocus || isHov ? 2 : 1 });
    }
  }
  ctx.globalAlpha = 1;
  d3DrawLabels(ctx, labels, { txt: col.txt, halo: getComputedStyle($("#d3-stage")).backgroundColor });
}

// Labels drawn after all nodes, highest priority and nearest first; overlapping ones are skipped.
function d3DrawLabels(ctx, labels, col) {
  labels.sort((a, b) => b.pri - a.pri || b.it.z - a.it.z);
  const placed = [];
  ctx.lineJoin = "round";
  for (const l of labels) {
    const big = l.pri === 2;
    ctx.font = big ? "700 12px system-ui,sans-serif" : "600 10.5px ui-monospace,monospace";
    const x = l.it.sx + l.it.r + 5, y = l.it.sy + 3.5;
    const box = { x0: x - 2, y0: y - 11, x1: x + ctx.measureText(l.txt).width + 2, y1: y + 3 };
    if (!big && placed.some((b) => box.x0 < b.x1 && box.x1 > b.x0 && box.y0 < b.y1 && box.y1 > b.y0)) continue;
    placed.push(box);
    ctx.lineWidth = 3; ctx.strokeStyle = col.halo; ctx.strokeText(l.txt, x, y);
    ctx.fillStyle = col.txt; ctx.fillText(l.txt, x, y);
  }
}

function d3StepLoop() {
  if (!d3State.active) { d3State.raf = 0; return; }
  if (d3State.autoRot && !d3State.dragging) { d3State.yaw += 0.0045; d3Draw(); }
  d3State.raf = requestAnimationFrame(d3StepLoop);
}

function d3BindButtons() {
  $("#d3-legend").innerHTML = D3_LAYERS.map((l) => `<span class="d3-swatch"><span class="d3-dot" style="background:${l.color}"></span>${esc(l.name)}</span>`).join("");
  $("#d3-rot").addEventListener("click", (e) => {
    d3State.autoRot = !d3State.autoRot;
    e.target.classList.toggle("active", d3State.autoRot);
  });
  $("#d3-reset").addEventListener("click", () => { Object.assign(d3State, { yaw: 0.55, pitch: 0.24, zoom: 1.0 }); d3Draw(); });
  $("#d3-lbl").addEventListener("click", (e) => {
    const m = { key: "all", all: "min", min: "key" }[d3State.labelMode];
    d3State.labelMode = m;
    e.target.textContent = "Labels: " + { key: "Key", all: "All", min: "Minimal" }[m];
    d3Draw();
  });
  $("#d3-edge").addEventListener("click", (e) => {
    const m = { reduced: "lit", lit: "all", all: "reduced" }[d3State.edgeMode];
    d3State.edgeMode = m;
    e.target.textContent = "Edges: " + { reduced: "Reduced", lit: "Lit only", all: "All" }[m];
    d3Draw();
  });
}

function d3HitAt(ev) {
  const r = $("#d3-canvas").getBoundingClientRect();
  const x = ev.clientX - r.left, y = ev.clientY - r.top;
  let best = null, bestD = 15;
  for (const it of d3State.proj) {
    const d = Math.hypot(it.sx - x, it.sy - y);
    if (d < Math.max(it.r + 5, 10) && (!best || d < bestD || (Math.abs(d - bestD) < 3 && it.z > best.z))) { best = it; bestD = d; }
  }
  return { best, x, y };
}

function d3Hover(ev) {
  const { best, x, y } = d3HitAt(ev), tip = $("#d3-tip");
  const nid = best ? best.nd.id : null;
  if (nid !== d3State.hoverId) { d3State.hoverId = nid; d3Draw(); }
  if (!best) { tip.hidden = true; return; }
  tip.hidden = false;
  tip.style.left = Math.min(x + 14, $("#d3-canvas").clientWidth - 270) + "px";
  tip.style.top = Math.max(8, y - 10) + "px";
  tip.innerHTML = `<strong>${esc(best.nd.id)}</strong><br>${esc((best.nd.sub || "").slice(0, 110))}`;
}

function d3BindCanvas() {
  const canvas = $("#d3-canvas");
  canvas.addEventListener("pointerdown", (ev) => {
    Object.assign(d3State, { dragging: true, moved: false, lastX: ev.clientX, lastY: ev.clientY });
    if (d3State.autoRot) { d3State.autoRot = false; $("#d3-rot").classList.remove("active"); }
    canvas.setPointerCapture(ev.pointerId);
  });
  canvas.addEventListener("pointermove", (ev) => {
    if (!d3State.dragging) { d3Hover(ev); return; }
    const dx = ev.clientX - d3State.lastX, dy = ev.clientY - d3State.lastY;
    if (Math.abs(dx) > 2 || Math.abs(dy) > 2) d3State.moved = true;
    Object.assign(d3State, { lastX: ev.clientX, lastY: ev.clientY, yaw: d3State.yaw + dx * 0.008,
      pitch: Math.max(-1.25, Math.min(1.25, d3State.pitch + dy * 0.008)) });
    $("#d3-tip").hidden = true;
    d3Draw();
  });
  canvas.addEventListener("pointerup", (ev) => {
    const click = d3State.dragging && !d3State.moved;
    d3State.dragging = false;
    const { best } = click ? d3HitAt(ev) : {};
    if (best && d3State.onPick) d3State.onPick(best.nd.id);
  });
  canvas.addEventListener("pointerleave", () => { d3State.hoverId = null; $("#d3-tip").hidden = true; d3Draw(); });
  canvas.addEventListener("wheel", (ev) => {
    ev.preventDefault();
    d3State.zoom = Math.max(0.55, Math.min(2.6, d3State.zoom * (ev.deltaY > 0 ? 0.92 : 1.09)));
    d3Draw();
  }, { passive: false });
  window.addEventListener("resize", () => { if (d3State.active) d3Draw(); });
}

/** Build once, start the animation loop, redraw. */
function d3Init() {
  if (!d3State.ready) {
    d3State.ready = true;
    d3BuildAll();
    d3BindButtons();
    d3BindCanvas();
  }
  d3Draw();
  if (!d3State.raf) d3State.raf = requestAnimationFrame(d3StepLoop);
}
