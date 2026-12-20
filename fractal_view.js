// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Fractal view: the core (P00, N lines, P01-P10) is a seed pattern; every higher module is drawn as a
// scaled copy of that seed with the core modules it reuses lit, orbited by copies of the modules it builds on.
// Uses globals from index.html: DATA, MODS, $, esc, D3_LAYERS, d3LayerOf, ALL_CARDS, SPECIAL, EXPLAINERS, CARDS.

const FR_CORE = [
  { key: "P00", name: "P00 foundations", ring: 0.24, test: (n) => n.startsWith("P00") },
  { key: "N", name: "N number lines", ring: 0.55, test: (n) => /^N\d/.test(n) },
  { key: "P01-P10", name: "P01–P10 cylinders & polyhedra", ring: 0.84,
    test: (n) => { const m = /^P(\d+)/.exec(n); return !!m && +m[1] >= 1 && +m[1] <= 10; } }
];
const FR_ROOT = "__ENGINE__";

const FR = {
  ready: false, path: [], items: [], hover: null, selCore: null,
  core: new Map(), seed: [], closure: new Map(), kids: new Map(), users: new Map(), sinks: []
};

function frCoreKey(n) {
  const g = FR_CORE.find((c) => c.test(n));
  return g ? g.key : null;
}

// All modules a module depends on, directly or not (memoised).
function frClosure(n) {
  if (FR.closure.has(n)) return FR.closure.get(n);
  FR.closure.set(n, new Set());
  const s = new Set();
  for (const d of MODS.get(n).imports) { s.add(d); frClosure(d).forEach((x) => s.add(x)); }
  FR.closure.set(n, s);
  return s;
}

// Seed: fixed unit-disc position for every core module, one ring per core part.
function frBuildSeed() {
  for (const g of FR_CORE) {
    const names = DATA.modules.map((m) => m.name).filter(g.test).sort();
    names.forEach((n, i) => {
      const t = -Math.PI / 2 + (2 * Math.PI * i) / names.length;
      const ring = g.key === "P00" && n === "P00_NumberLine" ? 0 : g.ring;
      FR.core.set(n, g.key);
      FR.seed.push({ name: n, key: g.key, x: ring * Math.cos(t), y: ring * Math.sin(t) });
    });
  }
}

// Non-core imports with redundant ones dropped (an import already reached through another import).
function frBuildKids() {
  const upper = DATA.modules.map((m) => m.name).filter((n) => !FR.core.has(n));
  upper.forEach((n) => FR.users.set(n, []));
  for (const n of upper) {
    const imp = MODS.get(n).imports.filter((d) => !FR.core.has(d));
    const red = imp.filter((d) => !imp.some((o) => o !== d && frClosure(o).has(d)));
    red.sort((a, b) => frClosure(b).size - frClosure(a).size || a.localeCompare(b));
    FR.kids.set(n, red);
    imp.forEach((d) => FR.users.get(d).push(n));
  }
  FR.sinks = upper.filter((n) => !FR.users.get(n).length).sort((a, b) => frClosure(b).size - frClosure(a).size);
  FR.kids.set(FR_ROOT, FR.sinks);
}

// Core reuse of a module: counts per core part, split into direct and indirect.
function frReuse(n) {
  const direct = new Set(MODS.get(n).imports), all = frClosure(n);
  return FR_CORE.map((g) => {
    const members = FR.seed.filter((s) => s.key === g.key);
    return { g, total: members.length, direct: members.filter((s) => direct.has(s.name)).length,
      all: members.filter((s) => all.has(s.name)).length };
  });
}

function frFocus() { return FR.path[FR.path.length - 1]; }

function frColors() {
  const cs = getComputedStyle($("#fr-stage"));
  return { page: cs.backgroundColor, ink: cs.getPropertyValue("--ink").trim() || "#1f2937",
    ink2: cs.getPropertyValue("--ink2").trim() || "#6b7280", line: cs.getPropertyValue("--line").trim() || "#d1d5db",
    accent: cs.getPropertyValue("--accent").trim() || "#0f766e" };
}

function frResize(canvas) {
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  const rect = canvas.getBoundingClientRect();
  if (canvas.width !== Math.round(rect.width * dpr) || canvas.height !== Math.round(rect.height * dpr)) {
    canvas.width = Math.round(rect.width * dpr);
    canvas.height = Math.round(rect.height * dpr);
  }
  const ctx = canvas.getContext("2d");
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  return { ctx, w: rect.width, h: rect.height };
}

// One copy of the seed at (x, y, r) for module n: lit = reused directly, half = indirectly, faint = unused.
function frGlyph(ctx, n, x, y, r, col, hot) {
  const isRoot = n === FR_ROOT;
  const direct = isRoot ? null : new Set(MODS.get(n).imports), all = isRoot ? null : frClosure(n);
  ctx.beginPath(); ctx.arc(x, y, r, 0, 2 * Math.PI);
  ctx.fillStyle = col.page; ctx.fill();
  ctx.lineWidth = hot ? 2.5 : 1.2;
  ctx.strokeStyle = hot ? col.accent : (isRoot ? col.ink2 : D3_LAYERS[d3LayerOf(n)].color);
  ctx.stroke();
  if (r >= 14) {
    ctx.lineWidth = 0.6; ctx.strokeStyle = col.line;
    for (const g of FR_CORE) { ctx.beginPath(); ctx.arc(x, y, g.ring * r * 0.9, 0, 2 * Math.PI); ctx.stroke(); }
  }
  const dr = Math.max(0.7, r * 0.032);
  for (const s of FR.seed) {
    const lit = isRoot || direct.has(s.name), half = !lit && all.has(s.name);
    const sel = FR.selCore === s.name;
    ctx.beginPath();
    ctx.arc(x + s.x * r * 0.9, y + s.y * r * 0.9, (lit ? dr * 1.35 : dr) * (sel ? 2.2 : 1), 0, 2 * Math.PI);
    ctx.globalAlpha = lit ? 1 : (half ? 0.45 : 0.18);
    ctx.fillStyle = lit || half ? D3_LAYERS[d3LayerOf(s.name)].color : col.ink2;
    ctx.fill();
    if (sel) { ctx.globalAlpha = 1; ctx.lineWidth = 1.5; ctx.strokeStyle = col.ink; ctx.stroke(); }
  }
  ctx.globalAlpha = 1;
}

// Orbit layout: centre glyph, its kids on a ring, and each kid's kids on a smaller ring (same rule, scaled).
// A single kid continues the chain outward at 0.72 scale without using up a nesting level (max 10 steps).
function frOrbit(n, x, y, r, depth, out, parent, steps = 0) {
  out.push({ id: n, x, y, r, depth, parent, center: !parent });
  const kids = FR.kids.get(n) || [];
  if (!kids.length || depth >= 2 || r < 10) return;
  if (kids.length === 1 && depth === 0 && n !== FR_ROOT && steps < 10) {
    const t = parent ? Math.atan2(y - parent.y, x - parent.x) : -Math.PI / 2;
    const d = r * 1.95;
    frOrbit(kids[0], x + d * Math.cos(t), y + d * Math.sin(t), r * 0.72, depth, out, { x, y }, steps + 1);
    return;
  }
  const ringR = depth === 0 ? r * 2.25 : r * 1.9;
  const kr = Math.min(r * (depth === 0 ? 0.52 : 0.42), (Math.PI * ringR / kids.length) * 0.8);
  const t0 = parent ? Math.atan2(y - parent.y, x - parent.x) - Math.PI / 2 : -Math.PI / 2;
  const full = !parent;
  kids.forEach((k, i) => {
    const t = full ? t0 + (2 * Math.PI * i) / kids.length : t0 + Math.PI * (i + 0.5) / kids.length;
    frOrbit(k, x + ringR * Math.cos(t), y + ringR * Math.sin(t), kr, depth + 1, out, { x, y }, steps);
  });
}

// Lay the orbit out in unit space, then scale and centre its bounding box (plus label room) on the canvas.
function frFit(w, h) {
  const raw = [];
  frOrbit(frFocus(), 0, 0, 100, 0, raw, null);
  const x0 = Math.min(...raw.map((i) => i.x - i.r)), x1 = Math.max(...raw.map((i) => i.x + i.r));
  const y0 = Math.min(...raw.map((i) => i.y - i.r)), y1 = Math.max(...raw.map((i) => i.y + i.r + 14));
  const s = Math.min((w - 40) / (x1 - x0), (h - 40) / (y1 - y0), (Math.min(w, h) * 0.3) / 100);
  const ox = w / 2 - ((x0 + x1) / 2) * s, oy = h / 2 - ((y0 + y1) / 2) * s;
  const map = (p) => p && { x: ox + p.x * s, y: oy + p.y * s };
  return raw.map((i) => ({ ...i, x: ox + i.x * s, y: oy + i.y * s, r: i.r * s, parent: map(i.parent) }));
}

function frDraw() {
  const canvas = $("#fr-canvas");
  if (!canvas || !FR.ready) return;
  const { ctx, w, h } = frResize(canvas);
  if (w < 10 || h < 10) return;
  const col = frColors();
  ctx.clearRect(0, 0, w, h);
  const items = frFit(w, h);
  FR.items = items;
  ctx.lineWidth = 1; ctx.strokeStyle = col.line;
  for (const it of items) {
    if (!it.parent) continue;
    ctx.beginPath(); ctx.moveTo(it.parent.x, it.parent.y); ctx.lineTo(it.x, it.y); ctx.stroke();
  }
  for (const it of [...items].sort((a, b) => b.depth - a.depth)) {
    frGlyph(ctx, it.id, it.x, it.y, it.r, col, FR.hover && FR.hover.id === it.id && FR.hover.depth === it.depth);
  }
  frDrawLabels(ctx, items, col);
}

function frDrawLabels(ctx, items, col) {
  const placed = [];
  ctx.lineJoin = "round";
  for (const it of items) {
    if (it.depth === 2 || it.r < 14) continue;
    const txt = it.id === FR_ROOT ? "Core seed: P00 · N lines · P01–P10" : it.id;
    ctx.font = it.center ? "700 13px system-ui,sans-serif" : "600 10.5px ui-monospace,monospace";
    const tw = ctx.measureText(txt).width, x = it.x - tw / 2, y = it.y + it.r + (it.center ? 18 : 12);
    const box = { x0: x - 2, y0: y - 11, x1: x + tw + 2, y1: y + 3 };
    if (!it.center && placed.some((b) => box.x0 < b.x1 && box.x1 > b.x0 && box.y0 < b.y1 && box.y1 > b.y0)) continue;
    placed.push(box);
    ctx.lineWidth = 4; ctx.strokeStyle = col.page; ctx.strokeText(txt, x, y);
    ctx.fillStyle = col.ink; ctx.fillText(txt, x, y);
  }
}

function frCrumbs() {
  $("#fr-crumbs").innerHTML = FR.path.map((n, i) =>
    `<button class="btn${i === FR.path.length - 1 ? " fbtn active" : ""}" data-frlvl="${i}">${esc(n === FR_ROOT ? "Engine" : n)}</button>`
  ).join(" › ");
  $("#fr-crumbs").querySelectorAll("[data-frlvl]").forEach((b) =>
    b.addEventListener("click", () => frGo(FR.path.slice(0, +b.dataset.frlvl + 1))));
}

function frGo(path) {
  FR.path = path;
  FR.hover = null;
  frCrumbs();
  frPanel();
  frDraw();
}

function frReuseTable(n) {
  return `<table class="fr-reuse"><tr><th>Core part</th><th>Direct</th><th>Direct + indirect</th></tr>` +
    frReuse(n).map((r) => `<tr><td>${esc(r.g.name)}</td><td>${r.direct} / ${r.total}</td><td>${r.all} / ${r.total}</td></tr>`).join("") +
    `</table>`;
}

function frModBtns(list) {
  return list.map((d) => `<button class="d3-chip-btn" data-frgo="${esc(d)}">${esc(d)}</button>`).join("") || `<span class="legend">None</span>`;
}

function frPanel() {
  const n = frFocus();
  let h;
  if (n === FR_ROOT) {
    h = `<div class="num">Whole engine</div><h2 style="margin:4px 0">Core seed</h2>` +
      `<p style="font-size:13px">${FR.seed.length} core modules: ` + FR_CORE.map((g) => `${esc(g.name)} (${FR.seed.filter((s) => s.key === g.key).length})`).join(", ") +
      `. Every module above the core is drawn as a copy of this seed with the core modules it reuses lit.</p>` +
      `<div class="lbl">Top modules (${FR.sinks.length}, no other module above the core imports them)</div>${frModBtns(FR.sinks)}`;
  } else {
    const m = MODS.get(n);
    h = `<div class="num">${esc(D3_LAYERS[d3LayerOf(n)].name)}</div><h2 style="margin:4px 0"><code>${esc(n)}.v</code></h2>` +
      `<p style="font-size:13px">${esc(m.title)}</p>` +
      `<p class="legend">${m.lines} lines · <a href="engine/${esc(n)}.v">source</a> · <a href="#" data-mod="${esc(n)}">Coq modules tab</a></p>` +
      `<div class="lbl">Core reuse</div>${frReuseTable(n)}` +
      `<div class="lbl">Built on (${FR.kids.get(n).length} modules above the core, redundant imports dropped)</div>${frModBtns(FR.kids.get(n))}` +
      `<div class="lbl">Used by (${FR.users.get(n).length})</div>${frModBtns(FR.users.get(n).slice(0, 40))}`;
  }
  if (FR.selCore) {
    h = `<p class="legend">Highlighted core module: <code>${esc(FR.selCore)}</code> (enlarged dot in every copy) · ` +
      `<button class="d3-chip-btn" data-frclear="1">clear</button></p>` + h;
  }
  const ent = frEntity();
  h += `<div id="fr-cards">${frCardsHtml(ent)}</div><div id="fr-code"></div>`;
  const panel = $("#fr-panel");
  panel.innerHTML = h;
  panel.scrollTop = 0;
  panel.querySelectorAll("[data-frgo]").forEach((b) => b.addEventListener("click", () => frOpen(b.dataset.frgo)));
  panel.querySelectorAll("[data-frclear]").forEach((b) => b.addEventListener("click", () => { FR.selCore = null; frPanel(); frDraw(); }));
  math($("#fr-cards"));
  frLoadCode(ent);
}

// Selected entity: the clicked core module if any, else the centre module (null at the engine root).
function frEntity() {
  if (FR.selCore) return FR.selCore;
  const n = frFocus();
  return n === FR_ROOT ? null : n;
}

// Cards that name the module, and cards that only reach it through their dependency chain.
function frCardsFor(n) {
  const mainMod = (c) => c.main_decl && c.main_decl.coq ? c.main_decl.coq.split(".")[0] : null;
  const direct = ALL_CARDS.filter((c) => c.modules.includes(n) || mainMod(c) === n);
  const via = ALL_CARDS.filter((c) => !direct.includes(c) &&
    [...c.modules, mainMod(c)].some((m) => m && MODS.has(m) && frClosure(m).has(n)));
  return { direct, via };
}

function frCardHtml(c) {
  return EXPLAINERS.includes(c) ? resultRow(c, "explainer", ` <span class="chip chip-explainer">${esc(c.badge || "SBP Explainer")}</span>`, "")
    : statementCard(c);
}

function frCardsHtml(n) {
  if (!n) {
    return `<div class="lbl">Explainers for the core (${EXPLAINERS.length})</div><div class="grid">${EXPLAINERS.map(frCardHtml).join("")}</div>`;
  }
  const { direct, via } = frCardsFor(n);
  const link = (c) => `<a href="${page(c, "-workbook.html")}">${esc(c.title)}</a>`;
  return `<div class="lbl">Cards using <code>${esc(n)}</code> directly (${direct.length})</div>` +
    (direct.length ? `<div class="grid">${direct.map(frCardHtml).join("")}</div>` : `<span class="legend">None</span>`) +
    `<details style="margin:8px 0"><summary class="lbl">Cards that reach it through their dependencies (${via.length})</summary>` +
    `<p style="font-size:13px">${via.map(link).join(" · ") || "None"}</p></details>`;
}

// Coq source of the selected module, fetched from engine/ (needs the page served over http).
function frLoadCode(n) {
  const host = $("#fr-code");
  if (!host || !n) return;
  host.innerHTML = `<div class="lbl">Source: <a href="engine/${esc(n)}.v"><code>engine/${esc(n)}.v</code></a></div><p class="legend">Loading…</p>`;
  FR.codeFor = n;
  fetch(`engine/${encodeURIComponent(n)}.v`)
    .then((r) => (r.ok ? r.text() : Promise.reject(r.status)))
    .then((txt) => {
      if (FR.codeFor !== n) return;
      const body = txt.split("\n").map((l, i) => `<span class="ln">${i + 1}</span>${esc(l)}`).join("\n");
      host.innerHTML = `<div class="lbl">Source: <a href="engine/${esc(n)}.v"><code>engine/${esc(n)}.v</code></a> (${MODS.get(n).lines} lines)</div><pre>${body}</pre>`;
    })
    .catch(() => {
      if (FR.codeFor === n) host.querySelector("p").textContent = "Source not loadable here (open the page over http, not file://). Use the link above.";
    });
}

// Open a module: core modules are highlighted in every copy, others become the centre.
function frOpen(n) {
  if (!MODS.has(n)) return;
  if (FR.core.has(n)) { FR.selCore = n; frPanel(); frDraw(); return; }
  const at = FR.path.indexOf(n);
  frGo(at >= 0 ? FR.path.slice(0, at + 1) : [...FR.path, n]);
}

function frHit(ev) {
  const r = $("#fr-canvas").getBoundingClientRect();
  const x = ev.clientX - r.left, y = ev.clientY - r.top;
  let best = null;
  for (const it of FR.items) {
    if (Math.hypot(it.x - x, it.y - y) <= Math.max(it.r, 6) && (!best || it.r < best.r)) best = it;
  }
  let dot = null;
  if (best && best.r >= 40) {
    for (const s of FR.seed) {
      if (Math.hypot(best.x + s.x * best.r * 0.9 - x, best.y + s.y * best.r * 0.9 - y) < Math.max(4, best.r * 0.05)) dot = s.name;
    }
  }
  return { best, dot, x, y };
}

function frTip(hit) {
  const tip = $("#fr-tip"), { best, dot, x, y } = hit;
  if (!best) { tip.hidden = true; return; }
  tip.hidden = false;
  tip.style.left = Math.min(x + 14, $("#fr-canvas").clientWidth - 290) + "px";
  tip.style.top = Math.max(8, y - 10) + "px";
  if (dot) { tip.innerHTML = `<strong>${esc(dot)}</strong><br>${esc((MODS.get(dot).title || "").slice(0, 110))}<br>click to highlight in every copy`; return; }
  if (best.id === FR_ROOT) { tip.innerHTML = `<strong>Core seed</strong><br>${FR.seed.length} core modules`; return; }
  const ru = frReuse(best.id).map((r) => `${r.g.key} ${r.all}/${r.total}`).join(" · ");
  tip.innerHTML = `<strong>${esc(best.id)}</strong><br>${esc((MODS.get(best.id).title || "").slice(0, 110))}<br>core reused: ${ru}<br>` +
    `built on ${FR.kids.get(best.id).length} modules above the core · click to open`;
}

function frBindControls() {
  const sel = $("#fr-card");
  const opt = (c, pre) => `<option value="${esc(c.slug)}">${esc(pre + c.title)}</option>`;
  sel.innerHTML = `<option value="">Open a theorem's module…</option>` +
    `<optgroup label="Standalone Monographs">${SPECIAL.map((c) => opt(c, "★ ")).join("")}</optgroup>` +
    `<optgroup label="SBP Explainers">${EXPLAINERS.map((c) => opt(c, `E${String(c.index).padStart(2, "0")} · `)).join("")}</optgroup>` +
    `<optgroup label="Statement Cards">${CARDS.map((c) => opt(c, `#${String(c.index).padStart(2, "0")} · `)).join("")}</optgroup>`;
  sel.addEventListener("change", () => {
    const c = ALL_CARDS.find((x) => x.slug === sel.value);
    const m = c && c.main_decl && c.main_decl.coq ? c.main_decl.coq.split(".")[0] : (c && c.modules[0]);
    if (m && MODS.has(m)) frGo(FR.core.has(m) ? [FR_ROOT] : [FR_ROOT, m]);
    if (m && FR.core.has(m)) { FR.selCore = m; frPanel(); frDraw(); }
  });
  $("#fr-find-list").innerHTML = DATA.modules.map((m) => `<option value="${esc(m.name)}">`).join("");
  $("#fr-find").addEventListener("change", (e) => {
    const q = e.target.value.trim().toLowerCase();
    const hit = DATA.modules.find((m) => m.name.toLowerCase() === q) || DATA.modules.find((m) => m.name.toLowerCase().startsWith(q));
    if (hit) frOpen(hit.name);
  });
  $("#fr-up").addEventListener("click", () => { if (FR.path.length > 1) frGo(FR.path.slice(0, -1)); });
}

function frBindCanvas() {
  const canvas = $("#fr-canvas");
  canvas.addEventListener("pointermove", (ev) => {
    const hit = frHit(ev);
    const key = hit.best ? hit.best.id + "@" + hit.best.depth : null;
    if (key !== (FR.hover ? FR.hover.id + "@" + FR.hover.depth : null)) { FR.hover = hit.best; frDraw(); }
    frTip(hit);
  });
  canvas.addEventListener("pointerleave", () => { FR.hover = null; $("#fr-tip").hidden = true; frDraw(); });
  canvas.addEventListener("click", (ev) => {
    const { best, dot } = frHit(ev);
    $("#fr-tip").hidden = true;
    if (dot) { FR.selCore = FR.selCore === dot ? null : dot; frPanel(); frDraw(); return; }
    if (!best) { if (FR.path.length > 1) frGo(FR.path.slice(0, -1)); return; }
    if (best.depth > 0) frOpen(best.id);
  });
  window.addEventListener("resize", () => { if (!$("#fractal").hidden) frDraw(); });
}

// Entry point, called when the Fractal tab is shown.
function fractalShow() {
  if (!FR.ready) {
    frBuildSeed();
    frBuildKids();
    FR.ready = true;
    frBindControls();
    frBindCanvas();
    FR.path = [FR_ROOT];
    frCrumbs();
    frPanel();
  }
  frDraw();
}

// Default tab, plus deep links: #fractal opens the tab; #fractal/<Module> opens that module.
if (!location.hash || location.hash === "#" || location.hash.startsWith("#fractal")) {
  showTab("fractal");
  const target = decodeURIComponent(location.hash.slice("#fractal/".length));
  if (location.hash.startsWith("#fractal/") && MODS.has(target)) frOpen(target);
}
