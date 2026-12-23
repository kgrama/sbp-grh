// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Analytic Engine: keeps the 3D view and the card pane in step with the fractal navigator.
import { $, CARDS, MODS, esc, getStFilter, math } from "./core.js";
import { statementCard } from "./views.js";
import { d3Init, d3SetLit, d3State } from "./engine3d.js";
import { FR, FR_ROOT, frDraw, frEntity, frFocus, frGo, frOpen, frOrbit, frPanel, fractalShow } from "./fractal_view.js";

export const ENG = { mods: null, focus: null, onRouteNote: null };

/** Modules the fractal currently draws around its focus (the focus, its kids and their kids). */
function engSubtree() {
  const raw = [];
  frOrbit(frFocus(), 0, 0, 100, 0, raw, null);
  return new Set(raw.map((i) => i.id).filter((n) => n !== FR_ROOT));
}

const engMainMod = (c) => (c.main_decl && c.main_decl.coq ? c.main_decl.coq.split(".")[0] : null);

/** Statement cards that use any module in the set; all cards when the set is null. */
function engCardsFor(mods) {
  if (!mods) return CARDS;
  return CARDS.filter((c) => c.modules.some((m) => mods.has(m)) || mods.has(engMainMod(c)));
}

function engHead(focus, mods) {
  if (!focus) {
    return `<h2>Whole engine</h2><p>All ${CARDS.length} statement cards. Open a module in the fractal to narrow the list.</p>`;
  }
  const m = MODS.get(focus);
  const scope = FR.selCore ? "this core module" : `this module and the ${mods.size - 1} modules drawn around it`;
  return `<h2><code>${esc(focus)}</code></h2><p>${esc(m ? m.title : "")}</p>` +
    `<p class="legend">Statement cards using ${scope}.</p>`;
}

/** Render the card pane for the current fractal focus and status filter. */
export function renderEngineCards() {
  const host = $("#eng-cards");
  if (!host) return;
  const stFilter = getStFilter();
  const all = engCardsFor(ENG.mods);
  const items = all.filter((c) => stFilter === "all" || c.status === stFilter);
  const direct = ENG.focus ? items.filter((c) => c.modules.includes(ENG.focus) || engMainMod(c) === ENG.focus) : [];
  const rest = items.filter((c) => !direct.includes(c));
  const block = (t, list) => list.length ? `<div class="lbl">${t} (${list.length})</div><div class="grid">${list.map(statementCard).join("")}</div>` : "";
  host.innerHTML = (block(`Using <code>${esc(ENG.focus || "")}</code> directly`, direct) +
    block(ENG.focus ? "Using modules drawn around it" : "Statement cards", rest)) ||
    `<p class="legend">No statement card uses these modules${stFilter === "all" ? "" : " with this status"}.</p>`;
  math(host);
}

/** Called by the fractal after every focus change. */
export function engineSync() {
  const focus = frEntity();
  const sub = frFocus() === FR_ROOT ? null : engSubtree();
  ENG.focus = focus;
  ENG.mods = FR.selCore ? new Set([FR.selCore]) : sub;
  if (d3State.ready) d3SetLit(sub && FR.selCore ? new Set([...sub, FR.selCore]) : sub, focus);
  $("#eng-head").innerHTML = engHead(focus, ENG.mods || new Set());
  renderEngineCards();
  if (ENG.onRouteNote) ENG.onRouteNote("engine/fractal" + (focus ? "/" + focus : ""));
}

/** Show the Analytic Engine; optionally open a module in the fractal. */
export function engineShow(mod) {
  d3State.onPick = (id) => frOpen(id);
  FR.onSync = engineSync;
  d3Init();
  fractalShow();
  if (mod && MODS.has(mod) && frEntity() !== mod) {
    if (FR.core.has(mod)) { FR.selCore = mod; frPanel(); frDraw(); }
    else frGo([FR_ROOT, mod]);
  } else {
    engineSync();
  }
}
