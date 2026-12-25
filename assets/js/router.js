// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Hash routes (#tab/view/arg), top bar state and the left sidebar.
import { $, esc } from "./core.js";
import { P00_ID, renderSbp, sbpEntries } from "./sbp.js";
import { PAPER_CATALOG, PAPER_GROUPS, pubId, pubShort, renderPub } from "./pubs.js";
import { showMod } from "./views.js";
import { d3State } from "./engine3d.js";
import { ENG, engineShow } from "./engine.js";

// Old single-page tab hashes mapped to the new routes.
const LEGACY = { fractal: "engine/fractal", statements: "engine/fractal", "3dview": "engine/fractal",
  decls: "engine/decls", modules: "engine/modules", monographs: "pubs", openai: "pubs/openai", anthropic: "pubs/anthropic" };

const ROUTE = { tab: "home", view: "", arg: "" };

/** Parse a hash into { tab, view, arg }, applying legacy names and tab defaults. */
export function routeParse(hash) {
  let h = decodeURIComponent((hash || "").replace(/^#/, ""));
  const [head, ...tail] = h.split("/");
  if (LEGACY[head]) h = [LEGACY[head], ...tail].join("/");
  const parts = h.split("/");
  const tab = ["home", "sbp", "arduino", "microcode", "riscv", "llm", "engine", "pubs", "help"].includes(parts[0]) ? parts[0] : "home";
  let view = parts[1] || "", arg = parts.slice(2).join("/");
  if (tab === "sbp" && !view) view = P00_ID;
  if (tab === "engine" && !["fractal", "decls", "modules"].includes(view)) { arg = ""; view = "fractal"; }
  if (tab === "pubs" && !view) view = pubId(PAPER_CATALOG[0]);
  return { tab, view, arg };
}

/** Record the current engine sub-route in the URL without adding history. */
export function routeNote(path) {
  if (ROUTE.tab !== "engine" || ROUTE.view !== "fractal") return;
  const h = "#engine/" + path.replace(/^engine\//, "");
  if (location.hash === h) return;
  try { history.replaceState(null, "", h); } catch (_e) { /* file:// pages may refuse history updates */ }
}

function sideLink(href, num, label, on) {
  return `<a href="${href}"${on ? ' aria-current="true"' : ""}>${num ? `<span class="num">${esc(num)}</span>` : ""}${esc(label)}</a>`;
}

function sideNav(r) {
  if (r.tab === "sbp") {
    return `<div class="side-h">SBP</div>` + sbpEntries().map((e) => sideLink("#sbp/" + e.id, e.num, e.label, r.view === e.id)).join("");
  }
  if (r.tab === "engine") {
    return `<div class="side-h">Analytic Engine</div>` +
      sideLink("#engine/fractal", "", "Fractal navigator", r.view === "fractal") +
      sideLink("#engine/decls", "", "Declarations", r.view === "decls") +
      sideLink("#engine/modules", "", "Coq modules", r.view === "modules");
  }
  if (r.tab === "riscv") {
    return `<div class="side-h">SBP RISCV</div>` +
      sideLink("#riscv/overview", "", "3 Standalone Options", !r.view || r.view === "overview") +
      sideLink("#riscv/compare", "", "Options Comparison", r.view === "compare") +
      sideLink("#riscv/matrix", "", "34-Op Support Matrix", r.view === "matrix") +
      sideLink("#riscv/bench", "", "Stock vs SBP Bench", r.view === "bench") +
      sideLink("#riscv/artifacts", "", "Artifacts & Docs", r.view === "artifacts");
  }
  if (r.tab === "llm") {
    return `<div class="side-h">LLM on SBP</div>` +
      sideLink("#llm/overview", "", "Exact Integer Kernels", !r.view || r.view === "overview") +
      sideLink("#llm/lines", "", "N-Series LLM Map", r.view === "lines") +
      sideLink("#llm/bench", "", "Verified Benchmarks", r.view === "bench") +
      sideLink("#llm/artifacts", "", "Artifacts & Docs", r.view === "artifacts");
  }
  if (r.tab === "pubs") {
    return PAPER_GROUPS.map((g) => {
      const list = PAPER_CATALOG.filter((p) => p.group === g.id);
      return list.length ? `<div class="side-h">${esc(g.label)}</div>` + list.map((p) => sideLink("#pubs/" + pubId(p), "", pubShort(p), r.view === pubId(p))).join("") : "";
    }).join("") +
      `<div class="side-h">Releases</div>` +
      sideLink("#pubs/openai", "", "OpenAI, Dec 2026", r.view === "openai") +
      sideLink("#pubs/anthropic", "", "Anthropic, Nov–Dec 2026", r.view === "anthropic");
  }
  return "";
}

// Which <section> shows the route, rendering its content first when needed.
function routeSection(r) {
  if (r.tab === "home") return "v-home";
  if (r.tab === "help") return "v-help";
  if (r.tab === "arduino") return "v-arduino";
  if (r.tab === "microcode") return "v-microcode";
  if (r.tab === "riscv") return "v-riscv";
  if (r.tab === "llm") return "v-llm";
  if (r.tab === "sbp") return renderSbp(r.view) ? "v-sbp" : null;
  if (r.tab === "engine") return "v-" + (r.view === "fractal" ? "engine" : r.view);
  if (r.view === "openai" || r.view === "anthropic") return "v-" + r.view;
  return renderPub(r.view) ? "v-pub" : null;
}

/** Show the route in the location hash. */
export function routeApply() {
  ENG.onRouteNote = routeNote;
  let r = routeParse(location.hash);
  let sec = routeSection(r);
  if (!sec) { r = routeParse("#" + r.tab); sec = routeSection(r); }
  Object.assign(ROUTE, r);
  document.querySelectorAll("#main > section").forEach((s) => (s.hidden = s.id !== sec));
  document.querySelectorAll(".topbar [data-top]").forEach((a) => {
    if (a.dataset.top === r.tab) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current");
  });
  const nav = sideNav(r);
  $("#shell").classList.toggle("empty-side", !nav);
  $("#side-nav").innerHTML = nav;
  const key = r.tab + "/" + r.view;
  document.querySelectorAll(".side-ctl").forEach((c) => (c.hidden = c.dataset.view !== key));
  d3State.active = r.tab === "engine" && r.view === "fractal";
  if (d3State.active) engineShow(r.arg);
  if (r.tab === "engine" && r.view === "modules" && r.arg) showMod(r.arg);
  if ((r.tab === "riscv" || r.tab === "llm") && r.view) {
    const target = document.getElementById(r.tab + "-" + r.view);
    if (target) { target.scrollIntoView({ behavior: "smooth", block: "start" }); return; }
  }
  window.scrollTo(0, 0);
}
