// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Shared helpers and constants derived from window.DATA.
export const DATA = globalThis.DATA;
export const $ = (s) => document.querySelector(s);
export const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
export const prose = (s) => esc(s).replace(/`([^`]+)`/g, "<code>$1</code>");
export const STATUS = { "proved": "Proved in Coq", "conditional": "Conditional in Coq",
  "special-case": "Special case in Coq", "stated-only": "Stated only" };
export const AX = { "closed": "no axioms", "std-axioms": "stdlib axioms only", "section-vars": "section hypotheses",
  "extra-axioms": "extra axioms", "missing": "not found" };
export const CARDS = DATA.cards;
export const EXPLAINERS = DATA.explainers || [];
export const SPECIAL = DATA.special || [];
export const ALL_CARDS = [...EXPLAINERS, ...SPECIAL, ...CARDS];
export const HW = DATA.hardware || {};
export const noteBlock = (s) => {
  const m = /^([^:]{1,40}):\s*(.*)$/s.exec(s || "");
  const head = m ? m[1] : "Details", body = m ? m[2] : (s || "");
  return `<details class="st-note"><summary>${esc(head)}</summary><p>${prose(body)}</p></details>`;
};
export const MODS = new Map(DATA.modules.map((m) => [m.name, m]));
export const USED = new Map(DATA.modules.map((m) => [m.name, []]));
DATA.modules.forEach((m) => m.imports.forEach((i) => USED.get(i) && USED.get(i).push(m.name)));
let stFilter = "all";
export const getStFilter = () => stFilter;
export const setStFilter = (v) => { stFilter = v; };
export const math = (el) => window.renderMathInElement && window.renderMathInElement(el, { delimiters: [
  { left: "$$", right: "$$", display: true }, { left: "$", right: "$", display: false }], throwOnError: false });
const SPECIAL_PDF = {
  "ns-erh": "papers/ns-erh.pdf",
  "rh-discretization": "papers/rh-discretization-monograph.pdf"
};
export const page = (c, kind) => (kind === ".pdf" && SPECIAL_PDF[c.slug]) ? SPECIAL_PDF[c.slug] : `papers/cards/${c.slug}${kind}`;
export const brk = (x) => esc(x).replace(/([_.\/])/g, "$1<wbr>");
export const modLink = (n) => MODS.has(n) ? `<a href="#" data-mod="${esc(n)}"><code>${brk(n)}</code></a>` : `<code>${brk(n)}</code>`;

export const chip = (cls, txt) => `<span class="chip ${cls}">${txt}</span>`;
export const lgRow = (k, v) => `<div class="lg-row"><span>${k}</span><span>${v}</span></div>`;
