// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Shared helpers and globals derived from DATA.
const $ = (s) => document.querySelector(s);
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
const prose = (s) => esc(s).replace(/`([^`]+)`/g, "<code>$1</code>");
const STATUS = { "proved": "Proved in Coq", "conditional": "Conditional in Coq",
  "special-case": "Special case in Coq", "stated-only": "Stated only" };
const AX = { "closed": "no axioms", "std-axioms": "stdlib axioms only", "section-vars": "section hypotheses",
  "extra-axioms": "extra axioms", "missing": "not found" };
const CARDS = DATA.cards;
const EXPLAINERS = DATA.explainers || [];
const SPECIAL = DATA.special || [];
const ALL_CARDS = [...EXPLAINERS, ...SPECIAL, ...CARDS];
const HW = DATA.hardware || {};
const noteBlock = (s) => {
  const m = /^([^:]{1,40}):\s*(.*)$/s.exec(s || "");
  const head = m ? m[1] : "Details", body = m ? m[2] : (s || "");
  return `<details class="st-note"><summary>${esc(head)}</summary><p>${prose(body)}</p></details>`;
};
const MODS = new Map(DATA.modules.map((m) => [m.name, m]));
const USED = new Map(DATA.modules.map((m) => [m.name, []]));
DATA.modules.forEach((m) => m.imports.forEach((i) => USED.get(i) && USED.get(i).push(m.name)));
let stFilter = "all";
const math = (el) => window.renderMathInElement && renderMathInElement(el, { delimiters: [
  { left: "$$", right: "$$", display: true }, { left: "$", right: "$", display: false }], throwOnError: false });
const page = (c, kind) => `papers/cards/${c.slug}${kind}`;
const brk = (x) => esc(x).replace(/([_.\/])/g, "$1<wbr>");
const modLink = (n) => MODS.has(n) ? `<a href="#" data-mod="${esc(n)}"><code>${brk(n)}</code></a>` : `<code>${brk(n)}</code>`;

const chip = (cls, txt) => `<span class="chip ${cls}">${txt}</span>`;
const lgRow = (k, v) => `<div class="lg-row"><span>${k}</span><span>${v}</span></div>`;
