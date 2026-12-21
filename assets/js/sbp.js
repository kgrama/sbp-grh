// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Home (landing) view and the SBP tab: P00 core foundations and the explainer cards.

const P00_ID = "p00";
const P00_MODS = () => DATA.modules.filter((m) => d3LayerOf(m.name) === 0);
const ePad = (c) => "E" + String(c.index).padStart(2, "0");

/** Landing page: placeholder blurb, counts and one entry per tab. */
function renderHome() {
  const nDecls = new Set(ALL_CARDS.flatMap((c) => c.decls.map((d) => d.coq))).size;
  const stat = (n, l) => `<div class="stat"><b>${n}</b><span>${l}</span></div>`;
  const entry = (href, t, d) => `<a class="entry" href="${href}"><h3>${t}</h3><p>${d}</p></a>`;
  $("#v-home").innerHTML = `<article class="doc">` +
    `<h1>SBP Coq Engine</h1>` +
    `<p class="lead placeholder">Placeholder: one or two sentences on what SBP is and what this site holds.</p>` +
    `<p class="placeholder">Placeholder: a short paragraph on how the Coq/Rocq 9.1.1 engine, the statement cards and the publications relate.</p>` +
    `<div class="stats">` +
    stat(DATA.modules.length, "Coq modules") + stat(nDecls, "declarations cited") +
    stat(EXPLAINERS.length, "SBP explainers") + stat(CARDS.length, "statement cards") +
    stat(PAPER_CATALOG.length, "monographs and papers") +
    `</div>` +
    `<div class="entries">` +
    entry("#sbp", "SBP", `The P00 core foundations and the ${EXPLAINERS.length} explainers, in reading order.`) +
    entry("#engine", "Analytic Engine", `Fractal navigator and 3D module graph; the ${CARDS.length} statement cards are reached from the modules they use.`) +
    entry("sdk.html", "SDK", "SBP 4–64-bit number system SDK: playground, conformance suites, source.") +
    entry("#pubs", "Publications", `${PAPER_CATALOG.length} monographs and papers, with PDF and LaTeX source.`) +
    `</div>` +
    `<p class="legend"><a href="papers/sbp-p00-ns-erh-map.html">P00 → NS → ERH visual map</a> · <a href="engine/README.md">Engine README</a></p>` +
    `</article>`;
}

/** SBP sidebar entries: P00 first, then E01–E08. */
function sbpEntries() {
  return [{ id: P00_ID, num: "P00", label: "Core foundations" },
    ...EXPLAINERS.map((c) => ({ id: c.slug, num: ePad(c), label: c.title.split(":")[0] }))];
}

function renderP00() {
  const mods = P00_MODS();
  return `<article class="doc">` +
    `<div class="kicker">SBP · Layer 00</div>` +
    `<h1>P00 Core Foundations</h1>` +
    `<p class="lead">Virtual half-integer sign mirror, geometric <code>lin</code> without subnormals, two readings on one displacement, and reflected Gray coordinates (<code>P00_NumberLine.v</code>, <code>P00A</code>–<code>P00G</code>).</p>` +
    `<div class="paper-acts">` +
    `<a class="pdf-go" href="papers/cards/explainer-01-sbp-word-workbook.html">E01 SBP word workbook</a>` +
    `<a class="paper-pill" href="#engine/fractal/P00_NumberLine">Open in the Analytic Engine</a>` +
    `<button type="button" class="hw-btn" data-hw="explainer-01-sbp-word">&#9889; Run on hardware</button>` +
    `</div>` +
    `<h2>Modules (${mods.length})</h2>` +
    `<ul class="mod-list">${mods.map((m) => `<li>${modLink(m.name)}<br><span>${esc(m.title)}</span></li>`).join("")}</ul>` +
    `</article>`;
}

function renderExplainer(c) {
  const md = c.main_decl;
  const paras = (c.detailed_overview || []).map((t) => `<p>${prose(t)}</p>`).join("");
  return `<article class="doc">` +
    `<div class="kicker">SBP Explainer ${ePad(c)} · ${esc(c.cluster)}</div>` +
    `<h1>${esc(c.title)}</h1>` +
    `<div><span class="chip st-${c.status}">${STATUS[c.status]}</span></div>` +
    `<p class="lead">${prose(c.coq_summary)}</p>` +
    `<div class="paper-acts">` +
    `<a class="pdf-go" href="${page(c, "-workbook.html")}">Workbook (${c.n_ex} exercises)</a>` +
    `<a class="paper-pill" href="${page(c, "-flowchart.html")}">Flowchart</a>` +
    `<a class="paper-pill" href="${page(c, ".pdf")}" target="_blank" rel="noopener">PDF</a>` +
    `<button type="button" class="hw-btn" data-hw="${esc(c.slug)}">&#9889; Run on hardware</button>` +
    `</div>` +
    paras +
    noteBlock(c.status_note) +
    (md ? `<div class="coq-decl-bar"><a href="${page(c, "-flowchart.html")}#${esc(md.id)}"><code>${brk(md.coq)}</code></a>` +
      ` <a href="${esc(md.file)}"><code>${brk(md.file)}:${md.line}</code></a> <span class="chip ax-${md.ax}">${AX[md.ax]}</span></div>` +
      `<details class="coq-peek"><summary>Explicit Coq statement</summary><pre>${esc(md.src)}</pre></details>` : "") +
    `<h2>Coq modules</h2><p>${c.modules.map(modLink).join(" ")}</p>` +
    `</article>`;
}

/** Render one SBP entry into #v-sbp; returns false when the id is unknown. */
function renderSbp(id) {
  const host = $("#v-sbp");
  if (id === P00_ID) { host.innerHTML = renderP00(); return true; }
  const c = EXPLAINERS.find((x) => x.slug === id);
  if (!c) return false;
  host.innerHTML = renderExplainer(c);
  math(host);
  return true;
}
