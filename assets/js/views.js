// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Legend, help, statement card rows, declarations and module views.
import {
  $, ALL_CARDS, AX, CARDS, DATA, EXPLAINERS, MODS, STATUS, USED,
  brk, chip, esc, lgRow, math, modLink, noteBlock, page
} from "./core.js";
import { coqDeclBlock } from "./components.js";
import { PAPER_CATALOG } from "./pubs.js";

function legendHTML() {
  return `<div class="lg-grid"><div>` +
    `<h4>Status: what Coq concludes</h4>` +
    lgRow(chip("st-proved", STATUS["proved"]), "A theorem with no hypotheses (numeric side conditions only) concludes the card's predicate for general parameters.") +
    lgRow(chip("st-special-case", STATUS["special-case"]), "A theorem with no hypotheses concludes the predicate, but only for fixed data (instantiated functions, constants or predicates).") +
    lgRow(chip("st-conditional", STATUS["conditional"]), "A theorem concludes the predicate from a named hypothesis. Often the hypothesis is a <code>DomainAffineWitness</code>, which is equivalent to the target inequality.") +
    lgRow(chip("st-stated-only", STATUS["stated-only"]), "The predicate is defined in Coq; no theorem concludes it.") +
    `<h4>Assumptions of a declaration</h4>` +
    lgRow(chip("ax-closed", AX["closed"]), "<code>Print Assumptions</code> reports: closed under the global context.") +
    lgRow(chip("ax-std-axioms", AX["std-axioms"]), "Uses only Stdlib axioms: <code>functional_extensionality_dep</code>, <code>sig_forall_dec</code>, <code>sig_not_dec</code>, <code>classic</code>.") +
    lgRow(chip("ax-section-vars", AX["section-vars"]), "Depends on section variables or hypotheses.") +
    lgRow(chip("ax-extra-axioms", AX["extra-axioms"]), "Uses an axiom outside the Stdlib list.") +
    lgRow(chip("ax-missing", AX["missing"]), "The declaration name was not found in the compiled engine.") +
    `</div><div>` +
    `<h4>Other chips</h4>` +
    lgRow(chip("xp-yes", "Specialist expansion: open"), "The card lists concrete tasks: (a) a classical object missing from Coq, (b) a hypothesis that could be discharged, (c) a literature statement not yet checked, (d) a predicate no theorem concludes.") +
    lgRow(chip("xp-no", "Specialist expansion: none identified"), "No such task was found.") +
    lgRow(chip("chip-classical", "Hand-solved PDF"), "The card also has a classical paper with hand proofs, workbook and flowchart.") +
    lgRow(chip("chip-explainer", "SBP Explainer"), "Top-level engine walkthrough cards in reading order: SBP word (E01), complex number lines (E02–E03), cylinders (E04–E06), polyhedra/universal solver (E07), and log/log-polar/complex/irrational axes (E08).") +
    lgRow(chip("chip-monograph", "Standalone Monograph"), "A multi-section paper with its own Coq workbook and flowchart.") +
    `<h4>Parts of a card</h4>` +
    lgRow("&#9656; Special case / Conditional", "Click the arrow to open the status note: which theorem decides the status, with file:line.") +
    lgRow("<code>Module.name</code> · <code>file:line</code>", "The deciding declaration. The name opens its flowchart node; the chip gives its assumptions.") +
    lgRow("&#9656; Explicit Coq statement", "The Coq source of that declaration.") +
    lgRow("<code>P120a_…</code> chips", "Coq modules the card uses. Click one to open it in the Coq modules tab.") +
    lgRow("Workbook · Flowchart · PDF", "Exercises with solutions; the dependency graph of the card's declarations; a printable PDF of the card.") +
    `</div></div>`;
}
function walkHTML() {
  const eg = CARDS.find((c) => c.index === 20) || CARDS[0];
  const step = (t, b) => `<li><strong>${t}</strong><br>${b}</li>`;
  return `<ol class="walk">` +
    step("Find a statement.", `On the Analytic Engine tab, open a module in the fractal navigator. The pane under the fractal and 3D views lists the statement cards that use the modules shown. The ${EXPLAINERS.length} explainers on the SBP tab are the place to start if the SBP word is new to you.`) +
    step("Read the row.", `Each row is one statement: its title, its number and cluster, and its status in words (for example <span class="chip st-conditional">${STATUS["conditional"]}</span>). The status says what the Coq engine proves about it; the legend below explains each one.`) +
    step("Open the workbook.", `Select the title or <em>Open the workbook</em>. Try it with <a href="${page(eg, "-workbook.html")}">${esc(eg.title)}</a>. The workbook opens on the classical statement, with the background folded underneath, followed by the list of exercises.`) +
    step("Work through the exercises.", `Select <em>Start the exercises</em>. Each exercise opens on its own, with a hint and a solution you can unfold. <em>Mark as solved and continue</em> takes you to the next one you have not solved. Your progress is kept in this browser, and <em>Back to the exercise list</em> shows what is solved and what is left.`) +
    step("See how the proof fits together.", `From the bar at the top of a workbook, open the <em>Flowchart</em>: the card's Coq declarations in order, with arrows from each declaration to the ones that use it. Select a node to read its statement, source and assumptions. <em>PDF</em> gives the same card for printing.`) +
    step("Check it against the Coq source.", `Back on this page, open <em>Coq declaration, files and hardware run</em> under any row for the main theorem, its file and line, its assumptions, and <em>Run on hardware</em>. Declarations and Coq modules, in the Analytic Engine sidebar, list every declaration and module behind the cards.`) +
    step("Come back.", `<em>Map</em> at the top of every workbook and flowchart returns here. OpenAI and Anthropic, in the Publications sidebar, list the tracked external releases and the cards that correspond to them.`) +
    `</ol>`;
}
export function renderHelp() {
  const recipe = "cd engine\nprintf 'Require SBP.P120a_UniversalWitness_AbcAndArtin.\\nCheck SBP.P120a_UniversalWitness_AbcAndArtin.usb_witness_closes_abc_fields.\\nPrint Assumptions SBP.P120a_UniversalWitness_AbcAndArtin.usb_witness_closes_abc_fields.\\n' | coqtop -q -R . SBP";
  $("#help-body").innerHTML =
    `<h2 style="margin-top:4px">What this site is</h2>` +
    `<p>Each card takes one classical statement (ABC, Bombieri–Lang, Vojta, ERH, …) and records what the Coq/Rocq 9.1.1 engine in <code>engine/</code> proves about it. ` +
    `The card text refers only to Coq declarations; every declaration is listed with its file, line and the output of <code>Print Assumptions</code>.</p>` +
    `<p class="legend"><strong>Repository naming note:</strong> This repo began as a formalization exploring the Generalized Riemann Hypothesis (<code>grh-lean-map</code>, originally planned in Lean and built in <strong>Coq / Rocq 9.1.1</strong>). The balanced, arbitrary-bitwidth integer arithmetic developed for those proofs (<strong>SBP</strong>) grew into a standalone universal core and SDK; the GRH/Langlands work remains cleanly separated in the <strong>Research</strong> track.</p>` +
    `<div class="box" style="margin:14px 0"><strong>Formal Core (10 lines) — <code>engine/P00F_TwoReadings.v</code></strong>` +
    `<pre style="margin:8px 0">geo d = exp(lnB * d / Q)   (* addition of displacements = multiplication; bitwise reflection = reciprocal *)\noff d = lnB * d / Q        (* addition of displacements = linear addition; bitwise reflection = negation *)</pre>` +
    `<p class="legend" style="margin:0 0 8px">The Coq specification is parameterized by width <code>W</code>; shipped SDK/WASM targets instantiate concrete widths (<code>SBP4/8/16/32/64</code>, <code>Polar4/8/16</code>).</p>` +
    `<table style="width:100%;border-collapse:collapse;font-size:13px"><thead><tr style="border-bottom:1px solid var(--line);text-align:left"><th style="padding:5px 8px">Plain term</th><th style="padding:5px 8px">Coq / SDK symbol</th><th style="padding:5px 8px">Meaning</th></tr></thead><tbody>` +
    `<tr style="border-bottom:1px solid var(--line)"><td style="padding:5px 8px">Mirror / sign flip</td><td style="padding:5px 8px"><code>c_smallest_pos</code> / <code>~w</code></td><td style="padding:5px 8px">Symmetric center &amp; bitwise involution (<code>neg</code> / <code>1/x</code>)</td></tr>` +
    `<tr style="border-bottom:1px solid var(--line)"><td style="padding:5px 8px">Offset reading</td><td style="padding:5px 8px"><code>off</code> / <code>P00F.vadd</code></td><td style="padding:5px 8px">Linear signed displacement reading</td></tr>` +
    `<tr style="border-bottom:1px solid var(--line)"><td style="padding:5px 8px">Geometric reading</td><td style="padding:5px 8px"><code>geo</code> / <code>unit_mul</code></td><td style="padding:5px 8px">Logarithmic/multiplicative reading</td></tr>` +
    `<tr style="border-bottom:1px solid var(--line)"><td style="padding:5px 8px">Rebase</td><td style="padding:5px 8px"><code>beta</code> / <code>sbp_kfmt</code></td><td style="padding:5px 8px">Explicit integer scale counter eliminating silent underflow within finite <code>beta</code> range</td></tr>` +
    `<tr><td style="padding:5px 8px">Cylinder</td><td style="padding:5px 8px"><code>P00J_PolarMirrorCylinder</code></td><td style="padding:5px 8px">Mirrored 1D lines composed into <code>(rho, theta)</code> polar / operator surfaces</td></tr>` +
    `</tbody></table></div>` +
    `<h2>Finding a statement and working through it</h2>${walkHTML()}` +
    `<h2>Tabs</h2>` +
    lgRow("Home", "What the project is, with counts and links into each tab.") +
    lgRow("SBP", `The P00 core foundations and the ${EXPLAINERS.length} SBP explainers (word structure, complex number lines, cylinders, polyhedra), one entry each in the sidebar.`) +
    lgRow("Analytic Engine", `The fractal navigator and a 3D view of all ${DATA.modules.length} Coq modules. Opening a module in the fractal lights it and the modules drawn around it in 3D, and lists the statement cards that use them below. Declarations and Coq modules are in the sidebar.`) +
    lgRow("SDK", "SBP 4–64-bit multi-language number system SDK with a browser playground, conformance suites and source browser.") +
    lgRow("Publications", `The ${PAPER_CATALOG.length} monographs and papers, one per sidebar entry, each with summary, PDF and LaTeX source; then the OpenAI and Anthropic releases.`) +
    lgRow("Help", "This page.") +
    `<h2>Legend</h2>${legendHTML()}` +
    `<h2>Card pages</h2>` +
    lgRow("Workbook", "Opens on the classical statement, with what Coq proves, the difference from the classical statement, expansion tasks and modules folded underneath. Then the exercise list by part, each marked Solved or Not solved yet. Exercises open one at a time; progress is kept in this browser.") +
    lgRow("Flowchart", "The card's declarations in bands. Arrows run from a declaration to the declarations whose proofs use it. Click a node, or use the arrow keys, to see its statement, source and assumptions.") +
    lgRow("PDF", "The card as a printable document: statement, what Coq proves, the gap, expansion tasks, dependency chain and exercises with solutions.") +
    lgRow("Run on hardware", "Extracts the card's Rocq/Coq declarations to OCaml, compiles natively with <code>ocamlopt</code>, and executes its test harness on host CPU. Runs live when served via <code>python3 hardware_runner.py --serve</code>, and replays the verified CPU run plus downloadable <code>papers/hardware/&lt;slug&gt;.ml</code> script on static hosting.") +
    `<h2>Reading a conditional card</h2>` +
    `<p>Most closure theorems take a <code>DomainAffineWitness</code> (<code>P120_UniversalSolverWitness.v:87-91</code>): a positive denominator and <code>|P x| ≤ |Q_den x|</code> on the admissible set. ` +
    `For many cards that hypothesis is equivalent to the target inequality, so the theorem restates the conjecture in witness form. The card's status note names the hypothesis and its file:line.</p>` +
    `<h2>Checking a declaration yourself</h2>` +
    `<p>From the repository root, after building <code>engine/</code>:</p><pre>${esc(recipe)}</pre>` +
    `<p><code>Check</code> prints the statement with all hypotheses; <code>Print Assumptions</code> lists the axioms it depends on.</p>` +
    `<h2>Rebuilding</h2>` +
    `<pre>cd engine && make\ncd .. && python3 build_cards.py && python3 build_index.py</pre>` +
    `<p>Card sources are <code>cards/*.json</code>, validated by <code>build_cards.py</code>.</p>`;
  math($("#help-body"));
}

const resultRow = (c, kind, extraTags, extraLinks, quickExtra) => {
  const num = kind === "explainer" ? `Explainer ${c.index}` : `Statement ${c.index}`;
  return `<div class="card">` +
    `<h3><a href="${page(c, "-workbook.html")}">${esc(c.title)}</a></h3>` +
    `<div class="num">${num}, ${esc(c.cluster)}</div>` +
    `<div><span class="chip st-${c.status}">${STATUS[c.status]}</span>${extraTags}</div>` +
    `<div class="card-quick">` +
    `<a class="res-go" href="${page(c, "-workbook.html")}">Workbook (${c.n_ex} exercises)</a>` +
    `<a class="card-pdf-link" href="${page(c, ".pdf")}" target="_blank" rel="noopener">Full PDF</a>` +
    (quickExtra || "") +
    `<a class="card-pdf-link" href="${page(c, "-flowchart.html")}">Flowchart</a>` +
    `</div>` +
    `<details class="res-more"><summary>Coq declaration, files and hardware run</summary><div>` +
    noteBlock(c.status_note) +
    coqDeclBlock(c) +
    `<p>${c.n_nodes} Coq declarations in ${c.modules.map(modLink).join(" ")}</p>` +
    `<div class="acts"><a href="${page(c, "-flowchart.html")}">Flowchart</a><a href="${page(c, ".pdf")}" target="_blank" rel="noopener">PDF</a>${extraLinks}` +
    `<button type="button" class="hw-btn" data-hw="${esc(c.slug)}">Run on hardware</button></div>` +
    `</div></details></div>`;
};
export const statementCard = (c) => {
  const cp = c.classical_paper;
  return resultRow(c, "statement",
    (cp ? ` <span class="chip chip-classical">Hand-solved PDF</span>` : "") +
    (c.expansion ? (c.expansion.scope ? ` <span class="chip xp-yes" title="${esc(c.expansion.areas.join(", "))}">Specialist expansion: open</span>`
      : ` <span class="chip xp-no">Specialist expansion: none identified</span>`) : ""),
    cp ? `<a href="${esc(cp.pdf)}" target="_blank" rel="noopener">Classical PDF</a><a href="${esc(cp.wb)}">Classical workbook</a>` : "",
    cp ? `<a class="card-pdf-link" href="${esc(cp.pdf)}" target="_blank" rel="noopener">Classical PDF</a>` : "");
};

export function renderDecls() {
  const q = $("#dq").value.trim().toLowerCase();
  let h = `<table><thead><tr><th>Coq declaration</th><th>Source</th><th>Assumptions</th></tr></thead><tbody>`;
  for (const c of ALL_CARDS) {
    const rows = c.decls.filter((d) => !q || `${c.title} ${d.coq} ${d.file}`.toLowerCase().includes(q));
    if (!rows.length) continue;
    const num = c.explainer ? "E" + String(c.index).padStart(2, "0") : (c.special ? "★" : "#" + String(c.index).padStart(2, "0"));
    h += `<tr class="grp"><td colspan="3"><span class="num">${num}</span><a href="${page(c, "-workbook.html")}">${esc(c.title)}</a> ` +
      `<span class="chip st-${c.status}">${STATUS[c.status]}</span></td></tr>`;
    for (const d of rows) {
      h += `<tr><td><a href="${page(c, "-flowchart.html")}${d.id ? "#" + esc(d.id) : ""}"><code>${brk(d.coq)}</code></a></td>` +
        `<td><code>${brk(d.file)}:${d.line}</code></td><td><span class="chip ax-${d.ax}">${AX[d.ax]}</span></td></tr>`;
    }
  }
  $("#dtable").innerHTML = h + `</tbody></table>`;
  math($("#dtable"));
}

export function listMods() {
  const q = $("#mq").value.trim().toLowerCase();
  const hit = DATA.modules.filter((m) => !q || `${m.name} ${m.title}`.toLowerCase().includes(q));
  $("#mlist").innerHTML = `<p class="legend">${hit.length} of ${DATA.modules.length} modules</p>` +
    hit.map((m) => `<div class="row">${modLink(m.name)}<br><span>${esc(m.title)}</span></div>`).join("");
}

export function showMod(n) {
  const m = MODS.get(n); if (!m) return;
  const cards = ALL_CARDS.filter((c) => c.modules.includes(n) || c.decls.some((d) => d.coq.startsWith(n + ".")));
  const by = USED.get(n);
  $("#mdetail").innerHTML = `<h2 style="margin-top:0"><code>${esc(n)}.v</code></h2><p>${esc(m.title)}</p>` +
    `<p class="legend">${m.lines} lines · engine/${esc(n)}.v</p>` +
    `<div class="lbl">Statement cards</div><p>${cards.map((c) => `<a href="${page(c, "-workbook.html")}">${esc(c.title)}</a>`).join("<br>") || "—"}</p>` +
    `<div class="lbl">Requires (${m.imports.length})</div><p>${m.imports.map(modLink).join(" ") || "Stdlib only"}</p>` +
    `<div class="lbl">Required by (${by.length})</div><p>${by.map(modLink).join(" ") || "—"}</p>`;
  math($("#mdetail"));
}

