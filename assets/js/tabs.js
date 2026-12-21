// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Release views, run-on-hardware modal and global click handling.
const RELEASES = {"openai": {"title": "OpenAI release of 12 December 2026 and its SBP counterparts", "note": "Twelve manuscripts with Lean material were added to the public repository github.com/openai/math on 12 December 2026. The release describes them as research data at differing stages of verification; outside Lean checks of the Riemann and abc statements passed, and none of it has been refereed. Each item has one Coq composition file: the release statement as an SBP class, its interface, and the engine theorems it inherits. It is not affiliated with or endorsed by OpenAI.", "sources": [["Unite.AI, 12 Dec 2026", "https://www.unite.ai/openai-adds-12-manuscripts-claiming-riemann-and-abc-proofs/"], ["Implicator, 13 Dec 2026", "https://www.implicator.ai/openai-releases-twelve-manuscripts-claiming-solutions-long/"]], "rows": [{"item": "Extended Riemann hypothesis for Dedekind zeta functions, by tensor geometry", "status": "conditional", "cards": [20, 10, 42], "sbp": [["P122a_OpenAiErhDedekindTensor", "openai_erh_dedekind_tensor_sbp"]], "says": "Class: the L-metric $e^{2\\varphi}(d\\sigma^2+dt^2)$, $\\varphi=\\ln|L|$, on the tensor cylinder. Inherits `riemann_hypothesis`, `critical_line_eta`, flatness, the mathlib form of RH, and the zero set of the Dedekind zeta of $\\mathbb{Q}(\\omega)$.", "needs": "`eta_connection_bounded_on_rays`: the radial Christoffel symbol of the L-metric is bounded above on each horizontal ray.", "inh": ["P121_TensorGeometryGrh", "P108g_ErhComparisonBridge", "P108u_EisensteinDedekindZetaErh", "N25_LogDerivRayLine", "N33_TensorGeometryLine"]}, {"item": "abc: explicit bound $c \\le K_\\varepsilon\\,\\mathrm{rad}(abc)^{1+\\varepsilon}$", "status": "conditional", "cards": [2, 43], "sbp": [["P122b_OpenAiAbcExplicitBound", "openai_abc_explicit_bound_sbp"]], "says": "Class: `abc_rationals_usb K eps`, an instance of the universal solver base. Inherits the release bound itself and the uniform Beal bound for coprime solutions with an exponent at least 4.", "needs": "`DomainAffineWitness (abc_rationals_usb K eps)` on abc triples, for every $\\varepsilon$.", "inh": ["P120a_UniversalWitness_AbcAndArtin", "P113c_BealConjecture", "P109_ABC"]}, {"item": "Effective truncated Vojta inequality, with Bombieri-Lang applications", "status": "conditional", "cards": [39, 6, 7], "sbp": [["P122c_OpenAiVojtaBombieriLang", "openai_vojta_sbp"]], "says": "Class: `vojta_usb h_can N_ram C0 eps`. Inherits `vojta_pinpoint`, the collapses to abc, Roth, Ridout and asymptotic Fermat, and the Bombieri-Lang and Faltings chain.", "needs": "`DomainAffineWitness (vojta_usb ...)` off the exceptional set, for every $\\varepsilon$.", "inh": ["P120d_UniversalWitness_AlpogeRemaining", "P120e_UniversalWitness_ChainedClosures"]}, {"item": "Effective Zilber-Pink", "status": "conditional", "cards": [40, 41], "sbp": [["P122d_OpenAiZilberPink", "openai_zilber_pink_sbp"]], "says": "Class: `height_ceiling_usb h_pt B`. Inherits `zilber_pink_heights_pinpoint` and, with Northcott finiteness, `zilber_pink_pinpoint`.", "needs": "`DomainAffineWitness (height_ceiling_usb h_pt B)` on the atypical points of each $X$.", "inh": ["P120d_UniversalWitness_AlpogeRemaining", "P120c_UniversalWitness_BombieriLangToMordell"]}, {"item": "Transcendence family: Schanuel, $\\pi$ and $e$", "status": "conditional", "cards": [53], "sbp": [["P122e_OpenAiSchanuel", "openai_schanuel_sbp"], ["P122e_OpenAiSchanuel", "openai_schanuel_pi_e_sbp"]], "says": "Class: the half-space polyhedron `schanuel_polyhedron n td`. Inherits the equivalence of its feasibility with the transcendence-degree bound, and the irrationality of the four $\\pi$, $e$ combinations.", "needs": "Feasibility of the polyhedron (`schanuel_pinpoint`); for $\\pi$ and $e$, `alg_indep_linear_bilinear PI (exp 1)`.", "inh": ["P116b_ClassicNTFrameworks", "P110c_IrrationalPrimeZeroAnchor"]}]}, "anthropic": {"title": "Anthropic-associated releases, November to December 2026, and their SBP counterparts", "note": "Three releases: the Lean proof of RH and its Dirichlet analogue announced by Levent Alpöge with Claude on 20 November; the counterexample to the invariant subspace problem credited to Claude on 2 December; and the 41 statements announced on 7 December, whose Lean proofs were released on 12 December and pass Andrew Sutherland's checks (page updated 16 December). All are machine-checked and none has been refereed. Each item has one Coq composition file: the release statement as an SBP class, its interface, and the engine theorems it inherits. It is not affiliated with or endorsed by Anthropic.", "sources": [["FourWeekMBA on Sutherland's check of the 41 statements", "https://fourweekmba.com/ai-mit-check-all-41-of-anthropics-claude-math-proofs-pass/"], ["Interesting Engineering on the invariant subspace counterexample", "https://interestingengineering.com/culture/claude-counterexample-hilbert-space-invariant-subspace-problem"]], "rows": [{"item": "20 Nov: Riemann hypothesis and its analogue for Dirichlet L-functions", "status": "conditional", "cards": [20], "sbp": [["P123a_AnthropicRhGrh", "anthropic_rh_grh_sbp"], ["P123a_AnthropicRhGrh", "anthropic_rh_grh_universal_witness"]], "says": "Class: the compact prime field `prime_compact_field_eps q c_q eps`, read as an enstrophy. Inherits the five conclusions of the release, and the same through the universal witness.", "needs": "No blow-up of the prime field for every modulus: `~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps)`.", "inh": ["P108w_PrimeBlowupFilterErh", "P120e_UniversalWitness_ChainedClosures", "P116j_UnforcedNsErhEmbodiment"]}, {"item": "2 Dec: counterexample to the invariant subspace problem on $\\ell^2$", "status": "", "cards": [], "sbp": [], "says": "No composition file: the engine has no class for bounded operators on $\\ell^2$.", "needs": "", "inh": []}, {"item": "7 Dec: a candidate notion of absolute shtuka", "status": "proved", "cards": [1, 33], "sbp": [["P123b_AnthropicAbsoluteShtuka", "anthropic_absolute_shtuka_sbp"]], "says": "Class: `AbsoluteShtuka`, with its weighted loss and matrix entropy cost as heights. Inherits the chained closure for abc relative and fields, Szpiro, BMY, effective Mordell and Faltings, and Zilber-Pink heights, for those heights.", "needs": "None beyond $0 < \\ln B$.", "inh": ["P120e_UniversalWitness_ChainedClosures", "P114_AbsoluteShtuka"]}, {"item": "7 and 12 Dec: the 41 statements", "sbp": [], "status": "", "cards": "1-41", "says": "One SBP card per statement, in the same order and under the same names.", "needs": "", "inh": []}]}};
function renderReleases() {
  const cardBy = new Map(CARDS.map((c) => [c.index, c]));
  const cardLink = (c) => `<a href="${page(c, "-workbook.html")}">#${String(c.index).padStart(2, "0")} ${esc(c.title)}</a>`;
  for (const key of ["openai", "anthropic"]) {
    const R = RELEASES[key]; const el = $("#rel-" + key); if (!R || !el) continue;
    let h = `<details class="legend-card" open><summary>${esc(R.title)}</summary>` +
      `<p class="rel-note">${prose(R.note)}</p>` +
      `<p class="rel-note">Sources: ` + R.sources.map((s) => `<a href="${esc(s[1])}" rel="noopener">${esc(s[0])}</a>`).join(" · ") + `</p></details>` +
      `<div class="grid rel-grid">`;
    for (const r of R.rows) {
      if (r.cards === "1-41") continue;
      const thms = r.sbp.map((t) => `<div class="coq-decl-bar rel-thm"><code>${brk(t[1])}</code><br>${modLink(t[0])}</div>`).join("");
      const cl = (r.cards || []).map((i) => cardBy.get(i)).filter(Boolean).map(cardLink).join(" · ");
      h += `<div class="card${r.status ? " sb-" + r.status : ""}"><h3>${prose(r.item)}</h3>` +
        (r.status ? `<div><span class="chip st-${r.status}">${STATUS[r.status]}</span></div>` : "") +
        `<p>${prose(r.says)}</p>` +
        (r.needs ? `<details class="st-note" open><summary>Interface</summary><p>${prose(r.needs)}</p></details>` : "") +
        ((r.inh || []).length ? `<p><strong>Inherits</strong> ${r.inh.map(modLink).join(" ")}</p>` : "") +
        thms +
        (cl ? `<div class="acts">${cl}</div>` : "") + `</div>`;
    }
    h += `</div>`;
    const all = R.rows.find((r) => r.cards === "1-41");
    if (all) {
      h += `<h2>${prose(all.item)}</h2><p class="rel-note">${prose(all.says)}</p>` +
        `<div class="grid rel-grid">` + CARDS.filter((c) => c.index <= 41).map(statementCard).join("") + `</div>`;
    }
    el.innerHTML = h; math(el);
  }
}

function renderHwModal(slug, card, res, modeLabel, loading) {
  const modal = $("#hw-modal");
  if (!modal) return;
  const title = card ? card.title : slug;
  const mlFile = (res && res.ml_file) || `papers/hardware/${slug}.ml`;
  const badge = loading
    ? `<span class="hw-badge wait">EXTRACTING &amp; COMPILING…</span>`
    : (res && res.ok
      ? `<span class="hw-badge ok">PASS · exit ${res.exit_code}</span>`
      : `<span class="hw-badge fail">FAIL · exit ${res ? res.exit_code : 1}</span>`);
  let body = "";
  if (loading) {
    body = `<div class="hw-meta">${badge}<span>Running <code>coqtop</code> extraction &rarr; <code>ocamlopt</code> native compilation &rarr; CPU test for <code>${esc(slug)}</code>…</span></div>` +
      `<pre class="hw-out">Please wait while Rocq/Coq extracts OCaml and executes natively…</pre>`;
  } else if (!res) {
    body = `<div class="hw-meta"><span class="hw-badge fail">NO RECORD</span><span>${esc(modeLabel)}</span></div>` +
      `<pre class="hw-out">No hardware record found for ${esc(slug)}. Run locally:\npython3 hardware_runner.py --slug ${esc(slug)}</pre>`;
  } else {
    const out = res.ok ? (res.stdout || "(no stdout)") : ((res.error || "") + "\n" + (res.stdout || "")).trim();
    const mods = (res.modules || []).map((m) => `<code>${esc(m)}</code>`).join(" ");
    const cmds = `# Re-extract, compile, and run live on this tile:\npython3 hardware_runner.py --slug ${slug}\n\n# Or compile & run the standalone extracted OCaml script directly:\nocamlopt -w -20-24-26-32-33 -o hw_run ${mlFile} && ./hw_run\n\n# Or start the local hardware web server:\npython3 hardware_runner.py --serve --port 8765`;
    body = `<div class="hw-meta">${badge}<span><strong>${esc(modeLabel)}</strong></span>` +
      (res.cpu ? `<span>CPU: <code>${esc(res.cpu)}</code></span>` : "") +
      (res.coq_version ? `<span><code>${esc(res.coq_version)}</code></span>` : "") +
      (res.ocaml_version ? `<span><code>${esc(res.ocaml_version)}</code></span>` : "") +
      `</div>` +
      (res.extract_ms != null ? `<div class="hw-meta"><span>Extract: <strong>${res.extract_ms} ms</strong></span><span>Compile (<code>ocamlopt</code>): <strong>${res.compile_ms} ms</strong></span><span>Native CPU run: <strong>${res.run_ms} ms</strong></span><span>Modules: ${mods}</span></div>` : "") +
      `<div><div class="lbl" style="margin-bottom:4px">Hardware execution stdout</div><pre class="hw-out">${esc(out)}</pre></div>` +
      `<div class="hw-acts">` +
      `<a href="${esc(mlFile)}">Open extracted OCaml (${res.ml_lines || "?"} lines)</a>` +
      `<button type="button" data-hw-rerun="${esc(slug)}">&#8635; Re-run live</button>` +
      `<span class="legend">Uses <code>POST /api/run-hardware</code> when served locally</span>` +
      `</div>` +
      (res.test_snippet ? `<details class="st-note"><summary>OCaml hardware test harness</summary><pre class="hw-cmd">${esc(res.test_snippet)}</pre></details>` : "") +
      `<details class="st-note"><summary>Local CLI commands</summary><pre class="hw-cmd">${esc(cmds)}</pre></details>`;
  }
  modal.innerHTML = `<div class="hw-head"><div><div class="num" style="margin:0">Rocq &rarr; OCaml &rarr; Native Hardware · <code>${esc(slug)}</code></div><h3>${esc(title)}</h3></div>` +
    `<button type="button" class="hw-close" data-hw-close="1">Close</button></div>` +
    `<div class="hw-body">${body}</div>`;
  if (!modal.open) modal.showModal();
}

async function runOnHardware(slug, forceLive) {
  const card = ALL_CARDS.find((c) => c.slug === slug);
  const cached = HW[slug];
  const isHttp = location.protocol === "http:" || location.protocol === "https:";
  if (!isHttp && !forceLive) {
    renderHwModal(slug, card, cached, "PRE-EXTRACTED HARDWARE RUN (static file://)", false);
    return;
  }
  renderHwModal(slug, card, cached, "LIVE HARDWARE RUN", true);
  const ac = new AbortController();
  const timer = setTimeout(() => ac.abort(), 20000);
  try {
    const resp = await fetch("/api/run-hardware", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ slug }),
      signal: ac.signal
    });
    clearTimeout(timer);
    if (resp.ok) {
      const live = await resp.json();
      HW[slug] = live;
      renderHwModal(slug, card, live, "LIVE HARDWARE RUN (Rocq \u2192 OCaml \u2192 CPU)", false);
      return;
    }
  } catch (_err) {
    clearTimeout(timer);
  }
  renderHwModal(slug, card, cached, "PRE-EXTRACTED HARDWARE RUN (static hosting)", false);
}

const hwModalEl = $("#hw-modal");
if (hwModalEl) hwModalEl.addEventListener("click", (e) => { if (e.target === hwModalEl) hwModalEl.close(); });

document.addEventListener("click", (e) => {
  const t = e.target.closest("[data-mod],[data-st],[data-hw],[data-hw-close],[data-hw-rerun]");
  if (!t) return;
  if (t.dataset.hwClose) { $("#hw-modal").close(); }
  else if (t.dataset.hwRerun) { runOnHardware(t.dataset.hwRerun, true); }
  else if (t.dataset.hw) { runOnHardware(t.dataset.hw, false); }
  else if (t.dataset.mod) { e.preventDefault(); location.hash = "#engine/modules/" + t.dataset.mod; }
  else if (t.dataset.st) {
    stFilter = t.dataset.st;
    document.querySelectorAll("[data-st]").forEach((b) => b.classList.toggle("active", b === t));
    renderEngineCards();
  }
});
