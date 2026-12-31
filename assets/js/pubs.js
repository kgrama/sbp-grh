// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Publications: paper catalog and the one-paper view (summary, PDF and LaTeX source).
import { $, DATA, SPECIAL, STATUS, esc, math, modLink, prose } from "./core.js";

const PAPER_SIZES = DATA.paper_sizes || {};
export const PAPER_GROUPS = [
  { id: "flagship", label: "Main Deep-Dive Paper" },
  { id: "suite", label: "Deep-Dive Papers" },
  { id: "classical", label: "Traditional Hand-Solved Papers" },
  { id: "reference", label: "Technical Inventory & Checkup" }
];
export const PAPER_CATALOG = [
  {
    group: "flagship",
    pdf: "papers/a-sign-is-a-wasted-bit.pdf",
    tex: "papers/a-sign-is-a-wasted-bit.tex",
    badge: "Main Paper",
    title: "A Sign Is a Wasted Bit: The Virtual-Mirror Integer Line and Unified Offset, Logarithmic, and Polar Arithmetic in SBP",
    summary: "Develops the generic virtual-mirror theory unifying the symmetric signed integer line, Gray integers, balanced $\\mathbb{F}_p$ encoding, sign-mirror offset sums (`P00F.vadd`), subnormal-free logarithmic and polar arithmetic, CSD shift-add ladders, $\\mathbb{RP}^1/S^2$ compactification, auto-rebasing laws, Rocq/Coq 9.1.1 formal audit (${DATA.modules.length} modules), and 16/32/64-bit (vs. `f128`) evaluation across seven SDK targets.",
    plainSummary: "Unifies plus/minus whole-number, multiplying-step, and turning-angle math on one compact line — replacing sign flags, cheat-sheet tables, and sudden number-overflow errors with verified proofs and tests across seven programming languages.",
    modules: ["P00_NumberLine", "P00A_WordStructure", "P00B_NoSubnormals", "P00C_Integers", "P00D_GrayAdder", "P00E_NumberLineOps", "P00F_TwoReadings", "P00G_ReadingDomains", "P00H_SignMirrorPlane", "P00I_MirrorIntersections", "P00J_PolarMirrorCylinder", "P126a_SbpFpIntegerLine"]
  },
  {
    group: "suite",
    specialSlug: "rh-discretization",
    pdf: "papers/rh-discretization-monograph.pdf",
    tex: "papers/rh-discretization-monograph.tex",
    wb: "papers/rh-disc-workbook.html",
    fc: "papers/rh-disc-flowchart.html",
    title: "Input and Function Discretization in the Critical Strip: Selberg-Class Counterexamples, Conformal $L$-Metrics, and Machine-Checked Equivalents of the Riemann Hypothesis",
    summary: "Four-pillar discretization synthesis (`P123_RhDiscretizationGeneralCase`) uniting $\\chi_5$ input discretization (`P118b`), Gu–Iskander Selberg-class counterexamples for $d \\ge 5$ and real $d = 7/2$ (`P122`, Zenodo 25395862), flat conformal $L$-metrics with radial Christoffel bounds (`P121`, `P124`), and subcritical enstrophy ERH confinement (`P120b`).",
    plainSummary: "Brings together four grid-step pillars connecting input grids, counterexamples in higher-degree zeta families, zero-curvature distance formulas, and fluid-energy bounds.",
    modules: ["P123_RhDiscretizationGeneralCase", "P118b_ErhDiscretizationDependence", "P122_SelbergClassCounterexamples", "P121_TensorGeometryGrh", "P120b_UniversalWitness_OpenAiAnalyticErhNs", "P124_SbpCarrierBoundClosures"]
  },
  {
    group: "suite",
    specialSlug: "ns-erh",
    pdf: "papers/ns-erh.pdf",
    tex: "papers/ns-erh.tex",
    wb: "papers/ns-workbook.html",
    fc: "papers/ns-flowchart.html",
    visual: "papers/sbp-p00-ns-erh-map.html",
    title: "Parabolic Criticality, Nonlinear Enstrophy Phase Transitions, and the Unforced Navier–Stokes Embodiment of the Extended Riemann Hypothesis",
    summary: "Continued-fraction Worpitzky criticality at $\\rho = 1/4$, unforced enstrophy fold $\\Omega_{\\mathrm{fold}} = \\frac{4}{9}\\Omega_*$ and forced saddle-node threshold $F_{\\mathrm{crit}}$, reciprocal-ray Gronwall barriers, and the four-way equivalence between prime confinement and ERH.",
    plainSummary: "Connects sudden tipping points in unforced fluid dynamics and continued-fraction recurrences directly to prime-number confinement (Extended Riemann Hypothesis, ERH).",
    modules: ["P116f_NDNavierStokesKuttakaCF", "P116i_NsPhaseTransitionCriticality", "P116j_UnforcedNsErhEmbodiment", "P108w_PrimeBlowupFilterErh", "P120b_UniversalWitness_OpenAiAnalyticErhNs", "P204_ClassicalHandSolved"]
  },
  {
    group: "suite",
    pdf: "papers/sbp-universal-solver.pdf",
    tex: "papers/sbp-universal-solver.tex",
    wb: "papers/sbp-us-workbook.html",
    fc: "papers/sbp-us-flowchart.html",
    badge: "SBP Suite Monograph",
    title: "The Four-Piece SBP Universal Solver: Projective Kuttaka Charts, Dual-Reading Riccati Flows, Three-Phase Navier–Stokes Enstrophy, and Analytic $L$-Cylinders",
    summary: "Self-contained mathematical theory of `UniversalSolverBase` and `DomainAffineWitness` across the four SBP solver pieces and their Rocq 9.1.1 carrier closures (`P120`–`P124`).",
    plainSummary: "Presents the mathematical foundation of the four-part universal solver across projective charts, dynamic flows, fluid energy, and analytic cylinders.",
    modules: ["P120_UniversalSolverWitness", "P120a_UniversalWitness_AbcAndArtin", "P120b_UniversalWitness_OpenAiAnalyticErhNs", "P124_SbpCarrierBoundClosures"]
  },
  {
    group: "suite",
    pdf: "papers/sbp-vojta-abc-szpiro.pdf",
    tex: "papers/sbp-vojta-abc-szpiro.tex",
    wb: "papers/sbp-abc-workbook.html",
    fc: "papers/sbp-abc-flowchart.html",
    badge: "SBP Suite Monograph",
    title: "Concrete Cylinder Carriers and Chained SBP Closures: Vojta's Inequality, Field and Rational $ABC$, Effective Cutoffs, Weierstrass Szpiro Bounds, and Bogomolov–Miyaoka–Yau",
    summary: "Chained SBP carrier closures for Vojta's inequality (`#39`), field and rational $ABC$ (`#01`, `#02`), Szpiro (`#34`), Bogomolov–Miyaoka–Yau (`#05`), and the `AbsoluteShtuka` carrier closure (`P120e`, `P124`).",
    plainSummary: "Chains computer-verified bounds across classic height and divisibility theorems, including Vojta's inequality, ABC, Szpiro, and geometric surface inequalities.",
    modules: ["P109_ABC", "P120a_UniversalWitness_AbcAndArtin", "P120d_UniversalWitness_AlpogeRemaining", "P120e_UniversalWitness_ChainedClosures", "P124_SbpCarrierBoundClosures"]
  },
  {
    group: "suite",
    pdf: "papers/sbp-ag-shtuka-diophantine.pdf",
    tex: "papers/sbp-ag-shtuka-diophantine.tex",
    wb: "papers/sbp-ag-workbook.html",
    fc: "papers/sbp-ag-flowchart.html",
    badge: "SBP Suite Monograph",
    title: "Projective Cylinders, Finite Étale Schemes, and Absolute Shtukas: Machine-Checked Higher Algebraic Geometry and Mordell–Bombieri–Lang Implication Hierarchies",
    summary: "Higher algebraic geometry in the SBP engine: `kuttaka_absolute_shtuka` closures of Bombieri–Lang (`#06`–`#08`, `#36`), finite mod-$m$ residue scheme Faltings cosets (`#12`), and uniform Mordell / plane curves (`#26`, `#37`, `#38`).",
    plainSummary: "Develops higher algebraic geometry inside the proof engine, connecting projective cylinders and finite schemes to curve-point finiteness hierarchies.",
    modules: ["P114_AbsoluteShtuka", "P119b_AbsoluteShtukaFrontier", "P120c_UniversalWitness_BombieriLangToMordell", "P120e_UniversalWitness_ChainedClosures", "P124_SbpCarrierBoundClosures"]
  },
  {
    group: "suite",
    pdf: "papers/sbp-diophantine-zp-schanuel.pdf",
    tex: "papers/sbp-diophantine-zp-schanuel.tex",
    wb: "papers/sbp-dioph-workbook.html",
    fc: "papers/sbp-dioph-flowchart.html",
    badge: "SBP Suite Monograph",
    title: "Divisor-Slope Polyhedra, Arakelov $S$-Smooth Balance, Zilber–Pink Heights, and Kuttaka Transcendence: Machine-Checked Diophantine Reductions in Rocq 9.1.1",
    summary: "Diophantine approximation, $S$-unit balance, Zilber–Pink height and atypical-intersection closures (`#40`, `#41`), and Kuttaka transcendence / Schanuel polyhedra (`#53`).",
    plainSummary: "Establishes machine-checked reductions for rational approximation, smooth-number balance, intersection heights, and transcendence polyhedra.",
    modules: ["P110c_IrrationalPrimeZeroAnchor", "P116b_ClassicNTFrameworks", "P120d_UniversalWitness_AlpogeRemaining", "P124_SbpCarrierBoundClosures"]
  },
  {
    group: "suite",
    pdf: "papers/sbp-elliptic-serre-class.pdf",
    tex: "papers/sbp-elliptic-serre-class.tex",
    wb: "papers/sbp-ec-workbook.html",
    fc: "papers/sbp-ec-flowchart.html",
    badge: "SBP Suite Monograph",
    title: "Elliptic Cylinders, Galois Selmer Torsion, and Class-Group Polyhedra: Effective Shafarevich, Serre Uniformity, Lang–Silverman Heights, and Brauer–Siegel Bounds in Rocq",
    summary: "Unconditional SBP carrier closures for Class Groups (`#09`), Lang–Silverman heights (`#24`, `#25`), Serre Uniformity at $P_0 = 37$ (`#28`), Shafarevich Varieties (`#29`), and Galois Selmer Torsion (`#35`).",
    plainSummary: "Delivers unconditional proof-engine bounds for elliptic curves, class groups, torsion limits, and canonical height estimates.",
    modules: ["P00V_SelmerCylinder", "P120d_UniversalWitness_AlpogeRemaining", "P124_SbpCarrierBoundClosures"]
  },
  {
    group: "suite",
    pdf: "papers/sbp-skolem-fp-sumprod.pdf",
    tex: "papers/sbp-skolem-fp-sumprod.tex",
    wb: "papers/sbp-comb-workbook.html",
    fc: "papers/sbp-comb-flowchart.html",
    badge: "SBP Suite Monograph",
    title: "Unconditional Kuttaka Skolem Positivity, Cantor Quadratic Bijections, Geometric Erdős–Szemerédi Dichotomy, and Prime-Gap Witnesses in Rocq 9.1.1",
    summary: "Unconditional discrete and combinatorial theorems in the SBP engine: Skolem positivity, Fueter–Pólya / Cantor quadratic bijections, log-cylinder Erdős–Szemerédi sum–product dichotomy, and prime-gap witnesses.",
    plainSummary: "Proves discrete and combinatorial results unconditionally, covering sequence positivity, quadratic bijections, sum–product dichotomies, and prime gaps.",
    modules: ["P116_SkolemPositivity", "P116a_ErdosSzemerediSumProduct", "P204_ClassicalHandSolved"]
  },
  {
    group: "classical",
    pdf: "papers/dedekind-artin.pdf",
    tex: "papers/dedekind-artin.tex",
    wb: "papers/da-workbook.html",
    fc: "papers/da-flowchart.html",
    badge: "Classical Hand-Solved PDF",
    title: "Artin Formalism, Brauer Induction, and the Aramata–Brauer Theorem for Dedekind Zeta Quotients and $L$-Functions",
    summary: "Self-contained classical development of Artin $L$-functions and Dedekind zeta quotients, proving the representation-theoretic framework and Aramata–Brauer while isolating the non-abelian holomorphy obstruction.",
    plainSummary: "Develops classical zeta-function quotients and representation-theoretic induction, isolating the exact holomorphy barrier in the non-abelian case.",
    modules: ["P120a_UniversalWitness_AbcAndArtin", "P204_ClassicalHandSolved"]
  },
  {
    group: "classical",
    pdf: "papers/effective-roth.pdf",
    tex: "papers/effective-roth.tex",
    wb: "papers/roth-workbook.html",
    fc: "papers/roth-flowchart.html",
    badge: "Classical Hand-Solved PDF",
    title: "Effective Rational Approximation to Algebraic Numbers: Liouville Bounds, Quadratic Norm Forms, and the Index–Ineffectivity Obstruction",
    summary: "Self-contained classical development of effective rational approximation, proving Liouville and quadratic norm-form bounds while isolating the exact ineffectivity barrier in Roth's theorem for degree $d \\ge 3$.",
    plainSummary: "Derives explicit rational approximation bounds for algebraic numbers and pinpoints where classical effectiveness breaks down at higher degrees.",
    modules: ["P204_ClassicalHandSolved"]
  },
  {
    group: "classical",
    pdf: "papers/erdos-szemeredi.pdf",
    tex: "papers/erdos-szemeredi.tex",
    wb: "papers/es-workbook.html",
    fc: "papers/es-flowchart.html",
    badge: "Classical Hand-Solved PDF",
    title: "Incidence Geometry, Energy Bounds, and Exact Dichotomies for the Erdős–Szemerédi Sum–Product Problem",
    summary: "Self-contained classical development of the Erdős–Szemerédi sum–product problem via incidence geometry and multiplicative/additive energy bounds, isolating the exponent gap.",
    plainSummary: "Analyzes the sum–product problem via incidence geometry and energy bounds, isolating the remaining gap in growth exponents.",
    modules: ["P116a_ErdosSzemerediSumProduct", "P204_ClassicalHandSolved"]
  },
  {
    group: "classical",
    pdf: "papers/ns-prelinimary.pdf",
    tex: "papers/ns-prelinimary.tex",
    wb: "papers/ns-workbook.html",
    fc: "papers/ns-flowchart.html",
    badge: "Classical Preliminary Paper",
    title: "Parabolic Criticality and Phase Transitions in Continued-Fraction Recurrences and Nonlinear Enstrophy Dynamics",
    summary: "Preliminary classical paper focusing on Sections 1–6 of the Navier–Stokes / continued-fraction criticality program (Worpitzky threshold, Jordan coalescence, unforced fold, and forced saddle-node transitions).",
    plainSummary: "Covers the foundational phase-transition analysis for continued-fraction recurrences and nonlinear fluid-energy thresholds.",
    modules: ["P116f_NDNavierStokesKuttakaCF", "P116i_NsPhaseTransitionCriticality", "P204_ClassicalHandSolved"]
  },
  {
    group: "reference",
    pdf: "papers/universal-solver.pdf",
    tex: "papers/universal-solver.tex",
    badge: "Specification & Audit PDF",
    title: "Specification, Declaration Inventory, and Axiom Audit of `UniversalSolverBase` and `DomainAffineWitness` in the Rocq/Coq 9.1.1 Proof Engine",
    summary: "Complete line-by-line specification, declaration inventory, and `Print Assumptions` audit of `UniversalSolverBase` and `DomainAffineWitness` across the entire Rocq/Coq 9.1.1 engine.",
    plainSummary: "Provides the complete declaration inventory and machine-checked axiom audit for the core universal solver framework.",
    modules: ["P120_UniversalSolverWitness", "P124_SbpCarrierBoundClosures"]
  }
];

function pdfSizeLabel(pdfPath) {
  const base = pdfPath.split("/").pop();
  return PAPER_SIZES[base] ? ` · ${PAPER_SIZES[base]} KB` : "";
}

// Short sidebar labels, keyed by PDF path.
const PUB_SHORT = {
  "papers/rh-discretization-monograph.pdf": "RH Discretization",
  "papers/ns-erh.pdf": "Fluid Dynamics & ERH",
  "papers/a-sign-is-a-wasted-bit.pdf": "A Sign Is a Wasted Bit",
  "papers/sbp-universal-solver.pdf": "Four-Piece Universal Solver",
  "papers/sbp-vojta-abc-szpiro.pdf": "Vojta, ABC & Szpiro",
  "papers/sbp-ag-shtuka-diophantine.pdf": "Shtukas & Diophantine Geometry",
  "papers/sbp-diophantine-zp-schanuel.pdf": "Zilber–Pink & Schanuel",
  "papers/sbp-elliptic-serre-class.pdf": "Elliptic Curves & Class Groups",
  "papers/sbp-skolem-fp-sumprod.pdf": "Skolem, Finite Fields & Sum–Product",
  "papers/dedekind-artin.pdf": "Dedekind–Artin",
  "papers/effective-roth.pdf": "Effective Roth",
  "papers/erdos-szemeredi.pdf": "Erdős–Szemerédi",
  "papers/ns-prelinimary.pdf": "Fluid Criticality (Preliminary)",
  "papers/universal-solver.pdf": "Universal Solver Specification"
};

/** Route id of a paper: its PDF file name without extension. */
export const pubId = (p) => p.pdf.split("/").pop().replace(/\.pdf$/, "");
export const pubShort = (p) => PUB_SHORT[p.pdf] || pubId(p);

const GROUP_INTROS = {
  flagship: "Start here for the complete picture — one self-contained monograph covering the core number line, automatic rescaling, formal proofs, and cross-language results.",
  suite: "Once you have the core rule, these monographs apply the same verified framework to geometry, dynamics, prime numbers, and higher algebra.",
  classical: "These companion papers solve the same topics by hand using classical methods, making it easy to compare every step directly.",
  reference: "For deep review and due diligence, this specification catalogs every core declaration and computer-checked axiom audit."
};

/** Render the Publications catalog overview when visiting #pubs with no paper id. */
export function renderPubCatalog() {
  const host = $("#v-pub");
  const flagship = PAPER_CATALOG[0];
  const flagshipShort = flagship.plainSummary || "";
  let html = `<article class="doc">` +
    `<div class="sub-hero">` +
    `<div>` +
    `<div class="kicker">Publications · ${PAPER_CATALOG.length} Monographs &amp; Papers</div>` +
    `<h1>The Full Written Record.</h1>` +
    `<p class="lead">Start with one paper, then go as deep as you need. Every entry links straight to a readable PDF and its full source files.</p>` +
    `<div class="sub-hero-acts">` +
    `<a class="pdf-go" href="#pubs/${esc(pubId(flagship))}">Read Flagship Monograph →</a>` +
    `<a class="paper-pill" href="${esc(flagship.pdf)}" target="_blank" rel="noopener">Direct PDF${esc(pdfSizeLabel(flagship.pdf))}</a>` +
    `</div>` +
    `</div>` +
    `<div class="sub-hero-vis"><img src="assets/img/hero-pubs.jpg" alt="Technical monographs, mirrored number line, and proof graph"></div>` +
    `</div>` +
    `<p style="font-size:14.5px;line-height:1.5;color:var(--ink2);font-style:italic;border-left:3px solid var(--accent-bd);padding:4px 0 4px 12px;margin:20px 0 10px;max-width:72ch">${esc(GROUP_INTROS.flagship)}</p>` +
    `<h2>Start Here</h2>` +
    `<div class="entries">` +
    `<a class="entry" href="#pubs/${esc(pubId(flagship))}" style="grid-column:1 / -1;border:1.5px solid var(--accent-bd);background:var(--accent-bg)">` +
    `<div class="kicker">Flagship Monograph · Recommended First Read</div>` +
    `<h3>${esc(pubShort(flagship))}</h3>` +
    `<p>${esc(flagshipShort)}</p>` +
    `</a>` +
    `</div>`;
  for (const g of PAPER_GROUPS) {
    if (g.id === "flagship") continue;
    const list = PAPER_CATALOG.filter((p) => p.group === g.id);
    if (!list.length) continue;
    html += `<p style="font-size:14.5px;line-height:1.5;color:var(--ink2);font-style:italic;border-left:3px solid var(--accent-bd);padding:4px 0 4px 12px;margin:22px 0 8px;max-width:72ch">${esc(GROUP_INTROS[g.id] || "")}</p>` +
      `<h2>${esc(g.label)}</h2><div class="entries">`;
    for (const p of list) {
      const short = p.plainSummary || p.summary.replace(/\$[^$]*\$/g, "").replace(/`[^`]*`/g, "").replace(/\s+/g, " ").trim();
      html += `<a class="entry" href="#pubs/${esc(pubId(p))}">` +
        `<h3>${esc(pubShort(p))}</h3>` +
        `<p>${esc(short)}</p>` +
        `</a>`;
    }
    html += `</div>`;
  }
  html += `<div class="why-hero"><div class="kicker">Why Choose SBP</div><h2>Transparent Evidence Ready for Technical Review</h2><p>Every claim across SBP’s software, robotics, and processor work is backed by open monographs, research notes, and technical datasheets your specialists can review directly. Complete documentation lowers due-diligence risk and keeps commercial licensing evaluations straightforward via <a href="mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry">info@threetwoimc.com</a> (NDA available).</p></div>` +
    `<section style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:14px;padding:16px 20px;margin:26px 0 18px;border:1px solid var(--accent-bd);border-radius:12px;background:var(--accent-bg)">` +
    `<div style="min-width:220px;flex:1">` +
    `<div style="font-size:11.5px;font-weight:700;text-transform:uppercase;letter-spacing:.06em;color:var(--accent);margin-bottom:3px">Explore Further</div>` +
    `<div style="font-size:15.5px;font-weight:700;color:var(--ink)">Try SBP Yourself</div>` +
    `<div style="font-size:13.5px;line-height:1.45;color:var(--ink2);margin-top:2px">Run live comparisons in your browser or return to the overview.</div>` +
    `</div>` +
    `<div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center"><a class="pdf-go" href="try.html">Try It Live →</a><a class="paper-pill" href="#home">Back to Home</a></div>` +
    `</section>`;
  html += `<p class="legend">All papers are licensed under <a href="LICENSE.md">PolyForm Noncommercial 1.0.0 (modified: no patent license)</a> · Patent pending · <a href="mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry">Commercial licensing &amp; inquiries (info@threetwoimc.com)</a>.</p></article>`;
  host.innerHTML = html;
  math(host);
  return true;
}

/** Render one paper into #v-pub; returns false when the id is unknown. */
export function renderPub(id) {
  if (!id || id === "catalog") return renderPubCatalog();
  const p = PAPER_CATALOG.find((x) => pubId(x) === id);
  const host = $("#v-pub");
  if (!p) return false;
  const g = PAPER_GROUPS.find((x) => x.id === p.group);
  const sp = p.specialSlug ? SPECIAL.find((c) => c.slug === p.specialSlug) : null;
  const mods = p.modules || (sp ? sp.modules : []);
  host.innerHTML = `<article class="doc">` +
    `<div class="kicker">${esc(g ? g.label : "Paper")} · <a href="#pubs">← All Publications</a></div>` +
    `<h1>${prose(p.title)}</h1>` +
    (sp ? `<div><span class="chip st-${sp.status}">${STATUS[sp.status]}</span></div>` : "") +
    `<p class="lead">${prose(p.summary)}</p>` +
    `<div class="paper-acts">` +
    `<a class="pdf-go" href="${esc(p.pdf)}" target="_blank" rel="noopener">PDF${esc(pdfSizeLabel(p.pdf))}</a>` +
    (p.tex ? `<a class="paper-pill" href="${esc(p.tex)}">LaTeX source (.tex)</a>` : "") +
    (p.wb ? `<a class="paper-pill" href="${esc(p.wb)}">Workbook</a>` : "") +
    (p.fc ? `<a class="paper-pill" href="${esc(p.fc)}">Flowchart</a>` : "") +
    (p.visual ? `<a class="paper-pill" href="${esc(p.visual)}">Visual map</a>` : "") +
    `</div>` +
    (mods.length ? `<details class="tech-drawer"><summary>Show technical details (formal proof modules)</summary><h2>Formal proof modules</h2><p>${mods.map(modLink).join(" ")}</p></details>` : "") +
    `</article>`;
  math(host);
  return true;
}
