// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Publications: paper catalog and the one-paper view (summary, PDF and LaTeX source).
import { $, DATA, SPECIAL, STATUS, esc, math, modLink, prose } from "./core.js";

const PAPER_SIZES = DATA.paper_sizes || {};
export const PAPER_GROUPS = [
  { id: "flagship", label: "Flagship Monograph" },
  { id: "suite", label: "Research Program: Monographs" },
  { id: "classical", label: "Classical Hand-Solved Papers" },
  { id: "reference", label: "Specification & Audit" }
];
export const PAPER_CATALOG = [
  {
    group: "flagship",
    pdf: "papers/a-sign-is-a-wasted-bit.pdf",
    tex: "papers/a-sign-is-a-wasted-bit.tex",
    badge: "Flagship Monograph",
    title: "A Sign Is a Wasted Bit: The Virtual-Mirror Integer Line and Unified Offset, Logarithmic, and Polar Arithmetic in SBP",
    summary: "Develops the generic virtual-mirror theory unifying the symmetric signed integer line, Gray integers, balanced $\\mathbb{F}_p$ encoding, sign-mirror offset sums (`P00F.vadd`), subnormal-free logarithmic and polar arithmetic, CSD shift-add ladders, $\\mathbb{RP}^1/S^2$ compactification, auto-rebasing laws, Rocq/Coq 9.1.1 formal audit (463 modules), and 16/32/64-bit (vs. `f128`) evaluation across seven SDK targets.",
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
    modules: ["P116f_NDNavierStokesKuttakaCF", "P116i_NsPhaseTransitionCriticality", "P204_ClassicalHandSolved"]
  },
  {
    group: "reference",
    pdf: "papers/universal-solver.pdf",
    tex: "papers/universal-solver.tex",
    badge: "Specification & Audit PDF",
    title: "Specification, Declaration Inventory, and Axiom Audit of `UniversalSolverBase` and `DomainAffineWitness` in the Rocq/Coq 9.1.1 Proof Engine",
    summary: "Complete line-by-line specification, declaration inventory, and `Print Assumptions` audit of `UniversalSolverBase` and `DomainAffineWitness` across the entire Rocq/Coq 9.1.1 engine.",
    modules: ["P120_UniversalSolverWitness", "P124_SbpCarrierBoundClosures"]
  }
];

function pdfSizeLabel(pdfPath) {
  const base = pdfPath.split("/").pop();
  return PAPER_SIZES[base] ? ` · ${PAPER_SIZES[base]} KB` : "";
}

// Short sidebar labels, keyed by PDF path.
const PUB_SHORT = {
  "papers/rh-discretization-monograph.pdf": "RH discretization",
  "papers/ns-erh.pdf": "NS–ERH",
  "papers/a-sign-is-a-wasted-bit.pdf": "A sign is a wasted bit",
  "papers/sbp-universal-solver.pdf": "Four-piece universal solver",
  "papers/sbp-vojta-abc-szpiro.pdf": "Vojta, ABC and Szpiro",
  "papers/sbp-ag-shtuka-diophantine.pdf": "Shtukas and Diophantine geometry",
  "papers/sbp-diophantine-zp-schanuel.pdf": "Zilber–Pink and Schanuel",
  "papers/sbp-elliptic-serre-class.pdf": "Elliptic, Serre and class groups",
  "papers/sbp-skolem-fp-sumprod.pdf": "Skolem, F_p and sum–product",
  "papers/dedekind-artin.pdf": "Dedekind–Artin",
  "papers/effective-roth.pdf": "Effective Roth",
  "papers/erdos-szemeredi.pdf": "Erdős–Szemerédi",
  "papers/ns-prelinimary.pdf": "NS preliminary",
  "papers/universal-solver.pdf": "Universal solver specification"
};

/** Route id of a paper: its PDF file name without extension. */
export const pubId = (p) => p.pdf.split("/").pop().replace(/\.pdf$/, "");
export const pubShort = (p) => PUB_SHORT[p.pdf] || pubId(p);

/** Render the Publications catalog overview when visiting #pubs with no paper id. */
export function renderPubCatalog() {
  const host = $("#v-pub");
  const flagship = PAPER_CATALOG[0];
  let html = `<article class="doc">` +
    `<div class="sub-hero">` +
    `<div>` +
    `<div class="kicker">Publications · ${PAPER_CATALOG.length} Monographs &amp; Papers</div>` +
    `<h1>The Papers Behind the Arithmetic.</h1>` +
    `<p class="lead">These monographs and research papers tell the complete story behind Sign By Position, from the core number-line design to hardware layouts and open mathematical problems. If you are new here, start with the flagship monograph (<em>A Sign Is a Wasted Bit</em>) for a self-contained introduction before branching into the specialized papers. Each entry links directly to a readable PDF, source files, and the matching machine-checked proofs.</p>` +
    `<div class="sub-hero-acts">` +
    `<a class="pdf-go" href="#pubs/${esc(pubId(flagship))}">Read Flagship Monograph →</a>` +
    `<a class="paper-pill" href="${esc(flagship.pdf)}" target="_blank" rel="noopener">Direct PDF${esc(pdfSizeLabel(flagship.pdf))}</a>` +
    `</div>` +
    `</div>` +
    `<div class="sub-hero-vis"><img src="assets/img/hero-pubs.jpg" alt="Technical monographs, mirrored number line, and proof graph"></div>` +
    `</div>`;
  for (const g of PAPER_GROUPS) {
    const list = PAPER_CATALOG.filter((p) => p.group === g.id);
    if (!list.length) continue;
    html += `<h2>${esc(g.label)}</h2><div class="entries">`;
    for (const p of list) {
      html += `<a class="entry" href="#pubs/${esc(pubId(p))}">` +
        `<h3>${esc(pubShort(p))}</h3>` +
        `<p>${prose(p.summary.slice(0, 155))}${p.summary.length > 155 ? "…" : ""}</p>` +
        `</a>`;
    }
    html += `</div>`;
  }
  html += `<p class="legend">All papers are licensed under <a href="LICENSE.md">PolyForm Noncommercial 1.0.0 (modified: no patent license)</a> · <a href="https://github.com/kgrama/sbp-grh/issues" target="_blank" rel="noopener">Commercial licensing &amp; inquiries</a>.</p></article>`;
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
    (mods.length ? `<h2>Coq modules</h2><p>${mods.map(modLink).join(" ")}</p>` : "") +
    `</article>`;
  math(host);
  return true;
}
