// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Home (landing) view and the SBP tab: P00 core foundations and the explainer cards.
import {
  $, ALL_CARDS, CARDS, DATA, EXPLAINERS, STATUS,
  esc, math, modLink, noteBlock, page, prose
} from "./core.js";
import { coqDeclBlock, svgMarkerDefs } from "./components.js";
import { d3LayerOf } from "./engine3d.js";
import { PAPER_CATALOG } from "./pubs.js";

export const P00_ID = "p00";
const P00_MODS = () => DATA.modules.filter((m) => d3LayerOf(m.name) === 0);
const ePad = (c) => "E" + String(c.index).padStart(2, "0");

/** Hero SVG: full-width W-bit SBP number line, virtual mirror, ~x reflection, and two readings. */
function svgSbpLine() {
  return `<svg viewBox="0 0 820 248" role="img" aria-label="SBP whole-number line with center balance point, instant inversion, and two unified modes">` +
    svgMarkerDefs([
      { id: "sbp-arr-teal", fill: "var(--accent)", size: 5.5, orient: "auto-start-reverse" },
      { id: "sbp-arr-cond", fill: "var(--cond-ink)", size: 5.5, orient: "auto-start-reverse" }
    ]) +
    // Outer reflection arc (-inf <-> +inf)
    `<path d="M 102 98 Q 410 -10 718 98" fill="none" stroke="var(--cond-ink)" stroke-width="1.5" stroke-dasharray="5 4" marker-start="url(#sbp-arr-cond)" marker-end="url(#sbp-arr-cond)"/>` +
    `<rect x="308" y="16" width="204" height="20" rx="4" fill="var(--page)"/>` +
    `<text x="410" y="30" text-anchor="middle" font-size="11.5" font-weight="600" fill="var(--cond-ink)">flip 0↔1 to swap −∞ ↔ +∞</text>` +
    // Inner reflection arc (-1 <-> +1)
    `<path d="M 380 98 Q 410 66 440 98" fill="none" stroke="var(--accent)" stroke-width="1.6" stroke-dasharray="4 3" marker-start="url(#sbp-arr-teal)" marker-end="url(#sbp-arr-teal)"/>` +
    `<rect x="332" y="54" width="156" height="18" rx="4" fill="var(--page)"/>` +
    `<text x="410" y="67" text-anchor="middle" font-size="11.2" font-weight="600" fill="var(--accent)">flip 0↔1 to swap −1 ↔ +1</text>` +
    // Unsigned sentinels fixed by bit-flip
    `<text x="50" y="91" text-anchor="middle" font-size="10" fill="var(--ink2)">stays put</text>` +
    `<text x="770" y="91" text-anchor="middle" font-size="10" fill="var(--ink2)">stays put</text>` +
    // Number line bar segments (y = 100..134, height = 34)
    `<rect x="24" y="100" width="52" height="34" rx="5" fill="var(--dim-bg)" stroke="var(--dim-bd)" stroke-width="1.2"/>` +
    `<rect x="76" y="100" width="52" height="34" fill="var(--cond-bg)" stroke="var(--cond-bd)" stroke-width="1.2"/>` +
    `<rect x="128" y="100" width="276" height="34" fill="var(--warn-bg)" stroke="var(--warn-bd)" stroke-width="1.2"/>` +
    `<rect x="416" y="100" width="276" height="34" fill="var(--accent-bg)" stroke="var(--accent-bd)" stroke-width="1.2"/>` +
    `<rect x="692" y="100" width="52" height="34" fill="var(--cond-bg)" stroke="var(--cond-bd)" stroke-width="1.2"/>` +
    `<rect x="744" y="100" width="52" height="34" rx="5" fill="var(--dim-bg)" stroke="var(--dim-bd)" stroke-width="1.2"/>` +
    // Segment labels inside bar
    `<text x="50" y="121" text-anchor="middle" font-size="12.5" font-weight="700" fill="var(--dim-ink)">0</text>` +
    `<text x="102" y="121" text-anchor="middle" font-size="12.5" font-weight="700" fill="var(--cond-ink)">−∞</text>` +
    `<text x="266" y="121" text-anchor="middle" font-size="12" font-weight="600" fill="var(--warn-ink)">normal minus numbers</text>` +
    `<text x="526" y="121" text-anchor="middle" font-size="12" font-weight="600" fill="var(--accent)">normal plus numbers</text>` +
    `<text x="718" y="121" text-anchor="middle" font-size="12.5" font-weight="700" fill="var(--cond-ink)">+∞</text>` +
    `<text x="770" y="121" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--dim-ink)">invalid</text>` +
    // Tick for unit value (1.0)
    `<line x1="628" y1="96" x2="628" y2="138" stroke="var(--accent)" stroke-width="1.8"/>` +
    `<text x="628" y="153" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--accent)">1 (middle for × ÷)</text>` +
    // Center balance line
    `<line x1="410" y1="84" x2="410" y2="150" stroke="var(--ink)" stroke-width="2" stroke-dasharray="4 3"/>` +
    `<text x="410" y="164" text-anchor="middle" font-size="11" font-weight="700" fill="var(--ink)">center balance point</text>` +
    // Position labels below outer segments
    `<text x="50" y="150" text-anchor="middle" font-size="10" fill="var(--ink2)" font-family="ui-monospace, monospace">start</text>` +
    `<text x="102" y="150" text-anchor="middle" font-size="10" fill="var(--ink2)" font-family="ui-monospace, monospace">low</text>` +
    `<text x="382" y="150" text-anchor="middle" font-size="10" fill="var(--ink2)" font-family="ui-monospace, monospace">−1 step</text>` +
    `<text x="438" y="150" text-anchor="middle" font-size="10" fill="var(--ink2)" font-family="ui-monospace, monospace">+1 step</text>` +
    `<text x="718" y="150" text-anchor="middle" font-size="10" fill="var(--ink2)" font-family="ui-monospace, monospace">high</text>` +
    `<text x="770" y="150" text-anchor="middle" font-size="10" fill="var(--ink2)" font-family="ui-monospace, monospace">end</text>` +
    // Unsigned order label
    `<text x="24" y="165" font-size="10" fill="var(--ink2)">list order = size order (no extra minus tag, only one zero)</text>` +
    // Two readings callout boxes
    `<rect x="24" y="180" width="376" height="58" rx="8" fill="var(--bg)" stroke="var(--line)" stroke-width="1.2"/>` +
    `<text x="40" y="200" font-size="12" font-weight="700" fill="var(--ink)">Add &amp; Subtract Mode</text>` +
    `<text x="40" y="217" font-size="11.2" fill="var(--ink2)" font-family="ui-monospace, monospace">flip = opposite sign  ·  shift from the middle</text>` +
    `<text x="40" y="231" font-size="10.8" fill="var(--ink2)">Add or subtract straight on whole numbers — no special cases, no cheat sheets.</text>` +
    `<rect x="420" y="180" width="376" height="58" rx="8" fill="var(--bg)" stroke="var(--line)" stroke-width="1.2"/>` +
    `<text x="436" y="200" font-size="12" font-weight="700" fill="var(--accent)">Multiply &amp; Divide Mode</text>` +
    `<text x="436" y="217" font-size="11.2" fill="var(--ink2)" font-family="ui-monospace, monospace">flip = upside-down (1 ÷ x)  ·  same add rule, centered at 1</text>` +
    `<text x="436" y="231" font-size="10.8" fill="var(--ink2)">Same relative detail everywhere — no sudden precision drop, no decimal formats.</text>` +
    `</svg>`;
}

/** Mini SVG 1: Log magnitude line with |z|=1 virtual mirror + rebase scale line. */
function svgLogRebase() {
  const ticks = [34, 58, 82, 106, 154, 178, 202, 226];
  const labels = ["⅛", "¼", "½", "e⁻ˢ", "eˢ", "2", "4", "8"];
  return `<svg viewBox="0 0 260 156" role="img" aria-label="Logarithmic magnitude line and rescaling base line around the unit center">` +
    svgMarkerDefs([{ id: "lg-arr", fill: "var(--accent)", size: 5, orient: "auto-start-reverse" }]) +
    `<text x="130" y="16" text-anchor="middle" font-size="11" font-weight="700" fill="var(--ink)">Log line: |z| = 1 center</text>` +
    // Reciprocal arc
    `<path d="M 58 51 Q 130 16 202 51" fill="none" stroke="var(--accent)" stroke-width="1.5" stroke-dasharray="4 3" marker-start="url(#lg-arr)" marker-end="url(#lg-arr)"/>` +
    `<rect x="82" y="26" width="96" height="15" rx="3" fill="var(--page)"/>` +
    `<text x="130" y="37" text-anchor="middle" font-size="10" font-weight="600" fill="var(--accent)">flip : |z| ↔ 1/|z|</text>` +
    // Main log axis
    `<line x1="20" y1="58" x2="240" y2="58" stroke="var(--ink2)" stroke-width="1.6"/>` +
    `<line x1="130" y1="45" x2="130" y2="75" stroke="var(--ink)" stroke-width="1.8" stroke-dasharray="3 2"/>` +
    ticks.map((x, i) =>
      `<line x1="${x}" y1="52" x2="${x}" y2="64" stroke="${i < 4 ? "var(--warn-ink)" : "var(--accent)"}" stroke-width="2"/>` +
      `<text x="${x}" y="76" text-anchor="middle" font-size="9.5" fill="var(--ink2)">${labels[i]}</text>`
    ).join("") +
    `<text x="130" y="88" text-anchor="middle" font-size="9.5" font-weight="700" fill="var(--ink)">|z| = 1 (center)</text>` +
    // Rebase line below
    `<line x1="18" y1="100" x2="242" y2="100" stroke="var(--line)" stroke-width="1"/>` +
    `<text x="130" y="116" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--ink)">Rescale line: flip inverts base</text>` +
    `<rect x="30" y="126" width="94" height="18" rx="4" fill="var(--cond-bg)" stroke="var(--cond-bd)"/>` +
    `<rect x="136" y="126" width="94" height="18" rx="4" fill="var(--accent-bg)" stroke="var(--accent-bd)"/>` +
    `<line x1="130" y1="122" x2="130" y2="148" stroke="var(--ink)" stroke-width="1.5" stroke-dasharray="3 2"/>` +
    `<text x="77" y="139" text-anchor="middle" font-size="10" font-weight="600" fill="var(--cond-ink)">1/α  (lower)</text>` +
    `<text x="183" y="139" text-anchor="middle" font-size="10" font-weight="600" fill="var(--accent)">α  (upper)</text>` +
    `</svg>`;
}

/** Mini SVG 2: Log-polar unit circle + 1D complex Gray spiral + ~w inversion. */
function svgComplexSpiral() {
  const pts = [];
  for (let i = 0; i <= 60; i++) {
    const t = i / 60;
    const ang = -0.3 + t * Math.PI * 3.1;
    const r = 16 + t * 50;
    pts.push(`${(130 + r * Math.cos(ang)).toFixed(1)},${(82 + r * Math.sin(ang)).toFixed(1)}`);
  }
  return `<svg viewBox="0 0 260 156" role="img" aria-label="Log-polar unit circle and single-integer complex spiral with exact reciprocal">` +
    svgMarkerDefs([{ id: "sp-arr", fill: "var(--accent)", size: 5, orient: "auto" }]) +
    `<text x="130" y="16" text-anchor="middle" font-size="11" font-weight="700" fill="var(--ink)">Spiral of points &amp; 1-switch steps</text>` +
    // Axes
    `<line x1="48" y1="82" x2="212" y2="82" stroke="var(--line)" stroke-width="1"/>` +
    `<line x1="130" y1="26" x2="130" y2="140" stroke="var(--line)" stroke-width="1"/>` +
    // Unit circle |z| = 1
    `<circle cx="130" cy="82" r="40" fill="none" stroke="var(--ink)" stroke-width="1.4" stroke-dasharray="4 3"/>` +
    `<text x="174" y="46" font-size="9.5" font-weight="700" fill="var(--ink)" stroke="var(--page)" stroke-width="3" paint-order="stroke">|z| = 1</text>` +
    // Logarithmic spiral path
    `<polyline points="${pts.join(" ")}" fill="none" stroke="var(--cond-ink)" stroke-width="1.6" stroke-opacity="0.85"/>` +
    // Marked point z inside unit circle and 1/z outside (conjugate-reflected)
    `<circle cx="111" cy="65" r="3.8" fill="var(--warn-ink)"/>` +
    `<circle cx="163" cy="112" r="3.8" fill="var(--accent)"/>` +
    `<path d="M 114 68 L 158 107" fill="none" stroke="var(--accent)" stroke-width="1.5" stroke-dasharray="3 2" marker-end="url(#sp-arr)"/>` +
    `<text x="77" y="61" font-size="9.5" font-weight="700" fill="var(--warn-ink)" stroke="var(--page)" stroke-width="3.5" paint-order="stroke">z</text>` +
    `<text x="169" y="121" font-size="9.5" font-weight="700" fill="var(--accent)" stroke="var(--page)" stroke-width="3.5" paint-order="stroke">1/z</text>` +
    // 1-bit Gray step highlight on crossing
    `<circle cx="152" cy="49" r="3.2" fill="var(--ok-ink)"/>` +
    `<circle cx="162" cy="58" r="3.2" fill="var(--ok-ink)"/>` +
    `<text x="208" y="72" text-anchor="middle" font-size="9" font-weight="600" fill="var(--ok-ink)" stroke="var(--page)" stroke-width="3" paint-order="stroke">+1 = 1 switch</text>` +
    `<text x="130" y="150" text-anchor="middle" font-size="9.5" fill="var(--ink2)">one flip gives the exact opposite point (1 ÷ z)</text>` +
    `</svg>`;
}

/** Mini SVG 3: Stacked 1D number lines -> cylinders -> half-space polyhedron. */
function svgCylinderStack() {
  const axes = [
    { y: 40, label: "Linear", fill: "var(--warn-bg)", bd: "var(--warn-bd)", ink: "var(--warn-ink)" },
    { y: 60, label: "Log", fill: "var(--accent-bg)", bd: "var(--accent-bd)", ink: "var(--accent)" },
    { y: 80, label: "Phase", fill: "var(--cond-bg)", bd: "var(--cond-bd)", ink: "var(--cond-ink)" },
    { y: 100, label: "Ratios", fill: "var(--ok-bg)", bd: "var(--ok-bd)", ink: "var(--ok-ink)" },
    { y: 120, label: "Prime", fill: "var(--dim-bg)", bd: "var(--dim-bd)", ink: "var(--dim-ink)" }
  ];
  return `<svg viewBox="0 0 260 156" role="img" aria-label="1D number lines compose into cylinders and half-space polyhedra">` +
    svgMarkerDefs([{ id: "st-arr", fill: "var(--ink2)", size: 5, orient: "auto" }]) +
    `<text x="130" y="16" text-anchor="middle" font-size="11" font-weight="700" fill="var(--ink)">1D lines → Cylinders → 3D Shapes</text>` +
    // Left: stacked 1D number lines
    axes.map((a) =>
      `<rect x="12" y="${a.y - 7}" width="58" height="14" rx="3" fill="${a.fill}" stroke="${a.bd}"/>` +
      `<text x="41" y="${a.y + 3.5}" text-anchor="middle" font-size="9" font-weight="700" fill="${a.ink}">${a.label}</text>`
    ).join("") +
    // Arrows to cylinder
    `<line x1="74" y1="80" x2="94" y2="80" stroke="var(--ink2)" stroke-width="1.3" marker-end="url(#st-arr)"/>` +
    // Middle: wireframe cylinder
    `<ellipse cx="126" cy="48" rx="26" ry="9" fill="var(--accent-bg)" stroke="var(--accent)" stroke-width="1.3"/>` +
    `<rect x="100" y="48" width="52" height="64" fill="var(--accent-bg)" fill-opacity="0.45" stroke="none"/>` +
    `<line x1="100" y1="48" x2="100" y2="112" stroke="var(--accent)" stroke-width="1.3"/>` +
    `<line x1="152" y1="48" x2="152" y2="112" stroke="var(--accent)" stroke-width="1.3"/>` +
    `<ellipse cx="126" cy="112" rx="26" ry="9" fill="var(--accent-bg)" fill-opacity="0.65" stroke="var(--accent)" stroke-width="1.3"/>` +
    `<line x1="100" y1="80" x2="152" y2="80" stroke="var(--ink)" stroke-width="1.2" stroke-dasharray="3 2"/>` +
    `<text x="126" y="136" text-anchor="middle" font-size="9.5" font-weight="600" fill="var(--ink2)">Cylinder</text>` +
    // Arrow to polyhedron
    `<line x1="157" y1="80" x2="177" y2="80" stroke="var(--ink2)" stroke-width="1.3" marker-end="url(#st-arr)"/>` +
    // Right: shaded half-space polyhedron
    `<polygon points="188,108 198,46 238,40 248,88 222,120" fill="var(--cond-bg)" stroke="var(--cond-ink)" stroke-width="1.4"/>` +
    `<line x1="198" y1="46" x2="222" y2="120" stroke="var(--cond-ink)" stroke-width="0.9" stroke-dasharray="3 2"/>` +
    `<line x1="188" y1="108" x2="248" y2="88" stroke="var(--cond-ink)" stroke-width="0.9" stroke-dasharray="3 2"/>` +
    `<circle cx="218" cy="79" r="3" fill="var(--accent)"/>` +
    `<text x="218" y="136" text-anchor="middle" font-size="9.5" font-weight="600" fill="var(--ink2)">3D Shape</text>` +
    `<text x="130" y="150" text-anchor="middle" font-size="9.5" fill="var(--ink2)">Shared symmetry &amp; rescaling rules at every layer</text>` +
    `</svg>`;
}

const NL_FAMILIES = [
  {
    title: "Linear Signed Integer Line",
    refs: `<a href="#sbp/explainer-01-sbp-word">E01</a> · <a href="#engine/modules/P00C_Integers">P00C</a> · <a href="#engine/modules/N01_SignMirrorLine">N01</a> · <a href="#engine/modules/P00F_TwoReadings">P00F</a>`,
    desc: `Unsigned integers act as a symmetric signed line with <strong>no sign bit and no <code>−0</code></strong>: <code>~x</code> is exact negation (<code>−x</code>), unsigned <code>&lt;</code> equals signed <code>&lt;</code>, and one unified mirror-offset integer adder handles addition and subtraction without sign-magnitude branching.`
  },
  {
    title: "Log &amp; Rebase Lines",
    refs: `<a href="#sbp/explainer-08-log-logpolar-complex-irrational">E08</a> · <a href="#engine/modules/N02_RadialLogLine">N02</a> · <a href="#engine/modules/N06_RebaseLine">N06</a> · <a href="#engine/modules/P00B_NoSubnormals">P00B</a>`,
    desc: `Reading the <strong>exact same integers</strong> multiplicatively produces uniform relative spacing with <strong>zero subnormals</strong>: <code>~x</code> is exact reciprocal (<code>1/x</code>), integer add/sub is multiply/divide (zero floats, zero lookup tables), and on the rebase line <code>~β</code> inverts the log base (<span style="white-space:nowrap"><code>α ↔ 1/α</code></span>).`
  },
  {
    title: "Phase Circle &amp; Log-Polar",
    refs: `<a href="#sbp/explainer-04-polar-rebase-cylinders">E04</a> · <a href="#engine/modules/N03_PhaseCircleLine">N03</a> · <a href="#engine/modules/P00J_PolarMirrorCylinder">P00J</a>`,
    desc: `Wrapped angular integers place complex conjugation (<code>cos, −sin</code>) directly on <code>~θ</code>. Packing <code>(ρ, θ)</code> into one word turns full-word <code>~w</code> into exact complex reciprocal (<code>1/z</code>) and generates an 8-element Boolean symmetry group from bit-flips alone.`
  },
  {
    title: "1D Complex &amp; Gray Spiral",
    refs: `<a href="#sbp/explainer-02-complex-numberline">E02</a> · <a href="#engine/modules/N07_ComplexLine">N07</a> · <a href="#engine/modules/N04_GrayLine">N04</a> · <a href="#engine/modules/N26_ComplexPrimitiveLine">N26</a>`,
    desc: `Flattening <code>(ρ, θ)</code> orders $\\mathbb{C} \\setminus \\{0\\}$ onto a <strong>single 1D integer spiral</strong> where full-word <code>~w</code> delivers exact zero-ULP <code>1/z</code>, and under reflected Gray encoding every <code>+1</code> spiral step flips strictly <strong>one bit</strong> even across the $|z| = 1$ mirror boundary.`
  },
  {
    title: "Irrational &amp; Kuttaka CF Lines",
    refs: `<a href="#sbp/explainer-08-log-logpolar-complex-irrational">E08</a> · <a href="#engine/modules/N13_SignedCFLine">N13–N13f</a> · <a href="#engine/modules/N18_LiouvilleLine">N18</a>`,
    desc: `Signed integer remainders and unimodular transfer matrices give exact $\\mathrm{SL}_2(\\mathbb{Z})/\\mathrm{GL}_d(\\mathbb{Z})$ steps, effective Liouville root-gap bounds, and algebraic irrational axes ($\\sqrt{2}$, cubic plastic ratio, and degree-$d$ roots of $x^d - x - 1 = 0$) natively on integers.`
  },
  {
    title: "Continuous, Curve &amp; Elliptic Lines",
    refs: `<a href="#sbp/explainer-03-continuous-complex-lines">E03</a> · <a href="#engine/modules/N05_ContinuousLine">N05</a> · <a href="#engine/modules/N27_RebaseIntegralLine">N27–N30</a>`,
    desc: `Lifting the mirrored line to the continuum yields global $(0, 1) \\leftrightarrow \\mathbb{R}$ homeomorphisms, rebase-invariant integrals, hyperbolic/Padé lines, rational $S^1$ and Pythagorean curves with genus trichotomy, and Weierstrass elliptic curves whose $j$-invariant survives weight-$(2,3)$ rebasing.`
  },
  {
    title: "Prime, Modular, Spectral &amp; Geometric",
    refs: `<a href="#sbp/explainer-05-master-prime-cylinders">E05</a> · <a href="#sbp/explainer-06-arithmetic-tensor-cylinders">E06</a> · <a href="#engine/modules/N09_RadialDecayLine">N09–N25</a> · <a href="#engine/modules/N31_ShtukaLine">N31–N33</a>`,
    desc: `Prime sieves, radial decay &amp; phase oscillation, Gaussian kernels, Legendre characters, radical collapse, lattice covolumes, modular residues &amp; 1-cocycles, upper half-plane cusps, Walsh–Hadamard transforms, backward-Grönwall rays, shtukas, and flat conformal tensor geometry—all composable 1D lines stacking into cylinders and half-space polyhedra.`
  }
];

function benchPicture(baseName, alt) {
  return `<picture>` +
    `<source srcset="sdk/docs/plots/${baseName}_dark.svg" media="(prefers-color-scheme: dark)">` +
    `<img src="sdk/docs/plots/${baseName}.svg" alt="${alt}" loading="lazy">` +
    `</picture>`;
}

function svgHomeBenchSummary() {
  return `<div class="summary-chart">` +
    `<svg viewBox="0 0 760 172" role="img" aria-label="Plain-English summary of four headline SBP results compared to standard computer math">` +
    `<text x="16" y="22" font-size="12" font-weight="700" fill="var(--ink)">At a Glance — How SBP Compares to Standard Computer Numbers</text>` +
    // Row 1: 8-bit exactness (no rounding error)
    `<text x="16" y="54" font-size="11.5" font-weight="600" fill="var(--ink)">Small (8-bit) math, no rounding errors</text>` +
    `<rect x="275" y="42" width="380" height="16" rx="4" fill="var(--page)" stroke="var(--line)"/>` +
    `<rect x="275" y="42" width="380" height="16" rx="4" fill="var(--accent)"/>` +
    `<text x="665" y="54" font-size="11" font-weight="700" fill="var(--accent)">100% (0% lost)</text>` +
    // Row 2: Walks that stay finite (no crash/overflow)
    `<text x="16" y="88" font-size="11.5" font-weight="600" fill="var(--ink)">1,000 long step-by-step tests</text>` +
    `<rect x="275" y="74" width="380" height="11" rx="3" fill="var(--accent)"/>` +
    `<text x="665" y="83" font-size="10.5" font-weight="700" fill="var(--accent)">1,000 / 1,000</text>` +
    `<rect x="275" y="88" width="24" height="9" rx="3" fill="var(--warn-ink, #92400e)"/>` +
    `<text x="307" y="96" font-size="10" fill="var(--ink2)">64 / 1,000 (standard 16-bit decimal)</text>` +
    // Row 3: 32-bit speed vs complex divide (log-like visual bar)
    `<text x="16" y="124" font-size="11.5" font-weight="600" fill="var(--ink)">Wave / angle divide (many at once)</text>` +
    `<rect x="275" y="112" width="380" height="16" rx="4" fill="var(--accent)"/>` +
    `<text x="665" y="124" font-size="11" font-weight="700" fill="var(--accent)">91.7× faster</text>` +
    // Row 4: 8-bit add vs standard float add
    `<text x="16" y="156" font-size="11.5" font-weight="600" fill="var(--ink)">Small (8-bit) add vs standard decimal add</text>` +
    `<rect x="275" y="144" width="205" height="14" rx="4" fill="var(--accent)"/>` +
    `<rect x="275" y="160" width="193" height="6" rx="2" fill="var(--warn-ink, #92400e)"/>` +
    `<text x="488" y="155" font-size="10.5" font-weight="700" fill="var(--accent)">1.06× faster</text>` +
    `<text x="476" y="166" font-size="9.5" fill="var(--ink2)">standard decimal</text>` +
    `</svg>` +
    `<p class="sc-cap"><strong>What these four bars show:</strong></p>` +
    `<ul class="sc-cap" style="margin:6px 0 0;padding-left:18px;display:grid;gap:3px">` +
    `<li><strong>Accuracy:</strong> Small (8-bit) SBP avoids hidden rounding errors by stepping up to a bigger scale when needed.</li>` +
    `<li><strong>Stability:</strong> All 1,000 long step-by-step tests finish cleanly (standard 16-bit decimals fail 936 of 1,000).</li>` +
    `<li><strong>Wave math speed:</strong> Spinning wave division runs up to 91.7× faster using plain subtraction.</li>` +
    `<li><strong>Everyday speed:</strong> Even plain addition slightly beats built-in computer decimals (1.06×).</li>` +
    `</ul>` +
    `</div>`;
}

function storyLead(text) {
  return `<p style="font-size:14.5px;line-height:1.5;color:var(--ink2);font-style:italic;border-left:3px solid var(--accent-bd);padding:4px 0 4px 12px;margin:22px 0 10px;max-width:72ch">${text}</p>`;
}

function nextChapterBox(title, desc, buttonsHtml) {
  return `<section style="display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:14px;padding:16px 20px;margin:26px 0 18px;border:1px solid var(--accent-bd);border-radius:12px;background:var(--accent-bg)">` +
    `<div style="min-width:220px;flex:1">` +
    `<div style="font-size:11.5px;font-weight:700;text-transform:uppercase;letter-spacing:.06em;color:var(--accent);margin-bottom:3px">Next Chapter</div>` +
    `<div style="font-size:15.5px;font-weight:700;color:var(--ink)">${title}</div>` +
    `<div style="font-size:13.5px;line-height:1.45;color:var(--ink2);margin-top:2px">${desc}</div>` +
    `</div>` +
    `<div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center">${buttonsHtml}</div>` +
    `</section>`;
}

function renderHomeBenchmarks() {
  return storyLead(`A simpler idea only matters if it holds up under real testing — here is how SBP compares to standard computer numbers.`) +
    `<h2 id="home-benchmarks">How Does It Perform?</h2>` +
    svgHomeBenchSummary() +
    `<details class="tech-drawer"><summary>Show full benchmark table &amp; technical details</summary>` +
    `<p>Measured inside <code>stillwater/universal:latest</code> (GCC 13.3.0, C++20, <code>-O3 -march=native</code>) using the exact Coq <code>P00F.vadd</code> mirror-offset adder, inline C11 fast paths, and pure-integer AVX2 kernels in <code>sdk/c/sbp_simd.h</code> (zero floating-point instructions inside SBP).</p>` +
    `<div class="bench-table-wrap"><table class="sbp-bench-table">` +
    `<thead><tr><th>Benchmark</th><th>SBP</th><th>Baselines</th><th>Key Result</th></tr></thead>` +
    `<tbody>` +
    `<tr><td><strong>Wide <code>[10⁻²⁰, 10²⁰]</code> max rel err</strong></td><td><code>4.131e-08</code> (base 2)<br><code>5.957e-08</code> (base e)</td><td><code>float</code> <code>5.748e-08</code> · <code>lns</code> <code>4.131e-08</code><br><code>takum</code> <code>1.192e-07</code> · <code>posit</code> <code>2.154e-04</code></td><td>Flat 24-bit plateau; no taper or subnormal cliff</td></tr>` +
    `<tr><td><strong>8-bit exhaustive closure</strong> (<code>65,536</code> pairs)</td><td><code>73.4–73.6%</code> exact · <code>24.0–24.2%</code> rebased</td><td><code>posit</code> 71.5–86.7% rounded<br><code>lns</code> 24.6% ovf/udf (mul) · 91.6% rnd (add)</td><td><strong>0% rounding on exact-closure ops</strong> &amp; 0% underflow (within finite <code>beta</code>)</td></tr>` +
    `<tr><td><strong>32-bit AVX2 SIMD</strong> (<code>N = 4096</code>)</td><td><code>polar_div</code> <strong>11.52</strong> · <code>polar_mul</code> <strong>11.83</strong><br><code>vadd_n</code> <strong>3.56</strong> · <code>unit_mul_n</code> <strong>3.05</strong> Gops/s</td><td><code>std::complex</code> div 0.13 / mul 1.34<br><code>lns</code> add 0.01 · <code>posit</code> mul 0.03 Gops/s</td><td><strong>91.7×</strong> polar div · <strong>356×</strong> vs <code>lns</code> add</td></tr>` +
    `<tr><td><strong>Repeated squaring <code>4¹²⁸ = 10⁷⁷·⁰⁶</code></strong></td><td>Exact (<code>sf=2</code>, 1 rebase)</td><td><code>float</code> INF/NaN · <code>posit</code> sat <code>10³⁶·¹²</code><br><code>lns</code> sat <code>10³⁸·⁵³</code> · <code>takum</code> sat <code>10⁵⁵·³⁷</code></td><td>Stays finite &amp; exact across overflow</td></tr>` +
    `<tr><td><strong>Fractal MC walks</strong> (JS U32, 0 BigInt)</td><td><code>1000/1000</code> finite (1D 128-step &amp; 2D 96-step)</td><td>FP16: <code>459/1000</code> (1D), <code>64/1000</code> (2D)<br>BF16: <code>471/1000</code> (2D deep <code>step=2¹⁴</code>)</td><td>0 NaNs · <code>0.00°</code> phase error on 8-bit polar</td></tr>` +
    `</tbody></table></div>` +
    `<figure class="sbp-bench-fig">${benchPicture("precision_profile_32bit", "32-bit precision and rebase dynamic range profile")}<figcaption><strong>32-bit Precision &amp; Rebase Dynamic Range Profile.</strong> Across <code>[10⁻¹²⁰, 10¹²⁰]</code> (240 decades, 128 samples/bin), every fixed-frame 32-bit format overflows or collapses by <code>10±55</code> while SBP32 base <code>plastic</code> holds 25.8 bits at <code>k=1</code> and &gt;22.8 bits past <code>10±120</code> (base <code>e</code>: &gt;22.4 bits).</figcaption></figure>` +
    `<figure class="sbp-bench-fig">${benchPicture("throughput_32bit", "32-bit scalar and polar throughput comparison matching site theme")}<figcaption><strong>32-bit Scalar &amp; Polar Throughput (log scale, Mops/s).</strong> Inline C11 fast paths and <code>P00F.vadd</code> outperform <code>posit&lt;32,2&gt;</code>, <code>cfloat&lt;32,8&gt;</code>, <code>takum_log&lt;32,3&gt;</code>, and <code>std::complex&lt;float&gt;</code> divide.</figcaption></figure>` +
    `<details class="st-note"><summary>Show 6 more benchmark charts (16-bit, 64-bit vs f128, Mathlib &amp; Complex Triads, Lorenz-96, 8-bit Closure)</summary>` +
    `<figure class="sbp-bench-fig">${benchPicture("precision_profile_16bit", "16-bit precision and rebase dynamic range profile")}<figcaption><strong>16-bit Precision &amp; Rebase Dynamic Range Profile.</strong> SBP16 base <code>plastic</code> hits 13.8 bits at <code>k=1</code>; auto-rebasing keeps SBP16 above 9.7 bits past <code>10±16</code> with zero subnormal cliff.</figcaption></figure>` +
    `<figure class="sbp-bench-fig">${benchPicture("precision_profile_64bit", "64-bit precision and rebase dynamic range profile versus IEEE f128")}<figcaption><strong>64-bit Precision &amp; Rebase Dynamic Range Profile (vs. IEEE f128).</strong> Half-width SBP64 holds 50.8 bits at <code>k=1</code> (base <code>plastic</code>), covers <code>f128</code>'s range with base <code>2</code>, and reaches <code>10±7115</code> at <code>k=1</code> (base <code>e</code>).</figcaption></figure>` +
    `<figure class="sbp-bench-fig">${benchPicture("triad_width_32", "32-bit mathlib triad: sqrt, exp, and log")}<figcaption><strong>32-bit Mathlib Triad (<code>sqrt</code>, <code>exp</code>, <code>log</code>, strict <code>k=1</code>).</strong> See <a href="sdk.html#mathlib-triads">all four widths in SDK report</a>.</figcaption></figure>` +
    `<figure class="sbp-bench-fig">${benchPicture("triad_complex_ops", "Complex Ops Triad: SBP Polar and L_C offset math versus iterative CORDIC and Cartesian complex")}<figcaption><strong>Complex Ops Triad (Pure SDK Offset Math, Zero Precomputed Tables).</strong> See <a href="sdk.html#mathlib-triads">full complex triad in SDK report</a>.</figcaption></figure>` +
    `<figure class="sbp-bench-fig">${benchPicture("l96_forced_no_relaxers", "Forced chaotic Lorenz-96 (N=4, F=9..32, no relaxers) with SBP (rho, theta)")}<figcaption><strong>Forced Chaotic Lorenz-96 (<code>N = 4</code>, <code>F = 9..32</code>, No Relaxers).</strong> Zero-conversion SBP <code>(rho, theta)</code> RK4 survives <code>6/6</code> forcing regimes finite (see <a href="sdk.html#universal-report">SDK benchmark report</a>).</figcaption></figure>` +
    `<figure class="sbp-bench-fig">${benchPicture("closure_maps_8bit", "8-bit exhaustive arithmetic closure maps matching site theme")}<figcaption><strong>8-bit Arithmetic Closure Maps (256 × 256 pairs).</strong> Both <code>unit_mul</code> and <code>P00F.vadd</code> keep 0% rounding on exact-closure operations and 0% underflow within finite <code>beta</code>; out-of-range carries auto-rebase (arbitrary real inputs quantize to the chosen grid).</figcaption></figure>` +
    `</details>` +
    `<p class="bench-links"><a class="paper-pill" href="sdk.html#universal-report">Full SDK benchmark tables &amp; live browser suites →</a> <a class="paper-pill" href="#pubs/a-sign-is-a-wasted-bit">Monograph: A Sign Is a Wasted Bit →</a></p>` +
    `</details>`;
}

/** Landing page: SBP = universal arithmetic, geometric & algebraic core + arbitrary-bitwidth number line. */
export function renderHome() {
  const nDecls = new Set(ALL_CARDS.flatMap((c) => c.decls.map((d) => d.coq))).size;
  const kpi = (v, l, sub) => `<div class="stat"><b>${v}</b><span>${l}</span><small>${sub}</small></div>`;
  const stat = (n, l) => `<div class="stat"><b>${n}</b><span>${l}</span></div>`;
  const entry = (href, t, d) => `<a class="entry" href="${href}"><h3>${t}</h3><p>${d}</p></a>`;
  const nlRows = NL_FAMILIES.map((f) =>
    `<div class="nl-item">` +
    `<div class="nl-head"><strong>${f.title}</strong><span class="nl-mods">${f.refs}</span></div>` +
    `<p class="nl-desc">${f.desc}</p>` +
    `</div>`
  ).join("");
  const host = $("#v-home");
  host.innerHTML = `<article class="doc">` +
    `<div class="kicker">Universal Arithmetic, Geometric &amp; Algebraic Core · Arbitrary-Bitwidth Number Line · Rocq 9.1.1</div>` +
    `<h1>One Universal Core. Seamless Log, Complex &amp; Polar Math.</h1>` +
    `<p class="lead">Most computing stacks bolt together separate engines for arithmetic, geometry, and algebra—wasting silicon, memory, and precision. <strong>SBP (Sign By Position)</strong> combines a single <strong>universal arithmetic, geometric, and algebraic core</strong> with an <strong>arbitrary-bitwidth number line</strong> (parameterized by width <code>W</code> in Rocq; concrete <code>SBP4/8/16/32/64</code> &amp; <code>Polar4/8/16</code> in SDK/WASM) that shifts seamlessly between <strong>log, complex, and polar</strong> modes. Because the math is formally written and extracted in <strong>Rocq 9.1.1</strong>, one core powers everything below—from RISC-V RTL (<strong><code>0 DSP / 0 BRAM</code></strong> in <a href="riscv/sbp_rtl/sbp_mirror_adder_lowered.v"><code>sbp_mirror_adder_lowered.v</code></a>) and <strong>bit-exact Falcon-512</strong> to robotics, physics, and edge AI (see <a href="engine/P00F_TwoReadings.v"><code>P00F_TwoReadings.v</code></a>).</p>` +
    `<div class="paper-acts">` +
    `<a class="pdf-go" href="sbp-finances.html">Explore Silicon &amp; IP Economics →</a>` +
    `<a class="paper-pill" href="sdk.html">SDK Quickstart</a>` +
    `<a class="paper-pill" href="try.html">Just Curious? Try It Live (6 × 4)</a>` +
    `</div>` +
    `<div class="stats bench-kpis">` +
    kpi("Log · Complex · Polar", "One number line", "Arbitrary width W in Rocq; 4–64 bit SDK") +
    kpi("4 → 1", "Core engines unified", "0 DSP / 0 BRAM in lowered mirror adder") +
    kpi("7 languages", "Extracted SDK parity", "C, C++, Rust, Go, Java, JS, WebGPU + 12 KB WASM") +
    kpi(`${DATA.modules.length} modules`, "Math → extracted code", "Rocq 9.1.1 in engine/ (0 Admitted in engine/)") +
    `</div>` +
    storyLead(`Every domain below runs on the same universal core — pick the door that matches what you want to explore.`) +
    `<h2>One Core, Many Domains</h2>` +
    `<div class="tour-grid">` +
    entry("sbp-finances.html", "Core IP &amp; Silicon Buyers", "RISC-V integration tiers, systolic array, lowered mirror adder, and published third-party IP cost comparison.") +
    entry("sdk.html", "Engineers &amp; Developers", "7-language bit-exact SDK, C/Rust/JS quickstart, integer AI kernels, and zero-FPU robotics/MCU headers.") +
    entry("try.html", "Interactive Labs (Play)", "Test two numbers live, collapse a baby star, trigger a SHA-256 avalanche, or inspect Falcon-512 clock math.") +
    entry("#engine", "Math → Verified Extraction", `${DATA.modules.length} Rocq 9.1.1 modules in <code>engine/</code> — from <code>P00F_TwoReadings.v</code> and Falcon-512 extraction to scoped GRH/Langlands work.`) +
    `</div>` +
    storyLead(`The whole idea fits in one picture: put every value on a single balanced line and let position do the work.`) +
    `<figure class="sbp-hero-fig">${svgSbpLine()}` +
    `<figcaption><strong>Figure 1.</strong> The symmetric mirror word line behind the universal rebase-aware adder. Flipping every bit swaps negative and positive partners (and −∞ ↔ +∞), leaving 0 and undefined values fixed; the same spacing supports both linear offset addition and geometric multiplication.</figcaption>` +
    `</figure>` +
    renderHomeBenchmarks() +
    `<details class="tech-drawer"><summary>Show measured 1-thread CPU ML benchmarks (vs. llama.cpp &amp; PyTorch)</summary>` +
    `<p class="sub">Single-threaded CPU (<code>cc -O2 -march=native</code>) vs. <code>llama.cpp / ggml 0.9.7</code> (<code>libggml-cpu.so</code>) and <code>PyTorch 2.9.1+cu128</code>. Host CPU model / warmup reps: <em>pending unified script log</em>. Canonical timings match <code>#llm</code> below.</p>` +
    `<div class="tbl-wrap"><table><thead><tr><th>Op (1-thread CPU)</th><th>SBP (<code>sdk/ml/</code> AVX2)</th><th><code>llama.cpp / ggml 0.9.7</code></th><th><code>PyTorch 2.9.1</code></th></tr></thead><tbody>` +
    `<tr><td><strong>RoPE 4,096</strong></td><td><strong><code>Polar8</code> 0.07 µs · <code>Polar16</code> 0.14 µs</strong> (0 drift)</td><td>—</td><td><code>f32</code> 10.69 µs</td></tr>` +
    `<tr><td><strong>RMSNorm-scale 4,096*</strong></td><td><strong><code>SBP16</code> 0.43 µs</strong> (scale step only*)</td><td><code>F32</code> 3.53 µs (full norm)</td><td><code>f32</code> 12.59 µs (full norm)</td></tr>` +
    `<tr><td><strong>SiLU 4,096</strong></td><td><strong><code>SBP16</code> 0.92 µs</strong></td><td><code>F32</code> 1.46 µs</td><td><code>f32</code> 4.44 µs</td></tr>` +
    `<tr><td><strong>SwiGLU 4,096</strong></td><td><strong><code>SBP16</code> 1.23 µs</strong></td><td>—</td><td><code>f32</code> 6.36 µs</td></tr>` +
    `<tr><td><strong>Softmax 4,096</strong></td><td><strong><code>SBP16</code> 1.64 µs</strong></td><td><code>F32</code> 4.17 µs</td><td><code>f32</code> 4.36 µs</td></tr>` +
    `<tr><td><strong>GEMV 128×512</strong></td><td><code>SBP4</code> <strong>2.80 µs</strong> · <code>SBP8</code> 3.10 µs · <code>SBP16</code> 5.37 µs</td><td><code>Q8_0</code> 2.87 µs · <code>F16</code> 3.00 µs · <code>Q4_0</code> 3.60 µs · <code>BF16</code> 4.93 µs</td><td><code>f32</code> 5.43 µs · <code>f16</code> 9.99 µs · <code>bf16</code> 11.73 µs</td></tr>` +
    `<tr><td><strong>GEMM 128×512×128</strong></td><td><code>SBP4</code> <strong>236.07 µs</strong> · <code>SBP8</code> 251.30 µs · <code>SBP16</code> 428.42 µs</td><td><code>Q8_0</code> 196.39 µs · <code>Q4_0</code> 242.14 µs · <code>BF16</code> 268.22 µs</td><td><code>f32</code> 177.59 µs · <code>bf16</code> 4,930.65 µs · <code>f16</code> 5,113.48 µs</td></tr>` +
    `<tr><td><strong>4-bit <code>SBP4</code> / <code>Q4_0</code></strong></td><td>4.50 bpe (18 B/32) · 5.7 GOPS WASM SIMD128</td><td>4.50 bpe (18 B/32, FP16 scale)</td><td>—</td></tr>` +
    `</tbody></table></div>` +
    `<p class="legend" style="margin-top:8px"><strong>*Benchmark notes:</strong> <code>RMSNorm-scale</code> times the scale step only and is not directly comparable to full <code>RMSNorm</code>. On large dense GEMM, tuned <code>ggml Q8_0</code> (<code>1.28×</code>) and <code>PyTorch f32</code> (<code>1.42×</code>) lead our unoptimized loop; SBP targets multiplier-free silicon and zero-drift fused ops. <strong>Related work:</strong> SBP relates to Logarithmic Number Systems (LNS), Mitchell's log approximation, Posits/Unums, Takum, offset binary, and CORDIC polar arithmetic — unifying them under a single Rocq-verified mirror duality (<code>P00F_TwoReadings.v</code>).</p>` +
    `</details>` +
    `<section id="licensing" class="split-band" aria-label="Commercial licensing and research">` +
    `<div class="split-card primary">` +
    `<div class="kicker">Commercial Evaluation &amp; IP Licensing</div>` +
    `<h2>Evaluate SBP for Silicon, Embedded, or PQC</h2>` +
    `<p><code>LICENSE.md</code> alone does not authorize commercial evaluation or grant patent rights — email <a href="mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry"><strong>info@threetwoimc.com</strong></a> for a separate signed <strong>30-day software</strong> or <strong>90-day RTL evaluation agreement</strong> (mutual NDA available).</p>` +
    `<ul>` +
    `<li><strong>Patent status:</strong> Patent pending.</li>` +
    `<li><strong>Pricing model:</strong> Discussed via email + NDA.</li>` +
    `<li><strong>Compliance &amp; SLA:</strong> Support tiers, compliance certs (SOC 2 / ISO 26262 / FIPS 140-3), and commercial terms are scoped per agreement (currently pre-certification).</li>` +
    `<li><strong>6–12 mo roadmap:</strong> Ibex RV32I/M ABI integration · ASIC PDK PPA (<code>µm²</code>, <code>Fmax</code>, <code>CPI</code>, <code>pJ/op</code>) · Falcon-512 HIL · third-party audit.</li>` +
    `</ul>` +
    `<div class="nc-acts"><a class="pdf-go" href="mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry">Request Evaluation License →</a><a class="paper-pill" href="sbp-finances.html">IP Economics</a></div>` +
    `</div>` +
    `<div class="split-card">` +
    `<div class="kicker">Math → Verified Extraction (Research)</div>` +
    `<h2>Create the Math, Extract the Equation</h2>` +
    `<p><code>engine/</code> holds <strong>${DATA.modules.length} Rocq 9.1.1 modules</strong> (zero <code>Admitted</code> / zero custom axioms <em>in <code>engine/</code></em>; separate from unfinished drafts in <code>tmp/</code>). The pipeline proves theorems in <code>P00F_TwoReadings.v</code>, extracts verified Falcon-512 and arithmetic kernels, and honestly tracks conditional RH/ERH/GRH work.</p>` +
    `<p class="legend"><strong>Why is <code>grh</code> in the URL?</strong> This repo began as <code>grh-lean-map</code> (originally planned in Lean, built in Coq / Rocq 9.1.1). The universal integer core built for those proofs outgrew into SBP; GRH/Langlands stays clearly scoped under Research.</p>` +
    `<div class="nc-acts"><a class="paper-pill" href="#engine">Open Proof Map</a><a class="paper-pill" href="mailto:info@threetwoimc.com?subject=SBP%20Research%20%2F%20Academic%20Inquiry">Research Contact</a></div>` +
    `</div>` +
    `</section>` +
    nextChapterBox(
      `How It Works`,
      `See step by step how one balanced integer line replaces four separate math engines — with zero wasted bits.`,
      `<a class="pdf-go" href="#sbp">Next: How It Works →</a>`
    ) +
    `<details class="tech-drawer"><summary>Show technical details: 3 visual primitives &amp; all 7 number-line families</summary>` +
    `<div class="sbp-fig-grid" style="margin-top:12px">` +
    `<figure class="sbp-mini-fig">${svgLogRebase()}<figcaption><strong>Log &amp; rebase.</strong> Multiplicative spacing removes subnormals; <code>~r</code> inverts magnitude and <code>~β</code> inverts the log base.</figcaption></figure>` +
    `<figure class="sbp-mini-fig">${svgComplexSpiral()}<figcaption><strong>Complex spiral.</strong> One 1D integer covers $\\mathbb{C} \\setminus \\{0\\}$ with exact <code>1/z</code> via <code>~w</code> and 1-bit Gray steps.</figcaption></figure>` +
    `<figure class="sbp-mini-fig">${svgCylinderStack()}<figcaption><strong>Composition.</strong> Mirrored 1D lines stack into cylinders and half-space polyhedra with shared symmetries.</figcaption></figure>` +
    `</div>` +
    `<div class="nl-list">${nlRows}</div>` +
    `</details>` +
    `<details class="tech-drawer"><summary>Show project counts &amp; all 7 application areas</summary>` +
    `<div class="entries" style="margin-top:12px">` +
    entry("#llm", "AI &amp; Models", "Full <code>sdk/ml/</code> library across <code>SBP4</code>/<code>SBP8</code>/<code>SBP16</code>/<code>Polar4</code>/<code>Polar8</code>/<code>Polar16</code>, finite 8-bit training (<code>[2, 253]</code>), and 6-language ports.") +
    entry("#arduino", "Robotics &amp; Embedded", "Zero-FPU kinematics, quadcopter mixer, piezo actuator, PLL clock sync, and BLDC FOC motor labs.") +
    entry("#sim-domains", "Science &amp; Physics Labs", "11 interactive physics, chemistry, biology, fluid, and gravity labs compiled to freestanding <code>wasm32</code>.") +
    entry("#crypto", "Cryptography", "Zero-float SHA-256 64-round avalanche vs. linear heat PDE and Falcon-512 post-quantum signature verification.") +
    `</div>` +
    `<div class="stats" style="margin-top:10px">` +
    stat(DATA.modules.length, "Coq modules (_CoqProject)") + stat(nDecls, "declarations cited") +
    stat(EXPLAINERS.length, "SBP explainers") + stat(CARDS.length, "statement cards") +
    stat(PAPER_CATALOG.length, "monographs and papers") +
    `</div>` +
    `<p class="legend"><a href="sdk.html">SDK &amp; Quickstart</a> · <a href="try.html">Try It</a> · <a href="sbp-systolic.html">Systolic Array</a> · <a href="sbp-finances.html">IP Economics</a> · <a href="#sbp">How It Works</a> · <a href="engine/README.md">Engine README</a></p>` +
    `</details>` +
    `</article>`;
  const benchBtn = host.querySelector('a[href="#home-benchmarks"]');
  if (benchBtn) benchBtn.addEventListener("click", (e) => {
    e.preventDefault();
    document.getElementById("home-benchmarks")?.scrollIntoView({ behavior: "smooth" });
  });
  math(host);
}

const EXPLAINER_GUIDES = {
  "explainer-01-sbp-word": {
    label: "1. Symmetric Number Line",
    title: "One Symmetric Number Line",
    hook: "A single sequence of whole numbers centered around a balance point replaces separate sign flags.",
    svg: svgRulerMirror,
    steps: [
      ["What it is", "Every value occupies a fixed slot in one ordered sequence. The lower half holds negative values and the upper half holds positive values, balanced around a single midpoint."],
      ["Concrete example", "In a 0–10 sequence centered at 5, slot 3 (−2) and slot 7 (+2) are exact opposites. Inverting the slot switches the sign without storing a minus flag."],
      ["Why it matters", "Hardware stops spending a dedicated bit on every value and eliminates negative-zero edge cases."]
    ]
  },
  "explainer-02-complex-numberline": {
    label: "2. Complex Spiral",
    title: "One Sequence Covers the 2D Plane",
    hook: "Coiling distance and angle into one ordered spiral encodes every point on a flat plane as a single whole number.",
    svg: svgComplexSpiral,
    steps: [
      ["What it is", "Standard math tracks two separate coordinates (horizontal and vertical). SBP packs magnitude and phase into one continuous sequence."],
      ["Concrete example", "Each whole-number increment along the spiral advances both angle and scale smoothly in lockstep."],
      ["Why it matters", "A single bit-flip maps any point directly to its exact reciprocal (1 ÷ z) in one uniform operation."]
    ]
  },
  "explainer-03-continuous-complex-lines": {
    label: "3. Continuous Scaling",
    title: "Smooth Mapping Across Infinite Range",
    hook: "A bounded interval smoothly covers the entire real line without gaps, corners, or overflow breaks.",
    svg: svgRulerMirror,
    steps: [
      ["What it is", "The same symmetric pairing that works for discrete whole numbers extends continuously to real-valued waves and curves."],
      ["Concrete example", "Inside the interval from 0 to 1, approaching either boundary stretches smoothly to represent arbitrarily large positive or negative magnitudes."],
      ["Why it matters", "Eliminates sudden boundary artifacts when analyzing continuous signals, physics, and transforms."]
    ]
  },
  "explainer-04-polar-rebase-cylinders": {
    label: "4. Polar Coordinates",
    title: "Rotation & Scaling in One Operation",
    hook: "Pairing a wrap-around angle dial with an equal-ratio distance scale makes spinning and scaling simple.",
    svg: svgPolarClock,
    steps: [
      ["What it is", "Robotics, audio, radar, and power systems constantly rotate and scale arrows (like compass directions). Combining angle addition with scale addition handles both on one whole-number path."],
      ["Concrete example", "To double reach and rotate a quarter-turn, add one distance step and 90° of angle — wrapping smoothly past 360°."],
      ["Why it matters", "Removes bulky angle cheat-sheet tables, messy wrap-around rules, and overflow failures."]
    ]
  },
  "explainer-05-master-prime-cylinders": {
    label: "5. Prime Decomposition",
    title: "Structured Factor Tracking",
    hook: "Every whole number factors uniquely into primes — tracking each exponent on its own independent lane.",
    svg: svgNotebookTrick,
    steps: [
      ["What it is", "Prime factors cannot be broken down further. SBP assigns each prime its own clean, composable track."],
      ["Concrete example", "12 is always 2² × 3¹. Multiplying two factored values simply adds their exponent lanes together."],
      ["Why it matters", "Divisibility, balance, and common-factor checks become transparent and straightforward to verify."]
    ]
  },
  "explainer-06-arithmetic-tensor-cylinders": {
    label: "6. Composable Layers",
    title: "Building Higher Structures From One Rule",
    hook: "The same verified 1D arithmetic composes cleanly into grids, cylinders, and multi-dimensional transforms.",
    svg: svgCylinderStack,
    steps: [
      ["What it is", "Rather than maintaining separate arithmetic engines for every domain, SBP stacks identical 1D lines into higher-dimensional structures."],
      ["Concrete example", "Just as images combine rows and columns of pixels, complex grids and multi-axis transforms assemble from aligned integer lanes."],
      ["Why it matters", "One compact, verified specification scales from constrained edge chips to high-throughput workloads."]
    ]
  },
  "explainer-07-polyhedra-universal-solver": {
    label: "7. Safe-Zone Shapes",
    title: "Checking Rules With Simple Shapes",
    hook: "Turn every limit into a flat wall — any point inside the shape follows all rules at the same time.",
    svg: svgCoreHero,
    steps: [
      ["What it is", "Checking many limits at once can get messy. Each rule simply draws one flat wall separating allowed points from disallowed ones."],
      ["Concrete example", "Three walls enclose a triangle; six enclose a box. Any point inside obeys all six rules at once."],
      ["Why it matters", "Turns fragile multi-branch checklists into one clear \"is it inside the box?\" check."]
    ]
  },
  "explainer-08-log-logpolar-complex-irrational": {
    label: "8. Equal-Ratio Scales",
    title: "Multiplying Steps (Including √2)",
    hook: "On an equal-ratio scale, multiplying becomes whole-number addition — keeping the same % accuracy from tiny to gigantic numbers.",
    svg: svgDoublingRuler,
    steps: [
      ["What it is", "When neighboring slots grow by the same multiplier (1, 2, 4, 8, 16…), stepping forward multiplies and stepping backward divides — even for step sizes like √2."],
      ["Concrete example", "4 sits 2 steps above 1 and 8 sits 3 steps above 1. Adding 2 + 3 gives step 5, which maps directly to 32 (4 × 8)."],
      ["Why it matters", "Large and tiny values keep the exact same % accuracy, with no accuracy collapse near zero."]
    ]
  }
};

/** SBP sidebar entries: overview first, then numbered guides. */
export function sbpEntries() {
  return [{ id: P00_ID, num: "Start", label: "The Big Picture" },
    ...EXPLAINERS.map((c, idx) => {
      const g = EXPLAINER_GUIDES[c.slug];
      return { id: c.slug, num: String(idx + 1).padStart(2, "0"), label: g ? g.label.replace(/^\d+\.\s*/, "") : c.title.split(":")[0] };
    })];
}

function svgCoreHero() {
  return `<svg viewBox="0 0 360 150" role="img" aria-label="SBP symmetric whole-number center diagram">` +
    `<rect x="18" y="54" width="142" height="36" rx="6" fill="var(--warn-bg)" stroke="var(--warn-bd)" stroke-width="1.3"/>` +
    `<rect x="200" y="54" width="142" height="36" rx="6" fill="var(--accent-bg)" stroke="var(--accent-bd)" stroke-width="1.3"/>` +
    `<line x1="180" y1="30" x2="180" y2="114" stroke="var(--ink)" stroke-width="2" stroke-dasharray="4 3"/>` +
    `<path d="M 92 54 Q 180 10 268 54" fill="none" stroke="var(--accent)" stroke-width="1.6" stroke-dasharray="4 3"/>` +
    `<text x="180" y="22" text-anchor="middle" font-size="11" font-weight="700" fill="var(--accent)">bit-flip pairs every opposite</text>` +
    `<text x="89" y="76" text-anchor="middle" font-size="12" font-weight="600" fill="var(--warn-ink)">negative codes</text>` +
    `<text x="271" y="76" text-anchor="middle" font-size="12" font-weight="600" fill="var(--accent)">positive codes</text>` +
    `<text x="180" y="128" text-anchor="middle" font-size="11" font-weight="600" fill="var(--ink2)">center balance · no sign flag · no −0</text>` +
    `</svg>`;
}

function svgRulerMirror() {
  const nums = [0,1,2,3,4,5,6,7,8,9,10];
  const xOf = (n) => 30 + n * 64;
  return `<svg viewBox="0 0 700 132" role="img" aria-label="A simple 0 to 10 number line with a center balance point at 5 showing opposite pairs">` +
    `<line x1="30" y1="68" x2="670" y2="68" stroke="var(--ink2)" stroke-width="2.5"/>` +
    `<line x1="${xOf(5)}" y1="26" x2="${xOf(5)}" y2="108" stroke="var(--accent)" stroke-width="2.5" stroke-dasharray="5 4"/>` +
    `<text x="${xOf(5)}" y="18" text-anchor="middle" font-size="11" font-weight="700" fill="var(--accent)">CENTER (midpoint)</text>` +
    `<path d="M ${xOf(3)} 56 Q ${xOf(5)} 22 ${xOf(7)} 56" fill="none" stroke="var(--accent)" stroke-width="1.8" stroke-dasharray="4 3"/>` +
    `<path d="M ${xOf(1)} 56 Q ${xOf(5)} 6 ${xOf(9)} 56" fill="none" stroke="var(--warn-ink, #92400e)" stroke-width="1.6" stroke-dasharray="4 3"/>` +
    nums.map((n) => {
      const xp = xOf(n);
      const fill = n < 5 ? "var(--warn-ink, #92400e)" : (n > 5 ? "var(--accent)" : "var(--ink)");
      const lbl = n < 5 ? `${n - 5}` : (n > 5 ? `+${n - 5}` : "0");
      return `<circle cx="${xp}" cy="68" r="${n===5?6:4.5}" fill="${fill}"/>` +
        `<text x="${xp}" y="90" text-anchor="middle" font-size="12" font-weight="700" fill="var(--ink)">${n}</text>` +
        `<text x="${xp}" y="108" text-anchor="middle" font-size="10.5" fill="${fill}">(${lbl})</text>`;
    }).join("") +
    `<text x="350" y="126" text-anchor="middle" font-size="10.5" fill="var(--ink2)">Top = slot number · Bottom in ( ) = steps left (−) or right (+) from center</text>` +
    `</svg>`;
}

function svgDoublingRuler() {
  const vals = ["1/8", "1/4", "1/2", "1", "2", "4", "8", "16", "32"];
  const steps = [-3, -2, -1, 0, 1, 2, 3, 4, 5];
  const xOf = (i) => 52 + i * 74;
  return `<svg viewBox="0 0 700 132" role="img" aria-label="An equal-ratio scale where stepping by whole counts multiplies values">` +
    `<line x1="52" y1="74" x2="644" y2="74" stroke="var(--ink2)" stroke-width="2.5"/>` +
    `<line x1="${xOf(3)}" y1="28" x2="${xOf(3)}" y2="108" stroke="var(--accent)" stroke-width="2.5" stroke-dasharray="5 4"/>` +
    `<text x="${xOf(3)}" y="20" text-anchor="middle" font-size="11" font-weight="700" fill="var(--accent)">START AT 1</text>` +
    // Show 4 (step +2) + 3 steps = 32 (step +5)
    `<path d="M ${xOf(5)} 62 Q ${xOf(6.5)} 30 ${xOf(8)} 62" fill="none" stroke="var(--accent)" stroke-width="2"/>` +
    `<text x="${xOf(6.5)}" y="39" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--accent)">+3 steps → 4 × 8 = 32!</text>` +
    // Show flip 8 <-> 1/8
    `<path d="M ${xOf(0)} 86 Q ${xOf(3)} 120 ${xOf(6)} 86" fill="none" stroke="var(--warn-ink, #92400e)" stroke-width="1.8" stroke-dasharray="4 3"/>` +
    `<text x="${xOf(3)}" y="118" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--warn-ink, #92400e)">same 3 steps, opposite side: 8 ↔ 1/8</text>` +
    vals.map((v, i) => {
      const xp = xOf(i);
      const fill = i < 3 ? "var(--warn-ink, #92400e)" : (i > 3 ? "var(--accent)" : "var(--ink)");
      return `<circle cx="${xp}" cy="74" r="${i===3?6:4.5}" fill="${fill}"/>` +
        `<text x="${xp}" y="62" text-anchor="middle" font-size="11.5" font-weight="700" fill="var(--ink)">${v}</text>` +
        `<text x="${xp}" y="94" text-anchor="middle" font-size="9.5" fill="${fill}">${steps[i]===0?"0":(steps[i]>0?"+"+steps[i]:steps[i])}</text>`;
    }).join("") +
    `</svg>`;
}

function svgNotebookTrick() {
  return `<svg viewBox="0 0 700 100" role="img" aria-label="Automatic scale shifting when values exceed a single slot so no data is lost">` +
    `<rect x="24" y="18" width="290" height="64" rx="10" fill="var(--page)" stroke="var(--line)" stroke-width="1.5"/>` +
    `<text x="169" y="38" text-anchor="middle" font-size="11.5" font-weight="700" fill="var(--ink)">Scale 1 (slots 0–9)</text>` +
    `<text x="169" y="60" text-anchor="middle" font-size="12" fill="var(--ink2)">0 · 1 · 2 · 3 · 4 · 5 · 6 · 7 · 8 · <tspan font-weight="700" fill="var(--warn-ink, #92400e)">9 (full!)</tspan></text>` +
    `<path d="M 322 50 L 372 50" stroke="var(--accent)" stroke-width="2.5"/>` +
    `<polygon points="376,50 367,44 367,56" fill="var(--accent)"/>` +
    `<text x="348" y="40" text-anchor="middle" font-size="10" font-weight="700" fill="var(--accent)">rescale</text>` +
    `<rect x="386" y="18" width="290" height="64" rx="10" fill="var(--accent-bg)" stroke="var(--accent-bd)" stroke-width="1.5"/>` +
    `<text x="531" y="38" text-anchor="middle" font-size="11.5" font-weight="700" fill="var(--accent)">Scale 2 (slots 10–19)</text>` +
    `<text x="531" y="60" text-anchor="middle" font-size="12" fill="var(--ink)">slot <tspan font-weight="700" fill="var(--accent)">2</tspan> at Scale 2 = <tspan font-weight="700" fill="var(--accent)">12</tspan> (each scale shift adds +10)</text>` +
    `</svg>`;
}

function svgPolarClock() {
  return `<svg viewBox="0 0 700 144" role="img" aria-label="Polar arithmetic pairing a wrap-around angle dial with an equal-ratio distance scale">` +
    // Left angle dial
    `<circle cx="150" cy="72" r="52" fill="var(--page)" stroke="var(--line)" stroke-width="2"/>` +
    `<circle cx="150" cy="72" r="4" fill="var(--ink)"/>` +
    // Ticks 0, 90, 180, 270
    `<text x="150" y="34" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--ink2)">0°</text>` +
    `<text x="190" y="76" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--ink2)">90°</text>` +
    `<text x="150" y="116" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--ink2)">180°</text>` +
    `<text x="110" y="76" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--ink2)">270°</text>` +
    // Start vector
    `<line x1="150" y1="72" x2="173" y2="40" stroke="var(--ink2)" stroke-width="2.5" stroke-dasharray="3 2"/>` +
    // End vector
    `<line x1="150" y1="72" x2="192" y2="90" stroke="var(--accent)" stroke-width="3"/>` +
    `<path d="M 176 46 A 34 34 0 0 1 186 84" fill="none" stroke="var(--accent)" stroke-width="2"/>` +
    `<text x="220" y="68" font-size="11" font-weight="700" fill="var(--accent)">+ turn</text>` +
    // Right simple formula cards
    `<rect x="295" y="24" width="380" height="42" rx="8" fill="var(--accent-bg)" stroke="var(--accent-bd)" stroke-width="1.4"/>` +
    `<text x="315" y="42" font-size="11.5" font-weight="700" fill="var(--accent)">Direction = wrap-around angle (just add steps!)</text>` +
    `<text x="315" y="57" font-size="11" fill="var(--ink)">Start at 90°, turn +90° → 180° (full circle wraps cleanly)</text>` +
    `<rect x="295" y="76" width="380" height="42" rx="8" fill="var(--page)" stroke="var(--line)" stroke-width="1.4"/>` +
    `<text x="315" y="94" font-size="11.5" font-weight="700" fill="var(--ink)">Distance = steps on the equal-ratio scale</text>` +
    `<text x="315" y="109" font-size="11" fill="var(--ink2)">Scale up or down by adding or subtracting whole steps</text>` +
    `</svg>`;
}

function svgRangeVsPrecision() {
  return `<svg viewBox="0 0 880 412" style="display:block;width:100%;max-width:980px;height:auto;margin:0 auto" role="img" aria-label="Dynamic range versus precision showing SBP default curve, shaded shadow of tighter and wider bases, and standard computer floats">` +
    `<defs>` +
    `<clipPath id="rvp-clip"><rect x="92" y="44" width="746" height="294" rx="2"/></clipPath>` +
    `<linearGradient id="rvp-band" x1="0" y1="0" x2="1" y2="1">` +
    `<stop offset="0%" stop-color="var(--accent)" stop-opacity="0.22"/>` +
    `<stop offset="100%" stop-color="var(--accent)" stop-opacity="0.09"/>` +
    `</linearGradient>` +
    `</defs>` +
    // Soft plot background frame
    `<rect x="92" y="44" width="746" height="294" fill="var(--page)" stroke="var(--line)" stroke-width="1.2"/>` +
    // Vertical gridlines & X labels (decades, log10)
    `<line x1="158.3" y1="44" x2="158.3" y2="338" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="158.3" y="357" text-anchor="middle" font-size="11.5" fill="var(--ink2)">1</text>` +
    `<line x1="268.8" y1="44" x2="268.8" y2="338" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="268.8" y="357" text-anchor="middle" font-size="11.5" fill="var(--ink2)">10</text>` +
    `<line x1="379.3" y1="44" x2="379.3" y2="338" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="379.3" y="357" text-anchor="middle" font-size="11.5" fill="var(--ink2)">100</text>` +
    `<line x1="489.9" y1="44" x2="489.9" y2="338" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="489.9" y="357" text-anchor="middle" font-size="11.5" fill="var(--ink2)">1,000</text>` +
    `<line x1="600.4" y1="44" x2="600.4" y2="338" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="600.4" y="357" text-anchor="middle" font-size="11.5" fill="var(--ink2)">10k</text>` +
    `<line x1="710.9" y1="44" x2="710.9" y2="338" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="710.9" y="357" text-anchor="middle" font-size="11.5" fill="var(--ink2)">100k</text>` +
    `<line x1="821.4" y1="44" x2="821.4" y2="338" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="821.4" y="357" text-anchor="middle" font-size="11.5" fill="var(--ink2)">1M</text>` +
    // Horizontal gridlines & Y labels (bits)
    `<line x1="92" y1="319.0" x2="838" y2="319.0" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="82" y="323" text-anchor="end" font-size="11.5" fill="var(--ink2)">0</text>` +
    `<line x1="92" y1="281.1" x2="838" y2="281.1" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="82" y="285" text-anchor="end" font-size="11.5" fill="var(--ink2)">8</text>` +
    `<line x1="92" y1="243.2" x2="838" y2="243.2" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="82" y="247" text-anchor="end" font-size="11.5" fill="var(--ink2)">16</text>` +
    `<line x1="92" y1="205.2" x2="838" y2="205.2" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="82" y="209" text-anchor="end" font-size="11.5" fill="var(--ink2)">24</text>` +
    `<line x1="92" y1="167.3" x2="838" y2="167.3" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="82" y="171" text-anchor="end" font-size="11.5" fill="var(--ink2)">32</text>` +
    `<line x1="92" y1="129.4" x2="838" y2="129.4" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="82" y="133" text-anchor="end" font-size="11.5" fill="var(--ink2)">40</text>` +
    `<line x1="92" y1="91.4" x2="838" y2="91.4" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="82" y="95" text-anchor="end" font-size="11.5" fill="var(--ink2)">48</text>` +
    `<line x1="92" y1="53.5" x2="838" y2="53.5" stroke="var(--line)" stroke-width="1" stroke-dasharray="3 4"/>` +
    `<text x="82" y="57" text-anchor="end" font-size="11.5" fill="var(--ink2)">56</text>` +
    // Axis titles & chart title
    `<text x="465" y="24" text-anchor="middle" font-size="13.5" font-weight="700" fill="var(--ink)">Range vs. Detail — Picking a Number Size (and Changing the Base)</text>` +
    `<text x="465" y="381" text-anchor="middle" font-size="12" font-weight="600" fill="var(--ink)">How Wide the Range Is (digits from smallest to largest, log scale)</text>` +
    `<text x="28" y="191" text-anchor="middle" font-size="12" font-weight="600" fill="var(--ink)" transform="rotate(-90 28 191)">Bits of Detail Kept</text>` +
    // Clipped curves & shaded shadow band
    `<g clip-path="url(#rvp-clip)">` +
    `<polygon points="67.8,300.9 86.1,291.4 122.9,286.6 190.5,258.2 323.5,201.3 423.3,139.6 556.4,82.7 809.4,118.8 676.4,175.7 576.6,237.4 443.5,294.3 375.9,322.7 339.1,327.4 320.9,336.9" fill="url(#rvp-band)"/>` +
    `<polyline points="67.8,300.9 86.1,291.4 122.9,286.6 190.5,258.2 323.5,201.3 423.3,139.6 556.4,82.7" fill="none" stroke="var(--accent)" stroke-opacity="0.5" stroke-width="1.5" stroke-dasharray="5 4"/>` +
    `<polyline points="168.8,315.3 187.0,305.8 223.8,301.0 291.4,272.6 424.5,215.7 524.3,154.0 657.4,97.1" fill="none" stroke="var(--accent)" stroke-opacity="0.3" stroke-width="1.3" stroke-dasharray="2 4"/>` +
    `<polyline points="320.9,336.9 339.1,327.4 375.9,322.7 443.5,294.3 576.6,237.4 676.4,175.7 809.4,118.8" fill="none" stroke="var(--accent)" stroke-opacity="0.5" stroke-width="1.5" stroke-dasharray="5 4"/>` +
    // Main SBP base e curve
    `<polyline points="128.7,309.5 147.0,300.1 183.8,295.3 251.4,266.9 384.4,210.0 484.2,148.3 617.3,91.4" fill="none" stroke="var(--accent)" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/>` +
    `</g>` +
    // Shadow edge labels (cleanly positioned outside curves with subtle halo)
    `<text x="546" y="71" text-anchor="end" font-size="10.5" font-weight="600" fill="var(--accent)" stroke="var(--page)" stroke-width="3" paint-order="stroke">tighter base (+1.8 bits detail)</text>` +
    `<text x="822" y="138" text-anchor="end" font-size="10.5" font-weight="600" fill="var(--accent)" stroke="var(--page)" stroke-width="3" paint-order="stroke">extreme base (~779k digits)</text>` +
    // SBP points (clean ringed circles)
    `<circle cx="128.7" cy="309.5" r="5.2" fill="var(--accent)" stroke="var(--page)" stroke-width="1.8"/>` +
    `<circle cx="147.0" cy="300.1" r="4.6" fill="var(--accent)" stroke="var(--page)" stroke-width="1.6"/>` +
    `<circle cx="183.8" cy="295.3" r="5.2" fill="var(--accent)" stroke="var(--page)" stroke-width="1.8"/>` +
    `<circle cx="251.4" cy="266.9" r="5.5" fill="var(--accent)" stroke="var(--page)" stroke-width="1.8"/>` +
    `<circle cx="384.4" cy="210.0" r="5.8" fill="var(--accent)" stroke="var(--page)" stroke-width="1.8"/>` +
    `<circle cx="484.2" cy="148.3" r="5.8" fill="var(--accent)" stroke="var(--page)" stroke-width="1.8"/>` +
    `<circle cx="617.3" cy="91.4" r="6" fill="var(--accent)" stroke="var(--page)" stroke-width="2"/>` +
    // SBP labels (zero overlaps)
    `<text x="120" y="324" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--accent)" stroke="var(--page)" stroke-width="3" paint-order="stroke">SBP4</text>` +
    `<text x="176" y="282" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--accent)" stroke="var(--page)" stroke-width="3" paint-order="stroke">SBP8</text>` +
    `<text x="241" y="253" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--accent)" stroke="var(--page)" stroke-width="3" paint-order="stroke">SBP16</text>` +
    `<text x="394" y="199" text-anchor="start" font-size="11" font-weight="700" fill="var(--accent)" stroke="var(--page)" stroke-width="3" paint-order="stroke">SBP32</text>` +
    `<text x="494" y="140" text-anchor="start" font-size="11" font-weight="700" fill="var(--accent)" stroke="var(--page)" stroke-width="3" paint-order="stroke">SBP48</text>` +
    `<text x="629" y="95" text-anchor="start" font-size="11.5" font-weight="700" fill="var(--accent)" stroke="var(--page)" stroke-width="3" paint-order="stroke">SBP64</text>` +
    // Standard float markers (amber squares)
    `<rect x="201.5" y="300.3" width="9" height="9" rx="1.5" fill="var(--warn-ink, #92400e)" stroke="var(--page)" stroke-width="1.5"/>` +
    `<text x="214" y="317" text-anchor="start" font-size="10" font-weight="600" fill="var(--ink2)" stroke="var(--page)" stroke-width="3" paint-order="stroke">8-bit float</text>` +
    `<rect x="260.8" y="267.1" width="9" height="9" rx="1.5" fill="var(--warn-ink, #92400e)" stroke="var(--page)" stroke-width="1.5"/>` +
    `<text x="275" y="276" text-anchor="start" font-size="10" font-weight="600" fill="var(--ink2)" stroke="var(--page)" stroke-width="3" paint-order="stroke">16-bit float</text>` +
    `<rect x="361.7" y="281.3" width="9" height="9" rx="1.5" fill="var(--warn-ink, #92400e)" stroke="var(--page)" stroke-width="1.5"/>` +
    `<text x="357" y="290" text-anchor="end" font-size="10" font-weight="600" fill="var(--ink2)" stroke="var(--page)" stroke-width="3" paint-order="stroke">16-bit wide</text>` +
    `<rect x="362.0" y="205.5" width="9" height="9" rx="1.5" fill="var(--warn-ink, #92400e)" stroke="var(--page)" stroke-width="1.5"/>` +
    `<text x="356" y="214" text-anchor="end" font-size="10.5" font-weight="600" fill="var(--ink2)" stroke="var(--page)" stroke-width="3" paint-order="stroke">32-bit float</text>` +
    `<rect x="462.1" y="68.0" width="9" height="9" rx="1.5" fill="var(--warn-ink, #92400e)" stroke="var(--page)" stroke-width="1.5"/>` +
    `<text x="456" y="76" text-anchor="end" font-size="10.5" font-weight="600" fill="var(--ink2)" stroke="var(--page)" stroke-width="3" paint-order="stroke">64-bit float</text>` +
    // 128-bit float off-top callout arrow
    `<line x1="599.7" y1="68" x2="599.7" y2="51" stroke="var(--warn-ink, #92400e)" stroke-width="2" stroke-dasharray="3 2"/>` +
    `<polygon points="599.7,46 594.7,55 604.7,55" fill="var(--warn-ink, #92400e)"/>` +
    `<text x="611" y="59" text-anchor="start" font-size="10.2" font-weight="600" fill="var(--ink2)" stroke="var(--page)" stroke-width="3" paint-order="stroke">128-bit float ↑ (9.9k digits, 112 bits)</text>` +
    // Clean bottom legend bar
    `<circle cx="152" cy="401" r="4.8" fill="var(--accent)"/>` +
    `<text x="163" y="405" font-size="10.8" font-weight="600" fill="var(--ink)">SBP default (standard growth step)</text>` +
    `<rect x="315" y="395.5" width="18" height="10" rx="2" fill="var(--accent)" fill-opacity="0.18" stroke="var(--accent)" stroke-dasharray="3 2"/>` +
    `<text x="340" y="405" font-size="10.8" font-weight="600" fill="var(--accent)">Base shadow (tight ↔ wide spacing)</text>` +
    `<rect x="614" y="396" width="9.5" height="9.5" rx="1.5" fill="var(--warn-ink, #92400e)"/>` +
    `<text x="630" y="405" font-size="10.8" font-weight="600" fill="var(--ink2)">Standard computer floats (fixed)</text>` +
    `</svg>`;
}

function renderP00() {
  const mods = P00_MODS();
  const lessonLinks = EXPLAINERS.map((c) =>
    `<a class="paper-pill" href="#sbp/${esc(c.slug)}">${esc(ePad(c))}: ${esc(c.title.split(":")[0])}</a>`
  ).join("");
  const cardStyle = `background:var(--page);border:1px solid var(--line);border-radius:10px;padding:14px 16px`;
  const cardH = `margin:0 0 6px;font-size:14px;font-weight:700;color:var(--ink)`;
  const cardP = `margin:0;font-size:13px;line-height:1.5;color:var(--ink2)`;
  return `<article class="doc">` +
    `<div class="sub-hero">` +
    `<div>` +
    `<div class="kicker">How It Works · Universal Integer-Only Number Line</div>` +
    `<h1>How One Balanced Integer Line Unifies Four Separate Math Engines.</h1>` +
    `<p class="lead">Normal computer math wastes bits on separate sign flags and forces chips to carry bulky multiplier and divider circuits. Sign By Position replaces that stack with one integer-only design — reducing chip area, power use, and edge-case bugs, with every core rule formally verified in Rocq 9.1.1.</p>` +
    `<div class="sub-hero-acts">` +
    `<a class="pdf-go" href="try.html">Try It Live →</a>` +
    `<a class="paper-pill" href="sdk.html#universal-report">View Speed &amp; Accuracy →</a>` +
    `<a class="paper-pill" href="mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry">Evaluation &amp; Licensing</a>` +
    `</div>` +
    `</div>` +
    `<div class="sub-hero-vis">${svgCoreHero()}</div>` +
    `</div>` +

    `<div style="display:grid;grid-template-columns:repeat(auto-fit,minmax(230px,1fr));gap:12px;margin:16px 0 22px">` +
    `<div style="${cardStyle}"><h3 style="${cardH}">Why It Matters — Simpler Chips &amp; Fewer Bugs</h3><p style="${cardP}">Replace separate sign handling, dedicated multipliers, and slow dividers with one unified add-and-flip design. Eliminate duplicate zero values, sudden accuracy drops, and overflow crashes across small and large number sizes.</p></div>` +
    `<div style="${cardStyle}"><h3 style="${cardH}">Verified Across Seven Languages</h3><p style="${cardP}">The core math rules and cross-language consistency are computer-verified and tested across seven programming languages, with processor cores and hardware tiles verified in simulation.</p></div>` +
    `<div style="${cardStyle}"><h3 style="${cardH}">Drop-In Evaluation</h3><p style="${cardP}">Start directly in software with standalone libraries inside your existing systems, then move high-volume workloads onto faster vector hardware or custom chip designs.</p></div>` +
    `<div style="${cardStyle}"><h3 style="${cardH}">Open Source Research Core</h3><p style="${cardP}">All core proofs, libraries, benchmarks, and hardware blueprints are published together so you can inspect and run every number yourself.</p></div>` +
    `</div>` +

    storyLead(`Put side by side, every extra circuit in standard computer math turns into a simpler position or step in SBP.`) +
    `<h2>Standard Computer Math vs. SBP Trade-Offs</h2>` +
    `<div class="tbl-wrap"><table style="width:100%;border-collapse:collapse;font-size:14px;margin:8px 0 24px">` +
    `<thead><tr><th style="text-align:left;padding:8px 10px;border-bottom:2px solid var(--line)">Capability</th><th style="text-align:left;padding:8px 10px;border-bottom:2px solid var(--line)">Standard Computer Math</th><th style="text-align:left;padding:8px 10px;border-bottom:2px solid var(--line)">SBP Whole-Number Design</th></tr></thead>` +
    `<tbody>` +
    `<tr><td style="padding:8px 10px;border-bottom:1px solid var(--line)"><strong>Handling Plus &amp; Minus</strong></td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Uses a separate sign flag; creates duplicate zero values</td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Built into position around a center point; one single zero</td></tr>` +
    `<tr><td style="padding:8px 10px;border-bottom:1px solid var(--line)"><strong>Multiplication</strong></td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Requires a large dedicated multiplier circuit</td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Done with a single whole-number addition</td></tr>` +
    `<tr><td style="padding:8px 10px;border-bottom:1px solid var(--line)"><strong>Division &amp; Reciprocals</strong></td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Needs many slow steps or lookup tables</td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Flip for <code>1 ÷ x</code>, or subtract two slots for <code>a ÷ b</code></td></tr>` +
    `<tr><td style="padding:8px 10px;border-bottom:1px solid var(--line)"><strong>Very Large or Small Results</strong></td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Sudden accuracy loss, overflow to infinity, or errors</td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Automatic rescaling keeps every result valid and trackable</td></tr>` +
    `<tr><td style="padding:8px 10px;border-bottom:1px solid var(--line)"><strong>Angles &amp; Rotations</strong></td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Multiple multiplies plus angle lookup tables</td><td style="padding:8px 10px;border-bottom:1px solid var(--line)">Simple angle addition and distance addition with no tables</td></tr>` +
    `</tbody></table></div>` +

    storyLead(`Here is how the whole system builds up from one line in four short, connected steps.`) +

    `<h2 id="lesson-1">1. Order Gives Sign (No Extra Flag, No Duplicate Zero)</h2>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch">Instead of spending an extra flag on every number to track plus or minus, SBP arranges values symmetrically around a fixed center point. Every positive value pairs with a matching negative value across that center — removing duplicate zero values and letting addition and subtraction share the exact same stepping path.</p>` +
    `<div class="summary-chart">${svgRulerMirror()}</div>` +

    storyLead(`Once position gives you the sign, space those same positions by equal growth ratios and adding turns into multiplying.`) +
    `<h2>2. The Same Add Multiplies</h2>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch">When numbers are spaced by equal growth steps around 1, multiplying two values simplifies to adding their positions. That replaces wide, power-hungry multiplier circuits with simple whole-number adders — cutting chip area, delay, and energy per calculation.</p>` +
    `<div class="summary-chart">${svgDoublingRuler()}</div>` +

    storyLead(`Because equal-ratio positions stay symmetric around 1, going backward through the exact same mirror turns multiplying into dividing.`) +
    `<h2>3. A Single Flip Divides</h2>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch">Flipping a number across the center gives its reciprocal (<code>1 ÷ x</code>) in one instant inversion — no lookup tables and no slow multi-step divider delays. General division becomes a simple subtraction of positions on the very same adder.</p>` +

    storyLead(`That covers all four operations — the only remaining danger is running out of room when answers grow huge or tiny.`) +
    `<h2>4. Auto-Scale Never Crashes</h2>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch">When a calculation grows larger than a single number slot can hold, SBP does not break, crash to infinity, or silently drop to zero. It automatically steps up its scale counter and keeps every answer valid, exact, and easy to audit.</p>` +
    `<div class="summary-chart">${svgNotebookTrick()}</div>` +

    storyLead(`With the four core steps in place, you can pair the same line with a wrap-around angle and choose the size that fits your product.`) +
    `<h2 id="range-vs-prec">Rotation &amp; Choosing Your Size</h2>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch">Storing a point as a growth distance and a wrap-around angle lets robots, audio, and radar rotate signals with simple whole-number addition — two adds to multiply, two subtracts to divide, and zero angle lookup tables.</p>` +
    `<div class="summary-chart">${svgPolarClock()}</div>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch;margin-top:16px">And when you pick a number size, you control the balance between reach and fine detail: compact sizes keep edge sensors small and efficient, while larger sizes handle heavy workloads with far wider reach than standard computer decimals.</p>` +
    `<div class="summary-chart">${svgRangeVsPrecision()}<p class="sc-cap"><strong>Adjustable trade-off:</strong> Choosing a tighter spacing adds extra fine detail; choosing a wider spacing dramatically expands reach. Standard computer decimals are locked to a single fixed setting.</p></div>` +

    `<div class="why-hero"><div class="kicker">Why Choose SBP</div><h2>One Simple Rule Replaces Four Separate Systems</h2><p>By deriving sign from order, multiplying through addition, dividing with a single flip, and rescaling automatically, SBP removes duplicate-zero bugs and sudden overflow crashes. Your engineers maintain a smaller, clearer foundation that stays predictable from software prototypes through finished chips.</p></div>` +
    nextChapterBox(
      `Live AI Lab`,
      `Watch the same whole-number rule run 9 live AI demos directly in your browser — or test any two numbers side by side.`,
      `<a class="pdf-go" href="#ai-demo">Next: Live AI Lab →</a>` +
      `<a class="paper-pill" href="try.html">Try It Live</a>` +
      `<a class="paper-pill" href="sdk.html#universal-report">Speed &amp; Accuracy</a>`
    ) +

    `<details class="tech-drawer"><summary>Show all 8 lessons &amp; technical details</summary>` +
    `<div class="paper-acts" style="margin:8px 0 12px">${lessonLinks}</div>` +
    `<div class="paper-acts" style="margin:0 0 12px">` +
    `<a class="paper-pill" href="#engine/fractal/P00_NumberLine">Open in Proof Map</a>` +
    `<button type="button" class="hw-btn" data-hw="explainer-01-sbp-word">&#9889; Run on hardware</button>` +
    `</div>` +
    `<ul class="mod-list">${mods.map((m) => `<li>${modLink(m.name)}<br><span>${esc(m.title)}</span></li>`).join("")}</ul>` +
    `</details>` +
    `</article>`;
}

function renderExplainer(c) {
  const g = EXPLAINER_GUIDES[c.slug];
  const paras = (c.detailed_overview || []).map((t) => `<p>${prose(t)}</p>`).join("");
  const title = g ? g.title : c.title;
  const hook = g ? g.hook : "This short lesson explores one building block of SBP in plain language.";
  const fig = g ? g.svg() : svgCoreHero();
  const cards = g
    ? `<div class="entries">` + g.steps.map(([k, v]) =>
        `<div class="entry"><div class="kicker">${esc(k)}</div><p style="margin:4px 0 0;font-size:14.5px;line-height:1.55">${esc(v)}</p></div>`
      ).join("") + `</div>`
    : "";
  return `<article class="doc">` +
    `<div class="sub-hero">` +
    `<div>` +
    `<div class="kicker">Lesson ${c.index} of ${EXPLAINERS.length} · Quick Guide</div>` +
    `<h1>${esc(title)}</h1>` +
    `<p class="lead">${esc(hook)}</p>` +
    `<div class="sub-hero-acts">` +
    `<a class="pdf-go" href="try.html">Try Two Numbers Live →</a>` +
    `<a class="paper-pill" href="#sbp">← Back to Big Picture</a>` +
    `</div>` +
    `</div>` +
    `<div class="sub-hero-vis">${svgCoreHero()}</div>` +
    `</div>` +
    `<div class="summary-chart">${fig}</div>` +
    cards +
    `<h2>Want to Practice? (Optional)</h2>` +
    `<p style="color:var(--ink2);font-size:14.5px;margin:0 0 12px">If you’d like hands-on exercises or a printable guide for this lesson, choose an option below.</p>` +
    `<div class="paper-acts">` +
    `<a class="paper-pill" href="${page(c, "-workbook.html")}">Optional: Practice Workbook (${c.n_ex} exercises)</a>` +
    `<a class="paper-pill" href="${page(c, "-flowchart.html")}">Visual Flowchart</a>` +
    `<a class="paper-pill" href="${page(c, ".pdf")}" target="_blank" rel="noopener">Printable PDF</a>` +
    `<button type="button" class="hw-btn" data-hw="${esc(c.slug)}">&#9889; Run on hardware</button>` +
    `</div>` +
    `<details class="tech-drawer"><summary>Show technical details (proofs, status &amp; modules)</summary>` +
    `<div style="margin-bottom:8px"><span class="chip st-${c.status}">${STATUS[c.status]}</span></div>` +
    `<p>${prose(c.coq_summary)}</p>` +
    paras +
    noteBlock(c.status_note) +
    coqDeclBlock(c) +
    `<h2>Coq modules</h2><p>${c.modules.map(modLink).join(" ")}</p>` +
    `</details>` +
    `</article>`;
}

/** Render one SBP entry into #v-sbp; returns false when the id is unknown. */
export function renderSbp(id) {
  const host = $("#v-sbp");
  if (id === P00_ID) { host.innerHTML = renderP00(); return true; }
  const c = EXPLAINERS.find((x) => x.slug === id);
  if (!c) return false;
  host.innerHTML = renderExplainer(c);
  math(host);
  return true;
}
