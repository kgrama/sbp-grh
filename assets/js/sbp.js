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
  return `<svg viewBox="0 0 820 248" role="img" aria-label="SBP W-bit Sign By Position number line with virtual mirror at H minus one half and two readings">` +
    svgMarkerDefs([
      { id: "sbp-arr-teal", fill: "var(--accent)", size: 5.5, orient: "auto-start-reverse" },
      { id: "sbp-arr-cond", fill: "var(--cond-ink)", size: 5.5, orient: "auto-start-reverse" }
    ]) +
    // Outer reflection arc (-inf <-> +inf)
    `<path d="M 102 98 Q 410 -10 718 98" fill="none" stroke="var(--cond-ink)" stroke-width="1.5" stroke-dasharray="5 4" marker-start="url(#sbp-arr-cond)" marker-end="url(#sbp-arr-cond)"/>` +
    `<rect x="308" y="16" width="204" height="20" rx="4" fill="var(--page)"/>` +
    `<text x="410" y="30" text-anchor="middle" font-size="11.5" font-weight="600" fill="var(--cond-ink)">~x = F − 1 − x  (−∞ ↔ +∞)</text>` +
    // Inner reflection arc (-1 <-> +1)
    `<path d="M 380 98 Q 410 66 440 98" fill="none" stroke="var(--accent)" stroke-width="1.6" stroke-dasharray="4 3" marker-start="url(#sbp-arr-teal)" marker-end="url(#sbp-arr-teal)"/>` +
    `<rect x="332" y="54" width="156" height="18" rx="4" fill="var(--page)"/>` +
    `<text x="410" y="67" text-anchor="middle" font-size="11.2" font-weight="600" fill="var(--accent)">~x reflects −1 ↔ +1</text>` +
    // Unsigned sentinels fixed by ~x
    `<text x="50" y="91" text-anchor="middle" font-size="10" fill="var(--ink2)">fixed</text>` +
    `<text x="770" y="91" text-anchor="middle" font-size="10" fill="var(--ink2)">fixed</text>` +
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
    `<text x="266" y="121" text-anchor="middle" font-size="12" font-weight="600" fill="var(--warn-ink)">finite negatives  (2 .. H−1)</text>` +
    `<text x="526" y="121" text-anchor="middle" font-size="12" font-weight="600" fill="var(--accent)">finite positives  (H .. F−3)</text>` +
    `<text x="718" y="121" text-anchor="middle" font-size="12.5" font-weight="700" fill="var(--cond-ink)">+∞</text>` +
    `<text x="770" y="121" text-anchor="middle" font-size="11.5" font-weight="700" fill="var(--dim-ink)">NaN</text>` +
    // Tick for 1.0 word (0xC0..0)
    `<line x1="628" y1="96" x2="628" y2="138" stroke="var(--accent)" stroke-width="1.8"/>` +
    `<text x="628" y="153" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--accent)">1.0 (0xC0…0)</text>` +
    // Virtual mirror line at H - 1/2
    `<line x1="410" y1="84" x2="410" y2="150" stroke="var(--ink)" stroke-width="2" stroke-dasharray="4 3"/>` +
    `<text x="410" y="164" text-anchor="middle" font-size="11" font-weight="700" fill="var(--ink)">virtual mirror (H − ½)</text>` +
    // Code labels below outer segments
    `<text x="50" y="150" text-anchor="middle" font-size="10.5" fill="var(--ink2)" font-family="ui-monospace, monospace">0</text>` +
    `<text x="102" y="150" text-anchor="middle" font-size="10.5" fill="var(--ink2)" font-family="ui-monospace, monospace">1</text>` +
    `<text x="382" y="150" text-anchor="middle" font-size="10.5" fill="var(--ink2)" font-family="ui-monospace, monospace">H−1</text>` +
    `<text x="438" y="150" text-anchor="middle" font-size="10.5" fill="var(--ink2)" font-family="ui-monospace, monospace">H</text>` +
    `<text x="718" y="150" text-anchor="middle" font-size="10.5" fill="var(--ink2)" font-family="ui-monospace, monospace">F−2</text>` +
    `<text x="770" y="150" text-anchor="middle" font-size="10.5" fill="var(--ink2)" font-family="ui-monospace, monospace">F−1</text>` +
    // Unsigned order label
    `<text x="24" y="165" font-size="10" fill="var(--ink2)">unsigned code order → equals signed order (no sign bit, no −0)</text>` +
    // Two readings callout boxes
    `<rect x="24" y="180" width="376" height="58" rx="8" fill="var(--bg)" stroke="var(--line)" stroke-width="1.2"/>` +
    `<text x="40" y="200" font-size="12" font-weight="700" fill="var(--ink)">Offset reading (Linear · P00C / P00F)</text>` +
    `<text x="40" y="217" font-size="11.2" fill="var(--ink2)" font-family="ui-monospace, monospace">~x = −x   ·   a + b − H + (same_sign ^ carry)</text>` +
    `<text x="40" y="231" font-size="10.8" fill="var(--ink2)">Signed add/sub directly on integers — zero branching, zero LUTs.</text>` +
    `<rect x="420" y="180" width="376" height="58" rx="8" fill="var(--bg)" stroke="var(--line)" stroke-width="1.2"/>` +
    `<text x="436" y="200" font-size="12" font-weight="700" fill="var(--accent)">Geometric reading (Log · N02 / P00F)</text>` +
    `<text x="436" y="217" font-size="11.2" fill="var(--ink2)" font-family="ui-monospace, monospace">~x = 1/x  ·  same integer add centered at 1.0</text>` +
    `<text x="436" y="231" font-size="10.8" fill="var(--ink2)">Multiply/divide with uniform relative ULP — zero subnormals, zero floats.</text>` +
    `</svg>`;
}

/** Mini SVG 1: Log magnitude line with |z|=1 virtual mirror + rebase scale line. */
function svgLogRebase() {
  const ticks = [34, 58, 82, 106, 154, 178, 202, 226];
  const labels = ["⅛", "¼", "½", "e⁻ˢ", "eˢ", "2", "4", "8"];
  return `<svg viewBox="0 0 260 156" role="img" aria-label="Log magnitude line and rebase line around virtual unit mirror">` +
    svgMarkerDefs([{ id: "lg-arr", fill: "var(--accent)", size: 5, orient: "auto-start-reverse" }]) +
    `<text x="130" y="16" text-anchor="middle" font-size="11" font-weight="700" fill="var(--ink)">Log line (N02): |z| = 1 mirror</text>` +
    // Reciprocal arc
    `<path d="M 58 51 Q 130 16 202 51" fill="none" stroke="var(--accent)" stroke-width="1.5" stroke-dasharray="4 3" marker-start="url(#lg-arr)" marker-end="url(#lg-arr)"/>` +
    `<rect x="82" y="26" width="96" height="15" rx="3" fill="var(--page)"/>` +
    `<text x="130" y="37" text-anchor="middle" font-size="10" font-weight="600" fill="var(--accent)">~r : |z| ↔ 1/|z|</text>` +
    // Main log axis
    `<line x1="20" y1="58" x2="240" y2="58" stroke="var(--ink2)" stroke-width="1.6"/>` +
    `<line x1="130" y1="45" x2="130" y2="75" stroke="var(--ink)" stroke-width="1.8" stroke-dasharray="3 2"/>` +
    ticks.map((x, i) =>
      `<line x1="${x}" y1="52" x2="${x}" y2="64" stroke="${i < 4 ? "var(--warn-ink)" : "var(--accent)"}" stroke-width="2"/>` +
      `<text x="${x}" y="76" text-anchor="middle" font-size="9.5" fill="var(--ink2)">${labels[i]}</text>`
    ).join("") +
    `<text x="130" y="88" text-anchor="middle" font-size="9.5" font-weight="700" fill="var(--ink)">|z| = 1 (virtual)</text>` +
    // Rebase line below
    `<line x1="18" y1="100" x2="242" y2="100" stroke="var(--line)" stroke-width="1"/>` +
    `<text x="130" y="116" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--ink)">Rebase line (N06): ~β inverts base</text>` +
    `<rect x="30" y="126" width="94" height="18" rx="4" fill="var(--cond-bg)" stroke="var(--cond-bd)"/>` +
    `<rect x="136" y="126" width="94" height="18" rx="4" fill="var(--accent-bg)" stroke="var(--accent-bd)"/>` +
    `<line x1="130" y1="122" x2="130" y2="148" stroke="var(--ink)" stroke-width="1.5" stroke-dasharray="3 2"/>` +
    `<text x="77" y="139" text-anchor="middle" font-size="10" font-weight="600" fill="var(--cond-ink)">1/α  (β &lt; H)</text>` +
    `<text x="183" y="139" text-anchor="middle" font-size="10" font-weight="600" fill="var(--accent)">α  (β ≥ H)</text>` +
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
  return `<svg viewBox="0 0 260 156" role="img" aria-label="Log-polar unit circle and 1D complex spiral with exact NOT reciprocal">` +
    svgMarkerDefs([{ id: "sp-arr", fill: "var(--accent)", size: 5, orient: "auto" }]) +
    `<text x="130" y="16" text-anchor="middle" font-size="11" font-weight="700" fill="var(--ink)">Complex spiral (N07) &amp; Gray (N04)</text>` +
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
    `<text x="77" y="61" font-size="9.5" font-weight="700" fill="var(--warn-ink)" stroke="var(--page)" stroke-width="3.5" paint-order="stroke">z (w)</text>` +
    `<text x="169" y="121" font-size="9.5" font-weight="700" fill="var(--accent)" stroke="var(--page)" stroke-width="3.5" paint-order="stroke">1/z (~w)</text>` +
    // 1-bit Gray step highlight on crossing
    `<circle cx="152" cy="49" r="3.2" fill="var(--ok-ink)"/>` +
    `<circle cx="162" cy="58" r="3.2" fill="var(--ok-ink)"/>` +
    `<text x="208" y="72" text-anchor="middle" font-size="9" font-weight="600" fill="var(--ok-ink)" stroke="var(--page)" stroke-width="3" paint-order="stroke">+1 = 1-bit</text>` +
    `<text x="130" y="150" text-anchor="middle" font-size="9.5" fill="var(--ink2)">~w gives zero-ULP 1/z on one 1D integer</text>` +
    `</svg>`;
}

/** Mini SVG 3: Stacked 1D number lines -> cylinders -> half-space polyhedron. */
function svgCylinderStack() {
  const axes = [
    { y: 40, label: "Linear", fill: "var(--warn-bg)", bd: "var(--warn-bd)", ink: "var(--warn-ink)" },
    { y: 60, label: "Log", fill: "var(--accent-bg)", bd: "var(--accent-bd)", ink: "var(--accent)" },
    { y: 80, label: "Phase", fill: "var(--cond-bg)", bd: "var(--cond-bd)", ink: "var(--cond-ink)" },
    { y: 100, label: "Kuttaka", fill: "var(--ok-bg)", bd: "var(--ok-bd)", ink: "var(--ok-ink)" },
    { y: 120, label: "Prime", fill: "var(--dim-bg)", bd: "var(--dim-bd)", ink: "var(--dim-ink)" }
  ];
  return `<svg viewBox="0 0 260 156" role="img" aria-label="1D number lines compose into cylinders and half-space polyhedra">` +
    svgMarkerDefs([{ id: "st-arr", fill: "var(--ink2)", size: 5, orient: "auto" }]) +
    `<text x="130" y="16" text-anchor="middle" font-size="11" font-weight="700" fill="var(--ink)">1D lines → Cylinders → Polyhedra</text>` +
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
    `<text x="218" y="136" text-anchor="middle" font-size="9.5" font-weight="600" fill="var(--ink2)">Polyhedron</text>` +
    `<text x="130" y="150" text-anchor="middle" font-size="9.5" fill="var(--ink2)">Shared mirror &amp; rebase laws at every layer</text>` +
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
    `<text x="16" y="54" font-size="11.5" font-weight="600" fill="var(--ink)">8-bit math without rounding errors</text>` +
    `<rect x="275" y="42" width="380" height="16" rx="4" fill="var(--page)" stroke="var(--line)"/>` +
    `<rect x="275" y="42" width="380" height="16" rx="4" fill="var(--accent)"/>` +
    `<text x="665" y="54" font-size="11" font-weight="700" fill="var(--accent)">100% (0% lost)</text>` +
    // Row 2: Walks that stay finite (no crash/overflow)
    `<text x="16" y="88" font-size="11.5" font-weight="600" fill="var(--ink)">Long random walks (SBP vs 16-bit float)</text>` +
    `<rect x="275" y="74" width="380" height="11" rx="3" fill="var(--accent)"/>` +
    `<text x="665" y="83" font-size="10.5" font-weight="700" fill="var(--accent)">1,000 / 1,000</text>` +
    `<rect x="275" y="88" width="24" height="9" rx="3" fill="var(--warn-ink, #92400e)"/>` +
    `<text x="307" y="96" font-size="10" fill="var(--ink2)">64 / 1,000 (FP16 2D)</text>` +
    // Row 3: 32-bit speed vs complex divide (log-like visual bar)
    `<text x="16" y="124" font-size="11.5" font-weight="600" fill="var(--ink)">Complex divide speedup (32-bit SIMD)</text>` +
    `<rect x="275" y="112" width="380" height="16" rx="4" fill="var(--accent)"/>` +
    `<text x="665" y="124" font-size="11" font-weight="700" fill="var(--accent)">91.7× faster</text>` +
    // Row 4: 8-bit add vs standard float add
    `<text x="16" y="156" font-size="11.5" font-weight="600" fill="var(--ink)">8-bit add vs hardware float add</text>` +
    `<rect x="275" y="144" width="205" height="14" rx="4" fill="var(--accent)"/>` +
    `<rect x="275" y="160" width="193" height="6" rx="2" fill="var(--warn-ink, #92400e)"/>` +
    `<text x="488" y="155" font-size="10.5" font-weight="700" fill="var(--accent)">1.06× faster</text>` +
    `<text x="476" y="166" font-size="9.5" fill="var(--ink2)">standard float</text>` +
    `</svg>` +
    `<p class="sc-cap">These four checks test accuracy, stability under huge growth, complex division speed, and simple addition speed. Open the drawer below for every baseline, method, and chart.</p>` +
    `</div>`;
}

function renderHomeBenchmarks() {
  return `<h2 id="home-benchmarks">How Does It Perform?</h2>` +
    svgHomeBenchSummary() +
    `<details class="tech-drawer"><summary>Show full benchmark table &amp; technical details (SBP vs IEEE 754, Posit, LNS &amp; Takum)</summary>` +
    `<p>Measured inside <code>stillwater/universal:latest</code> (GCC 13.3.0, C++20, <code>-O3 -march=native</code>) using the exact Coq <code>P00F.vadd</code> mirror-offset adder, inline C11 fast paths, and pure-integer AVX2 kernels in <code>sdk/c/sbp_simd.h</code> (zero floating-point instructions inside SBP).</p>` +
    `<div class="bench-table-wrap"><table class="sbp-bench-table">` +
    `<thead><tr><th>Benchmark</th><th>SBP</th><th>Baselines</th><th>Key Result</th></tr></thead>` +
    `<tbody>` +
    `<tr><td><strong>Wide <code>[10⁻²⁰, 10²⁰]</code> max rel err</strong></td><td><code>4.131e-08</code> (base 2)<br><code>5.957e-08</code> (base e)</td><td><code>float</code> <code>5.748e-08</code> · <code>lns</code> <code>4.131e-08</code><br><code>takum</code> <code>1.192e-07</code> · <code>posit</code> <code>2.154e-04</code></td><td>Flat 24-bit plateau; no taper or subnormal cliff</td></tr>` +
    `<tr><td><strong>8-bit exhaustive closure</strong> (<code>65,536</code> pairs)</td><td><code>73.4–73.6%</code> exact · <code>24.0–24.2%</code> rebased</td><td><code>posit</code> 71.5–86.7% rounded<br><code>lns</code> 24.6% ovf/udf (mul) · 91.6% rnd (add)</td><td><strong>0.0% rounding error</strong> &amp; <strong>0.0% underflow</strong></td></tr>` +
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
    `<figure class="sbp-bench-fig">${benchPicture("l96_forced_no_relaxers", "Forced chaotic Lorenz-96 (N=4, F=9..32, no relaxers) with SBP (rho, theta)")}<figcaption><strong>Forced Chaotic Lorenz-96 (<code>N = 4</code>, <code>F = 9..32</code>, No Relaxers).</strong> Zero-conversion SBP <code>(rho, theta)</code> RK4 survives <code>6/6</code> forcing regimes finite (see <a href="sdk.html#lorenz96">L96 benchmark in SDK report</a>).</figcaption></figure>` +
    `<figure class="sbp-bench-fig">${benchPicture("closure_maps_8bit", "8-bit exhaustive arithmetic closure maps matching site theme")}<figcaption><strong>8-bit Arithmetic Closure Maps (256 × 256 pairs).</strong> Both <code>unit_mul</code> and <code>P00F.vadd</code> keep 0.0% rounding error and 0.0% underflow; out-of-range carries auto-rebase.</figcaption></figure>` +
    `</details>` +
    `<p class="bench-links"><a class="paper-pill" href="sdk.html#universal-report">Full SDK benchmark tables &amp; live browser suites →</a> <a class="paper-pill" href="#pubs/a-sign-is-a-wasted-bit">Monograph: A Sign Is a Wasted Bit →</a></p>` +
    `</details>`;
}

/** Landing page: SBP = Sign By Position, hero CTAs, track router, progressive disclosure, license notice. */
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
    `<div class="kicker">Float-free, subnormal-free integer arithmetic · Verified in Rocq/Coq 9.1.1</div>` +
    `<h1>A Sign Is a Wasted Bit.</h1>` +
    `<p class="lead">Ordinary computer numbers spend a whole bit just to remember whether a value is positive or negative, and rely on fragile floating-point formats to handle very large or very small scales. SBP (Sign By Position) uses where a number sits on the number line instead, letting a single plain integer support both ordinary addition and logarithmic multiplication. When a calculation grows past the width of the word, a separate scale counter absorbs the overflow automatically rather than clipping to infinity. Below, you can walk through a concrete 8-bit example, try the interactive playground, explore hardware and robotics builds, or inspect the machine-checked proofs.</p>` +
    `<div class="paper-acts">` +
    `<a class="pdf-go" href="sdk.html">Try It Live →</a>` +
    `<a class="paper-pill" href="#pubs/a-sign-is-a-wasted-bit">Read the Main Paper</a>` +
    `<a class="paper-pill" href="#home-benchmarks">See How It Performs</a>` +
    `</div>` +
    `<div class="stats bench-kpis">` +
    kpi("0% lost", "No 8-bit rounding error", "Checked across all 65,536 number pairs") +
    kpi("Auto-scaling", "No sudden overflow wall", "Grows past normal 32-bit limits safely") +
    kpi("1.06× faster", "8-bit integer addition", "Compared to standard hardware float add") +
    kpi("91.7× faster", "Complex number division", "Measured with 32-bit vector instructions") +
    `</div>` +
    `<figure class="sbp-hero-fig">${svgSbpLine()}` +
    `<figcaption><strong>Figure 1.</strong> One fixed-width number line. Flipping every bit swaps negative and positive partners (and −∞ with +∞), while leaving 0 and NaN fixed. The same spacing supports both regular addition and multiplication.</figcaption>` +
    `</figure>` +
    `<div class="nl-list" style="margin:12px 0 18px;padding:14px 16px;border:1px solid var(--line);border-radius:10px;background:var(--bg)">` +
    `<div style="font-size:12px;font-weight:700;text-transform:uppercase;letter-spacing:.04em;color:var(--accent);margin-bottom:6px">Worked 8-Bit Example — Before the Terminology (values <code>0–255</code>, midpoint <code>128</code>, unit <code>1.0</code> at <code>192</code>)</div>` +
    `<p style="margin:0;font-size:13.5px;line-height:1.55;color:var(--ink)">` +
    `<strong>1. Pick two numbers:</strong> Positive values sit above the midpoint <code>128</code>, and <code>1.0</code> sits at <code>192</code>. Take <code>a = 200</code> (<code>8</code> steps above <code>1.0</code>) and <code>b = 208</code> (<code>16</code> steps above <code>1.0</code>). ` +
    `<strong>2. Multiply by adding offsets:</strong> Using <code>192</code> as the reference, <code>a + b − 192 = 200 + 208 − 192 = 216</code> (<code>24</code> steps above <code>1.0</code>, since <code>8 + 16 = 24</code> — exact multiplication with one addition). ` +
    `<strong>3. Add past the top of 8 bits:</strong> Using the midpoint <code>128</code> instead, <code>a + b − 128 = 200 + 208 − 128 = 280</code>, which does not fit inside an 8-bit word (top finite code <code>253</code>). ` +
    `<strong>4. Auto-scale instead of overflowing:</strong> Subtract one fixed step of <code>128</code> and bump the separate scale counter <code>β</code> by <code>1</code>, leaving <code>word' = 152</code> and <code>β' = β + 1</code>. ` +
    `Nothing is lost: <code>152 + 1 · 128 = 280</code> (<strong>exact step conservation</strong>). ` +
    `<span style="color:var(--ink2)">Note: exact integer-step conservation is separate from rounding error when converting ordinary decimal or floating-point numbers in and out.</span></p>` +
    `</div>` +
    `<h2>Where Would You Like to Go?</h2>` +
    `<div class="entries">` +
    entry("sdk.html", "Try It &amp; AI Experiments", "Test numbers live in your browser, download code for popular languages, or explore <a href='#llm'>AI &amp; Models</a>.") +
    entry("#riscv", "Robots, Chips &amp; Processors", "See how tiny <a href='#arduino'>Robots &amp; Chips</a>, a single-adder <a href='#microcode'>Hardware Core</a>, and three <a href='#riscv'>Processor</a> designs use SBP.") +
    entry("#engine", "Proof Map &amp; Papers", `Explore how every machine-checked proof connects back to the core (${DATA.modules.length} modules), plus readable <a href='#pubs'>Papers</a>.`) +
    `</div>` +
    `<details class="tech-drawer"><summary>Show technical details: 3 visual primitives &amp; all 7 number-line families</summary>` +
    `<div class="sbp-fig-grid" style="margin-top:12px">` +
    `<figure class="sbp-mini-fig">${svgLogRebase()}<figcaption><strong>Log &amp; rebase.</strong> Multiplicative spacing removes subnormals; <code>~r</code> inverts magnitude and <code>~β</code> inverts the log base.</figcaption></figure>` +
    `<figure class="sbp-mini-fig">${svgComplexSpiral()}<figcaption><strong>Complex spiral.</strong> One 1D integer covers $\\mathbb{C} \\setminus \\{0\\}$ with exact <code>1/z</code> via <code>~w</code> and 1-bit Gray steps.</figcaption></figure>` +
    `<figure class="sbp-mini-fig">${svgCylinderStack()}<figcaption><strong>Composition.</strong> Mirrored 1D lines stack into cylinders and half-space polyhedra with shared symmetries.</figcaption></figure>` +
    `</div>` +
    `<div class="nl-list">${nlRows}</div>` +
    `</details>` +
    renderHomeBenchmarks() +
    `<div class="stats">` +
    stat(DATA.modules.length, "Coq modules") + stat(nDecls, "declarations cited") +
    stat(EXPLAINERS.length, "SBP explainers") + stat(CARDS.length, "statement cards") +
    stat(PAPER_CATALOG.length, "monographs and papers") +
    `</div>` +
    `<p class="legend"><strong>License &amp; Evaluation:</strong> Free for noncommercial research and evaluation under <a href="LICENSE.md">PolyForm Noncommercial 1.0.0 (modified: no patent license)</a>. Commercial use, patent rights, and AI/ML model training or retrieval indexing require a separate written license from the author (K.&nbsp;Grama).</p>` +
    `<p class="legend"><a href="sdk.html">SDK &amp; Playground</a> · <a href="#pubs">Publications &amp; Monographs</a> · <a href="#sbp">SBP Explainers</a> · <a href="papers/sbp-p00-ns-erh-map.html">P00 → NS → ERH visual map</a> · <a href="engine/README.md">Engine README</a></p>` +
    `</article>`;
  math(host);
}

/** SBP sidebar entries: P00 first, then E01–E08. */
export function sbpEntries() {
  return [{ id: P00_ID, num: "P00", label: "Core foundations" },
    ...EXPLAINERS.map((c) => ({ id: c.slug, num: ePad(c), label: c.title.split(":")[0] }))];
}

function svgCoreHero() {
  return `<svg viewBox="0 0 360 150" role="img" aria-label="SBP virtual sign mirror diagram">` +
    `<rect x="18" y="54" width="142" height="36" rx="6" fill="var(--warn-bg)" stroke="var(--warn-bd)" stroke-width="1.3"/>` +
    `<rect x="200" y="54" width="142" height="36" rx="6" fill="var(--accent-bg)" stroke="var(--accent-bd)" stroke-width="1.3"/>` +
    `<line x1="180" y1="30" x2="180" y2="114" stroke="var(--ink)" stroke-width="2" stroke-dasharray="4 3"/>` +
    `<path d="M 92 54 Q 180 10 268 54" fill="none" stroke="var(--accent)" stroke-width="1.6" stroke-dasharray="4 3"/>` +
    `<text x="180" y="22" text-anchor="middle" font-size="11" font-weight="700" fill="var(--accent)">~x reflects every partner</text>` +
    `<text x="89" y="76" text-anchor="middle" font-size="12" font-weight="600" fill="var(--warn-ink)">negative codes</text>` +
    `<text x="271" y="76" text-anchor="middle" font-size="12" font-weight="600" fill="var(--accent)">positive codes</text>` +
    `<text x="180" y="128" text-anchor="middle" font-size="11" font-weight="600" fill="var(--ink2)">virtual mirror · no sign bit · no −0</text>` +
    `</svg>`;
}

function renderP00() {
  const mods = P00_MODS();
  return `<article class="doc">` +
    `<div class="sub-hero">` +
    `<div>` +
    `<div class="kicker">SBP · Start Here</div>` +
    `<h1>How One Integer Replaces Float, Sign, and Division.</h1>` +
    `<p class="lead">This section introduces Sign By Position from scratch, with no formal-methods background required. It explains how a single plain integer can store a sign by its position on the line, invert itself by flipping its bits, and handle multiplication and scaling without floating-point hardware. Read the overview here, then work through the eight short explainers in order, each paired with an interactive workbook and diagram.</p>` +
    `<div class="sub-hero-acts">` +
    `<a class="pdf-go" href="#sbp/explainer-01-sbp-word">Start E01: The SBP Word →</a>` +
    `<a class="paper-pill" href="sdk.html">Try Live SDK</a>` +
    `</div>` +
    `</div>` +
    `<div class="sub-hero-vis">${svgCoreHero()}</div>` +
    `</div>` +
    `<div class="paper-acts">` +
    `<a class="paper-pill" href="papers/cards/explainer-01-sbp-word-workbook.html">E01 Workbook</a>` +
    `<a class="paper-pill" href="#engine/fractal/P00_NumberLine">Open in Proof Map</a>` +
    `<button type="button" class="hw-btn" data-hw="explainer-01-sbp-word">&#9889; Run on hardware</button>` +
    `</div>` +
    `<h2>Core Foundation Modules (${mods.length})</h2>` +
    `<ul class="mod-list">${mods.map((m) => `<li>${modLink(m.name)}<br><span>${esc(m.title)}</span></li>`).join("")}</ul>` +
    `</article>`;
}

function renderExplainer(c) {
  const paras = (c.detailed_overview || []).map((t) => `<p>${prose(t)}</p>`).join("");
  return `<article class="doc">` +
    `<div class="sub-hero">` +
    `<div>` +
    `<div class="kicker">SBP Explainer ${ePad(c)} · ${esc(c.cluster)}</div>` +
    `<h1>${esc(c.title)}</h1>` +
    `<p class="lead">This explainer walks through one building block of Sign By Position in plain language, paired with an interactive workbook and flowchart so you can test the idea yourself. No formal-methods background is needed to follow along — the detailed technical summary and machine-checked declarations appear right below.</p>` +
    `<div class="sub-hero-acts">` +
    `<a class="pdf-go" href="${page(c, "-workbook.html")}">Open Workbook (${c.n_ex} exercises)</a>` +
    `<a class="paper-pill" href="${page(c, ".pdf")}" target="_blank" rel="noopener">PDF</a>` +
    `</div>` +
    `</div>` +
    `<div class="sub-hero-vis">${svgCoreHero()}</div>` +
    `</div>` +
    `<div><span class="chip st-${c.status}">${STATUS[c.status]}</span></div>` +
    `<p>${prose(c.coq_summary)}</p>` +
    paras +
    `<div class="paper-acts">` +
    `<a class="paper-pill" href="${page(c, "-flowchart.html")}">Flowchart</a>` +
    `<button type="button" class="hw-btn" data-hw="${esc(c.slug)}">&#9889; Run on hardware</button>` +
    `</div>` +
    noteBlock(c.status_note) +
    coqDeclBlock(c) +
    `<h2>Coq modules</h2><p>${c.modules.map(modLink).join(" ")}</p>` +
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
