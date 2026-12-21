// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Home (landing) view and the SBP tab: P00 core foundations and the explainer cards.

const P00_ID = "p00";
const P00_MODS = () => DATA.modules.filter((m) => d3LayerOf(m.name) === 0);
const ePad = (c) => "E" + String(c.index).padStart(2, "0");

/** Hero SVG: full-width W-bit SBP number line, virtual mirror, ~x reflection, and two readings. */
function svgSbpLine() {
  return `<svg viewBox="0 0 820 248" role="img" aria-label="SBP W-bit Sign By Position number line with virtual mirror at H minus one half and two readings">` +
    `<defs>` +
    `<marker id="sbp-arr-teal" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="5.5" markerHeight="5.5" orient="auto-start-reverse"><path d="M1,1 L9,5 L1,9 z" fill="var(--accent)"/></marker>` +
    `<marker id="sbp-arr-cond" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="5.5" markerHeight="5.5" orient="auto-start-reverse"><path d="M1,1 L9,5 L1,9 z" fill="var(--cond-ink)"/></marker>` +
    `</defs>` +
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
    `<defs><marker id="lg-arr" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="5" markerHeight="5" orient="auto-start-reverse"><path d="M1,1 L9,5 L1,9 z" fill="var(--accent)"/></marker></defs>` +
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
    `<defs><marker id="sp-arr" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="5" markerHeight="5" orient="auto"><path d="M1,1 L9,5 L1,9 z" fill="var(--accent)"/></marker></defs>` +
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
    `<defs><marker id="st-arr" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="5" markerHeight="5" orient="auto"><path d="M1,1 L9,5 L1,9 z" fill="var(--ink2)"/></marker></defs>` +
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

/** Landing page: SBP = Sign By Position, illustrations, number-line table, counts and tab entries. */
function renderHome() {
  const nDecls = new Set(ALL_CARDS.flatMap((c) => c.decls.map((d) => d.coq))).size;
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
    `<h1>SBP — Sign By Position</h1>` +
    `<p class="lead"><strong>Sign By Position</strong> is a single structural feature on plain integers: placing a virtual half-integer mirror between adjacent codes so position carries sign, magnitude, and order—and bitwise <code>~x</code> is exact reflection.</p>` +
    `<figure class="sbp-hero-fig">${svgSbpLine()}` +
    `<figcaption><strong>Figure 1.</strong> One fixed-width W-bit word (<code>H = 2^(W−1)</code>, <code>F = 2^W</code>). Bitwise complement <code>~x = F − 1 − x</code> swaps negative and positive mirror partners and <code>−∞ ↔ +∞</code> while fixing the two unsigned sentinels <code>0</code> and <code>NaN</code>. One displacement carries both offset (linear) and geometric (log) readings.</figcaption>` +
    `</figure>` +
    `<h2>What Sign By Position Enables Plain Integers to Become</h2>` +
    `<div class="sbp-fig-grid">` +
    `<figure class="sbp-mini-fig">${svgLogRebase()}<figcaption><strong>Log &amp; rebase.</strong> Multiplicative spacing removes subnormals; <code>~r</code> inverts magnitude and <code>~β</code> inverts the log base.</figcaption></figure>` +
    `<figure class="sbp-mini-fig">${svgComplexSpiral()}<figcaption><strong>Complex spiral.</strong> One 1D integer covers $\\mathbb{C} \\setminus \\{0\\}$ with exact <code>1/z</code> via <code>~w</code> and 1-bit Gray steps.</figcaption></figure>` +
    `<figure class="sbp-mini-fig">${svgCylinderStack()}<figcaption><strong>Composition.</strong> Mirrored 1D lines stack into cylinders and half-space polyhedra with shared symmetries.</figcaption></figure>` +
    `</div>` +
    `<div class="nl-list">${nlRows}</div>` +
    `<p>Everything on this site grows out of that integer feature: the multi-language 4–64-bit <strong>SDK</strong> executes SBP natively with zero floats inside the boundary, the <strong>Analytic Engine</strong> stacks the lines into cylinders and polyhedra and mechanically audits every theorem in Rocq/Coq&nbsp;9.1.1 (<code>Print Assumptions</code>), and <strong>Publications</strong> collects the monographs, statement cards, and interactive workbooks.</p>` +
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
  math(host);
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
