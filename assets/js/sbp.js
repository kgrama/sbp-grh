// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Home (landing) view and the SBP tab: P00 core foundations and the explainer cards.
import {
  $, DATA, EXPLAINERS, STATUS,
  esc, math, modLink, noteBlock, page, prose
} from "./core.js";
import { coqDeclBlock, svgMarkerDefs } from "./components.js";
import { d3LayerOf } from "./engine3d.js";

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

/* Interactive SBP Number Line Explorer (Linear / Log / Polar x 4 ops) */
const NL_MODES = [
  { id: "linear", label: "Linear", ops: [
    { id: "add", label: "Add (A + B)" },
    { id: "sub", label: "Sub (A − B)" },
    { id: "mul", label: "Mul (A × B)" },
    { id: "div", label: "Div (A ÷ B)" }
  ]},
  { id: "log", label: "Log", ops: [
    { id: "mul",  label: "Mul (A × B)" },
    { id: "div",  label: "Div (A ÷ B)" },
    { id: "sum",  label: "Sum (A + B)" },
    { id: "diff", label: "Diff (A − B)" }
  ]},
  { id: "polar", label: "Polar", ops: [
    { id: "mul",  label: "Mul (A × B)" },
    { id: "div",  label: "Div (A ÷ B)" },
    { id: "add",  label: "Add (A + B)" },
    { id: "diff", label: "Diff (A − B)" }
  ]}
];

/* 8-bit SBP line constants (P00_NumberLine.v / P00C_Integers.v):
 * 0 = single zero sentinel, 1 = -inf, 2..127 = negative [-126..-1],
 * virtual mirror at 127.5, 128..253 = positive [+1..+126], 254 = +inf, 255 = NaN.
 * Multiplicative unit ONE = 192 (0xC0), Q = 16 steps per doubling (2^((m-64)/16)). */
const SBP8_HALF = 128;
const SBP8_ONE  = 192;
const SBP8_Q    = 16;

function sbp8LinVal(code) {
  if (code === 0) return 0;
  return code < SBP8_HALF ? (code - SBP8_HALF) : (code - SBP8_HALF + 1);
}

function sbp8FromLin(v) {
  if (v === 0) return { code: 0, sf: 1 };
  const av = Math.abs(v);
  let sf = 1;
  let scaled = v;
  if (av > 126) {
    sf = Math.ceil(av / 126);
    scaled = Math.round(v / sf);
    if (scaled === 0) scaled = v > 0 ? 1 : -1;
  }
  const c = scaled > 0 ? (SBP8_HALF + scaled - 1) : (SBP8_HALF + scaled);
  return { code: Math.max(2, Math.min(253, c)), sf };
}

function sbp8LogVal(code) {
  if (code === 0) return 0;
  const neg = code < SBP8_HALF;
  const posCode = neg ? (255 - code) : code;
  const mag = Math.pow(2, (posCode - SBP8_ONE) / SBP8_Q);
  return neg ? -mag : mag;
}

function sbp8FromLog(v) {
  if (!Number.isFinite(v) || Math.abs(v) < 1e-9) return { code: 0, sf: 1 };
  const neg = v < 0;
  const av = Math.abs(v);
  const rawPos = Math.round(SBP8_ONE + SBP8_Q * Math.log2(av));
  let posCode = rawPos;
  let sf = 1;
  if (rawPos > 253) {
    sf = Math.pow(2, (rawPos - 253) / SBP8_Q);
    posCode = 253;
  } else if (rawPos < 128) {
    sf = Math.pow(2, (rawPos - 128) / SBP8_Q);
    posCode = 128;
  }
  const code = neg ? (255 - posCode) : posCode;
  return { code, sf };
}

function sbp8FmtNum(x) {
  if (Math.abs(x) < 1e-9) return "0";
  const ax = Math.abs(x);
  if (ax >= 100 || Math.abs(x - Math.round(x)) < 1e-3) return String(Math.round(x));
  if (ax >= 10) return x.toFixed(2).replace(/\.?0+$/, "");
  if (ax >= 0.1) return x.toFixed(3).replace(/\.?0+$/, "");
  return x.toExponential(2);
}

function sbp8FmtSigned(x) {
  if (x === 0) return "0";
  return (x > 0 ? "+" : "−") + sbp8FmtNum(Math.abs(x));
}

function renderNlDemoSvg(mode, op, st, res) {
  const showPolar = mode === "polar";
  const xLine = (c) => {
    if (c === 0) return 38;
    const x0 = showPolar ? 88 : 112;
    const span = showPolar ? 430 : 576;
    return x0 + ((Math.max(2, Math.min(253, c)) - 2) / 251) * span;
  };
  const xMir = xLine(127.5);
  const xOne = xLine(SBP8_ONE);

  const cA = showPolar ? st.rhoA : st.cA;
  const cB = showPolar ? st.rhoB : st.cB;
  const cR = res.code;
  const xA = xLine(cA);
  const xB = xLine(cB);
  const xR = xLine(cR);
  const arcMid = (xA + xR) / 2;
  const arcY = Math.max(14, 56 - Math.min(38, Math.abs(xR - xA) * 0.16));

  let polarPanel = "";
  if (showPolar) {
    const cx = 672, cy = 78, maxR = 52;
    const rScale = (r) => Math.max(6, Math.min(maxR, 14 + 14 * Math.log2(Math.max(0.125, r) * 8) / 2.2));
    const vecEnd = (r, deg) => {
      if (r < 1e-6) return [cx, cy];
      const rad = -deg * Math.PI / 180;
      const rr = rScale(r);
      return [cx + rr * Math.cos(rad), cy + rr * Math.sin(rad)];
    };
    const [ax, ay] = vecEnd(res.rA, st.thA);
    const [bx, by] = vecEnd(res.rB, st.thB);
    const [rx, ry] = vecEnd(res.rR, res.thR);
    polarPanel =
      `<line x1="572" y1="12" x2="572" y2="142" stroke="var(--line)" stroke-width="1"/>` +
      `<text x="${cx}" y="18" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--ink)">Phase Circle (0°–360°)</text>` +
      `<circle cx="${cx}" cy="${cy}" r="${maxR}" fill="var(--page)" stroke="var(--line)" stroke-width="1.2"/>` +
      `<circle cx="${cx}" cy="${cy}" r="${rScale(1).toFixed(1)}" fill="none" stroke="var(--ink2)" stroke-width="1" stroke-dasharray="3 3"/>` +
      `<line x1="${cx - maxR}" y1="${cy}" x2="${cx + maxR}" y2="${cy}" stroke="var(--line)" stroke-width="0.9"/>` +
      `<line x1="${cx}" y1="${cy - maxR}" x2="${cx}" y2="${cy + maxR}" stroke="var(--line)" stroke-width="0.9"/>` +
      `<line x1="${cx}" y1="${cy}" x2="${ax.toFixed(1)}" y2="${ay.toFixed(1)}" stroke="var(--warn-ink, #b45309)" stroke-width="2.4"/>` +
      `<circle cx="${ax.toFixed(1)}" cy="${ay.toFixed(1)}" r="4" fill="var(--warn-ink, #b45309)"/>` +
      `<line x1="${cx}" y1="${cy}" x2="${bx.toFixed(1)}" y2="${by.toFixed(1)}" stroke="var(--cond-ink, #4f46e5)" stroke-width="2.4"/>` +
      `<circle cx="${bx.toFixed(1)}" cy="${by.toFixed(1)}" r="4" fill="var(--cond-ink, #4f46e5)"/>` +
      `<line x1="${cx}" y1="${cy}" x2="${rx.toFixed(1)}" y2="${ry.toFixed(1)}" stroke="var(--accent)" stroke-width="3"/>` +
      `<circle cx="${rx.toFixed(1)}" cy="${ry.toFixed(1)}" r="4.6" fill="var(--accent)"/>` +
      `<text x="${cx}" y="143" text-anchor="middle" font-size="9.5" fill="var(--ink2)">dashed = |z|=1 · A amber · B purple · R teal</text>`;
  }

  const barL = showPolar ? 88 : 112;
  const barW = showPolar ? 430 : 576;
  const leftW = xMir - barL;
  const rightW = (barL + barW) - xMir;
  const modeLabel = mode === "linear"
    ? "Linear reading (add/sub = shift from center; ~x = −x)"
    : (mode === "log"
      ? "Log reading (mul/div = add/sub offsets from 1; ~x flips sign)"
      : "Polar radial line (ρ around |z| = 1) + wrap-free phase angle θ");

  return `<svg viewBox="0 0 780 152" role="img" aria-label="Interactive SBP number line showing A, B, and Result">` +
    svgMarkerDefs([{ id: "nl-jump-arr", fill: "var(--accent)", size: 5.5, orient: "auto" }]) +
    `<text x="${showPolar ? 286 : 390}" y="17" text-anchor="middle" font-size="11" font-weight="700" fill="var(--ink)">${modeLabel}</text>` +
    // Zero sentinel slot
    `<rect x="18" y="64" width="40" height="28" rx="5" fill="var(--dim-bg)" stroke="var(--dim-bd)"/>` +
    `<text x="38" y="82" text-anchor="middle" font-size="11" font-weight="700" fill="var(--dim-ink)">0</text>` +
    // Main negative & positive number line bars
    `<rect x="${barL}" y="64" width="${leftW.toFixed(1)}" height="28" rx="4" fill="var(--warn-bg)" stroke="var(--warn-bd)"/>` +
    `<rect x="${xMir.toFixed(1)}" y="64" width="${rightW.toFixed(1)}" height="28" rx="4" fill="var(--accent-bg)" stroke="var(--accent-bd)"/>` +
    `<line x1="${xMir.toFixed(1)}" y1="54" x2="${xMir.toFixed(1)}" y2="104" stroke="var(--ink)" stroke-width="2" stroke-dasharray="4 3"/>` +
    `<text x="${xMir.toFixed(1)}" y="116" text-anchor="middle" font-size="9.5" font-weight="700" fill="var(--ink)">mirror</text>` +
    (mode !== "linear"
      ? `<line x1="${xOne.toFixed(1)}" y1="58" x2="${xOne.toFixed(1)}" y2="100" stroke="var(--accent)" stroke-width="1.8"/>` +
        `<text x="${xOne.toFixed(1)}" y="116" text-anchor="middle" font-size="9.5" font-weight="700" fill="var(--accent)">1 (ONE=192)</text>`
      : `<text x="${(barL + leftW / 2).toFixed(1)}" y="116" text-anchor="middle" font-size="9.5" fill="var(--warn-ink)">negative (−126 … −1)</text>` +
        `<text x="${(xMir + rightW / 2).toFixed(1)}" y="116" text-anchor="middle" font-size="9.5" fill="var(--accent)">positive (+1 … +126)</text>`) +
    // Jump arc from A -> Result
    (Math.abs(xR - xA) > 4
      ? `<path d="M ${xA.toFixed(1)} 62 Q ${arcMid.toFixed(1)} ${arcY.toFixed(1)} ${xR.toFixed(1)} 62" fill="none" stroke="var(--accent)" stroke-width="1.8" stroke-dasharray="4 3" marker-end="url(#nl-jump-arr)"/>`
      : "") +
    // Pin A (amber)
    `<circle cx="${xA.toFixed(1)}" cy="78" r="6" fill="var(--warn-ink, #b45309)" stroke="var(--page)" stroke-width="1.5"/>` +
    `<text x="${xA.toFixed(1)}" y="50" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--warn-ink, #b45309)">A</text>` +
    // Pin B (indigo/cond)
    `<circle cx="${xB.toFixed(1)}" cy="78" r="5.5" fill="var(--cond-ink, #4f46e5)" stroke="var(--page)" stroke-width="1.5"/>` +
    `<text x="${xB.toFixed(1)}" y="135" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--cond-ink, #4f46e5)">B</text>` +
    // Pin Result (teal)
    `<circle cx="${xR.toFixed(1)}" cy="78" r="7" fill="var(--accent)" stroke="var(--page)" stroke-width="2"/>` +
    `<text x="${xR.toFixed(1)}" y="37" text-anchor="middle" font-size="11" font-weight="700" fill="var(--accent)">R</text>` +
    `<text x="18" y="146" font-size="9.5" fill="var(--ink2)">slot 0 = only zero · A=${cA} · B=${cB} · R=${cR}${res.sf && res.sf !== 1 ? " (rebased)" : ""}</text>` +
    polarPanel +
    `</svg>`;
}

function computeNlDemo(mode, op, st) {
  if (mode === "linear") {
    const a = sbp8LinVal(st.cA), b = sbp8LinVal(st.cB);
    let val = 0, sym = "+", how = "";
    if (op === "add") {
      val = a + b; sym = "+";
      how = `Universal mirror add (P00F vadd): shift slot ${st.cA} (${sbp8FmtSigned(a)}) by ${sbp8FmtSigned(b)} steps on the same whole-number line.`;
    } else if (op === "sub") {
      val = a - b; sym = "−";
      const nb = 255 - st.cB;
      how = `Flip B across the mirror (~${st.cB} = ${nb} = ${sbp8FmtSigned(-b)}), then run the exact same mirror add.`;
    } else if (op === "mul") {
      val = a * b; sym = "×";
      how = `Multiply mirror distances (${sbp8FmtSigned(a)} × ${sbp8FmtSigned(b)} = ${sbp8FmtSigned(val)}) and place back on the line${Math.abs(val) > 126 ? " with automatic scale rebase (no overflow)" : ""}.`;
    } else {
      val = b === 0 ? 0 : a / b; sym = "÷";
      how = `Divide mirror distances (${sbp8FmtSigned(a)} ÷ ${sbp8FmtSigned(b)} = ${sbp8FmtSigned(val)}) and map to the nearest SBP slot (exact single 0 if quotient rounds to 0).`;
    }
    const pk = sbp8FromLin(Math.round(val));
    const eq = `${sbp8FmtSigned(a)} ${sym} ${sbp8FmtSigned(b)} = ${sbp8FmtSigned(val)}${pk.sf > 1 ? `  (auto-rebased ×${pk.sf}, slot ${pk.code})` : `  → slot ${pk.code}`}`;
    return { code: pk.code, sf: pk.sf, eq, how };
  }
  if (mode === "log") {
    const a = sbp8LogVal(st.cA), b = sbp8LogVal(st.cB);
    const posA = st.cA < SBP8_HALF ? (255 - st.cA) : st.cA;
    const posB = st.cB < SBP8_HALF ? (255 - st.cB) : st.cB;
    const offA = posA - SBP8_ONE, offB = posB - SBP8_ONE;
    let val = 0, sym = "×", how = "";
    if (op === "mul") {
      val = a * b; sym = "×";
      how = `Log multiply = pure integer addition around ONE (192): offset ${sbp8FmtSigned(offA)} + ${sbp8FmtSigned(offB)} = ${sbp8FmtSigned(offA + offB)} steps (zero multiply hardware).`;
    } else if (op === "div") {
      val = a / b; sym = "÷";
      how = `Log divide = pure integer subtraction around ONE (192): offset ${sbp8FmtSigned(offA)} − (${sbp8FmtSigned(offB)}) = ${sbp8FmtSigned(offA - offB)} steps (zero divider needed).`;
    } else if (op === "sum") {
      val = a + b; sym = "+";
      how = Math.abs(val) < 1e-9
        ? `Exact mirror cancellation (~${st.cA} = ${st.cB}): lands directly on the single zero sentinel (slot 0).`
        : `Combine both log values on the same line: ${sbp8FmtSigned(a)} + ${sbp8FmtSigned(b)} = ${sbp8FmtSigned(val)} → slot ${sbp8FromLog(val).code}.`;
    } else {
      val = a - b; sym = "−";
      const nb = 255 - st.cB;
      how = Math.abs(val) < 1e-9
        ? `Flip B across the mirror (~${st.cB} = ${nb}) → exact cancellation to single zero sentinel (slot 0).`
        : `Flip B's sign via bitwise mirror (~${st.cB} = ${nb}), then add in log space: ${sbp8FmtSigned(a)} − ${sbp8FmtSigned(b)} = ${sbp8FmtSigned(val)}.`;
    }
    const pk = sbp8FromLog(val);
    const eq = `${sbp8FmtSigned(a)} ${sym} ${sbp8FmtSigned(b)} = ${sbp8FmtSigned(val)}  → slot ${pk.code}${pk.sf !== 1 ? " (auto-rebased)" : ""}`;
    return { code: pk.code, sf: pk.sf, eq, how };
  }
  // Polar mode: (rho on radial SBP line [128..253], theta on 0..359 deg circle)
  const rA = sbp8LogVal(st.rhoA), rB = sbp8LogVal(st.rhoB);
  const radA = st.thA * Math.PI / 180, radB = st.thB * Math.PI / 180;
  let rR = 0, thR = 0, sym = "×", how = "";
  if (op === "mul") {
    rR = rA * rB;
    thR = (st.thA + st.thB) % 360;
    sym = "×";
    how = `Polar multiply = 2 whole-number adds: radial offset (${st.rhoA - SBP8_ONE} + ${st.rhoB - SBP8_ONE}) and wrap-free angle (${st.thA}° + ${st.thB}° = ${thR}°). Zero trig, zero multiplies.`;
  } else if (op === "div") {
    rR = rA / rB;
    thR = ((st.thA - st.thB) % 360 + 360) % 360;
    sym = "÷";
    how = `Polar divide = 2 whole-number subtracts: radial offset (${st.rhoA - SBP8_ONE} − ${st.rhoB - SBP8_ONE}) and angle (${st.thA}° − ${st.thB}° = ${thR}° mod 360°).`;
  } else if (op === "add") {
    const xr = rA * Math.cos(radA) + rB * Math.cos(radB);
    const yr = rA * Math.sin(radA) + rB * Math.sin(radB);
    rR = Math.hypot(xr, yr);
    thR = rR < 1e-6 ? 0 : ((Math.round(Math.atan2(yr, xr) * 180 / Math.PI) % 360) + 360) % 360;
    sym = "+";
    how = rR < 1e-6
      ? `Opposite equal arrows cancel straight to the single zero sentinel (slot 0).`
      : `Vector sum in the plane lands at radius ${sbp8FmtNum(rR)} (radial slot ${sbp8FromLog(rR).code}) and angle ${thR}°.`;
  } else {
    const thNegB = (st.thB + 180) % 360;
    const xr = rA * Math.cos(radA) - rB * Math.cos(radB);
    const yr = rA * Math.sin(radA) - rB * Math.sin(radB);
    rR = Math.hypot(xr, yr);
    thR = rR < 1e-6 ? 0 : ((Math.round(Math.atan2(yr, xr) * 180 / Math.PI) % 360) + 360) % 360;
    sym = "−";
    how = rR < 1e-6
      ? `Flip B by 180° (${st.thB}° → ${thNegB}°, 1-bit MSB flip) → exact cancellation to slot 0.`
      : `Flip B by 180° (${st.thB}° → ${thNegB}°) and add vectors → radius ${sbp8FmtNum(rR)} (slot ${sbp8FromLog(rR).code}) at ${thR}°.`;
  }
  const pk = sbp8FromLog(rR);
  const eq = `${sbp8FmtNum(rA)}∠${st.thA}° ${sym} ${sbp8FmtNum(rB)}∠${st.thB}° = ${sbp8FmtNum(rR)}∠${thR}°  → ρ slot ${pk.code}${pk.sf !== 1 ? " (rebased)" : ""}`;
  return { code: pk.code, sf: pk.sf, rA, rB, rR, thR, eq, how };
}

function mountNlDemo(container) {
  if (!container) return;
  const st = {
    mode: "log",
    op: "mul",
    cA: 224,   // +4 in log (+97 in linear)
    cB: 208,   // +2 in log (+81 in linear)
    rhoA: 208, // r = 2
    thA: 45,
    rhoB: 216, // r = 2.83
    thB: 60
  };

  function wireTabList(el, onPick) {
    el.addEventListener("keydown", (e) => {
      const btns = [...el.querySelectorAll('[role="tab"]')];
      const idx = btns.indexOf(document.activeElement);
      if (idx < 0) return;
      let next = -1;
      if (e.key === "ArrowRight") next = (idx + 1) % btns.length;
      else if (e.key === "ArrowLeft") next = (idx - 1 + btns.length) % btns.length;
      else if (e.key === "Home") next = 0;
      else if (e.key === "End") next = btns.length - 1;
      if (next >= 0) {
        e.preventDefault();
        btns[next].focus();
        onPick(btns[next].dataset.id);
      }
    });
  }

  function render() {
    const modeObj = NL_MODES.find((m) => m.id === st.mode) || NL_MODES[0];
    if (!modeObj.ops.some((o) => o.id === st.op)) st.op = modeObj.ops[0].id;
    const res = computeNlDemo(st.mode, st.op, st);

    const modeTabs = NL_MODES.map((m) =>
      `<button type="button" class="sbp-nl-tab" role="tab" data-id="${m.id}" aria-selected="${m.id === st.mode}" tabindex="0">${m.label}</button>`
    ).join("");
    const opTabs = modeObj.ops.map((o) =>
      `<button type="button" class="sbp-nl-tab" role="tab" data-id="${o.id}" aria-selected="${o.id === st.op}" tabindex="0">${o.label}</button>`
    ).join("");

    let slidersHtml = "";
    if (st.mode === "polar") {
      slidersHtml =
        `<div class="sbp-nl-ctrl"><label for="nl-rhoA">A Radius (ρ) <span>r = ${sbp8FmtNum(res.rA)} (slot ${st.rhoA})</span></label>` +
        `<input id="nl-rhoA" type="range" min="128" max="253" step="1" value="${st.rhoA}"></div>` +
        `<div class="sbp-nl-ctrl"><label for="nl-thA">A Angle (θ) <span>${st.thA}°</span></label>` +
        `<input id="nl-thA" type="range" min="0" max="355" step="5" value="${st.thA}"></div>` +
        `<div class="sbp-nl-ctrl"><label for="nl-rhoB">B Radius (ρ) <span>r = ${sbp8FmtNum(res.rB)} (slot ${st.rhoB})</span></label>` +
        `<input id="nl-rhoB" type="range" min="128" max="253" step="1" value="${st.rhoB}"></div>` +
        `<div class="sbp-nl-ctrl"><label for="nl-thB">B Angle (θ) <span>${st.thB}°</span></label>` +
        `<input id="nl-thB" type="range" min="0" max="355" step="5" value="${st.thB}"></div>`;
    } else {
      const valA = st.mode === "linear" ? sbp8FmtSigned(sbp8LinVal(st.cA)) : sbp8FmtSigned(sbp8LogVal(st.cA));
      const valB = st.mode === "linear" ? sbp8FmtSigned(sbp8LinVal(st.cB)) : sbp8FmtSigned(sbp8LogVal(st.cB));
      slidersHtml =
        `<div class="sbp-nl-ctrl"><label for="nl-cA">Slider A <span>${valA} (slot ${st.cA})</span></label>` +
        `<input id="nl-cA" type="range" min="2" max="253" step="1" value="${st.cA}"></div>` +
        `<div class="sbp-nl-ctrl"><label for="nl-cB">Slider B <span>${valB} (slot ${st.cB})</span></label>` +
        `<input id="nl-cB" type="range" min="2" max="253" step="1" value="${st.cB}"></div>`;
    }

    const activeId = document.activeElement && container.contains(document.activeElement)
      ? document.activeElement.id || document.activeElement.dataset.id
      : null;
    const activeRole = document.activeElement && container.contains(document.activeElement)
      ? document.activeElement.getAttribute("role")
      : null;

    container.innerHTML =
      `<div class="sbp-nl-head">` +
      `<div class="sbp-nl-title">Try the Number Line Live (Linear · Log · Polar)</div>` +
      `<div class="sbp-nl-tabs sbp-nl-modes" role="tablist" aria-label="Number line mode">${modeTabs}</div>` +
      `</div>` +
      `<div class="sbp-nl-tabs sbp-nl-ops" role="tablist" aria-label="Operation">${opTabs}</div>` +
      `<div class="sbp-nl-viz">${renderNlDemoSvg(st.mode, st.op, st, res)}</div>` +
      `<div class="sbp-nl-sliders">${slidersHtml}</div>` +
      `<div class="sbp-nl-readout" aria-live="polite">` +
      `<div class="sbp-nl-eq">${res.eq}</div>` +
      `<div class="sbp-nl-how">${res.how}</div>` +
      `</div>`;

    const modeBar = container.querySelector(".sbp-nl-modes");
    const opBar   = container.querySelector(".sbp-nl-ops");
    modeBar.querySelectorAll('[role="tab"]').forEach((b) => {
      b.addEventListener("click", () => {
        if (st.mode === b.dataset.id) return;
        st.mode = b.dataset.id;
        if (st.mode === "linear") { st.cA = 152; st.cB = 119; }
        else if (st.mode === "log") { st.cA = 224; st.cB = 208; }
        render();
        const focused = container.querySelector(`.sbp-nl-modes [data-id="${st.mode}"]`);
        if (focused) focused.focus();
      });
    });
    opBar.querySelectorAll('[role="tab"]').forEach((b) => {
      b.addEventListener("click", () => {
        st.op = b.dataset.id;
        render();
        const focused = container.querySelector(`.sbp-nl-ops [data-id="${st.op}"]`);
        if (focused) focused.focus();
      });
    });
    wireTabList(modeBar, (id) => {
      st.mode = id;
      if (st.mode === "linear") { st.cA = 152; st.cB = 119; }
      else if (st.mode === "log") { st.cA = 224; st.cB = 208; }
      render();
      const f = container.querySelector(`.sbp-nl-modes [data-id="${st.mode}"]`);
      if (f) f.focus();
    });
    wireTabList(opBar, (id) => {
      st.op = id;
      render();
      const f = container.querySelector(`.sbp-nl-ops [data-id="${st.op}"]`);
      if (f) f.focus();
    });

    function updateFast() {
      const r2 = computeNlDemo(st.mode, st.op, st);
      container.querySelector(".sbp-nl-viz").innerHTML = renderNlDemoSvg(st.mode, st.op, st, r2);
      container.querySelector(".sbp-nl-eq").textContent = r2.eq;
      container.querySelector(".sbp-nl-how").textContent = r2.how;
      if (st.mode === "polar") {
        container.querySelector('label[for="nl-rhoA"] span').textContent = `r = ${sbp8FmtNum(r2.rA)} (slot ${st.rhoA})`;
        container.querySelector('label[for="nl-thA"] span').textContent  = `${st.thA}°`;
        container.querySelector('label[for="nl-rhoB"] span').textContent = `r = ${sbp8FmtNum(r2.rB)} (slot ${st.rhoB})`;
        container.querySelector('label[for="nl-thB"] span').textContent  = `${st.thB}°`;
      } else {
        const vA = st.mode === "linear" ? sbp8FmtSigned(sbp8LinVal(st.cA)) : sbp8FmtSigned(sbp8LogVal(st.cA));
        const vB = st.mode === "linear" ? sbp8FmtSigned(sbp8LinVal(st.cB)) : sbp8FmtSigned(sbp8LogVal(st.cB));
        container.querySelector('label[for="nl-cA"] span').textContent = `${vA} (slot ${st.cA})`;
        container.querySelector('label[for="nl-cB"] span').textContent = `${vB} (slot ${st.cB})`;
      }
    }

    const bindRange = (id, key) => {
      const inp = container.querySelector("#" + id);
      if (!inp) return;
      inp.addEventListener("input", () => {
        st[key] = Number(inp.value);
        updateFast();
      });
    };
    bindRange("nl-cA", "cA");
    bindRange("nl-cB", "cB");
    bindRange("nl-rhoA", "rhoA");
    bindRange("nl-thA", "thA");
    bindRange("nl-rhoB", "rhoB");
    bindRange("nl-thB", "thB");

    if (activeId && activeRole !== "tab") {
      const el = container.querySelector("#" + activeId);
      if (el) el.focus();
    }
  }

  render();
}

/** Landing page: crisp, zero-fluff overview of SBP, core duality, benchmarks, domains, and licensing. */
export function renderHome() {
  const kpi = (v, l, sub) => `<div class="stat"><b>${v}</b><span>${l}</span><small>${sub}</small></div>`;
  const entry = (href, t, d) => `<a class="entry" href="${href}"><h3>${t}</h3><p>${d}</p></a>`;
  const host = $("#v-home");
  host.innerHTML = `<article class="doc">` +
    `<div class="kicker">SBP · Sign By Position · Verified in Rocq 9.1.1</div>` +
    `<h1>One Integer Core for Log, Complex &amp; Polar Math.</h1>` +
    `<p class="lead">SBP replaces separate INT ALU, FPU, mul/div, and trig units with one offset-binary integer adder (4–64 bit). One bitwise flip gives negation (linear), reciprocal (log), or conjugate (polar) — compiled from Rocq 9.1.1 to Verilog RTL, Falcon-512, and 7-language SDKs.</p>` +
    `<div class="paper-acts">` +
    `<a class="pdf-go" href="sbp-finances.html">IP Economics &amp; Cost Model →</a>` +
    `<a class="paper-pill" href="sdk.html">SDK Quickstart</a>` +
    `<a class="paper-pill" href="try.html">Live Sandbox (6 × 4)</a>` +
    `</div>` +
    `<div class="scope-badge" style="margin:6px 0 12px">Eval: 30d SW / 90d RTL (separate agreement + NDA) · <strong>Patent pending</strong> · <a href="mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry">info@threetwoimc.com</a> · FPGA cells measured; ASIC PPA pending</div>` +
    `<div class="stats bench-kpis">` +
    kpi("1 Unified Core", "Replaces 4 math blocks", "INT, log, complex &amp; polar on one 4–64b adder (SBP4–64, Polar4–16)") +
    kpi("0 DSP / 0 BRAM", "Multiplier-free RTL", "2,276 FPGA cells for a 34-op RV32 ALU swap (no DSP48/BRAM)") +
    kpi("7 Languages", "Bit-exact SDK &amp; 12 KB WASM", "C, C++, Rust, Go, Java, JS, WebGPU — zero floats, zero LUTs") +
    kpi(`${DATA.modules.length} Verified Modules`, "Machine-checked in Rocq 9.1.1", "0 Admitted in engine/ — extracts to C, OCaml &amp; Verilog") +
    `</div>` +
    `<div class="box" style="margin:12px 0 16px;padding:10px 14px;font-size:13px">` +
    `<strong>Core Duality</strong> (<a href="engine/P00F_TwoReadings.v"><code>P00F_TwoReadings.v</code></a> · <a href="riscv/sbp_rtl/sbp_mirror_adder_lowered.v"><code>sbp_mirror_adder_lowered.v</code></a> · <a href="sdk/ml/sbp_ai_kernel.h"><code>sbp_ai_kernel.h</code></a>): ` +
    `<code>geo d = exp(lnB·d/Q)</code> (add = multiply, <code>~d</code> = reciprocal) &nbsp;|&nbsp; <code>off d = lnB·d/Q</code> (add = add, <code>~d</code> = negate). Arbitrary reals quantize to the grid.` +
    `</div>` +
    `<figure class="sbp-hero-fig">${svgSbpLine()}` +
    `<figcaption><strong>Figure 1.</strong> Symmetric mirror word line. Flipping every bit swaps negative and positive partners (and −∞ ↔ +∞), leaving 0 and undefined values fixed.</figcaption>` +
    `</figure>` +
    `<div id="sbp-nl-demo" class="sbp-nl-demo"></div>` +
    `<h2 id="home-benchmarks">Measured Performance (Single Laptop CPU Core — Zero Floats)</h2>` +
    `<p class="sub" style="margin:0 0 10px">Every test below runs on plain whole-number integer math (no floating-point unit or GPU), benchmarked head-to-head against PyTorch and llama.cpp on an AMD Ryzen laptop.</p>` +
    `<div class="tbl-wrap"><table><thead><tr><th>Real-World AI Workload</th><th>SBP Result</th><th>Compared Against</th><th>Why It Matters</th></tr></thead><tbody>` +
    `<tr><td><strong>Word-Position Tracking</strong><br><small style="color:var(--ink2)">Rotary attention in LLMs</small></td><td><strong>76× – 153× faster</strong></td><td>PyTorch</td><td>Angles wrap cleanly as whole numbers with zero drift</td></tr>` +
    `<tr><td><strong>Next-Word Probability Scoring</strong><br><small style="color:var(--ink2)">Softmax over token scores</small></td><td><strong>2.5× – 2.7× faster</strong></td><td>llama.cpp &amp; PyTorch</td><td>Pure whole-number math — no lookup tables or floats</td></tr>` +
    `<tr><td><strong>Neural Layer Activations</strong><br><small style="color:var(--ink2)">Non-linear gating (SiLU)</small></td><td><strong>1.6× – 4.8× faster</strong></td><td>llama.cpp &amp; PyTorch</td><td>Runs without floating-point hardware</td></tr>` +
    `<tr><td><strong>Packed Matrix Math (Polar Mode)</strong><br><small style="color:var(--ink2)">Log-polar multiply-accumulate</small></td><td><strong>48× – 109× faster</strong></td><td>llama.cpp &amp; PyTorch</td><td>Turns multiplies into additions in log-polar form</td></tr>` +
    `<tr><td><strong>Standard 4-Bit Matrix Math</strong><br><small style="color:var(--ink2)">Linear-domain full carry</small></td><td><strong>1.08× faster</strong> (on par)</td><td>llama.cpp 4-bit</td><td>Matches optimized 4-bit CPU kernels using zero floats</td></tr>` +
    `<tr><td><strong>Full 0.5B LLM (Qwen2.5, all 4-bit)</strong><br><small style="color:var(--ink2)">4,000-word WikiText-2 test</small></td><td><strong>3.55× smaller (265 MB)</strong><br><strong>2.9× – 6.2× faster</strong> output head</td><td>FP16 &amp; Full 4-bit head</td><td>Runs cleanly where pure 4-bit llama.cpp produces <code>NaN</code>; adaptive CNN head matches 100% of top-1 words (2,295/2,295)</td></tr>` +
    `</tbody></table></div>` +
    `<p class="legend" style="margin:6px 0 14px">Measured on 1 CPU core of an AMD Ryzen 5 PRO 5675U laptop (no GPU). <a href="sdk.html#universal-report">Full engineering benchmarks &amp; charts →</a></p>` +
    `<h2>One Core, Many Domains</h2>` +
    `<div class="tour-grid">` +
    entry("sbp-finances.html", "Silicon IP &amp; Unit Economics", "Consolidate INT ALU, FPU, mul/div, and trig into one 0-DSP core. Inspect RISC-V integration tiers, 4×4 systolic tiles, and published semiconductor IP licensing economics.") +
    entry("sdk.html", "Drop-In SDK &amp; AI Kernels", "Start in minutes with zero-dependency C/C++, Rust, Go, Java, JS, WASM &amp; WebGPU libraries, 21 AVX2/WASM integer AI headers (0.07 µs Polar RoPE, 4.5-bit Qwen2.5 runner), and FPU-free robotics.") +
    entry("try.html", "Live Browser Sandbox &amp; Labs", "Verify the arithmetic yourself with zero install: test all 6×4 operations live, run 11 float-free physics &amp; signal labs, inspect SHA-256 avalanche, and verify Falcon-512 in WASM.") +
    entry("#engine", "Machine-Checked Proofs → RTL", `Audit the full formal foundation: ${DATA.modules.length} Rocq 9.1.1 modules (0 Admitted in <code>engine/</code>) extracting directly to C, OCaml, and synthesizable Verilog, plus scoped GRH/Langlands research.`) +
    `</div>` +
    `<section id="licensing" class="split-band" aria-label="Commercial licensing and research">` +
    `<div class="split-card primary">` +
    `<div class="kicker">For Chipmakers, AI Teams &amp; Investors</div>` +
    `<h2>Evaluate &amp; License SBP</h2>` +
    `<ul>` +
    `<li><strong>Fast Technical Diligence:</strong> 30-day software or 90-day RTL evaluation package (separate eval agreement + NDA) — attach beside an existing RISC-V core or SIMD pipeline without a ground-up redesign.</li>` +
    `<li><strong>Defensible Core IP:</strong> Patent-pending arithmetic architecture backed by machine-checked proofs and synthesizable Verilog; commercial terms via email + NDA (pre-certification; <code>LICENSE.md</code> alone grants no commercial or patent rights).</li>` +
    `<li><strong>Direct Engineering Access:</strong> <a href="mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry"><strong>info@threetwoimc.com</strong></a></li>` +
    `</ul>` +
    `<div class="nc-acts"><a class="pdf-go" href="mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry">Request Eval License →</a><a class="paper-pill" href="sbp-finances.html">IP Economics</a></div>` +
    `</div>` +
    `<div class="split-card">` +
    `<div class="kicker">For External Engineers &amp; Formal Audits</div>` +
    `<h2>Audit Every Proof &amp; Benchmark</h2>` +
    `<p>Zero black boxes: <strong>${DATA.modules.length} Rocq 9.1.1 modules</strong> in <code>engine/</code> (0 <code>Admitted</code>; <code>tmp/</code> drafts separated) compile straight to OCaml, C, and Verilog, with reproducible AVX2/WASM benchmarks and bit-exact tests across 7 languages.</p>` +
    `<p class="legend">Why <code>sbp-grh</code>? The repo began as a formal GRH exploration (<code>grh-lean-map</code>, built in Rocq 9.1.1) whose balanced integer arithmetic grew into SBP; the scoped conditional GRH/Langlands proofs stay cleanly separated in the Research track.</p>` +
    `<div class="nc-acts"><a class="paper-pill" href="#engine">Explore Proof Map</a><a class="paper-pill" href="mailto:info@threetwoimc.com?subject=SBP%20Research%20Inquiry">Research Contact</a></div>` +
    `</div>` +
    `</section>` +
    `</article>`;
  mountNlDemo(host.querySelector("#sbp-nl-demo"));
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
      ["Why it matters", "Removes trig lookup tables, wrap-around branches, and silent overflow."]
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
    `<div style="${cardStyle}"><h3 style="${cardH}">Consolidate Four Math Units Into One</h3><p style="${cardP}">Replace separate INT ALU, FPU, multiplier/divider, and trig lookup tables with one offset-binary adder — shrinking area, power, and verification surface while eliminating −0, subnormal cliffs, and silent overflow.</p></div>` +
    `<div style="${cardStyle}"><h3 style="${cardH}">Bit-Exact Across 7 Languages &amp; Silicon</h3><p style="${cardP}">Every core identity is machine-checked in Rocq 9.1.1 and verified bit-for-bit across C, C++, Rust, Go, Java, JS/WASM, and WebGPU, alongside simulated RV32 RTL and 4×4 systolic tiles.</p></div>` +
    `<div style="${cardStyle}"><h3 style="${cardH}">De-Risked Incremental Adoption</h3><p style="${cardP}">Start today in pure software with zero-dependency C11/SIMD headers, validate against existing workloads, then adopt a RISC-V sidecar coprocessor, combinational ALU swap, or full SBP core.</p></div>` +
    `<div style="${cardStyle}"><h3 style="${cardH}">Transparent Technical Diligence</h3><p style="${cardP}">Every proof, Verilog testbench, benchmark harness, and multi-language SDK ships in one repository so external engineers and investors can audit and reproduce every claim locally.</p></div>` +
    `</div>` +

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

    `<h2 id="lesson-1">1. Order Gives Sign (No Extra Flag, No Duplicate Zero)</h2>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch">Instead of spending an extra flag on every number to track plus or minus, SBP arranges values symmetrically around a fixed center point. Every positive value pairs with a matching negative value across that center — removing duplicate zero values and letting addition and subtraction share the exact same stepping path.</p>` +
    `<div class="summary-chart">${svgRulerMirror()}</div>` +

    `<h2>2. Log-Domain Addition Replaces Multiplication</h2>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch">When numbers are spaced by equal growth steps around 1, multiplying two values simplifies to adding their positions. That replaces wide, power-hungry multiplier circuits with simple whole-number adders — cutting chip area, delay, and energy per calculation.</p>` +
    `<div class="summary-chart">${svgDoublingRuler()}</div>` +

    `<h2>3. Bitwise Reflection Replaces Reciprocal Division</h2>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch">Flipping a number across the center gives its reciprocal (<code>1 ÷ x</code>) in one instant inversion — no lookup tables and no slow multi-step divider delays. General division becomes a simple subtraction of positions on the very same adder.</p>` +

    `<h2>4. Explicit Rebase Eliminates Silent Underflow</h2>` +
    `<p style="font-size:15px;line-height:1.6;max-width:72ch">When a calculation grows larger than a single number slot can hold, SBP does not break, crash to infinity, or silently drop to zero. It automatically steps up its scale counter and keeps every answer valid, exact, and easy to audit.</p>` +
    `<div class="summary-chart">${svgNotebookTrick()}</div>` +

    `<h2 id="range-vs-prec">5. Polar Composition &amp; Adjustable Bitwidth</h2>` +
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
