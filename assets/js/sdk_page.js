/*
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
import * as sbp from "../../sdk/js/sbp.js";
import { loadSbpWasm } from "../../sdk/wasm/sbp_wasm.js";
import { runRocqVectorSuite } from "../../sdk/js/test_sbp.mjs";
import { runBerkeleySuite } from "../../sdk/test_berkeley.mjs";
import { runDynamicRangeSuite } from "../../sdk/test_dynamic_range.mjs";
import { runWasmSuite } from "../../sdk/wasm/test_wasm.mjs";
import { runSbpVsBf16F16Suite } from "../../sdk/test_sbp_vs_bf16_f16.mjs";
import { initLightbox } from "./lightbox.js";

const SENTINEL_LABELS = Object.freeze({
  zero: "0",
  neg_inf: "-∞",
  pos_inf: "+∞",
  nan: "NaN",
});

const hex = (v, width) => "0x" + v.toString(16).toUpperCase().padStart(Math.ceil(width / 4), "0");

function parseWord(s, mask) {
  const t = s.trim();
  if (!t) return 0n;
  const n = BigInt(t);
  if (n < 0n) throw new Error(`Enter an unsigned SBP word code in [0, 0x${mask.toString(16).toUpperCase()}]`);
  return n & mask;
}

function fmtWord(fmt, w, mode) {
  const cls = sbp.classify(fmt, w);
  if (cls in SENTINEL_LABELS) return SENTINEL_LABELS[cls];
  if (mode === "off") {
    const lin = sbp.sbpLinearOffset(fmt, w, fmt.base.lnBase);
    return `${lin >= 0 ? "+" : ""}${lin.toPrecision(7)}`;
  }
  const sign = cls === "finite_neg" ? "-" : "+";
  const log10 = sbp.sbpLog10(fmt, w, fmt.base.lnBase);
  if (Math.abs(log10) <= 300) {
    const v = sbp.sbpToDouble(fmt, w, fmt.base.lnBase);
    if (Number.isFinite(v) && v !== 0) return (v > 0 ? "+" : "") + v.toPrecision(7);
  }
  return `${sign}10^(${log10 >= 0 ? "+" : ""}${log10.toFixed(4)})`;
}

const fmtGeo = (fmt, w) => fmtWord(fmt, w, "geo");
const fmtOff = (fmt, w) => fmtWord(fmt, w, "off");

function rebBadge(res) {
  return res.rebased ? ` <span class="badge-reb">rebased ×${res.scaleFactor} (${res.fmt.base.name})</span>` : "";
}

function renderKvGrid(el, entries) {
  el.innerHTML = entries
    .map(([k, v]) => `<div class="kv"><div class="k">${k}</div><div class="v">${v}</div></div>`)
    .join("");
}

function initSidebar() {
  const secs = [...document.querySelectorAll("main > section.panel[id]")];
  const nav = document.getElementById("side-nav");
  nav.innerHTML = '<div class="side-h">SDK</div>' + secs.map((s) => `<a href="#${s.id}">${s.dataset.title}</a>`).join("");
  function show() {
    const id = location.hash.slice(1);
    const cur = secs.find((s) => s.id === id) || secs[0];
    secs.forEach((s) => { s.hidden = s !== cur; });
    nav.querySelectorAll("a").forEach((a) => {
      if (a.getAttribute("href") === "#" + cur.id) a.setAttribute("aria-current", "true");
      else a.removeAttribute("aria-current");
    });
    window.scrollTo(0, 0);
  }
  window.addEventListener("hashchange", show);
  show();
}

function populatePresetTable() {
  const tbody = document.getElementById("preset-tbody");
  for (const name of Object.keys(sbp.PRESETS)) {
    const f = sbp.makeFormat(name);
    const tr = document.createElement("tr");
    tr.innerHTML = `<td><strong>${f.name}</strong></td><td>${f.idxBits}:${f.linBits}</td>` +
      `<td><code>${hex(f.msb, f.width)}</code></td>` +
      `<td><code>${hex(f.one, f.width)}</code></td>` +
      `<td><code>${hex(f.negOne, f.width)}</code></td>` +
      `<td><code>0</code>, <code>1</code>, <code>${hex(f.posInf, f.width)}</code>, <code>${hex(f.nan, f.width)}</code></td>`;
    tbody.appendChild(tr);
  }
}

function initPlayground() {
  const presetEl = document.getElementById("pg-preset");
  const baseEl = document.getElementById("pg-base");
  const aEl = document.getElementById("pg-a");
  const bEl = document.getElementById("pg-b");
  const outEl = document.getElementById("pg-out");

  function runPlayground() {
    try {
      const baseObj = sbp.BASES[baseEl.value] || sbp.BASES.E;
      const f = sbp.makeFormat(presetEl.value, baseObj);
      const a = parseWord(aEl.value, f.mask);
      const b = parseWord(bEl.value, f.mask);

      const negA = sbp.sbpNeg(f, a);
      const rMul = sbp.unitMul(f, a, b);
      const rDiv = sbp.unitDiv(f, a, b);
      const rRec = sbp.unitRecip(f, a);
      const rOAdd = sbp.logOffsetAdd(f, a, b);
      const rOSub = sbp.logOffsetSub(f, a, b);

      const log10A = sbp.sbpLog10(f, a, baseObj.lnBase);
      let ieeeDesc;
      if (sbp.isSentinel(f, a) || Math.abs(log10A) <= 307.6) {
        const f64Val = sbp.sbpToDouble(f, a, baseObj.lnBase);
        const rt = sbp.doubleToSbp(f, f64Val, baseObj.lnBase);
        ieeeDesc = `${Number.isFinite(f64Val) ? f64Val.toPrecision(8) : String(f64Val)} → ${hex(rt, f.width)}`;
      } else {
        ieeeDesc = `${fmtGeo(f, a)} (exceeds IEEE f64 10^±308; exact in ${f.name})`;
      }
      const f32e = sbp.makeFormat("SBP32", sbp.BASES.E);
      const conv32 = sbp.convertFormat(f, f32e, a);

      renderKvGrid(outEl, [
        ["Format / Base", `${f.name} (${f.idxBits}:${f.linBits}) · base=${baseObj.name} (lnB=${baseObj.lnBase.toFixed(6)})`],
        ["Word A (geo / off)", `${hex(a, f.width)} · ${sbp.classify(f, a)} (${sbp.wordIdx(f, a)}:${sbp.wordLin(f, a)})<br>geo=${fmtGeo(f, a)} · off=${fmtOff(f, a)}`],
        ["Word B (geo / off)", `${hex(b, f.width)} · ${sbp.classify(f, b)} (${sbp.wordIdx(f, b)}:${sbp.wordLin(f, b)})<br>geo=${fmtGeo(f, b)} · off=${fmtOff(f, b)}`],
        ["sbpNeg(A) [P00]", `${hex(negA, f.width)} · geo=${fmtGeo(f, negA)} · off=${fmtOff(f, negA)}`],
        ["unitMul(A, B) [mirror=1.0]", `${hex(rMul.word, f.width)}${rebBadge(rMul)}<br>geo=${fmtGeo(rMul.fmt, rMul.word)}`],
        ["unitDiv(A, B) [mirror=1.0]", `${hex(rDiv.word, f.width)}${rebBadge(rDiv)}<br>geo=${fmtGeo(rDiv.fmt, rDiv.word)}`],
        ["unitRecip(A) [mirror=1.0]", `${hex(rRec.word, f.width)}${rebBadge(rRec)}<br>geo=${fmtGeo(rRec.fmt, rRec.word)}`],
        ["logOffsetAdd(A, B) [P00F vadd]", `${hex(rOAdd.word, f.width)}${rebBadge(rOAdd)}<br>off=${fmtOff(rOAdd.fmt, rOAdd.word)}`],
        ["logOffsetSub(A, B) [P00F vadd]", `${hex(rOSub.word, f.width)}${rebBadge(rOSub)}<br>off=${fmtOff(rOSub.fmt, rOSub.word)}`],
        ["kleinMirror(A) [N01 Z₂×Z₂]", `~sign=${hex(sbp.kleinMirror(f, a, true, false), f.width)} · ~mult=${hex(sbp.kleinMirror(f, a, false, true), f.width)} · ~msb=${hex(sbp.kleinMirror(f, a, true, true), f.width)}`],
        ["grayEncode(A) / roundtrip [N04]", `${hex(sbp.grayEncode(a), f.width)} → ${hex(sbp.grayDecode(sbp.grayEncode(a)), f.width)}`],
        [`IEEE 754 f64(A) (base ${baseObj.name})`, ieeeDesc],
        ["Convert A → SBP32 (base e)", `${hex(conv32, 32)} · geo=${fmtGeo(f32e, conv32)}`],
      ]);
    } catch (err) {
      renderKvGrid(outEl, [["Error", err.message]]);
    }
  }

  presetEl.addEventListener("change", () => {
    const f = sbp.makeFormat(presetEl.value);
    aEl.value = hex(f.one + 1n, f.width);
    bEl.value = hex(f.largestPos > f.one + 1n ? f.one + 2n : f.one, f.width);
    runPlayground();
  });
  baseEl.addEventListener("change", runPlayground);
  document.getElementById("pg-run").addEventListener("click", runPlayground);
  runPlayground();
}

function initCodeBrowser() {
  const codeView = document.getElementById("code-view");
  const cache = new Map();
  let activeCode = "";

  async function loadCode(src) {
    if (!cache.has(src)) {
      const r = await fetch(src);
      cache.set(src, r.ok ? await r.text() : `Failed to load ${src}`);
    }
    activeCode = cache.get(src);
    codeView.textContent = activeCode;
  }

  document.getElementById("code-tabs").addEventListener("click", (e) => {
    const btn = e.target.closest("button");
    if (!btn) return;
    if (btn.id === "copy-btn") {
      navigator.clipboard?.writeText(activeCode);
      btn.textContent = "Copied!";
      setTimeout(() => { btn.textContent = "Copy Active File"; }, 1200);
      return;
    }
    if (btn.dataset.src) {
      document.querySelectorAll("#code-tabs button[data-src]").forEach((b) => b.classList.toggle("active", b === btn));
      loadCode(btn.dataset.src);
    }
  });

  loadCode("sdk/js/sbp.js");
}

const CORDIC_POW2 = Float64Array.from({ length: 16 }, (_, i) => Math.pow(2, -i));
const CORDIC_ATAN = Float64Array.from({ length: 16 }, (_, i) => Math.atan(CORDIC_POW2[i]));
const CORDIC_K = 0.6072529350088812;

function cordicRotate(x, y, z) {
  for (let i = 0; i < 16; i++) {
    const s = CORDIC_POW2[i];
    if (z >= 0) {
      const nx = x - y * s; y = y + x * s; x = nx; z -= CORDIC_ATAN[i];
    } else {
      const nx = x + y * s; y = y - x * s; x = nx; z += CORDIC_ATAN[i];
    }
  }
  return [x * CORDIC_K, y * CORDIC_K];
}

function cordicVectorMag(x, y) {
  let ax = Math.abs(x), ay = Math.abs(y), ang = 0;
  for (let i = 0; i < 16; i++) {
    const s = CORDIC_POW2[i];
    if (ay >= 0) {
      const nx = ax + ay * s; ay = ay - ax * s; ax = nx; ang += CORDIC_ATAN[i];
    } else {
      const nx = ax - ay * s; ay = ay + ax * s; ax = nx; ang -= CORDIC_ATAN[i];
    }
  }
  return [ax * CORDIC_K, ang];
}

function runBenchmark() {
  const benchOut = document.getElementById("bench-out");
  const N = 100000;

  let t0 = performance.now();
  let pr = 0x8004, pt = 0x1234;
  for (let i = 0; i < N; i++) {
    pr = (pr + 0x8003 - 0x8000) & 0xFFFF;
    pt = (pt + 0x0105) & 0xFFFF;
    pr = (pr - 0x8001 + 0x8000) & 0xFFFF;
    pt = (pt - 0x0055) & 0xFFFF;
    pt = (pt + 0x4000) & 0xFFFF;
    pt = (-pt) & 0xFFFF;
    pr = (0x10000 - pr) & 0xFFFF;
    pt = (-pt) & 0xFFFF;
  }
  const tNative = performance.now() - t0;

  const wMul = sbp.polarPack(16, 16, 0x8003n, 0x0105n);
  const wDiv = sbp.polarPack(16, 16, 0x8001n, 0x0055n);
  let wBig = sbp.polarPack(16, 16, 0x8004n, 0x1234n);
  t0 = performance.now();
  for (let i = 0; i < N; i++) {
    wBig = sbp.polarMul(16, 16, wBig, wMul);
    wBig = sbp.polarDiv(16, 16, wBig, wDiv);
    wBig = sbp.polarRot90(16, 16, wBig);
    wBig = sbp.polarConj(16, 16, wBig);
    wBig = sbp.polarRecip(16, 16, wBig);
  }
  const tBigInt = performance.now() - t0;

  t0 = performance.now();
  let cx = 1.01, cy = 0.25;
  for (let i = 0; i < N; i++) {
    [cx, cy] = cordicRotate(cx * 1.001, cy * 1.001, 0.04);
    const [rMag, rAng] = cordicVectorMag(cx, cy);
    [cx, cy] = cordicRotate(rMag / 1.001, 0.0, rAng - 0.01);
    const rx = -cy; cy = cx; cx = rx;
    cy = -cy;
    const invR = 1.0 / Math.max(rMag, 1e-12);
    cx *= invR; cy = -cy * invR;
  }
  const tCordic = performance.now() - t0;

  t0 = performance.now();
  let re = 1.01, im = 0.25;
  const mr = 0.9992, mi = 0.0399, dr = 0.99995, di = 0.00999;
  for (let i = 0; i < N; i++) {
    const nr = re * mr - im * mi;
    const ni = re * mi + im * mr;
    const dDen = dr * dr + di * di;
    re = (nr * dr + ni * di) / dDen;
    im = (ni * dr - nr * di) / dDen;
    const tmp = -im; im = re; re = tmp;
    im = -im;
    const rDen = re * re + im * im + 1e-30;
    re = re / rDen;
    im = -im / rDen;
  }
  const tStd = performance.now() - t0;

  const totalOps = N * 5;
  renderKvGrid(benchOut, [
    ["1. SBP Polar 32-bit Native (u32, 500k ops)", `${tNative.toFixed(2)} ms (${Math.round(totalOps / Math.max(tNative / 1000, 1e-6)).toLocaleString()} ops/s) · word=${hex((BigInt(pr) << 16n) | BigInt(pt), 32)}`],
    ["2. SBP Polar sbp.js BigInt API (500k ops)", `${tBigInt.toFixed(2)} ms · exact match=${((BigInt(pr) << 16n) | BigInt(pt)) === wBig}`],
    ["3. Precomputed 16-iter CORDIC (500k ops)", `${tCordic.toFixed(2)} ms (${(tCordic / Math.max(tNative, 0.05)).toFixed(1)}× slower than 32-bit SBP Polar) · re=${cx.toFixed(4)}`],
    ["4. Std Complex IEEE f64 (500k ops)", `${tStd.toFixed(2)} ms (${(tStd / Math.max(tNative, 0.05)).toFixed(1)}× slower than 32-bit SBP Polar) · re=${re.toFixed(4)}`],
  ]);
}

function initSuites() {
  const suiteOut = document.getElementById("suite-out");
  const rocqBtn = document.getElementById("run-rocq-suite");
  const rocqCountEl = document.getElementById("rocq-vec-count");
  const suiteResults = new Map();
  let vectorsPromise = null;

  const renderSuiteOut = () => renderKvGrid(suiteOut, [...suiteResults.entries()]);

  function updateRocqCountLabel(checks) {
    if (rocqCountEl) rocqCountEl.textContent = String(checks);
    if (rocqBtn) rocqBtn.textContent = `1. Rocq 9.1.1 Vectors (${checks} checks)`;
  }

  function getVectors() {
    if (!vectorsPromise) {
      vectorsPromise = fetch("sdk/vectors.json").then((r) => {
        if (!r.ok) throw new Error(`Failed to fetch sdk/vectors.json (${r.status})`);
        return r.json();
      });
    }
    return vectorsPromise;
  }

  async function runRocqSuiteUi() {
    const t0 = performance.now();
    try {
      const vecs = await getVectors();
      const res = runRocqVectorSuite(vecs);
      updateRocqCountLabel(res.checks);
      suiteResults.set("1. Rocq 9.1.1 Vectors", `PASS (${res.checks} checks across ${res.groups} proof groups in ${(performance.now() - t0).toFixed(2)} ms)`);
    } catch (err) {
      suiteResults.set("1. Rocq 9.1.1 Vectors", `FAIL: ${err.message}`);
    }
    renderSuiteOut();
  }

  function runBerkeleySuiteUi() {
    const t0 = performance.now();
    try {
      const checks = runBerkeleySuite();
      suiteResults.set("2. Berkeley Accuracy & 32–64b Sweep", `PASS (${checks} half-ULP checks across 7 presets, 13 bases & 49 pairs in ${(performance.now() - t0).toFixed(2)} ms)`);
    } catch (err) {
      suiteResults.set("2. Berkeley Accuracy & 32–64b Sweep", `FAIL: ${err.message}`);
    }
    renderSuiteOut();
  }

  function runDynamicRangeSuiteUi() {
    const t0 = performance.now();
    try {
      const res = runDynamicRangeSuite();
      suiteResults.set("3. Dynamic Range & BigInt (0 floats)", `PASS (${res.checks} exact BigInt checks, SBP4–SBP64 uniform step = one+1 in ${(performance.now() - t0).toFixed(2)} ms)`);
    } catch (err) {
      suiteResults.set("3. Dynamic Range & BigInt (0 floats)", `FAIL: ${err.message}`);
    }
    renderSuiteOut();
  }

  function runComparatorSuiteUi() {
    const t0 = performance.now();
    try {
      const res = runSbpVsBf16F16Suite();
      const se = res.normalStats.e, s2 = res.normalStats["2"];
      const sub2 = res.subnormalStats["2"];
      const ch2 = res.chainedStats["2"];
      suiteResults.set(
        "6. SBP4/8/16 vs BF16 & F16 (SBP-Native)",
        `PASS (${res.assertions} checks, 0 floats in SBP, ${(performance.now() - t0).toFixed(2)} ms)<br>` +
        `Base e max SBP64-ULP: SBP16=${se.SBP16.maxErr} &lt; F16=${se.F16.maxErr} &lt; BF16=${se.BF16.maxErr} · SBP8=${se.SBP8.maxErr}<br>` +
        `Base 2 max SBP64-ULP: SBP16=${s2.SBP16.maxErr} &lt; F16=${s2.F16.maxErr} &lt; BF16=${s2.BF16.maxErr} · 24-op chained SBP16=${ch2.SBP16.err64} vs F16=${ch2.F16.err64} vs BF16=${ch2.BF16.err64} (SBP 0-ULP drift)<br>` +
        `F16 subnormal cliff [1e-6, 5e-5] (base 2^3): SBP16=${sub2.SBP16.maxErr} vs F16=${sub2.F16.maxErr} vs BF16=${sub2.BF16.maxErr}`
      );
    } catch (err) {
      suiteResults.set("6. SBP4/8/16 vs BF16 & F16 (SBP-Native)", `FAIL: ${err.message}`);
    }
    renderSuiteOut();
  }

  async function runWasmSuiteUi() {
    const t0 = performance.now();
    try {
      const [wasm, vecs] = await Promise.all([loadSbpWasm("./sdk/wasm/sbp.wasm"), getVectors()]);
      const res = runWasmSuite(wasm, vecs);
      suiteResults.set("5. Live WASM Conformance (sbp.wasm)", `PASS (${res.totalChecks} checks (${res.vecChecks} Rocq vectors), 4/8/16/32-bit, 0 imports, 0 IEEE floats in ${(performance.now() - t0).toFixed(2)} ms)`);
    } catch (err) {
      suiteResults.set("5. Live WASM Conformance (sbp.wasm)", `FAIL: ${err.message}`);
    }
    renderSuiteOut();
  }

  rocqBtn.addEventListener("click", runRocqSuiteUi);
  document.getElementById("run-berkeley-suite").addEventListener("click", runBerkeleySuiteUi);
  document.getElementById("run-dr-suite").addEventListener("click", runDynamicRangeSuiteUi);
  document.getElementById("run-polar-bench-top").addEventListener("click", () => {
    runBenchmark();
    suiteResults.set("4. Polar vs CORDIC vs Std Complex", "Completed — see Section 6 below");
    renderSuiteOut();
  });
  document.getElementById("run-wasm-suite").addEventListener("click", runWasmSuiteUi);
  document.getElementById("run-cmp-suite").addEventListener("click", runComparatorSuiteUi);
  document.getElementById("run-all-suites").addEventListener("click", async () => {
    await runRocqSuiteUi();
    runBerkeleySuiteUi();
    runDynamicRangeSuiteUi();
    runBenchmark();
    suiteResults.set("4. Polar vs CORDIC vs Std Complex", "Completed — see Section 6 below");
    await runWasmSuiteUi();
    runComparatorSuiteUi();
    renderSuiteOut();
  });

  // Populate live Rocq vector count without failing offline
  getVectors().then((vecs) => updateRocqCountLabel(runRocqVectorSuite(vecs).checks)).catch(() => {});
}

initSidebar();
populatePresetTable();
initPlayground();
initCodeBrowser();
document.getElementById("bench-run").addEventListener("click", runBenchmark);
initSuites();
initLightbox();
