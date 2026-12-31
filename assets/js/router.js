// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Hash routes (#tab/view/arg), top bar state and the left sidebar.
import { $, esc } from "./core.js";
import { P00_ID, renderSbp, sbpEntries } from "./sbp.js";
import { PAPER_CATALOG, PAPER_GROUPS, pubId, pubShort, renderPub } from "./pubs.js";
import { showMod } from "./views.js";
import { d3State } from "./engine3d.js";
import { ENG, engineShow } from "./engine.js";

// Old single-page tab hashes mapped to the new routes.
const LEGACY = { fractal: "engine/fractal", statements: "engine/fractal", "3dview": "engine/fractal",
  decls: "engine/decls", modules: "engine/modules", monographs: "pubs", openai: "pubs/openai", anthropic: "pubs/anthropic" };

const ROUTE = { tab: "home", view: "", arg: "" };

/** Parse a hash into { tab, view, arg }, applying legacy names and tab defaults. */
export function routeParse(hash) {
  let h = decodeURIComponent((hash || "").replace(/^#/, ""));
  const [head, ...tail] = h.split("/");
  if (head === "licensing") return { tab: "home", view: "licensing", arg: "" };
  if (LEGACY[head]) h = [LEGACY[head], ...tail].join("/");
  const parts = h.split("/");
  const tab = ["home", "sbp", "sim", "sim-domains", "arduino", "crypto", "hpc", "microcode", "riscv", "llm", "ai-demo", "engine", "pubs", "help"].includes(parts[0]) ? parts[0] : "home";
  let view = parts[1] || "", arg = parts.slice(2).join("/");
  if (tab === "sbp" && !view) view = P00_ID;
  if (tab === "engine" && !["fractal", "decls", "modules"].includes(view)) { arg = ""; view = "fractal"; }
  if (tab === "pubs" && !view) view = "catalog";
  return { tab, view, arg };
}

/** Record the current engine sub-route in the URL without adding history. */
export function routeNote(path) {
  if (ROUTE.tab !== "engine" || ROUTE.view !== "fractal") return;
  const h = "#engine/" + path.replace(/^engine\//, "");
  if (location.hash === h) return;
  try { history.replaceState(null, "", h); } catch (_e) { /* file:// pages may refuse history updates */ }
}

function sideLink(href, num, label, on) {
  return `<a href="${href}"${on ? ' aria-current="true"' : ""}>${num ? `<span class="num">${esc(num)}</span>` : ""}${esc(label)}</a>`;
}

function sideNav(r) {
  if (r.tab === "sbp") {
    return `<div class="side-h">SBP</div>` + sbpEntries().map((e) => sideLink("#sbp/" + e.id, e.num, e.label, r.view === e.id)).join("");
  }
  if (r.tab === "sim-domains") {
    return `<div class="side-h">Physics Labs</div>` +
      sideLink("#sim-domains/protostar", "", "1. Baby Star Collapse", !r.view || r.view === "protostar") +
      sideLink("#sim-domains/fusion-field", "", "2. Fusion Donut (W7-X)", r.view === "fusion-field") +
      `<div class="side-h">Chemistry Labs</div>` +
      sideLink("#sim-domains/chem-kinetics", "", "3. Chain Reaction", r.view === "chem-kinetics") +
      sideLink("#sim-domains/chem-reactor", "", "4. Pattern Dish", r.view === "chem-reactor") +
      sideLink("#sim-domains/chem-quantum", "", "5. Quantum Wave", r.view === "chem-quantum") +
      sideLink("#sim-domains/chem-md", "", "6. Bouncing Atoms", r.view === "chem-md") +
      sideLink("#sim-domains/chem-eq", "", "7. Acid &amp; Enzymes", r.view === "chem-eq") +
      `<div class="side-h">Biology Labs</div>` +
      sideLink("#sim-domains/alphafold", "", "8. AlphaFold × AlphaSeq", r.view === "alphafold") +
      `<div class="side-h">Fluids &amp; Gravity</div>` +
      sideLink("#sim-domains/fluid-flow", "", "9. Fluid Flow Tunnel", r.view === "fluid-flow") +
      sideLink("#sim-domains/kerr-nbody", "", "10. Spinning Black Hole (9 Bodies)", r.view === "kerr-nbody") +
      sideLink("#sim-domains/condensate", "", "11. Quantum Liquid (Condensate)", r.view === "condensate");
  }
  if (r.tab === "arduino") {
    return `<div class="side-h">Microcontroller</div>` +
      sideLink("#arduino/arm2", "", "1. 2-Link Planar Arm", !r.view || r.view === "arm2") +
      sideLink("#arduino/dual-scara", "", "2. Dual-Arm SCARA", r.view === "dual-scara") +
      sideLink("#arduino/delta", "", "3. 3-DOF Parallel Delta", r.view === "delta") +
      sideLink("#arduino/quadcopter", "", "4. Quadcopter Controller", r.view === "quadcopter") +
      sideLink("#arduino/piezo-control", "", "5. Piezo Actuator Control", r.view === "piezo-control") +
      sideLink("#arduino/pll-sync", "", "6. PLL Clock Sync", r.view === "pll-sync") +
      sideLink("#arduino/foc-motor", "", "7. BLDC FOC Motor", r.view === "foc-motor") +
      sideLink("#arduino/singularities", "", "8. Virtual Singularities", r.view === "singularities") +
      sideLink("#arduino/why-sbp", "", "9. Offset-Int Architecture", r.view === "why-sbp") +
      sideLink("#arduino/boards", "", "10. Supported Boards & SBCs", r.view === "boards") +
      sideLink("#arduino/benchmarks", "", "11. Verified Host Metrics", r.view === "benchmarks") +
      sideLink("#arduino/polar-vs-cart", "", "12. Native Polar vs Bridge", r.view === "polar-vs-cart") +
      sideLink("#arduino/sketch", "", "13. MCU / SBC Quickstart", r.view === "sketch");
  }
  if (r.tab === "crypto") {
    return `<div class="side-h">Cryptography</div>` +
      sideLink("#crypto/sha256-pde", "", "1. Secret Fingerprint (SHA-256)", !r.view || r.view === "sha256-pde") +
      sideLink("#crypto/falcon-pq", "", "2. Unforgeable Seal (Falcon)", r.view === "falcon-pq") +
      sideLink("#crypto/ml-kem", "", "3. Shared Secret (ML-KEM)", r.view === "ml-kem");
  }
  if (r.tab === "hpc") {
    return `<div class="side-h">HPC &amp; Accelerators</div>` +
      sideLink("#hpc/live-tile", "", "1. Live 32×32 Tile", !r.view || r.view === "live-tile") +
      sideLink("#hpc/ttmetal", "", "2. Tenstorrent Kernel", r.view === "ttmetal") +
      sideLink("#hpc/cuda", "", "3. CUDA GPU Kernel", r.view === "cuda");
  }
  if (r.tab === "microcode") {
    return `<div class="side-h">SBP Microcode</div>` +
      sideLink("#microcode/overview", "", "Overview", !r.view || r.view === "overview") +
      sideLink("#microcode/architecture", "", "Singleton Architecture", r.view === "architecture") +
      sideLink("#microcode/phases", "", "Sequencer Phases & Cycles", r.view === "phases") +
      sideLink("#microcode/ucode-seqs", "", "Microcode Sequences", r.view === "ucode-seqs") +
      sideLink("#microcode/isa", "", "34-Op Split RV32 Encoding", r.view === "isa") +
      sideLink("#microcode/selfscaling", "", "Self-Scaling Dynamic Range", r.view === "selfscaling") +
      sideLink("#microcode/log-ops", "", "Native Log-Domain Ops", r.view === "log-ops") +
      sideLink("#microcode/vs-ibex", "", "SBP vs Standard Ibex ALU", r.view === "vs-ibex") +
      sideLink("#microcode/lowering", "", "Coq → Verilog Lowering", r.view === "lowering") +
      sideLink("#microcode/synth", "", "FPGA Size & Logic Depth", r.view === "synth") +
      sideLink("#microcode/verify", "", "Verification & Testbench", r.view === "verify");
  }
  if (r.tab === "engine") {
    return `<div class="side-h">Analytic Engine</div>` +
      sideLink("#engine/fractal", "", "Fractal navigator", r.view === "fractal") +
      sideLink("#engine/decls", "", "Declarations", r.view === "decls") +
      sideLink("#engine/modules", "", "Coq modules", r.view === "modules");
  }
  if (r.tab === "riscv") {
    return `<div class="side-h">SBP RISCV</div>` +
      sideLink("#riscv/overview", "", "3 Standalone Options", !r.view || r.view === "overview") +
      sideLink("#riscv/compare", "", "Options Comparison", r.view === "compare") +
      sideLink("#riscv/matrix", "", "34-Op Support Matrix", r.view === "matrix") +
      sideLink("#riscv/bench", "", "Stock vs SBP Bench", r.view === "bench") +
      sideLink("#riscv/artifacts", "", "Artifacts & Docs", r.view === "artifacts");
  }
  if (r.tab === "llm") {
    return `<div class="side-h">AI &amp; Models</div>` +
      sideLink("#llm/overview", "", "1. 8-bit & 16-bit Formats", !r.view || r.view === "overview") +
      sideLink("#llm/bench", "", "2. Benchmarks vs. llama.cpp & PyTorch", r.view === "bench") +
      sideLink("#llm/ext", "", "3. 21 AI Kernel Headers", r.view === "ext") +
      sideLink("#llm/artifacts", "", "4. Download the Code", r.view === "artifacts");
  }
  if (r.tab === "pubs") {
    return `<div class="side-h">Publications</div>` +
      sideLink("#pubs", "", "All Publications", r.view === "catalog") +
      PAPER_GROUPS.map((g) => {
        const list = PAPER_CATALOG.filter((p) => p.group === g.id);
        return list.length ? `<div class="side-h">${esc(g.label)}</div>` + list.map((p) => sideLink("#pubs/" + pubId(p), "", pubShort(p), r.view === pubId(p))).join("") : "";
      }).join("") +
      `<div class="side-h">Releases</div>` +
      sideLink("#pubs/openai", "", "OpenAI, Dec 2026", r.view === "openai") +
      sideLink("#pubs/anthropic", "", "Anthropic, Nov–Dec 2026", r.view === "anthropic");
  }
  return "";
}

// Which <section> shows the route, rendering its content first when needed.
function routeSection(r) {
  if (r.tab === "home") return "v-home";
  if (r.tab === "help") return "v-help";
  if (r.tab === "sim") return "v-sim";
  if (r.tab === "sim-domains") return "v-sim-domains";
  if (r.tab === "arduino") return "v-arduino";
  if (r.tab === "crypto") return "v-crypto";
  if (r.tab === "hpc") return "v-hpc";
  if (r.tab === "microcode") return "v-microcode";
  if (r.tab === "riscv") return "v-riscv";
  if (r.tab === "llm") return "v-llm";
  if (r.tab === "ai-demo") return "v-ai-demo";
  if (r.tab === "sbp") return renderSbp(r.view) ? "v-sbp" : null;
  if (r.tab === "engine") return "v-" + (r.view === "fractal" ? "engine" : r.view);
  if (r.view === "openai" || r.view === "anthropic") return "v-" + r.view;
  return renderPub(r.view) ? "v-pub" : null;
}

function focusTarget(el) {
  if (!el) return;
  if (!el.hasAttribute("tabindex") && !el.matches("a,button,input,select,textarea,iframe,[tabindex]")) {
    el.setAttribute("tabindex", "-1");
  }
  try { el.focus({ preventScroll: true }); } catch (_e) { /* ignore */ }
}

/** Show the route in the location hash. */
export function routeApply(ev) {
  ENG.onRouteNote = routeNote;
  const active = document.activeElement;
  const wasInMain = !!(active && active.closest && active.closest("#main"));
  const prevSec = document.querySelector("#main > section:not([hidden])");
  let r = routeParse(location.hash);
  let sec = routeSection(r);
  if (!sec) { r = routeParse("#" + r.tab); sec = routeSection(r); }
  Object.assign(ROUTE, r);
  const nextSec = document.getElementById(sec);
  document.querySelectorAll("#main > section").forEach((s) => (s.hidden = s.id !== sec));
  document.querySelectorAll(".topbar [data-top]").forEach((a) => {
    const isLic = r.tab === "home" && r.view === "licensing";
    const match = isLic ? a.dataset.top === "licensing" : a.dataset.top === r.tab;
    if (match) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current");
  });
  const nav = sideNav(r);
  $("#shell").classList.toggle("empty-side", !nav);
  $("#side-nav").innerHTML = nav;
  const key = r.tab + "/" + r.view;
  document.querySelectorAll(".side-ctl").forEach((c) => (c.hidden = c.dataset.view !== key));
  d3State.active = r.tab === "engine" && r.view === "fractal";
  if (d3State.active) engineShow(r.arg);
  if (r.tab === "engine" && r.view === "modules" && r.arg) showMod(r.arg);
  const changedSec = prevSec !== nextSec;
  if (r.tab === "sim" || r.tab === "sim-domains" || r.tab === "arduino" || r.tab === "crypto" || r.tab === "hpc" || r.tab === "microcode" || r.tab === "ai-demo") {
    const frame = document.querySelector(`#v-${r.tab} iframe`);
    const jump = () => {
      try {
        if (r.view && frame && frame.contentDocument) {
          const el = frame.contentDocument.getElementById(r.view);
          if (el) {
            el.scrollIntoView({ behavior: "smooth", block: "start" });
            focusTarget(el);
            return;
          }
        }
        if (ev && frame) focusTarget(frame);
      } catch (_e) { /* ignore cross-origin or unloaded iframe */ }
    };
    if (frame && frame.contentDocument && frame.contentDocument.readyState === "complete") jump();
    else if (frame) frame.addEventListener("load", jump, { once: true });
    return;
  }
  if (r.tab === "home" && r.view === "licensing") {
    const lic = document.getElementById("licensing");
    if (typeof window.sbpApplyMode === "function") window.sbpApplyMode();
    if (lic) { lic.scrollIntoView({ behavior: "smooth", block: "start" }); focusTarget(lic); return; }
  }
  if ((r.tab === "riscv" || r.tab === "llm") && r.view) {
    const target = document.getElementById(r.tab + "-" + r.view);
    if (typeof window.sbpApplyMode === "function") window.sbpApplyMode();
    if (target) { target.scrollIntoView({ behavior: "smooth", block: "start" }); focusTarget(target); return; }
  }
  if (typeof window.sbpApplyMode === "function") window.sbpApplyMode();
  window.scrollTo(0, 0);
  if (ev && (wasInMain || changedSec)) {
    const heading = nextSec && nextSec.querySelector("h1, h2");
    focusTarget(heading || nextSec);
  }
}
