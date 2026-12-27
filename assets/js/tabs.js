// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Release views, run-on-hardware modal and global click handling.
import {
  $, ALL_CARDS, CARDS, DATA, HW, STATUS,
  brk, esc, math, modLink, page, prose, setStFilter
} from "./core.js";
import { statementCard } from "./views.js";
import { renderEngineCards } from "./engine.js";

const RELEASES = DATA.releases || {};

function parseCardRange(val) {
  const m = typeof val === "string" && /^(\d+)-(\d+)$/.exec(val.trim());
  return m ? [+m[1], +m[2]] : null;
}

export function renderReleases() {
  const cardBy = new Map(CARDS.map((c) => [c.index, c]));
  const cardLink = (c) => `<a href="${page(c, "-workbook.html")}">#${String(c.index).padStart(2, "0")} ${esc(c.title)}</a>`;
  for (const key of Object.keys(RELEASES)) {
    const R = RELEASES[key]; const el = $("#rel-" + key); if (!R || !el) continue;
    let h = `<details class="legend-card" open><summary>${esc(R.title)}</summary>` +
      `<p class="rel-note">${prose(R.note)}</p>` +
      `<p class="rel-note">Sources: ` + R.sources.map((s) => `<a href="${esc(s[1])}" rel="noopener">${esc(s[0])}</a>`).join(" · ") + `</p></details>` +
      `<div class="grid rel-grid">`;
    for (const r of R.rows) {
      if (parseCardRange(r.cards)) continue;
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
    const all = R.rows.find((r) => parseCardRange(r.cards));
    if (all) {
      const [lo, hi] = parseCardRange(all.cards);
      h += `<h2>${prose(all.item)}</h2><p class="rel-note">${prose(all.says)}</p>` +
        `<div class="grid rel-grid">` + CARDS.filter((c) => c.index >= lo && c.index <= hi).map(statementCard).join("") + `</div>`;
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
  const hadFocusInside = modal.contains(document.activeElement);
  modal.innerHTML = `<div class="hw-head"><div><div class="num" style="margin:0">Rocq &rarr; OCaml &rarr; Native Hardware · <code>${esc(slug)}</code></div><h3>${esc(title)}</h3></div>` +
    `<button type="button" class="hw-close" data-hw-close="1">Close</button></div>` +
    `<div class="hw-body">${body}</div>`;
  if (!modal.open) modal.showModal();
  else if (hadFocusInside) {
    const closeBtn = modal.querySelector(".hw-close");
    if (closeBtn) closeBtn.focus();
  }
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

/** Bind hardware modal backdrop dismissal and delegated click handlers. */
export function initTabs() {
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
      setStFilter(t.dataset.st);
      document.querySelectorAll("[data-st]").forEach((b) => b.classList.toggle("active", b === t));
      renderEngineCards();
    }
  });
}
