// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Page initialisation (ES module: deferred after KaTeX, single post-KaTeX render pass).
import { $, CARDS, DATA, STATUS, esc } from "./core.js";
import { listMods, renderDecls, renderHelp } from "./views.js";
import { renderHome } from "./sbp.js";
import { initTabs, renderReleases } from "./tabs.js";
import { routeApply } from "./router.js";
import { initLightbox } from "./lightbox.js";

const counts = {};
CARDS.forEach((c) => (counts[c.status] = (counts[c.status] || 0) + 1));
$("#st-filters").innerHTML = `<button class="btn fbtn active" data-st="all">All (${CARDS.length})</button>` +
  Object.keys(STATUS).filter((s) => counts[s]).map((s) => `<button class="btn fbtn" data-st="${s}">${STATUS[s]} (${counts[s]})</button>`).join("");
$("#foot").innerHTML = `Rocq/Coq sources: <code>engine/</code> (${DATA.modules.length} modules in <code>_CoqProject</code>)` + (DATA.commit ? `, commit <code>${esc(DATA.commit)}</code>` : "") +
  `. Build: <code>cd engine && make</code>, then <code>python3 build_cards.py && python3 build_index.py</code>.` +
  `<br><strong>License:</strong> Free for noncommercial research under <a href="LICENSE.md">PolyForm Noncommercial 1.0.0 (modified: no patent license)</a>. Commercial use, evaluation, or AI/ML training requires a separate signed agreement — <a href="mailto:info@threetwoimc.com?subject=SBP%20Commercial%20%2F%20Eval%20License%20Inquiry">info@threetwoimc.com</a> (NDA available · Patent pending · pricing via email + NDA).` +
  `<br><strong>AI Usage Disclosure:</strong> Mathematical architecture, SBP solver design, and exact scoping of proved versus conditional or open statements are due to the author (K.&nbsp;Grama); Rocq/Coq&nbsp;9.1.1 formalization, mechanical <code>Print Assumptions</code> auditing, workbook/monograph drafting, and typesetting were assisted by AI. The author takes full responsibility for the final content.`;

const MODE_KEY = "sbp_reading_mode";
function getMode() {
  try { return localStorage.getItem(MODE_KEY) === "tech" ? "tech" : "plain"; } catch (_e) { return "plain"; }
}
function applyMode(mode) {
  const m = mode || getMode();
  document.body.dataset.mode = m;
  document.querySelectorAll(".mode-toggle button[data-mode]").forEach((b) => {
    b.setAttribute("aria-pressed", b.dataset.mode === m ? "true" : "false");
  });
  const open = m === "tech";
  document.querySelectorAll("details.tech-drawer, details.tech").forEach((d) => { d.open = open; });
}
window.sbpApplyMode = () => applyMode(getMode());
document.querySelectorAll(".mode-toggle button[data-mode]").forEach((b) => {
  b.addEventListener("click", () => {
    const m = b.dataset.mode === "tech" ? "tech" : "plain";
    try { localStorage.setItem(MODE_KEY, m); } catch (_e) { /* ignore */ }
    applyMode(m);
  });
});

$("#dq").oninput = renderDecls;
$("#mq").oninput = listMods;
initTabs();
initLightbox();
renderHome();
renderHelp();
renderDecls();
listMods();
renderReleases();
window.addEventListener("hashchange", routeApply);
routeApply();
applyMode(getMode());
