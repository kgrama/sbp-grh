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
$("#foot").innerHTML = `Coq sources: <code>engine/</code> (${DATA.modules.length} modules)` + (DATA.commit ? `, commit <code>${esc(DATA.commit)}</code>` : "") +
  `. Build: <code>cd engine && make</code>, then <code>python3 build_cards.py && python3 build_index.py</code>.` +
  `<br><strong>AI Usage Disclosure:</strong> Mathematical architecture, SBP solver design, and exact scoping of proved versus conditional or open statements are due to the author (K.&nbsp;Grama); Rocq/Coq&nbsp;9.1.1 formalization, mechanical <code>Print Assumptions</code> auditing, workbook/monograph drafting, and typesetting were assisted by AI. The author takes full responsibility for the final content.`;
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
