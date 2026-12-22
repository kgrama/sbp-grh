// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Shared UI markup components: Coq declaration bar + source peek, and SVG arrow marker defs.
import { AX, brk, esc, page } from "./core.js";

/** Render the deciding Coq declaration bar and expandable statement block for a card. */
export function coqDeclBlock(c) {
  const md = c && c.main_decl;
  if (!md) return "";
  return `<div class="coq-decl-bar"><a href="${page(c, "-flowchart.html")}#${esc(md.id)}"><code>${brk(md.coq)}</code></a>` +
    ` <a href="${esc(md.file)}"><code>${brk(md.file)}:${md.line}</code></a>` +
    ` <span class="chip ax-${md.ax}">${AX[md.ax]}</span></div>` +
    `<details class="coq-peek"><summary>Explicit Coq statement</summary><pre>${esc(md.src)}</pre></details>`;
}

/** Build an SVG arrow <marker> definition. */
export function svgArrowMarker(id, fill, size = 5, orient = "auto") {
  return `<marker id="${esc(id)}" viewBox="0 0 10 10" refX="7" refY="5" markerWidth="${size}" markerHeight="${size}" orient="${orient}">` +
    `<path d="M1,1 L9,5 L1,9 z" fill="${fill}"/></marker>`;
}

/** Wrap one or more marker descriptors into an SVG <defs> element. */
export function svgMarkerDefs(markers) {
  return `<defs>${markers.map((m) => svgArrowMarker(m.id, m.fill, m.size, m.orient)).join("")}</defs>`;
}
