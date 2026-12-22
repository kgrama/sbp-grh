// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Shared canvas helpers: DPR-aware sizing, hover tooltip positioning and label collision avoidance.

/** Resize a canvas to its CSS box (capped at 2x DPR) and reset its 2D transform. */
export function canvasResize(canvas) {
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  const rect = canvas.getBoundingClientRect();
  if (canvas.width !== Math.round(rect.width * dpr) || canvas.height !== Math.round(rect.height * dpr)) {
    canvas.width = Math.round(rect.width * dpr);
    canvas.height = Math.round(rect.height * dpr);
  }
  const ctx = canvas.getContext("2d");
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  return { ctx, w: rect.width, h: rect.height };
}

/** Position and show a hover tooltip inside a canvas stage, or hide it when html is empty. */
export function canvasTip(tip, canvas, x, y, html, padRight = 280) {
  if (!tip) return;
  if (!html) { tip.hidden = true; return; }
  tip.hidden = false;
  tip.style.left = Math.min(x + 14, canvas.clientWidth - padRight) + "px";
  tip.style.top = Math.max(8, y - 10) + "px";
  tip.innerHTML = html;
}

/** Return true when two axis-aligned label bounding boxes overlap. */
export function canvasBoxesOverlap(a, b) {
  return a.x0 < b.x1 && a.x1 > b.x0 && a.y0 < b.y1 && a.y1 > b.y0;
}

/** Draw haloed text labels, skipping lower-priority labels that collide with placed boxes. */
export function canvasDrawLabels(ctx, items, haloColor, textColor, defaultHaloWidth = 3) {
  const placed = [];
  ctx.lineJoin = "round";
  for (const item of items) {
    ctx.font = item.font;
    const tw = ctx.measureText(item.txt).width;
    const x = item.align === "center" ? item.x - tw / 2 : item.x;
    const y = item.y;
    const box = { x0: x - 2, y0: y - 11, x1: x + tw + 2, y1: y + 3 };
    if (!item.force && placed.some((b) => canvasBoxesOverlap(box, b))) continue;
    placed.push(box);
    ctx.lineWidth = item.haloWidth || defaultHaloWidth;
    ctx.strokeStyle = haloColor;
    ctx.strokeText(item.txt, x, y);
    ctx.fillStyle = textColor;
    ctx.fillText(item.txt, x, y);
  }
}
