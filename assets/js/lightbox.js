// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
// Copyright (c) 2026 kgrama. No patent license is granted.
// Shared click-to-expand fullscreen lightbox for vector SVG plots and diagrams.

const TRIGGER_SELECTOR = ".sbp-bench-fig, .sbp-hero-fig, .sbp-mini-fig, picture.zoomable";
let lastTrigger = null;

function ensureDialog() {
  let dialog = document.getElementById("img-lightbox");
  if (dialog) return dialog;
  dialog = document.createElement("dialog");
  dialog.id = "img-lightbox";
  dialog.className = "img-lightbox";
  dialog.setAttribute("aria-label", "Expanded figure");
  dialog.innerHTML =
    `<div class="lb-head">` +
    `<span class="lb-title" id="lb-title"></span>` +
    `<div class="lb-acts">` +
    `<a class="lb-btn" id="lb-open" href="#" target="_blank" rel="noopener" hidden>Open SVG</a>` +
    `<button type="button" class="lb-btn" id="lb-fs">Fullscreen</button>` +
    `<button type="button" class="lb-btn" id="lb-close">Close</button>` +
    `</div>` +
    `</div>` +
    `<div class="lb-stage" id="lb-stage" tabindex="0" role="region" aria-label="Expanded figure view"></div>`;
  document.body.appendChild(dialog);

  const fsBtn = dialog.querySelector("#lb-fs");
  const syncFsLabel = () => {
    fsBtn.textContent = document.fullscreenElement === dialog ? "Exit fullscreen" : "Fullscreen";
  };
  document.addEventListener("fullscreenchange", syncFsLabel);

  fsBtn.addEventListener("click", async () => {
    try {
      if (document.fullscreenElement === dialog) {
        await document.exitFullscreen();
      } else if (dialog.requestFullscreen) {
        await dialog.requestFullscreen();
      }
    } catch (_err) {
      // Fullscreen may be declined by browser policy; dialog remains expanded.
    }
  });

  dialog.querySelector("#lb-close").addEventListener("click", () => dialog.close());
  dialog.addEventListener("click", (e) => { if (e.target === dialog) dialog.close(); });
  dialog.addEventListener("close", () => {
    if (document.fullscreenElement === dialog && document.exitFullscreen) {
      document.exitFullscreen().catch(() => {});
    }
    dialog.querySelector("#lb-stage").innerHTML = "";
    if (lastTrigger && typeof lastTrigger.focus === "function" && lastTrigger.isConnected) {
      lastTrigger.focus();
    }
    lastTrigger = null;
  });
  return dialog;
}

function openLightbox(trigger) {
  const dialog = ensureDialog();
  const stage = dialog.querySelector("#lb-stage");
  const titleEl = dialog.querySelector("#lb-title");
  const openLink = dialog.querySelector("#lb-open");
  stage.innerHTML = "";

  const pic = trigger.tagName === "PICTURE" ? trigger : trigger.querySelector("picture");
  const inlineSvg = pic ? null : trigger.querySelector("svg");
  const caption = trigger.querySelector ? trigger.querySelector("figcaption") : null;

  if (pic) {
    const clone = pic.cloneNode(true);
    clone.classList.remove("zoomable");
    const img = clone.querySelector("img");
    const liveImg = pic.querySelector("img");
    if (img) {
      img.removeAttribute("loading");
      img.removeAttribute("style");
    }
    stage.appendChild(clone);
    const activeSrc = (liveImg && (liveImg.currentSrc || liveImg.getAttribute("src"))) || "";
    if (activeSrc) {
      openLink.href = activeSrc;
      openLink.hidden = false;
    } else {
      openLink.hidden = true;
    }
    titleEl.textContent = (caption && caption.textContent.trim()) || (liveImg && liveImg.alt) || "Figure";
  } else if (inlineSvg) {
    const clone = inlineSvg.cloneNode(true);
    clone.removeAttribute("style");
    stage.appendChild(clone);
    openLink.hidden = true;
    titleEl.textContent = (caption && caption.textContent.trim()) || inlineSvg.getAttribute("aria-label") || "Diagram";
  } else {
    return;
  }

  lastTrigger = trigger;
  if (!dialog.open) dialog.showModal();
}

function decorateTriggers(root = document) {
  root.querySelectorAll(TRIGGER_SELECTOR).forEach((el) => {
    if (!el.hasAttribute("tabindex")) el.setAttribute("tabindex", "0");
    if (!el.hasAttribute("role")) el.setAttribute("role", "button");
    if (!el.hasAttribute("aria-label")) {
      const cap = el.querySelector && el.querySelector("figcaption");
      const img = el.querySelector && el.querySelector("img");
      const svg = el.querySelector && el.querySelector("svg");
      const label = (cap && cap.textContent.trim()) || (img && img.alt) || (svg && svg.getAttribute("aria-label")) || "figure";
      el.setAttribute("aria-label", `Expand ${label}`);
    }
  });
}

/** Attach delegated click & keyboard-to-expand lightbox handling across the page. */
export function initLightbox() {
  decorateTriggers();
  const mo = new MutationObserver(() => decorateTriggers());
  mo.observe(document.body, { childList: true, subtree: true });
  document.addEventListener("click", (e) => {
    if (e.target.closest("a, button, summary, input, select")) return;
    const trigger = e.target.closest(TRIGGER_SELECTOR);
    if (!trigger) return;
    openLightbox(trigger);
  });
  document.addEventListener("keydown", (e) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    if (e.target.closest("a, button, summary, input, select")) return;
    const trigger = e.target.closest(TRIGGER_SELECTOR);
    if (!trigger) return;
    e.preventDefault();
    openLightbox(trigger);
  });
}
