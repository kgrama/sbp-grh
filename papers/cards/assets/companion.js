/* Companion workbooks: task list first, one problem at a time, status in words.
   Adapts the existing page (parts, problems, its own saved progress) without changing its data. */
(function () {
  const $ = (s, r) => (r || document).querySelector(s);
  const $$ = (s, r) => Array.from((r || document).querySelectorAll(s));
  const esc = (x) => String(x).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
  function init() {
    const main = $("main"); const probs = $$("article.prob");
    if (!main || !probs.length) return;
    document.body.classList.add("cw");
    const total = probs.length, ids = probs.map((p) => p.id);
    const cbOf = (p) => $('input[type="checkbox"]', p);
    const titleOf = (p) => $(".prob-check", p).textContent.trim();
    const parts = $$("section.part").map((s) => ({ el: s, title: ($("h2", s) || {}).textContent || "", probs: $$("article.prob", s) }));

    const list = document.createElement("section");
    list.className = "cw-list"; list.id = "exercises";
    list.innerHTML = `<h2>Exercises</h2><p id="cw-count" aria-live="polite"></p><p><a class="cw-btn" id="cw-start" href="#"></a></p>` +
      parts.map((pt) => `<h3>${esc(pt.title.trim())}</h3><ul class="cw-tasks">` +
        pt.probs.map((p) => `<li><a href="#${esc(p.id)}">${esc(titleOf(p))}</a><strong class="cw-tag" data-tag="${esc(p.id)}"></strong></li>`).join("") +
        `</ul>`).join("") +
      `<p class="cw-more"><a href="#all">Show all exercises on one page</a> <button type="button" class="cw-btn quiet" id="cw-reset">Clear my answers</button></p>`;
    main.insertBefore(list, parts[0].el);
    const back = document.createElement("p");
    back.className = "cw-back"; back.innerHTML = `<a href="#exercises">Back to the exercise list</a>`;
    main.insertBefore(back, parts[0].el);

    probs.forEach((p, i) => {
      cbOf(p).setAttribute("aria-label", "Solved");
      const nav = document.createElement("div"); nav.className = "cw-nav";
      nav.innerHTML = `<button type="button" class="cw-btn" data-act="done"></button><span class="cw-step">Exercise ${i + 1} of ${total}</span>` +
        (i > 0 ? `<a href="#${esc(ids[i - 1])}">Previous</a>` : "") + (i < total - 1 ? `<a href="#${esc(ids[i + 1])}">Next</a>` : "");
      p.appendChild(nav);
    });

    const isDone = (p) => cbOf(p).checked;
    const nextUnsolved = (from) => {
      for (let k = 1; k <= total; k++) { const p = probs[(from + k) % total]; if (!isDone(p)) return p.id; }
      return null;
    };
    function sync() {
      let n = 0;
      probs.forEach((p) => {
        const on = isDone(p); if (on) n++;
        const t = $(`[data-tag="${CSS.escape(p.id)}"]`, list);
        t.textContent = on ? "Solved" : "Not solved yet"; t.classList.toggle("on", on);
        const b = $('[data-act="done"]', p);
        b.textContent = on ? "Mark as not solved" : "Mark as solved and continue"; b.classList.toggle("quiet", on);
      });
      $("#cw-count").textContent = n === total ? `You have solved all ${total} exercises.` : `You have solved ${n} of ${total} exercises.`;
      const start = $("#cw-start"), nx = nextUnsolved(-1);
      if (!nx) { const fc = $('a[href*="flowchart"]'); start.textContent = "See the proof structure in the flowchart"; start.href = fc ? fc.getAttribute("href") : "#exercises"; }
      else { start.textContent = n === 0 ? "Start the exercises" : "Continue where you left off"; start.href = "#" + nx; }
    }
    function route() {
      const h = decodeURIComponent(location.hash.slice(1));
      const one = h && probs.find((p) => p.id === h);
      document.body.classList.toggle("cw-one", !!one);
      document.body.classList.toggle("cw-all", h === "all" || (!one && h.indexOf("part-") === 0));
      probs.forEach((p) => p.classList.toggle("cur", p === one));
      parts.forEach((pt) => pt.el.classList.toggle("cur", !!one && pt.probs.includes(one)));
      if (one) window.scrollTo(0, 0);
      else if (h === "exercises" || h === "all") list.scrollIntoView();
      else if (h.indexOf("part-") === 0 && document.getElementById(h)) document.getElementById(h).scrollIntoView();
    }
    document.addEventListener("change", () => setTimeout(sync, 0));
    main.addEventListener("click", (e) => {
      const b = e.target.closest('[data-act="done"]'); if (!b) return;
      const p = b.closest("article"), was = isDone(p);
      cbOf(p).click();
      setTimeout(() => { sync(); if (!was) { const nx = nextUnsolved(probs.indexOf(p)); location.hash = nx ? "#" + nx : "#exercises"; } }, 0);
    });
    $("#cw-reset").onclick = () => {
      if (!confirm("Clear your answers on this workbook?")) return;
      const r = document.getElementById("btn-reset"); if (r) r.click();
      setTimeout(sync, 0);
    };
    window.addEventListener("hashchange", route);
    setTimeout(() => { sync(); route(); }, 0);
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", init); else init();
})();
