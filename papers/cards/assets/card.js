/* Shared behaviour for card workbooks and flowcharts. DATA is embedded per page. */
(function () {
  const $ = (s, r) => (r || document).querySelector(s);
  const $$ = (s, r) => Array.from((r || document).querySelectorAll(s));
  const KEY = DATA.key;
  const load = () => { try { return JSON.parse(localStorage.getItem(KEY) || "{}") || {}; } catch (_) { return {}; } };
  const save = (o) => { try { localStorage.setItem(KEY, JSON.stringify(o)); } catch (_) {} };
  const math = (el) => {
    if (window.renderMathInElement) {
      renderMathInElement(el, { delimiters: [{ left: "$$", right: "$$", display: true },
        { left: "$", right: "$", display: false }], throwOnError: false });
    }
  };

  /* Workbook: task list first, one exercise at a time, status in words.
     Follows the GOV.UK design principles (start with what the reader came to do,
     do less, this is for everyone); it does not use GOV.UK branding. */
  function workbook() {
    document.body.classList.add("wb");
    const main = $("main");
    const total = DATA.exercises.length;
    const arts = $$("article.ex");
    const ids = arts.map((a) => a.dataset.id);
    const titleOf = (a) => $(".ex-head label", a).textContent.trim().replace(/^\S+\s*·\s*/, "");
    const esc = (x) => String(x).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));

    // identifiers break after _ . / before breaking mid-word
    $$("code", main).forEach((c) => {
      if (!c.children.length && !c.closest("pre")) c.innerHTML = c.innerHTML.replace(/([_.\/])/g, "$1<wbr>");
    });

    // background: keep the classical statement in view, fold the rest
    const intro = $(".box", main);
    if (intro && !intro.classList.contains("prog")) {
      intro.classList.add("wb-about");
      let cur = null, first = true;
      Array.from(intro.childNodes).forEach((n) => {
        if (n.nodeType === 1 && n.classList.contains("lbl")) {
          if (first) { first = false; cur = null; n.classList.add("wb-lead"); return; }
          cur = document.createElement("details");
          const sum = document.createElement("summary");
          while (n.firstChild) sum.appendChild(n.firstChild);
          cur.appendChild(sum);
          const body = document.createElement("div");
          cur.appendChild(body); cur._body = body;
          intro.replaceChild(cur, n);
        } else if (cur) { cur._body.appendChild(n); }
      });
    }

    // parts: each h2 followed by its exercises
    const parts = [];
    Array.from(main.children).forEach((el) => {
      if (el.tagName === "H2") parts.push({ h: el, title: el.textContent.trim(), exs: [] });
      else if (el.matches && el.matches("article.ex") && parts.length) parts[parts.length - 1].exs.push(el);
    });

    // task list
    const list = document.createElement("section");
    list.className = "wb-list"; list.id = "exercises";
    list.innerHTML = `<h2>Exercises</h2><p id="wb-count" aria-live="polite"></p>` +
      `<p><a class="wb-btn" id="wb-start" href="#"></a></p>` +
      parts.map((pt) => `<h3>${esc(pt.title)}</h3><ul class="wb-tasks">` +
        pt.exs.map((a) => `<li><a href="#ex-${esc(a.dataset.id)}">${esc(a.dataset.id)} ${esc(titleOf(a))}</a>` +
          `<strong class="wb-tag" data-tag="${esc(a.dataset.id)}"></strong></li>`).join("") + `</ul>`).join("") +
      `<p class="wb-more"><a href="#all" id="wb-all">Show all exercises on one page</a> ` +
      `<button type="button" id="btn-reset">Clear my answers on this card</button></p>`;
    const prog = $(".box.prog", main);
    main.insertBefore(list, prog || parts[0].h);
    if (prog) prog.remove();

    // per-exercise controls
    arts.forEach((a, i) => {
      const cb = $("input", a);
      cb.setAttribute("aria-label", "Solved");
      const nav = document.createElement("div");
      nav.className = "wb-nav";
      nav.innerHTML = `<button type="button" class="wb-btn" data-act="done"></button>` +
        `<span class="wb-step">Exercise ${i + 1} of ${total}</span>` +
        (i > 0 ? `<a href="#ex-${esc(ids[i - 1])}">Previous</a>` : "") +
        (i < total - 1 ? `<a href="#ex-${esc(ids[i + 1])}">Next</a>` : "");
      a.appendChild(nav);
      const refs = $(".ex-refs", a);
      if (refs) {
        const d = document.createElement("details"); d.className = "wb-refs";
        const n = $$("a", refs).length;
        d.innerHTML = `<summary>Coq declarations this exercise uses (${n})</summary>`;
        const body = document.createElement("div");
        while (refs.firstChild) body.appendChild(refs.firstChild);
        if (body.firstChild && body.firstChild.nodeType === 3) body.firstChild.textContent = body.firstChild.textContent.replace(/^\s*Coq:\s*/, "");
        d.appendChild(body); refs.replaceWith(d);
      }
    });
    const back = document.createElement("p");
    back.className = "wb-back"; back.innerHTML = `<a href="#exercises">Back to the exercise list</a>`;
    main.insertBefore(back, list.nextSibling);

    const nextUnsolved = (from) => {
      const st = load();
      for (let k = 1; k <= total; k++) { const id = ids[(from + k) % total]; if (!st[id]) return id; }
      return null;
    };

    function sync() {
      const st = load();
      let n = 0;
      arts.forEach((a) => {
        const on = !!st[a.dataset.id];
        a.classList.toggle("done", on);
        $("input", a).checked = on;
        if (on) n++;
        const t = $(`[data-tag="${CSS.escape(a.dataset.id)}"]`, list);
        t.textContent = on ? "Solved" : "Not solved yet";
        t.classList.toggle("on", on);
        $('[data-act="done"]', a).textContent = on ? "Mark as not solved" : "Mark as solved and continue";
        $('[data-act="done"]', a).classList.toggle("quiet", on);
      });
      $("#wb-count").textContent = n === total ? `You have solved all ${total} exercises.`
        : `You have solved ${n} of ${total} exercises.`;
      const start = $("#wb-start");
      const nx = nextUnsolved(-1);
      if (!nx) { start.textContent = "See the proof structure in the flowchart"; start.href = DATA.fc || ($('.top-in a[href*="flowchart"]') || {}).href || "#"; }
      else { start.textContent = n === 0 ? "Start the exercises" : `Continue with exercise ${nx}`; start.href = "#ex-" + nx; }
    }

    function route() {
      const h = decodeURIComponent(location.hash.slice(1));
      const one = h.indexOf("ex-") === 0 && document.getElementById(h);
      document.body.classList.toggle("wb-one", !!one);
      document.body.classList.toggle("wb-all", h === "all");
      arts.forEach((a) => a.classList.toggle("cur", one === a));
      parts.forEach((pt) => pt.h.classList.toggle("cur", !!one && pt.exs.includes(one)));
      if (one) { window.scrollTo(0, 0); const t = $(".ex-head label", one); t.setAttribute("tabindex", "-1"); }
      else if (h === "exercises" || h === "all") list.scrollIntoView();
    }

    main.addEventListener("change", (e) => {
      const cb = e.target.closest("article.ex input"); if (!cb) return;
      const st = load(); st[cb.closest("article").dataset.id] = cb.checked; save(st); sync();
    });
    main.addEventListener("click", (e) => {
      const b = e.target.closest('[data-act="done"]'); if (!b) return;
      const a = b.closest("article"), st = load(), was = !!st[a.dataset.id];
      st[a.dataset.id] = !was; save(st); sync();
      if (!was) { const nx = nextUnsolved(ids.indexOf(a.dataset.id)); location.hash = nx ? "#ex-" + nx : "#exercises"; }
    });
    $("#btn-reset").onclick = () => { if (confirm("Clear your answers on this card?")) { save({}); sync(); } };
    window.addEventListener("hashchange", route);
    sync(); route();
  }

  function flowchart() {
    const byId = new Map(DATA.nodes.map((n) => [n.id, n]));
    const usedBy = new Map(DATA.nodes.map((n) => [n.id, []]));
    DATA.nodes.forEach((n) => n.deps.forEach((d) => usedBy.get(d) && usedBy.get(d).push(n.id)));
    const exFor = (id) => DATA.exercises.filter((e) => e.node === id || e.coq.includes(byId.get(id).coq));
    const link = (id) => `<a href="#${id}" data-node="${id}">${byId.get(id).label}</a>`;
    const svg = $("#edges");

    function drawEdges(sel) {
      const box = $(".fc-graph").getBoundingClientRect();
      let s = "";
      DATA.nodes.forEach((n) => n.deps.forEach((d) => {
        const a = $(`.node[data-id="${d}"]`), b = $(`.node[data-id="${n.id}"]`);
        if (!a || !b) return;
        const ra = a.getBoundingClientRect(), rb = b.getBoundingClientRect();
        const x1 = ra.left + ra.width / 2 - box.left, y1 = ra.bottom - box.top;
        const x2 = rb.left + rb.width / 2 - box.left, y2 = rb.top - box.top;
        const hot = sel && (sel === n.id || sel === d);
        const my = (y1 + y2) / 2;
        s += `<path d="M${x1},${y1} C${x1},${my} ${x2},${my} ${x2},${y2}" fill="none" ` +
          `stroke="${hot ? "var(--accent)" : "var(--line)"}" stroke-width="${hot ? 2.2 : 1.2}"/>`;
      }));
      svg.setAttribute("width", box.width); svg.setAttribute("height", box.height);
      svg.innerHTML = s;
    }

    function show(id) {
      const n = byId.get(id); if (!n) return;
      $$(".node").forEach((el) => {
        el.classList.toggle("sel", el.dataset.id === id);
        el.classList.toggle("dep", n.deps.includes(el.dataset.id));
        el.classList.toggle("use", usedBy.get(id).includes(el.dataset.id));
      });
      const exs = exFor(id);
      $("#panel").innerHTML =
        `<div class="lbl">Node ${DATA.nodes.indexOf(n) + 1} of ${DATA.nodes.length} · ${DATA.bands[n.band]}</div>` +
        `<h2 style="margin-top:2px">${n.label}</h2>` +
        `<p><code>${n.coq}</code><br><span class="legend">${n.file}:${n.line}</span> ` +
        `<span class="chip ax-${n.ax}">${n.ax_label}</span></p>` +
        `<div>${n.explain_html}</div>` +
        `<div class="lbl">Coq source</div><pre>${n.src_html}</pre>` +
        (n.axioms.length ? `<div class="lbl">Print Assumptions</div><p class="legend">${n.axioms.join("<br>")}</p>` : "") +
        `<div class="lbl">Uses</div><p>${n.deps.map(link).join(" · ") || "—"}</p>` +
        `<div class="lbl">Used by</div><p>${usedBy.get(id).map(link).join(" · ") || "—"}</p>` +
        `<div class="lbl">Exercises</div><p>${exs.map((e) => `<a href="${DATA.wb}#ex-${e.id}">${e.id} ${e.title}</a>`).join("<br>") || "—"}</p>`;
      math($("#panel"));
      drawEdges(id);
      history.replaceState(null, "", "#" + id);
    }

    const st = load();
    $$(".node").forEach((el) => {
      const exs = exFor(el.dataset.id);
      if (exs.length && exs.every((e) => st[e.id])) el.classList.add("solved");
      el.addEventListener("click", () => show(el.dataset.id));
    });
    document.addEventListener("click", (e) => {
      const a = e.target.closest("[data-node]");
      if (a) { e.preventDefault(); show(a.dataset.node); }
    });
    document.addEventListener("keydown", (e) => {
      const cur = DATA.nodes.findIndex((n) => $(`.node.sel[data-id="${n.id}"]`));
      if (e.key === "ArrowRight" || e.key === "ArrowDown") show(DATA.nodes[Math.min(cur + 1, DATA.nodes.length - 1)].id);
      if (e.key === "ArrowLeft" || e.key === "ArrowUp") show(DATA.nodes[Math.max(cur - 1, 0)].id);
    });
    window.addEventListener("resize", () => drawEdges(($(".node.sel") || {}).dataset ? $(".node.sel").dataset.id : null));
    show(byId.has(location.hash.slice(1)) ? location.hash.slice(1) : DATA.nodes[0].id);
  }

  document.addEventListener("DOMContentLoaded", () => {
    math(document.body);
    if (DATA.page === "workbook") workbook(); else flowchart();
  });
})();
