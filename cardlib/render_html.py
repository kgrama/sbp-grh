# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Render card workbook and flowchart HTML pages with full audit tables and inline Coq declarations."""
import html
import json

from cardlib.text import to_html

LICENSE_COMMENT = ("<!-- License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).\n"
                   "     Copyright (c) 2026 kgrama. No patent license is granted. -->\n")
KATEX = ('<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">\n'
         '<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>\n'
         '<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"></script>')
STATUS_LABEL = {"proved": "Proved in Coq", "conditional": "Conditional in Coq",
                "special-case": "Special case in Coq", "stated-only": "Stated only"}
AX_LABEL = {"closed": "no axioms", "std-axioms": "stdlib axioms only",
            "section-vars": "section hypotheses", "extra-axioms": "extra axioms", "missing": "not found"}


def _head(title):
    return (f'<!doctype html>\n{LICENSE_COMMENT}<html lang="en">\n<head>\n<meta charset="utf-8">\n'
            f'<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            f'<title>{html.escape(title)}</title>\n{KATEX}\n'
            f'<link rel="stylesheet" href="assets/card.css">\n'
            f'<script defer src="assets/card.js"></script>\n</head>\n<body>\n')


def _topbar(card, here):
    s = card["slug"]
    pdf_url = f'../../{card["monograph_pdf"]}' if card.get("monograph_pdf") else f"{s}.pdf"
    links = [("../../index.html", "Map"), (f"{s}-workbook.html", "Workbook"),
             (f"{s}-flowchart.html", "Flowchart"), (pdf_url, "Monograph PDF" if card.get("special") else "PDF")]
    items = " · ".join(f"<strong>{t}</strong>" if t == here else f'<a href="{u}">{t}</a>' for u, t in links)
    tag = (html.escape(card.get("badge", "Special Monograph")) if card.get("special")
           else (f'E{card["index"]:02d}' if card.get("explainer") else f'#{card["index"]:02d}'))
    return (f'<div class="top"><div class="top-in"><span>{tag} · '
            f'{html.escape(card["title"])}</span><span class="sp"></span>{items}</div></div>\n')


def status_chip(card):
    st = card["status"]
    return f'<span class="chip st-{st}">{STATUS_LABEL.get(st, st)}</span>'


def expansion_chip(card):
    """Marker chip for specialist expansion scope; empty if the card has no expansion field."""
    ex = card.get("expansion")
    if not ex:
        return ""
    if ex["scope"]:
        return '<span class="chip xp-yes">Specialist expansion: open</span>'
    return '<span class="chip xp-no">Specialist expansion: none identified</span>'


def _expansion_block(card):
    ex = card.get("expansion")
    if not ex or not ex["scope"]:
        return ""
    items = "".join(f"<li>{to_html(i)}</li>" for i in ex["items"])
    return (f'<div class="lbl">Scope for specialist expansion {expansion_chip(card)}</div>'
            f'<p>Areas: {html.escape(", ".join(ex["areas"]))}</p><ul>{items}</ul>')


def _main_node(card):
    mid = card.get("main_node")
    for n in card["nodes"]:
        if n["id"] == mid:
            return n
    return card["nodes"][-1]


def _main_decl_block(card, facts):
    if not facts:
        return ""
    mn = _main_node(card)
    f = facts.get(mn["coq"])
    if not f:
        return ""
    s = card["slug"]
    ax_cls = f"ax-{f['ax']}"
    return (f'<div class="lbl">Deciding Coq theorem</div>'
            f'<div class="coq-decl-bar">'
            f'<a href="{s}-flowchart.html#{html.escape(mn["id"])}"><code>{html.escape(mn["coq"])}</code></a>'
            f' · <a href="../../{html.escape(f["file"])}"><code>{html.escape(f["file"])}:{f["line"]}</code></a>'
            f' <span class="chip {ax_cls}">{AX_LABEL.get(f["ax"], f["ax"])}</span>'
            f'</div>'
            f'<pre class="coq-src">{html.escape(f["src"])}</pre>')


def _audit_roadmap_block(card, facts):
    """Render full node-by-node formal verification & Print Assumptions audit table inside the workbook."""
    if not facts or not card.get("nodes"):
        return ""
    s = card["slug"]
    rows = []
    for nd in card["nodes"]:
        f = facts.get(nd["coq"], {})
        ax = f.get("ax", "missing")
        deps = ", ".join(nd["deps"]) if nd.get("deps") else "root"
        rows.append(
            f'<tr>'
            f'<td><a href="{s}-flowchart.html#{html.escape(nd["id"])}"><strong>{html.escape(nd["id"])}</strong></a></td>'
            f'<td><strong>{to_html(nd["label"])}</strong><br>'
            f'<code>{html.escape(nd["coq"])}</code> '
            f'(<a href="../../{html.escape(f.get("file", ""))}"><code>{html.escape(f.get("file", ""))}:{f.get("line", "")}</code></a>)'
            f'<div style="margin-top:3px;font-size:13.5px;color:var(--ink2)">{to_html(nd["explain"])}</div></td>'
            f'<td><code>{html.escape(deps)}</code></td>'
            f'<td><span class="chip ax-{ax}">{AX_LABEL.get(ax, ax)}</span></td>'
            f'</tr>'
        )
    return (f'<div class="lbl">Formal verification &amp; Print Assumptions audit ({len(rows)} declarations)</div>'
            f'<div style="overflow-x:auto"><table><thead><tr><th>Node</th><th>Declaration &amp; Mathematical Role</th>'
            f'<th>Deps</th><th>Axiom Footprint</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div>')


def _classical_block(card):
    cp = card.get("classical_paper")
    if not cp:
        return ""
    return (f'<div class="lbl">Companion monograph &amp; deep workbook <span class="chip chip-classical">Monograph PDF</span></div>'
            f'<p>{html.escape(cp["title"])} — '
            f'<a href="../../{html.escape(cp["pdf"])}">PDF</a> · '
            f'<a href="../../{html.escape(cp["wb"])}">Workbook</a> · '
            f'<a href="../../{html.escape(cp["fc"])}">Flowchart</a></p>')


def _detailed_overview_block(card):
    paras = card.get("detailed_overview")
    secs = card.get("monograph_sections")
    if not paras and not secs:
        return ""
    title = "Step-by-step architecture guide" if card.get("explainer") else "Full detailed explanation (standalone monograph)"
    out = [f'<div class="lbl">{title}</div>']
    for p in paras or []:
        out.append(f"<p>{to_html(p)}</p>")
    if secs:
        rows = "".join(
            f'<tr><td><strong>{html.escape(s["sec"])}</strong></td>'
            f'<td>{to_html(s["title"])}</td><td>{to_html(s["summary"])}</td></tr>'
            for s in secs
        )
        out.append(f'<details class="mono-sections" open><summary>Monograph section-by-section roadmap ({len(secs)} sections)</summary>'
                   f'<table><thead><tr><th>Section</th><th>Topic</th><th>Summary</th></tr></thead><tbody>{rows}</tbody></table></details>')
    return "".join(out)


def _summary_box(card, facts=None):
    cp = card.get("classical_paper")
    sp_chip = f'<span class="chip chip-monograph">{html.escape(card.get("badge", "Standalone Monograph"))}</span> ' if card.get("special") else ""
    ex_badge = card.get("badge") or f"SBP Explainer {card['index']:02d}"
    ex_chip = (f'<span class="chip chip-explainer">{html.escape(ex_badge)}</span> '
               if card.get("explainer") else "")
    cp_chip = ' <span class="chip chip-classical">Monograph PDF</span>' if cp else ""
    lit_blk = (f'<div class="lbl">Bibliographic &amp; historical context</div><p>{to_html(card["literature"])}</p>'
               if card.get("literature") else "")
    stmt_lbl = "Concept &amp; architecture" if card.get("explainer") else "Classical statement"
    gap_lbl = "Scope &amp; bridge to open problems" if card.get("explainer") else "Scope boundary vs. classical statement"
    return (f'<div class="box">'
            f'<div class="lbl">{stmt_lbl}</div><p>{to_html(card["classical_statement"])}</p>'
            f'{lit_blk}'
            f'<div class="lbl">What the Rocq 9.1.1 engine proves {ex_chip}{sp_chip}{status_chip(card)} {expansion_chip(card)}{cp_chip}</div>'
            f'<p>{to_html(card["coq_summary"])}</p>'
            f'<p>{to_html(card["status_note"])}</p>'
            + _detailed_overview_block(card)
            + _main_decl_block(card, facts)
            + _audit_roadmap_block(card, facts)
            + _classical_block(card)
            + (f'<div class="lbl">{gap_lbl}</div><p>{to_html(card["gap"])}</p>'
               if card.get("gap") else "")
            + _expansion_block(card)
            + f'<div class="lbl">Coq modules</div><p>'
            + " ".join(f"<code>{html.escape(m)}.v</code>" for m in card["modules"]) + "</p>"
            + '<div class="lbl">AI usage disclosure</div>'
            + '<p>The SBP mathematical architecture, formalization design, and exact scoping of proved versus '
            + 'conditional or open statements are due to the author (K.&nbsp;Grama). AI assistance was used in '
            + 'Rocq/Coq&nbsp;9.1.1 proof engineering, mechanical <code>Print Assumptions</code> auditing, '
            + 'guided exercise/solution drafting, and interactive workbook engineering; the author takes full '
            + 'responsibility for the final content.</p></div>\n')


def _data_script(obj):
    return "<script>const DATA = " + json.dumps(obj).replace("</", "<\\/") + ";</script>\n"


def workbook(card, nodes_by_ref, facts=None):
    """Return the journal-grade workbook HTML for one card."""
    s = card["slug"]
    out = [_head(f'{card["title"]} · Workbook'), _topbar(card, "Workbook"), "<main>\n",
           f'<h1>{html.escape(card["title"])}</h1>\n', _summary_box(card, facts)]
    n = len(card["exercises"])
    out.append(f'<div class="box prog"><strong id="prog-text">0 / {n} solved</strong>'
               f'<div class="bar"><div id="prog-bar"></div></div>'
               f'<button id="btn-next">Next unsolved</button><button id="btn-hints">Show hints</button>'
               f'<button id="btn-reset">Reset</button></div>\n')
    for pi, ptitle in enumerate(card["parts"]):
        out.append(f'<h2>Part {pi + 1}. {to_html(ptitle)}</h2>\n')
        for ex in (e for e in card["exercises"] if e["part"] == pi):
            refs = []
            snippets = []
            for r in ex["coq"]:
                nd = nodes_by_ref.get(r)
                href = f'{s}-flowchart.html#{nd["id"]}' if nd else "#"
                ax_tag = ""
                if facts and r in facts:
                    f = facts[r]
                    ax = f["ax"]
                    ax_tag = f' <span class="chip ax-{ax}">{AX_LABEL.get(ax, ax)}</span>'
                    if f.get("src"):
                        snippets.append(f'<div><code>{html.escape(r)}</code> '
                                        f'(<code>{html.escape(f["file"])}:{f["line"]}</code>)</div>'
                                        f'<pre class="coq-src">{html.escape(f["src"])}</pre>')
                refs.append(f'<a href="{href}"><code>{html.escape(r)}</code></a>{ax_tag}')
            src_fold = (f'<details class="coq-peek"><summary>Inspect formal Rocq declaration(s) ({len(snippets)})</summary>'
                        f'<div>{"".join(snippets)}</div></details>' if snippets else "")
            out.append(
                f'<article class="ex" id="ex-{ex["id"]}" data-id="{ex["id"]}">'
                f'<div class="ex-head"><label><input type="checkbox"> {ex["id"]} · {to_html(ex["title"])}</label></div>'
                f'<div class="ex-refs">Coq: {" · ".join(refs)}</div>'
                f'<div>{to_html(ex["statement"])}</div>'
                f'{src_fold}'
                f'<details class="hint"><summary>Hint</summary><div>{to_html(ex["hint"])}</div></details>'
                f'<details><summary>Complete Proof / Solution</summary><div>{to_html(ex["solution"])}</div></details>'
                f'</article>\n')
    out.append("</main>\n")
    out.append(_data_script({"page": "workbook", "key": f"card_{s}_v1",
                             "exercises": [{"id": e["id"]} for e in card["exercises"]]}))
    out.append("</body>\n</html>\n")
    return "".join(out)


def flowchart(card, facts):
    """Return the flowchart HTML for one card. `facts` maps coq ref -> mechanical info."""
    s = card["slug"]
    nodes = []
    for nd in card["nodes"]:
        f = facts[nd["coq"]]
        nodes.append({"id": nd["id"], "label": html.escape(nd["label"]), "coq": html.escape(nd["coq"]),
                      "band": nd["band"], "deps": nd["deps"], "explain_html": to_html(nd["explain"]),
                      "src_html": html.escape(f["src"]), "file": f["file"], "line": f["line"],
                      "ax": f["ax"], "ax_label": AX_LABEL[f["ax"]], "axioms": f["axioms"]})
    out = [_head(f'{card["title"]} · Flowchart'), _topbar(card, "Flowchart"), '<main class="wide">\n',
           f'<h1>{html.escape(card["title"])}</h1>\n',
           f'<p class="legend">{status_chip(card)} {len(nodes)} Coq declarations. Arrows run from a '
           f'declaration to the declarations whose proofs use it. Click a node, or use the arrow keys.</p>\n',
           '<div class="fc"><div class="fc-graph"><svg id="edges"></svg>\n']
    for bi, bname in enumerate(card["bands"]):
        out.append(f'<section class="band"><div class="band-t">{bi + 1}. {to_html(bname)}</div><div class="nodes">')
        for nd in (x for x in nodes if x["band"] == bi):
            out.append(f'<div class="node" tabindex="0" data-id="{nd["id"]}"><span class="dot"></span>'
                       f'<strong>{nd["id"]}</strong> · {nd["label"]}'
                       f'<small>{nd["coq"]}</small></div>')
        out.append("</div></section>\n")
    out.append('</div><div class="box panel" id="panel"></div></div>\n'
               '<p class="legend" style="margin-top:18px"><strong>AI Usage Disclosure:</strong> '
               'Mathematical architecture and scope boundaries by K.&nbsp;Grama; Rocq/Coq&nbsp;9.1.1 '
               'verification, <code>Print Assumptions</code> auditing, and interactive flowchart '
               'engineering assisted by AI. The author takes full responsibility for the final content.</p>\n'
               '</main>\n')
    exs = [{"id": e["id"], "title": html.escape(e["title"]), "node": e.get("node"),
            "coq": [html.escape(r) for r in e["coq"]]} for e in card["exercises"]]
    out.append(_data_script({"page": "flowchart", "key": f"card_{s}_v1", "wb": f"{s}-workbook.html",
                             "bands": [to_html(b) for b in card["bands"]], "nodes": nodes, "exercises": exs}))
    out.append("</body>\n</html>\n")
    return "".join(out)
