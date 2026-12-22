#!/usr/bin/env python3
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Validate cards/*.json against the compiled Coq engine and render workbooks, flowcharts, PDFs."""
import json
import os
import subprocess
import sys
from pathlib import Path

from cardlib import coq, render_html, render_tex
from cardlib.text import lint

ROOT = Path(__file__).resolve().parent
CARDS = ROOT / "cards"
OUT = ROOT / "papers" / "cards"
STATUSES = {"proved", "conditional", "special-case", "stated-only"}
PROSE = ("classical_statement", "coq_summary", "status_note", "gap")


def load_cards():
    """Load all card JSON files, sorted by index."""
    cards = []
    for p in sorted(CARDS.glob("[0-9][0-9]-*.json")):
        try:
            cards.append(json.loads(p.read_text(encoding="utf-8")))
        except json.JSONDecodeError as e:
            print(f"ERROR {p.name}: invalid JSON: {e}")
    return sorted(cards, key=lambda c: c.get("index", 0))


def load_special_cards():
    """Load all special standalone monograph card JSON files."""
    cards = []
    for p in sorted(CARDS.glob("special-*.json")):
        try:
            cards.append(json.loads(p.read_text(encoding="utf-8")))
        except json.JSONDecodeError as e:
            print(f"ERROR {p.name}: invalid JSON: {e}")
    return sorted(cards, key=lambda c: (c.get("index", 0), c.get("slug", "")))


def load_explainer_cards():
    """Load all top-level SBP explainer card JSON files."""
    cards = []
    for p in sorted(CARDS.glob("explainer-*.json")):
        try:
            cards.append(json.loads(p.read_text(encoding="utf-8")))
        except json.JSONDecodeError as e:
            print(f"ERROR {p.name}: invalid JSON: {e}")
    return sorted(cards, key=lambda c: (c.get("index", 0), c.get("slug", "")))


def check_card(c, facts):
    """Return a list of problems for one card."""
    errs = []
    need = ("index", "id", "slug", "title", "cluster", "status", "modules", "bands", "nodes", "parts", "exercises")
    errs += [f"missing field {k}" for k in need + PROSE if k not in c]
    if errs:
        return errs
    if c["status"] not in STATUSES:
        errs.append(f"bad status {c['status']}")
    ids = {n["id"] for n in c["nodes"]}
    refs = {n["coq"] for n in c["nodes"]}
    for n in c["nodes"]:
        if not 0 <= n["band"] < len(c["bands"]):
            errs.append(f"node {n['id']} bad band")
        errs += [f"node {n['id']} dep {d} unknown" for d in n["deps"] if d not in ids]
        errs += [f"node {n['id']} explain: {p}" for p in lint(n["explain"])]
        if facts[n["coq"]]["ax"] == "missing":
            errs.append(f"node {n['id']} Coq ref not found: {n['coq']}")
    for e in c["exercises"]:
        if not 0 <= e["part"] < len(c["parts"]):
            errs.append(f"exercise {e['id']} bad part")
        errs += [f"exercise {e['id']} cites {r} which is not a node" for r in e["coq"] if r not in refs]
        if not e["coq"]:
            errs.append(f"exercise {e['id']} cites nothing")
        for k in ("statement", "hint", "solution", "title"):
            errs += [f"exercise {e['id']} {k}: {p}" for p in lint(e[k])]
    for k in PROSE:
        errs += [f"{k}: {p}" for p in lint(c[k])]
    if c.get("main_node") and c["main_node"] not in ids:
        errs.append(f"main_node {c['main_node']} unknown")
    if c.get("literature"):
        errs += [f"literature: {p}" for p in lint(c["literature"])]
    for i, para in enumerate(c.get("detailed_overview", [])):
        errs += [f"detailed_overview[{i}]: {p}" for p in lint(para)]
    for sec in c.get("monograph_sections", []):
        errs += [f"monograph_section {sec.get('sec', '')}: {p}" for p in lint(sec.get("summary", ""))]
    errs += check_expansion(c.get("expansion"))
    return errs


def _main_node(c):
    """Return the deciding node for a card (`main_node`, falling back to last node)."""
    mid = c.get("main_node")
    for n in c["nodes"]:
        if n["id"] == mid:
            return n
    return c["nodes"][-1]


def check_expansion(ex):
    """Validate the optional expansion marker: {scope: bool, areas: [str], items: [str]}."""
    if ex is None:
        return []
    if not isinstance(ex.get("scope"), bool) or not isinstance(ex.get("areas"), list) \
            or not isinstance(ex.get("items"), list):
        return ["expansion: needs scope (bool), areas (list), items (list)"]
    if ex["scope"] and not (ex["areas"] and ex["items"]):
        return ["expansion: scope true needs non-empty areas and items"]
    return [f"expansion item: {p}" for i in ex["items"] for p in lint(i)]


def mech_facts(cards):
    """Coq facts for every node reference: file, line, source, assumptions."""
    refs = [n["coq"] for c in cards for n in c.get("nodes", [])]
    raw = coq.query(refs)
    facts = {}
    for r, info in raw.items():
        mod = r.split(".")[0]
        src = coq.source_text(mod, info.get("line")) if info.get("found") else ""
        facts[r] = {"file": f"engine/{mod}.v", "line": info.get("line"), "src": src,
                    "ax": coq.classify(info), "axioms": info.get("axioms", []),
                    "section_vars": info.get("section_vars", [])}
        for ch in render_tex.unknown_chars(src):
            print(f"WARN {r}: unmapped character {ch!r} in Coq source")
    return facts


def build_pdfs(slugs):
    """Compile all card .tex files twice each with pdflatex (native parallel if installed, else Docker)."""
    import concurrent.futures
    import shutil
    if shutil.which("pdflatex"):
        def _one(s):
            for _ in range(2):
                r = subprocess.run(
                    ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{s}.tex"],
                    cwd=OUT, capture_output=True, text=True,
                )
                if r.returncode != 0:
                    return s
            return None
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            res = list(pool.map(_one, slugs))
        fails = [s for s in res if s is not None]
    else:
        script = " ; ".join(
            f"(pdflatex -interaction=nonstopmode -halt-on-error {s}.tex >/dev/null && "
            f"pdflatex -interaction=nonstopmode -halt-on-error {s}.tex >/dev/null || echo PDFFAIL {s})"
            for s in slugs)
        cmd = ["docker", "run", "--rm", "--user", f"{os.getuid()}:{os.getgid()}", "-v", f"{OUT}:/w", "-w", "/w",
               "texlive/texlive", "sh", "-c", script]
        p = subprocess.run(cmd, capture_output=True, text=True)
        fails = [ln.split()[1] for ln in p.stdout.split("\n") if ln.startswith("PDFFAIL")]
    for ext in ("aux", "out", "toc"):
        for f in OUT.glob(f"*.{ext}"):
            f.unlink(missing_ok=True)
    for s in slugs:
        if s not in fails:
            (OUT / f"{s}.log").unlink(missing_ok=True)
    return fails


def _card_summary(c, facts):
    mn = _main_node(c)
    mf = facts[mn["coq"]]
    entry = {
        "index": c["index"], "id": c["id"], "slug": c["slug"], "title": c["title"],
        "cluster": c["cluster"], "status": c["status"], "status_note": c["status_note"],
        "coq_summary": c["coq_summary"], "gap": c["gap"], "literature": c.get("literature"),
        "classical_paper": c.get("classical_paper"),
        "main_decl": {"id": mn["id"], "coq": mn["coq"], "file": mf["file"], "line": mf["line"],
                      "ax": mf["ax"], "src": mf["src"]},
        "modules": c["modules"], "expansion": c.get("expansion"),
        "n_nodes": len(c["nodes"]), "n_ex": len(c["exercises"]),
        "decls": [{"id": n["id"], "coq": n["coq"], "file": facts[n["coq"]]["file"],
                   "line": facts[n["coq"]]["line"], "ax": facts[n["coq"]]["ax"]} for n in c["nodes"]],
    }
    if c.get("explainer"):
        entry["explainer"] = True
        entry["badge"] = c.get("badge", f"SBP Explainer {c['index']:02d}")
        entry["detailed_overview"] = c.get("detailed_overview", [])
    if c.get("special"):
        entry["special"] = True
        entry["badge"] = c.get("badge", "Standalone Monograph")
        entry["monograph_pdf"] = c.get("monograph_pdf")
        entry["detailed_overview"] = c.get("detailed_overview", [])
        entry["monograph_sections"] = c.get("monograph_sections", [])
    return entry


def main():
    """Validate, render and compile all cards; write cards/index.json, cards/explainers.json and cards/special.json."""
    cards = load_cards()
    explainers = load_explainer_cards()
    special = load_special_cards()
    only = [a.split("=", 1)[1] for a in sys.argv if a.startswith("--only=")]
    if only:
        keep = set(only[0].split(","))
        cards = [c for c in cards if c.get("slug") in keep or f"{c.get('index', 0):02d}" in keep]
        explainers = [c for c in explainers if c.get("slug") in keep or f"E{c.get('index', 0):02d}" in keep]
        special = [c for c in special if c.get("slug") in keep]
    all_cards = explainers + cards + special
    facts = mech_facts(all_cards)
    OUT.mkdir(parents=True, exist_ok=True)
    bad = 0
    for c in all_cards:
        errs = check_card(c, facts)
        for e in errs:
            print(f"ERROR {c.get('slug')}: {e}")
        bad += bool(errs)
    if bad and "--force" not in sys.argv:
        print(f"{bad} card(s) with errors; nothing rendered (use --force to render anyway)")
        return 1
    for c in all_cards:
        nodes_by_ref = {n["coq"]: n for n in c["nodes"]}
        (OUT / f"{c['slug']}-workbook.html").write_text(render_html.workbook(c, nodes_by_ref, facts), encoding="utf-8")
        (OUT / f"{c['slug']}-flowchart.html").write_text(render_html.flowchart(c, facts), encoding="utf-8")
        if not c.get("special"):
            (OUT / f"{c['slug']}.tex").write_text(render_tex.document(c, facts), encoding="utf-8")
    pdf_targets = [c["slug"] for c in explainers + cards]
    fails = build_pdfs(pdf_targets) if pdf_targets and "--no-pdf" not in sys.argv else []
    for s in fails:
        print(f"ERROR {s}: pdflatex failed, see papers/cards/{s}.log")
    summary = [_card_summary(c, facts) for c in cards]
    explainer_summary = [_card_summary(c, facts) for c in explainers]
    special_summary = [_card_summary(c, facts) for c in special]
    if only:
        print(f"rendered {len(cards)} cards + {len(explainers)} explainers + {len(special)} special (--only: index.json not updated)")
        return 1 if fails else 0
    (CARDS / "index.json").write_text(json.dumps(summary, indent=1), encoding="utf-8")
    (CARDS / "explainers.json").write_text(json.dumps(explainer_summary, indent=1), encoding="utf-8")
    (CARDS / "special.json").write_text(json.dumps(special_summary, indent=1), encoding="utf-8")
    print(f"rendered {len(cards)} cards + {len(explainers)} explainers + {len(special)} special, {len(fails)} PDF failure(s)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
