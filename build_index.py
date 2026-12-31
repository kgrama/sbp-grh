#!/usr/bin/env python3
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Build index.html (Coq-only map) from cards/index.json and engine/*.v."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

from title_punct import punctuate

ROOT = Path(__file__).resolve().parent
ENGINE = ROOT / "engine"


def module_info(path):
    """Title, line count and SBP imports of one .v file."""
    txt = path.read_text(encoding="utf-8")
    title = ""
    head = re.sub(r"^\s*\(\*\s*License:.*?\*\)", "", txt, count=1, flags=re.S)
    head = re.sub(r"\n[ \t]*\*(?!\))[ \t]?", "\n", head)
    m = re.match(r"\s*\(\*\*?\s*\*?\s*(.*?)(?:\n\s*\n|\*\))", head, re.S)
    if m:
        title = re.sub(r"\s+", " ", m.group(1)).strip()
        title = punctuate(re.sub(rf"^{re.escape(path.stem)}(\.v)?\s*[—:-]+\s*", "", title))
    imports = []
    for stmt in re.findall(r"From\s+SBP\s+Require\s+(?:Import\s+|Export\s+)?(.*?)\.(?:\s|$)", txt, re.S):
        imports += [t for t in stmt.split() if re.match(r"^[A-Za-z]\w*$", t)]
    code = sum(1 for ln in txt.split("\n") if ln.strip())
    return {"name": path.stem, "title": title, "lines": txt.count("\n") + 1, "code": code,
            "imports": sorted(set(imports))}


def engine_modules():
    """All engine modules listed in _CoqProject, in order."""
    names = [ln.strip() for ln in (ENGINE / "_CoqProject").read_text().split("\n") if ln.strip().endswith(".v")]
    mods = [module_info(ENGINE / n) for n in names if (ENGINE / n).exists()]
    known = {m["name"] for m in mods}
    for m in mods:
        m["imports"] = [i for i in m["imports"] if i in known]
    return mods


def git_commit():
    """Short commit hash of the working tree, or empty."""
    try:
        return subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, capture_output=True,
                              text=True).stdout.strip()
    except OSError:
        return ""


def asset_version():
    """Short SHA-256 digest of assets/js/*.js and assets/*.css for cache busting."""
    h = hashlib.sha256()
    files = sorted((ROOT / "assets" / "js").glob("*.js")) + sorted((ROOT / "assets").glob("*.css"))
    for p in files:
        h.update(p.relative_to(ROOT).as_posix().encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()[:10]


def js_import_map(ver):
    """Build an ES module import map appending ?v=<ver> to every assets/js/*.js file."""
    imports = {
        f"./assets/js/{p.name}": f"./assets/js/{p.name}?v={ver}"
        for p in sorted((ROOT / "assets" / "js").glob("*.js"))
    }
    return json.dumps({"imports": imports}, separators=(",", ":"))


def main():
    """Write index.html."""
    cards = json.loads((ROOT / "cards" / "index.json").read_text(encoding="utf-8"))
    explainers_path = ROOT / "cards" / "explainers.json"
    explainers = json.loads(explainers_path.read_text(encoding="utf-8")) if explainers_path.exists() else []
    special_path = ROOT / "cards" / "special.json"
    special = json.loads(special_path.read_text(encoding="utf-8")) if special_path.exists() else []
    hw_path = ROOT / "papers" / "hardware" / "manifest.json"
    hw = json.loads(hw_path.read_text(encoding="utf-8")) if hw_path.exists() else {}
    releases_path = ROOT / "assets" / "data" / "releases.json"
    releases = json.loads(releases_path.read_text(encoding="utf-8")) if releases_path.exists() else {}
    paper_sizes = {p.name: round(p.stat().st_size / 1024) for p in sorted((ROOT / "papers").glob("*.pdf"))}
    mods = engine_modules()
    data = {"cards": cards, "explainers": explainers, "special": special, "modules": mods,
            "hardware": hw, "releases": releases, "commit": git_commit(),
            "solver_pdf": (ROOT / "papers" / "universal-solver.pdf").exists(),
            "paper_sizes": paper_sizes}
    ver = asset_version()
    tpl = (ROOT / "map_template.html").read_text(encoding="utf-8")
    js = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    html = (tpl.replace("__DATA__", js)
               .replace("__ASSET_V__", ver)
               .replace("__MOD_COUNT__", str(len(mods)))
               .replace("__IMPORTMAP__", js_import_map(ver)))
    (ROOT / "index.html").write_text(html, encoding="utf-8")
    print(f"index.html: {len(explainers)} explainers, {len(cards)} cards, {len(data['modules'])} modules (assets v={ver})")


if __name__ == "__main__":
    main()
