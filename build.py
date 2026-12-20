#!/usr/bin/env python3
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Build index.html, a browsable map of the grh-lean repository (readable edition).

Usage: python3 build.py /path/to/grh-lean
Reads grh/CONTENTS.md, grh/GUIDE.md, grh/INDEX.md and the import lines of the
files that CONTENTS.md lists. Writes index.html next to this script.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

REPO = Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
GRH = REPO / "grh"
SRC = GRH / "src"
HERE = Path(__file__).resolve().parent
EXTRA = ["Statements", "Main", "New/Main", "Lib/Base", "Lib/Speed"]


def parse_contents():
    files, root, section, group = [], "", "", ""
    for line in (GRH / "CONTENTS.md").read_text().splitlines():
        if line.startswith("## "):
            root, section, group = line[3:].strip(), "", ""
        elif line.startswith("### "):
            section, group = line[4:].strip(), ""
        elif line.startswith("**"):
            group = line.replace("**", "").strip()
        else:
            m = re.match(r"- `([^`]+)` \((\d+)\): (.*)", line)
            if m:
                files.append({"path": m.group(1), "code": int(m.group(2)), "title": m.group(3),
                              "root": root, "section": section, "group": group})
    return files


def read_imports(files):
    known = {f["path"] for f in files}
    for extra in EXTRA:
        if extra not in known and (SRC / (extra + ".lean")).exists():
            files.append({"path": extra, "code": 0, "title": "", "root": extra.split("/")[0],
                          "section": "Entry and settings", "group": ""})
    for f in files:
        p = SRC / (f["path"] + ".lean")
        f["imports"], f["lines"] = [], 0
        if not p.exists():
            continue
        text = p.read_text()
        f["lines"] = text.count("\n")
        for m in re.finditer(r"^import\s+(\S+)", text, re.M):
            mod = m.group(1)
            if not mod.startswith("Mathlib"):
                f["imports"].append(mod.replace(".", "/"))


def split_row(line):
    cells, cur, tick = [], "", False
    for ch in line.strip():
        if ch == "`":
            tick = not tick
        if ch == "|" and not tick:
            cells.append(cur.strip())
            cur = ""
        else:
            cur += ch
    cells.append(cur.strip())
    return cells[1:-1] if line.strip().startswith("|") else cells


def parse_tables(path):
    out, heading, rows = [], "", None
    for line in path.read_text().splitlines() + [""]:
        if line.startswith("#"):
            heading = line.lstrip("# ").strip()
        if line.startswith("|"):
            cells = split_row(line)
            if rows is None:
                rows = {"heading": heading, "head": cells, "rows": []}
            elif not all(re.fullmatch(r":?-+:?", c) for c in cells):
                rows["rows"].append(cells)
        elif rows is not None:
            out.append(rows)
            rows = None
    return out


def group_of(path):
    return "/".join(path.split("/")[:2])


def reach(files, start):
    """Count, per two-level folder, the listed files that `start` imports directly or indirectly."""
    by = {f["path"]: f for f in files}
    seen, stack = set(), [start]
    while stack:
        for imp in by.get(stack.pop(), {}).get("imports", []):
            if imp not in seen:
                seen.add(imp)
                stack.append(imp)
    out = {}
    for p in seen:
        out[group_of(p)] = out.get(group_of(p), 0) + 1
    return dict(sorted(out.items()))


def git(*args):
    return subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, text=True).stdout.strip()


def main():
    files = parse_contents()
    read_imports(files)
    remote = git("remote", "get-url", "origin").rstrip("/")
    data = {
        "files": files,
        "guide": parse_tables(GRH / "GUIDE.md"),
        "index": parse_tables(GRH / "INDEX.md"),
        "commit": git("rev-parse", "HEAD"),
        "date": git("log", "-1", "--format=%ad", "--date=short"),
        "remote": remote[:-4] if remote.endswith(".git") else remote,
    }
    data["reach"] = {p: reach(files, p) for p in [
        "New/Reduction/ShortAndEnough", "New/Determinant/Twist/LongForms",
        "New/Reduction/MainInequality", "New/Reduction/Zeros/Criterion",
        "New/Reduction/Zeros/PrimeNumberTheorem", "New/Reduction/Data/Existence",
        "New/Reduction/OneSidedBound", "New/Main", "Main"]}
    for p, r in data["reach"].items():
        print(p, {k: v for k, v in r.items() if k.startswith("New") or "/" not in k},
              "Lib files:", sum(v for k, v in r.items() if k.startswith("Lib")))
    html = (HERE / "template.html").read_text().replace("__DATA__", json.dumps(data, ensure_ascii=False))
    (HERE / "index.html").write_text(html)
    print(len(files), "files,", sum(f["code"] for f in files), "code lines,",
          sum(len(f["imports"]) for f in files), "import edges,",
          len(data["guide"]), "guide tables,", len(data["index"]), "index tables")
    print("missing:", [f["path"] for f in files if not f["lines"]][:10])


main()
