# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Mechanical Coq facts for card references: source text, line, assumptions."""
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ENGINE = ROOT / "engine"
CACHE = ROOT / "cards" / ".coq_cache.json"
STD_AXIOMS = {
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
}
DECL_KW = (r"(?:Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example|Definition|"
           r"Fixpoint|Record|Structure|Inductive|Class|Instance|Let|Variable|Hypothesis|"
           r"Parameter|Axiom|Program\s+Definition|Local\s+Definition)")


def _run_coqtop(cmds):
    """Run coqtop on a command list; return stdout text or '' on failure."""
    script = "\n".join(cmds) + "\n"
    try:
        p = subprocess.run(["coqtop", "-q", "-R", ".", "SBP"], input=script, text=True,
                           capture_output=True, cwd=ENGINE, timeout=1800)
    except (OSError, subprocess.TimeoutExpired) as e:
        print(f"coqtop failed: {e}")
        return ""
    return p.stdout + p.stderr


def _parse_block(block):
    """Parse the About + Print Assumptions output for one reference."""
    info = {"found": False, "line": None, "kind": None, "axioms": [], "closed": False}
    if "was not found" in block or "not a defined object" in block:
        return info
    m = re.search(r"Declared\s+in\s+library\s+([\w.]+),\s+line\s+(\d+)", block)
    if m:
        info["found"] = True
        info["library"] = m.group(1)
        info["line"] = int(m.group(2))
    if "Closed under the global context" in block:
        info["closed"] = True
    ax = re.search(r"Axioms:\n(.*)", block, re.S)
    if ax:
        info["axioms"] = re.findall(r"^([A-Za-z_][\w.']*)\s*:", ax.group(1), re.M)
    hyp = re.search(r"Section Variables:\n(.*?)(?:\nAxioms:|\Z)", block, re.S)
    if hyp:
        info["section_vars"] = re.findall(r"^([A-Za-z_][\w']*)\s*:", hyp.group(1), re.M)
    return info


def query(refs):
    """Return {ref: info} for 'Module.path.name' references, cached by file mtime."""
    cache = json.loads(CACHE.read_text()) if CACHE.exists() else {}
    todo = []
    for r in sorted(set(refs)):
        mod = r.split(".")[0]
        vo = ENGINE / f"{mod}.vo"
        stamp = vo.stat().st_mtime if vo.exists() else 0
        if r in cache and cache[r].get("stamp") == stamp:
            continue
        todo.append((r, mod, stamp))
    if todo:
        cmds = ["From Stdlib Require Import String.", "Open Scope string_scope."]
        cmds += [f"Require SBP.{m}." for m in sorted({m for _, m, _ in todo})]
        for r, _, _ in todo:
            cmds += [f'Check "@@BEGIN {r}".', f"About SBP.{r}.", f"Print Assumptions SBP.{r}."]
        cmds.append('Check "@@BEGIN @@END".')
        out = _run_coqtop(cmds)
        parts = re.split(r'"@@BEGIN ([^"]+)"', out)
        blocks = {parts[i]: parts[i + 1] for i in range(1, len(parts) - 1, 2)}
        for r, _, stamp in todo:
            info = _parse_block(blocks.get(r, "was not found"))
            info["stamp"] = stamp
            cache[r] = info
        CACHE.write_text(json.dumps(cache, indent=1, sort_keys=True))
    return {r: cache[r] for r in refs}


def source_text(mod, line, max_lines=30):
    """Return the declaration statement starting at `line` (1-based), up to its end."""
    path = ENGINE / f"{mod}.v"
    if not path.exists() or not line:
        return ""
    lines = path.read_text(encoding="utf-8").split("\n")
    start = line - 1
    while start > 0 and not re.match(rf"\s*{DECL_KW}\b", lines[start]) \
            and line - start < 4:
        start -= 1
    out = []
    for ln in lines[start:start + max_lines]:
        if out and re.match(r"\s*(Proof|Qed|Defined|Admitted)\b", ln):
            break
        out.append(ln.rstrip())
        code = re.sub(r"\(\*.*?\*\)", "", ln).rstrip()
        if code.endswith(".") and not code.endswith(".."):
            break
    else:
        if len(lines) > start + max_lines:
            out.append("  (* ... truncated ... *)")
    return "\n".join(out)


def classify(info):
    """Short assumption label for a declaration."""
    if not info.get("found"):
        return "missing"
    extra = [a for a in info.get("axioms", []) if a not in STD_AXIOMS]
    if extra:
        return "extra-axioms"
    if info.get("section_vars"):
        return "section-vars"
    return "closed" if info.get("closed") else "std-axioms"
