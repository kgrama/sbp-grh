#!/usr/bin/env bash
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
set -euo pipefail
cd "$(dirname "$0")"

python3 - <<'PY'
import re
import subprocess
import sys
from pathlib import Path

MODS = [
    "P120_UniversalSolverWitness",
    "P120a_UniversalWitness_AbcAndArtin",
    "P120b_UniversalWitness_OpenAiAnalyticErhNs",
    "P120c_UniversalWitness_BombieriLangToMordell",
    "P120d_UniversalWitness_AlpogeRemaining",
    "P120e_UniversalWitness_ChainedClosures",
    "P120f_ConcreteCylinderCarriers",
    "P120g_UniversalWitness_TensorGeometry",
]

ALLOWED = {
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "Classical_Prop.classic",
    "FunctionalExtensionality.functional_extensionality_dep",
}

decls = []
cmds = ["From Stdlib Require Import String."]
for mod in MODS:
    cmds.append(f"From SBP Require {mod}.")
    txt = Path(f"{mod}.v").read_text(encoding="utf-8")
    for m in re.finditer(r"(?m)^(?:Theorem|Lemma|Corollary)\s+([A-Za-z0-9_]+)\s*:", txt):
        name = m.group(1)
        fq = f"{mod}.{name}"
        decls.append(fq)
        cmds.append(f'Check ("===THM:{fq}==="%string).')
        cmds.append(f"Print Assumptions {fq}.")

assert len(decls) == 86, f"Expected 86 declarations across P120..P120g, got {len(decls)}"

res = subprocess.run(
    ["coqtop", "-q", "-R", ".", "SBP"],
    input="\n".join(cmds) + "\n",
    text=True,
    capture_output=True,
)

if res.returncode != 0:
    print(res.stdout)
    print(res.stderr, file=sys.stderr)
    sys.exit(res.returncode)

if "Error:" in res.stdout or "Error:" in res.stderr:
    print("Coq reported an error during Print Assumptions audit:", file=sys.stderr)
    print(res.stdout, file=sys.stderr)
    print(res.stderr, file=sys.stderr)
    sys.exit(1)

sections = res.stdout.split("===THM:")
seen = 0
bad = []
for sec in sections[1:]:
    seen += 1
    thm = sec.split("===", 1)[0]
    body = sec.split("%string", 1)[1] if "%string" in sec else sec
    if "Closed under the global context" in body:
        continue
    # Extract lines of the form "<ident> : <type>" under "Axioms:"
    in_ax = False
    for ln in body.splitlines():
        s = ln.strip()
        if s == "Axioms:":
            in_ax = True
            continue
        if in_ax and s:
            ax = s.split(":", 1)[0].strip()
            if ax not in ALLOWED and not s.startswith(("=", "Warning:")):
                # Continuation lines inside multi-line types won't have top-level "Mod.ax :" unless listed first
                if ":" in s and re.match(r"^[A-Za-z0-9_.']+\s*:", s):
                    bad.append((thm, ax))

assert seen == len(decls), f"Audited {seen} declarations, expected {len(decls)}"
if bad:
    print("Unexpected / disallowed transitive assumptions found:", bad, file=sys.stderr)
    sys.exit(1)

print(f"OK: Audited {seen} / {len(decls)} declarations across P120..P120g — 0 custom / Admitted / unexpected axioms.")
PY
