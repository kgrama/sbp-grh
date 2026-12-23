#!/usr/bin/env python3
"""
Build index.html containing:
  - 8 Millennium Challenge skeletons (green = closed, gray = sorry/external/open)
  - 41 Alpoge statement skeletons mapped onto the grh-lean Lib/ ground + openai/math
  - Full 41 x GRH Ground interactive matrix + preserved 803 grh-lean files/glossary/index.
"""
import json
import os
from pathlib import Path

from skeletonlib import (
    GRH_LIB_BLURBS,
    OAI_DIRECT_MAP,
    PART_MAP,
    UP_MAP,
    build_alpoge_skeletons,
    build_millennium_part_a,
    build_millennium_part_b,
    grh_tree_url,
    hf_url,
    make_bone,
    ns_url,
    oai_url,
    original_grh_bones,
    stat_entry,
)

MAP_DIR = Path(__file__).resolve().parent
SCRATCH = Path(os.environ.get("SKELETON_DATA_DIR", MAP_DIR / "data"))


def build_millennium_skeletons(grh, mstats, commits):
    """Build all 8 Millennium Challenge skeletons."""
    return build_millennium_part_a(grh, mstats, commits) + build_millennium_part_b(grh, mstats, commits)


def main():
    """Load skeleton data inputs and write legacy skeleton index.html."""
    grh = json.loads((MAP_DIR / "grh_data.json").read_text(encoding="utf-8"))
    mstats = json.loads((SCRATCH / "millennium_stats.json").read_text(encoding="utf-8"))
    parsed_41 = json.loads((SCRATCH / "alpoge_41_parsed.json").read_text(encoding="utf-8"))
    pub_map_41 = json.loads((SCRATCH / "alpoge_41_public_map.json").read_text(encoding="utf-8"))
    commits = json.loads((SCRATCH / "repo_commits.json").read_text(encoding="utf-8"))

    mil_skels = build_millennium_skeletons(grh, mstats, commits)
    alp_skels, matrix = build_alpoge_skeletons(grh, parsed_41, pub_map_41, commits)

    glossary_tables = list(grh["guide"]) + [{
        "heading": "Millennium Challenges & Alpöge 41 Terminology",
        "head": ["Term", "Meaning", "Status in Viewer"],
        "rows": [
            ["Green bone (`closed`)", "Module or proof layer verified in Lean 4 with `0 sorry` and `0 custom axioms` (`propext`, `Quot.sound`, `Classical.choice` only).", "Green"],
            ["Gray bone (`sorry`)", "Either a statement stub (`theorem ... := sorry`), external unformalized numerical certificate data, a custom axiom, or an open conjecture.", "Gray"],
            ["grh-lean `Lib/` Ground", "16 foundational background libraries in `lsernau/grh-lean` (`ClassField`, `Shimura`, `PadicHodge`, `GaloisRep`, `Cohomology`, `Weil`, `Analytic`, etc.) shared below GRH and Diophantine conjectures.", "Green"],
            ["Appendix B Arb/FLINT Certificate", "128-bit interval-arithmetic check of `CellSystemCondition` required to instantiate the unconditional blow-up in `tristanbuckmaster/navier-stokes` (excluded from the Lean repo).", "Gray"],
        ]
    }]

    alp_total_lines = sum(p["lines"] for p in parsed_41)
    ns_total_files = sum(v["files"] for v in mstats["navier_stokes"].values())
    ns_total_lines = sum(v["lines"] for v in mstats["navier_stokes"].values())
    source_tables = [{
        "heading": "External Repositories & References",
        "head": ["Project", "Scope & Scale", "Closed / Open Breakdown", "Commit / Link"],
        "rows": [
            ["Anthropic `lsernau/grh-lean`", f"{len(grh['files'])} Lean files", "23/23 bones GREEN (`0 sorry`): RH, Dirichlet GRH", f"`{grh['commit'][:7]}` — {grh['remote']}"],
            ["OpenAI `openai/math`", "211,642 Lean files scanned (targeted Millennium & NT/AG stacks)", "ERH/GRH/RH closed; CM Hodge closed (General open); VP!=VNP closed (P!=NP open); Smooth 4D Poincare disproof closed (3D open); ABC/Vojta/Zilber-Pink closed", f"`{commits['oai_commit'][:7]}` — https://github.com/openai/math"],
            ["Alpöge-Buckmaster `navier-stokes`", f"{ns_total_files:,} Lean files ({ns_total_lines:,} lines) in Breakdown + Solution + Challenge stubs", "18/23 conditional PDE/cell-reduction bones GREEN; 5/23 Appendix B Arb/FLINT certificate & unconditional challenge bones GRAY", f"`{commits['ns_commit'][:7]}` — https://github.com/tristanbuckmaster/navier-stokes"],
            ["Levent Alpöge `alpoge-lean-statements`", f"41 Lean 4 statement files ({alp_total_lines:,} lines)", "All 41 `theorem statement` proofs are `sorry` (mapped onto `grh-lean` `Lib/` GREEN ground + `openai/math` counterparts)", f"`{commits['alp_commit'][:7]}` — https://huggingface.co/datasets/nielsr/alpoge-lean-statements"],
        ]
    }] + list(grh["index"])

    payload = {
        "grh": grh,
        "commits": {"oai": commits["oai_commit"], "ns": commits["ns_commit"], "alp": commits["alp_commit"]},
        "skeletons": mil_skels + alp_skels,
        "alpoge_matrix": matrix,
        "glossary_tables": glossary_tables,
        "source_tables": source_tables,
    }

    payload_json = json.dumps(payload, separators=(",", ":"))
    tpl = (MAP_DIR / "template.html").read_text(encoding="utf-8")
    assert "__DATA__" in tpl
    html = tpl.replace("__DATA__", payload_json, 1)
    out = MAP_DIR / "index.html"
    out.write_text(html, encoding="utf-8")
    print(f"Wrote {out} ({len(html):,} bytes), skeletons={len(payload['skeletons'])} (mil={len(mil_skels)}, alp={len(alp_skels)})")


if __name__ == "__main__":
    main()
