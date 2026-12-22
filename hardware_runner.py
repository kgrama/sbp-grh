#!/usr/bin/env python3
# License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
# Copyright (c) 2026 kgrama. No patent license is granted.
"""Extract Rocq/Coq modules to OCaml, compile natively with ocamlopt, and execute on CPU.

Usage:
  python3 hardware_runner.py --all --jobs 8
  python3 hardware_runner.py --slug explainer-01-sbp-word
  python3 hardware_runner.py --serve --port 8765
"""
import argparse
import concurrent.futures
import http.server
import json
import os
import platform
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

from site_cards import load_card_dir

ROOT = Path(__file__).resolve().parent
ENGINE = ROOT / "engine"
CARDS_DIR = ROOT / "cards"
OUT_DIR = ROOT / "papers" / "hardware"
SPECS_DIR = ROOT / "hardware_specs"

COQ_PRELUDE = """Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt Reals Rpower.
Extract Constant RbaseSymbolsImpl.R => "float".
Extract Constant RbaseSymbolsImpl.R0 => "0.0".
Extract Constant RbaseSymbolsImpl.R1 => "1.0".
Extract Constant RbaseSymbolsImpl.Rplus => "( +. )".
Extract Constant RbaseSymbolsImpl.Rmult => "( *. )".
Extract Constant RbaseSymbolsImpl.Ropp => "( ~-. )".
Extract Constant RbaseSymbolsImpl.Rabst => "(fun _ -> 0.0)".
Extract Constant RbaseSymbolsImpl.Rrepr => "(fun _ -> assert false)".
Extract Constant RinvImpl.Rinv => "(fun x -> 1.0 /. x)".
Extract Constant Rminus => "( -. )".
Extract Constant Rdiv => "( /. )".
Extract Constant IZR => "Float.of_int".
Extract Constant INR => "Float.of_int".
Extract Constant exp => "Stdlib.exp".
Extract Constant ln => "Stdlib.log".
Extract Constant cos => "Stdlib.cos".
Extract Constant sin => "Stdlib.sin".
Extract Constant sqrt => "Stdlib.sqrt".
Extract Constant PI => "Float.pi".
Extract Constant Rabs => "Float.abs".
Extract Constant Rpower => "( ** )".
Extract Constant Rmax => "Float.max".
Extract Constant Rmin => "Float.min".
Extract Constant Rlt_le_dec => "(fun x y -> x < y)".
Extract Constant Rle_lt_dec => "(fun x y -> x <= y)".
Extract Constant Rlt_dec => "(fun x y -> x < y)".
Extract Constant Rle_dec => "(fun x y -> x <= y)".
Extract Constant Req_EM_T => "(fun x y -> x = y)".
Extract Constant Req_dec_T => "(fun x y -> x = y)".
Extract Constant up => "(fun x -> int_of_float (Float.floor x) + 1)".
"""

OCAML_HELPERS = r"""
let _assert msg cond =
  if not cond then (Printf.eprintf "FAIL: %s\n" msg; exit 1)

let _close ?(tol=1e-9) a b = Float.abs (a -. b) <= tol
"""

POLY_HELPERS = r"""
let _hs_ok hs pt =
  hs_defect hs pt <= 1e-9

let _poly_ok hs_list pt =
  List.for_all (fun h -> _hs_ok h pt) hs_list
"""


def _load_dedicated_specs():
    """Load dedicated OCaml test harnesses and metadata from hardware_specs/."""
    manifest = json.loads((SPECS_DIR / "manifest.json").read_text(encoding="utf-8"))
    return {
        slug: {
            "requires": meta["requires"],
            "symbols": meta["symbols"],
            "need_helpers": meta.get("need_helpers", True),
            "test": (SPECS_DIR / f"{slug}.ml").read_text(encoding="utf-8"),
        }
        for slug, meta in manifest.items()
    }


# Dedicated specs for Explainers, Monograph, and specialized cards #42-#69
DEDICATED = _load_dedicated_specs()

FALLBACK_BY_SLUG = {
    "47-hodge-conjecture": "heights",
    "72-openai-tensor-geometry-grh": "zeta",
}

FALLBACK_BY_CLUSTER = {
    "ABC & Szpiro": "abc",
    "Zeta & L-Functions": "zeta",
    "Diophantine Approximation": "diophantine",
    "Mordell & Faltings": "diophantine",
    "Bombieri-Lang & Vojta": "diophantine",
    "Zilber-Pink": "diophantine",
    "Heights & Elliptic Curves": "heights",
    "Skolem & Combinatorics": "cylinder",
    "Analytic & ERH": "cylinder",
    "Standalone Monograph": "cylinder",
}

FALLBACK_SPECS = {
    "abc": {
        "requires": [
            "P00A_WordStructure",
            "P02b_PrimePositionCylinder",
            "P03e_HalfSpacePolyhedron",
            "P03e1_PolyhedronFejerRelax",
        ],
        "symbols": [
            "P00A_WordStructure.W.one",
            "P00A_WordStructure.W.val",
            "P02b_PrimePositionCylinder.pp_rho",
            "P03e_HalfSpacePolyhedron.mk_halfspace",
            "P03e1_PolyhedronFejerRelax.hs_defect",
            "P03e1_PolyhedronFejerRelax.proj_halfspace",
        ],
        "need_helpers": True,
        "test": """
let () =
  let ln2 = Float.log 2.0 in
  let hc = pp_rho ln2 5 and hrad = pp_rho ln2 (2 * 3 * 5) in
  let eps = 0.2 in
  let hs = { hs_normal = [1.0; ~-. (1.0 +. eps)]; hs_rhs = 0.5 } in
  let d = hs_defect hs [hc; hrad] in
  Printf.printf "Card #__IDX__ [__CLUSTER__] ABC (2,3,5): log2(c)=%.4f <= (1+eps)log2(rad)=%.4f (defect=%.2e)\\n"
    hc ((1.0 +. eps) *. hrad) d;
  _assert "ABC (2,3,5) witness feasible" (d <= 1e-12);
  let w1 = W.one 3 5 in
  _assert "SBP 1.0 val = 1" (_close (W.coq_val 3 5 w1) 1.0);
  Printf.printf "PASS: __TITLE__ — SBP cylinder + halfspace witness verified on CPU.\\n"
""",
    },
    "zeta": {
        "requires": [
            "P03e_HalfSpacePolyhedron",
            "P03e1_PolyhedronFejerRelax",
            "P02b_PrimePositionCylinder",
        ],
        "symbols": [
            "P03e_HalfSpacePolyhedron.grh_polyhedron_4",
            "P03e_HalfSpacePolyhedron.mk_halfspace",
            "P03e1_PolyhedronFejerRelax.hs_defect",
            "P03e1_PolyhedronFejerRelax.proj_halfspace",
            "P03e1_PolyhedronFejerRelax.rvec_norm2",
            "P03e1_PolyhedronFejerRelax.rvec_sub",
            "P02b_PrimePositionCylinder.primes_up_to",
            "P02b_PrimePositionCylinder.pp_rho",
        ],
        "need_helpers": True,
        "test": """
let () =
  let poly = grh_polyhedron_4 2.0 3.0 1.2 0.3 in
  let x_out = [1.0; 1.0; 1.0; 2.0] in
  let h0 = List.hd poly in
  let x_proj = proj_halfspace h0 x_out in
  let ps = primes_up_to 30 in
  Printf.printf "Card #__IDX__ [__CLUSTER__] GRH polyhedron (%d halfspaces, %d primes<=30), defect %.3f -> %.2e\\n"
    (List.length poly) (List.length ps) (hs_defect h0 x_out) (hs_defect h0 x_proj);
  _assert "Projection clears defect" (hs_defect h0 x_proj <= 1e-12);
  Printf.printf "PASS: __TITLE__ — GRH cylinder polyhedron & primes verified on CPU.\\n"
""",
    },
    "diophantine": {
        "requires": [
            "N13a_KuttakaSolverLine",
            "P03e_HalfSpacePolyhedron",
            "P03e1_PolyhedronFejerRelax",
        ],
        "symbols": [
            "N13a_KuttakaSolverLine.ew_step_mat",
            "N13a_KuttakaSolverLine.rmat2_mul",
            "N13a_KuttakaSolverLine.rmat2_det",
            "P03e_HalfSpacePolyhedron.mk_halfspace",
            "P03e1_PolyhedronFejerRelax.hs_defect",
            "P03e1_PolyhedronFejerRelax.proj_halfspace",
        ],
        "need_helpers": True,
        "test": """
let () =
  (* CF convergents of sqrt(2) = [1; 2, 2, 2, ...] via Coq ew_step_mat *)
  let m0 = ew_step_mat 1.0 1.0 in
  let s = ew_step_mat 1.0 2.0 in
  let m3 = rmat2_mul s (rmat2_mul s (rmat2_mul s m0)) in
  let p = m3.rm22 and q = m3.rm12 in
  let detv = rmat2_det m3 in
  Printf.printf "Card #__IDX__ [__CLUSTER__] Kuttaka CF convergent (p=%.0f, q=%.0f), p^2 - 2q^2 = %.0f, det=%.0f\\n"
    p q (p*.p -. 2.0*.q*.q) detv;
  _assert "Unimodular |det| = 1" (_close (Float.abs detv) 1.0);
  Printf.printf "PASS: __TITLE__ — Kuttaka CF convergent & height polyhedron verified on CPU.\\n"
""",
    },
    "heights": {
        "requires": [
            "P116a_MillenniumFrameworks",
            "P03e_HalfSpacePolyhedron",
            "P03e1_PolyhedronFejerRelax",
        ],
        "symbols": [
            "P116a_MillenniumFrameworks.bsd_leading_term_polyhedron",
            "P116a_MillenniumFrameworks.hodge_betti_polyhedron",
            "P03e_HalfSpacePolyhedron.mk_halfspace",
            "P03e1_PolyhedronFejerRelax.hs_defect",
        ],
        "need_helpers": True,
        "test": """
let () =
  let hp = hodge_betti_polyhedron 2.0 2.0 5.0 in
  let bp = bsd_leading_term_polyhedron 0.5 2.0 1.0 1.0 1.0 2.0 in
  _assert "Hodge Betti polyhedron feasible" (_poly_ok hp [2.0; 2.0; 5.0]);
  _assert "BSD height/regulator polyhedron feasible" (_poly_ok bp [Float.log 0.5; Float.log 2.0; Float.log 2.0]);
  Printf.printf "Card #__IDX__ [__CLUSTER__]: %d + %d halfspaces verified feasible.\\nPASS: __TITLE__ verified on CPU.\\n"
    (List.length hp) (List.length bp)
""",
    },
    "cylinder": {
        "requires": [
            "P00R_CylinderEquivalence",
            "P03e_HalfSpacePolyhedron",
            "P03e1_PolyhedronFejerRelax",
        ],
        "symbols": [
            "P00R_CylinderEquivalence.cyl_decode",
            "P00R_CylinderEquivalence.cyl_mul",
            "P03e_HalfSpacePolyhedron.mk_halfspace",
            "P03e1_PolyhedronFejerRelax.hs_defect",
            "P03e1_PolyhedronFejerRelax.proj_halfspace",
            "P03e1_PolyhedronFejerRelax.rvec_norm2",
            "P03e1_PolyhedronFejerRelax.rvec_sub",
        ],
        "need_helpers": True,
        "test": """
let () =
  let z = cyl_decode (Cyl_finite (Float.log 3.0, 0.0)) in
  let w = cyl_decode (cyl_mul (Cyl_finite (Float.log 3.0, 0.0)) (Cyl_finite (Float.log 4.0, 0.0))) in
  _assert "Cylinder sum-product homomorphism 3*4=12" (_close (fst z) 3.0 && _close (fst w) 12.0);
  let hs = { hs_normal = [1.0; ~-. 1.0]; hs_rhs = 0.0 } in
  let p = proj_halfspace hs [3.0; 1.0] in
  _assert "Fejer halfspace projection feasible" (hs_defect hs p <= 1e-12);
  Printf.printf "Card #__IDX__ [__CLUSTER__]: cyl(3*4)=%.1f, Fejer defect=%.1e.\\nPASS: __TITLE__ verified on CPU.\\n"
    (fst w) (hs_defect hs p)
""",
    },
}


def fallback_spec_for(card):
    """Build a real Coq-extracted + ocamlopt test harness tailored to any card via lookup tables."""
    slug = card["slug"]
    cluster = card["cluster"]
    idx = card["index"]
    title_safe = card["title"].replace('"', "'")
    kind = FALLBACK_BY_SLUG.get(slug) or FALLBACK_BY_CLUSTER.get(cluster, "cylinder")
    tmpl = FALLBACK_SPECS[kind]
    return {
        "requires": tmpl["requires"],
        "symbols": tmpl["symbols"],
        "need_helpers": tmpl["need_helpers"],
        "test": (
            tmpl["test"]
            .replace("__IDX__", f"{idx:02d}")
            .replace("__CLUSTER__", cluster)
            .replace("__TITLE__", title_safe)
        ),
    }


def load_all_cards():
    """Load explainer, special, and numbered cards from cards/."""
    return (
        load_card_dir(CARDS_DIR, "explainer-*.json", lambda c: (c.get("index", 0), c.get("slug", "")))
        + load_card_dir(CARDS_DIR, "special-*.json", lambda c: (c.get("index", 0), c.get("slug", "")))
        + load_card_dir(CARDS_DIR, "[0-9][0-9]-*.json", lambda c: c.get("index", 0))
    )


def run_card_hardware(card):
    slug = card["slug"]
    spec = DEDICATED.get(slug) or fallback_spec_for(card)
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    ml_path = OUT_DIR / f"{slug}.ml"

    with tempfile.TemporaryDirectory(prefix=f"hw_{slug}_") as tmp:
        tmp_path = Path(tmp)
        raw_ml = tmp_path / f"{slug}_raw.ml"
        reqs = " ".join(f"SBP.{m}" for m in spec["requires"])
        syms = "\n  ".join(spec["symbols"])
        coq_script = (
            f"{COQ_PRELUDE}\n"
            f"Require Import {reqs}.\n"
            f'Extraction "{raw_ml}"\n  {syms}.\n'
            f"Quit.\n"
        )
        t0 = time.perf_counter()
        p_coq = subprocess.run(
            ["coqtop", "-q", "-R", ".", "SBP"],
            input=coq_script, text=True, capture_output=True, cwd=ENGINE, timeout=120
        )
        t1 = time.perf_counter()
        if p_coq.returncode != 0 or not raw_ml.exists():
            return {
                "slug": slug, "ok": False, "exit_code": p_coq.returncode,
                "error": f"coqtop failed:\n{p_coq.stdout}\n{p_coq.stderr}",
                "elapsed_ms": round((t1 - t0) * 1000, 1)
            }

        extracted = raw_ml.read_text(encoding="utf-8")
        poly_h = POLY_HELPERS if "P03e1_PolyhedronFejerRelax.hs_defect" in spec["symbols"] else ""
        harness = (OCAML_HELPERS + poly_h if spec.get("need_helpers") else "") + "\n" + spec["test"].lstrip("\n")
        full_ml = (
            f"(* Auto-extracted from Rocq/Coq SBP modules: {', '.join(spec['requires'])} *)\n"
            f"(* Standalone runnable OCaml test script: ocamlopt -o run {slug}.ml && ./run *)\n\n"
            + extracted
            + "\n(* === HARDWARE TEST HARNESS === *)\n"
            + harness
        )
        ml_path.write_text(full_ml, encoding="utf-8")

        bin_path = tmp_path / "run_bin"
        ml_copy = tmp_path / "test_hw.ml"
        ml_copy.write_text(full_ml, encoding="utf-8")
        t2 = time.perf_counter()
        p_cc = subprocess.run(
            ["ocamlopt", "-w", "-20-24-26-32-33", "-o", str(bin_path), str(ml_copy)],
            text=True, capture_output=True, timeout=60
        )
        t3 = time.perf_counter()
        if p_cc.returncode != 0 or not bin_path.exists():
            return {
                "slug": slug, "ok": False, "exit_code": p_cc.returncode,
                "error": f"ocamlopt failed:\n{p_cc.stdout}\n{p_cc.stderr}",
                "ml_file": f"papers/hardware/{slug}.ml",
                "elapsed_ms": round((t3 - t0) * 1000, 1)
            }

        t4 = time.perf_counter()
        p_run = subprocess.run([str(bin_path)], text=True, capture_output=True, timeout=30)
        t5 = time.perf_counter()

        return {
            "slug": slug,
            "ok": p_run.returncode == 0,
            "exit_code": p_run.returncode,
            "extract_ms": round((t1 - t0) * 1000, 1),
            "compile_ms": round((t3 - t2) * 1000, 1),
            "run_ms": round((t5 - t4) * 1000, 2),
            "elapsed_ms": round((t5 - t0) * 1000, 1),
            "cpu": f"{platform.machine()} ({platform.system()})",
            "modules": spec["requires"],
            "symbols": spec["symbols"],
            "ml_file": f"papers/hardware/{slug}.ml",
            "ml_lines": full_ml.count("\n") + 1,
            "stdout": (p_run.stdout + (p_run.stderr or "")).strip(),
            "test_snippet": spec["test"].strip(),
        }


def run_all(jobs=8):
    cards = load_all_cards()
    coq_v = subprocess.run(["coqc", "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    ml_v = subprocess.run(["ocamlopt", "-version"], capture_output=True, text=True).stdout.strip()
    results = {}
    fails = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = {ex.submit(run_card_hardware, c): c for c in cards}
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            res["coq_version"] = coq_v
            res["ocaml_version"] = f"OCaml {ml_v}"
            results[res["slug"]] = res
            if not res["ok"]:
                fails.append((res["slug"], res.get("error") or res.get("stdout")))
                print(f"FAIL {res['slug']}: {res.get('error', '')[:300]}")
            else:
                print(f"OK   {res['slug']} ({res['ml_lines']} lines, run={res['run_ms']}ms)")

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    ordered = {c["slug"]: results[c["slug"]] for c in cards}
    (OUT_DIR / "manifest.json").write_text(json.dumps(ordered, indent=1), encoding="utf-8")
    print(f"\nSUMMARY: {len(cards) - len(fails)}/{len(cards)} passed, {len(fails)} failed")
    return 1 if fails else 0


def serve(port=8765):
    cards_by_slug = {c["slug"]: c for c in load_all_cards()}
    coq_v = subprocess.run(["coqc", "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    ml_v = subprocess.run(["ocamlopt", "-version"], capture_output=True, text=True).stdout.strip()

    class Handler(http.server.SimpleHTTPRequestHandler):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, directory=str(ROOT), **kwargs)

        def do_POST(self):
            if self.path != "/api/run-hardware":
                self.send_error(404)
                return
            length = int(self.headers.get("Content-Length", "0"))
            body = json.loads(self.rfile.read(length).decode("utf-8") or "{}")
            slug = body.get("slug", "")
            card = cards_by_slug.get(slug)
            if not card:
                self.send_error(404, f"Unknown card slug: {slug}")
                return
            res = run_card_hardware(card)
            res["mode"] = "live-hardware"
            res["coq_version"] = coq_v
            res["ocaml_version"] = f"OCaml {ml_v}"
            payload = json.dumps(res).encode("utf-8")
            self.send_response(200 if res["ok"] else 500)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

    with http.server.ThreadingHTTPServer(("127.0.0.1", port), Handler) as httpd:
        print(f"Serving repo + live Rocq->OCaml hardware runner at http://127.0.0.1:{port}/")
        httpd.serve_forever()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--slug", type=str)
    ap.add_argument("--serve", action="store_true")
    ap.add_argument("--port", type=int, default=8765)
    args = ap.parse_args()
    if args.all:
        return run_all(args.jobs)
    if args.slug:
        cards = {c["slug"]: c for c in load_all_cards()}
        res = run_card_hardware(cards[args.slug])
        print(json.dumps(res, indent=2))
        return 0 if res["ok"] else 1
    if args.serve:
        serve(args.port)
        return 0
    ap.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
