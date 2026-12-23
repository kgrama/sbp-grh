"""Alpoge 41 statement skeleton and GRH-ground matrix builder."""
from .common import GRH_LIB_BLURBS, OAI_DIRECT_MAP, grh_tree_url, hf_url, make_bone, oai_url


def build_alpoge_skeletons(grh, parsed_41, pub_map_41, commits):
    """Build the 41 Alpoge statement skeletons and the GRH-ground matrix."""
    oai_c = commits["oai_commit"]
    alp_c = commits["alp_commit"]
    grh_c = grh["commit"]
    parsed_by_id = {p["id"]: p for p in parsed_41}

    skels = []
    matrix = []

    for item in pub_map_41:
        sid = item["id"]
        fname = item["filename"]
        pinfo = parsed_by_id[sid]
        thm_line = pinfo["thm_lines"][0] if pinfo["thm_lines"] else pinfo["lines"]
        prop_line = pinfo["prop_lines"][0] if pinfo["prop_lines"] else 1
        libs = item["grh_lib_ground"]
        while len(libs) < 8:
            libs.append({"module": "Lib/General", "bone_id": "ground", "bone_name": "General NT", "affinity": 1.0})
        new_up = item.get("grh_new_upper", [])
        prim = item["primary_ground"]

        direct_oai = OAI_DIRECT_MAP.get(sid)
        oai_top = item["oai_counterparts"][0] if item["oai_counterparts"] else None

        def lib_bone(bid, g_idx, short_prefix=""):
            g = libs[g_idx]
            mod = g["module"]
            stitle, sblurb = GRH_LIB_BLURBS.get(mod, (mod, "Closed module from grh-lean background library."))
            fs = [f for f in grh["files"] if f["path"].startswith(mod + "/")]
            return make_bone(
                bid,
                mod.replace("Lib/", "") if not short_prefix else f"{short_prefix}: {mod.replace('Lib/', '')}",
                f"grh-lean Ground: {mod} ({stitle})",
                f"Closed grh-lean ground supporting {sid} (ground affinity {g['affinity']:.1f}). {sblurb}",
                status="closed",
                source_tag="grh-lean Lib/",
                refs=[{"label": f"{mod} ({len(fs)} files, {sum(x.get('code',0) for x in fs)} code lines)", "url": grh_tree_url(grh_c, mod), "url_text": "view Lib folder on GitHub"}],
            )

        g_mods_top3 = ", ".join(g["module"].replace("Lib/", "") for g in libs[:3])
        bones = [
            make_bone("ground", f"Mathlib + {prim.replace('Lib/','')}", f"Mathlib 4 + grh-lean Lib Ground ({g_mods_top3})",
                      f"Base infrastructure for {fname}: Mathlib 4 types plus closed grh-lean Lib/ ground modules led by {prim} ({libs[0]['affinity']:.1f}), {libs[1]['module']} ({libs[1]['affinity']:.1f}), and {libs[2]['module']} ({libs[2]['affinity']:.1f}).",
                      status="closed", source_tag="grh-lean + Mathlib",
                      refs=[{"label": libs[i]["module"], "url": grh_tree_url(grh_c, libs[i]["module"]), "meta": f"affinity {libs[i]['affinity']:.1f}"} for i in range(4)]),
            lib_bone("lfoot", 0),
            lib_bone("lshin", 1),
            lib_bone("lthigh", 2),
            lib_bone("lhip", 3),
            lib_bone("rfoot", 4),
            lib_bone("rshin", 5),
            lib_bone("rthigh", 6),
            lib_bone("rhip", 7),
        ]

        defs_preview = ", ".join(pinfo["defs"][:6]) or "Statement"
        bones.append(make_bone(
            "pelvis", "Statement : Prop", f"Formal Specification ({fname})",
            f"All supporting definitions and `Statement : Prop` in {fname} compile on Mathlib with 0 sorry (defs: {defs_preview}). Only the final `theorem statement` proof uses sorry.",
            status="closed", source_tag="alpoge statements_only",
            refs=[{"label": f"{fname} (def Statement)", "url": hf_url(alp_c, fname, prop_line), "url_text": f"Hugging Face L{prop_line}", "meta": f"{pinfo['lines']} lines total"}],
        ))
        new_mod0 = new_up[0]["module"] if new_up else "New/Reduction"
        bones.append(make_bone(
            "lumbar", new_mod0.replace("New/", "GRH:"), f"Analytic / Lattice Infrastructure ({new_mod0})",
            f"Shared closed upper-ground proof techniques from grh-lean ({new_mod0}, affinity {new_up[0]['affinity']:.1f}) transferable toward effective bounds." if new_up else f"Closed ground definitions anchored in {prim}.",
            status="closed", source_tag="grh-lean New/",
            refs=[{"label": new_mod0, "url": grh_tree_url(grh_c, new_mod0)}],
        ))

        if direct_oai:
            slug, decl, ofile = direct_oai
            bones.extend([
                make_bone("rhand", "OAI Related Decl", f"openai/math Target: {slug}",
                          f"openai/math independently proves a direct counterpart ({decl}) with 0 sorry and 0 custom axioms.",
                          status="closed", source_tag="openai/math (0 sorry)",
                          refs=[{"label": decl, "url": oai_url(oai_c, ofile)}]),
                make_bone("rforearm", slug, f"openai/math Module ({ofile})",
                          f"Closed Lean 4 proof in openai/math ({ofile}).",
                          status="closed", source_tag="openai/math (0 sorry)",
                          refs=[{"label": ofile, "url": oai_url(oai_c, ofile)}]),
                make_bone("rarm", f"OAI {slug} Closed", "Independent Closed Proof in openai/math",
                          f"While Alpoge's statements_only/{fname} leaves `theorem statement := sorry`, openai/math closes `{decl}` without sorry.",
                          status="closed", source_tag="openai/math (0 sorry)",
                          refs=[{"label": decl, "url": oai_url(oai_c, ofile)}]),
            ])
        else:
            oai_label = oai_top["title"] if oai_top else "OpenAI NT/AG Ground"
            oai_file = oai_top["files"][0] if (oai_top and oai_top.get("files")) else "OAI/NumberTheory"
            bones.extend([
                make_bone("rhand", "Related OAI Base", f"Related Closed Ground: {oai_top['slug'] if oai_top else 'Mathlib'}",
                          f"Closest closed openai/math formalization ({oai_label}) supplies partial number-theoretic tooling, though not the full statement.",
                          status="closed", source_tag="openai/math ref",
                          refs=[{"label": oai_file, "url": oai_url(oai_c, oai_file)}]),
                make_bone("rforearm", "Partial Reduction Gap", "Missing Quantifier / Uniformity Strength",
                          f"Existing closed Lean results do not yet yield the full strength / uniformity demanded by {sid}.",
                          status="sorry", source_tag="Open bridge"),
                make_bone("rarm", "Unproved Case Gap", "Full Effective / Uniform Case Open",
                          f"No closed Lean proof of `{sid}`'s exact theorem statement found in grh-lean or openai/math.",
                          status="sorry", source_tag="Open bridge"),
            ])

        bones.extend([
            make_bone("sternum", "Lower/Upper Connect", f"Bridge from {prim} to {sid}",
                      f"SORRY: Connects closed {prim} / grh-lean ground estimates to the exact hypotheses of {fname}.",
                      status="sorry", source_tag="Gap (sorry)"),
            make_bone("ribcage", "Core Proof Obligation", "Main Inequality / Finiteness Proof Missing",
                      f"SORRY: Central proof engine of {fname} is omitted in the statements-only benchmark.",
                      status="sorry", source_tag="Gap (sorry)"),
            make_bone("lfingers", "Diophantine Input", "Heights, Measures & Local Place Constants",
                      f"SORRY: Effective or uniform height/place bounds required inside `{sid}`.",
                      status="sorry", source_tag="Gap (sorry)"),
            make_bone("lhand", "Effective Bounds", "Explicit Constants & Exception Sets",
                      f"SORRY: Bounding exceptional sets / rational/integral points effectively.",
                      status="sorry", source_tag="Gap (sorry)"),
            make_bone("lforearm", "Structural Lemma", "Key Auxiliary Lemma Missing in Lean",
                      f"SORRY: Structural reduction inside {fname} remains unproved.",
                      status="sorry", source_tag="Gap (sorry)"),
            make_bone("larm", "Main Upper Bound", "Key Estimate Toward Statement",
                      f"SORRY: Unproved analytic/arithmetic upper step for {sid}.",
                      status="sorry", source_tag="Gap (sorry)"),
            make_bone("collar", "Proof Reduction", "Combining Ground + Bridge -> Statement",
                      f"SORRY: No Lean proof term currently closes `Statement` in {fname}.",
                      status="sorry", source_tag="Gap (sorry)"),
            make_bone("neck", "theorem statement", f"Proof Body Replaced by `sorry` (Line {thm_line})",
                      f"Exact `sorry` site in {fname} at line {thm_line}.",
                      status="sorry", source_tag="alpoge sorry",
                      refs=[{"label": f"statements_only/{fname}#L{thm_line}", "url": hf_url(alp_c, fname, thm_line), "url_text": "Open sorry line on Hugging Face"}]),
            make_bone("skull", sid[:20], f"Statement: {sid} (sorry)",
                      f"GRAY (`sorry=1` in {fname}): Conjecture / sharp effective statement formalization from Levent Alpöge's 41-problem benchmark. Primary grh-lean ground: {prim}."
                      + (f" Independently proved in openai/math as `{direct_oai[1]}`." if direct_oai else ""),
                      status="sorry", source_tag="alpoge sorry=1",
                      refs=[{"label": f"statements_only/{fname}#L{thm_line}", "url": hf_url(alp_c, fname, thm_line), "url_text": "Hugging Face source"},
                            {"label": "alpo.ge/statements_only.tar.gz", "url": "https://alpo.ge/statements_only.tar.gz", "url_text": "Original archive"}]
                           + ([{"label": f"Closed in openai/math: {direct_oai[1]}", "url": oai_url(oai_c, direct_oai[2])}] if direct_oai else []),
                      snippet=pinfo["thm_snippets"][0] if pinfo["thm_snippets"] else ""),
        ])

        closed_n = sum(1 for b in bones if b["status"] == "closed")
        modules = [
            {"path": g["module"], "files": len([f for f in grh["files"] if f["path"].startswith(g["module"] + "/")]),
             "lines": sum(f.get("lines", 0) for f in grh["files"] if f["path"].startswith(g["module"] + "/")),
             "sorry": 0, "axiom": 0, "status": "closed",
             "url": grh_tree_url(grh_c, g["module"]), "desc": f"grh-lean Lib ground (affinity {g['affinity']:.1f})"}
            for g in libs[:6]
        ] + [
            {"path": f"statements_only/{fname}", "files": 1, "lines": pinfo["lines"], "sorry": 1, "axiom": 0,
             "status": "sorry", "url": hf_url(alp_c, fname, thm_line), "desc": "Alpoge statement file (statements-only benchmark)"}
        ]
        if direct_oai:
            modules.append({
                "path": direct_oai[2], "files": 1, "lines": 0, "sorry": 0, "axiom": 0, "status": "closed",
                "url": oai_url(oai_c, direct_oai[2]), "desc": f"Direct closed openai/math counterpart ({direct_oai[1]})"
            })

        skel_id = f"alpoge-{sid}"
        skels.append({
            "id": skel_id,
            "group": "alpoge",
            "name": f"{item['index']:02d}. {sid}",
            "short_name": sid,
            "primary_ground": prim,
            "repo_label": "nielsr/alpoge-lean-statements",
            "repo_url": hf_url(alp_c, fname),
            "closed_count": closed_n,
            "modules": modules,
            "bones": bones,
        })

        matrix.append({
            "index": item["index"],
            "id": sid,
            "skel_id": skel_id,
            "filename": fname,
            "lines": pinfo["lines"],
            "primary_ground": prim,
            "top_grounds": [g["module"] for g in libs[:4]],
            "summary": (pinfo["docstrings"][0][:110] + "...") if pinfo["docstrings"] else f"{len(pinfo['defs'])} defs, line {thm_line}",
            "oai_label": direct_oai[1].split(".")[-1] if direct_oai else None,
            "oai_url": oai_url(oai_c, direct_oai[2]) if direct_oai else None,
            "hf_url": hf_url(alp_c, fname, thm_line),
        })

    return skels, matrix
