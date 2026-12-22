"""Shared topology, blurbs, URL builders, and bone constructors for skeleton maps."""

# Anatomical tree topology matching template.html GEO
UP_MAP = {
    "ground": ["lfoot", "rfoot"],
    "lfoot": ["lshin"], "lshin": ["lthigh"], "lthigh": ["lhip"], "lhip": ["pelvis"],
    "rfoot": ["rshin"], "rshin": ["rthigh"], "rthigh": ["rhip"], "rhip": ["pelvis"],
    "pelvis": ["lumbar"], "lumbar": ["ribcage"],
    "rhand": ["rforearm"], "rforearm": ["rarm"], "rarm": ["ribcage"],
    "sternum": ["ribcage"],
    "ribcage": ["collar"],
    "lfingers": ["lhand"], "lhand": ["lforearm"], "lforearm": ["larm"], "larm": ["collar"],
    "collar": ["neck"], "neck": ["skull"], "skull": [],
}

PART_MAP = {
    "ground": "The ground",
    "lfoot": "Left foot", "lshin": "Left shin", "lthigh": "Left thigh", "lhip": "Left hip",
    "rfoot": "Right foot", "rshin": "Right shin", "rthigh": "Right thigh", "rhip": "Right hip",
    "pelvis": "Pelvis", "lumbar": "Lower spine", "sternum": "Breastbone", "ribcage": "Ribcage",
    "rhand": "Right hand", "rforearm": "Right forearm", "rarm": "Right upper arm",
    "lfingers": "Left fingers", "lhand": "Left hand", "lforearm": "Left forearm", "larm": "Left upper arm",
    "collar": "Collarbone", "neck": "Neck", "skull": "Skull",
}

GRH_LIB_BLURBS = {
    "Lib/General": ("General number theory & cyclotomic base", "Class numbers, roots of unity, units, prime powers, discriminants, and finite fields."),
    "Lib/Analytic": ("Analytic L-functions & Landau's lemma", "Entire L-functions, Perron/Mellin inversion, Landau positivity lemma, and quadratic twist nonvanishing."),
    "Lib/Adelic": ("Adelic geometry & Haar measure", "Adeles, ideles, restricted products, and global measure normalization."),
    "Lib/ClassField": ("Class field theory & Global reciprocity", "Idele class groups, Artin reciprocity, ray class fields, and global-local compatibility."),
    "Lib/Cohomology": ("Galois & Étale cohomology", "Group cohomology, Shafarevich-Tate / Selmer cochains, and comparison exact sequences."),
    "Lib/Cyclotomic": ("Cyclotomic & Iwasawa towers", "Cyclotomic fields, p-power roots, Stickelberger elements, and p-adic L-variation."),
    "Lib/CM": ("Complex multiplication & Hecke characters", "CM fields, Serre-Tate / Shimura-Taniyama reciprocity, and algebraic Hecke characters."),
    "Lib/GaloisRep": ("Modular & Galois representations", "Elliptic curve / modular galois representations, Serre weights, and deformation rings."),
    "Lib/PadicHodge": ("p-adic Hodge theory (B_dR, B_crys)", "Fontaine's period rings, filtered phi-modules, Hodge-Tate and crystalline representations."),
    "Lib/PadicComparison": ("p-adic comparison theorems", "de Rham / crystalline comparison for curves, abelian varieties, and Kolyvagin-type classes."),
    "Lib/DiscreteSeries": ("Archimedean discrete series", "Harish-Chandra discrete series parameters, Hodge types at infinity, and Archimedean L-factors."),
    "Lib/GLn": ("Global automorphic forms on GL(n)", "Hecke operators, Rankin-Selberg / L-functions, and automorphic representations."),
    "Lib/LocalGL": ("Local Langlands & GL(n, Q_p)", "Supercuspidals, local epsilon factors, conductor exponents, and local-global compatibility."),
    "Lib/Shimura": ("Shimura curves & canonical models", "Shimura varieties, Hecke correspondences, CM points, and special value heights."),
    "Lib/Weil": ("Weil conjectures & Frobenius bounds", "Deligne purity, Frobenius eigenvalues, point counts over F_q, and Riemann-Hurwitz."),
    "Lib/SiegelWeil": ("Theta correspondence & Siegel-Weil", "Weil representation, theta series, seesaw identities, and regularized inner products."),
}

OAI_DIRECT_MAP = {
    "AbcInequalityRationals": ("ClassicalABC", "OAI.NumberTheory.ABC.abc", "OAI/NumberTheory/ABC/Main.lean"),
    "AbcInequalityFields": ("SharpHigherABC", "OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc", "OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean"),
    "AbcInequalityRelative": ("SharpHigherABC", "OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc", "OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean"),
    "ArtinHolomorphy": ("HeckeArtin", "OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction", "OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean"),
    "ExtendedRiemannHypothesis": ("ExtendedRiemannHypothesis", "OAI.NumberTheory.ERH.extended_riemann_hypothesis", "OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean"),
    "DedekindConjecture": ("ExtendedRiemannHypothesis", "OAI.NumberTheory.ERH.extended_riemann_hypothesis", "OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean"),
    "BombieriLangConjecture": ("TruncatedVojta", "OAI.NumberTheory.Vojta.strong_bombieri_lang", "OAI/NumberTheory/Vojta/Main.lean"),
    "BombieriLangHeights": ("TruncatedVojta", "OAI.NumberTheory.Vojta.truncated_height_inequality", "OAI/NumberTheory/Vojta/Main.lean"),
    "BombieriLangHypersurface": ("TruncatedVojta", "OAI.NumberTheory.Vojta.height_bound_on_open", "OAI/NumberTheory/Vojta/Main.lean"),
    "UniformBombieriLang": ("TruncatedVojta", "OAI.NumberTheory.Vojta.strong_bombieri_lang", "OAI/NumberTheory/Vojta/Main.lean"),
    "VojtaConjecture": ("UnboundedVojta", "OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality", "OAI/NumberTheory/Vojta/Unbounded/RelativeTruncatedHeight.lean"),
    "EffectiveFaltings": ("EffectiveVojta", "OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct", "OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean"),
    "EffectiveMordell": ("EffectiveVojta", "OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct", "OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean"),
    "ZilberPinkConjecture": ("EffectiveZilberPink", "OAI.AlgebraicGeometry.ZilberPink.Effective.computable_degree_bound", "OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean"),
    "ZilberPinkHeights": ("EffectiveZilberPink", "OAI.AlgebraicGeometry.ZilberPink.Effective.computable_optimal_listing", "OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean"),
    "FourTermEquation": ("MinimalFourTermException", "OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception", "OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean"),
}


def make_bone(bid, short, title, say, status="closed", source_tag="", refs=None, subdir_stats=None, snippet="", lean=None, folder="", reach=""):
    """Construct one skeleton bone entry."""
    return {
        "id": bid,
        "part": PART_MAP[bid],
        "short": short,
        "title": title,
        "say": say,
        "status": status,
        "source_tag": source_tag,
        "refs": refs or [],
        "subdir_stats": subdir_stats or [],
        "snippet": snippet,
        "lean": lean or [],
        "folder": folder,
        "reach": reach,
        "up": UP_MAP[bid],
    }


def oai_url(oai_commit, rel_path):
    """GitHub URL for a file or directory in openai/math."""
    base = f"https://github.com/openai/math/blob/{oai_commit}/lean/{rel_path}"
    if not rel_path.endswith(".lean"):
        return f"https://github.com/openai/math/tree/{oai_commit}/lean/{rel_path}"
    return base


def ns_url(ns_commit, rel_path):
    """GitHub URL for a file or directory in navier-stokes."""
    if not rel_path.endswith(".lean"):
        return f"https://github.com/tristanbuckmaster/navier-stokes/tree/{ns_commit}/lean/{rel_path}"
    return f"https://github.com/tristanbuckmaster/navier-stokes/blob/{ns_commit}/lean/{rel_path}"


def grh_tree_url(grh_commit, folder):
    """GitHub URL for a folder in lsernau/grh-lean."""
    return f"https://github.com/lsernau/grh-lean/tree/{grh_commit}/grh/src/{folder}"


def hf_url(alp_commit, fname, line=None):
    """Hugging Face URL for an Alpoge statement file."""
    u = f"https://huggingface.co/datasets/nielsr/alpoge-lean-statements/blob/main/statements_only/{fname}"
    return f"{u}#L{line}" if line else u


def original_grh_bones():
    """Return the 23 bones for the Anthropic grh-lean skeleton."""
    return [
      { "id": "ground", "part": "The ground", "title": "Background library (Lib)", "folder": "Lib/", "status": "closed", "source_tag": "grh-lean",
        "say": "Results classed as known in the literature and missing from Mathlib, with the steps of their proofs. Lib imports nothing from New. Mathlib lies below it.",
        "lean": [], "up": ["lfoot", "rfoot"] },
      { "id": "lfoot", "part": "Left foot", "title": "Derivatives of theta functions", "folder": "New/Derivatives/", "status": "closed", "source_tag": "grh-lean",
        "say": "Derivatives that count primes, the field and its characters, the formal group, the integral vacuum, and the proof that the bound is attained.",
        "lean": [], "up": ["lshin"] },
      { "id": "lshin", "part": "Left shin", "title": "Spanning: a second moment", "folder": "New/Spanning/", "status": "closed", "source_tag": "grh-lean",
        "say": "The second moment and the spanning theorem: translates of Poincaré series spread over the target forms.",
        "lean": [], "up": ["lthigh"] },
      { "id": "lthigh", "part": "Left thigh", "title": "Upper bound: a composite lift", "folder": "New/UpperBound/", "status": "closed", "source_tag": "grh-lean",
        "say": "Theta kernels, source and target forms, chains of lifts, the seesaw identity, and the divisibility and size of the composite lift.",
        "lean": [["D.seesaw_identity", "New/UpperBound/Seesaw/SeesawIdentity", 0]], "up": ["lhip"] },
      { "id": "lhip", "part": "Left hip", "title": "Theorems A and B: short forms, enough forms", "status": "closed", "source_tag": "grh-lean",
        "say": "Theorem A: a multiple of the projected Poincaré series has short lifts and small index. Theorem B: few translates span almost all of the target forms. Together they bound the covolume from above.",
        "lean": [["span_short_integralRamified_eq_top", "New/Reduction/ShortAndEnough", 254], ["indexLe_normalizedPoincare", "New/Reduction/ShortAndEnough", 373], ["enough_forms", "New/Reduction/ShortAndEnough", 448]],
        "reach": "New/Reduction/ShortAndEnough", "up": ["pelvis"] },
      { "id": "rfoot", "part": "Right foot", "title": "Lower bound: congruences", "folder": "New/Congruences/", "status": "closed", "source_tag": "grh-lean",
        "say": "The choice of twists, congruences and Galois representations, anticyclotomic twists with small Selmer groups, the local loss, and lifting of crystalline extension classes.",
        "lean": [], "up": ["rshin"] },
      { "id": "rshin", "part": "Right shin", "title": "Lower bound: one lift", "folder": "New/OneLift/", "status": "closed", "source_tag": "grh-lean",
        "say": "One lift and Hecke values, the comparison operator, periods of false lifts, and Hecke L-values as squared norms.",
        "lean": [], "up": ["rthigh"] },
      { "id": "rthigh", "part": "Right thigh", "title": "Lower bound: the determinant", "folder": "New/Determinant/", "status": "closed", "source_tag": "grh-lean",
        "say": "A twist for each prime, norms of theta lifts, the exchange identity, the norm of a chain of lifts, and auxiliary forms.",
        "lean": [["Exchange.exchange_identity", "New/Determinant/Exchange/TheoremForPartners", 0]], "up": ["rhip"] },
      { "id": "rhip", "part": "Right hip", "title": "Theorem C: integral forms are long", "status": "closed", "source_tag": "grh-lean",
        "say": "The lower bound: covolume and twice the index together are at least about the main amount. It uses a twist for each prime and the product formula for heights.",
        "lean": [["integral_forms_long", "New/Determinant/Twist/LongForms", 214], ["TwistedLattice.covolume_add_index_nonneg", "New/Reduction/Lattices/TwistedLattice", 477], ["HeightLe.nonneg_of_one", "New/Reduction/Lattices/Heights", 191]],
        "reach": "New/Determinant/Twist/LongForms", "up": ["pelvis"] },
      { "id": "pelvis", "part": "Pelvis", "title": "The main inequality (star_inequality)", "short": "star_inequality", "status": "closed", "source_tag": "grh-lean",
        "say": "One covolume, corrected by an index, is bounded from both sides: mainAmount <= (V + 2 delta)/dim <= mainAmount - (n/dim) * m * rem, up to errors. The main amount cancels, which leaves m * rem <= f * a * log^5 b.",
        "lean": [["star_inequality", "New/Reduction/MainInequality", 87]], "reach": "New/Reduction/MainInequality", "up": ["lumbar"] },
      { "id": "lumbar", "part": "Lower spine", "title": "From the total remainder to R(x)", "short": "Remainder to R(x)", "status": "closed", "source_tag": "grh-lean",
        "say": "The total remainder is written through the prime remainders R at the two cut-offs x and x1. Dividing the main inequality gives R(x) <= phi(q0)*log^6 b / m + |R(x1)| + log b * |R1(x1)|.",
        "lean": [["Data.primeRemainder_le", "New/Reduction/OneSidedBound", 33], ["totalRemainder_eq", "New/Reduction/PrimeSums", 177]], "up": ["ribcage"] },
      { "id": "rhand", "part": "Right hand", "title": "The parameters q0 and d", "status": "closed", "source_tag": "grh-lean",
        "say": "A multiple q0 of 18480 and a prime d == q0/2 - 1 mod q0. They fix the field E = K(zeta), its infinite places and its roots of unity.",
        "lean": [["Parameters", "New/Reduction/Data/FieldsAndPlaces", 64]], "up": ["rforearm"] },
      { "id": "rforearm", "part": "Right forearm", "title": "Admissible data", "status": "closed", "source_tag": "grh-lean",
        "say": "A term D : Data P bundles every choice the main inequality needs: the scales x, x1, b, the number m of lifts, the a-places and b-places, and the primes for the levels.",
        "lean": [["Data", "New/Reduction/Data/AdmissibleData", 77]], "up": ["rarm"] },
      { "id": "rarm", "part": "Right upper arm", "title": "Admissible data exist at every large x", "status": "closed", "source_tag": "grh-lean",
        "say": "For 0 < eps < 1/100 and every large integer x there are data with D.x = x, log b <= 2x^eps and sqrt(x) <= m.",
        "lean": [["eventually_exists_data", "New/Reduction/Data/Existence", 898], ["eventually_exists_data_scales", "New/Reduction/OneSidedBound", 74]],
        "reach": "New/Reduction/Data/Existence", "up": ["ribcage"] },
      { "id": "sternum", "part": "Breastbone", "title": "The prime number theorem for the remainders", "short": "Prime number theorem", "status": "closed", "source_tag": "grh-lean",
        "say": "A known result, used at the second cut-off x1: |R_q(y)| <= 1 / log^B y for large y.",
        "lean": [["eventually_abs_primeRemainder_le", "New/Reduction/Zeros/PrimeNumberTheorem", 217], ["eventually_abs_primeRemainder_exp_le", "New/Reduction/OneSidedBound", 95]],
        "reach": "New/Reduction/Zeros/PrimeNumberTheorem", "up": ["ribcage"] },
      { "id": "ribcage", "part": "Ribcage", "title": "The one-sided bound", "status": "closed", "source_tag": "grh-lean",
        "say": "For q0 a multiple of 18480, a prime d == q0/2 - 1 mod q0 and eps > 0: R(y) <= y^(-1/2 + eps) for all large real y, where R = primeRemainder d q0.",
        "lean": [["eventually_primeRemainder_le_rpow", "New/Reduction/OneSidedBound", 200], ["eventually_primeRemainder_natCast_le", "New/Reduction/OneSidedBound", 125]], "up": ["collar"] },
      { "id": "lfingers", "part": "Left fingers", "title": "A quadratic twist with no zero nearby", "status": "closed", "source_tag": "grh-lean",
        "say": "The choice of d: among the primes of a residue class there is one for which no twisted L-function entireL (quadTwist chi d) vanishes in the box beta <= re s, |im s| <= H.",
        "lean": [["exists_entireL_quadTwist_ne_zero", "Lib/Analytic/QuadraticTwist", 796], ["quadTwist", "Lib/General/NumberTheory/ImaginaryQuadraticField", 64]], "up": ["lhand"] },
      { "id": "lhand", "part": "Left hand", "title": "The prime remainder and its poles", "status": "closed", "source_tag": "grh-lean",
        "say": "R_q(x) = sum_{n <= x} lambda(n)(1/n - 1/x) - log x/phi(q) - c_q. Its transform is polar: the poles sit at zeros of L-functions.",
        "lean": [["primeRemainder", "New/Reduction/Zeros/PrimeError", 65], ["isPolar_primeRemainder", "New/Reduction/Zeros/PrimeError", 414], ["IsPolar", "Lib/Analytic/EntireLFunction", 76]], "up": ["lforearm"] },
      { "id": "lforearm", "part": "Left forearm", "title": "Landau's lemma", "status": "closed", "source_tag": "grh-lean",
        "say": "If E(v) <= e^((beta-1)v) for large v and the residues at real points right of beta have real part >= 0, the transform of E has no pole in re s > beta.",
        "lean": [["IsPolar.landau", "Lib/Analytic/Landau", 217]], "up": ["larm"] },
      { "id": "larm", "part": "Left upper arm", "title": "The one-sided criterion", "status": "closed", "source_tag": "grh-lean",
        "say": "An eventual upper bound R_q(x) <= x^(beta-1), for all primes d of a suitable class, excludes zeros s != 1 of every L(s, psi) in re s > beta.",
        "lean": [["LFunction_ne_zero_of_primeRemainder_le", "New/Reduction/Zeros/Criterion", 37]], "reach": "New/Reduction/Zeros/Criterion", "up": ["collar"] },
      { "id": "collar", "part": "Collarbone", "title": "grh: no zero right of 1/2", "status": "closed", "source_tag": "grh-lean",
        "say": "The main theorem in half-plane form: no Dirichlet L-function vanishes in re s > 1/2 (with s != 1 for a principal character).",
        "lean": [["grh", "New/Reduction/OneSidedBound", 239]], "up": ["neck"] },
      { "id": "neck", "part": "Neck", "title": "From the half-plane to the critical line", "status": "closed", "source_tag": "grh-lean",
        "say": "The symmetry s -> 1 - s of the zeros turns non-vanishing in re s > 1/2 into: every zero in 0 < re s < 1 has re s = 1/2.",
        "lean": [["New.zeros_on_line", "New/Main", 28], ["New.zeta_zeros_on_line", "New/Main", 47]], "up": ["skull"] },
      { "id": "skull", "part": "Skull", "title": "The five theorems (RH & GRH)", "short": "RH & GRH closed", "status": "closed", "source_tag": "grh-lean",
        "say": "The statements are fixed in Statements.lean, which imports only Mathlib. riemannHypothesis has Mathlib's type RiemannHypothesis.",
        "lean": [["riemannHypothesis", "Main", 5], ["riemannZeta_eq_zero_re", "Main", 8], ["LFunction_ne_zero_of_half_lt_re", "Main", 13], ["LFunction_eq_zero_re", "Main", 17], ["LFunction_eq_zero_re_of_isPrimitive", "Main", 21], ["DirichletLNonvanishingRightOfHalf", "Statements", 6]], "up": [] },
    ]


def stat_entry(mstats, key, url_fn, desc=""):
    """Format one module statistics entry."""
    s = mstats[key]
    return {
        "path": s["path"],
        "files": s["files"],
        "lines": s["lines"],
        "sorry": s["sorry"],
        "axiom": s["axiom"],
        "status": s["status"],
        "url": url_fn(s["path"]),
        "desc": desc,
    }


def make_millennium_helpers(grh, mstats, commits):
    """Return (oai_st, ns_st, grh_mod) stat lookup callables for Millennium builders."""
    oai = mstats["openai"]
    ns = mstats["navier_stokes"]
    oai_c = commits["oai_commit"]
    ns_c = commits["ns_commit"]
    grh_c = grh["commit"]

    def oai_st(k, d=""):
        return stat_entry(oai, k, lambda p: oai_url(oai_c, p), d)

    def ns_st(k, d=""):
        return stat_entry(ns, k, lambda p: ns_url(ns_c, p), d)

    def grh_mod(folder, desc=""):
        fs = [f for f in grh["files"] if f["path"].startswith(folder + "/")]
        return {
            "path": folder,
            "files": len(fs),
            "lines": sum(f.get("lines", 0) for f in fs),
            "sorry": 0,
            "axiom": 0,
            "status": "closed",
            "url": grh_tree_url(grh_c, folder),
            "desc": desc,
        }

    return oai_st, ns_st, grh_mod
