(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00R_CylinderEquivalence.v — Universal SBP Cylinder Equivalence & Equality
    Principle (P00 core cylinder layer).

    Re-export facade for:
      - [P00R_CylinderEquivalenceCore]: continuous polar cylinder value
        ([cyl_val], [cyl_decode], [cyl_mul], [cyl_equiv]), rebased cylinder
        transport ([rcyl_cont]), discrete packed & domain/structure
        equivalence, and complex algebra & exponents ([C], [nat_cpow_neg]).
      - [P00R_CylinderEquivalenceMirrors]: radial and phase mirror intercepts,
        sentinel separation, and mirror locus orthogonality.
      - [P00R_CylinderEquivalenceSphere]: sentinel compactification to the
        Riemann sphere S^2 ([cyl_sphere_val], [cs_to_S2]).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals.
From SBP Require Export P00R_CylinderEquivalenceCore
                        P00R_CylinderEquivalenceMirrors
                        P00R_CylinderEquivalenceSphere.

(* Preserve qualified P00R_CylinderEquivalence.<decl> resolution for HW extraction
   and downstream explicit module qualifications. *)
Notation cyl_val := P00R_CylinderEquivalenceCore.cyl_val (only parsing).
Notation cyl_zero := P00R_CylinderEquivalenceCore.cyl_zero (only parsing).
Notation cyl_finite := P00R_CylinderEquivalenceCore.cyl_finite (only parsing).
Notation cyl_decode := P00R_CylinderEquivalenceCore.cyl_decode (only parsing).
Notation cyl_mul := P00R_CylinderEquivalenceCore.cyl_mul (only parsing).
Notation cyl_equiv := P00R_CylinderEquivalenceCore.cyl_equiv (only parsing).
Notation c_norm2 := P00R_CylinderEquivalenceCore.c_norm2 (only parsing).
Notation cyl_sphere_val := P00R_CylinderEquivalenceSphere.cyl_sphere_val (only parsing).
Notation cs_to_S2 := P00R_CylinderEquivalenceSphere.cs_to_S2 (only parsing).

(* Preserve canonical Theorem declarations for card-referenced anchors. *)
Theorem cyl_equiv_iff_decode_eq : forall u v,
  cyl_equiv u v <-> cyl_decode u = cyl_decode v.
Proof.
  exact P00R_CylinderEquivalenceCore.cyl_equiv_iff_decode_eq.
Qed.

Theorem struct_equiv_iff_cyl_equiv : forall (I D : Type) (enc : D -> cyl_val),
  (forall x y, x = y <-> cyl_equiv (enc x) (enc y)) ->
  forall (S1 S2 : I -> D),
    ((forall i, S1 i = S2 i) <-> (forall i, cyl_equiv (enc (S1 i)) (enc (S2 i)))) /\
    ((exists i, ~ cyl_equiv (enc (S1 i)) (enc (S2 i))) -> S1 <> S2).
Proof.
  exact P00R_CylinderEquivalenceCore.struct_equiv_iff_cyl_equiv.
Qed.
