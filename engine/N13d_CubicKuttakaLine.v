(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13d_CubicKuttakaLine.v — Cubic Kuttaka (Signed 3-Tuple Jacobi-Perron,
    SL_3(Z) Companion Matrices, and the Plastic Ratio x^3 - x - 1 = 0)
    (N13d pure 1D/3x3 number-line axis).

    Re-export facade for [N13d_CubicKuttakaLineCore] (Sections 1-2: rational map
    [cubic_g], plastic polynomial [plastic_poly], irrationality, 3x3 integer
    matrices [mat3], and [plastic_mat] companion algebra) and
    [N13d_CubicKuttakaLineIter] (Sections 3-4: signed 3-tuple cubic Kuttaka
    iteration, halving/GCD/Bezout invariants, Padovan recurrence, and nonzero
    convergent residuals).

    Verified with Rocq / Coq. Zero admits, zero custom axioms. *)

From Stdlib Require Import ZArith Reals.
From SBP Require Export N13d_CubicKuttakaLineCore N13d_CubicKuttakaLineIter.

(* Preserve qualified N13d_CubicKuttakaLine.<decl> resolution for HW extraction. *)
Notation padovan := N13d_CubicKuttakaLineIter.padovan (only parsing).
Notation plastic_mat := N13d_CubicKuttakaLineCore.plastic_mat (only parsing).
Notation mat3_det := N13d_CubicKuttakaLineCore.mat3_det (only parsing).

(* Preserve canonical Theorem declaration for card-referenced anchor. *)
Open Scope R_scope.

Theorem plastic_root_irrational :
  forall rho : R,
    plastic_poly rho = 0 ->
    forall (p : Z) (q : nat),
      (1 <= q)%nat ->
      rho <> IZR p / INR q.
Proof. exact N13d_CubicKuttakaLineCore.plastic_root_irrational. Qed.
