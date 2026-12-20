(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87o_QuadraticDirichletCylinder.v — Lifting the 1D Quadratic Line
    (`N12_QuadraticLine.qleg`) onto the Universal SBP Cylinder (`P00R` / `P87k`)
    (P87 composed analysis series).

    Singular bridge connecting `N12_QuadraticLine` to `P87k_DirichletCylinderL`:
      - `qleg_cyl p n := quad_val_to_cyl (qleg p (Z.of_nat n))`
      - `qleg_cyl_is_dirichlet`: every odd prime `p` yields an exact `P00R`
        Dirichlet cylinder character mod `Z.to_nat p`.
      - `qleg_L_converges_re_gt_1`: every odd-prime quadratic `L(s, chi_p)`
        converges for all `1 < Re(s)`.
      - `qleg_twist_is_dirichlet`: twisting any cylinder Dirichlet character
        `chi` mod `M` by `qleg_cyl p` yields a cylinder Dirichlet character
        mod `M * Z.to_nat p`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Znumtheory Reals Lra Lia.
From SBP Require Import N12_QuadraticLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P87k_DirichletCylinderL.

Open Scope R_scope.

Definition qleg_cyl (p : Z) (n : nat) : cyl_val :=
  quad_val_to_cyl (qleg p (Z.of_nat n)).

Theorem qleg_cyl_is_dirichlet : forall p,
  Z.prime p -> (2 < p)%Z ->
  is_dirichlet_cyl (Z.to_nat p) (qleg_cyl p).
Proof.
  intros p Hp Hp2.
  constructor.
  - lia.
  - intros n. unfold qleg_cyl.
    destruct (qleg_range p (Z.of_nat n)) as [H | [H | H]]; rewrite H; simpl; trivial.
  - unfold qleg_cyl. change (Z.of_nat 1) with 1%Z.
    rewrite qleg_1 by exact Hp2. simpl. repeat split; reflexivity.
  - intros m n. unfold qleg_cyl.
    rewrite Nat2Z.inj_mul, qleg_mul by assumption.
    apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
    rewrite cyl_mul_decode.
    pose proof (qleg_range p (Z.of_nat m)) as Hm.
    pose proof (qleg_range p (Z.of_nat n)) as Hn.
    destruct Hm as [Hm | [Hm | Hm]], Hn as [Hn | [Hn | Hn]];
      rewrite Hm, Hn;
      rewrite !quad_val_to_cyl_decode by lia;
      unfold c_mul; cbn [fst snd]; f_equal; simpl; ring.
  - intros n. unfold qleg_cyl.
    rewrite Nat2Z.inj_add, Z2Nat.id by lia.
    rewrite qleg_per by lia.
    apply cyl_equiv_refl.
Qed.

Theorem qleg_L_converges_re_gt_1 : forall p s,
  Z.prime p -> (2 < p)%Z -> 1 < fst s ->
  exists L : C, c_lim (dirichlet_L_partial (qleg_cyl p) s) L.
Proof.
  intros p s Hp Hp2 Hsg.
  exact (dirichlet_L_converges_re_gt_1 (Z.to_nat p) (qleg_cyl p) s
           (qleg_cyl_is_dirichlet p Hp Hp2) Hsg).
Qed.

Theorem qleg_twist_is_dirichlet : forall M chi p,
  is_dirichlet_cyl M chi ->
  Z.prime p -> (2 < p)%Z ->
  is_dirichlet_cyl (M * Z.to_nat p)%nat (twist_cyl chi (qleg_cyl p)).
Proof.
  intros M chi p Hchi Hp Hp2.
  exact (twist_is_dirichlet_cyl M (Z.to_nat p) chi (qleg_cyl p)
           Hchi (qleg_cyl_is_dirichlet p Hp Hp2)).
Qed.
