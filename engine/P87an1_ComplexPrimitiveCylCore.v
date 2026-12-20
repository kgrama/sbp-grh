(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87an1_ComplexPrimitiveCylCore.v — Complex Primitive Characters as
    P87k Cylinder Maps & Re(s) > 0 Strip Convergence.

    Lifts every complex primitive phase character [is_primitive_phase_char q phi]
    into [is_dirichlet_cyl (Z.to_nat q)] and proves strip convergence on
    [0 < fst s] (strictly below P108/P117).

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N09a_PrimeSieveLine
                        N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87h_EulerPhasePositivity P87j_BoundaryNonVanishing
                        P87k_DirichletCylinderL P87n_DirichletStripCylinder.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. COMPLEX PRIMITIVE CHARACTERS AS `P87k` CYLINDER MAPS & `Re(s) > 0`     *)
(** ========================================================================= *)

Definition phase_char_cyl (q : Z) (phi : Z -> R) (n : nat) : cyl_val :=
  if Z.eqb (Z.gcd (Z.of_nat n) q) 1%Z
  then cyl_finite 0 (phi (Z.of_nat n))
  else cyl_zero.

Lemma phase_char_cyl_decode : forall q phi n,
  cyl_decode (phase_char_cyl q phi n) =
    (phase_char_re q phi (Z.of_nat n), phase_char_im q phi (Z.of_nat n)).
Proof.
  intros q phi n.
  unfold phase_char_cyl, phase_char_re, phase_char_im.
  destruct (Z.eqb (Z.gcd (Z.of_nat n) q) 1%Z); reflexivity.
Qed.

Lemma gcd_mul_1_l : forall a b q : Z,
  Z.gcd (a * b) q = 1%Z -> Z.gcd a q = 1%Z.
Proof.
  intros a b q Hg.
  set (g := Z.gcd a q).
  assert (Hnn : (0 <= g)%Z) by (unfold g; apply Z.gcd_nonneg).
  assert (Hda : (g | a)%Z) by (unfold g; apply Z.gcd_divide_l).
  assert (Hdq : (g | q)%Z) by (unfold g; apply Z.gcd_divide_r).
  assert (Hg1 : (g | 1)%Z).
  { rewrite <- Hg. apply Z.gcd_greatest; [apply Z.divide_mul_l; exact Hda | exact Hdq]. }
  apply Z.divide_1_r in Hg1. lia.
Qed.

Theorem phase_char_cyl_is_dirichlet : forall q phi,
  is_phase_dirichlet_char q phi ->
  is_dirichlet_cyl (Z.to_nat q) (phase_char_cyl q phi).
Proof.
  intros q phi Hc.
  pose proof Hc as Hc_full.
  destruct Hc as [Hq [Hred [Hmul [H1re H1im]]]].
  apply mk_dirichlet_cyl.
  - lia.
  - intros n. unfold phase_char_cyl, cyl_is_unit_or_zero.
    destruct (Z.eqb (Z.gcd (Z.of_nat n) q) 1%Z); simpl; reflexivity || trivial.
  - apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
    rewrite phase_char_cyl_decode.
    unfold phase_char_re, phase_char_im.
    change (Z.of_nat 1) with 1%Z.
    rewrite Z.gcd_1_l, Z.eqb_refl, H1re, H1im.
    change (cyl_decode (cyl_finite 0 0)) with (c_exp_cyl 0 0).
    unfold c_exp_cyl, cyl_decode; cbn [fst snd].
    destruct (ccx_0_1_eval 0 0) as [Hr Hi].
    rewrite Hr, Hi, exp_0, cos_0, sin_0. f_equal; ring.
  - intros m n.
    apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
    rewrite cyl_mul_decode, !phase_char_cyl_decode, Nat2Z.inj_mul.
    destruct (Z.eqb_spec (Z.gcd (Z.of_nat m) q) 1%Z) as [Hm | Hnm].
    + destruct (phase_char_mul_eq q phi Hc_full (Z.of_nat m) (Z.of_nat n) Hm) as [Hr Hi].
      rewrite Hr, Hi. unfold c_mul; cbn [fst snd]; reflexivity.
    + assert (Hmn : Z.gcd (Z.of_nat m * Z.of_nat n) q <> 1%Z)
        by (intros Heq; apply Hnm; eapply gcd_mul_1_l; exact Heq).
      unfold phase_char_re, phase_char_im.
      rewrite (proj2 (Z.eqb_neq _ _) Hnm), (proj2 (Z.eqb_neq _ _) Hmn).
      unfold c_mul; cbn [fst snd]; f_equal; ring.
  - intros n.
    apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
    rewrite !phase_char_cyl_decode, Nat2Z.inj_add, Z2Nat.id by lia.
    destruct (phase_char_per q phi Hc_full (Z.of_nat n)) as [Hr Hi].
    rewrite Hr, Hi; reflexivity.
Qed.

Lemma phase_char_cyl_char_sum_eq : forall q phi N,
  char_sum (phase_char_cyl q phi) N =
    (Rsum_nat (fun k => phase_char_re q phi (Z.of_nat (S k))) N,
     Rsum_nat (fun k => phase_char_im q phi (Z.of_nat (S k))) N).
Proof.
  intros q phi. induction N as [| k IH].
  - unfold char_sum, c_sum_from1; cbn [c_sum Rsum_nat]; reflexivity.
  - unfold char_sum, c_sum_from1 in *. cbn [c_sum Rsum_nat].
    rewrite IH, phase_char_cyl_decode.
    unfold c_add; cbn [fst snd]; reflexivity.
Qed.

Lemma phase_char_cyl_period_sum_zero : forall q phi,
  (1 < q)%Z ->
  is_nonprincipal_phase_char q phi ->
  char_sum (phase_char_cyl q phi) (Z.to_nat q) = c_zero.
Proof.
  intros q phi Hq [Hc Hex].
  destruct (nonprincipal_phase_period_sum_zero q phi (conj Hc Hex)) as [Hsum_re Hsum_im].
  unfold res_box in Hsum_re, Hsum_im. rewrite !map_map in Hsum_re, Hsum_im.
  set (qn := Z.to_nat q) in *.
  assert (Hqn_eq : Z.of_nat qn = q) by (unfold qn; lia).
  rewrite Rsum_l_seq0_eq_Rsum_nat in Hsum_re, Hsum_im.
  assert (Hblock0_re : Rsum_nat (fun k => phase_char_re q phi (Z.of_nat (S k))) qn = 0).
  { assert (Hp0 : forall k, phase_char_re q phi (Z.of_nat (k + qn)%nat) =
                             phase_char_re q phi (Z.of_nat k)).
    { intros k. rewrite Nat2Z.inj_add, Hqn_eq. exact (proj1 (phase_char_per q phi Hc (Z.of_nat k))). }
    pose proof (Rsum_nat_shift_periodic_zero _ qn Hp0 Hsum_re 1%nat) as Hsh.
    rewrite <- Hsh. clear.
    induction qn as [| j IH]; [reflexivity | cbn [Rsum_nat]; rewrite IH; reflexivity]. }
  assert (Hblock0_im : Rsum_nat (fun k => phase_char_im q phi (Z.of_nat (S k))) qn = 0).
  { assert (Hp0 : forall k, phase_char_im q phi (Z.of_nat (k + qn)%nat) =
                             phase_char_im q phi (Z.of_nat k)).
    { intros k. rewrite Nat2Z.inj_add, Hqn_eq. exact (proj2 (phase_char_per q phi Hc (Z.of_nat k))). }
    pose proof (Rsum_nat_shift_periodic_zero _ qn Hp0 Hsum_im 1%nat) as Hsh.
    rewrite <- Hsh. clear.
    induction qn as [| j IH]; [reflexivity | cbn [Rsum_nat]; rewrite IH; reflexivity]. }
  rewrite phase_char_cyl_char_sum_eq, Hblock0_re, Hblock0_im.
  reflexivity.
Qed.

Theorem complex_primitive_L_converges_re_pos : forall q phi,
  (1 < q)%Z ->
  is_primitive_phase_char q phi ->
  is_dirichlet_cyl (Z.to_nat q) (phase_char_cyl q phi) /\
  (forall s, 0 < fst s -> exists L : C, c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L).
Proof.
  intros q phi Hq Hprim.
  pose proof (primitive_gt1_is_nonprincipal q phi Hq Hprim) as Hnp.
  pose proof (phase_char_cyl_is_dirichlet q phi (proj1 Hprim)) as Hchi.
  pose proof (phase_char_cyl_period_sum_zero q phi Hq Hnp) as Hper0.
  split; [exact Hchi |].
  intros s Hs.
  exact (dirichlet_L_converges_re_pos (Z.to_nat q) (phase_char_cyl q phi) s Hchi Hper0 Hs).
Qed.

Theorem chi5_cyl_complex_primitive_strip_conv :
  is_dirichlet_cyl 5%nat (phase_char_cyl 5%Z chi5_phase) /\
  snd (cyl_decode (phase_char_cyl 5%Z chi5_phase 2%nat)) = 1 /\
  (forall s, 0 < fst s ->
     exists L : C, c_lim (dirichlet_L_partial (phase_char_cyl 5%Z chi5_phase) s) L).
Proof.
  destruct (complex_primitive_L_converges_re_pos 5%Z chi5_phase ltac:(lia) chi5_is_primitive_phase_char)
    as [Hchi Hconv].
  change (Z.to_nat 5) with 5%nat in Hchi.
  split; [exact Hchi |].
  split.
  - rewrite phase_char_cyl_decode. exact chi5_nonreal.
  - exact Hconv.
Qed.
