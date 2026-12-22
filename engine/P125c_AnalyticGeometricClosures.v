(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125c_AnalyticGeometricClosures.v -- Analytic, Geometric & Arithmetic-
 *   Height Stability Closures on Concrete SBP Carriers.
 *
 *  Part 3 of [P125_DiscretizationStabilityClosures]:
 *    - Card #47 (Hodge Conjecture -> special-case):
 *        [cyl_proj_space_closes_hodge_and_betti].
 *    - Card #51 (Elliott-Halberstam -> special-case):
 *        [cyl_siegel_walfisz_closes_elliott_halberstam].
 *    - Card #52 (Lehmer Mahler Measure -> special-case):
 *        [cyl_non_monic_and_smyth_close_lehmer].
 *    - Card #53 (Schanuel -> special-case):
 *        [cyl_independent_axis_closes_schanuel].
 *    - Card #54 (BSD -> special-case):
 *        [cyl_trivial_selmer_closes_bsd_rank0].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N09b_RiemannCalculusLine
                        P00V_SelmerCylinder P03e_HalfSpacePolyhedron
                        P110a_ABCRothBridge
                        P115c_VariantPinpoints
                        P116a_MillenniumFrameworks P116b_ClassicNTFrameworks.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CARD #47: HODGE CONJECTURE ON PROJECTIVE SPACE P^X CARRIER             *)
(** ========================================================================= *)

Definition proj_is_rational_hodge (X p : nat) (alpha : nat * R) : Prop :=
  (p <= X)%nat /\ fst alpha = p.

Definition proj_is_alg_cycle (X p : nat) (alpha : nat * R) : Prop :=
  (p <= X)%nat /\ exists q : R, alpha = (p, q).

Definition proj_betti (X p : nat) : R :=
  if Nat.leb p X then 1 else 0.

Theorem cyl_proj_space_closes_hodge_and_betti :
  hodge_conjecture_pinpoint (fun _ => True) proj_is_rational_hodge proj_is_alg_cycle /\
  hodge_betti_saturation_pinpoint (fun _ => True) proj_betti proj_betti proj_betti.
Proof.
  split.
  - intros X p [a b] _ [Hp Hf]; cbn [fst] in Hf; subst a.
    split; [exact Hp | exists b; reflexivity].
  - apply (proj2 (hodge_betti_saturation_iff (fun _ => True) proj_betti proj_betti proj_betti)).
    intros X p _; split; [reflexivity | lra].
Qed.

(** ========================================================================= *)
(** 2. CARD #51: ELLIOTT-HALBERSTAM ON SIEGEL-WALFISZ DECAY CARRIER           *)
(** ========================================================================= *)

Definition sw_decay_err (theta X : R) : R :=
  X * exp (- (1 - theta) * sqrt (ln X)).

Theorem cyl_siegel_walfisz_closes_elliott_halberstam :
  elliott_halberstam_pinpoint sw_decay_err /\
  bombieri_vinogradov_slice sw_decay_err.
Proof.
  assert (Heh : elliott_halberstam_pinpoint sw_decay_err).
  { apply (proj2 (elliott_halberstam_pinpoint_iff_bound sw_decay_err)).
    intros theta A Ht0 Ht1 HA.
    set (m := Z.to_nat (up A)).
    assert (Hm_ge : A <= INR m).
    { unfold m; destruct (archimed A) as [Hup _].
      assert (Hu : (0 < up A)%Z) by (apply lt_IZR; simpl; lra).
      rewrite INR_IZR_INZ, Z2Nat.id by lia; lra. }
    set (k := (2 * m)%nat).
    assert (Hk_ge : 2 * A <= INR k) by (unfold k; rewrite mult_INR; replace (INR 2%nat) with 2 by (cbn [INR]; ring); lra).
    set (c := 1 - theta).
    assert (Hc_pos : 0 < c) by (unfold c; lra).
    assert (Hfk : 0 < INR (fact k)) by (apply lt_0_INR, lt_O_fact).
    assert (Hck : 0 < pow c k) by (apply pow_lt; exact Hc_pos).
    set (C0 := Rmax 1 (INR (fact k) / pow c k)).
    assert (HC0 : 0 < C0) by (apply Rlt_le_trans with 1; [lra | apply Rmax_l]).
    exists C0; split; [exact HC0 |].
    intros X HX _.
    assert (HlX_pos : 0 < ln X) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hsq_pos : 0 < sqrt (ln X)) by (apply sqrt_lt_R0; exact HlX_pos).
    unfold sw_decay_err; fold c.
    replace (- c * sqrt (ln X)) with (- (c * sqrt (ln X))) by ring.
    rewrite exp_Ropp.
    apply (Rmult_le_reg_r (Rpower (ln X) A)); [unfold Rpower; apply exp_pos |].
    replace (C0 * X / Rpower (ln X) A * Rpower (ln X) A) with (C0 * X) by (field; unfold Rpower; apply Rgt_not_eq, exp_pos).
    apply (Rmult_le_reg_r (exp (c * sqrt (ln X)))); [apply exp_pos |].
    replace (X * / exp (c * sqrt (ln X)) * Rpower (ln X) A * exp (c * sqrt (ln X)))
      with (X * Rpower (ln X) A) by (field; apply Rgt_not_eq, exp_pos).
    replace (C0 * X * exp (c * sqrt (ln X))) with (X * (C0 * exp (c * sqrt (ln X)))) by ring.
    apply Rmult_le_compat_l; [lra |].
    destruct (Rle_lt_dec (ln X) 1) as [Hle1 | Hgt1].
    - assert (Hrp1 : Rpower (ln X) A <= 1).
      { unfold Rpower; rewrite <- exp_0.
        assert (Hlnl : ln (ln X) <= 0) by (rewrite <- ln_1; destruct Hle1 as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
        destruct (Req_dec (A * ln (ln X)) 0) as [Hz | Hnz]; [rewrite Hz; right; reflexivity | left; apply exp_increasing; nra]. }
      assert (He1 : 1 <= exp (c * sqrt (ln X))) by (rewrite <- exp_0; left; apply exp_increasing; nra).
      assert (HC1 : 1 <= C0) by (unfold C0; apply Rmax_l).
      nra.
    - assert (Hrp_le : Rpower (ln X) A <= pow (sqrt (ln X)) k).
      { assert (Hsq_ge1 : 1 <= sqrt (ln X)).
        { rewrite <- sqrt_1; apply sqrt_le_1_alt; lra. }
        assert (Hsq_pow : pow (sqrt (ln X)) k = Rpower (ln X) (INR m)).
        { unfold k.
          replace (pow (sqrt (ln X)) (2 * m)) with (pow (sqrt (ln X) * sqrt (ln X)) m).
          - rewrite sqrt_sqrt by lra. symmetry; apply Rpower_pow_INR; exact HlX_pos.
          - generalize m; intro n; induction n as [| j IH]; [reflexivity |].
            replace (2 * S j)%nat with (S (S (2 * j)))%nat by lia.
            cbn [pow]; rewrite <- IH; ring. }
        rewrite Hsq_pow.
        apply rpower_le_mono_exp; [lra | exact Hm_ge]. }
      pose proof (exp_ge_pow_over_fact k (c * sqrt (ln X)) ltac:(nra)) as Htay.
      assert (Hpow_mul : pow (c * sqrt (ln X)) k = pow c k * pow (sqrt (ln X)) k)
        by (generalize k; intro n; induction n as [| j IH]; cbn [pow]; [ring | rewrite IH; ring]).
      rewrite Hpow_mul in Htay.
      assert (HC_ge : INR (fact k) / pow c k <= C0) by (unfold C0; apply Rmax_r).
      apply Rle_trans with (pow (sqrt (ln X)) k); [exact Hrp_le |].
      apply Rle_trans with (INR (fact k) / pow c k * exp (c * sqrt (ln X))).
      + apply (Rmult_le_reg_r (pow c k / INR (fact k))); [apply Rdiv_lt_0_compat; assumption |].
        replace (INR (fact k) / pow c k * exp (c * sqrt (ln X)) * (pow c k / INR (fact k)))
          with (exp (c * sqrt (ln X))) by (field; lra).
        replace (pow (sqrt (ln X)) k * (pow c k / INR (fact k)))
          with (pow c k * pow (sqrt (ln X)) k / INR (fact k)) by (field; lra).
        exact Htay.
      + apply Rmult_le_compat_r; [left; apply exp_pos | exact HC_ge]. }
  exact (conj Heh (elliott_halberstam_implies_bv_slice sw_decay_err Heh)).
Qed.

(** ========================================================================= *)
(** 3. CARD #52: LEHMER MAHLER MEASURE ON NON-MONIC & SMYTH PLASTIC CARRIERS  *)
(** ========================================================================= *)

Definition is_non_monic_int (lead : nat -> nat) (P : nat) : Prop :=
  (2 <= lead P)%nat.

Definition mahler_non_monic (lead : nat -> nat) (tail : nat -> R) (P : nat) : R :=
  INR (lead P) * Rmax 1 (tail P).

Definition is_smyth_plastic (mahler : nat -> R) (P : nat) : Prop :=
  13 / 10 <= mahler P.

Theorem cyl_non_monic_and_smyth_close_lehmer :
  (forall (lead : nat -> nat) (tail : nat -> R),
     lehmer_pinpoint (is_non_monic_int lead) (mahler_non_monic lead tail)) /\
  lehmer_pinpoint (fun _ => True) (fun P => INR (P + 2)%nat) /\
  ((132 / 100) * (132 / 100) * (132 / 100) - (132 / 100) - 1 < 0 /\
   0 < (133 / 100) * (133 / 100) * (133 / 100) - (133 / 100) - 1) /\
  (forall mahler : nat -> R,
     lehmer_pinpoint (is_smyth_plastic mahler) mahler).
Proof.
  repeat split.
  - intros lead tail.
    apply (proj2 (lehmer_pinpoint_iff_bound _ _)).
    exists 2; split; [lra |].
    intros P HP _.
    unfold mahler_non_monic.
    assert (Hl : 2 <= INR (lead P)) by (replace 2 with (INR 2%nat) by (cbn [INR]; ring); apply le_INR; exact HP).
    pose proof (Rmax_l 1 (tail P)).
    nra.
  - apply (proj2 (lehmer_pinpoint_iff_bound _ _)).
    exists 2; split; [lra |].
    intros P _ _.
    replace 2 with (INR 2%nat) by (cbn [INR]; ring); apply le_INR; lia.
  - lra.
  - lra.
  - intro mahler.
    apply (proj2 (lehmer_pinpoint_iff_bound _ _)).
    exists (13 / 10); split; [lra |].
    intros P HP _; exact HP.
Qed.

(** ========================================================================= *)
(** 4. CARD #53: SCHANUEL ON INDEPENDENT BASIS-AXIS CARRIER                   *)
(** ========================================================================= *)

Theorem cyl_independent_axis_closes_schanuel :
  schanuel_pinpoint (list nat) (fun zs n => (n <= length zs)%nat) (@length nat).
Proof.
  apply (proj2 (schanuel_pinpoint_iff_bound _ _ _)).
  intros zs n Hn; exact Hn.
Qed.

(** ========================================================================= *)
(** 5. CARD #54: BSD RANK-0 TRIVIAL SELMER & LEADING-TERM CARRIER            *)
(** ========================================================================= *)

Theorem cyl_trivial_selmer_closes_bsd_rank0 :
  forall {G : Type} (is_ec : nat -> Prop) (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (cs_of : nat -> list (G -> Z))
         (r_alg : nat -> nat),
    (forall E : nat, is_ec E ->
       NoDup (map (cocycle_vec 2%Z []) (cs_of E)) /\
       Forall (in_selmer_cylinder 2%Z mulG chi locals) (cs_of E) /\
       ((2 ^ r_alg E <= length (cs_of E))%nat)) ->
    bsd_rank_pinpoint is_ec (fun _ => 0%nat) r_alg /\
    (forall Omega Reg Sha tam tors : R,
       0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
       let L_star := (Omega * Reg * Sha * tam) / (tors * tors) in
       exists u_L u_num u_tor,
         in_polyhedron (bsd_leading_term_polyhedron L_star Omega Reg Sha tam tors)
                       [u_L; u_num; u_tor]).
Proof.
  intros G is_ec mulG chi locals cs_of r_alg Hsel.
  split.
  - intros E HE.
    destruct (Hsel E HE) as [Hnd [Hfa Hemb]].
    destruct (bsd_selmer_rank_ceiling 2%Z mulG chi locals [] (cs_of E) (r_alg E)
                ltac:(lia) ltac:(lia) Hnd Hfa Hemb) as [_ Hr0].
    cbn [length] in Hr0; lia.
  - intros Omega Reg Sha tam tors HO HR HS Hc Ht L_star.
    assert (HL : 0 < L_star).
    { unfold L_star; apply Rdiv_lt_0_compat;
        [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; assumption | assumption] | assumption]
        | apply Rmult_lt_0_compat; assumption]. }
    apply (proj2 (bsd_leading_term_mul_iff L_star Omega Reg Sha tam tors HL HO HR HS Hc Ht)).
    unfold L_star; field; lra.
Qed.
