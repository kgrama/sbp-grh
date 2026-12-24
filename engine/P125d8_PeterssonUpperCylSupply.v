(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d8_PeterssonUpperCylSupply.v — Concrete [SiegelLowerCyl] and
 *   [PeterssonUpperCyl] Supplies & Exact [beta = 1] vs. [beta < 1] Boundary.
 *
 *  Scope (explicit and mathematically honest):
 *    1. Reusable zero-slack witness builder [petersson_siegel_supply_from_bound]:
 *       given any [0 < m] and [m * rem <= B], constructs concrete
 *       [P03a.SiegelLowerCyl] (via [siegel_cyl_of_arakelov_seesaw]) and
 *       [P03b.PeterssonUpperCyl] (via [petersson_cyl_of_heterodyne_moment]
 *       with the 1-point Gaussian heterodyne kernel [gauss_het_kernel 1],
 *       [diag = 1 > 0], [off_diag = 0]) with exact budgets [err_lo = 0],
 *       [err_hi = B], and positive spanning margin [0 < diag / 2 <= diag + off_diag].
 *    2. Unconditional concrete [SiegelLowerCyl] + [PeterssonUpperCyl] supplies
 *       from [P87ar_PrimeCylinderSum] Section 5:
 *         - Cesàro Mertens remainder at lever [m = 1] and constant budget
 *           [B = 1 + 2 * ln 2];
 *         - mod-[q] residue-averaged Cesàro Mertens remainder at growing lever
 *           [m = INR q] and constant budget [B = 1 + 2 * ln 2];
 *         - [P125d6.pp_wedge_hyp] discharged unconditionally at [beta = 1].
 *    3. Exact constructive equivalence at arbitrary [beta]:
 *         [pp_wedge_hyp lnB q_n phi_q c_q beta <-> pp_sum_beta_cancel lnB q_n phi_q c_q beta]
 *       (and [<-> Hdec_beta_prop q_n phi_q c_q beta] for [0 < beta < 1]).
 *       Supplying [PeterssonUpperCyl] at any [beta < 1] remains strictly
 *       equivalent to the open cross-prime cancellation / Quasi-ERH / ERH
 *       boundary; no unconditional [beta < 1] bound is claimed here.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine
                        N11_GaussianLine
                        N15_VonMangoldtLine
                        P00T_ArakelovDivisor
                        P00W_HeterodyneSeesaw
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder
                        P85n1_PrimeAbelCancel
                        P87ap4c_BetaAbelCont
                        P87ar_PrimeCylinderSum
                        P125d6_PeterssonSqrtWedge.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. REUSABLE ZERO-SLACK [SiegelLowerCyl] + [PeterssonUpperCyl] BUILDER     *)
(** ========================================================================= *)

Theorem petersson_siegel_supply_from_bound :
  forall (m rem B : R),
    0 < m ->
    m * rem <= B ->
    exists (diag off_diag : R),
      SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                     0 0 0 1 0 /\
      PeterssonUpperCyl 0 0 0 1 m rem B diag off_diag /\
      0 < diag / 2 /\
      diag / 2 <= diag + off_diag.
Proof.
  intros m rem B Hm Hbd.
  set (f1 := fun _ : R => 1).
  set (f0 := fun _ : R => 0).
  set (K := gauss_het_kernel 1).
  set (diag := inner_sum [0] (het_lift [0] K f1) (het_lift [0] K f1)).
  set (off_diag := inner_sum [0] f1 (het_lift_adj [0] K f0)).
  assert (HK00 : K 0 0 = 1).
  { unfold K, gauss_het_kernel.
    rewrite <- exp_0; f_equal; ring. }
  assert (Hdiag : diag = 1).
  { unfold diag, het_lift, f1; simpl.
    rewrite HK00; ring. }
  assert (Hoff_inner : inner_sum [0] (het_lift [0] K f1) f0 = 0).
  { unfold f0; simpl; ring. }
  assert (HS : SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                              0 0 0 1 0).
  { assert (Hfacs : Forall (fun pe => (1 <= fst pe)%nat) [(1%nat, 1%nat)]).
    { constructor; [simpl; lia | constructor]. }
    eapply (siegel_cyl_of_arakelov_seesaw [0] [0] K f0 [(1%nat, 1%nat)] 0 0 0 1 0 Hfacs).
    rewrite (arakelov_product_formula 1 [(1%nat, 1%nat)] ltac:(lra) Hfacs).
    unfold het_lift, f0; simpl; lra. }
  assert (HP : PeterssonUpperCyl 0 0 0 1 m rem B diag off_diag).
  { eapply (petersson_cyl_of_heterodyne_moment [0] [0] K f1 f0 0 0 0 1 m rem B Hm).
    - change (inner_sum [0] (het_lift [0] K f1) (het_lift [0] K f1)) with diag.
      rewrite Hdiag; lra.
    - change (inner_sum [0] (het_lift [0] K f1) (het_lift [0] K f1)) with diag.
      rewrite Hoff_inner, Rabs_R0, Hdiag; lra.
    - lra. }
  pose proof (petersson_cyl_spanning_margin 0 0 0 1 m rem B diag off_diag HP) as [Hhalf Hspan].
  exists diag, off_diag.
  exact (conj HS (conj HP (conj Hhalf Hspan))).
Qed.

(** ========================================================================= *)
(** 2. UNCONDITIONAL CONCRETE SUPPLIES FROM [P87ar] & [beta = 1] WEDGE        *)
(** ========================================================================= *)

(** 2a. Cesàro Mertens remainder at lever [m = 1] and budget [1 + 2 * ln 2]. *)
Theorem mertens_cesaro_supplies_petersson_upper_cyl :
  forall (X : nat),
    (1 <= X)%nat ->
    exists (diag off_diag : R),
      SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                     0 0 0 1 0 /\
      PeterssonUpperCyl 0 0 0 1 1
        (Rabs (pp_mertens_cesaro_cyl X - ln (INR X)))
        (1 + 2 * ln 2) diag off_diag /\
      0 < diag / 2 /\
      diag / 2 <= diag + off_diag.
Proof.
  intros X HX.
  destruct (pp_mertens_cesaro_exact_and_two_sided X HX) as [_ [_ [Habs _]]].
  apply petersson_siegel_supply_from_bound; lra.
Qed.

(** 2b. Mod-[q] residue-averaged Cesàro Mertens remainder at growing lever
        [m = INR q] and constant budget [1 + 2 * ln 2]. *)
Theorem mertens_residue_avg_supplies_petersson_upper_cyl :
  forall (q X : nat),
    (1 <= q)%nat ->
    (1 <= X)%nat ->
    exists (diag off_diag : R),
      SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                     0 0 0 1 0 /\
      PeterssonUpperCyl 0 0 0 1 (INR q)
        (Rabs (Rsum_l (map (fun a => pp_res_cesaro_cyl q a X) (seq 0 q)) / INR q -
               ln (INR X) / INR q))
        (1 + 2 * ln 2) diag off_diag /\
      0 < diag / 2 /\
      diag / 2 <= diag + off_diag.
Proof.
  intros q X Hq HX.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  destruct (pp_mertens_cesaro_residue_partition_and_avg 1%Z q X Hq HX)
    as [_ [Havg _]].
  apply petersson_siegel_supply_from_bound; [exact Hq_pos |].
  apply Rmult_le_compat_l with (r := INR q) in Havg; [| lra].
  replace (INR q * ((1 + 2 * ln 2) / INR q)) with (1 + 2 * ln 2) in Havg by (field; lra).
  exact Havg.
Qed.

(** Local helper: [1 + x <= exp x] for [0 <= x]. *)
Lemma one_plus_le_exp_nonneg : forall x : R, 0 <= x -> 1 + x <= exp x.
Proof.
  intros x [Hpos | Heq].
  - left; exact (exp_ineq1 x ltac:(lra)).
  - rewrite <- Heq, exp_0; lra.
Qed.

(** 2c. Unconditional discharge of [P125d6.pp_wedge_hyp] at [beta = 1]. *)
Theorem pp_wedge_hyp_unconditional_at_beta_1 :
  forall (q_n : nat) (phi_q c_q : R),
    0 < phi_q ->
    pp_wedge_hyp q_n phi_q c_q 1.
Proof.
  intros q_n phi_q c_q Hphi eps Heps.
  assert (Hln2_pos : 0 < ln 2).
  { rewrite <- ln_1; apply ln_increasing; lra. }
  assert (Hinv_phi : 0 < / phi_q) by (apply Rinv_0_lt_compat; exact Hphi).
  assert (Hinv_eps : 0 < / eps) by (apply Rinv_0_lt_compat; exact Heps).
  set (A := 2 + / phi_q).
  set (C0 := A / eps + 4 * ln 2 + Rabs c_q).
  assert (HA_pos : 0 < A) by (unfold A; lra).
  assert (HC0 : 0 <= C0).
  { unfold C0, Rdiv; pose proof (Rabs_pos c_q); nra. }
  exists C0; split; [exact HC0 |].
  intros X HX.
  set (L := ln (INR X)).
  assert (HL_nn : 0 <= L) by (unfold L; exact (pp_ln_INR_nonneg X HX)).
  destruct (pp_prog_sum_cyl_exact_and_step 1%Z q_n X phi_q c_q)
    as [_ [_ [_ [Hsum_nn Hsum_bd]]]].
  destruct (Hsum_bd HX) as [_ Hsum_hi].
  fold L in Hsum_hi.
  assert (Hrem_abs : Rabs (pp_prime_rem_cyl 1%Z q_n X phi_q c_q) <=
                     A * L + 4 * ln 2 + Rabs c_q).
  { unfold pp_prime_rem_cyl, prime_remainder;
    change (prime_prog_sum 1%Z q_n X) with (pp_prog_sum_cyl 1%Z q_n X); fold L.
    replace (pp_prog_sum_cyl 1%Z q_n X - L / phi_q - c_q)
      with (pp_prog_sum_cyl 1%Z q_n X + (- (L / phi_q) + - c_q)) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_l; apply Rabs_triang |].
    rewrite !Rabs_Ropp.
    rewrite (Rabs_pos_eq _ Hsum_nn).
    assert (Hdiv_nn : 0 <= L / phi_q) by (unfold Rdiv; nra).
    rewrite (Rabs_pos_eq _ Hdiv_nn).
    unfold A, Rdiv; lra. }
  assert (Hexp_ge : 1 + eps * L <= exp (eps * L))
    by (apply one_plus_le_exp_nonneg; nra).
  assert (H1_le_exp : 1 <= exp (eps * L)) by nra.
  assert (HL_le_exp : L <= exp (eps * L) / eps).
  { unfold Rdiv.
    apply Rmult_le_reg_l with (r := eps); [exact Heps |].
    replace (eps * (exp (eps * L) * / eps)) with (exp (eps * L)) by (field; lra).
    lra. }
  assert (Hbound : exp ((1 - 1) * L) * Rabs (pp_prime_rem_cyl 1%Z q_n X phi_q c_q) <=
                   C0 * exp (eps * L)).
  { replace ((1 - 1) * L) with 0 by ring.
    rewrite exp_0, Rmult_1_l.
    eapply Rle_trans; [exact Hrem_abs |].
    unfold C0.
    assert (Hterm1 : A * L <= (A / eps) * exp (eps * L)).
    { replace ((A / eps) * exp (eps * L)) with (A * (exp (eps * L) / eps))
        by (unfold Rdiv; ring).
      apply Rmult_le_compat_l; [lra | exact HL_le_exp]. }
    pose proof (Rabs_pos c_q).
    nra. }
  destruct (petersson_siegel_supply_from_bound
              (exp ((1 - 1) * L))
              (Rabs (pp_prime_rem_cyl 1%Z q_n X phi_q c_q))
              (C0 * exp (eps * L))
              (exp_pos _)
              Hbound)
    as [diag [off_diag [HS [HP _]]]].
  exists unit, (fun _ => exp 1), Rabs, (fun _ H => / Rabs H),
         0, 0, 0, 1, 0, (C0 * exp (eps * L)), diag, off_diag.
  split; [exact HS | split; [exact HP | lra]].
Qed.

(** ========================================================================= *)
(** 3. EXACT CONSTRUCTIVE [<->] EQUIVALENCE AT ARBITRARY [beta]               *)
(** ========================================================================= *)

Theorem siegel_petersson_wedge_iff_decay :
  forall (rem : nat -> R) (beta : R),
    SiegelPeterssonWedgeAt rem beta <->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           Rabs (rem X) <= C0 * exp ((beta - 1 + eps) * ln (INR X))).
Proof.
  intros rem beta; split.
  - intros Hwedge eps Heps.
    destruct (Hwedge eps Heps) as [C0 [HC0 Hcol]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hcol X HX) as [Place [pb [an [pn [hm [V [dl [rd [el [eh [dg [od [HS [HP Herr]]]]]]]]]]]]]].
    pose proof (petersson_siegel_collision Place pb an pn hm V dl rd
                  (exp ((1 - beta) * ln (INR X))) (Rabs (rem X))
                  el eh dg od HS HP) as Hc.
    eapply Rle_trans; [exact Hc |].
    unfold Rdiv; rewrite <- exp_Ropp.
    eapply Rle_trans.
    + apply Rmult_le_compat_r; [left; apply exp_pos | exact Herr].
    + rewrite Rmult_assoc, <- exp_plus; right; f_equal; f_equal; ring.
  - intros Hcan eps Heps.
    destruct (Hcan eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    set (L := ln (INR X)).
    pose proof (Hbd X HX) as Hx; fold L in Hx.
    assert (Hmul : exp ((1 - beta) * L) * Rabs (rem X) <= C0 * exp (eps * L)).
    { apply Rmult_le_compat_l with (r := exp ((1 - beta) * L)) in Hx;
        [| left; apply exp_pos].
      eapply Rle_trans; [exact Hx | right].
      replace (exp ((1 - beta) * L) * (C0 * exp ((beta - 1 + eps) * L)))
        with (C0 * (exp ((1 - beta) * L) * exp ((beta - 1 + eps) * L))) by ring.
      rewrite <- exp_plus; f_equal; f_equal; ring. }
    destruct (petersson_siegel_supply_from_bound
                (exp ((1 - beta) * L)) (Rabs (rem X)) (C0 * exp (eps * L))
                (exp_pos _) Hmul)
      as [diag [off_diag [HS [HP _]]]].
    exists unit, (fun _ => exp 1), Rabs, (fun _ H => / Rabs H),
           0, 0, 0, 1, 0, (C0 * exp (eps * L)), diag, off_diag.
    split; [exact HS | split; [exact HP | lra]].
Qed.

Theorem pp_wedge_hyp_iff_pp_sum_beta_cancel :
  forall (q_n : nat) (phi_q c_q beta : R),
    pp_wedge_hyp q_n phi_q c_q beta <->
    pp_sum_beta_cancel q_n phi_q c_q beta.
Proof.
  intros q_n phi_q c_q beta.
  exact (siegel_petersson_wedge_iff_decay (fun X => pp_prime_rem_cyl 1%Z q_n X phi_q c_q) beta).
Qed.

Theorem petersson_upper_cyl_beta_boundary_summary :
  forall (q_n : nat) (phi_q c_q : R),
    0 < phi_q ->
    pp_wedge_hyp q_n phi_q c_q 1 /\
    (forall beta : R, 0 < beta < 1 ->
       (pp_wedge_hyp q_n phi_q c_q beta <->
        pp_sum_beta_cancel q_n phi_q c_q beta) /\
       (pp_wedge_hyp q_n phi_q c_q beta <->
        Hdec_beta_prop q_n phi_q c_q beta)).
Proof.
  intros q_n phi_q c_q Hphi.
  split.
  - exact (pp_wedge_hyp_unconditional_at_beta_1 q_n phi_q c_q Hphi).
  - intros beta Hbeta.
    pose proof (pp_wedge_hyp_iff_pp_sum_beta_cancel q_n phi_q c_q beta) as Hiff.
    pose proof (pp_sum_beta_cancel_rebase_and_Hdec q_n phi_q c_q beta Hphi Hbeta) as Hdec.
    split; [exact Hiff | tauto].
Qed.
