(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ab2_RealPoleCFBridge.v — Structural 3-4-1 Width, Unconditional Pole
 *   Bound, and Sharp Residue-1 Real Pole CF Bridge (Sections 4–6 of P87ab)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia Rseries SeqProp RiemannInt.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N12_QuadraticLine
                        N14_DivisorConvLine N15_VonMangoldtLine
                        N25_LogDerivRayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85g3_ImproperPosIntegral P85n_PrimeRemainderAbel
                        P87d_EtaZeroMirror P87k_DirichletCylinderL
                        P87l_LandauCylinderCriterion P87n_DirichletStripCylinder
                        P87q_PolarLogDerivPole
                        P87v_QuadraticL1NonZero P87w_EulerLogDeriv
                        P87ab1_QuadLogDerivLandau.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 4. STRUCTURAL 3-4-1 ZERO-FREE WIDTH (FROM P87w.von_mangoldt_341_nonneg)   *)
(** ========================================================================= *)

(** Conditional algebraic zero-repulsion from [P87w_EulerLogDeriv.von_mangoldt_341_nonneg]:
    given [0 < B_t], [0 <= delta], and the explicit Hadamard-product upper bound
    hypothesis [3*Re V0 + 4*Re V1 + Re V2 <= 3/(sg - 1) - 4/(sg - 1 + delta) + B_t]
    at [sg = 1 + / (8 * B_t)], deduces [0 < 7 / (200 * B_t) <= delta].
    (The Hadamard-product upper bound itself is NOT proved here; this is a
    conditional interface.) *)
Theorem structural_341_zero_free_width :
  forall t B_t delta V0 V1 V2,
  0 < B_t -> 0 <= delta ->
  let sg := 1 + / (8 * B_t) in
  c_lim (von_mangoldt_partial (sg, 0)) V0 ->
  c_lim (von_mangoldt_partial (sg, t)) V1 ->
  c_lim (von_mangoldt_partial (sg, 2 * t)) V2 ->
  3 * fst V0 + 4 * fst V1 + fst V2 <= 3 / (sg - 1) - 4 / (sg - 1 + delta) + B_t ->
  0 < 7 / (200 * B_t) /\ 7 / (200 * B_t) <= delta.
Proof.
  intros t B_t delta V0 V1 V2 HB Hdel sg HV0 HV1 HV2 Hbd.
  assert (Hinv8 : 0 < / (8 * B_t)) by (apply Rinv_0_lt_compat; lra).
  assert (Hsg1 : 1 < sg) by (unfold sg; lra).
  pose proof (von_mangoldt_341_nonneg sg t V0 V1 V2 Hsg1 HV0 HV1 HV2) as H341.
  assert (Hden_pos : 0 < sg - 1 + delta) by (unfold sg; lra).
  assert (Hineq : 4 / (sg - 1 + delta) <= 3 / (sg - 1) + B_t) by lra.
  assert (Hrhs : 3 / (sg - 1) + B_t = 25 * B_t) by (unfold sg; field; lra).
  rewrite Hrhs in Hineq.
  assert (Hmul : 4 <= (25 * B_t) * (sg - 1 + delta)).
  { pose proof (Rmult_le_compat_r (sg - 1 + delta) (4 / (sg - 1 + delta)) (25 * B_t)
                  ltac:(lra) Hineq) as Hm.
    replace (4 / (sg - 1 + delta) * (sg - 1 + delta)) with 4 in Hm by (field; lra).
    lra. }
  assert (Hexp : (25 * B_t) * (sg - 1 + delta) = 25 / 8 + 25 * B_t * delta)
    by (unfold sg; field; lra).
  rewrite Hexp in Hmul.
  split.
  - apply Rdiv_lt_0_compat; lra.
  - apply Rmult_le_reg_r with (r := 200 * B_t); [lra |].
    replace (7 / (200 * B_t) * (200 * B_t)) with 7 by (field; lra).
    lra.
Qed.

(** ========================================================================= *)
(** 5. UNCONDITIONAL POLE BOUND & CRITICAL-STRIP ZERO-FREE REGION             *)
(** ========================================================================= *)

From SBP Require P87j_BoundaryNonVanishing.

Lemma Rsum1_eq_chebyshev_psi : forall N,
  Rsum1 von_mangoldt N = chebyshev_psi N.
Proof.
  induction N as [| N' IH]; unfold chebyshev_psi in *.
  - reflexivity.
  - cbn [Rsum1].
    rewrite seq_S_end, map_app, Rsum_l_app; cbn [map Rsum_l].
    replace (1 + N')%nat with (S N') by lia.
    rewrite IH; ring.
Qed.

Lemma Rsum1_one_eq_INR : forall N,
  Rsum1 (fun _ => 1) N = INR N.
Proof.
  intro N. rewrite Rsum1_const. ring.
Qed.

Lemma Rsum1_abel_parts : forall (b w : nat -> R) (N : nat),
  Rsum1 (fun n => b n * w n) (S N) =
  Rsum1 b (S N) * w (S N) +
  Rsum1 (fun k => Rsum1 b k * (w k - w (S k))) N.
Proof.
  intros b w N.
  pose proof (abel_sum_1 b w (S N) ltac:(lia)) as H.
  replace (S N - 1)%nat with N in H by lia.
  exact H.
Qed.

Lemma von_mangoldt_partial_le_chebyshev_zeta : forall sg N,
  1 < sg ->
  0 <= fst (von_mangoldt_partial (sg, 0) N) /\
  fst (von_mangoldt_partial (sg, 0) N) <= (2 * ln 2) * fst (zeta_partial (sg, 0) N).
Proof.
  intros sg N Hsg.
  set (w := fun n : nat => exp (- sg * ln (INR n))).
  assert (Hvm_eq : fst (von_mangoldt_partial (sg, 0) N) =
                   Rsum1 (fun n => von_mangoldt n * w n) N).
  { unfold von_mangoldt_partial. rewrite real_dirichlet_pos_fst. reflexivity. }
  assert (Hz_eq : fst (zeta_partial (sg, 0) N) =
                  Rsum1 (fun n => 1 * w n) N).
  { rewrite Csum1_eq_zeta, Csum1_fst; apply Rsum1_ext; intros a _.
    unfold nat_cpow_neg, c_exp_cyl, cyl_decode, c_mul, c_one, w; cbn [fst snd].
    destruct (ccx_0_1_eval (- sg * ln (INR a)) (- 0 * ln (INR a))) as [Hr Hi].
    rewrite Hr, Hi; replace (- 0 * ln (INR a)) with 0 by ring; rewrite cos_0, sin_0; ring. }
  rewrite Hvm_eq, Hz_eq.
  split.
  - rewrite <- (Rmult_0_r (INR N)), <- Rsum1_const.
    apply Rsum1_le; intros k _.
    apply Rmult_le_pos; [apply von_mangoldt_nonneg | unfold w; left; apply exp_pos].
  - destruct N as [| N'].
    + cbn [Rsum1]; lra.
    + rewrite (Rsum1_abel_parts von_mangoldt w N').
      rewrite (Rsum1_abel_parts (fun _ => 1) w N').
      rewrite Rmult_plus_distr_l, <- Rsum1_scale.
      assert (Hpsi_le : forall m, Rsum1 von_mangoldt m <= (2 * ln 2) * Rsum1 (fun _ => 1) m).
      { intro m. rewrite Rsum1_eq_chebyshev_psi, Rsum1_one_eq_INR.
        apply chebyshev_psi_upper. }
      assert (Hhead : Rsum1 von_mangoldt (S N') * w (S N') <=
                      (2 * ln 2) * (Rsum1 (fun _ => 1) (S N') * w (S N'))).
      { rewrite <- Rmult_assoc. apply Rmult_le_compat_r.
        - unfold w; left; apply exp_pos.
        - apply Hpsi_le. }
      assert (Htail : Rsum1 (fun k => Rsum1 von_mangoldt k * (w k - w (S k))) N' <=
                      Rsum1 (fun k => (2 * ln 2) * (Rsum1 (fun _ => 1) k * (w k - w (S k)))) N').
      { apply Rsum1_le; intros k [Hk1 Hk2].
        rewrite <- Rmult_assoc.
        apply Rmult_le_compat_r; [| apply Hpsi_le].
        assert (Hw_dec : w (S k) < w k).
        { unfold w. apply exp_increasing.
          assert (Hk0 : 0 < INR k) by (apply lt_0_INR; lia).
          assert (Hklt : INR k < INR (S k)) by (apply lt_INR; lia).
          assert (Hln : ln (INR k) < ln (INR (S k))) by (apply ln_increasing; lra).
          nra. }
        lra. }
      lra.
Qed.

Theorem von_mangoldt_real_pole_chebyshev_bound :
  forall sg V0,
    1 < sg <= 2 ->
    c_lim (von_mangoldt_partial (sg, 0)) V0 ->
    0 <= fst V0 /\ fst V0 <= (4 * ln 2) / (sg - 1).
Proof.
  intros sg V0 [Hsg1 Hsg2] [HV0_re _].
  destruct (zeta_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; lra)) as [Z0 HZ0].
  pose proof (P87j_BoundaryNonVanishing.zeta_real_pole_bound sg Z0 (conj Hsg1 Hsg2) HZ0) as HZ0_bd.
  destruct HZ0 as [HZ0_re _].
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (HV0_nonneg : 0 <= fst V0).
  { destruct (Rle_lt_dec 0 (fst V0)) as [Hok | Hlt]; [exact Hok | exfalso].
    destruct (HV0_re (- fst V0 / 2) ltac:(lra)) as [N HN].
    pose proof (HN N ltac:(lia)) as Hd. unfold R_dist in Hd.
    apply Rabs_def2 in Hd.
    pose proof (proj1 (von_mangoldt_partial_le_chebyshev_zeta sg N Hsg1)) as Hnn.
    lra. }
  split; [exact HV0_nonneg |].
  assert (HV_le_Z : fst V0 <= (2 * ln 2) * fst Z0).
  { destruct (Rle_lt_dec (fst V0) ((2 * ln 2) * fst Z0)) as [Hok | Hgt]; [exact Hok | exfalso].
    set (d := fst V0 - (2 * ln 2) * fst Z0).
    assert (Hd : 0 < d) by (unfold d; lra).
    destruct (HV0_re (d / 3) ltac:(lra)) as [N1 HN1].
    destruct (HZ0_re (d / (3 * (2 * ln 2 + 1))) ltac:(apply Rdiv_lt_0_compat; lra)) as [N2 HN2].
    set (N := Nat.max N1 N2).
    pose proof (HN1 N ltac:(unfold N; lia)) as H1.
    pose proof (HN2 N ltac:(unfold N; lia)) as H2.
    unfold R_dist in H1, H2.
    apply Rabs_def2 in H1. apply Rabs_def2 in H2.
    pose proof (proj2 (von_mangoldt_partial_le_chebyshev_zeta sg N Hsg1)) as HleN.
    assert (Hmul : (2 * ln 2) * fst (zeta_partial (sg, 0) N) <
                   (2 * ln 2) * (fst Z0 + d / (3 * (2 * ln 2 + 1)))).
    { apply Rmult_lt_compat_l; lra. }
    rewrite Rmult_plus_distr_l in Hmul.
    assert (Hfrac : (2 * ln 2) * (d / (3 * (2 * ln 2 + 1))) <= d / 3).
    { apply (Rmult_le_reg_r (3 * (2 * ln 2 + 1))); [lra |].
      replace ((2 * ln 2) * (d / (3 * (2 * ln 2 + 1))) * (3 * (2 * ln 2 + 1)))
        with ((2 * ln 2) * d) by (field; lra).
      replace (d / 3 * (3 * (2 * ln 2 + 1)))
        with ((2 * ln 2 + 1) * d) by (field; lra).
      nra. }
    unfold d in *; lra. }
  pose proof (proj1 (c_abs_components Z0)) as Hre_abs.
  pose proof (Rle_abs (fst Z0)) as Hle_abs.
  assert (HZ0_re_bd : fst Z0 <= 2 / (sg - 1)) by lra.
  assert (Hprod : (2 * ln 2) * fst Z0 <= (2 * ln 2) * (2 / (sg - 1))).
  { apply Rmult_le_compat_l; lra. }
  replace ((4 * ln 2) / (sg - 1)) with ((2 * ln 2) * (2 / (sg - 1))) by (field; lra).
  lra.
Qed.

Theorem unconditional_341_critical_strip_zero_free_region :
  (forall sg V0, 1 < sg <= 2 -> c_lim (von_mangoldt_partial (sg, 0)) V0 ->
     0 <= fst V0 /\ fst V0 <= (4 * ln 2) / (sg - 1)) /\
  (forall t : R, t <> 0 ->
     exists delta_zfr : R,
       0 < delta_zfr /\ delta_zfr <= 1 / 8 /\
       (forall sg, 1 - delta_zfr < sg <= 1 ->
          ~ (exists Z_em, c_lim (P87j_BoundaryNonVanishing.zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)) /\
       (forall sg, 1 - delta_zfr < sg < 1 ->
          ~ (exists E, c_lim (eta_partial (sg, t)) E /\ c_is_zero E))).
Proof.
  split.
  - exact von_mangoldt_real_pole_chebyshev_bound.
  - exact P87j_BoundaryNonVanishing.unconditional_critical_strip_zero_free_region.
Qed.

(** ========================================================================= *)
(** 6. SHARP RESIDUE-1 REAL POLE CF, KUTTAKA TRANSFER & CAYLEY RAMANUJAN LN   *)
(** ========================================================================= *)

From Stdlib Require MVT.
From SBP Require N13_SignedCFLine P85l1_GammaIntegral P87t_RamanujanCFError P87ae_EulerRamanujanKuttaka.

Definition pole_cf_a (_ : nat) : R := 1.
Definition pole_cf_b (C0 sg : R) (j : nat) : R :=
  match j with O => C0 | _ => sg - 1 end.

Theorem pole_cf_ew_kuttaka_exact :
  (forall C0 sg,
     1 < sg ->
     P87ae_EulerRamanujanKuttaka.rm22
       (P87ae_EulerRamanujanKuttaka.ew_chain pole_cf_a (pole_cf_b C0 sg) 1) = sg - 1 /\
     0 < sg - 1 /\
     P87ae_EulerRamanujanKuttaka.rmat2_det
       (P87ae_EulerRamanujanKuttaka.ew_chain pole_cf_a (pole_cf_b C0 sg) 1) = - 1 /\
     P87t_RamanujanCFError.gcf_p pole_cf_a (pole_cf_b C0 sg) 1 /
     P87t_RamanujanCFError.gcf_q pole_cf_a (pole_cf_b C0 sg) 1 = C0 + 1 / (sg - 1) /\
     P87ae_EulerRamanujanKuttaka.rm12
       (P87ae_EulerRamanujanKuttaka.ew_chain pole_cf_a (pole_cf_b C0 sg) 1) /
     P87ae_EulerRamanujanKuttaka.rm22
       (P87ae_EulerRamanujanKuttaka.ew_chain pole_cf_a (pole_cf_b C0 sg) 1) = C0 + 1 / (sg - 1)) /\
  (forall q : Z,
     P87ae_EulerRamanujanKuttaka.ew_step_mat (pole_cf_a 1%nat) (- IZR q) =
     P87ae_EulerRamanujanKuttaka.kuttaka_mat_to_R (N13_SignedCFLine.kuttaka_mat q)).
Proof.
  split.
  - intros C0 sg Hsg.
    unfold P87ae_EulerRamanujanKuttaka.rmat2_det,
           P87ae_EulerRamanujanKuttaka.ew_step_mat,
           P87ae_EulerRamanujanKuttaka.rmat2_mul,
           pole_cf_a, pole_cf_b.
    simpl.
    split; [ring |].
    split; [lra |].
    split; [ring |].
    split; field; lra.
  - intros q. unfold pole_cf_a.
    exact (P87ae_EulerRamanujanKuttaka.ew_step_mat_is_kuttaka q).
Qed.

Lemma zeta_real_pole_lower : forall sg Z0,
  1 < sg ->
  c_lim (zeta_partial (sg, 0)) Z0 ->
  1 / (sg - 1) <= fst Z0 /\ snd Z0 = 0.
Proof.
  intros sg [zr zi] Hsg [Hzr Hzi]. cbn [fst snd] in *.
  assert (Hre_step : forall k, (1 <= k)%nat ->
    (exp ((1 - sg) * ln (INR k)) - exp ((1 - sg) * ln (INR (S k)))) / (sg - 1) <=
    exp (- sg * ln (INR k))).
  { intros k Hk.
    assert (Hk0 : 0 < INR k) by (apply lt_0_INR; lia).
    assert (Hklt : INR k < INR (S k)) by (apply lt_INR; lia).
    set (F := fun x => - exp ((1 - sg) * ln x) / (sg - 1)).
    set (dF := fun x => exp (- sg * ln x)).
    assert (Hderiv : forall x, INR k <= x <= INR (S k) -> derivable_pt_lim F x (dF x)).
    { intros x [Hx1 Hx2]. assert (Hx0 : 0 < x) by lra.
      assert (Hln : derivable_pt_lim (fun u => (1 - sg) * ln u) x ((1 - sg) * / x)).
      { apply derivable_pt_lim_scal; apply derivable_pt_lim_ln; exact Hx0. }
      assert (Hexp : derivable_pt_lim (fun u => exp ((1 - sg) * ln u)) x
                       (exp ((1 - sg) * ln x) * ((1 - sg) * / x))).
      { apply (derivable_pt_lim_comp (fun u => (1 - sg) * ln u) exp x);
          [exact Hln | apply derivable_pt_lim_exp]. }
      assert (Heq : (- / (sg - 1)) * (exp ((1 - sg) * ln x) * ((1 - sg) * / x)) = exp (- sg * ln x)).
      { replace (- sg * ln x) with ((1 - sg) * ln x + (- ln x)) by ring.
        rewrite exp_plus, exp_Ropp, exp_ln by exact Hx0.
        field; lra. }
      unfold dF. rewrite <- Heq.
      assert (Hscal : derivable_pt_lim (fun u => (- / (sg - 1)) * exp ((1 - sg) * ln u)) x
                        ((- / (sg - 1)) * (exp ((1 - sg) * ln x) * ((1 - sg) * / x))))
        by (apply derivable_pt_lim_scal; exact Hexp).
      intros eps Heps. destruct (Hscal eps Heps) as [del Hdel].
      exists del. intros h Hh0 Hh1.
      unfold F.
      replace (- exp ((1 - sg) * ln (x + h)) / (sg - 1) - - exp ((1 - sg) * ln x) / (sg - 1))
        with ((- / (sg - 1)) * exp ((1 - sg) * ln (x + h)) - (- / (sg - 1)) * exp ((1 - sg) * ln x))
        by (unfold Rdiv; ring).
      apply Hdel; assumption. }
    destruct (MVT.MVT_cor2 F dF (INR k) (INR (S k)) Hklt Hderiv) as [c [Hdiff [Hc1 Hc2]]].
    rewrite S_INR in Hdiff.
    replace (INR k + 1 - INR k) with 1 in Hdiff by ring.
    rewrite Rmult_1_r in Hdiff.
    unfold F, dF in Hdiff. rewrite <- S_INR in Hdiff.
    assert (Hmono : exp (- sg * ln c) <= exp (- sg * ln (INR k))).
    { assert (Hln_lt : ln (INR k) < ln c) by (apply ln_increasing; lra).
      left; apply exp_increasing; nra. }
    replace ((exp ((1 - sg) * ln (INR k)) - exp ((1 - sg) * ln (INR (S k)))) / (sg - 1))
      with (- exp ((1 - sg) * ln (INR (S k))) / (sg - 1) - - exp ((1 - sg) * ln (INR k)) / (sg - 1))
      by (field; lra).
    lra. }
  assert (Hre_sum : forall N,
    (1 - exp ((1 - sg) * ln (INR (S N)))) / (sg - 1) <= fst (zeta_partial (sg, 0) N)).
  { induction N as [| m IH].
    - unfold zeta_partial, c_sum_from1; cbn [c_sum fst INR].
      unfold c_zero; cbn [fst].
      rewrite ln_1, Rmult_0_r, exp_0.
      replace ((1 - 1) / (sg - 1)) with 0 by (field; lra). lra.
    - unfold zeta_partial, c_sum_from1 in *.
      change (c_sum (fun k => nat_cpow_neg (S k) (sg, 0)) (S m))
        with (c_add (c_sum (fun k => nat_cpow_neg (S k) (sg, 0)) m)
                    (nat_cpow_neg (S m) (sg, 0))).
      unfold c_add; cbn [fst].
      assert (Hterm : fst (nat_cpow_neg (S m) (sg, 0)) = exp (- sg * ln (INR (S m)))).
      { unfold nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
        destruct (ccx_0_1_eval (- sg * ln (INR (S m))) (- 0 * ln (INR (S m)))) as [Hr _].
        rewrite Hr. replace (- 0 * ln (INR (S m))) with 0 by ring.
        rewrite cos_0; ring. }
      rewrite Hterm.
      pose proof (Hre_step (S m) ltac:(lia)) as Hst.
      replace ((1 - exp ((1 - sg) * ln (INR (S (S m))))) / (sg - 1))
        with ((1 - exp ((1 - sg) * ln (INR (S m)))) / (sg - 1) +
              (exp ((1 - sg) * ln (INR (S m))) - exp ((1 - sg) * ln (INR (S (S m))))) / (sg - 1))
        by (field; lra).
      lra. }
  assert (Him_zero : forall N, snd (zeta_partial (sg, 0) N) = 0).
  { induction N as [| m IH]; unfold zeta_partial, c_sum_from1 in *; cbn [c_sum].
    - unfold c_zero; reflexivity.
    - unfold c_add; cbn [snd]. rewrite IH.
      unfold nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
      destruct (ccx_0_1_eval (- sg * ln (INR (S m))) (- 0 * ln (INR (S m)))) as [_ Hi].
      rewrite Hi. replace (- 0 * ln (INR (S m))) with 0 by ring.
      rewrite sin_0; ring. }
  assert (Hzi0 : zi = 0).
  { apply (UL_sequence (fun n => snd (zeta_partial (sg, 0) n)) zi 0); [exact Hzi |].
    intros eps Heps. exists 0%nat. intros n _. unfold R_dist.
    rewrite (Him_zero n), Rminus_0_r, Rabs_R0; exact Heps. }
  split; [| exact Hzi0].
  destruct (P87j_BoundaryNonVanishing.r_cpow_tail_cv_0 sg 0 Hsg) as [Htail _].
  destruct (Rle_lt_dec (1 / (sg - 1)) zr) as [Hok | Hlt]; [exact Hok | exfalso].
  set (eps := (1 / (sg - 1) - zr) / 3).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (Hzr eps Heps) as [N1 HN1].
  destruct (Htail ((sg - 1) * eps) ltac:(apply Rmult_lt_0_compat; lra)) as [N2 HN2].
  set (N := Nat.max N1 N2).
  pose proof (HN1 N ltac:(unfold N; lia)) as H1.
  pose proof (HN2 N ltac:(unfold N; lia)) as H2.
  unfold R_dist in H1, H2. cbn [fst] in H2.
  rewrite P85l1_GammaIntegral.r_cpow_cartesian in H2; cbn [fst snd] in H2.
  replace (- 0 * ln (INR (S N))) with 0 in H2 by ring.
  rewrite cos_0, Rmult_1_r, Rminus_0_r, Rabs_pos_eq in H2 by (left; apply exp_pos).
  pose proof (Hre_sum N) as Hsum.
  apply Rabs_def2 in H1.
  assert (Htail_div : exp ((1 - sg) * ln (INR (S N))) / (sg - 1) < eps).
  { apply (Rmult_lt_reg_r (sg - 1)); [lra |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. lra. }
  replace ((1 - exp ((1 - sg) * ln (INR (S N)))) / (sg - 1))
    with (1 / (sg - 1) - exp ((1 - sg) * ln (INR (S N))) / (sg - 1)) in Hsum by (field; lra).
  unfold eps in *; lra.
Qed.

Lemma ln_4_gt_1 : 1 < ln 4.
Proof.
  pose proof (exp_ineq1 (- (1 / 2)) ltac:(lra)) as H.
  rewrite exp_Ropp in H.
  assert (Hhalf : exp (1 / 2) < 2).
  { pose proof (exp_pos (1 / 2)).
    apply (Rmult_lt_reg_r (/ exp (1 / 2))); [apply Rinv_0_lt_compat; assumption |].
    rewrite Rinv_r by lra. lra. }
  assert (Hex1 : exp 1 < 4).
  { replace 1 with (1 / 2 + 1 / 2) by lra.
    rewrite exp_plus. pose proof (exp_pos (1 / 2)). nra. }
  rewrite <- (ln_exp 1).
  apply ln_increasing; [apply exp_pos | exact Hex1].
Qed.

Lemma neg_zeta_deriv_real_upper : forall sg D0,
  1 < sg <= 2 ->
  c_lim (neg_zeta_deriv_partial (sg, 0)) D0 ->
  fst D0 <= 1 / ((sg - 1) * (sg - 1)) + ln 4 / (sg - 1) + 4 * ln 4 /\ snd D0 = 0.
Proof.
  intros sg [dr di] [Hsg1 Hsg2] [Hdr Hdi]. cbn [fst snd] in *.
  assert (Him_zero : forall N, snd (neg_zeta_deriv_partial (sg, 0) N) = 0).
  { induction N as [| m IH]; unfold neg_zeta_deriv_partial, dirichlet_partial, c_sum_from1 in *; cbn [c_sum].
    - unfold c_zero; reflexivity.
    - unfold c_add; cbn [snd]. rewrite IH.
      unfold c_mul, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
      destruct (ccx_0_1_eval (- sg * ln (INR (S m))) (- 0 * ln (INR (S m)))) as [_ Hi].
      rewrite Hi. replace (- 0 * ln (INR (S m))) with 0 by ring.
      rewrite sin_0; ring. }
  assert (Hdi0 : di = 0).
  { apply (UL_sequence (fun n => snd (neg_zeta_deriv_partial (sg, 0) n)) di 0); [exact Hdi |].
    intros eps Heps. exists 0%nat. intros n _. unfold R_dist.
    rewrite (Him_zero n), Rminus_0_r, Rabs_R0; exact Heps. }
  split; [| exact Hdi0].
  set (f := fun n : nat => ln (INR n) * exp (- sg * ln (INR n))).
  assert (Hf_eq : forall N, fst (neg_zeta_deriv_partial (sg, 0) N) = Rsum1 f N).
  { intro N. unfold neg_zeta_deriv_partial. rewrite real_dirichlet_pos_fst. reflexivity. }
  set (dG := fun x => ln x * exp (- sg * ln x)).
  set (ddG := fun x => (/ x) * exp (- sg * ln x) + ln x * (exp (- sg * ln x) * (- sg * / x))).
  assert (HdG_dec : forall x y, 4 <= x -> x <= y -> dG y <= dG x).
  { intros x y Hx4 Hxy.
    destruct (Rle_lt_or_eq_dec _ _ Hxy) as [Hlt | ->]; [| lra].
    assert (Hderiv : forall u, x <= u <= y -> derivable_pt_lim dG u (ddG u)).
    { intros u [Hu1 Hu2]. assert (Hu0 : 0 < u) by lra.
      assert (H1 : derivable_pt_lim ln u (/ u)) by (apply derivable_pt_lim_ln; exact Hu0).
      assert (H2 : derivable_pt_lim (fun w => exp (- sg * ln w)) u (exp (- sg * ln u) * (- sg * / u))).
      { apply (derivable_pt_lim_comp (fun w => - sg * ln w) exp u).
        - apply derivable_pt_lim_scal; apply derivable_pt_lim_ln; exact Hu0.
        - apply derivable_pt_lim_exp. }
      exact (derivable_pt_lim_mult ln (fun w => exp (- sg * ln w)) u _ _ H1 H2). }
    destruct (MVT.MVT_cor2 dG ddG x y Hlt Hderiv) as [c [Hdiff [Hc1 Hc2]]].
    assert (Hln4_le : ln 4 <= ln c) by (apply ln_le_compat; lra).
    pose proof ln_4_gt_1 as Hln4.
    assert (Hlnc : 1 < ln c) by lra.
    assert (HddG_neg : ddG c < 0).
    { unfold ddG.
      replace ((/ c) * exp (- sg * ln c) + ln c * (exp (- sg * ln c) * (- sg * / c)))
        with ((1 - sg * ln c) * (exp (- sg * ln c) / c)) by (field; lra).
      assert (Hnum : 1 - sg * ln c < 0) by nra.
      assert (Hpos_fac : 0 < exp (- sg * ln c) / c)
        by (apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
      nra. }
    assert (Hpos_yx : 0 < y - x) by lra.
    nra. }
  set (u_fn := fun x => (- / ((sg - 1) * (sg - 1))) * ((sg - 1) * ln x + 1)).
  set (du_fn := fun x => (- / ((sg - 1) * (sg - 1))) * ((sg - 1) * / x + 0)).
  set (v_fn := fun x => exp ((1 - sg) * ln x)).
  set (dv_fn := fun x => exp ((1 - sg) * ln x) * ((1 - sg) * / x)).
  set (G := fun x => u_fn x * v_fn x).
  set (G' := fun x => du_fn x * v_fn x + u_fn x * dv_fn x).
  assert (HG_step : forall k, (5 <= k)%nat -> f k <= G (INR k) - G (INR (k - 1))).
  { intros k Hk.
    assert (Hk1_4 : 4 <= INR (k - 1))
      by (replace 4 with (INR 4) by (cbn [INR]; ring); apply le_INR; lia).
    assert (Hklt : INR (k - 1) < INR k) by (apply lt_INR; lia).
    assert (Hderiv : forall x, INR (k - 1) <= x <= INR k -> derivable_pt_lim G x (G' x)).
    { intros x [Hx1 Hx2]. assert (Hx0 : 0 < x) by lra.
      assert (Hu_d : derivable_pt_lim u_fn x (du_fn x)).
      { unfold u_fn, du_fn.
        apply derivable_pt_lim_scal.
        apply (derivable_pt_lim_plus (fun w => (sg - 1) * ln w) (fun _ => 1) x).
        - apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx0.
        - apply derivable_pt_lim_const. }
      assert (Hv_d : derivable_pt_lim v_fn x (dv_fn x)).
      { unfold v_fn, dv_fn.
        apply (derivable_pt_lim_comp (fun w => (1 - sg) * ln w) exp x).
        - apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx0.
        - apply derivable_pt_lim_exp. }
      exact (derivable_pt_lim_mult u_fn v_fn x (du_fn x) (dv_fn x) Hu_d Hv_d). }
    destruct (MVT.MVT_cor2 G G' (INR (k - 1)) (INR k) Hklt Hderiv) as [c [Hdiff [Hc1 Hc2]]].
    assert (Hlen1 : INR k - INR (k - 1) = 1).
    { replace k with (S (k - 1)) at 1 by lia. rewrite S_INR; ring. }
    rewrite Hlen1, Rmult_1_r in Hdiff.
    assert (HG'_eq : G' c = dG c).
    { unfold G', du_fn, u_fn, v_fn, dv_fn, dG.
      replace (- sg * ln c) with ((1 - sg) * ln c + (- ln c)) by ring.
      rewrite exp_plus, exp_Ropp, exp_ln by lra.
      field; lra. }
    rewrite HG'_eq in Hdiff.
    pose proof (HdG_dec c (INR k) ltac:(lra) ltac:(lra)) as Hmono.
    change (f k) with (dG (INR k)). lra. }
  assert (Hf_small : forall k, (1 <= k <= 4)%nat -> f k <= ln 4).
  { intros k [Hk1 Hk4]. unfold f.
    assert (Hk0 : 0 < INR k) by (apply lt_0_INR; lia).
    assert (Hk_le4 : INR k <= 4)
      by (replace 4 with (INR 4) by (cbn [INR]; ring); apply le_INR; exact Hk4).
    assert (Hk_ge1 : 1 <= INR k) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hk1).
    assert (Hln_nonneg : 0 <= ln (INR k)) by (rewrite <- ln_1; apply ln_le_compat; lra).
    assert (Hln_le4 : ln (INR k) <= ln 4) by (apply ln_le_compat; lra).
    assert (Hexp_le1 : exp (- sg * ln (INR k)) <= 1).
    { rewrite <- exp_0.
      assert (Harg : - sg * ln (INR k) <= 0) by nra.
      destruct (Rle_lt_or_eq_dec _ _ Harg) as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    pose proof (exp_pos (- sg * ln (INR k))). nra. }
  assert (HRsum_4 : forall m, (m <= 4)%nat -> Rsum1 f m <= 4 * ln 4).
  { intros m Hm. pose proof ln_4_gt_1 as Hln4.
    assert (Hle : Rsum1 f m <= Rsum1 (fun _ => ln 4) m).
    { apply Rsum1_le; intros k [Hk1 Hkm]. apply Hf_small; lia. }
    rewrite Rsum1_const in Hle.
    assert (HmR : INR m <= 4)
      by (replace 4 with (INR 4) by (cbn [INR]; ring); apply le_INR; exact Hm).
    nra. }
  assert (HRsum_tail : forall m, Rsum1 f (4 + m)%nat <= 4 * ln 4 + (G (INR (4 + m)%nat) - G 4)).
  { induction m as [| m' IH].
    - rewrite Nat.add_0_r. replace (INR 4) with 4 by (cbn [INR]; ring).
      pose proof (HRsum_4 4%nat ltac:(lia)). lra.
    - replace (4 + S m')%nat with (S (4 + m')) by lia.
      cbn [Rsum1].
      pose proof (HG_step (S (4 + m')) ltac:(lia)) as Hst.
      replace (S (4 + m') - 1)%nat with (4 + m')%nat in Hst by lia.
      lra. }
  assert (HG_nonpos : forall x, 4 <= x -> G x <= 0).
  { intros x Hx. unfold G, u_fn, v_fn.
    pose proof ln_4_gt_1 as Hln4.
    assert (Hlnx : 1 < ln x).
    { assert (Hln4_x : ln 4 <= ln x) by (apply ln_le_compat; lra). lra. }
    assert (Hpos_den : 0 < (sg - 1) * (sg - 1)) by nra.
    assert (Hpos_num : 0 < (sg - 1) * ln x + 1) by nra.
    assert (Hpos_coeff : 0 < / ((sg - 1) * (sg - 1)) * ((sg - 1) * ln x + 1))
      by (pose proof (Rinv_0_lt_compat _ Hpos_den); nra).
    pose proof (exp_pos ((1 - sg) * ln x)).
    replace (- / ((sg - 1) * (sg - 1)) * ((sg - 1) * ln x + 1) * exp ((1 - sg) * ln x))
      with (- ((/ ((sg - 1) * (sg - 1)) * ((sg - 1) * ln x + 1)) * exp ((1 - sg) * ln x))) by ring.
    nra. }
  assert (HnegG4 : - G 4 <= 1 / ((sg - 1) * (sg - 1)) + ln 4 / (sg - 1)).
  { unfold G, u_fn, v_fn.
    pose proof ln_4_gt_1 as Hln4.
    assert (Hexp4 : exp ((1 - sg) * ln 4) <= 1).
    { rewrite <- exp_0 at 2. left. apply exp_increasing. clear - Hsg1 Hln4; nra. }
    assert (Hpos_den : 0 < (sg - 1) * (sg - 1)) by (clear - Hsg1; nra).
    assert (Hpos_coeff : 0 <= / ((sg - 1) * (sg - 1)) * ((sg - 1) * ln 4 + 1)).
    { apply Rmult_le_pos; [left; apply Rinv_0_lt_compat; exact Hpos_den | clear - Hsg1 Hln4; nra]. }
    replace (- (- / ((sg - 1) * (sg - 1)) * ((sg - 1) * ln 4 + 1) * exp ((1 - sg) * ln 4)))
      with ((/ ((sg - 1) * (sg - 1)) * ((sg - 1) * ln 4 + 1)) * exp ((1 - sg) * ln 4)) by ring.
    apply Rle_trans with ((/ ((sg - 1) * (sg - 1)) * ((sg - 1) * ln 4 + 1)) * 1).
    - apply Rmult_le_compat_l; assumption.
    - right. field; lra. }
  assert (HRsum_all : forall N, Rsum1 f N <= 1 / ((sg - 1) * (sg - 1)) + ln 4 / (sg - 1) + 4 * ln 4).
  { intro N. destruct (le_lt_dec 4 N) as [H4 | Hlt4].
    - replace N with (4 + (N - 4))%nat by lia.
      pose proof (HRsum_tail (N - 4)%nat) as Ht.
      assert (H4N : 4 <= INR (4 + (N - 4))%nat).
      { replace 4 with (INR 4) by (cbn [INR]; ring). apply le_INR; lia. }
      pose proof (HG_nonpos _ H4N). lra.
    - pose proof (HRsum_4 N ltac:(lia)).
      pose proof ln_4_gt_1.
      assert (0 < 1 / ((sg - 1) * (sg - 1))) by (apply Rdiv_lt_0_compat; nra).
      assert (0 < ln 4 / (sg - 1)) by (apply Rdiv_lt_0_compat; lra).
      lra. }
  set (B := 1 / ((sg - 1) * (sg - 1)) + ln 4 / (sg - 1) + 4 * ln 4).
  destruct (Rle_lt_dec dr B) as [Hok | Hgt]; [exact Hok | exfalso].
  destruct (Hdr ((dr - B) / 2) ltac:(lra)) as [N HN].
  pose proof (HN N ltac:(lia)) as Hd. unfold R_dist in Hd.
  rewrite Hf_eq in Hd. apply Rabs_def2 in Hd.
  pose proof (HRsum_all N) as Hle. fold B in Hle. lra.
Qed.

Theorem von_mangoldt_real_pole_cf_bound :
  forall sg V0,
    1 < sg <= 2 ->
    c_lim (von_mangoldt_partial (sg, 0)) V0 ->
    0 <= fst V0 /\
    fst V0 <=
      P87t_RamanujanCFError.gcf_p pole_cf_a (pole_cf_b (10 * ln 2) sg) 1 /
      P87t_RamanujanCFError.gcf_q pole_cf_a (pole_cf_b (10 * ln 2) sg) 1.
Proof.
  intros sg V0 [Hsg1 Hsg2] HV0.
  destruct (von_mangoldt_real_pole_chebyshev_bound sg V0 (conj Hsg1 Hsg2) HV0) as [HV0_nonneg _].
  split; [exact HV0_nonneg |].
  destruct (zeta_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; exact Hsg1)) as [Z0 HZ0].
  destruct (neg_zeta_deriv_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; exact Hsg1)) as [D0 HD0].
  pose proof (von_mangoldt_eq_neg_log_deriv (sg, 0) Z0 V0 D0 ltac:(cbn [fst]; exact Hsg1) HZ0 HV0 HD0) as Hlog.
  destruct (zeta_real_pole_lower sg Z0 Hsg1 HZ0) as [HZ0_lo HZ0_im].
  destruct (neg_zeta_deriv_real_upper sg D0 (conj Hsg1 Hsg2) HD0) as [HD0_up HD0_im].
  assert (Hinv_pole_pos : 0 < 1 / (sg - 1)) by (apply Rdiv_lt_0_compat; lra).
  assert (HZ0_pos : 0 < fst Z0) by lra.
  assert (HV0_eq : fst V0 = fst D0 / fst Z0).
  { rewrite Hlog. unfold c_mul, c_inv, c_norm2; cbn [fst snd].
    rewrite HZ0_im, HD0_im. field; lra. }
  assert (HD0_nonneg : 0 <= fst D0).
  { replace (fst D0) with (fst V0 * fst Z0) by (rewrite HV0_eq; field; lra).
    nra. }
  assert (Hinv_Z0 : / fst Z0 <= sg - 1).
  { replace (sg - 1) with (/ (1 / (sg - 1))) by (field; lra).
    apply Rinv_le_contravar; assumption. }
  assert (Hprod : fst V0 <= (1 / ((sg - 1) * (sg - 1)) + ln 4 / (sg - 1) + 4 * ln 4) * (sg - 1)).
  { rewrite HV0_eq. unfold Rdiv.
    apply Rle_trans with (fst D0 * (sg - 1)).
    - apply Rmult_le_compat_l; [exact HD0_nonneg | exact Hinv_Z0].
    - apply Rmult_le_compat_r; [lra | exact HD0_up]. }
  assert (Hexp_rhs : (1 / ((sg - 1) * (sg - 1)) + ln 4 / (sg - 1) + 4 * ln 4) * (sg - 1) =
                     1 / (sg - 1) + ln 4 + (4 * ln 4) * (sg - 1)) by (field; lra).
  rewrite Hexp_rhs in Hprod.
  pose proof ln_4_gt_1 as Hln4.
  assert (Hlin : (4 * ln 4) * (sg - 1) <= 4 * ln 4) by nra.
  assert (Hln4_eq : ln 4 = 2 * ln 2).
  { replace 4 with (2 * 2) by ring. rewrite ln_mult by lra. ring. }
  destruct pole_cf_ew_kuttaka_exact as [Hpole _].
  destruct (Hpole (10 * ln 2) sg Hsg1) as [_ [_ [_ [Hgcf _]]]].
  rewrite Hgcf. lra.
Qed.

Theorem regular_pole_cayley_ram_ln_cf_cv :
  forall sg Z0,
    1 < sg <= 2 ->
    c_lim (zeta_partial (sg, 0)) Z0 ->
    let u_reg := ((sg - 1) * fst Z0 - 1) / ((sg - 1) * fst Z0 + 1) in
    0 <= u_reg /\ u_reg < 1 /\
    (1 + u_reg) / (1 - u_reg) = (sg - 1) * fst Z0 /\
    exists L : R,
      0 <= L /\
      Un_cv (fun k =>
        P87t_RamanujanCFError.gcf_p (fun j => - (INR j * INR j) * (u_reg * u_reg))
                                    (fun j => 2 * INR j + 1) k /
        P87t_RamanujanCFError.gcf_q (fun j => - (INR j * INR j) * (u_reg * u_reg))
                                    (fun j => 2 * INR j + 1) k) L.
Proof.
  intros sg Z0 [Hsg1 Hsg2] HZ0 u_reg.
  destruct (zeta_real_pole_lower sg Z0 Hsg1 HZ0) as [HZ0_lo _].
  assert (Hx_ge1 : 1 <= (sg - 1) * fst Z0).
  { assert (Hmul : (sg - 1) * (1 / (sg - 1)) <= (sg - 1) * fst Z0)
      by (apply Rmult_le_compat_l; lra).
    replace ((sg - 1) * (1 / (sg - 1))) with 1 in Hmul by (field; lra).
    exact Hmul. }
  assert (Hu_nonneg : 0 <= u_reg).
  { unfold u_reg, Rdiv.
    apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]. }
  assert (Hu_lt1 : u_reg < 1).
  { unfold u_reg.
    apply (Rmult_lt_reg_r ((sg - 1) * fst Z0 + 1)); [lra |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. lra. }
  assert (Hcay : (1 + u_reg) / (1 - u_reg) = (sg - 1) * fst Z0).
  { unfold u_reg. field; lra. }
  repeat split; try assumption.
  apply P87t_RamanujanCFError.ramanujan_ln_cf_converges.
  rewrite Rabs_pos_eq by exact Hu_nonneg. lra.
Qed.

Theorem nonprincipal_dirichlet_horiz_zero_free_closure :
  forall (M : nat) (chi : nat -> cyl_val) (L L' : R -> C) a b b' t M_bd,
  is_dirichlet_cyl M chi ->
  char_sum chi M = c_zero ->
  a < b -> b < b' -> 0 <= M_bd ->
  (forall u, a <= u <= b' -> c_lim (dirichlet_L_partial chi (u, t)) (L u)) ->
  (forall eps, 0 < eps -> exists N0, forall N, (N0 <= N)%nat ->
     forall u, a <= u <= b' ->
       Rabs (fst (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (cyl_decode (chi n))) (u, t) N) - fst (L' u)) < eps /\
       Rabs (snd (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (cyl_decode (chi n))) (u, t) N) - snd (L' u)) < eps) ->
  (forall u, a < u <= b -> continuity_pt (fun v => fst (L' v)) u /\ continuity_pt (fun v => snd (L' v)) u) ->
  (forall u, a < u <= b -> L u <> c_zero) ->
  (forall u, a < u <= b -> fst (c_mul (L' u) (c_inv (L u))) <= M_bd) ->
  (forall s, 0 < fst s -> exists Lv : C, c_lim (dirichlet_L_partial chi s) Lv) /\
  (forall u, a < u <= b ->
     0 < exp (ln (c_abs (L b)) - M_bd * (b - a)) /\
     exp (ln (c_abs (L b)) - M_bd * (b - a)) <= c_abs (L u)) /\
  (continuity_pt (fun v => fst (L v)) a ->
   continuity_pt (fun v => snd (L v)) a ->
   L a <> c_zero).
Proof.
  intros M chi L L' a b b' t M_bd Hchi Hzero Hab Hbb' HM Hcv Hucv Hcont' Hnz Hbd.
  split.
  - intros s Hs. exact (dirichlet_L_converges_re_pos M chi s Hchi Hzero Hs).
  - exact (dirichlet_horiz_deriv_blocks_zero
             (fun n => cyl_decode (chi n)) L L' a b b' t M_bd
             Hab Hbb' HM Hcv Hucv Hcont' Hnz Hbd).
Qed.

(** Unconditional horizontal ODE zero-free propagation from the single right
    endpoint [b] (backed by [N25_LogDerivRayLine.ray_linear_ode_no_zero_from_endpoint]):
    if [L'(u) = - V(u) * L(u)] with [Re(V u) >= - M] on [[a, b]] and [L(b) <> 0],
    then [|L(u)| >= |L(b)| * exp(-M * (b - u)) > 0] and [L(u) <> 0] for ALL
    [u] in [[a, b]], with no prior non-vanishing assumption on [[a, b)]. *)
Theorem dirichlet_ode_ray_zero_free_from_endpoint :
  forall (L L' V : R -> C) (a b M : R),
    a <= b ->
    (forall u, a <= u <= b ->
      derivable_pt_lim (fun x => fst (L x)) u (fst (L' u)) /\
      derivable_pt_lim (fun x => snd (L x)) u (snd (L' u))) ->
    (forall u, a <= u <= b -> L' u = c_sub c_zero (c_mul (V u) (L u))) ->
    (forall u, a <= u <= b -> - M <= fst (V u)) ->
    L b <> c_zero ->
    forall u, a <= u <= b ->
      0 < c_abs (L b) * exp (- M * (b - u)) /\
      c_abs (L b) * exp (- M * (b - u)) <= c_abs (L u) /\
      L u <> c_zero.
Proof.
  intros L L' V a b M Hab Hder Hode HV Hb u Hu.
  assert (Hnorm2_b : 0 < ray_norm2 (fun x => fst (L x)) (fun x => snd (L x)) b).
  { pose proof (c_norm2_pos_of_neq_zero (L b) Hb) as Hn2b.
    unfold ray_norm2, c_norm2 in *. exact Hn2b. }
  assert (Hode_comp :
    forall x, a <= x <= b ->
      fst (L' x) = - (fst (V x) * fst (L x) - snd (V x) * snd (L x)) /\
      snd (L' x) = - (fst (V x) * snd (L x) + snd (V x) * fst (L x))).
  { intros x Hx.
    pose proof (Hode x Hx) as Hxeq.
    destruct (L x) as [lx ly], (L' x) as [lx' ly'], (V x) as [vx vy].
    unfold c_sub, c_zero, c_mul in Hxeq. cbn [fst snd] in *.
    injection Hxeq as Hre Him. split; lra. }
  destruct (ray_linear_ode_no_zero_from_endpoint
              (fun x => fst (L x)) (fun x => snd (L x))
              (fun x => fst (L' x)) (fun x => snd (L' x))
              (fun x => fst (V x)) (fun x => snd (V x))
              a b M Hab Hnorm2_b Hder Hode_comp HV u Hu)
    as [_ [Hlb Hnz]].
  assert (Habs_b_pos : 0 < c_abs (L b))
    by (unfold c_abs; apply sqrt_lt_R0, c_norm2_pos_of_neq_zero; exact Hb).
  assert (Habs_prod_pos : 0 < c_abs (L b) * exp (- M * (b - u)))
    by (apply Rmult_lt_0_compat; [exact Habs_b_pos | apply exp_pos]).
  repeat split.
  - exact Habs_prod_pos.
  - replace (c_abs (L b) * exp (- M * (b - u)))
      with (sqrt (ray_norm2 (fun x => fst (L x)) (fun x => snd (L x)) b * exp (- 2 * M * (b - u)))).
    + unfold c_abs.
      replace (c_norm2 (L u))
        with (ray_norm2 (fun x => fst (L x)) (fun x => snd (L x)) u)
        by (unfold ray_norm2, c_norm2; reflexivity).
      apply sqrt_le_1_alt. exact Hlb.
    + rewrite sqrt_mult by (unfold ray_norm2, c_norm2 in *; nra || apply Rlt_le, exp_pos).
      replace (ray_norm2 (fun x => fst (L x)) (fun x => snd (L x)) b) with (c_norm2 (L b))
        by (unfold ray_norm2, c_norm2; reflexivity).
      replace (- 2 * M * (b - u)) with (- M * (b - u) + - M * (b - u)) by ring.
      rewrite exp_plus, sqrt_square by (apply Rlt_le, exp_pos).
      unfold c_abs. reflexivity.
  - intros Heq. rewrite Heq in Hnz. unfold c_zero in Hnz. cbn [fst snd] in Hnz.
    destruct Hnz; contradiction.
Qed.
