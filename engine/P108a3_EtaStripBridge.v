(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108a3_EtaStripBridge.v — Critical-Strip Holomorphicity of eta(s) for
    ALL Re(s) > 0 via Pairwise Abel/MVT Grouping (Section 10 of P108a).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Lia Reals Lra Rseries SeqProp List.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N08_SentinelLine
                        P00P_SbpLogHeights P00Q_DecayOscillationCylinder
                        P00R_CylinderEquivalence
                        P85e_EulerSieve P85f_ComplexDirichlet
                        P108a1_EtaStripRealMirror P108a2_EtaComplexHolomorphic.

Open Scope R_scope.

(** ========================================================================= *)
(** 10. CRITICAL-STRIP HOLOMORPHICITY OF eta(s) FOR ALL Re(s) > 0             *)
(**     Via pairwise Abel/MVT grouping of (2m+1)^(-s) - (2m+2)^(-s),          *)
(**     extending true complex differentiability across 0 < Re(s) <= 1.       *)
(** ========================================================================= *)

Lemma c_sum_2M_pairs : forall (f : nat -> C) (M : nat),
  c_sum f (2 * M) = c_sum (fun m => c_add (f (2 * m)%nat) (f (2 * m + 1)%nat)) M.
Proof.
  intros f M. induction M as [| m IH].
  - reflexivity.
  - replace (2 * S m)%nat with (S (S (2 * m))) by lia.
    cbn [c_sum]. rewrite IH.
    replace (2 * m + 1)%nat with (S (2 * m)) by lia.
    destruct (c_sum (fun k => c_add (f (2 * k)%nat) (f (2 * k + 1)%nat)) m) as [a b],
             (f (2 * m)%nat) as [c d], (f (S (2 * m))) as [e g].
    unfold c_add; simpl; f_equal; ring.
Qed.

Lemma eta_deriv_converges_re_pos : forall sg t : R,
  0 < sg ->
  exists D : C, c_lim (eta_deriv_partial (sg, t)) D.
Proof.
  intros sg t Hsg.
  set (d0 := sg / 2).
  assert (Hd0 : 0 < d0) by (unfold d0; lra).
  set (f := fun k => c_scale (pow (- 1) (S k) * ln (INR (S k))) (nat_cpow_neg (S k) (sg, t))).
  set (g := fun m => c_add (f (2 * m)%nat) (f (2 * m + 1)%nat)).
  set (C1 := 1 + (Rabs sg + Rabs t) / d0).
  assert (HC1 : 0 <= C1).
  { unfold C1, Rdiv. pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
    assert (0 < / d0) by (apply Rinv_0_lt_compat; exact Hd0); nra. }
  assert (Hg_bd : forall m,
    Rabs (fst (g m)) <= C1 * radial_decay (1 + sg - d0) m /\
    Rabs (snd (g m)) <= C1 * radial_decay (1 + sg - d0) m).
  { intro m.
    set (a := INR (2 * m + 1)).
    assert (Ha1 : 1 <= a) by (unfold a; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Ha_ge : INR (S m) <= a) by (unfold a; apply le_INR; lia).
    assert (Hpow_even : pow (- 1) (S (2 * m)) = - 1).
    { cbn [pow].
      assert (H2m : pow (- 1) (2 * m) = 1).
      { clear. induction m as [| m' IH]; [simpl; ring |].
        replace (2 * S m')%nat with (S (S (2 * m'))) by lia. cbn [pow]. rewrite IH; ring. }
      rewrite H2m; ring. }
    assert (Hpow_odd : pow (- 1) (S (2 * m + 1)) = 1).
    { replace (S (2 * m + 1)) with (2 * S m)%nat by lia.
      clear. induction (S m) as [| k IH]; [simpl; ring |].
      replace (2 * S k)%nat with (S (S (2 * k))) by lia. cbn [pow]. rewrite IH; ring. }
    assert (Hmatch :
      fst (g m) = (ln (a + 1) * exp (- sg * ln (a + 1)) * cos (t * ln (a + 1))) -
                  (ln a * exp (- sg * ln a) * cos (t * ln a)) /\
      snd (g m) = (- ln (a + 1) * exp (- sg * ln (a + 1)) * sin (t * ln (a + 1))) -
                  (- ln a * exp (- sg * ln a) * sin (t * ln a))).
    { unfold g, f, c_add, c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
      rewrite Hpow_even, Hpow_odd.
      replace (INR (S (2 * m))) with a by (unfold a; f_equal; lia).
      replace (INR (S (2 * m + 1))) with (a + 1)
        by (unfold a; rewrite <- S_INR; f_equal; lia).
      destruct (ccx_0_1_eval (- sg * ln a) (- t * ln a)) as [Hr1 Hi1].
      destruct (ccx_0_1_eval (- sg * ln (a + 1)) (- t * ln (a + 1))) as [Hr2 Hi2].
      rewrite Hr1, Hi1, Hr2, Hi2.
      replace (- t * ln a) with (- (t * ln a)) by ring.
      replace (- t * ln (a + 1)) with (- (t * ln (a + 1))) by ring.
      rewrite !cos_neg, !sin_neg. split; ring. }
    destruct (deriv_x_pow_ln1_bound a sg t d0 Ha1 Hd0 ltac:(unfold d0; lra)) as [Hb1 Hb2].
    destruct Hmatch as [Hm1 Hm2]. rewrite Hm1, Hm2.
    assert (Hrad : exp (- (1 + sg - d0) * ln a) <= radial_decay (1 + sg - d0) m).
    { unfold radial_decay. apply exp_neg_pos_ln_ge; [unfold d0; lra | | exact Ha_ge].
      replace 1 with (INR 1) by reflexivity; apply le_INR; lia. }
    unfold C1. split;
      [eapply Rle_trans; [exact Hb1 | apply Rmult_le_compat_l; [exact HC1 | exact Hrad]]
      | eapply Rle_trans; [exact Hb2 | apply Rmult_le_compat_l; [exact HC1 | exact Hrad]]]. }
  assert (HDr : exists Dr, Un_cv (Rsum_nat (fun m => fst (g m))) Dr).
  { apply Rsum_nat_converges_of_pseries_dom with C1 (1 + sg - d0); [exact HC1 | unfold d0; lra |].
    intro m; exact (proj1 (Hg_bd m)). }
  assert (HDi : exists Di, Un_cv (Rsum_nat (fun m => snd (g m))) Di).
  { apply Rsum_nat_converges_of_pseries_dom with C1 (1 + sg - d0); [exact HC1 | unfold d0; lra |].
    intro m; exact (proj2 (Hg_bd m)). }
  destruct HDr as [Dr HDr], HDi as [Di HDi].
  (* Single term f k -> 0 as k -> inf *)
  assert (Hf_zero : forall eps, 0 < eps -> exists K, forall k, (K <= k)%nat ->
    Rabs (fst (f k)) < eps /\ Rabs (snd (f k)) < eps).
  { intros eps Heps.
    assert (Hpow1 : forall k, Rabs (pow (- 1) (S k)) = 1).
    { clear. intro k. induction (S k) as [| m IH]; cbn [pow]; [apply Rabs_R1 |].
      rewrite Rabs_mult, IH. replace (Rabs (- 1)) with 1 by (unfold Rabs; destruct Rcase_abs; lra); ring. }
    assert (Hf_bd : forall k, c_abs (f k) <= (/ d0) * exp (- d0 * ln (INR (S k)))).
    { intro k. unfold f.
      assert (H1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
      assert (HL0 : 0 <= ln (INR (S k)))
        by (rewrite <- ln_1; destruct H1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
      assert (Hsc : forall c z, c_abs (c_scale c z) = Rabs c * c_abs z).
      { intros c [zr zi]. unfold c_abs, c_norm2, c_scale; cbn [fst snd].
        replace (c * zr * (c * zr) + c * zi * (c * zi)) with ((c * c) * (zr * zr + zi * zi)) by ring.
        rewrite sqrt_mult by nra. replace (c * c) with (Rsqr c) by reflexivity.
        rewrite sqrt_Rsqr_abs; reflexivity. }
      rewrite Hsc, Rabs_mult, Hpow1, Rmult_1_l, Rabs_pos_eq by exact HL0.
      rewrite nat_cpow_neg_abs; cbn [fst].
      pose proof (ln_le_exp_div_pos d0 (INR (S k)) Hd0 H1) as Hln.
      assert (Hmul : ln (INR (S k)) * exp (- sg * ln (INR (S k))) <=
                     (exp (d0 * ln (INR (S k))) / d0) * exp (- sg * ln (INR (S k)))).
      { apply Rmult_le_compat_r; [left; apply exp_pos | exact Hln]. }
      replace (exp (d0 * ln (INR (S k))) / d0 * exp (- sg * ln (INR (S k))))
        with (/ d0 * (exp (d0 * ln (INR (S k))) * exp (- sg * ln (INR (S k))))) in Hmul by (field; lra).
      rewrite <- exp_plus in Hmul.
      replace (d0 * ln (INR (S k)) + - sg * ln (INR (S k))) with (- d0 * ln (INR (S k))) in Hmul
        by (unfold d0; field).
      exact Hmul. }
    set (B := exp (ln (2 / (d0 * eps)) / d0)).
    destruct (archimed_cor1 (1 / (B + 1)) ltac:(apply Rdiv_lt_0_compat; [lra | pose proof (exp_pos (ln (2 / (d0 * eps)) / d0)); unfold B; lra]))
      as [K [HK HKpos]].
    exists K. intros k Hk.
    assert (Hsk_gt : B < INR (S k)).
    { assert (H1 : B + 1 < INR K).
      { apply (Rmult_lt_reg_l (/ (B + 1))); [apply Rinv_0_lt_compat; unfold B; pose proof (exp_pos (ln (2 / (d0 * eps)) / d0)); lra |].
        replace (/ (B + 1) * (B + 1)) with 1 by (field; unfold B; pose proof (exp_pos (ln (2 / (d0 * eps)) / d0)); lra).
        apply (Rmult_lt_reg_r (/ INR K)); [apply Rinv_0_lt_compat; apply lt_0_INR; lia |].
        replace (1 * / INR K) with (/ INR K) by ring.
        replace (/ (B + 1) * INR K * / INR K) with (1 / (B + 1)) by (field; split; [apply not_0_INR; lia | unfold B; pose proof (exp_pos (ln (2 / (d0 * eps)) / d0)); lra]).
        exact HK. }
      assert (Hle : INR K <= INR (S k)) by (apply le_INR; lia). lra. }
    assert (Hln_gt : ln (2 / (d0 * eps)) / d0 < ln (INR (S k))).
    { rewrite <- (ln_exp (ln (2 / (d0 * eps)) / d0)).
      apply ln_increasing; [apply exp_pos | exact Hsk_gt]. }
    assert (Hexp_lt : exp (- d0 * ln (INR (S k))) < d0 * eps / 2).
    { assert (Hmul : - d0 * ln (INR (S k)) < - ln (2 / (d0 * eps))).
      { assert (Ht : d0 * (ln (2 / (d0 * eps)) / d0) < d0 * ln (INR (S k))) by nra.
        replace (d0 * (ln (2 / (d0 * eps)) / d0)) with (ln (2 / (d0 * eps))) in Ht by (field; lra). lra. }
      apply Rlt_le_trans with (exp (- ln (2 / (d0 * eps)))); [apply exp_increasing; exact Hmul |].
      rewrite exp_Ropp, exp_ln by (apply Rdiv_lt_0_compat; nra).
      replace (/ (2 / (d0 * eps))) with (d0 * eps / 2) by (field; lra). lra. }
    assert (Habs_lt : c_abs (f k) < eps).
    { eapply Rle_lt_trans; [apply Hf_bd |].
      assert (Hinv : 0 < / d0) by (apply Rinv_0_lt_compat; exact Hd0).
      assert (Ht : / d0 * exp (- d0 * ln (INR (S k))) < / d0 * (d0 * eps / 2)) by nra.
      replace (/ d0 * (d0 * eps / 2)) with (eps / 2) in Ht by (field; lra). lra. }
    destruct (c_abs_components (f k)) as [Hc1 Hc2]; lra. }
  exists (Dr, Di).
  unfold c_lim, eta_deriv_partial, c_sum_from1; fold f; cbn [fst snd].
  split; intros eps Heps.
  - destruct (HDr (eps / 2) ltac:(lra)) as [M1 HM1].
    destruct (Hf_zero (eps / 2) ltac:(lra)) as [K1 HK1].
    exists (Nat.max (2 * M1) (S K1)). intros N HN.
    destruct (Nat.even N) eqn:Hev.
    + assert (HeqN : N = (2 * (N / 2))%nat).
      { apply Nat.even_spec in Hev; destruct Hev as [k Hk].
        rewrite Hk, Nat.mul_comm, Nat.div_mul by lia; ring. }
      rewrite HeqN, c_sum_2M_pairs, (proj1 (c_sum_components _ (N / 2))). fold g.
      eapply Rlt_trans; [apply HM1; lia | lra].
    + assert (HeqN : N = S (2 * (N / 2))).
      { pose proof (Nat.div_mod N 2 ltac:(lia)).
        destruct (Nat.odd N) eqn:Hod.
        - apply Nat.odd_spec in Hod; destruct Hod as [k Hk].
          assert (N / 2 = k)%nat by (rewrite Hk; replace (2 * k + 1)%nat with (1 + k * 2)%nat by lia; rewrite Nat.div_add by lia; simpl; lia).
          lia.
        - rewrite <- Nat.negb_even, Hev in Hod; discriminate. }
      rewrite HeqN; cbn [c_sum]; rewrite c_sum_2M_pairs.
      change (fst (c_add (c_sum (fun m => c_add (f (2 * m)%nat) (f (2 * m + 1)%nat)) (N / 2)) (f (2 * (N / 2))%nat)))
        with (fst (c_sum g (N / 2)) + fst (f (2 * (N / 2))%nat)).
      rewrite (proj1 (c_sum_components g (N / 2))).
      pose proof (HM1 (N / 2)%nat ltac:(lia)) as H1.
      pose proof (proj1 (HK1 (2 * (N / 2))%nat ltac:(lia))) as H2.
      unfold R_dist in *.
      replace (Rsum_nat (fun m => fst (g m)) (N / 2) + fst (f (2 * (N / 2))%nat) - Dr)
        with ((Rsum_nat (fun m => fst (g m)) (N / 2) - Dr) + fst (f (2 * (N / 2))%nat)) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang |].
      replace eps with (eps / 2 + eps / 2) by lra.
      apply Rplus_lt_compat; [exact H1 | exact H2].
  - destruct (HDi (eps / 2) ltac:(lra)) as [M1 HM1].
    destruct (Hf_zero (eps / 2) ltac:(lra)) as [K1 HK1].
    exists (Nat.max (2 * M1) (S K1)). intros N HN.
    destruct (Nat.even N) eqn:Hev.
    + assert (HeqN : N = (2 * (N / 2))%nat).
      { apply Nat.even_spec in Hev; destruct Hev as [k Hk].
        rewrite Hk, Nat.mul_comm, Nat.div_mul by lia; ring. }
      rewrite HeqN, c_sum_2M_pairs, (proj2 (c_sum_components _ (N / 2))). fold g.
      eapply Rlt_trans; [apply HM1; lia | lra].
    + assert (HeqN : N = S (2 * (N / 2))).
      { pose proof (Nat.div_mod N 2 ltac:(lia)).
        destruct (Nat.odd N) eqn:Hod.
        - apply Nat.odd_spec in Hod; destruct Hod as [k Hk].
          assert (N / 2 = k)%nat by (rewrite Hk; replace (2 * k + 1)%nat with (1 + k * 2)%nat by lia; rewrite Nat.div_add by lia; simpl; lia).
          lia.
        - rewrite <- Nat.negb_even, Hev in Hod; discriminate. }
      rewrite HeqN; cbn [c_sum]; rewrite c_sum_2M_pairs.
      change (snd (c_add (c_sum (fun m => c_add (f (2 * m)%nat) (f (2 * m + 1)%nat)) (N / 2)) (f (2 * (N / 2))%nat)))
        with (snd (c_sum g (N / 2)) + snd (f (2 * (N / 2))%nat)).
      rewrite (proj2 (c_sum_components g (N / 2))).
      pose proof (HM1 (N / 2)%nat ltac:(lia)) as H1.
      pose proof (proj2 (HK1 (2 * (N / 2))%nat ltac:(lia))) as H2.
      unfold R_dist in *.
      replace (Rsum_nat (fun m => snd (g m)) (N / 2) + snd (f (2 * (N / 2))%nat) - Di)
        with ((Rsum_nat (fun m => snd (g m)) (N / 2) - Di) + snd (f (2 * (N / 2))%nat)) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang |].
      replace eps with (eps / 2 + eps / 2) by lra.
      apply Rplus_lt_compat; [exact H1 | exact H2].
Qed.

Lemma nat_cpow_neg_pair_taylor2 : forall (m : nat) (sg t hr hi d0 : R),
  0 < d0 -> 4 * d0 <= sg ->
  c_abs (hr, hi) <= d0 ->
  let n1 := (2 * m + 1)%nat in
  let n2 := (2 * m + 2)%nat in
  let g0 := c_sub (nat_cpow_neg n1 (sg, t)) (nat_cpow_neg n2 (sg, t)) in
  let gh := c_sub (nat_cpow_neg n1 (sg + hr, t + hi)) (nat_cpow_neg n2 (sg + hr, t + hi)) in
  let dg := c_mul (c_sub (c_scale (- ln (INR n1)) (nat_cpow_neg n1 (sg, t)))
                         (c_scale (- ln (INR n2)) (nat_cpow_neg n2 (sg, t)))) (hr, hi) in
  let C2 := 2 / d0 + (Rabs sg + Rabs t + 2 * d0) / (d0 * d0) in
  Rabs (fst (c_sub (c_sub gh g0) dg)) <= 2 * C2 * (hr * hr + hi * hi) * radial_decay (1 + d0) m /\
  Rabs (snd (c_sub (c_sub gh g0) dg)) <= 2 * C2 * (hr * hr + hi * hi) * radial_decay (1 + d0) m.
Proof.
  intros m sg t hr hi d0 Hd0 Hsg4 Hh n1 n2 g0 gh dg C2.
  set (a := INR n1).
  assert (Ha1 : 1 <= a) by (unfold a, n1; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Ha_ge : INR (S m) <= a) by (unfold a, n1; apply le_INR; lia).
  assert (Ha2 : INR n2 = a + 1) by (unfold a, n1, n2; rewrite <- S_INR; f_equal; lia).
  set (L1 := ln a). set (L2 := ln (a + 1)).
  assert (Hhr_abs : Rabs hr <= d0) by (eapply Rle_trans; [apply (proj1 (c_abs_components (hr, hi))) | exact Hh]).
  assert (Hhi_abs : Rabs hi <= d0) by (eapply Rle_trans; [apply (proj2 (c_abs_components (hr, hi))) | exact Hh]).
  set (u1 := fun tau => exp (- (sg + tau * hr) * L1) * cos ((t + tau * hi) * L1)).
  set (v1 := fun tau => - exp (- (sg + tau * hr) * L1) * sin ((t + tau * hi) * L1)).
  set (u2 := fun tau => exp (- (sg + tau * hr) * L2) * cos ((t + tau * hi) * L2)).
  set (v2 := fun tau => - exp (- (sg + tau * hr) * L2) * sin ((t + tau * hi) * L2)).
  set (u  := fun tau => u1 tau - u2 tau).
  set (v  := fun tau => v1 tau - v2 tau).
  set (u1' := fun tau => - L1 * (hr * u1 tau - hi * v1 tau)).
  set (v1' := fun tau => - L1 * (hr * v1 tau + hi * u1 tau)).
  set (u2' := fun tau => - L2 * (hr * u2 tau - hi * v2 tau)).
  set (v2' := fun tau => - L2 * (hr * v2 tau + hi * u2 tau)).
  set (u' := fun tau => u1' tau - u2' tau).
  set (v' := fun tau => v1' tau - v2' tau).
  set (u1'' := fun tau => L1 * L1 * ((hr * hr - hi * hi) * u1 tau - 2 * hr * hi * v1 tau)).
  set (v1'' := fun tau => L1 * L1 * ((hr * hr - hi * hi) * v1 tau + 2 * hr * hi * u1 tau)).
  set (u2'' := fun tau => L2 * L2 * ((hr * hr - hi * hi) * u2 tau - 2 * hr * hi * v2 tau)).
  set (v2'' := fun tau => L2 * L2 * ((hr * hr - hi * hi) * v2 tau + 2 * hr * hi * u2 tau)).
  set (u'' := fun tau => u1'' tau - u2'' tau).
  set (v'' := fun tau => v1'' tau - v2'' tau).
  assert (Hsingle_d : forall L,
    let U := fun tau => exp (- (sg + tau * hr) * L) * cos ((t + tau * hi) * L) in
    let V := fun tau => - exp (- (sg + tau * hr) * L) * sin ((t + tau * hi) * L) in
    let U' := fun tau => - L * (hr * U tau - hi * V tau) in
    let V' := fun tau => - L * (hr * V tau + hi * U tau) in
    let U'' := fun tau => L * L * ((hr * hr - hi * hi) * U tau - 2 * hr * hi * V tau) in
    let V'' := fun tau => L * L * ((hr * hr - hi * hi) * V tau + 2 * hr * hi * U tau) in
    forall tau,
      derivable_pt_lim U tau (U' tau) /\ derivable_pt_lim V tau (V' tau) /\
      derivable_pt_lim U' tau (U'' tau) /\ derivable_pt_lim V' tau (V'' tau)).
  { intros L U V U' V' U'' V'' tau.
    assert (He : derivable_pt_lim (fun x => exp (- (sg + x * hr) * L)) tau
                   (exp (- (sg + tau * hr) * L) * (- hr * L))).
    { assert (Hl : derivable_pt_lim (fun x => - (sg + x * hr) * L) tau (- hr * L)).
      { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h H1 _.
        replace ((- (sg + (tau + h) * hr) * L - - (sg + tau * hr) * L) / h - - hr * L) with 0 by (field; exact H1).
        rewrite Rabs_R0; exact Heps. }
      exact (derivable_pt_lim_comp _ exp tau _ _ Hl (derivable_pt_lim_exp _)). }
    assert (Hc : derivable_pt_lim (fun x => cos ((t + x * hi) * L)) tau
                   (- sin ((t + tau * hi) * L) * (hi * L))).
    { assert (Hl : derivable_pt_lim (fun x => (t + x * hi) * L) tau (hi * L)).
      { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h H1 _.
        replace (((t + (tau + h) * hi) * L - (t + tau * hi) * L) / h - hi * L) with 0 by (field; exact H1).
        rewrite Rabs_R0; exact Heps. }
      exact (derivable_pt_lim_comp _ cos tau _ _ Hl (derivable_pt_lim_cos _)). }
    assert (Hs : derivable_pt_lim (fun x => sin ((t + x * hi) * L)) tau
                   (cos ((t + tau * hi) * L) * (hi * L))).
    { assert (Hl : derivable_pt_lim (fun x => (t + x * hi) * L) tau (hi * L)).
      { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h H1 _.
        replace (((t + (tau + h) * hi) * L - (t + tau * hi) * L) / h - hi * L) with 0 by (field; exact H1).
        rewrite Rabs_R0; exact Heps. }
      exact (derivable_pt_lim_comp _ sin tau _ _ Hl (derivable_pt_lim_sin _)). }
    assert (HU : derivable_pt_lim U tau (U' tau)).
    { pose proof (derivable_pt_lim_mult _ _ tau _ _ He Hc) as Hm.
      intros eps Heps; destruct (Hm eps Heps) as [d Hd]; exists d; intros h H1 H2.
      replace ((U (tau + h) - U tau) / h - U' tau)
        with (((fun x => exp (- (sg + x * hr) * L)) (tau + h) * (fun x => cos ((t + x * hi) * L)) (tau + h) -
               (fun x => exp (- (sg + x * hr) * L)) tau * (fun x => cos ((t + x * hi) * L)) tau) / h -
              (exp (- (sg + tau * hr) * L) * (- hr * L) * cos ((t + tau * hi) * L) +
               exp (- (sg + tau * hr) * L) * (- sin ((t + tau * hi) * L) * (hi * L))))
        by (unfold U', U, V; field; exact H1).
      apply Hd; assumption. }
    assert (HV : derivable_pt_lim V tau (V' tau)).
    { pose proof (derivable_pt_lim_scal _ (- 1) tau _ He) as Hne.
      pose proof (derivable_pt_lim_mult _ _ tau _ _ Hne Hs) as Hm.
      intros eps Heps; destruct (Hm eps Heps) as [d Hd]; exists d; intros h H1 H2.
      replace ((V (tau + h) - V tau) / h - V' tau)
        with ((mult_real_fct (- 1) (fun x => exp (- (sg + x * hr) * L)) (tau + h) * (fun x => sin ((t + x * hi) * L)) (tau + h) -
               mult_real_fct (- 1) (fun x => exp (- (sg + x * hr) * L)) tau * (fun x => sin ((t + x * hi) * L)) tau) / h -
              (- 1 * (exp (- (sg + tau * hr) * L) * (- hr * L)) * sin ((t + tau * hi) * L) +
               - 1 * exp (- (sg + tau * hr) * L) * (cos ((t + tau * hi) * L) * (hi * L))))
        by (unfold V', V, U, mult_real_fct; field; exact H1).
      apply Hd; assumption. }
    split; [exact HU | split; [exact HV | split]].
    - pose proof (derivable_pt_lim_minus _ _ tau _ _
                    (derivable_pt_lim_scal U hr tau (U' tau) HU)
                    (derivable_pt_lim_scal V hi tau (V' tau) HV)) as Hlin.
      pose proof (derivable_pt_lim_scal _ (- L) tau _ Hlin) as Hsc.
      intros eps Heps; destruct (Hsc eps Heps) as [d Hd]; exists d; intros h H1 H2.
      replace ((U' (tau + h) - U' tau) / h - U'' tau)
        with ((mult_real_fct (- L) (minus_fct (mult_real_fct hr U) (mult_real_fct hi V)) (tau + h) -
               mult_real_fct (- L) (minus_fct (mult_real_fct hr U) (mult_real_fct hi V)) tau) / h -
              - L * (hr * U' tau - hi * V' tau))
        by (unfold U'', U', V', mult_real_fct, minus_fct; field; exact H1).
      apply Hd; assumption.
    - pose proof (derivable_pt_lim_plus _ _ tau _ _
                    (derivable_pt_lim_scal V hr tau (V' tau) HV)
                    (derivable_pt_lim_scal U hi tau (U' tau) HU)) as Hlin.
      pose proof (derivable_pt_lim_scal _ (- L) tau _ Hlin) as Hsc.
      intros eps Heps; destruct (Hsc eps Heps) as [d Hd]; exists d; intros h H1 H2.
      replace ((V' (tau + h) - V' tau) / h - V'' tau)
        with ((mult_real_fct (- L) (plus_fct (mult_real_fct hr V) (mult_real_fct hi U)) (tau + h) -
               mult_real_fct (- L) (plus_fct (mult_real_fct hr V) (mult_real_fct hi U)) tau) / h -
              - L * (hr * V' tau + hi * U' tau))
        by (unfold V'', V', U', mult_real_fct, plus_fct; field; exact H1).
      apply Hd; assumption. }
  assert (Hu_d : forall tau, 0 <= tau <= 1 -> derivable_pt_lim u tau (u' tau)).
  { intros tau _. destruct (Hsingle_d L1 tau) as [H1 _], (Hsingle_d L2 tau) as [H2 _].
    exact (derivable_pt_lim_minus u1 u2 tau (u1' tau) (u2' tau) H1 H2). }
  assert (Hv_d : forall tau, 0 <= tau <= 1 -> derivable_pt_lim v tau (v' tau)).
  { intros tau _. destruct (Hsingle_d L1 tau) as [_ [H1 _]], (Hsingle_d L2 tau) as [_ [H2 _]].
    exact (derivable_pt_lim_minus v1 v2 tau (v1' tau) (v2' tau) H1 H2). }
  assert (Hu'_d : forall tau, 0 <= tau <= 1 -> derivable_pt_lim u' tau (u'' tau)).
  { intros tau _. destruct (Hsingle_d L1 tau) as [_ [_ [H1 _]]], (Hsingle_d L2 tau) as [_ [_ [H2 _]]].
    exact (derivable_pt_lim_minus u1' u2' tau (u1'' tau) (u2'' tau) H1 H2). }
  assert (Hv'_d : forall tau, 0 <= tau <= 1 -> derivable_pt_lim v' tau (v'' tau)).
  { intros tau _. destruct (Hsingle_d L1 tau) as [_ [_ [_ H1]]], (Hsingle_d L2 tau) as [_ [_ [_ H2]]].
    exact (derivable_pt_lim_minus v1' v2' tau (v1'' tau) (v2'' tau) H1 H2). }
  assert (HC2_0 : 0 <= C2).
  { unfold C2, Rdiv. pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
    assert (0 < / d0) by (apply Rinv_0_lt_compat; exact Hd0).
    assert (0 < / (d0 * d0)) by (apply Rinv_0_lt_compat; nra). nra. }
  assert (HM0 : 0 <= 2 * C2 * (hr * hr + hi * hi) * radial_decay (1 + d0) m).
  { unfold radial_decay. apply Rmult_le_pos; [nra | left; apply exp_pos]. }
  assert (Hcoef_bd : Rabs (hr * hr - hi * hi) + Rabs (2 * hr * hi) <= 2 * (hr * hr + hi * hi)).
  { assert (H1 : Rabs (hr * hr - hi * hi) <= hr * hr + hi * hi) by (unfold Rabs; destruct Rcase_abs; nra).
    assert (H2 : Rabs (2 * hr * hi) <= hr * hr + hi * hi)
      by (pose proof (Rle_0_sqr (hr - hi)); pose proof (Rle_0_sqr (hr + hi));
          unfold Rsqr in *; unfold Rabs; destruct Rcase_abs; lra).
    lra. }
  assert (H2nd_bd : forall tau, 0 <= tau <= 1 ->
    Rabs (u'' tau) <= 2 * C2 * (hr * hr + hi * hi) * radial_decay (1 + d0) m /\
    Rabs (v'' tau) <= 2 * C2 * (hr * hr + hi * hi) * radial_decay (1 + d0) m).
  { intros tau [Ht0 Ht1].
    set (sz := sg + tau * hr). set (tz := t + tau * hi).
    assert (Hsz_lo : 3 * d0 <= sz).
    { unfold sz. pose proof (Rle_abs (- hr)); rewrite Rabs_Ropp in H. nra. }
    assert (Hst_hi : Rabs sz + Rabs tz <= Rabs sg + Rabs t + 2 * d0).
    { unfold sz, tz.
      eapply Rle_trans; [apply Rplus_le_compat; apply Rabs_triang |].
      rewrite !Rabs_mult, (Rabs_pos_eq tau Ht0). nra. }
    destruct (deriv_x_pow_ln2_bound a sz tz d0 Ha1 Hd0 ltac:(lra)) as [Hb_u Hb_v].
    assert (HC_le : 2 / d0 + (Rabs sz + Rabs tz) / (d0 * d0) <= C2).
    { unfold C2, Rdiv. assert (0 < / (d0 * d0)) by (apply Rinv_0_lt_compat; nra). nra. }
    assert (Hrad_le : exp (- (1 + sz - 2 * d0) * ln a) <= radial_decay (1 + d0) m).
    { unfold radial_decay.
      eapply Rle_trans.
      - assert (Hln0 : 0 <= ln a)
          by (rewrite <- ln_1; destruct Ha1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
        assert (Hexp_le : - (1 + sz - 2 * d0) * ln a <= - (1 + d0) * ln a) by nra.
        destruct Hexp_le as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
      - apply exp_neg_pos_ln_ge; [lra | replace 1 with (INR 1) by reflexivity; apply le_INR; lia | exact Ha_ge]. }
    assert (Hdu : Rabs (L1 * L1 * u1 tau - L2 * L2 * u2 tau) <= C2 * radial_decay (1 + d0) m).
    { rewrite <- Rabs_Ropp.
      replace (- (L1 * L1 * u1 tau - L2 * L2 * u2 tau))
        with ((ln (a + 1) * ln (a + 1)) * exp (- sz * ln (a + 1)) * cos (tz * ln (a + 1)) -
              (ln a * ln a) * exp (- sz * ln a) * cos (tz * ln a))
        by (unfold u1, u2, L1, L2, sz, tz; ring).
      eapply Rle_trans; [exact Hb_u |].
      assert (He0 : 0 < exp (- (1 + sz - 2 * d0) * ln a)) by apply exp_pos.
      assert (Hr0 : 0 < radial_decay (1 + d0) m) by (unfold radial_decay; apply exp_pos).
      nra. }
    assert (Hdv : Rabs (L1 * L1 * v1 tau - L2 * L2 * v2 tau) <= C2 * radial_decay (1 + d0) m).
    { rewrite <- Rabs_Ropp.
      replace (- (L1 * L1 * v1 tau - L2 * L2 * v2 tau))
        with (- (ln (a + 1) * ln (a + 1)) * exp (- sz * ln (a + 1)) * sin (tz * ln (a + 1)) -
              - (ln a * ln a) * exp (- sz * ln a) * sin (tz * ln a))
        by (unfold v1, v2, L1, L2, sz, tz; ring).
      eapply Rle_trans; [exact Hb_v |].
      assert (He0 : 0 < exp (- (1 + sz - 2 * d0) * ln a)) by apply exp_pos.
      assert (Hr0 : 0 < radial_decay (1 + d0) m) by (unfold radial_decay; apply exp_pos).
      nra. }
    pose proof (Rabs_pos (hr * hr - hi * hi)); pose proof (Rabs_pos (2 * hr * hi)).
    set (Rrad := C2 * radial_decay (1 + d0) m) in *.
    assert (Hr0 : 0 <= Rrad) by (unfold Rrad, radial_decay; apply Rmult_le_pos; [exact HC2_0 | left; apply exp_pos]).
    replace (2 * C2 * (hr * hr + hi * hi) * radial_decay (1 + d0) m)
      with (2 * (hr * hr + hi * hi) * Rrad) by (unfold Rrad; ring).
    split.
    - replace (u'' tau) with ((hr * hr - hi * hi) * (L1 * L1 * u1 tau - L2 * L2 * u2 tau) +
                              - ((2 * hr * hi) * (L1 * L1 * v1 tau - L2 * L2 * v2 tau)))
        by (unfold u'', u1'', u2''; ring).
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite Rabs_Ropp, (Rabs_mult (hr * hr - hi * hi)), (Rabs_mult (2 * hr * hi)).
      assert (Hs1 : Rabs (hr * hr - hi * hi) * Rabs (L1 * L1 * u1 tau - L2 * L2 * u2 tau) <= Rabs (hr * hr - hi * hi) * Rrad)
        by (apply Rmult_le_compat_l; [apply Rabs_pos | exact Hdu]).
      assert (Hs2 : Rabs (2 * hr * hi) * Rabs (L1 * L1 * v1 tau - L2 * L2 * v2 tau) <= Rabs (2 * hr * hi) * Rrad)
        by (apply Rmult_le_compat_l; [apply Rabs_pos | exact Hdv]).
      assert (Hs3 : (Rabs (hr * hr - hi * hi) + Rabs (2 * hr * hi)) * Rrad <= 2 * (hr * hr + hi * hi) * Rrad)
        by (apply Rmult_le_compat_r; [exact Hr0 | exact Hcoef_bd]).
      rewrite Rmult_plus_distr_r in Hs3; lra.
    - replace (v'' tau) with ((hr * hr - hi * hi) * (L1 * L1 * v1 tau - L2 * L2 * v2 tau) +
                              (2 * hr * hi) * (L1 * L1 * u1 tau - L2 * L2 * u2 tau))
        by (unfold v'', v1'', v2''; ring).
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite (Rabs_mult (hr * hr - hi * hi)), (Rabs_mult (2 * hr * hi)).
      assert (Hs1 : Rabs (hr * hr - hi * hi) * Rabs (L1 * L1 * v1 tau - L2 * L2 * v2 tau) <= Rabs (hr * hr - hi * hi) * Rrad)
        by (apply Rmult_le_compat_l; [apply Rabs_pos | exact Hdv]).
      assert (Hs2 : Rabs (2 * hr * hi) * Rabs (L1 * L1 * u1 tau - L2 * L2 * u2 tau) <= Rabs (2 * hr * hi) * Rrad)
        by (apply Rmult_le_compat_l; [apply Rabs_pos | exact Hdu]).
      assert (Hs3 : (Rabs (hr * hr - hi * hi) + Rabs (2 * hr * hi)) * Rrad <= 2 * (hr * hr + hi * hi) * Rrad)
        by (apply Rmult_le_compat_r; [exact Hr0 | exact Hcoef_bd]).
      rewrite Rmult_plus_distr_r in Hs3; lra. }
  assert (Hmatch :
    fst (c_sub (c_sub gh g0) dg) = u 1 - u 0 - u' 0 /\
    snd (c_sub (c_sub gh g0) dg) = v 1 - v 0 - v' 0).
  { unfold gh, g0, dg, c_sub, c_mul, c_scale, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
    rewrite Ha2; fold a; fold L1; fold L2.
    destruct (ccx_0_1_eval (- (sg + hr) * L1) (- (t + hi) * L1)) as [H1r H1i].
    destruct (ccx_0_1_eval (- (sg + hr) * L2) (- (t + hi) * L2)) as [H2r H2i].
    destruct (ccx_0_1_eval (- sg * L1) (- t * L1)) as [H3r H3i].
    destruct (ccx_0_1_eval (- sg * L2) (- t * L2)) as [H4r H4i].
    rewrite H1r, H1i, H2r, H2i, H3r, H3i, H4r, H4i.
    unfold u, v, u', v', u1', u2', v1', v2', u1, u2, v1, v2.
    replace (sg + 1 * hr) with (sg + hr) by ring.
    replace (sg + 0 * hr) with sg by ring.
    replace (t + 1 * hi) with (t + hi) by ring.
    replace (t + 0 * hi) with t by ring.
    replace (- (t + hi) * L1) with (- ((t + hi) * L1)) by ring.
    replace (- (t + hi) * L2) with (- ((t + hi) * L2)) by ring.
    replace (- t * L1) with (- (t * L1)) by ring.
    replace (- t * L2) with (- (t * L2)) by ring.
    rewrite !cos_neg, !sin_neg. split; ring. }
  destruct Hmatch as [Hm1 Hm2]. rewrite Hm1, Hm2.
  split.
  - apply (mvt_second_order_bound u u' u'' _ HM0 Hu_d Hu'_d (fun tau Htau => proj1 (H2nd_bd tau Htau))).
  - apply (mvt_second_order_bound v v' v'' _ HM0 Hv_d Hv'_d (fun tau Htau => proj2 (H2nd_bd tau Htau))).
Qed.

(** TRUE COMPLEX HOLOMORPHICITY OF eta(s) ON THE ENTIRE RIGHT HALF-PLANE Re(s) > 0
    (including the entire critical strip 0 < Re(s) < 1 and the boundary Re(s) = 1):
    for EVERY [s = (sg, t)] with [0 < sg], the derivative series [eta_deriv_partial s]
    converges to [D : C], and there exists [K_s >= 0] such that for ALL complex
    perturbations [h] with [c_abs h <= sg / 4] and limits [E0 = eta(s)], [Eh = eta(s + h)]:
      [c_abs (Eh - E0 - D * h) <= K_s * (c_abs h)^2],
    hence [forall eps > 0, exists delta > 0, c_abs h < delta -> c_abs (Eh - E0 - D * h) <= eps * c_abs h]! *)
Theorem eta_holomorphic_re_pos : forall sg t : R,
  0 < sg ->
  exists (E0 D : C) (K_s : R),
    c_lim (eta_partial (sg, t)) E0 /\
    c_lim (eta_deriv_partial (sg, t)) D /\
    0 <= K_s /\
    (forall h Eh,
       c_abs h <= sg / 4 ->
       c_lim (eta_partial (c_add (sg, t) h)) Eh ->
       c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= K_s * (c_abs h * c_abs h)) /\
    (forall eps : R, 0 < eps ->
       exists delta : R, 0 < delta /\
       forall h Eh,
         c_abs h < delta ->
         c_lim (eta_partial (c_add (sg, t) h)) Eh ->
         c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= eps * c_abs h).
Proof.
  intros sg t Hsg.
  set (d0 := sg / 4).
  assert (Hd0 : 0 < d0) by (unfold d0; lra).
  destruct (eta_converges_re_pos (sg, t) ltac:(simpl; exact Hsg)) as [E0 HE0].
  destruct (eta_deriv_converges_re_pos sg t Hsg) as [D HD].
  assert (HSp : exists Sp, Un_cv (Rsum_nat (radial_decay (1 + d0))) Sp).
  { apply Rsum_nat_converges_of_pseries_dom with 1 (1 + d0); [lra | lra |].
    intro k. unfold radial_decay. rewrite Rabs_pos_eq by (left; apply exp_pos). lra. }
  destruct HSp as [Sp HSp].
  assert (HSp_nonneg : 0 <= Sp).
  { destruct (Rle_lt_dec 0 Sp) as [Hle | Hgt]; [exact Hle |].
    exfalso. destruct (HSp (- Sp / 2) ltac:(lra)) as [N HN].
    pose proof (HN N ltac:(lia)) as Hd. unfold R_dist in Hd. apply Rabs_def2 in Hd.
    assert (Hnn : forall m, 0 <= Rsum_nat (radial_decay (1 + d0)) m).
    { induction m as [| m' IHm]; cbn [Rsum_nat]; [lra |].
      assert (Hr0 : 0 <= radial_decay (1 + d0) m') by (unfold radial_decay; left; apply exp_pos). lra. }
    pose proof (Hnn N); lra. }
  set (C2 := 2 / d0 + (Rabs sg + Rabs t + 2 * d0) / (d0 * d0)).
  assert (HC2_0 : 0 <= C2).
  { unfold C2, Rdiv. pose proof (Rabs_pos sg); pose proof (Rabs_pos t).
    assert (0 < / d0) by (apply Rinv_0_lt_compat; exact Hd0).
    assert (0 < / (d0 * d0)) by (apply Rinv_0_lt_compat; nra). nra. }
  set (K_s := 4 * C2 * Sp).
  assert (HKs0 : 0 <= K_s) by (unfold K_s; nra).
  exists E0, D, K_s.
  assert (Hquad : forall h Eh,
    c_abs h <= d0 ->
    c_lim (eta_partial (c_add (sg, t) h)) Eh ->
    c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= K_s * (c_abs h * c_abs h)).
  { intros [hr hi] Eh Hh HEh.
    assert (Hcabs_sq : c_abs (hr, hi) * c_abs (hr, hi) = hr * hr + hi * hi).
    { unfold c_abs, c_norm2; cbn [fst snd]. apply sqrt_def; nra. }
    assert (Hpart : forall M,
      Rabs (fst (c_sub (c_sub (eta_partial (sg + hr, t + hi) (2 * M)) (eta_partial (sg, t) (2 * M)))
                       (c_mul (eta_deriv_partial (sg, t) (2 * M)) (hr, hi)))) <=
        2 * C2 * (hr * hr + hi * hi) * Rsum_nat (radial_decay (1 + d0)) M /\
      Rabs (snd (c_sub (c_sub (eta_partial (sg + hr, t + hi) (2 * M)) (eta_partial (sg, t) (2 * M)))
                       (c_mul (eta_deriv_partial (sg, t) (2 * M)) (hr, hi)))) <=
        2 * C2 * (hr * hr + hi * hi) * Rsum_nat (radial_decay (1 + d0)) M).
    { induction M as [| m [IHr IHi]].
      - unfold eta_partial, eta_deriv_partial, c_sum_from1; cbn [Nat.mul c_sum Rsum_nat].
        unfold c_sub, c_mul, c_zero; simpl.
        replace (0 - 0 - (0 * hr - 0 * hi)) with 0 by ring.
        replace (0 - 0 - (0 * hi + 0 * hr)) with 0 by ring.
        rewrite Rabs_R0; lra.
      - unfold eta_partial, eta_deriv_partial, c_sum_from1 in *.
        replace (2 * S m)%nat with (S (S (2 * m))) by lia.
        cbn [c_sum Rsum_nat].
        assert (Hpow_2m : pow (- 1) (2 * m) = 1).
        { clear. induction m as [| k IH]; [simpl; ring |].
          replace (2 * S k)%nat with (S (S (2 * k))) by lia. cbn [pow]. rewrite IH; ring. }
        replace (S (2 * m) - 1)%nat with (2 * m)%nat by lia.
        replace (S (S (2 * m)) - 1)%nat with (S (2 * m))%nat by lia.
        assert (Hpow_s2m : pow (- 1) (S (2 * m)) = - 1) by (cbn [pow]; rewrite Hpow_2m; ring).
        assert (Hpow_ss2m : pow (- 1) (S (S (2 * m))) = 1) by (cbn [pow]; rewrite Hpow_2m; ring).
        rewrite Hpow_2m, Hpow_s2m, Hpow_ss2m.
        destruct (nat_cpow_neg_pair_taylor2 m sg t hr hi d0 Hd0 ltac:(unfold d0; lra) Hh) as [Htr Hti].
        fold C2 in Htr, Hti.
        replace (S (2 * m))%nat with (2 * m + 1)%nat in * by lia.
        replace (S (2 * m + 1))%nat with (2 * m + 2)%nat in * by lia.
        set (Ah := c_sum (fun k => c_scale (pow (- 1) (S k - 1)) (nat_cpow_neg (S k) (sg + hr, t + hi))) (2 * m)) in *.
        set (A0 := c_sum (fun k => c_scale (pow (- 1) (S k - 1)) (nat_cpow_neg (S k) (sg, t))) (2 * m)) in *.
        set (Ad := c_sum (fun k => c_scale (pow (- 1) (S k) * ln (INR (S k))) (nat_cpow_neg (S k) (sg, t))) (2 * m)) in *.
        set (z1h := nat_cpow_neg (2 * m + 1) (sg + hr, t + hi)) in *.
        set (z2h := nat_cpow_neg (2 * m + 2) (sg + hr, t + hi)) in *.
        set (z10 := nat_cpow_neg (2 * m + 1) (sg, t)) in *.
        set (z20 := nat_cpow_neg (2 * m + 2) (sg, t)) in *.
        split.
        + replace (fst (c_sub (c_sub (c_add (c_add Ah (c_scale 1 z1h)) (c_scale (- 1) z2h))
                                     (c_add (c_add A0 (c_scale 1 z10)) (c_scale (- 1) z20)))
                              (c_mul (c_add (c_add Ad (c_scale (- 1 * ln (INR (2 * m + 1))) z10))
                                            (c_scale (1 * ln (INR (2 * m + 2))) z20)) (hr, hi))))
            with (fst (c_sub (c_sub Ah A0) (c_mul Ad (hr, hi))) +
                  fst (c_sub (c_sub (c_sub z1h z2h) (c_sub z10 z20))
                             (c_mul (c_sub (c_scale (- ln (INR (2 * m + 1))) z10)
                                           (c_scale (- ln (INR (2 * m + 2))) z20)) (hr, hi))))
            by (destruct Ah, A0, Ad, z1h, z2h, z10, z20; unfold c_add, c_sub, c_mul, c_scale; cbn [fst snd]; ring).
          eapply Rle_trans; [apply Rabs_triang | lra].
        + replace (snd (c_sub (c_sub (c_add (c_add Ah (c_scale 1 z1h)) (c_scale (- 1) z2h))
                                     (c_add (c_add A0 (c_scale 1 z10)) (c_scale (- 1) z20)))
                              (c_mul (c_add (c_add Ad (c_scale (- 1 * ln (INR (2 * m + 1))) z10))
                                            (c_scale (1 * ln (INR (2 * m + 2))) z20)) (hr, hi))))
            with (snd (c_sub (c_sub Ah A0) (c_mul Ad (hr, hi))) +
                  snd (c_sub (c_sub (c_sub z1h z2h) (c_sub z10 z20))
                             (c_mul (c_sub (c_scale (- ln (INR (2 * m + 1))) z10)
                                           (c_scale (- ln (INR (2 * m + 2))) z20)) (hr, hi))))
            by (destruct Ah, A0, Ad, z1h, z2h, z10, z20; unfold c_add, c_sub, c_mul, c_scale; cbn [fst snd]; ring).
          eapply Rle_trans; [apply Rabs_triang | lra]. }
    assert (Hsubseq : forall (u_n : nat -> R) L, Un_cv u_n L -> Un_cv (fun M => u_n (2 * M)%nat) L).
    { intros u_n L Hu eps Heps. destruct (Hu eps Heps) as [N HN]. exists N. intros M HM. apply HN; lia. }
    assert (Hlim_re :
      Un_cv (fun M => fst (c_sub (c_sub (eta_partial (sg + hr, t + hi) (2 * M)) (eta_partial (sg, t) (2 * M)))
                                 (c_mul (eta_deriv_partial (sg, t) (2 * M)) (hr, hi))))
            (fst (c_sub (c_sub Eh E0) (c_mul D (hr, hi))))).
    { destruct HEh as [HEhr _], HE0 as [HE0r _], HD as [HDr_c HDi_c].
      unfold c_sub, c_mul; cbn [fst snd].
      apply CV_minus; [apply CV_minus; [exact (Hsubseq _ _ HEhr) | exact (Hsubseq _ _ HE0r)] |].
      apply CV_minus;
        [apply CV_mult; [exact (Hsubseq _ _ HDr_c) | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; lra]
        | apply CV_mult; [exact (Hsubseq _ _ HDi_c) | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; lra]]. }
    assert (Hlim_im :
      Un_cv (fun M => snd (c_sub (c_sub (eta_partial (sg + hr, t + hi) (2 * M)) (eta_partial (sg, t) (2 * M)))
                                 (c_mul (eta_deriv_partial (sg, t) (2 * M)) (hr, hi))))
            (snd (c_sub (c_sub Eh E0) (c_mul D (hr, hi))))).
    { destruct HEh as [_ HEhi], HE0 as [_ HE0i], HD as [HDr_c HDi_c].
      unfold c_sub, c_mul; cbn [fst snd].
      apply CV_minus; [apply CV_minus; [exact (Hsubseq _ _ HEhi) | exact (Hsubseq _ _ HE0i)] |].
      apply CV_plus;
        [apply CV_mult; [exact (Hsubseq _ _ HDr_c) | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; lra]
        | apply CV_mult; [exact (Hsubseq _ _ HDi_c) | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; lra]]. }
    assert (Hlim_le : forall (u_n : nat -> R) (L_u : R),
      Un_cv u_n L_u ->
      (forall M, Rabs (u_n M) <= 2 * C2 * (hr * hr + hi * hi) * Rsum_nat (radial_decay (1 + d0)) M) ->
      Rabs L_u <= 2 * C2 * (hr * hr + hi * hi) * Sp).
    { intros u_n L_u Hcu Hbd.
      destruct (Rle_lt_dec (Rabs L_u) (2 * C2 * (hr * hr + hi * hi) * Sp)) as [Hle | Hgt]; [exact Hle |].
      exfalso. set (gap := Rabs L_u - 2 * C2 * (hr * hr + hi * hi) * Sp).
      assert (Hgap : 0 < gap) by (unfold gap; lra).
      destruct (Hcu (gap / 2) ltac:(lra)) as [N1 HN1].
      set (Cf := 2 * C2 * (hr * hr + hi * hi) + 1).
      assert (HCf : 0 < Cf) by (unfold Cf; nra).
      destruct (HSp (gap / (2 * Cf)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N2 HN2].
      set (n := Nat.max N1 N2).
      pose proof (HN1 n ltac:(unfold n; lia)) as H1.
      pose proof (HN2 n ltac:(unfold n; lia)) as H2.
      pose proof (Hbd n) as Hbn.
      unfold R_dist in H1, H2; apply Rabs_def2 in H1; apply Rabs_def2 in H2.
      assert (Habs_diff : Rabs L_u - Rabs (u_n n) <= Rabs (u_n n - L_u)).
      { pose proof (Rabs_triang_inv L_u (u_n n)) as Hti.
        rewrite <- Rabs_Ropp with (x := L_u - u_n n) in Hti.
        replace (- (L_u - u_n n)) with (u_n n - L_u) in Hti by ring; lra. }
      assert (Hstep : 2 * C2 * (hr * hr + hi * hi) * (Rsum_nat (radial_decay (1 + d0)) n - Sp) <= Cf * (gap / (2 * Cf))).
      { assert (Hcoef : 0 <= 2 * C2 * (hr * hr + hi * hi)) by nra.
        destruct (Rle_lt_dec (Rsum_nat (radial_decay (1 + d0)) n - Sp) 0).
        - assert (0 <= Cf * (gap / (2 * Cf))) by (unfold Rdiv; assert (0 < / (2 * Cf)) by (apply Rinv_0_lt_compat; lra); nra). nra.
        - assert (Hlt_c : 2 * C2 * (hr * hr + hi * hi) < Cf) by (unfold Cf; lra). nra. }
      replace (Cf * (gap / (2 * Cf))) with (gap / 2) in Hstep by (field; lra).
      assert (H1abs : Rabs (u_n n - L_u) < gap / 2) by (apply Rabs_def1; lra).
      unfold gap in *; lra. }
    pose proof (Hlim_le _ _ Hlim_re (fun M => proj1 (Hpart M))) as Hre_bd.
    pose proof (Hlim_le _ _ Hlim_im (fun M => proj2 (Hpart M))) as Him_bd.
    set (W := c_sub (c_sub Eh E0) (c_mul D (hr, hi))) in *.
    assert (Hcabs_tri : c_abs W <= Rabs (fst W) + Rabs (snd W)).
    { destruct W as [wr wi]; unfold c_abs, c_norm2; cbn [fst snd].
      rewrite <- (sqrt_square (Rabs wr + Rabs wi))
        by (pose proof (Rabs_pos wr); pose proof (Rabs_pos wi); lra).
      apply sqrt_le_1_alt.
      pose proof (Rabs_pos wr); pose proof (Rabs_pos wi).
      pose proof (Rle_abs wr); pose proof (Rle_abs (- wr)).
      pose proof (Rle_abs wi); pose proof (Rle_abs (- wi)).
      rewrite !Rabs_Ropp in *; nra. }
    eapply Rle_trans; [exact Hcabs_tri |].
    rewrite Hcabs_sq. unfold K_s; lra. }
  split; [exact HE0 |].
  split; [exact HD |].
  split; [exact HKs0 |].
  split; [exact Hquad |].
  intros eps Heps.
  exists (Rmin d0 (eps / (K_s + 1))).
  split.
  - apply Rmin_pos; [exact Hd0 | apply Rdiv_lt_0_compat; lra].
  - intros h Eh Hh HEh.
    assert (Hh1 : c_abs h <= d0) by (eapply Rle_trans; [left; exact Hh | apply Rmin_l]).
    assert (Hh2 : c_abs h < eps / (K_s + 1)) by (eapply Rlt_le_trans; [exact Hh | apply Rmin_r]).
    pose proof (Hquad h Eh Hh1 HEh) as Hq.
    assert (Hh0 : 0 <= c_abs h) by (unfold c_abs; apply sqrt_pos).
    assert (HK_le : K_s * c_abs h <= eps).
    { apply (Rmult_le_reg_r (/ (K_s + 1))); [apply Rinv_0_lt_compat; lra |].
      replace (eps * / (K_s + 1)) with (eps / (K_s + 1)) by reflexivity.
      assert (H1 : K_s * c_abs h * / (K_s + 1) <= c_abs h).
      { replace (K_s * c_abs h * / (K_s + 1)) with ((K_s / (K_s + 1)) * c_abs h) by (field; lra).
        assert (Hfrac : K_s / (K_s + 1) <= 1).
        { apply (Rmult_le_reg_r (K_s + 1)); [lra |].
          replace (K_s / (K_s + 1) * (K_s + 1)) with K_s by (field; lra). lra. }
        nra. }
      lra. }
    eapply Rle_trans; [exact Hq | nra].
Qed.

(** Corollary: true complex holomorphicity of eta(s) throughout the critical strip 0 < Re(s) < 1. *)
Theorem eta_holomorphic_in_critical_strip : forall sg t : R,
  in_critical_strip (sg, t) ->
  exists (E0 D : C) (K_s : R),
    c_lim (eta_partial (sg, t)) E0 /\
    c_lim (eta_deriv_partial (sg, t)) D /\
    0 <= K_s /\
    (forall h Eh,
       c_abs h <= sg / 4 ->
       c_lim (eta_partial (c_add (sg, t) h)) Eh ->
       c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= K_s * (c_abs h * c_abs h)) /\
    (forall eps : R, 0 < eps ->
       exists delta : R, 0 < delta /\
       forall h Eh,
         c_abs h < delta ->
         c_lim (eta_partial (c_add (sg, t) h)) Eh ->
         c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= eps * c_abs h).
Proof.
  intros sg t [Hpos _]. cbn [fst] in Hpos.
  exact (eta_holomorphic_re_pos sg t Hpos).
Qed.

