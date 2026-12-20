(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap3a_DirichletLogDerivHol.v — Constructive Dirichlet L and Derivative
    on Re(s) > 0 via Abel Summation Clamp, Holomorphicity, Tail Bound & Non-Vanishing.

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108+ imports. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N09a_PrimeSieveLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N19_ResidueModLine N26_ComplexPrimitiveLine
                        N27_RebaseIntegralLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P85n1_PrimeAbelCancel P87d_EtaZeroMirror
                        P87k_DirichletCylinderL P87n_DirichletStripCylinder
                        P87w_EulerLogDeriv
                        P87an1_ComplexPrimitiveCylCore
                        P87ao1a_FiniteComplexSums P87ao2a_TwistedThetaCore
                        P87ap1_FiniteCharDualGroup
                        P87ap2_HolomorphicBoxIdentity.
From SBP Require Export P87ap3a1_DirichletLogDerivCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 3. CONSTRUCTIVE L_val, L_deriv_val VIA ABEL CLAMP & Re(s) > 0 ANALYTICITY *)
(** ========================================================================= *)

Definition clamp_C (M : R) (z : C) : C :=
  if Rle_dec (c_abs z) M then z else c_zero.

Definition abel_char_coeff (q : Z) (psi : Z -> R) (n : nat) : C :=
  clamp_C (IZR (Z.max 1 q)) (char_sum (phase_char_cyl q psi) (S n)).

Definition abel_step_weight (n : nat) (s : C) : C :=
  c_sub (nat_cpow_neg (S n) s) (nat_cpow_neg (S (S n)) s).

Definition abel_step_weight' (n : nat) (s : C) : C :=
  c_sub (c_scale (ln (INR (S (S n)))) (nat_cpow_neg (S (S n)) s))
        (c_scale (ln (INR (S n))) (nat_cpow_neg (S n) s)).

Lemma clamp_C_abs_le : forall M z,
  0 <= M -> c_abs (clamp_C M z) <= M.
Proof.
  intros M z HM. unfold clamp_C. destruct (Rle_dec (c_abs z) M); [assumption | rewrite c_abs_zero; exact HM].
Qed.

Lemma Rsum_nat_ext_all : forall (f g : nat -> R) N,
  (forall k, f k = g k) -> Rsum_nat f N = Rsum_nat g N.
Proof.
  intros f g N Hfg. induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity | rewrite IH, Hfg; reflexivity].
Qed.

Lemma un_cv_implies_cauchy : forall (u : nat -> R) (L : R),
  Un_cv u L -> Cauchy_crit u.
Proof.
  intros u L HL eps Heps.
  destruct (HL (eps / 2) ltac:(lra)) as [N HN].
  exists N; intros n m Hn Hm.
  unfold R_dist in *.
  pose proof (HN n Hn); pose proof (HN m Hm).
  replace (u n - u m) with ((u n - L) - (u m - L)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra].
Qed.

Lemma abel_step_weight_box_bound : forall a b c d,
  0 < a -> a <= b -> c <= d ->
  exists K : R, 0 <= K /\
  forall n z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
    let w := (ln (INR (S (S n))) * ln (INR (S (S n))) + 1) *
             exp (- (a + 1) * ln (INR (S n))) in
    c_abs (abel_step_weight n z) <= K * w /\
    c_abs (abel_step_weight' n z) <= K * w /\
    c_abs (c_sub (c_sub (abel_step_weight n (c_add z h)) (abel_step_weight n z))
                 (c_mul (abel_step_weight' n z) h)) <= K * w * (c_abs h * c_abs h) /\
    c_abs (c_sub (abel_step_weight' n (c_add z h)) (abel_step_weight' n z)) <= K * w * c_abs h.
Proof.
  intros a b c d Ha Hab Hcd.
  destruct (cpow_neg_R_x_quad_diff_bound a b c d Ha Hab Hcd) as [K [HK Hbd]].
  exists K; split; [exact HK |].
  intros n z h Hz Hzh w.
  assert (Hx1 : 1 <= INR (S n)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hx12 : INR (S n) <= INR (S (S n))) by (apply le_INR; lia).
  destruct (Hbd (INR (S n)) (INR (S (S n))) z h Hx1 Hx12 Hz Hzh) as [B1 [B2 [B3 B4]]].
  assert (Hdiff1 : INR (S (S n)) - INR (S n) = 1) by (rewrite (S_INR (S n)); ring).
  assert (Hw_eq : (INR (S (S n)) - INR (S n)) *
                  (ln (INR (S (S n))) * ln (INR (S (S n))) + 1) *
                  exp (- (a + 1) * ln (INR (S n))) = w)
    by (unfold w; rewrite Hdiff1; ring).
  rewrite Hw_eq in B1, B2, B3, B4.
  assert (Heq1 : abel_step_weight n z =
    c_sub (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n))))
          (c_exp_cyl (- fst z * ln (INR (S (S n)))) (- snd z * ln (INR (S (S n))))))
    by reflexivity.
  assert (Heq2 : abel_step_weight' n z =
    c_sub (c_scale (- ln (INR (S n))) (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n)))))
          (c_scale (- ln (INR (S (S n)))) (c_exp_cyl (- fst z * ln (INR (S (S n)))) (- snd z * ln (INR (S (S n))))))).
  { unfold abel_step_weight', nat_cpow_neg.
    destruct (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n)))),
             (c_exp_cyl (- fst z * ln (INR (S (S n)))) (- snd z * ln (INR (S (S n)))));
      unfold c_sub, c_scale; cbn [fst snd]; f_equal; ring. }
  repeat split.
  - rewrite Heq1; exact B1.
  - rewrite Heq2, c_abs_sub_rev; exact B2.
  - assert (Heq3 :
      c_sub (c_sub (abel_step_weight n (c_add z h)) (abel_step_weight n z))
            (c_mul (abel_step_weight' n z) h) =
      c_sub (c_sub (c_sub (c_exp_cyl (- fst (c_add z h) * ln (INR (S n))) (- snd (c_add z h) * ln (INR (S n))))
                          (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n)))))
                   (c_mul (c_scale (- ln (INR (S n))) (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n))))) h))
            (c_sub (c_sub (c_exp_cyl (- fst (c_add z h) * ln (INR (S (S n)))) (- snd (c_add z h) * ln (INR (S (S n)))))
                          (c_exp_cyl (- fst z * ln (INR (S (S n)))) (- snd z * ln (INR (S (S n))))))
                   (c_mul (c_scale (- ln (INR (S (S n)))) (c_exp_cyl (- fst z * ln (INR (S (S n)))) (- snd z * ln (INR (S (S n)))))) h))).
    { unfold abel_step_weight, abel_step_weight', nat_cpow_neg.
      destruct (c_exp_cyl (- fst (c_add z h) * ln (INR (S n))) (- snd (c_add z h) * ln (INR (S n)))),
               (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n)))),
               (c_exp_cyl (- fst (c_add z h) * ln (INR (S (S n)))) (- snd (c_add z h) * ln (INR (S (S n))))),
               (c_exp_cyl (- fst z * ln (INR (S (S n)))) (- snd z * ln (INR (S (S n))))), h;
        unfold c_sub, c_scale, c_mul; cbn [fst snd]; f_equal; ring. }
    rewrite Heq3, c_abs_sub_rev; exact B3.
  - assert (Heq4 :
      c_sub (abel_step_weight' n (c_add z h)) (abel_step_weight' n z) =
      c_sub (c_sub (c_scale (- ln (INR (S n))) (c_exp_cyl (- fst (c_add z h) * ln (INR (S n))) (- snd (c_add z h) * ln (INR (S n)))))
                   (c_scale (- ln (INR (S n))) (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n))))))
            (c_sub (c_scale (- ln (INR (S (S n)))) (c_exp_cyl (- fst (c_add z h) * ln (INR (S (S n)))) (- snd (c_add z h) * ln (INR (S (S n))))))
                   (c_scale (- ln (INR (S (S n)))) (c_exp_cyl (- fst z * ln (INR (S (S n)))) (- snd z * ln (INR (S (S n)))))))).
    { unfold abel_step_weight', nat_cpow_neg.
      destruct (c_exp_cyl (- fst (c_add z h) * ln (INR (S n))) (- snd (c_add z h) * ln (INR (S n)))),
               (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n)))),
               (c_exp_cyl (- fst (c_add z h) * ln (INR (S (S n)))) (- snd (c_add z h) * ln (INR (S (S n))))),
               (c_exp_cyl (- fst z * ln (INR (S (S n)))) (- snd z * ln (INR (S (S n)))));
        unfold c_sub, c_scale; cbn [fst snd]; f_equal; ring. }
    rewrite Heq4, c_abs_sub_rev; exact B4.
Qed.

Lemma L_val_deriv_cauchy_all : forall q psi s,
  0 < fst s ->
  Cauchy_crit (Rsum_nat (fun n => fst (c_mul (abel_char_coeff q psi n) (abel_step_weight n s)))) /\
  Cauchy_crit (Rsum_nat (fun n => snd (c_mul (abel_char_coeff q psi n) (abel_step_weight n s)))) /\
  Cauchy_crit (Rsum_nat (fun n => fst (c_mul (abel_char_coeff q psi n) (abel_step_weight' n s)))) /\
  Cauchy_crit (Rsum_nat (fun n => snd (c_mul (abel_char_coeff q psi n) (abel_step_weight' n s)))).
Proof.
  intros q psi [sg t] Hsg; cbn [fst] in Hsg.
  destruct (abel_step_weight_box_bound (sg / 2) sg t t ltac:(lra) ltac:(lra) ltac:(lra))
    as [K [HK Hbox]].
  destruct (ln_pow2_pseries_converges (sg / 2) ltac:(lra)) as [_ [_ Hlog]].
  destruct (Hlog 1 Rlt_0_1) as [Cm [HCm Hlog_bd]].
  set (Mq := IZR (Z.max 1 q)).
  assert (HMq : 0 <= Mq) by (unfold Mq; apply IZR_le; lia).
  assert (Hs_in : in_box (sg / 2) sg t t (sg, t)) by (unfold in_box; cbn [fst snd]; lra).
  assert (Hterm_w : forall n,
    c_abs (c_mul (abel_char_coeff q psi n) (abel_step_weight n (sg, t))) <= Mq * K * Cm * radial_decay (1 + sg / 2 / 2) n).
  { intro n. rewrite c_abs_mul.
    pose proof (clamp_C_abs_le Mq (char_sum (phase_char_cyl q psi) (S n)) HMq) as Hc.
    pose proof (proj1 (Hbox n (sg, t) c_zero Hs_in ltac:(unfold c_add, c_zero, in_box; cbn [fst snd]; lra))) as Hw.
    pose proof (Hlog_bd n) as Hlb.
    assert (H1 : c_abs (abel_char_coeff q psi n) * c_abs (abel_step_weight n (sg, t)) <=
                 Mq * (K * ((ln (INR (S (S n))) * ln (INR (S (S n))) + 1) * exp (- (sg / 2 + 1) * ln (INR (S n))))))
      by (apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact Hc | exact Hw]).
    eapply Rle_trans; [exact H1 |].
    replace (Mq * (K * ((ln (INR (S (S n))) * ln (INR (S (S n))) + 1) * exp (- (sg / 2 + 1) * ln (INR (S n))))))
      with ((Mq * K) * ((ln (INR (S (S n))) * ln (INR (S (S n))) + 1) * exp (- (sg / 2 + 1) * ln (INR (S n))))) by ring.
    replace (Mq * K * Cm * radial_decay (1 + sg / 2 / 2) n)
      with ((Mq * K) * (Cm * radial_decay (1 + sg / 2 / 2) n)) by ring.
    apply Rmult_le_compat_l; [apply Rmult_le_pos; assumption | exact Hlb]. }
  assert (Hterm_w' : forall n,
    c_abs (c_mul (abel_char_coeff q psi n) (abel_step_weight' n (sg, t))) <= Mq * K * Cm * radial_decay (1 + sg / 2 / 2) n).
  { intro n. rewrite c_abs_mul.
    pose proof (clamp_C_abs_le Mq (char_sum (phase_char_cyl q psi) (S n)) HMq) as Hc.
    pose proof (proj1 (proj2 (Hbox n (sg, t) c_zero Hs_in ltac:(unfold c_add, c_zero, in_box; cbn [fst snd]; lra)))) as Hw.
    pose proof (Hlog_bd n) as Hlb.
    assert (H1 : c_abs (abel_char_coeff q psi n) * c_abs (abel_step_weight' n (sg, t)) <=
                 Mq * (K * ((ln (INR (S (S n))) * ln (INR (S (S n))) + 1) * exp (- (sg / 2 + 1) * ln (INR (S n))))))
      by (apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact Hc | exact Hw]).
    eapply Rle_trans; [exact H1 |].
    replace (Mq * (K * ((ln (INR (S (S n))) * ln (INR (S (S n))) + 1) * exp (- (sg / 2 + 1) * ln (INR (S n))))))
      with ((Mq * K) * ((ln (INR (S (S n))) * ln (INR (S (S n))) + 1) * exp (- (sg / 2 + 1) * ln (INR (S n))))) by ring.
    replace (Mq * K * Cm * radial_decay (1 + sg / 2 / 2) n)
      with ((Mq * K) * (Cm * radial_decay (1 + sg / 2 / 2) n)) by ring.
    apply Rmult_le_compat_l; [apply Rmult_le_pos; assumption | exact Hlb]. }
  assert (HC_nn : 0 <= Mq * K * Cm) by (repeat apply Rmult_le_pos; assumption).
  repeat split.
  - destruct (Rsum_nat_converges_of_pseries_dom _ (Mq * K * Cm) (1 + sg / 2 / 2) HC_nn ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (c_abs_components _)) (Hterm_w n))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (Mq * K * Cm) (1 + sg / 2 / 2) HC_nn ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (Hterm_w n))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (Mq * K * Cm) (1 + sg / 2 / 2) HC_nn ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (c_abs_components _)) (Hterm_w' n))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (Mq * K * Cm) (1 + sg / 2 / 2) HC_nn ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (Hterm_w' n))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
Qed.

Lemma L_val_re_cauchy : forall q psi s,
  0 < fst s ->
  Cauchy_crit (Rsum_nat (fun n => fst (c_mul (abel_char_coeff q psi n) (abel_step_weight n s)))).
Proof. intros q psi s Hs; exact (proj1 (L_val_deriv_cauchy_all q psi s Hs)). Qed.

Lemma L_val_im_cauchy : forall q psi s,
  0 < fst s ->
  Cauchy_crit (Rsum_nat (fun n => snd (c_mul (abel_char_coeff q psi n) (abel_step_weight n s)))).
Proof. intros q psi s Hs; exact (proj1 (proj2 (L_val_deriv_cauchy_all q psi s Hs))). Qed.

Lemma L_deriv_val_re_cauchy : forall q psi s,
  0 < fst s ->
  Cauchy_crit (Rsum_nat (fun n => fst (c_mul (abel_char_coeff q psi n) (abel_step_weight' n s)))).
Proof. intros q psi s Hs; exact (proj1 (proj2 (proj2 (L_val_deriv_cauchy_all q psi s Hs)))). Qed.

Lemma L_deriv_val_im_cauchy : forall q psi s,
  0 < fst s ->
  Cauchy_crit (Rsum_nat (fun n => snd (c_mul (abel_char_coeff q psi n) (abel_step_weight' n s)))).
Proof. intros q psi s Hs; exact (proj2 (proj2 (proj2 (L_val_deriv_cauchy_all q psi s Hs)))). Qed.

Definition L_val (q : Z) (psi : Z -> R) (s : C) : C :=
  match Rlt_le_dec 0 (fst s) with
  | left Hpos =>
      (proj1_sig (R_complete _ (L_val_re_cauchy q psi s Hpos)),
       proj1_sig (R_complete _ (L_val_im_cauchy q psi s Hpos)))
  | right _ => c_zero
  end.

Definition L_deriv_val (q : Z) (psi : Z -> R) (s : C) : C :=
  match Rlt_le_dec 0 (fst s) with
  | left Hpos =>
      (proj1_sig (R_complete _ (L_deriv_val_re_cauchy q psi s Hpos)),
       proj1_sig (R_complete _ (L_deriv_val_im_cauchy q psi s Hpos)))
  | right _ => c_zero
  end.

Lemma abel_char_coeff_eq_char_sum : forall q psi n,
  (1 < q)%Z -> is_nonprincipal_phase_char q psi ->
  abel_char_coeff q psi n = char_sum (phase_char_cyl q psi) (S n).
Proof.
  intros q psi n Hq Hnp.
  pose proof (phase_char_cyl_is_dirichlet q psi (proj1 Hnp)) as Hchi.
  pose proof (phase_char_cyl_period_sum_zero q psi Hq Hnp) as Hper0.
  pose proof (char_sum_bounded (Z.to_nat q) (phase_char_cyl q psi) Hchi Hper0 (S n)) as Hbd.
  assert (HM : INR (Z.to_nat q) = IZR (Z.max 1 q)).
  { rewrite INR_IZR_INZ, Z2Nat.id by lia. f_equal; lia. }
  rewrite HM in Hbd. unfold abel_char_coeff, clamp_C.
  destruct (Rle_dec (c_abs (char_sum (phase_char_cyl q psi) (S n))) (IZR (Z.max 1 q)));
    [reflexivity | exfalso; lra].
Qed.

Theorem L_val_spec : forall q psi s,
  (1 < q)%Z -> is_nonprincipal_phase_char q psi -> 0 < fst s ->
  c_lim (dirichlet_L_partial (phase_char_cyl q psi) s) (L_val q psi s).
Proof.
  intros q psi s Hq Hnp Hpos.
  pose proof (phase_char_cyl_is_dirichlet q psi (proj1 Hnp)) as Hchi.
  pose proof (phase_char_cyl_period_sum_zero q psi Hq Hnp) as Hper0.
  unfold L_val. destruct (Rlt_le_dec 0 (fst s)) as [Hpos' | Hle]; [| exfalso; lra].
  destruct (R_complete _ (L_val_re_cauchy q psi s Hpos')) as [Lr HLr];
    destruct (R_complete _ (L_val_im_cauchy q psi s Hpos')) as [Li HLi];
    cbn [proj1_sig fst snd].
  assert (Hbd_cv : Un_cv (fun N => c_abs (c_mul (char_sum (phase_char_cyl q psi) (S N)) (nat_cpow_neg (S N) s))) 0).
  { intros eps Heps.
    assert (HM_pos : 0 < INR (Z.to_nat q) + 1) by (pose proof (pos_INR (Z.to_nat q)); lra).
    destruct (exp_neg_sg_cv_0 (fst s) Hpos (eps / (INR (Z.to_nat q) + 1))
                (Rdiv_lt_0_compat eps _ Heps HM_pos)) as [N HN].
    exists N; intros n Hn; specialize (HN n Hn); unfold R_dist in *.
    rewrite Rminus_0_r, Rabs_pos_eq by apply c_abs_nonneg'.
    rewrite Rminus_0_r, Rabs_pos_eq in HN by (left; apply exp_pos).
    rewrite c_abs_mul, nat_cpow_neg_abs.
    pose proof (char_sum_bounded (Z.to_nat q) (phase_char_cyl q psi) Hchi Hper0 (S n)) as Hcb.
    pose proof (exp_pos (- fst s * ln (INR (S n)))).
    apply Rle_lt_trans with ((INR (Z.to_nat q) + 1) * exp (- fst s * ln (INR (S n)))); [nra |].
    apply (Rmult_lt_reg_l (/ (INR (Z.to_nat q) + 1))); [apply Rinv_0_lt_compat; exact HM_pos |].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
    replace (/ (INR (Z.to_nat q) + 1) * eps) with (eps / (INR (Z.to_nat q) + 1)) by (field; lra).
    exact HN. }
  split; intros eps Heps.
  - destruct (HLr (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hbd_cv (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (S (Nat.max N1 N2)); intros n Hn; destruct n as [| n']; [lia |].
    rewrite abel_summation_dirichlet; unfold c_add, c_sum_from1; cbn [fst].
    rewrite (proj1 (c_sum_components _ n')).
    rewrite (Rsum_nat_ext_all (fun k => fst (c_mul (char_sum (phase_char_cyl q psi) (S k)) (c_sub (nat_cpow_neg (S k) s) (nat_cpow_neg (S (S k)) s))))
                            (fun k => fst (c_mul (abel_char_coeff q psi k) (abel_step_weight k s))))
      by (intros k; rewrite (abel_char_coeff_eq_char_sum q psi k Hq Hnp); reflexivity).
    specialize (HN1 n' ltac:(lia)); specialize (HN2 n' ltac:(lia)); unfold R_dist in *.
    rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg'.
    replace (fst (c_mul (char_sum (phase_char_cyl q psi) (S n')) (nat_cpow_neg (S n') s)) +
             Rsum_nat (fun k => fst (c_mul (abel_char_coeff q psi k) (abel_step_weight k s))) n' - Lr)
      with (fst (c_mul (char_sum (phase_char_cyl q psi) (S n')) (nat_cpow_neg (S n') s)) +
            (Rsum_nat (fun k => fst (c_mul (abel_char_coeff q psi k) (abel_step_weight k s))) n' - Lr)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |].
    pose proof (proj1 (c_abs_components (c_mul (char_sum (phase_char_cyl q psi) (S n')) (nat_cpow_neg (S n') s)))); lra.
  - destruct (HLi (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hbd_cv (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (S (Nat.max N1 N2)); intros n Hn; destruct n as [| n']; [lia |].
    rewrite abel_summation_dirichlet; unfold c_add, c_sum_from1; cbn [snd].
    rewrite (proj2 (c_sum_components _ n')).
    rewrite (Rsum_nat_ext_all (fun k => snd (c_mul (char_sum (phase_char_cyl q psi) (S k)) (c_sub (nat_cpow_neg (S k) s) (nat_cpow_neg (S (S k)) s))))
                            (fun k => snd (c_mul (abel_char_coeff q psi k) (abel_step_weight k s))))
      by (intros k; rewrite (abel_char_coeff_eq_char_sum q psi k Hq Hnp); reflexivity).
    specialize (HN1 n' ltac:(lia)); specialize (HN2 n' ltac:(lia)); unfold R_dist in *.
    rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg'.
    replace (snd (c_mul (char_sum (phase_char_cyl q psi) (S n')) (nat_cpow_neg (S n') s)) +
             Rsum_nat (fun k => snd (c_mul (abel_char_coeff q psi k) (abel_step_weight k s))) n' - Li)
      with (snd (c_mul (char_sum (phase_char_cyl q psi) (S n')) (nat_cpow_neg (S n') s)) +
            (Rsum_nat (fun k => snd (c_mul (abel_char_coeff q psi k) (abel_step_weight k s))) n' - Li)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |].
    pose proof (proj1 (proj2 (c_abs_components (c_mul (char_sum (phase_char_cyl q psi) (S n')) (nat_cpow_neg (S n') s))))); lra.
Qed.

Lemma abel_summation_dirichlet_deriv : forall chi s n,
  dirichlet_L_deriv_partial chi s (S n) =
  c_add (c_mul (char_sum chi (S n)) (c_scale (- ln (INR (S n))) (nat_cpow_neg (S n) s)))
        (c_sum (fun k => c_mul (char_sum chi (S k)) (abel_step_weight' k s)) n).
Proof.
  intros chi s. induction n as [| k IH].
  - unfold dirichlet_L_deriv_partial, dirichlet_partial, char_sum, c_sum_from1; cbn [c_sum].
    destruct (cyl_decode (chi 1%nat)), (nat_cpow_neg 1 s);
      unfold c_add, c_zero, c_mul, c_scale; cbn [fst snd]; f_equal; ring.
  - change (dirichlet_L_deriv_partial chi s (S (S k)))
      with (c_add (dirichlet_L_deriv_partial chi s (S k))
                  (c_mul (c_scale (- ln (INR (S (S k)))) (cyl_decode (chi (S (S k)))))
                         (nat_cpow_neg (S (S k)) s))).
    rewrite IH. cbn [c_sum].
    assert (Hcs : char_sum chi (S (S k)) = c_add (char_sum chi (S k)) (cyl_decode (chi (S (S k)))))
      by (unfold char_sum, c_sum_from1; reflexivity).
    rewrite Hcs. unfold abel_step_weight'.
    destruct (char_sum chi (S k)), (cyl_decode (chi (S (S k)))),
             (nat_cpow_neg (S k) s), (nat_cpow_neg (S (S k)) s),
             (c_sum (fun k0 => c_mul (char_sum chi (S k0)) (abel_step_weight' k0 s)) k);
      unfold c_add, c_sub, c_mul, c_scale; cbn [fst snd]; f_equal; ring.
Qed.

Theorem L_deriv_val_spec : forall q psi s,
  (1 < q)%Z -> is_nonprincipal_phase_char q psi -> 1 < fst s ->
  c_lim (dirichlet_L_deriv_partial (phase_char_cyl q psi) s) (L_deriv_val q psi s).
Proof.
  intros q psi s Hq Hnp Hsg.
  pose proof (phase_char_cyl_is_dirichlet q psi (proj1 Hnp)) as Hchi.
  pose proof (phase_char_cyl_period_sum_zero q psi Hq Hnp) as Hper0.
  assert (Hpos : 0 < fst s) by lra.
  unfold L_deriv_val. destruct (Rlt_le_dec 0 (fst s)) as [Hpos' | Hle]; [| exfalso; lra].
  destruct (R_complete _ (L_deriv_val_re_cauchy q psi s Hpos')) as [Dr HDr];
    destruct (R_complete _ (L_deriv_val_im_cauchy q psi s Hpos')) as [Di HDi];
    cbn [proj1_sig fst snd].
  set (eps_sh := (fst s - 1) / 2).
  assert (Heps_sh : 0 < eps_sh) by (unfold eps_sh; lra).
  assert (Hsh_gt : 0 < fst s - eps_sh) by (unfold eps_sh; lra).
  assert (Hbd_cv : Un_cv (fun N => c_abs (c_mul (char_sum (phase_char_cyl q psi) (S N))
                                                (c_scale (- ln (INR (S N))) (nat_cpow_neg (S N) s)))) 0).
  { intros eps Heps.
    assert (HM_pos : 0 < (INR (Z.to_nat q) + 1) / eps_sh)
      by (apply Rdiv_lt_0_compat; [pose proof (pos_INR (Z.to_nat q)); lra | exact Heps_sh]).
    destruct (exp_neg_sg_cv_0 (fst s - eps_sh) Hsh_gt (eps / ((INR (Z.to_nat q) + 1) / eps_sh))
                (Rdiv_lt_0_compat eps _ Heps HM_pos)) as [N HN].
    exists N; intros n Hn; specialize (HN n Hn); unfold R_dist in *.
    rewrite Rminus_0_r, Rabs_pos_eq by apply c_abs_nonneg'.
    rewrite Rminus_0_r, Rabs_pos_eq in HN by (left; apply exp_pos).
    rewrite c_abs_mul, c_abs_scale, nat_cpow_neg_abs.
    assert (Hn1 : 1 <= INR (S n)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    destruct (ln_le_exp_div_p85n eps_sh (INR (S n)) Heps_sh Hn1) as [Hln0 Hln_le].
    rewrite Rabs_Ropp, Rabs_pos_eq by exact Hln0.
    pose proof (char_sum_bounded (Z.to_nat q) (phase_char_cyl q psi) Hchi Hper0 (S n)) as Hcb.
    assert (Hterm_bd : c_abs (char_sum (phase_char_cyl q psi) (S n)) * (ln (INR (S n)) * exp (- fst s * ln (INR (S n)))) <=
                       ((INR (Z.to_nat q) + 1) / eps_sh) * exp (- (fst s - eps_sh) * ln (INR (S n)))).
    { assert (Hln_exp : ln (INR (S n)) * exp (- fst s * ln (INR (S n))) <=
                        (/ eps_sh) * exp (- (fst s - eps_sh) * ln (INR (S n)))).
      { assert (H1 : ln (INR (S n)) * exp (- fst s * ln (INR (S n))) <=
                     (exp (eps_sh * ln (INR (S n))) / eps_sh) * exp (- fst s * ln (INR (S n))))
          by (apply Rmult_le_compat_r; [left; apply exp_pos | exact Hln_le]).
        eapply Rle_trans; [exact H1 |].
        unfold Rdiv; rewrite Rmult_assoc, Rmult_comm with (r1 := / eps_sh), <- Rmult_assoc, <- exp_plus.
        replace (eps_sh * ln (INR (S n)) + - fst s * ln (INR (S n)))
          with (- (fst s - eps_sh) * ln (INR (S n))) by ring; lra. }
      pose proof (exp_pos (- (fst s - eps_sh) * ln (INR (S n)))).
      apply Rle_trans with ((INR (Z.to_nat q) + 1) * ((/ eps_sh) * exp (- (fst s - eps_sh) * ln (INR (S n)))));
        [apply Rmult_le_compat; [apply c_abs_nonneg' | apply Rmult_le_pos; [exact Hln0 | left; apply exp_pos] | lra | exact Hln_exp]
        | unfold Rdiv; right; ring]. }
    eapply Rle_lt_trans; [exact Hterm_bd |].
    apply (Rmult_lt_reg_l (/ ((INR (Z.to_nat q) + 1) / eps_sh))); [apply Rinv_0_lt_compat; exact HM_pos |].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
    replace (/ ((INR (Z.to_nat q) + 1) / eps_sh) * eps) with (eps / ((INR (Z.to_nat q) + 1) / eps_sh)) by (unfold Rdiv; ring).
    exact HN. }
  split; intros eps Heps.
  - destruct (HDr (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hbd_cv (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (S (Nat.max N1 N2)); intros n Hn; destruct n as [| n']; [lia |].
    rewrite abel_summation_dirichlet_deriv; unfold c_add, c_sum_from1; cbn [fst].
    rewrite (proj1 (c_sum_components _ n')).
    rewrite (Rsum_nat_ext_all (fun k => fst (c_mul (char_sum (phase_char_cyl q psi) (S k)) (abel_step_weight' k s)))
                            (fun k => fst (c_mul (abel_char_coeff q psi k) (abel_step_weight' k s))))
      by (intros k; rewrite (abel_char_coeff_eq_char_sum q psi k Hq Hnp); reflexivity).
    specialize (HN1 n' ltac:(lia)); specialize (HN2 n' ltac:(lia)); unfold R_dist in *.
    rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg'.
    replace (fst (c_mul (char_sum (phase_char_cyl q psi) (S n')) (c_scale (- ln (INR (S n'))) (nat_cpow_neg (S n') s))) +
             Rsum_nat (fun k => fst (c_mul (abel_char_coeff q psi k) (abel_step_weight' k s))) n' - Dr)
      with (fst (c_mul (char_sum (phase_char_cyl q psi) (S n')) (c_scale (- ln (INR (S n'))) (nat_cpow_neg (S n') s))) +
            (Rsum_nat (fun k => fst (c_mul (abel_char_coeff q psi k) (abel_step_weight' k s))) n' - Dr)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |].
    pose proof (proj1 (c_abs_components (c_mul (char_sum (phase_char_cyl q psi) (S n'))
                                               (c_scale (- ln (INR (S n'))) (nat_cpow_neg (S n') s))))); lra.
  - destruct (HDi (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hbd_cv (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (S (Nat.max N1 N2)); intros n Hn; destruct n as [| n']; [lia |].
    rewrite abel_summation_dirichlet_deriv; unfold c_add, c_sum_from1; cbn [snd].
    rewrite (proj2 (c_sum_components _ n')).
    rewrite (Rsum_nat_ext_all (fun k => snd (c_mul (char_sum (phase_char_cyl q psi) (S k)) (abel_step_weight' k s)))
                            (fun k => snd (c_mul (abel_char_coeff q psi k) (abel_step_weight' k s))))
      by (intros k; rewrite (abel_char_coeff_eq_char_sum q psi k Hq Hnp); reflexivity).
    specialize (HN1 n' ltac:(lia)); specialize (HN2 n' ltac:(lia)); unfold R_dist in *.
    rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg'.
    replace (snd (c_mul (char_sum (phase_char_cyl q psi) (S n')) (c_scale (- ln (INR (S n'))) (nat_cpow_neg (S n') s))) +
             Rsum_nat (fun k => snd (c_mul (abel_char_coeff q psi k) (abel_step_weight' k s))) n' - Di)
      with (snd (c_mul (char_sum (phase_char_cyl q psi) (S n')) (c_scale (- ln (INR (S n'))) (nat_cpow_neg (S n') s))) +
            (Rsum_nat (fun k => snd (c_mul (abel_char_coeff q psi k) (abel_step_weight' k s))) n' - Di)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |].
    pose proof (proj1 (proj2 (c_abs_components (c_mul (char_sum (phase_char_cyl q psi) (S n'))
                                                      (c_scale (- ln (INR (S n'))) (nat_cpow_neg (S n') s)))))); lra.
Qed.

Theorem dirichlet_L_nonprinc_hol_re_pos : forall q psi,
  is_hol_halfplane 0 (L_val q psi) (L_deriv_val q psi).
Proof.
  intros q psi a b c d Ha Hab Hcd.
  destruct (abel_step_weight_box_bound a b c d Ha Hab Hcd) as [K [HK Hbox]].
  destruct (ln_pow2_pseries_converges a Ha) as [S_lim [HS_lim _]].
  set (Mq := IZR (Z.max 1 q)).
  assert (HMq : 0 <= Mq) by (unfold Mq; apply IZR_le; lia).
  set (fn := fun k z => c_mul (abel_char_coeff q psi k) (abel_step_weight k z)).
  set (fn' := fun k z => c_mul (abel_char_coeff q psi k) (abel_step_weight' k z)).
  set (w := fun k => (ln (INR (S (S k))) * ln (INR (S (S k))) + 1) * exp (- (a + 1) * ln (INR (S k)))).
  set (M := fun k => Mq * K * w k).
  apply (hol_box_series_limit fn fn' (L_val q psi) (L_deriv_val q psi) M (Mq * K * S_lim) a b c d).
  - intro k. unfold M, w. repeat apply Rmult_le_pos; try assumption.
    + pose proof (Rle_0_sqr (ln (INR (S (S k))))); unfold Rsqr in *; lra.
    + left; apply exp_pos.
  - assert (Hsc : forall N, Rsum_nat M N = (Mq * K) * Rsum_nat w N).
    { clear; induction N as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; unfold M; ring]. }
    intros eps Heps.
    destruct (Rle_lt_or_eq 0 (Mq * K) ltac:(apply Rmult_le_pos; assumption)) as [Hpos | Heq0].
    + destruct (HS_lim (eps / (Mq * K)) (Rdiv_lt_0_compat eps _ Heps Hpos)) as [N HN].
      exists N; intros n Hn; specialize (HN n Hn); unfold R_dist in *.
      rewrite Hsc; replace ((Mq * K) * Rsum_nat w n - Mq * K * S_lim) with ((Mq * K) * (Rsum_nat w n - S_lim)) by ring.
      rewrite Rabs_mult, (Rabs_pos_eq (Mq * K)) by lra.
      apply (Rmult_lt_reg_l (/ (Mq * K))); [apply Rinv_0_lt_compat; exact Hpos |].
      rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
      replace (/ (Mq * K) * eps) with (eps / (Mq * K)) by (unfold Rdiv; ring); exact HN.
    + exists O; intros n _. unfold R_dist. rewrite Hsc, <- Heq0.
      replace (0 * Rsum_nat w n - 0 * S_lim) with 0 by ring; rewrite Rabs_R0; exact Heps.
  - intros k z Hz.
    pose proof (clamp_C_abs_le Mq (char_sum (phase_char_cyl q psi) (S k)) HMq) as Hc.
    destruct (Hbox k z c_zero Hz ltac:(destruct z; unfold c_add, c_zero, in_box in *; cbn [fst snd] in *; lra)) as [B1 [B2 _]].
    unfold fn, fn', M, w; rewrite !c_abs_mul; split.
    + eapply Rle_trans; [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact Hc | exact B1] | right; ring].
    + eapply Rle_trans; [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact Hc | exact B2] | right; ring].
  - intros k z h Hz Hzh.
    pose proof (clamp_C_abs_le Mq (char_sum (phase_char_cyl q psi) (S k)) HMq) as Hc.
    destruct (Hbox k z h Hz Hzh) as [_ [_ [B3 B4]]].
    unfold fn, fn', M, w; split.
    + replace (c_sub (c_sub (c_mul (abel_char_coeff q psi k) (abel_step_weight k (c_add z h)))
                             (c_mul (abel_char_coeff q psi k) (abel_step_weight k z)))
                     (c_mul (c_mul (abel_char_coeff q psi k) (abel_step_weight' k z)) h))
        with (c_mul (abel_char_coeff q psi k)
                    (c_sub (c_sub (abel_step_weight k (c_add z h)) (abel_step_weight k z))
                           (c_mul (abel_step_weight' k z) h)))
        by (destruct (abel_char_coeff q psi k), (abel_step_weight k (c_add z h)), (abel_step_weight k z), (abel_step_weight' k z), h;
            unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      rewrite c_abs_mul.
      eapply Rle_trans; [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact Hc | exact B3] | right; ring].
    + replace (c_sub (c_mul (abel_char_coeff q psi k) (abel_step_weight' k (c_add z h)))
                     (c_mul (abel_char_coeff q psi k) (abel_step_weight' k z)))
        with (c_mul (abel_char_coeff q psi k)
                    (c_sub (abel_step_weight' k (c_add z h)) (abel_step_weight' k z)))
        by (destruct (abel_char_coeff q psi k), (abel_step_weight' k (c_add z h)), (abel_step_weight' k z);
            unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      rewrite c_abs_mul.
      eapply Rle_trans; [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact Hc | exact B4] | right; ring].
  - intros z [[Hza _] _]. assert (Hzpos : 0 < fst z) by lra.
    unfold L_val, L_deriv_val.
    destruct (Rlt_le_dec 0 (fst z)) as [Hp |]; [| exfalso; lra].
    destruct (R_complete _ (L_val_re_cauchy q psi z Hp)) as [Lr HLr],
             (R_complete _ (L_val_im_cauchy q psi z Hp)) as [Li HLi],
             (R_complete _ (L_deriv_val_re_cauchy q psi z Hp)) as [Dr HDr],
             (R_complete _ (L_deriv_val_im_cauchy q psi z Hp)) as [Di HDi];
      cbn [proj1_sig fst snd].
    split; split; intros eps Heps.
    + destruct (HLr eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj1 (c_sum_components _ n)); exact (HN n Hn).
    + destruct (HLi eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj2 (c_sum_components _ n)); exact (HN n Hn).
    + destruct (HDr eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj1 (c_sum_components _ n)); exact (HN n Hn).
    + destruct (HDi eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj2 (c_sum_components _ n)); exact (HN n Hn).
Qed.

(** ========================================================================= *)
(** 4. TAIL BOUND & RIGHT ENDPOINT NON-VANISHING ON Re(s) >= 3                *)
(** ========================================================================= *)

Lemma Rsum_nat_rebase_disc_ftc : forall (F : nat -> R) (N : nat),
  Rsum_nat (fun k => F (S k) - F k) N = F N - F 0%nat.
Proof.
  intros F [| n']; [cbn [Rsum_nat]; ring |].
  assert (Heq : forall g m, Rsum_nat g (S m) = rebase_disc_sum g m).
  { intros g m. induction m as [| m' IH]; [cbn [Rsum_nat rebase_disc_sum sum_f_R0]; ring |].
    change (Rsum_nat g (S (S m'))) with (Rsum_nat g (S m') + g (S m')).
    rewrite IH; unfold rebase_disc_sum; change (sum_f_R0 g (S m')) with (sum_f_R0 g m' + g (S m')); reflexivity. }
  rewrite (Heq (fun k => F (S k) - F k) n').
  exact (rebase_disc_ftc F n').
Qed.

Lemma re_ge_3_tail_bound : forall N,
  Rsum_nat (fun k => exp (- 3 * ln (INR (S (S k))))) N <= 1 / 2.
Proof.
  intro N.
  set (F := fun k : nat => - ((1 / 2) * / INR (S k))).
  assert (Hstep : forall k, exp (- 3 * ln (INR (S (S k)))) <= F (S k) - F k).
  { intro k. unfold F.
    set (y := INR (S k)). set (x := INR (S (S k))).
    assert (Hy : 1 <= y) by (unfold y; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hx_eq : x = y + 1) by (unfold x, y; rewrite S_INR; ring).
    assert (Hx : 2 <= x) by lra.
    assert (Hpow3 : exp (- 3 * ln x) = / (x * x * x)).
    { replace (- 3 * ln x) with (- (ln x + ln x + ln x)) by ring.
      rewrite exp_Ropp, !exp_plus, exp_ln by lra; reflexivity. }
    rewrite Hpow3.
    assert (Hdiff : - ((1 / 2) * / x) - - ((1 / 2) * / y) = / (2 * y * x))
      by (rewrite Hx_eq; field; lra).
    rewrite Hdiff.
    apply Rinv_le_contravar; [nra |].
    assert (H2yx : 2 * y <= x * x) by nra.
    apply Rmult_le_compat_r; lra. }
  apply Rle_trans with (Rsum_nat (fun k => F (S k) - F k) N).
  - induction N as [| k IH]; cbn [Rsum_nat]; [lra | pose proof (Hstep k); lra].
  - rewrite (Rsum_nat_rebase_disc_ftc F N). unfold F.
    replace (INR (S 0)) with 1 by reflexivity.
    assert (Hpos : 0 < / INR (S N)) by (apply Rinv_0_lt_compat, lt_0_INR; lia).
    lra.
Qed.

Theorem E_q_nonzero_re_ge_3 : forall q_n s,
  3 <= fst s -> E_q q_n s <> c_zero.
Proof.
  intros q_n s Hsg.
  assert (Hgen : forall ps,
    (forall p, In p ps -> (2 <= p)%nat) ->
    c_hol_prod (map (fun p => (euler_zero_factor p, euler_zero_factor' p)) ps) s <> c_zero).
  { intros ps Hge. induction ps as [| p tl IH]; cbn [map c_hol_prod].
    - unfold c_one, c_zero; intro H; inversion H; lra.
    - intro Hmul. apply (proj1 (c_mul_zero_iff _ _)) in Hmul.
      destruct Hmul as [Hf | Htl].
      + assert (Hp2 : 2 <= INR p) by (replace 2 with (INR 2) by reflexivity; apply le_INR, Hge; left; reflexivity).
        assert (Habs1 : c_abs (nat_cpow_neg p s) = 1).
        { assert (Heq : nat_cpow_neg p s = c_one).
          { unfold euler_zero_factor in Hf.
            destruct (nat_cpow_neg p s); unfold c_sub, c_one, c_zero in *; cbn [fst snd] in *; inversion Hf; f_equal; lra. }
          rewrite Heq; apply c_abs_one. }
        rewrite nat_cpow_neg_abs in Habs1.
        assert (Hle : exp (- fst s * ln (INR p)) <= 1 / 8).
        { assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
          assert (Hlnp : ln 2 <= ln (INR p)) by (destruct Hp2 as [H | ->]; [left; apply ln_increasing; lra | lra]).
          assert (Hexp : - fst s * ln (INR p) <= - 3 * ln 2) by nra.
          assert (Hpow8 : exp (- 3 * ln 2) = 1 / 8).
          { replace (- 3 * ln 2) with (- (ln 2 + ln 2 + ln 2)) by ring.
            rewrite exp_Ropp, !exp_plus, exp_ln by lra; field. }
          rewrite <- Hpow8. destruct Hexp as [H | ->]; [left; apply exp_increasing; exact H | lra]. }
        lra.
      + apply IH; [intros r Hr; apply Hge; right; exact Hr | exact Htl]. }
  apply Hgen. intros p Hp. unfold prime_divisors_of in Hp; apply filter_In in Hp; destruct Hp as [Hp _].
  apply In_primes_up_to in Hp; destruct Hp as [Hpr _].
  apply is_prime_natb_iff_Zprime in Hpr; pose proof (Z.prime_ge_2 _ Hpr); lia.
Qed.

Theorem L_val_nonzero_re_ge_3 : forall q psi s,
  (1 < q)%Z -> is_nonprincipal_phase_char q psi ->
  3 <= fst s -> L_val q psi s <> c_zero.
Proof.
  intros q psi s Hq Hnp Hsg HL0.
  pose proof (L_val_spec q psi s Hq Hnp ltac:(lra)) as Hlim.
  rewrite HL0 in Hlim.
  assert (Hchi1 : cyl_decode (phase_char_cyl q psi 1%nat) = c_one).
  { rewrite <- c_exp_cyl_0_0.
    change (c_exp_cyl 0 0) with (cyl_decode (cyl_finite 0 0)).
    apply (proj1 (cyl_equiv_iff_decode_eq _ _)).
    exact (dchi_one _ _ (phase_char_cyl_is_dirichlet q psi (proj1 Hnp))). }
  assert (Hpow1 : nat_cpow_neg 1%nat s = c_one)
    by (unfold nat_cpow_neg; replace (INR 1) with 1 by reflexivity; rewrite ln_1, !Rmult_0_r; exact c_exp_cyl_0_0).
  assert (Hfront : forall (f : nat -> C) m,
    c_sum f (S m) = c_add (f O) (c_sum (fun j => f (S j)) m)).
  { clear; intros f m; induction m as [| m' IH].
    - cbn [c_sum]. destruct (f O); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
    - change (c_sum f (S (S m'))) with (c_add (c_sum f (S m')) (f (S m'))).
      change (c_sum (fun j => f (S j)) (S m')) with (c_add (c_sum (fun j => f (S j)) m') (f (S m'))).
      rewrite IH. destruct (f O), (c_sum (fun j => f (S j)) m'), (f (S m'));
        unfold c_add; cbn [fst snd]; f_equal; ring. }
  assert (Hpart_bd : forall N, (1 <= N)%nat ->
    1 / 2 <= c_abs (dirichlet_L_partial (phase_char_cyl q psi) s N)).
  { intros [| k] Hk; [lia |].
    unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
    rewrite Hfront, Hchi1, Hpow1, c_mul_1_l.
    set (tail := c_sum (fun j => c_mul (cyl_decode (phase_char_cyl q psi (S (S j)))) (nat_cpow_neg (S (S j)) s)) k).
    assert (Htail : c_abs tail <= 1 / 2).
    { unfold tail. eapply Rle_trans; [apply c_sum_triangle |].
      eapply Rle_trans; [| apply (re_ge_3_tail_bound k)].
      clear - Hnp Hsg. induction k as [| k' IH]; cbn [Rsum_nat]; [lra |].
      rewrite c_abs_mul, nat_cpow_neg_abs.
      pose proof (cyl_unit_or_zero_abs_le_1 _ (dchi_unit _ _ (phase_char_cyl_is_dirichlet q psi (proj1 Hnp)) (S (S k')))) as Hcu.
      assert (Hln0 : 0 <= ln (INR (S (S k'))))
        by (rewrite <- ln_1; left; apply ln_increasing; [lra | replace 1 with (INR 1) by reflexivity; apply lt_INR; lia]).
      assert (Hexp_le : exp (- fst s * ln (INR (S (S k')))) <= exp (- 3 * ln (INR (S (S k'))))).
      { assert (H1 : - fst s * ln (INR (S (S k'))) <= - 3 * ln (INR (S (S k')))) by nra.
        destruct H1 as [H | ->]; [left; apply exp_increasing; exact H | lra]. }
      assert (Hprod : c_abs (cyl_decode (phase_char_cyl q psi (S (S k')))) * exp (- fst s * ln (INR (S (S k')))) <=
                      1 * exp (- 3 * ln (INR (S (S k')))))
        by (apply Rmult_le_compat; [apply c_abs_nonneg' | left; apply exp_pos | exact Hcu | exact Hexp_le]).
      lra. }
    assert (Htri : c_abs c_one <= c_abs (c_add c_one tail) + c_abs (c_sub c_zero tail)).
    { replace c_one with (c_add (c_add c_one tail) (c_sub c_zero tail)) at 1
        by (destruct tail; unfold c_add, c_sub, c_zero, c_one; cbn [fst snd]; f_equal; ring).
      apply c_abs_triang. }
    rewrite c_abs_one, c_abs_opp in Htri; lra. }
  destruct Hlim as [Hre Him].
  destruct (Hre (1 / 8) ltac:(lra)) as [N1 HN1]; destruct (Him (1 / 8) ltac:(lra)) as [N2 HN2].
  set (N := S (Nat.max N1 N2)).
  pose proof (HN1 N ltac:(unfold N; lia)) as D1; pose proof (HN2 N ltac:(unfold N; lia)) as D2.
  unfold R_dist, c_zero in D1, D2; cbn [fst snd] in D1, D2; rewrite !Rminus_0_r in D1, D2.
  pose proof (Rle_lt_trans _ _ (1 / 4) (c_abs_le_re_im (dirichlet_L_partial (phase_char_cyl q psi) s N))
                ltac:(lra)) as Hlt.
  pose proof (Hpart_bd N ltac:(unfold N; lia)); lra.
Qed.
