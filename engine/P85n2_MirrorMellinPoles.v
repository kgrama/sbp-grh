(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85n2_MirrorMellinPoles.v — Mirror-Sentinel Mellin Pole Benchmarks &
 *   Exact Pole Split on [1, oo) (Link 4a of Gap 4)
 *
 *  Decomposed Mellin-pole module of [P85n_PrimeRemainderAbel] (zero P87+
 *  imports, zero [vm_compute], zero [Admitted], zero custom [Axiom]).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra RiemannInt.
From SBP Require Import P85g1_RiemannCalculus P85g3_ImproperPosIntegral
                        P85n1_PrimeAbelCancel.

Open Scope R_scope.

(** ========================================================================= *)
(** 4. LINK 4a: MIRROR-SENTINEL MELLIN POLE BENCHMARKS & POLE SPLIT ON [1,oo) *)
(** ========================================================================= *)

(** Helper: for [0 < a], [exp (- a * ln B) < eps] for all sufficiently large [B]. *)
Lemma exp_neg_power_small : forall a eps,
  0 < a -> 0 < eps ->
  exists B0, 1 <= B0 /\ forall B, B0 <= B -> exp (- a * ln B) < eps.
Proof.
  intros a eps Ha Heps.
  set (B0 := Rmax 1 (exp (- ln eps / a) + 1)).
  exists B0. split; [unfold B0; apply Rmax_l |].
  intros B HB.
  assert (HB1 : 1 <= B) by (unfold B0 in HB; pose proof (Rmax_l 1 (exp (- ln eps / a) + 1)); lra).
  assert (HB2 : exp (- ln eps / a) < B) by (unfold B0 in HB; pose proof (Rmax_r 1 (exp (- ln eps / a) + 1)); lra).
  assert (Hln : - ln eps / a < ln B).
  { rewrite <- (ln_exp (- ln eps / a)). apply ln_increasing; [apply exp_pos | exact HB2]. }
  assert (Hmul : - a * ln B < ln eps).
  { assert (H1 : - ln eps < a * ln B).
    { pose proof (Rmult_lt_compat_l a (- ln eps / a) (ln B) Ha Hln) as Hm.
      replace (a * (- ln eps / a)) with (- ln eps) in Hm by (field; lra). exact Hm. }
    lra. }
  rewrite <- (exp_ln eps Heps). apply exp_increasing; exact Hmul.
Qed.

(** Sentinel pole at [sg = 0]: [int_1^oo t^(-sg-1) dt = 1 / sg] for [0 < sg]. *)
Theorem mellin_const_sentinel_pole : forall sg,
  0 < sg ->
  improper_int_1_inf (fun t => exp ((- sg - 1) * ln t)) (/ sg).
Proof.
  intros sg Hsg.
  assert (Hri : forall B, 1 <= B -> inhabited (Riemann_integrable (fun t => exp ((- sg - 1) * ln t)) 1 B)).
  { intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB |].
    intros t Ht.
    apply (continuity_pt_comp (fun y => (- sg - 1) * ln y) exp t).
    - apply continuity_pt_scal. apply continuity_pt_ln_pos; lra.
    - apply derivable_continuous_pt; exists (exp ((- sg - 1) * ln t)); apply derivable_pt_lim_exp. }
  split; [exact Hri |].
  intros eps Heps.
  destruct (exp_neg_power_small sg (eps * sg) Hsg ltac:(nra)) as [B0 [HB0 Hsmall]].
  exists B0; split; [exact HB0 |].
  intros B pr HB.
  pose proof (RiemannInt_power_eval (- sg) 1 B pr ltac:(lra) ltac:(lra) ltac:(lra)) as Hev.
  rewrite Hev, ln_1, Rmult_0_r, exp_0.
  replace ((exp (- sg * ln B) - 1) / - sg - / sg) with (- (exp (- sg * ln B) / sg)) by (field; lra).
  rewrite Rabs_Ropp, Rabs_pos_eq
    by (unfold Rdiv; apply Rmult_le_pos; [left; apply exp_pos | left; apply Rinv_0_lt_compat; exact Hsg]).
  pose proof (Hsmall B HB) as Hs.
  apply Rmult_lt_reg_r with (r := sg); [exact Hsg |].
  unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; exact Hs.
Qed.

(** Sentinel double pole at [sg = 0]: [int_1^oo (ln t) * t^(-sg-1) dt = 1 / sg^2]. *)
Theorem mellin_log_sentinel_double_pole : forall sg,
  0 < sg ->
  improper_int_1_inf (fun t => ln t * exp ((- sg - 1) * ln t)) (/ (sg * sg)).
Proof.
  intros sg Hsg.
  assert (Hcont : forall B t, 1 <= t <= B -> continuity_pt (fun y => ln y * exp ((- sg - 1) * ln y)) t).
  { intros B t Ht.
    apply continuity_pt_mult; [apply continuity_pt_ln_pos; lra |].
    apply (continuity_pt_comp (fun y => (- sg - 1) * ln y) exp t).
    - apply continuity_pt_scal; apply continuity_pt_ln_pos; lra.
    - apply derivable_continuous_pt; exists (exp ((- sg - 1) * ln t)); apply derivable_pt_lim_exp. }
  assert (Hri : forall B, 1 <= B -> inhabited (Riemann_integrable (fun t => ln t * exp ((- sg - 1) * ln t)) 1 B)).
  { intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB | apply Hcont]. }
  split; [exact Hri |].
  set (F := fun y => - (sg * ln y + 1) * exp (- sg * ln y) / (sg * sg)).
  assert (Hderiv : forall B t, 1 <= t <= B ->
    derivable_pt_lim F t (ln t * exp ((- sg - 1) * ln t))).
  { intros B t Ht. assert (Ht0 : 0 < t) by lra.
    assert (Hln : derivable_pt_lim ln t (/ t)) by (apply derivable_pt_lim_ln; exact Ht0).
    assert (Hlin : derivable_pt_lim (fun y => sg * ln y + 1) t (sg * / t)).
    { replace (sg * / t) with (sg * / t + 0) by ring.
      apply derivable_pt_lim_plus; [apply derivable_pt_lim_scal; exact Hln | apply derivable_pt_lim_const]. }
    assert (Hneg : derivable_pt_lim (fun y => - sg * ln y) t (- sg * / t))
      by (apply derivable_pt_lim_scal; exact Hln).
    assert (Hexp : derivable_pt_lim (fun y => exp (- sg * ln y)) t (exp (- sg * ln t) * (- sg * / t)))
      by (exact (derivable_pt_lim_comp (fun y => - sg * ln y) exp t (- sg * / t) (exp (- sg * ln t))
                   Hneg (derivable_pt_lim_exp _))).
    assert (Hprod : derivable_pt_lim (fun y => (sg * ln y + 1) * exp (- sg * ln y)) t
                      ((sg * / t) * exp (- sg * ln t) + (sg * ln t + 1) * (exp (- sg * ln t) * (- sg * / t))))
      by (exact (derivable_pt_lim_mult (fun y => sg * ln y + 1) (fun y => exp (- sg * ln y)) t
                   (sg * / t) (exp (- sg * ln t) * (- sg * / t)) Hlin Hexp)).
    assert (Hsc : derivable_pt_lim (fun y => (- / (sg * sg)) * ((sg * ln y + 1) * exp (- sg * ln y))) t
                    ((- / (sg * sg)) * ((sg * / t) * exp (- sg * ln t) +
                                        (sg * ln t + 1) * (exp (- sg * ln t) * (- sg * / t)))))
      by (apply derivable_pt_lim_scal; exact Hprod).
    assert (Hval : (- / (sg * sg)) * ((sg * / t) * exp (- sg * ln t) +
                                      (sg * ln t + 1) * (exp (- sg * ln t) * (- sg * / t))) =
                   ln t * exp ((- sg - 1) * ln t)).
    { replace ((- sg - 1) * ln t) with (- sg * ln t + - ln t) by ring.
      rewrite exp_plus, exp_Ropp, exp_ln by exact Ht0.
      field; repeat split; lra. }
    rewrite Hval in Hsc.
    intros e He. destruct (Hsc e He) as [d Hd]. exists d. intros h Hh Hhd.
    unfold F.
    replace ((- (sg * ln (t + h) + 1) * exp (- sg * ln (t + h)) / (sg * sg) -
              - (sg * ln t + 1) * exp (- sg * ln t) / (sg * sg)) / h)
      with (((- / (sg * sg)) * ((sg * ln (t + h) + 1) * exp (- sg * ln (t + h))) -
             (- / (sg * sg)) * ((sg * ln t + 1) * exp (- sg * ln t))) / h)
      by (field; repeat split; lra).
    apply Hd; assumption. }
  intros eps Heps.
  assert (Hsg2 : 0 < sg * sg) by nra.
  assert (Htarget : 0 < eps * (sg * sg) / 3) by nra.
  destruct (exp_neg_power_small (sg / 2) (eps * (sg * sg) / 3) ltac:(lra) Htarget) as [B0 [HB0 Hsmall]].
  exists B0; split; [exact HB0 |].
  intros B pr HB.
  assert (HB1 : 1 <= B) by lra.
  rewrite (RiemannInt_ftc _ F 1 B pr HB1 (Hcont B) (Hderiv B)).
  replace (F B - F 1 - / (sg * sg))
    with (- ((sg * ln B + 1) * exp (- sg * ln B) / (sg * sg)))
    by (unfold F; rewrite ln_1, !Rmult_0_r, Rplus_0_l, exp_0; field; lra).
  assert (HlnB : 0 <= ln B).
  { rewrite <- ln_1. destruct HB1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  rewrite Rabs_Ropp, Rabs_pos_eq
    by (unfold Rdiv; apply Rmult_le_pos; [apply Rmult_le_pos; [nra | left; apply exp_pos] | left; apply Rinv_0_lt_compat; nra]).
  destruct (ln_le_exp_div_p85n (sg / 2) B ltac:(lra) HB1) as [_ Hln_exp].
  assert (Hexp1 : 1 <= exp ((sg / 2) * ln B)).
  { rewrite <- exp_0. assert (H0 : 0 <= (sg / 2) * ln B) by nra.
    destruct H0 as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
  assert (Hnum : sg * ln B + 1 <= 3 * exp ((sg / 2) * ln B)).
  { assert (Hsgln : sg * ln B <= 2 * exp ((sg / 2) * ln B)).
    { pose proof (Rmult_le_compat_l sg (ln B) (exp (sg / 2 * ln B) / (sg / 2)) ltac:(lra) Hln_exp) as Hm.
      replace (sg * (exp (sg / 2 * ln B) / (sg / 2))) with (2 * exp (sg / 2 * ln B)) in Hm by (field; lra).
      exact Hm. }
    lra. }
  assert (Hprod : (sg * ln B + 1) * exp (- sg * ln B) <= 3 * exp (- (sg / 2) * ln B)).
  { eapply Rle_trans; [apply Rmult_le_compat_r; [left; apply exp_pos | exact Hnum] |].
    rewrite Rmult_assoc, <- exp_plus.
    replace (sg / 2 * ln B + - sg * ln B) with (- (sg / 2) * ln B) by field. lra. }
  pose proof (Hsmall B HB) as Hs.
  apply Rmult_lt_reg_r with (r := sg * sg); [nra |].
  unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by nra.
  lra.
Qed.

(** Decay-tail Mellin integral:
    [int_1^oo t^(eps - 1/2) * t^(-sg-1) dt = 1 / (sg + 1/2 - eps)] for [eps - 1/2 < sg]. *)
Theorem mellin_remainder_decay_pole : forall eps sg,
  eps - 1 / 2 < sg ->
  improper_int_1_inf
    (fun t => exp ((eps - 1 / 2) * ln t) * exp ((- sg - 1) * ln t))
    (/ (sg + 1 / 2 - eps)).
Proof.
  intros eps sg Hsg.
  assert (Hpos : 0 < sg + 1 / 2 - eps) by lra.
  pose proof (mellin_const_sentinel_pole (sg + 1 / 2 - eps) Hpos) as Hbase.
  apply (improper_int_1_inf_ext
           (fun t => exp ((- (sg + 1 / 2 - eps) - 1) * ln t))
           (fun t => exp ((eps - 1 / 2) * ln t) * exp ((- sg - 1) * ln t))
           (/ (sg + 1 / 2 - eps))).
  - intros t Ht. rewrite <- exp_plus. f_equal; field.
  - intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB |].
    intros t Ht.
    apply continuity_pt_mult.
    + apply (continuity_pt_comp (fun y => (eps - 1 / 2) * ln y) exp t).
      * apply continuity_pt_scal; apply continuity_pt_ln_pos; lra.
      * apply derivable_continuous_pt; exists (exp ((eps - 1 / 2) * ln t)); apply derivable_pt_lim_exp.
    + apply (continuity_pt_comp (fun y => (- sg - 1) * ln y) exp t).
      * apply continuity_pt_scal; apply continuity_pt_ln_pos; lra.
      * apply derivable_continuous_pt; exists (exp ((- sg - 1) * ln t)); apply derivable_pt_lim_exp.
  - exact Hbase.
Qed.

(** Mirror-offset shell pole at [sg = 1/2 + eps]:
    [int_1^oo t^(1/2 + eps) * t^(-sg-1) dt = 1 / (sg - (1/2 + eps))]. *)
Theorem mellin_mirror_shell_pole : forall eps sg,
  1 / 2 + eps < sg ->
  improper_int_1_inf
    (fun t => exp ((1 / 2 + eps) * ln t) * exp ((- sg - 1) * ln t))
    (/ (sg - (1 / 2 + eps))).
Proof.
  intros eps sg Hsg.
  assert (Hpos : 0 < sg - (1 / 2 + eps)) by lra.
  pose proof (mellin_const_sentinel_pole (sg - (1 / 2 + eps)) Hpos) as Hbase.
  apply (improper_int_1_inf_ext
           (fun t => exp ((- (sg - (1 / 2 + eps)) - 1) * ln t))
           (fun t => exp ((1 / 2 + eps) * ln t) * exp ((- sg - 1) * ln t))
           (/ (sg - (1 / 2 + eps)))).
  - intros t Ht. rewrite <- exp_plus. f_equal; field.
  - intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB |].
    intros t Ht.
    apply continuity_pt_mult.
    + apply (continuity_pt_comp (fun y => (1 / 2 + eps) * ln y) exp t).
      * apply continuity_pt_scal; apply continuity_pt_ln_pos; lra.
      * apply derivable_continuous_pt; exists (exp ((1 / 2 + eps) * ln t)); apply derivable_pt_lim_exp.
    + apply (continuity_pt_comp (fun y => (- sg - 1) * ln y) exp t).
      * apply continuity_pt_scal; apply continuity_pt_ln_pos; lra.
      * apply derivable_continuous_pt; exists (exp ((- sg - 1) * ln t)); apply derivable_pt_lim_exp.
  - exact Hbase.
Qed.

Lemma improper_int_1_inf_nonneg : forall f L,
  (forall t, 1 <= t -> 0 <= f t) ->
  improper_int_1_inf f L ->
  0 <= L.
Proof.
  intros f L Hf [Hri Hcv].
  destruct (Rle_lt_dec 0 L) as [Hle | Hlt]; [exact Hle | exfalso].
  destruct (Hcv (- L / 2) ltac:(lra)) as [B0 [HB0 HB]].
  destruct (Hri B0 HB0) as [pr].
  specialize (HB B0 pr (Rle_refl B0)).
  assert (Hpr_nn : 0 <= RiemannInt pr).
  { pose proof (RiemannInt_P19 (RiemannInt_P14 1 B0 0) pr HB0
                  (fun x Hx => ltac:(unfold fct_cte; apply Hf; lra))) as Hp19.
    rewrite RiemannInt_P15 in Hp19; lra. }
  destruct (Rabs_def2 _ _ HB); lra.
Qed.

(** Link 4a Mirror-Sentinel Mellin Pole Split:
    any function [P_sum] on [[1, oo)] whose remainder
    [P_sum t - ln t / phi_q - c_q] has non-negative tail
    [P_tail t := C0 * t^(eps - 1/2) - (P_sum t - ln t / phi_q - c_q) >= 0]
    with Mellin integral [I_tail] has explicit Mellin integral
      [I_sum = c_q / sg + / (phi_q * sg^2) + C0 / (sg + 1/2 - eps) - I_tail],
    hence [I_sum <= c_q / sg + / (phi_q * sg^2) + C0 / (sg + 1/2 - eps)]! *)
Theorem mellin_prime_remainder_pole_split :
  forall (P_sum : R -> R) phi_q c_q C0 eps sg I_tail,
  0 < sg -> eps - 1 / 2 < sg -> phi_q <> 0 ->
  let P_tail := fun t => C0 * exp ((eps - 1 / 2) * ln t) - (P_sum t - ln t / phi_q - c_q) in
  (forall t, 1 <= t -> 0 <= P_tail t) ->
  (forall B, 1 <= B -> inhabited (Riemann_integrable (fun t => P_sum t * exp ((- sg - 1) * ln t)) 1 B)) ->
  improper_int_1_inf (fun t => P_tail t * exp ((- sg - 1) * ln t)) I_tail ->
  let I_sum := c_q / sg + / (phi_q * sg * sg) + C0 / (sg + 1 / 2 - eps) - I_tail in
  improper_int_1_inf (fun t => P_sum t * exp ((- sg - 1) * ln t)) I_sum /\
  I_sum <= c_q / sg + / (phi_q * sg * sg) + C0 / (sg + 1 / 2 - eps).
Proof.
  intros P_sum phi_q c_q C0 eps sg I_tail Hsg Hmir Hphi P_tail Hnn Hri_sum Hint_tail I_sum.
  assert (H1 : improper_int_1_inf (fun t => c_q * exp ((- sg - 1) * ln t)) (c_q * / sg))
    by (apply improper_int_1_inf_scale, mellin_const_sentinel_pole; exact Hsg).
  assert (H2 : improper_int_1_inf (fun t => (/ phi_q) * (ln t * exp ((- sg - 1) * ln t))) (/ phi_q * / (sg * sg)))
    by (apply improper_int_1_inf_scale, mellin_log_sentinel_double_pole; exact Hsg).
  assert (H3 : improper_int_1_inf
                 (fun t => C0 * (exp ((eps - 1 / 2) * ln t) * exp ((- sg - 1) * ln t)))
                 (C0 * / (sg + 1 / 2 - eps)))
    by (apply improper_int_1_inf_scale, mellin_remainder_decay_pole; exact Hmir).
  assert (H4 : improper_int_1_inf
                 (fun t => (- 1) * (P_tail t * exp ((- sg - 1) * ln t)))
                 ((- 1) * I_tail))
    by (apply improper_int_1_inf_scale; exact Hint_tail).
  pose proof (improper_int_1_inf_add _ _ _ _
                (improper_int_1_inf_add _ _ _ _ (improper_int_1_inf_add _ _ _ _ H1 H2) H3) H4) as Hcomb.
  assert (Hval_eq :
    c_q * / sg + / phi_q * / (sg * sg) + C0 * / (sg + 1 / 2 - eps) + - 1 * I_tail = I_sum)
    by (unfold I_sum; field; repeat split; lra).
  rewrite Hval_eq in Hcomb.
  split.
  - eapply improper_int_1_inf_ext; [| exact Hri_sum | exact Hcomb].
    intros t Ht. unfold P_tail, Rdiv. ring.
  - assert (Htail_nn : 0 <= I_tail).
    { apply (improper_int_1_inf_nonneg (fun t => P_tail t * exp ((- sg - 1) * ln t)) I_tail);
        [intros t Ht; apply Rmult_le_pos; [apply Hnn; exact Ht | left; apply exp_pos] | exact Hint_tail]. }
    unfold I_sum; lra.
Qed.

