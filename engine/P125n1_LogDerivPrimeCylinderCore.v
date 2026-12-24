(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125n1_LogDerivPrimeCylinderCore.v — Strict Prime-Power Support of
 *   von Mangoldt [Lambda(n)], Prime-Cylinder Amplitude Bridge ([P87ar]),
 *   Uniform Analysis of [-L'/L(sigma+it, chi)] on [sigma > 1], and Exact
 *   Log-Derivative / Euler-Product Wiring ([P85f2], [P87w], [P87ap3a1]).
 *
 *  Part 1 of the log-derivative wavy-plane FFT suite ([P125n1]–[P125n3]).
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia Rseries SeqProp Ranalysis1.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        N14_DivisorConvLine
                        N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P85f_ComplexDirichlet
                        P87k_DirichletCylinderL
                        P87w_EulerLogDeriv
                        P87an1_ComplexPrimitiveCylCore
                        P87ap3a1_DirichletLogDerivCore
                        P87ar_PrimeCylinderSum
                        P125k_ComplexFftWavyPlane
                        P125l1_UnboundedDirichletCore
                        P125l4_UnboundedGaussFourierZeta.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. STRICT PRIME-POWER SUPPORT & PRIME CYLINDER AMPLITUDE LINK             *)
(** ========================================================================= *)

Lemma ln_INR_pow : forall p k : nat,
  (1 <= p)%nat ->
  ln (INR (Nat.pow p k)) = INR k * ln (INR p).
Proof.
  intros p k Hp; induction k as [| k' IH].
  - cbn [Nat.pow INR]; rewrite ln_1; ring.
  - cbn [Nat.pow]; rewrite mult_INR, ln_mult.
    + rewrite IH, S_INR; ring.
    + apply lt_0_INR; lia.
    + apply lt_0_INR; pose proof (Nat.pow_lower_bound p k' ltac:(lia)); lia.
Qed.

Lemma prime_pow_coprime_of_not_div : forall q k m : nat,
  Z.prime (Z.of_nat q) ->
  ~ Nat.divide q m ->
  Nat.gcd (Nat.pow q k) m = 1%nat.
Proof.
  intros q k m Hq Hnd; induction k as [| k' IH].
  - cbn [Nat.pow]; apply Nat.divide_1_r, Nat.gcd_divide_l.
  - cbn [Nat.pow].
    assert (Hq_cop : Nat.gcd q m = 1%nat).
    { set (g := Nat.gcd q m).
      assert (Hgq : Nat.divide g q) by (unfold g; apply Nat.gcd_divide_l).
      assert (Hgm : Nat.divide g m) by (unfold g; apply Nat.gcd_divide_r).
      assert (HgZ : (Z.of_nat g | Z.of_nat q)%Z)
        by (destruct Hgq as [c Hc]; exists (Z.of_nat c); lia).
      assert (Hg_pos : (1 <= g)%nat)
        by (destruct Hgq as [c Hc]; pose proof (Z.prime_ge_2 _ Hq); nia).
      destruct (Z.eq_dec (Z.of_nat g) 1%Z) as [H1 | Hne1]; [lia |].
      destruct Hq as [Hq2 Hndiv].
      assert (Hg_le : (Z.of_nat g <= Z.of_nat q)%Z)
        by (destruct Hgq as [c Hc]; destruct c; [nia | nia]).
      destruct (Z.eq_dec (Z.of_nat g) (Z.of_nat q)) as [Heq | Hlt].
      - exfalso; apply Hnd; replace q with g by lia; exact Hgm.
      - exfalso; exact (Hndiv (Z.of_nat g) ltac:(lia) HgZ). }
    assert (Hg_eq : forall a b c, Nat.gcd a c = 1%nat -> Nat.gcd b c = 1%nat -> Nat.gcd (a * b) c = 1%nat).
    { intros a b c Ha Hb.
      set (d := Nat.gcd (a * b) c).
      assert (Hd_ab : Nat.divide d (a * b)) by (unfold d; apply Nat.gcd_divide_l).
      assert (Hd_c : Nat.divide d c) by (unfold d; apply Nat.gcd_divide_r).
      assert (Hd_a_cop : Nat.gcd d a = 1%nat).
      { apply Nat.divide_1_r. rewrite <- Ha. apply Nat.gcd_greatest.
        - apply Nat.gcd_divide_r.
        - eapply Nat.divide_trans; [apply Nat.gcd_divide_l | exact Hd_c]. }
      assert (Hd_b : Nat.divide d b) by (apply Nat.gauss with a; [exact Hd_ab | exact Hd_a_cop]).
      apply Nat.divide_1_r; rewrite <- Hb; apply Nat.gcd_greatest; assumption. }
    exact (Hg_eq q (Nat.pow q k') m Hq_cop IH).
Qed.

Lemma von_mangoldt_zero_of_not_prime_pow : forall n : nat,
  (~ exists p k : nat, is_prime_nat p /\ (1 <= k)%nat /\ n = Nat.pow p k) ->
  von_mangoldt n = 0.
Proof.
  intros n Hnot.
  destruct n as [| [| n']].
  - exact von_mangoldt_0.
  - exact von_mangoldt_1.
  - set (n := S (S n')).
    assert (Hn2 : (2 <= n)%nat) by (unfold n; lia).
    destruct (spf_spec n Hn2) as [Hqr [Hq [Hqdiv _]]].
    destruct (strip_prime_power (spf n) n ltac:(lia) ltac:(lia)) as [k [m [Hm1 [Hnd Heq]]]].
    assert (Hk1 : (1 <= k)%nat).
    { destruct k as [| k']; [| lia].
      cbn [Nat.pow] in Heq; rewrite Nat.mul_1_l in Heq.
      exfalso; apply Hnd; rewrite <- Heq; exact Hqdiv. }
    destruct (Nat.eq_dec m 1) as [Hm_is_1 | Hne1].
    + exfalso; apply Hnot; exists (spf n), k; split; [exact Hq | split; [exact Hk1 |]].
      rewrite Hm_is_1, Nat.mul_1_r in Heq; exact Heq.
    + rewrite Heq.
      apply von_mangoldt_zero_of_coprime.
      * destruct k as [| k']; [lia | cbn [Nat.pow]; pose proof (Nat.pow_lower_bound (spf n) k' ltac:(lia)); nia].
      * lia.
      * exact (prime_pow_coprime_of_not_div (spf n) k m Hq Hnd).
Qed.

Theorem von_mangoldt_support_iff_prime_pow : forall n : nat,
  von_mangoldt n <> 0 <->
  exists p k : nat, is_prime_nat p /\ (1 <= k)%nat /\ n = Nat.pow p k.
Proof.
  intro n; split.
  - intro Hnz.
    destruct n as [| [| n']]; [exfalso; exact (Hnz von_mangoldt_0) | exfalso; exact (Hnz von_mangoldt_1) |].
    set (n := S (S n')).
    assert (Hn2 : (2 <= n)%nat) by (unfold n; lia).
    destruct (spf_spec n Hn2) as [Hqr [Hq [Hqdiv _]]].
    destruct (strip_prime_power (spf n) n ltac:(lia) ltac:(lia)) as [k [m [Hm1 [Hnd Heq]]]].
    assert (Hk1 : (1 <= k)%nat).
    { destruct k as [| k']; [| lia].
      cbn [Nat.pow] in Heq; rewrite Nat.mul_1_l in Heq.
      exfalso; apply Hnd; rewrite <- Heq; exact Hqdiv. }
    destruct (Nat.eq_dec m 1) as [Hm_is_1 | Hne1].
    + exists (spf n), k; split; [exact Hq | split; [exact Hk1 |]].
      rewrite Hm_is_1, Nat.mul_1_r in Heq; exact Heq.
    + exfalso; apply Hnz; fold n; rewrite Heq; apply von_mangoldt_zero_of_coprime.
      * destruct k as [| k']; [lia | cbn [Nat.pow]; pose proof (Nat.pow_lower_bound (spf n) k' ltac:(lia)); nia].
      * lia.
      * exact (prime_pow_coprime_of_not_div (spf n) k m Hq Hnd).
  - intros [p [k [Hp [Hk ->]]]].
    rewrite (von_mangoldt_prime_pow p k Hp Hk).
    pose proof (prime_nat_ge_2 p Hp).
    assert (1 < INR p) by (replace 1 with (INR 1) by reflexivity; apply lt_INR; lia).
    pose proof (ln_increasing 1 (INR p) ltac:(lra) H0); rewrite ln_1 in *; lra.
Qed.

Theorem prime_cylinder_vm_amplitude : forall (lnB : R) (p k : nat),
  lnB <> 0 ->
  is_prime_nat p ->
  (1 <= k)%nat ->
  von_mangoldt (Nat.pow p k) = bvcyl_inv_rho (pp_cyl lnB p) /\
  ln (INR (Nat.pow p k)) = bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k)) /\
  bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k)) = INR k * ln (INR p).
Proof.
  intros lnB p k HlnB Hp Hk.
  pose proof (proj2 (is_prime_b_iff_Zprime p) Hp) as Hpb.
  destruct (pp_cyl_von_mangoldt_prime_pow lnB p k HlnB Hpb Hk) as [Hvm Hsc].
  pose proof (von_mangoldt_prime_pow p k Hp Hk) as Hvp.
  pose proof (prime_nat_ge_2 p Hp) as Hp2.
  pose proof (ln_INR_pow p k ltac:(lia)) as Hln.
  split; [exact Hvm |].
  split.
  - rewrite Hsc, Hvp, <- Hln; reflexivity.
  - rewrite Hsc, Hvp; reflexivity.
Qed.

(** ========================================================================= *)
(** 2. UNIFORM ANALYSIS OF [-L'/L(sigma + i*t, chi)] ON Re(s) > 1             *)
(** ========================================================================= *)

Definition vm_eps (sg : R) : R := (sg - 1) / 2.
Definition vm_sg' (sg : R) : R := (sg + 1) / 2.

Lemma vm_eps_pos : forall sg, 1 < sg -> 0 < vm_eps sg.
Proof. intros sg H; unfold vm_eps; lra. Qed.

Lemma vm_sg'_gt_1 : forall sg, 1 < sg -> 1 < vm_sg' sg.
Proof. intros sg H; unfold vm_sg'; lra. Qed.

Lemma vm_term_abs_le : forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg) t k,
  c_abs (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t))) <=
  (/ vm_eps sg) * radial_decay (vm_sg' sg) k.
Proof.
  intros M chi Hchi sg Hsg t k.
  assert (Heps : 0 < vm_eps sg) by exact (vm_eps_pos sg Hsg).
  assert (Hn1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  destruct (P87w_EulerLogDeriv.ln_le_exp_div (vm_eps sg) (INR (S k)) Heps Hn1) as [_ Hln_le].
  pose proof (von_mangoldt_nonneg (S k)) as Hvm0.
  pose proof (von_mangoldt_le_ln (S k) ltac:(lia)) as Hvm_le.
  pose proof (cyl_unit_or_zero_abs_le_1 (chi (S k)) (dchi_unit M chi Hchi (S k))) as Hchi_le.
  rewrite c_abs_mul, c_abs_scale, Rabs_pos_eq by exact Hvm0.
  rewrite nat_cpow_neg_abs; cbn [fst].
  assert (Hstep1 : von_mangoldt (S k) * c_abs (cyl_decode (chi (S k))) * exp (- sg * ln (INR (S k))) <=
                   von_mangoldt (S k) * exp (- sg * ln (INR (S k)))).
  { apply Rmult_le_compat_r; [left; apply exp_pos |].
    replace (von_mangoldt (S k)) with (von_mangoldt (S k) * 1) at 2 by ring.
    apply Rmult_le_compat_l; assumption. }
  eapply Rle_trans; [exact Hstep1 |].
  assert (Hstep2 : von_mangoldt (S k) * exp (- sg * ln (INR (S k))) <=
                   (exp (vm_eps sg * ln (INR (S k))) / vm_eps sg) * exp (- sg * ln (INR (S k)))).
  { apply Rmult_le_compat_r; [left; apply exp_pos | lra]. }
  eapply Rle_trans; [exact Hstep2 |].
  unfold Rdiv, radial_decay.
  rewrite Rmult_assoc, Rmult_comm with (r1 := / vm_eps sg), <- Rmult_assoc, <- exp_plus.
  right; rewrite Rmult_comm; f_equal; f_equal; unfold vm_eps, vm_sg'; field.
Qed.

Lemma dirichlet_vm_converges_re_gt_1 : forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg) t,
  exists V : C, c_lim (dirichlet_vm_partial chi (sg, t)) V.
Proof.
  intros M chi Hchi sg Hsg t.
  assert (Heps : 0 < vm_eps sg) by exact (vm_eps_pos sg Hsg).
  assert (Hsh : 1 < fst (vm_sg' sg, t)) by (cbn [fst]; exact (vm_sg'_gt_1 sg Hsg)).
  set (a := fun n => c_scale (von_mangoldt n * exp (- vm_eps sg * ln (INR n))) (cyl_decode (chi n))).
  assert (Hbd : forall n, (1 <= n)%nat -> c_abs (a n) <= / vm_eps sg).
  { intros n Hn; unfold a.
    assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
    destruct (P87w_EulerLogDeriv.ln_le_exp_div (vm_eps sg) (INR n) Heps Hn1) as [_ Hln_le].
    pose proof (von_mangoldt_nonneg n) as Hvm0.
    pose proof (von_mangoldt_le_ln n Hn) as Hvm_le.
    pose proof (cyl_unit_or_zero_abs_le_1 (chi n) (dchi_unit M chi Hchi n)) as Hchi_le.
    rewrite c_abs_scale, Rabs_pos_eq by (apply Rmult_le_pos; [exact Hvm0 | left; apply exp_pos]).
    assert (H1 : von_mangoldt n * exp (- vm_eps sg * ln (INR n)) * c_abs (cyl_decode (chi n)) <=
                 (exp (vm_eps sg * ln (INR n)) / vm_eps sg) * exp (- vm_eps sg * ln (INR n)) * 1).
    { pose proof (exp_pos (- vm_eps sg * ln (INR n))).
      apply Rmult_le_compat; [apply Rmult_le_pos; lra | apply c_abs_nonneg |
                              apply Rmult_le_compat_r; lra | exact Hchi_le]. }
    eapply Rle_trans; [exact H1 |].
    unfold Rdiv; rewrite Rmult_1_r, Rmult_assoc, Rmult_comm with (r1 := / vm_eps sg), <- Rmult_assoc, <- exp_plus.
    replace (vm_eps sg * ln (INR n) + - vm_eps sg * ln (INR n)) with 0 by ring; rewrite exp_0; lra. }
  destruct (dirichlet_converges_re_gt_1 a (/ vm_eps sg) (vm_sg' sg, t)
              ltac:(left; apply Rinv_0_lt_compat; exact Heps) Hbd Hsh) as [V [HV _]].
  assert (Hsh_eq : forall N, dirichlet_vm_partial chi (sg, t) N = dirichlet_partial a (vm_sg' sg, t) N).
  { intro N; unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1.
    induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
    rewrite IH; f_equal; unfold a, nat_cpow_neg.
    destruct (cyl_decode (chi (S k))) as [cr ci].
    rewrite !c_exp_cyl_eval; unfold c_scale, c_mul; cbn [fst snd].
    replace (- sg * ln (INR (S k))) with (- vm_eps sg * ln (INR (S k)) + - vm_sg' sg * ln (INR (S k)))
      by (unfold vm_eps, vm_sg'; field).
    rewrite exp_plus; f_equal; ring. }
  exists V; destruct HV as [Hr Hi]; split; intros eps Heps0;
    [destruct (Hr eps Heps0) as [N HN]; exists N; intros n Hn; rewrite Hsh_eq; exact (HN n Hn) |
     destruct (Hi eps Heps0) as [N HN]; exists N; intros n Hn; rewrite Hsh_eq; exact (HN n Hn)].
Qed.

Definition dirichlet_vm_val (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (t : R) : C :=
  proj1_sig (c_lim_exists_to_sig _ (dirichlet_vm_converges_re_gt_1 M chi Hchi sg Hsg t)).

Lemma dirichlet_vm_val_spec : forall M chi Hchi sg Hsg t,
  c_lim (dirichlet_vm_partial chi (sg, t)) (dirichlet_vm_val M chi Hchi sg Hsg t).
Proof.
  intros M chi Hchi sg Hsg t.
  exact (proj2_sig (c_lim_exists_to_sig _ (dirichlet_vm_converges_re_gt_1 M chi Hchi sg Hsg t))).
Qed.

Lemma dirichlet_L_deriv_converges_re_gt_1 : forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg) t,
  exists D : C, c_lim (dirichlet_L_deriv_partial chi (sg, t)) D.
Proof.
  intros M chi Hchi sg Hsg t.
  assert (Heps : 0 < vm_eps sg) by exact (vm_eps_pos sg Hsg).
  assert (Hsh : 1 < fst (vm_sg' sg, t)) by (cbn [fst]; exact (vm_sg'_gt_1 sg Hsg)).
  set (a := fun n => c_scale (- ln (INR n) * exp (- vm_eps sg * ln (INR n))) (cyl_decode (chi n))).
  assert (Hbd : forall n, (1 <= n)%nat -> c_abs (a n) <= / vm_eps sg).
  { intros n Hn; unfold a.
    assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
    destruct (P87w_EulerLogDeriv.ln_le_exp_div (vm_eps sg) (INR n) Heps Hn1) as [Hln0 Hln_le].
    pose proof (cyl_unit_or_zero_abs_le_1 (chi n) (dchi_unit M chi Hchi n)) as Hchi_le.
    rewrite c_abs_scale, Rabs_mult, Rabs_Ropp, Rabs_pos_eq, Rabs_pos_eq
      by (lra || left; apply exp_pos).
    assert (H1 : ln (INR n) * exp (- vm_eps sg * ln (INR n)) * c_abs (cyl_decode (chi n)) <=
                 (exp (vm_eps sg * ln (INR n)) / vm_eps sg) * exp (- vm_eps sg * ln (INR n)) * 1).
    { pose proof (exp_pos (- vm_eps sg * ln (INR n))).
      apply Rmult_le_compat; [apply Rmult_le_pos; lra | apply c_abs_nonneg |
                              apply Rmult_le_compat_r; lra | exact Hchi_le]. }
    eapply Rle_trans; [exact H1 |].
    unfold Rdiv; rewrite Rmult_1_r, Rmult_assoc, Rmult_comm with (r1 := / vm_eps sg), <- Rmult_assoc, <- exp_plus.
    replace (vm_eps sg * ln (INR n) + - vm_eps sg * ln (INR n)) with 0 by ring; rewrite exp_0; lra. }
  destruct (dirichlet_converges_re_gt_1 a (/ vm_eps sg) (vm_sg' sg, t)
              ltac:(left; apply Rinv_0_lt_compat; exact Heps) Hbd Hsh) as [D [HD _]].
  assert (Hsh_eq : forall N, dirichlet_L_deriv_partial chi (sg, t) N = dirichlet_partial a (vm_sg' sg, t) N).
  { intro N; unfold dirichlet_L_deriv_partial, dirichlet_partial, c_sum_from1.
    induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
    rewrite IH; f_equal; unfold a, nat_cpow_neg.
    destruct (cyl_decode (chi (S k))) as [cr ci].
    rewrite !c_exp_cyl_eval; unfold c_scale, c_mul; cbn [fst snd].
    replace (- sg * ln (INR (S k))) with (- vm_eps sg * ln (INR (S k)) + - vm_sg' sg * ln (INR (S k)))
      by (unfold vm_eps, vm_sg'; field).
    rewrite exp_plus; f_equal; ring. }
  exists D; destruct HD as [Hr Hi]; split; intros eps Heps0;
    [destruct (Hr eps Heps0) as [N HN]; exists N; intros n Hn; rewrite Hsh_eq; exact (HN n Hn) |
     destruct (Hi eps Heps0) as [N HN]; exists N; intros n Hn; rewrite Hsh_eq; exact (HN n Hn)].
Qed.

Definition dirichlet_L_deriv_val (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) (t : R) : C :=
  proj1_sig (c_lim_exists_to_sig _ (dirichlet_L_deriv_converges_re_gt_1 M chi Hchi sg Hsg t)).

Lemma dirichlet_L_deriv_val_spec : forall M chi Hchi sg Hsg t,
  c_lim (dirichlet_L_deriv_partial chi (sg, t)) (dirichlet_L_deriv_val M chi Hchi sg Hsg t).
Proof.
  intros M chi Hchi sg Hsg t.
  exact (proj2_sig (c_lim_exists_to_sig _ (dirichlet_L_deriv_converges_re_gt_1 M chi Hchi sg Hsg t))).
Qed.

Lemma dirichlet_vm_diff_partial_bound : forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg) t K N,
  (K <= N)%nat ->
  c_abs (c_sub (dirichlet_vm_partial chi (sg, t) N) (dirichlet_vm_partial chi (sg, t) K)) <=
  (/ vm_eps sg) * (Rsum_nat (radial_decay (vm_sg' sg)) N - Rsum_nat (radial_decay (vm_sg' sg)) K).
Proof.
  intros M chi Hchi sg Hsg t K N HKN.
  induction N as [| n IH].
  - replace K with 0%nat by lia.
    replace (c_sub (dirichlet_vm_partial chi (sg, t) 0) (dirichlet_vm_partial chi (sg, t) 0))
      with c_zero by (unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1, c_sub, c_zero; cbn; f_equal; ring).
    rewrite Rminus_diag_eq by reflexivity; rewrite Rmult_0_r; replace (c_abs c_zero) with 0 by (unfold c_abs, c_norm2, c_zero; cbn [fst snd]; rewrite Rmult_0_l, Rplus_0_l, sqrt_0; reflexivity); lra.
  - destruct (Nat.eq_dec K (S n)) as [-> | Hne].
    + replace (c_sub (dirichlet_vm_partial chi (sg, t) (S n)) (dirichlet_vm_partial chi (sg, t) (S n)))
        with c_zero by (destruct (dirichlet_vm_partial chi (sg, t) (S n)); unfold c_sub, c_zero; cbn; f_equal; ring).
      rewrite Rminus_diag_eq by reflexivity; rewrite Rmult_0_r; replace (c_abs c_zero) with 0 by (unfold c_abs, c_norm2, c_zero; cbn [fst snd]; rewrite Rmult_0_l, Rplus_0_l, sqrt_0; reflexivity); lra.
    + assert (Hstep : c_sub (dirichlet_vm_partial chi (sg, t) (S n)) (dirichlet_vm_partial chi (sg, t) K) =
                      c_add (c_sub (dirichlet_vm_partial chi (sg, t) n) (dirichlet_vm_partial chi (sg, t) K))
                            (c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, t)))).
      { unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1; cbn [c_sum].
        destruct (c_sum _ n), (c_sum _ K), (c_mul _ _); unfold c_sub, c_add; cbn [fst snd]; f_equal; ring. }
      rewrite Hstep; eapply Rle_trans; [apply c_abs_triang |].
      pose proof (IH ltac:(lia)) as Hih.
      pose proof (vm_term_abs_le M chi Hchi sg Hsg t n) as Hterm.
      cbn [Rsum_nat]; lra.
Qed.

Theorem dirichlet_vm_uniform_tail : forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg),
  (forall t K,
     c_abs (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K)) <=
     (/ vm_eps sg) * (pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg) - Rsum_nat (radial_decay (vm_sg' sg)) K)) /\
  (forall eps : R, 0 < eps ->
     exists N0 : nat, forall K : nat, (N0 <= K)%nat -> forall t : R,
       c_abs (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K)) < eps).
Proof.
  intros M chi Hchi sg Hsg.
  assert (Heps : 0 < vm_eps sg) by exact (vm_eps_pos sg Hsg).
  assert (Hinv_pos : 0 < / vm_eps sg) by (apply Rinv_0_lt_compat; exact Heps).
  assert (Hbd : forall t K,
    c_abs (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K)) <=
    (/ vm_eps sg) * (pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg) - Rsum_nat (radial_decay (vm_sg' sg)) K)).
  { intros t K.
    pose proof (dirichlet_vm_val_spec M chi Hchi sg Hsg t) as Hcv.
    pose proof (pseries_val_spec (vm_sg' sg) (vm_sg'_gt_1 sg Hsg)) as Hps.
    assert (Hsub : c_lim (fun N => c_sub (dirichlet_vm_partial chi (sg, t) N) (dirichlet_vm_partial chi (sg, t) K))
                         (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K)))
      by exact (c_lim_sub _ _ _ _ Hcv (c_lim_const _)).
    assert (Htail : Un_cv (fun N => (/ vm_eps sg) * (Rsum_nat (radial_decay (vm_sg' sg)) N - Rsum_nat (radial_decay (vm_sg' sg)) K))
                          ((/ vm_eps sg) * (pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg) - Rsum_nat (radial_decay (vm_sg' sg)) K))).
    { apply CV_mult; [exact (CV_const _) |].
      apply CV_minus; [exact Hps | exact (CV_const _)]. }
    destruct (Rle_or_lt (c_abs (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K)))
                        ((/ vm_eps sg) * (pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg) - Rsum_nat (radial_decay (vm_sg' sg)) K)))
      as [Hle | Hgt]; [exact Hle | exfalso].
    set (d := (c_abs (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K)) -
               (/ vm_eps sg) * (pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg) - Rsum_nat (radial_decay (vm_sg' sg)) K)) / 3).
    assert (Hd : 0 < d) by (unfold d; lra).
    destruct Hsub as [Hsr Hsi].
    destruct (Hsr (d / 2) ltac:(lra)) as [N1 HN1].
    destruct (Hsi (d / 2) ltac:(lra)) as [N2 HN2].
    destruct (Htail d Hd) as [N3 HN3].
    set (N := Nat.max K (Nat.max N1 (Nat.max N2 N3))).
    assert (Hdist_le : c_abs (c_sub (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K))
                                    (c_sub (dirichlet_vm_partial chi (sg, t) N) (dirichlet_vm_partial chi (sg, t) K))) < d).
    { pose proof (HN1 N ltac:(unfold N; lia)) as H1.
      pose proof (HN2 N ltac:(unfold N; lia)) as H2.
      unfold R_dist in H1, H2; unfold c_abs, c_norm2, c_sub; cbn [fst snd].
      set (u := fst (dirichlet_vm_partial chi (sg, t) N) - fst (dirichlet_vm_partial chi (sg, t) K)).
      set (v := fst (dirichlet_vm_val M chi Hchi sg Hsg t) - fst (dirichlet_vm_partial chi (sg, t) K)).
      set (u2 := snd (dirichlet_vm_partial chi (sg, t) N) - snd (dirichlet_vm_partial chi (sg, t) K)).
      set (v2 := snd (dirichlet_vm_val M chi Hchi sg Hsg t) - snd (dirichlet_vm_partial chi (sg, t) K)).
      fold u v in H1; fold u2 v2 in H2.
      assert (Hsq : (v - u) * (v - u) + (v2 - u2) * (v2 - u2) < d * d)
        by (pose proof (Rabs_def2 (u - v) (d / 2) H1); pose proof (Rabs_def2 (u2 - v2) (d / 2) H2); nra).
      rewrite <- (sqrt_square d) by lra.
      apply sqrt_lt_1_alt; split; [pose proof (Rle_0_sqr (v - u)); pose proof (Rle_0_sqr (v2 - u2)); unfold Rsqr in *; nra | exact Hsq]. }
    pose proof (c_abs_triang (c_sub (dirichlet_vm_partial chi (sg, t) N) (dirichlet_vm_partial chi (sg, t) K))
                             (c_sub (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K))
                                    (c_sub (dirichlet_vm_partial chi (sg, t) N) (dirichlet_vm_partial chi (sg, t) K)))) as Htri.
    replace (c_add (c_sub (dirichlet_vm_partial chi (sg, t) N) (dirichlet_vm_partial chi (sg, t) K))
                   (c_sub (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K))
                          (c_sub (dirichlet_vm_partial chi (sg, t) N) (dirichlet_vm_partial chi (sg, t) K))))
      with (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) (dirichlet_vm_partial chi (sg, t) K)) in Htri
      by (destruct (dirichlet_vm_val M chi Hchi sg Hsg t), (dirichlet_vm_partial chi (sg, t) N), (dirichlet_vm_partial chi (sg, t) K);
          unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
    pose proof (dirichlet_vm_diff_partial_bound M chi Hchi sg Hsg t K N ltac:(unfold N; lia)) as Hdb.
    pose proof (HN3 N ltac:(unfold N; lia)) as H3; unfold R_dist in H3.
    apply Rabs_def2 in H3; unfold d in *; lra. }
  split; [exact Hbd |].
  intros eps Heps0.
  destruct (pseries_val_spec (vm_sg' sg) (vm_sg'_gt_1 sg Hsg) (eps * vm_eps sg) ltac:(nra)) as [N0 HN0].
  exists N0; intros K HK t.
  eapply Rle_lt_trans; [exact (Hbd t K) |].
  pose proof (HN0 K HK) as Hk; unfold R_dist in Hk.
  rewrite Rabs_minus_sym in Hk.
  assert (Htail_lt : pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg) - Rsum_nat (radial_decay (vm_sg' sg)) K < eps * vm_eps sg)
    by (eapply Rle_lt_trans; [apply Rle_abs | exact Hk]).
  apply Rmult_lt_compat_l with (r := / vm_eps sg) in Htail_lt; [| exact Hinv_pos].
  replace (/ vm_eps sg * (eps * vm_eps sg)) with eps in Htail_lt by (field; lra).
  exact Htail_lt.
Qed.

Theorem dirichlet_vm_uniform_bound : forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg),
  (forall t K, c_abs (dirichlet_vm_partial chi (sg, t) K) <=
               (/ vm_eps sg) * pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg)) /\
  (forall t, c_abs (dirichlet_vm_val M chi Hchi sg Hsg t) <=
             (/ vm_eps sg) * pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg)).
Proof.
  intros M chi Hchi sg Hsg.
  assert (Hpart : forall t K, c_abs (dirichlet_vm_partial chi (sg, t) K) <=
                              (/ vm_eps sg) * pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg)).
  { intros t K.
    pose proof (dirichlet_vm_diff_partial_bound M chi Hchi sg Hsg t 0%nat K ltac:(lia)) as Hd.
    unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1 in Hd; cbn [c_sum Rsum_nat] in Hd.
    replace (c_sub (c_sum _ K) c_zero) with (c_sum (fun n => c_mul (c_scale (von_mangoldt (S n)) (cyl_decode (chi (S n)))) (nat_cpow_neg (S n) (sg, t))) K) in Hd
      by (destruct (c_sum _ K); unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    rewrite Rminus_0_r in Hd.
    assert (Hle_ps : Rsum_nat (radial_decay (vm_sg' sg)) K <= pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg)).
    { pose proof (pseries_val_spec (vm_sg' sg) (vm_sg'_gt_1 sg Hsg)) as Hps.
      destruct (Rle_or_lt (Rsum_nat (radial_decay (vm_sg' sg)) K) (pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg))) as [| Hgt]; [assumption | exfalso].
      destruct (Hps ((Rsum_nat (radial_decay (vm_sg' sg)) K - pseries_val (vm_sg' sg) (vm_sg'_gt_1 sg Hsg)) / 2) ltac:(lra)) as [N HN].
      pose proof (Rsum_nat_mono_le (radial_decay (vm_sg' sg)) K (Nat.max K N) (fun k => Rlt_le _ _ (exp_pos _)) (Nat.le_max_l _ _)).
      pose proof (HN (Nat.max K N) (Nat.le_max_r _ _)) as Hn; unfold R_dist in Hn; apply Rabs_def2 in Hn; lra. }
    assert (0 <= / vm_eps sg) by (left; apply Rinv_0_lt_compat; exact (vm_eps_pos sg Hsg)).
    eapply Rle_trans; [exact Hd | apply Rmult_le_compat_l; lra]. }
  split; [exact Hpart |].
  intro t.
  pose proof (proj1 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) t 0%nat) as Ht.
  unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1 in Ht; cbn [c_sum Rsum_nat] in Ht.
  replace (c_sub (dirichlet_vm_val M chi Hchi sg Hsg t) c_zero) with (dirichlet_vm_val M chi Hchi sg Hsg t) in Ht
    by (destruct (dirichlet_vm_val M chi Hchi sg Hsg t); unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
  rewrite Rminus_0_r in Ht; exact Ht.
Qed.

Lemma continuity_vm_term : forall chi sg k,
  continuity (fun t => fst (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t)))) /\
  continuity (fun t => snd (c_mul (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (nat_cpow_neg (S k) (sg, t)))).
Proof.
  intros chi sg k.
  exact (continuity_dirichlet_term (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) (S k) sg).
Qed.

Lemma dirichlet_vm_partial_continuous : forall chi sg K,
  continuity (fun t => fst (dirichlet_vm_partial chi (sg, t) K)) /\
  continuity (fun t => snd (dirichlet_vm_partial chi (sg, t) K)).
Proof.
  intros chi sg K; induction K as [| k [IHr IHi]]; unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1; cbn [c_sum].
  - split; intro x; apply continuity_pt_const; unfold constant; intros; reflexivity.
  - destruct (continuity_vm_term chi sg k) as [Htr Hti].
    split; intro x; [exact (continuity_pt_plus _ _ x (IHr x) (Htr x)) | exact (continuity_pt_plus _ _ x (IHi x) (Hti x))].
Qed.

Theorem dirichlet_vm_val_continuous : forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg),
  continuity (fun t => fst (dirichlet_vm_val M chi Hchi sg Hsg t)) /\
  continuity (fun t => snd (dirichlet_vm_val M chi Hchi sg Hsg t)) /\
  continuity (fun t => c_norm2 (dirichlet_vm_val M chi Hchi sg Hsg t)).
Proof.
  intros M chi Hchi sg Hsg.
  assert (Hunif_cont : forall (proj : C -> R),
    (forall z, Rabs (proj z) <= c_abs z) ->
    (forall z w, proj (c_sub z w) = proj z - proj w) ->
    (forall K, continuity (fun t => proj (dirichlet_vm_partial chi (sg, t) K))) ->
    continuity (fun t => proj (dirichlet_vm_val M chi Hchi sg Hsg t))).
  { intros proj Hle Hsub Hpc x eps Heps.
    destruct (proj2 (dirichlet_vm_uniform_tail M chi Hchi sg Hsg) (eps / 3) ltac:(lra)) as [K HK].
    destruct (Hpc K x (eps / 3) ltac:(lra)) as [d [Hd Hcont]].
    exists d; split; [exact Hd |].
    intros y [Hdx Hy].
    pose proof (Hcont y (conj Hdx Hy)) as Hmid.
    simpl in *; unfold Rdist in *.
    pose proof (Rle_lt_trans _ _ _ (Hle _) (HK K (le_n K) x)) as Hx.
    pose proof (Rle_lt_trans _ _ _ (Hle _) (HK K (le_n K) y)) as Hy_t.
    rewrite Hsub in Hx, Hy_t.
    replace (proj (dirichlet_vm_val M chi Hchi sg Hsg y) - proj (dirichlet_vm_val M chi Hchi sg Hsg x))
      with ((proj (dirichlet_vm_val M chi Hchi sg Hsg y) - proj (dirichlet_vm_partial chi (sg, y) K)) +
            (proj (dirichlet_vm_partial chi (sg, y) K) - proj (dirichlet_vm_partial chi (sg, x) K)) -
            (proj (dirichlet_vm_val M chi Hchi sg Hsg x) - proj (dirichlet_vm_partial chi (sg, x) K))) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |].
    rewrite Rabs_Ropp; pose proof (Rabs_triang (proj (dirichlet_vm_val M chi Hchi sg Hsg y) - proj (dirichlet_vm_partial chi (sg, y) K))
                                              (proj (dirichlet_vm_partial chi (sg, y) K) - proj (dirichlet_vm_partial chi (sg, x) K))); lra. }
  assert (Hre : continuity (fun t => fst (dirichlet_vm_val M chi Hchi sg Hsg t)))
    by (apply Hunif_cont; [exact (fun z => proj1 (c_abs_components z)) | intros; reflexivity | intro K; exact (proj1 (dirichlet_vm_partial_continuous chi sg K))]).
  assert (Him : continuity (fun t => snd (dirichlet_vm_val M chi Hchi sg Hsg t)))
    by (apply Hunif_cont; [exact (fun z => proj1 (proj2 (c_abs_components z))) | intros; reflexivity | intro K; exact (proj2 (dirichlet_vm_partial_continuous chi sg K))]).
  split; [exact Hre | split; [exact Him |]].
  intro x; unfold c_norm2; apply continuity_pt_plus; [apply continuity_pt_mult; exact (Hre x) | apply continuity_pt_mult; exact (Him x)].
Qed.

Lemma dirichlet_vm_parseval_term_conv : forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg),
  exists E : R, Un_cv (Rsum_nat (fun k => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k)) E.
Proof.
  intros M chi Hchi sg Hsg.
  assert (Heps : 0 < vm_eps sg) by exact (vm_eps_pos sg Hsg).
  assert (Hsh2 : 1 < 2 * vm_sg' sg) by (pose proof (vm_sg'_gt_1 sg Hsg); lra).
  assert (Hdom : forall k,
    c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k <=
    (/ (vm_eps sg * vm_eps sg)) * radial_decay (2 * vm_sg' sg) k).
  { intro k.
    pose proof (vm_term_abs_le M chi Hchi sg Hsg 0 k) as Hle.
    rewrite c_abs_mul, nat_cpow_neg_abs in Hle; cbn [fst] in Hle.
    pose proof (c_abs_nonneg (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k))))).
    pose proof (exp_pos (- sg * ln (INR (S k)))).
    assert (Hsq : (c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * exp (- sg * ln (INR (S k)))) *
                  (c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * exp (- sg * ln (INR (S k)))) <=
                  (/ vm_eps sg * radial_decay (vm_sg' sg) k) * (/ vm_eps sg * radial_decay (vm_sg' sg) k))
      by (apply Rmult_le_compat; [apply Rmult_le_pos; lra | apply Rmult_le_pos; lra | exact Hle | exact Hle]).
    replace (c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k)
      with ((c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * exp (- sg * ln (INR (S k)))) *
            (c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * exp (- sg * ln (INR (S k))))).
    - eapply Rle_trans; [exact Hsq | right; unfold radial_decay].
      replace (/ vm_eps sg * exp (- vm_sg' sg * ln (INR (S k))) * (/ vm_eps sg * exp (- vm_sg' sg * ln (INR (S k)))))
        with ((/ vm_eps sg * / vm_eps sg) * (exp (- vm_sg' sg * ln (INR (S k))) * exp (- vm_sg' sg * ln (INR (S k))))) by ring.
      rewrite Rinv_mult, <- exp_plus; f_equal; f_equal; ring.
    - replace ((c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * exp (- sg * ln (INR (S k)))) *
               (c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * exp (- sg * ln (INR (S k)))))
        with ((c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * c_abs (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k))))) *
              (exp (- sg * ln (INR (S k))) * exp (- sg * ln (INR (S k))))) by ring.
      rewrite c_abs_sq, <- exp_plus; unfold radial_decay; f_equal; f_equal; ring. }
  assert (Hnn : forall k, 0 <= c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k)
    by (intro k; apply Rmult_le_pos; [apply c_norm2_nonneg | left; apply exp_pos]).
  assert (Habs_dom : forall k, Rabs (c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k) <=
                               (/ (vm_eps sg * vm_eps sg)) * radial_decay (2 * vm_sg' sg) k)
    by (intro k; rewrite Rabs_pos_eq by exact (Hnn k); exact (Hdom k)).
  exact (Rsum_nat_converges_of_pseries_dom _ (/ (vm_eps sg * vm_eps sg)) (2 * vm_sg' sg)
           ltac:(left; apply Rinv_0_lt_compat; nra) Hsh2 Habs_dom).
Qed.

Definition dirichlet_vm_parseval_energy (M : nat) (chi : nat -> cyl_val)
  (Hchi : is_dirichlet_cyl M chi) (sg : R) (Hsg : 1 < sg) : R :=
  proj1_sig (Un_cv_exists_to_sig _ (dirichlet_vm_parseval_term_conv M chi Hchi sg Hsg)).

Lemma dirichlet_vm_parseval_energy_spec : forall M chi Hchi sg Hsg,
  Un_cv (Rsum_nat (fun k => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi (S k)))) * radial_decay (2 * sg) k))
        (dirichlet_vm_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros M chi Hchi sg Hsg.
  exact (proj2_sig (Un_cv_exists_to_sig _ (dirichlet_vm_parseval_term_conv M chi Hchi sg Hsg))).
Qed.

(** ========================================================================= *)
(** 3. LOG-DERIVATIVE & EULER PRODUCT WIRING (P85f2, P87w, P87ap3a1)          *)
(** ========================================================================= *)

Theorem dirichlet_vm_is_neg_log_deriv : forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg) t,
  c_mul (dirichlet_L_val M chi Hchi sg Hsg t) (dirichlet_vm_val M chi Hchi sg Hsg t) =
  c_sub c_zero (dirichlet_L_deriv_val M chi Hchi sg Hsg t).
Proof.
  intros M chi Hchi sg Hsg t.
  exact (dirichlet_L_mul_vm_eq_neg_deriv M chi (sg, t) _ _ _ Hchi Hsg
           (dirichlet_L_val_spec M chi Hchi sg Hsg t)
           (dirichlet_vm_val_spec M chi Hchi sg Hsg t)
           (dirichlet_L_deriv_val_spec M chi Hchi sg Hsg t)).
Qed.

Lemma zeta_partial_eq_triv : forall s N,
  zeta_partial s N = dirichlet_L_partial chi_triv s N.
Proof.
  intros s N; unfold zeta_partial, dirichlet_L_partial, dirichlet_partial, c_sum_from1.
  induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
  rewrite IH; f_equal; unfold chi_triv.
  change (cyl_decode (cyl_finite 0 0)) with (c_exp_cyl 0 0).
  rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0.
  destruct (nat_cpow_neg (S k) s); unfold c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma von_mangoldt_partial_eq_triv : forall s N,
  von_mangoldt_partial s N = dirichlet_vm_partial chi_triv s N.
Proof.
  intros s N; unfold von_mangoldt_partial, dirichlet_vm_partial, dirichlet_partial, c_sum_from1.
  induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
  rewrite IH; f_equal; unfold chi_triv.
  change (cyl_decode (cyl_finite 0 0)) with (c_exp_cyl 0 0).
  rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0.
  unfold c_scale; cbn [fst snd]; f_equal; f_equal; ring.
Qed.

Lemma neg_zeta_deriv_partial_eq_triv : forall s N,
  neg_zeta_deriv_partial s N = c_sub c_zero (dirichlet_L_deriv_partial chi_triv s N).
Proof.
  intros s N; unfold neg_zeta_deriv_partial, dirichlet_L_deriv_partial, dirichlet_partial, c_sum_from1.
  induction N as [| k IH]; cbn [c_sum].
  - unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite IH; unfold chi_triv.
    change (cyl_decode (cyl_finite 0 0)) with (c_exp_cyl 0 0).
    rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0.
    destruct (c_sum _ k), (nat_cpow_neg (S k) s); unfold c_sub, c_add, c_scale, c_mul, c_zero; cbn [fst snd]; f_equal; ring.
Qed.

Theorem zeta_vm_eq_neg_log_deriv_and_euler : forall sg (Hsg : 1 < sg) t,
  let Z := dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t in
  let V := dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t in
  let D := dirichlet_L_deriv_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t in
  V = c_mul (c_sub c_zero D) (c_inv Z) /\
  ~ c_is_zero Z /\
  c_lim (fun P => euler_partial (N09a_PrimeSieveLine.primes_up_to P) (sg, t)) Z.
Proof.
  intros sg Hsg t Z V D.
  assert (HZ : c_lim (zeta_partial (sg, t)) Z).
  { destruct (dirichlet_L_val_spec 1 chi_triv chi_triv_is_dirichlet sg Hsg t) as [Hr Hi].
    split; intros e He;
      [destruct (Hr e He) as [N HN]; exists N; intros n Hn; rewrite zeta_partial_eq_triv; exact (HN n Hn) |
       destruct (Hi e He) as [N HN]; exists N; intros n Hn; rewrite zeta_partial_eq_triv; exact (HN n Hn)]. }
  assert (HV : c_lim (von_mangoldt_partial (sg, t)) V).
  { destruct (dirichlet_vm_val_spec 1 chi_triv chi_triv_is_dirichlet sg Hsg t) as [Hr Hi].
    split; intros e He;
      [destruct (Hr e He) as [N HN]; exists N; intros n Hn; rewrite von_mangoldt_partial_eq_triv; exact (HN n Hn) |
       destruct (Hi e He) as [N HN]; exists N; intros n Hn; rewrite von_mangoldt_partial_eq_triv; exact (HN n Hn)]. }
  assert (HD : c_lim (neg_zeta_deriv_partial (sg, t)) (c_sub c_zero D)).
  { destruct (c_lim_sub _ _ _ _ (c_lim_const c_zero) (dirichlet_L_deriv_val_spec 1 chi_triv chi_triv_is_dirichlet sg Hsg t)) as [Hr Hi].
    split; intros e He;
      [destruct (Hr e He) as [N HN]; exists N; intros n Hn; rewrite neg_zeta_deriv_partial_eq_triv; exact (HN n Hn) |
       destruct (Hi e He) as [N HN]; exists N; intros n Hn; rewrite neg_zeta_deriv_partial_eq_triv; exact (HN n Hn)]. }
  split; [| split].
  - exact (von_mangoldt_eq_neg_log_deriv (sg, t) Z V (c_sub c_zero D) Hsg HZ HV HD).
  - exact (zeta_nonzero_re_gt_1 (sg, t) Z Hsg HZ).
  - exact (euler_product_converges_to_zeta (sg, t) Z Hsg HZ).
Qed.

Lemma phase_char_triv_is_dirichlet : forall q : Z, (1 < q)%Z ->
  is_phase_dirichlet_char q (fun _ : Z => 0).
Proof.
  intros q Hq; split; [lia |].
  repeat split; intros; rewrite ?Rplus_0_l; reflexivity || (rewrite ccx_unit_re, cos_0; reflexivity) || (rewrite ccx_unit_im, sin_0; reflexivity).
Qed.

Theorem principal_L_euler_product_factor : forall (q : Z) (Hq : (1 < q)%Z) sg (Hsg : 1 < sg) t,
  let chi0 := phase_char_cyl q (fun _ : Z => 0) in
  let Hchi0 := phase_char_cyl_is_dirichlet q (fun _ : Z => 0) (phase_char_triv_is_dirichlet q Hq) in
  dirichlet_L_val (Z.to_nat q) chi0 Hchi0 sg Hsg t =
  c_mul (E_q (Z.to_nat q) (sg, t)) (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t).
Proof.
  intros q Hq sg Hsg t chi0 Hchi0.
  assert (HZ : c_lim (zeta_partial (sg, t)) (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)).
  { destruct (dirichlet_L_val_spec 1 chi_triv chi_triv_is_dirichlet sg Hsg t) as [Hr Hi].
    split; intros e He;
      [destruct (Hr e He) as [N HN]; exists N; intros n Hn; rewrite zeta_partial_eq_triv; exact (HN n Hn) |
       destruct (Hi e He) as [N HN]; exists N; intros n Hn; rewrite zeta_partial_eq_triv; exact (HN n Hn)]. }
  exact (dirichlet_L_principal_eq_euler_zeta q (sg, t) _ _ Hq Hsg
           (dirichlet_L_val_spec (Z.to_nat q) chi0 Hchi0 sg Hsg t) HZ).
Qed.
