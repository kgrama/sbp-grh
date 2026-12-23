(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N09b_RiemannCalculusLine.v — Pure 1D Improper Riemann Integral &
 *   Calculus Toolkit on [N09_RadialDecayLine].
 *
 *  Built strictly on [Stdlib] + [N09_RadialDecayLine] (ZERO P* imports, zero
 *  [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]):
 *    1. Geometric-domination series convergence ([geom_Rsum_bound],
 *       [Rsum_nat_converges_of_geom_dom]).
 *    2. Symmetric improper Riemann integral [improper_int_R] on (-inf, inf).
 *    3. 1D Riemann calculus laws ([deriv_zero_const], [RiemannInt_ftc],
 *       [RiemannInt_ibp], [RiemannInt_lin_subst], [RiemannInt_reflect],
 *       [RiemannInt_even]).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N09_RadialDecayLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GEOMETRIC-DOMINATION CONVERGENCE                                       *)
(** ========================================================================= *)

Lemma geom_Rsum_bound : forall r N,
  0 < r -> r < 1 ->
  Rsum_nat (fun k => pow r k) N = (1 - pow r N) / (1 - r).
Proof.
  intros r N Hr0 Hr1. induction N as [| k IH]; cbn [Rsum_nat pow].
  - field; lra.
  - rewrite IH. field; lra.
Qed.

Theorem Rsum_nat_converges_of_geom_dom_sig : forall (f : nat -> R) B r,
  0 <= B -> 0 < r -> r < 1 ->
  (forall k, Rabs (f k) <= B * pow r k) ->
  {L : R | Un_cv (Rsum_nat f) L}.
Proof.
  intros f B r HB Hr0 Hr1 Hdom.
  assert (Hgeom_grow : Un_growing (Rsum_nat (fun k => pow r k))).
  { intros n. cbn [Rsum_nat]. pose proof (pow_lt r n Hr0). lra. }
  assert (Hgeom_bd : bound (EUn (Rsum_nat (fun k => pow r k)))).
  { exists (/ (1 - r)). intros x [N ->]. rewrite geom_Rsum_bound by assumption.
    pose proof (pow_lt r N Hr0).
    assert (Hinv : 0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra).
    unfold Rdiv. nra. }
  assert (Hc : Cauchy_crit (Rsum_nat f)); [| exact (R_complete _ Hc)].
  destruct (Un_cv_crit _ Hgeom_grow Hgeom_bd) as [Lg HLg].
  pose proof (CV_Cauchy _ (exist _ Lg HLg)) as Hcg.
  intros eps Heps.
  destruct (Hcg (eps / (B + 1)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN].
  exists N. intros n m Hn Hm.
  assert (Hmain : forall p q, (N <= p)%nat -> (p <= q)%nat ->
    Rabs (Rsum_nat f q - Rsum_nat f p) < eps).
  { intros p q Hp Hpq.
    apply Rle_lt_trans with (Rsum_nat (fun k => B * pow r k) q - Rsum_nat (fun k => B * pow r k) p).
    - induction q as [| k IH].
      + assert (p = O) by lia; subst; rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; lra.
      + destruct (le_lt_dec p k) as [Hle | Hgt].
        * specialize (IH Hle). cbn [Rsum_nat].
          replace (Rsum_nat f k + f k - Rsum_nat f p)
            with ((Rsum_nat f k - Rsum_nat f p) + f k) by ring.
          apply Rle_trans with (Rabs (Rsum_nat f k - Rsum_nat f p) + Rabs (f k));
            [apply Rabs_triang |].
          pose proof (Hdom k). lra.
        * assert (p = S k) by lia; subst; rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; lra.
    - assert (Hscale : forall u, Rsum_nat (fun k => B * pow r k) u = B * Rsum_nat (fun k => pow r k) u).
      { induction u as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]. }
      rewrite !Hscale.
      replace (B * Rsum_nat (fun k => pow r k) q - B * Rsum_nat (fun k => pow r k) p)
        with (B * (Rsum_nat (fun k => pow r k) q - Rsum_nat (fun k => pow r k) p)) by ring.
      assert (Hnn : 0 <= Rsum_nat (fun k => pow r k) q - Rsum_nat (fun k => pow r k) p).
      { assert (Hmn : Rsum_nat (fun k => pow r k) p <= Rsum_nat (fun k => pow r k) q)
          by (apply Rsum_nat_mono; [intros k; left; apply pow_lt; exact Hr0 | exact Hpq]).
        lra. }
      pose proof (HN q p ltac:(lia) Hp) as Hq. unfold R_dist in Hq.
      rewrite Rabs_pos_eq in Hq by exact Hnn.
      assert (Hlt1 : B * (Rsum_nat (fun k => pow r k) q - Rsum_nat (fun k => pow r k) p) <=
                     B * (eps / (B + 1))) by (apply Rmult_le_compat_l; lra).
      assert (Hlt2 : B * (eps / (B + 1)) < eps).
      { unfold Rdiv.
        assert (Hinv : 0 < / (B + 1)) by (apply Rinv_0_lt_compat; lra).
        replace (B * (eps * / (B + 1))) with (eps * (B * / (B + 1))) by ring.
        assert (Hfrac : B * / (B + 1) < 1).
        { apply Rmult_lt_reg_r with (B + 1); [lra |].
          rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra. lra. }
        nra. }
      lra. }
  unfold R_dist. destruct (le_lt_dec m n); [apply Hmain; lia | rewrite Rabs_minus_sym; apply Hmain; lia].
Qed.

Theorem Rsum_nat_converges_of_geom_dom : forall (f : nat -> R) B r,
  0 <= B -> 0 < r -> r < 1 ->
  (forall k, Rabs (f k) <= B * pow r k) ->
  exists L : R, Un_cv (Rsum_nat f) L.
Proof.
  intros f B r HB Hr0 Hr1 Hdom.
  destruct (Rsum_nat_converges_of_geom_dom_sig f B r HB Hr0 Hr1 Hdom) as [L HL].
  exists L; exact HL.
Qed.

(** ========================================================================= *)
(** 2. IMPROPER RIEMANN INTEGRAL & 1D CALCULUS LAWS                           *)
(** ========================================================================= *)

Definition improper_int_R (f : R -> R)
  (Hf : forall N : nat, Riemann_integrable f (- INR N) (INR N)) (L : R) : Prop :=
  Un_cv (fun N => RiemannInt (Hf N)) L.

Lemma deriv_zero_const : forall f a b,
  a <= b ->
  (forall x, a <= x <= b -> derivable_pt_lim f x 0) ->
  f b = f a.
Proof.
  intros f a b [Hlt | ->] Hdf; [| reflexivity].
  destruct (MVT_cor2 f (fun _ => 0) a b Hlt Hdf) as [c [Hmv _]]. lra.
Qed.

Theorem RiemannInt_ftc : forall f F a b (pr : Riemann_integrable f a b),
  a <= b ->
  (forall x, a <= x <= b -> continuity_pt f x) ->
  (forall x, a <= x <= b -> derivable_pt_lim F x (f x)) ->
  RiemannInt pr = F b - F a.
Proof.
  intros f F a b pr Hab Hf HF.
  pose proof (RiemannInt_P20 Hab (FTC_P1 Hab Hf) pr) as Hp20.
  rewrite Hp20.
  set (P := primitive Hab (FTC_P1 Hab Hf)).
  assert (Hdiff : forall x, a <= x <= b -> derivable_pt_lim (fun u => P u - F u) x 0).
  { intros x Hx.
    replace 0 with (f x - f x) by ring.
    apply derivable_pt_lim_minus; [apply RiemannInt_P28; exact Hx | apply HF; exact Hx]. }
  pose proof (deriv_zero_const (fun u => P u - F u) a b Hab Hdiff) as Heq.
  lra.
Qed.

Theorem RiemannInt_ibp : forall u u' v v' a b
  (pr1 : Riemann_integrable (fun x => u' x * v x) a b)
  (pr2 : Riemann_integrable (fun x => u x * v' x) a b),
  a <= b ->
  (forall x, a <= x <= b -> derivable_pt_lim u x (u' x)) ->
  (forall x, a <= x <= b -> derivable_pt_lim v x (v' x)) ->
  (forall x, a <= x <= b -> continuity_pt u' x) ->
  (forall x, a <= x <= b -> continuity_pt v' x) ->
  RiemannInt pr1 = u b * v b - u a * v a - RiemannInt pr2.
Proof.
  intros u u' v v' a b pr1 pr2 Hab Hu Hv Hu' Hv'.
  assert (Hsum_pr : Riemann_integrable (fun x => u' x * v x + 1 * (u x * v' x)) a b)
    by (apply RiemannInt_P10; [exact pr1 | exact pr2]).
  pose proof (RiemannInt_P13 pr1 pr2 Hsum_pr) as Hlin.
  assert (Hcont : forall x, a <= x <= b -> continuity_pt (fun y => u' y * v y + 1 * (u y * v' y)) x).
  { intros x Hx. apply continuity_pt_plus.
    - apply continuity_pt_mult; [apply Hu'; exact Hx | apply derivable_continuous_pt; eexists; apply Hv; exact Hx].
    - apply continuity_pt_scal; apply continuity_pt_mult;
        [apply derivable_continuous_pt; eexists; apply Hu; exact Hx | apply Hv'; exact Hx]. }
  assert (Hderiv : forall x, a <= x <= b ->
    derivable_pt_lim (fun y => u y * v y) x (u' x * v x + 1 * (u x * v' x))).
  { intros x Hx. rewrite Rmult_1_l.
    exact (derivable_pt_lim_mult u v x (u' x) (v' x) (Hu x Hx) (Hv x Hx)). }
  pose proof (RiemannInt_ftc _ (fun y => u y * v y) a b Hsum_pr Hab Hcont Hderiv) as Hftc.
  lra.
Qed.

Theorem RiemannInt_lin_subst : forall f c d a b
  (pr1 : Riemann_integrable (fun u => c * f (c * u + d)) a b)
  (pr2 : Riemann_integrable f (c * a + d) (c * b + d)),
  0 < c -> a <= b ->
  (forall x, c * a + d <= x <= c * b + d -> continuity_pt f x) ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros f c d a b pr1 pr2 Hc Hab Hf.
  assert (Hcab : c * a + d <= c * b + d) by nra.
  assert (Hf1 : forall u, a <= u <= b -> continuity_pt (fun y => c * f (c * y + d)) u).
  { intros u Hu. apply continuity_pt_scal.
    apply (continuity_pt_comp (fun y => c * y + d) f u).
    - apply derivable_continuous_pt. exists c.
      intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((c * (u + h) + d - (c * u + d)) / h - c) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    - apply Hf; nra. }
  set (P := primitive Hcab (FTC_P1 Hcab Hf)).
  assert (Hderiv : forall u, a <= u <= b ->
    derivable_pt_lim (fun y => P (c * y + d)) u (c * f (c * u + d))).
  { intros u Hu.
    assert (Hlin : derivable_pt_lim (fun y => c * y + d) u c).
    { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((c * (u + h) + d - (c * u + d)) / h - c) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps. }
    assert (HP : derivable_pt_lim P (c * u + d) (f (c * u + d)))
      by (apply RiemannInt_P28; nra).
    replace (c * f (c * u + d)) with (f (c * u + d) * c) by ring.
    exact (derivable_pt_lim_comp (fun y => c * y + d) P u c (f (c * u + d)) Hlin HP). }
  rewrite (RiemannInt_ftc _ (fun y => P (c * y + d)) a b pr1 Hab Hf1 Hderiv).
  symmetry. exact (RiemannInt_P20 Hcab (FTC_P1 Hcab Hf) pr2).
Qed.

Theorem RiemannInt_reflect : forall f a b
  (pr1 : Riemann_integrable (fun u => f (- u)) (- b) (- a))
  (pr2 : Riemann_integrable f a b),
  a <= b ->
  (forall x, a <= x <= b -> continuity_pt f x) ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros f a b pr1 pr2 Hab Hf.
  assert (Hba : - b <= - a) by lra.
  assert (Hf1 : forall u, - b <= u <= - a -> continuity_pt (fun y => f (- y)) u).
  { intros u Hu. apply (continuity_pt_comp Ropp f u).
    - apply derivable_continuous_pt. exists (- 1).
      intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((- (u + h) - - u) / h - - 1) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    - apply Hf; lra. }
  set (P := primitive Hab (FTC_P1 Hab Hf)).
  assert (Hderiv : forall u, - b <= u <= - a ->
    derivable_pt_lim (fun y => - P (- y)) u (f (- u))).
  { intros u Hu.
    assert (Hopp : derivable_pt_lim Ropp u (- 1)).
    { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((- (u + h) - - u) / h - - 1) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps. }
    assert (HP : derivable_pt_lim P (- u) (f (- u))) by (apply RiemannInt_P28; lra).
    assert (Hc : derivable_pt_lim (fun y => P (- y)) u (f (- u) * - 1))
      by exact (derivable_pt_lim_comp Ropp P u (- 1) (f (- u)) Hopp HP).
    replace (f (- u)) with (- (f (- u) * - 1)) by ring.
    exact (derivable_pt_lim_opp (fun y => P (- y)) u (f (- u) * - 1) Hc). }
  rewrite (RiemannInt_ftc _ (fun y => - P (- y)) (- b) (- a) pr1 Hba Hf1 Hderiv).
  replace (- P (- - a) - - P (- - b)) with (P b - P a)
    by (replace (- - a) with a by ring; replace (- - b) with b by ring; ring).
  symmetry. exact (RiemannInt_P20 Hab (FTC_P1 Hab Hf) pr2).
Qed.

Theorem RiemannInt_even : forall f a
  (pr_sym : Riemann_integrable f (- a) a)
  (pr_pos : Riemann_integrable f 0 a),
  0 <= a ->
  (forall x, f (- x) = f x) ->
  (forall x, - a <= x <= a -> continuity_pt f x) ->
  RiemannInt pr_sym = 2 * RiemannInt pr_pos.
Proof.
  intros f a pr_sym pr_pos Ha Heven Hf.
  assert (Hneg : Riemann_integrable f (- a) 0).
  { apply continuity_implies_RiemannInt; [lra | intros x Hx; apply Hf; lra]. }
  assert (Hneg' : Riemann_integrable (fun u => f (- u)) (- a) 0).
  { apply continuity_implies_RiemannInt; [lra | intros x Hx; apply (continuity_pt_comp Ropp f x);
      [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
       intros h Hh _; replace ((- (x + h) - - x) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps
      | apply Hf; lra]]. }
  pose proof (RiemannInt_P26 Hneg pr_pos pr_sym) as Hch.
  assert (Heq1 : RiemannInt Hneg = RiemannInt Hneg').
  { apply RiemannInt_P18; [lra | intros x _; symmetry; apply Heven]. }
  assert (Heq2 : RiemannInt Hneg' = RiemannInt pr_pos).
  { assert (Hgen : forall z, z = - 0 -> forall pr : Riemann_integrable (fun u => f (- u)) (- a) z,
      RiemannInt pr = RiemannInt pr_pos).
    { intros z -> pr. exact (RiemannInt_reflect f 0 a pr pr_pos Ha (fun x Hx => Hf x ltac:(lra))). }
    apply (Hgen 0 ltac:(ring) Hneg'). }
  lra.
Qed.

(** ========================================================================= *)
(** 4. CONSTRUCTIVE TAYLOR BOUND [u^k / k! <= exp u]                          *)
(** ========================================================================= *)

Lemma exp_ge_pow_over_fact : forall (k : nat) (u : R),
  0 <= u -> pow u k / INR (fact k) <= exp u.
Proof.
  induction k as [| k IH]; intros u Hu.
  - cbn [pow fact INR]; rewrite Rdiv_1_r.
    rewrite <- exp_0; destruct Hu as [Hlt | <-]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
  - destruct (Req_dec u 0) as [-> | Hnz].
    + cbn [pow]; unfold Rdiv; rewrite Rmult_0_l, Rmult_0_l, exp_0; lra.
    + assert (Hu_pos : 0 < u) by lra.
      set (g := fun t : R => exp t - pow t (S k) / INR (fact (S k))).
      assert (Hfk : 0 < INR (fact k)) by (apply lt_0_INR, lt_O_fact).
      assert (HfSk : 0 < INR (fact (S k))) by (apply lt_0_INR, lt_O_fact).
      assert (Hder : forall x : R,
        derivable_pt_lim g x (exp x - pow x k / INR (fact k))).
      { intro x; unfold g.
        assert (Hp : derivable_pt_lim (fun t => pow t (S k) / INR (fact (S k))) x
                                      (pow x k / INR (fact k))).
        { eapply derivable_pt_lim_ext;
            [intro t; unfold Rdiv; rewrite Rmult_comm; reflexivity |].
          replace (pow x k / INR (fact k))
            with (/ INR (fact (S k)) * (INR (S k) * pow x k)).
          - exact (derivable_pt_lim_scal (fun t => pow t (S k)) (/ INR (fact (S k))) x
                                         (INR (S k) * pow x k) (derivable_pt_lim_pow x (S k))).
          - cbn [fact]; rewrite mult_INR.
            assert (HS : INR (S k) <> 0) by (apply not_0_INR; lia).
            field; split; lra. }
        exact (derivable_pt_lim_minus exp (fun t => pow t (S k) / INR (fact (S k))) x
                                      (exp x) (pow x k / INR (fact k))
                                      (derivable_pt_lim_exp x) Hp). }
      assert (Hpr : forall x : R, derivable_pt g x).
      { intro x; exists (exp x - pow x k / INR (fact k)); exact (Hder x). }
      destruct (MVT_cor1 g 0 u Hpr Hu_pos) as [c [Hc_eq [Hc0 Hcu]]].
      assert (Hdc : derive_pt g c (Hpr c) = exp c - pow c k / INR (fact k))
        by exact (derive_pt_eq_0 g c _ (Hpr c) (Hder c)).
      assert (Hg_diff : g u - g 0 = (exp c - pow c k / INR (fact k)) * (u - 0))
        by (rewrite <- Hdc; exact Hc_eq).
      pose proof (IH c (Rlt_le _ _ Hc0)) as Hih.
      assert (Hg0 : g 0 = 1) by (unfold g; cbn [pow]; rewrite exp_0; unfold Rdiv; ring).
      assert (Hnn : 0 <= (exp c - pow c k / INR (fact k)) * (u - 0))
        by (apply Rmult_le_pos; lra).
      unfold g in Hg_diff, Hg0; lra.
Qed.
