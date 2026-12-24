(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125l3_UnboundedBohrFourier.v — Continuous-Time Unbounded Bohr-Fourier
 *   Harmonic Extraction and Carlson-Bohr Parseval ([T -> inf], zero discretization).
 *
 *  Part 3 of the unbounded wavy-plane FFT suite ([P125l1]–[P125l4]).
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        N09b_RiemannCalculusLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P87k_DirichletCylinderL
                        P125k_ComplexFftWavyPlane
                        P125l1_UnboundedDirichletCore.
Import ListNotations.

Open Scope R_scope.

Lemma Rdiv_nonneg_local : forall x y, 0 <= x -> 0 <= y -> 0 <= x / y.
Proof.
  intros x y Hx Hy.
  destruct (Req_dec y 0) as [-> | Hnz].
  - unfold Rdiv; rewrite Rinv_0, Rmult_0_r; lra.
  - unfold Rdiv; apply Rmult_le_pos; [exact Hx | left; apply Rinv_0_lt_compat; lra].
Qed.

(** ========================================================================= *)
(** 3. PURE CONTINUOUS-TIME UNBOUNDED BOHR-FOURIER & CARLSON-BOHR PARSEVAL    *)
(** ========================================================================= *)

Definition R_lim_inf (f : R -> R) (L : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists T0 : R, 0 < T0 /\ forall T : R, T0 <= T -> Rabs (f T - L) < eps.

Definition c_lim_inf (f : R -> C) (L : C) : Prop :=
  R_lim_inf (fun T => fst (f T)) (fst L) /\
  R_lim_inf (fun T => snd (f T)) (snd L).

Lemma RiemannInt_abs_le : forall f a b B (pr : Riemann_integrable f a b),
  a <= b ->
  (forall x, a <= x <= b -> continuity_pt f x) ->
  (forall x, a <= x <= b -> Rabs (f x) <= B) ->
  Rabs (RiemannInt pr) <= B * (b - a).
Proof.
  intros f a b B pr Hab Hf Hbd.
  assert (Habs_pr : Riemann_integrable (fun x => Rabs (f x)) a b).
  { apply continuity_implies_RiemannInt; [exact Hab | intros x Hx;
      exact (continuity_pt_comp f Rabs x (Hf x Hx) (Rcontinuity_abs (f x)))]. }
  apply Rle_trans with (RiemannInt Habs_pr); [exact (RiemannInt_P17 pr Habs_pr Hab) |].
  apply Rle_trans with (RiemannInt (RiemannInt_P14 a b B));
    [exact (RiemannInt_P19 Habs_pr (RiemannInt_P14 a b B) Hab (fun x Hx => Hbd x (ltac:(lra)))) |].
  rewrite RiemannInt_P15; lra.
Qed.

Lemma RiemannInt_odd : forall f a (pr : Riemann_integrable f (- a) a),
  0 <= a ->
  (forall x, f (- x) = - f x) ->
  (forall x, - a <= x <= a -> continuity_pt f x) ->
  RiemannInt pr = 0.
Proof.
  intros f a pr Ha Hodd Hf.
  assert (Hpos : Riemann_integrable f 0 a)
    by (apply continuity_implies_RiemannInt; [exact Ha | intros x Hx; apply Hf; lra]).
  assert (Hneg : Riemann_integrable f (- a) 0)
    by (apply continuity_implies_RiemannInt; [lra | intros x Hx; apply Hf; lra]).
  assert (Hneg' : Riemann_integrable (fun u => (- 1) * f (- u)) (- a) 0).
  { apply continuity_implies_RiemannInt; [lra | intros x Hx; apply continuity_pt_scal;
      apply (continuity_pt_comp Ropp f x);
      [apply derivable_continuous_pt; exists (- 1); intros e He; exists (mkposreal 1 ltac:(lra));
       intros h Hh _; replace ((- (x + h) - - x) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact He |
       apply Hf; lra]]. }
  assert (Hneg'' : Riemann_integrable (fun u => f (- u)) (- a) 0).
  { apply continuity_implies_RiemannInt; [lra | intros x Hx;
      apply (continuity_pt_comp Ropp f x);
      [apply derivable_continuous_pt; exists (- 1); intros e He; exists (mkposreal 1 ltac:(lra));
       intros h Hh _; replace ((- (x + h) - - x) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact He |
       apply Hf; lra]]. }
  pose proof (RiemannInt_P26 Hneg Hpos pr) as Hch.
  assert (H1 : RiemannInt Hneg = RiemannInt Hneg')
    by (apply RiemannInt_P18; [lra | intros x _; replace ((- 1) * f (- x)) with (- f (- x)) by ring; rewrite Hodd; ring]).
  assert (Hsc : RiemannInt Hneg' = - RiemannInt Hneg'').
  { assert (H0 : Riemann_integrable (fun u => 0 + (- 1) * f (- u)) (- a) 0)
      by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact Hneg'']).
    pose proof (RiemannInt_P13 (RiemannInt_P14 (- a) 0 0) Hneg'' H0) as Hl.
    rewrite RiemannInt_P15 in Hl.
    replace (RiemannInt Hneg') with (RiemannInt H0)
      by (apply RiemannInt_P18; [lra | intros x _; ring]).
    unfold fct_cte in Hl; lra. }
  assert (H2 : RiemannInt Hneg'' = RiemannInt Hpos).
  { assert (Hgen : forall z, z = - 0 -> forall p : Riemann_integrable (fun u => f (- u)) (- a) z,
      RiemannInt p = RiemannInt Hpos)
      by (intros z -> p; exact (RiemannInt_reflect f 0 a p Hpos Ha (fun x Hx => Hf x ltac:(lra)))).
    exact (Hgen 0 ltac:(ring) Hneg''). }
  lra.
Qed.

Lemma bohr_cos_avg_bound : forall w T (pr : Riemann_integrable (fun t => cos (w * t)) (- T) T),
  w <> 0 -> 0 < T -> Rabs (/ (2 * T) * RiemannInt pr) <= / (Rabs w * T).
Proof.
  intros w T pr Hw HT.
  assert (Hder : forall x, derivable_pt_lim (fun t => sin (w * t) / w) x (cos (w * x))).
  { intro x.
    assert (Hl : derivable_pt_lim (fun t => w * t) x w).
    { intros e He; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
      replace ((w * (x + h) - w * x) / h - w) with 0 by (field; exact Hh); rewrite Rabs_R0; exact He. }
    assert (Hc := derivable_pt_lim_comp (fun t => w * t) sin x w (cos (w * x)) Hl (derivable_pt_lim_sin _)).
    eapply derivable_pt_lim_ext; [intro t; unfold Rdiv; rewrite Rmult_comm; reflexivity |].
    replace (cos (w * x)) with (/ w * (cos (w * x) * w)) by (field; exact Hw).
    exact (derivable_pt_lim_scal _ (/ w) x _ Hc). }
  rewrite (RiemannInt_ftc _ (fun t => sin (w * t) / w) (- T) T pr ltac:(lra)
             (fun x _ => continuity_pt_lin_cos w x) (fun x _ => Hder x)).
  rewrite Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
  assert (Hsin_bd : Rabs (sin (w * T) / w - sin (w * - T) / w) <= 2 / Rabs w).
  { replace (sin (w * T) / w - sin (w * - T) / w) with (2 * sin (w * T) / w)
      by (replace (w * - T) with (- (w * T)) by ring; rewrite sin_neg; field; exact Hw).
    unfold Rdiv; rewrite !Rabs_mult, Rabs_pos_eq by lra.
    pose proof (SIN_bound (w * T)); assert (Rabs (sin (w * T)) <= 1) by (apply Rabs_le; lra).
    rewrite Rabs_inv; assert (0 < / Rabs w) by (apply Rinv_0_lt_compat; apply Rabs_pos_lt; exact Hw); nra. }
  apply Rle_trans with (/ (2 * T) * (2 / Rabs w)); [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; lra | exact Hsin_bd] |].
  right; field; split; [lra | apply Rabs_no_R0; exact Hw].
Qed.

Lemma bohr_sin_int_zero : forall w T (pr : Riemann_integrable (fun t => sin (w * t)) (- T) T),
  0 <= T -> RiemannInt pr = 0.
Proof.
  intros w T pr HT.
  apply RiemannInt_odd; [exact HT |
    intro x; replace (w * - x) with (- (w * x)) by ring; apply sin_neg |
    intros x _; apply continuity_pt_lin_sin].
Qed.

Lemma RiemannInt_Rsum_nat : forall (f : nat -> R -> R) a b K
  (prs : forall k, Riemann_integrable (f k) a b)
  (pr_sum : Riemann_integrable (fun t => Rsum_nat (fun k => f k t) K) a b),
  a <= b ->
  (forall k, (k < K)%nat -> forall x, a <= x <= b -> continuity_pt (f k) x) ->
  RiemannInt pr_sum = Rsum_nat (fun k => RiemannInt (prs k)) K.
Proof.
  intros f a b K prs; revert f prs; induction K as [| k IH]; intros f prs pr_sum Hab Hcont; cbn [Rsum_nat].
  - transitivity (RiemannInt (RiemannInt_P14 a b 0));
      [exact (RiemannInt_P18 pr_sum (RiemannInt_P14 a b 0) Hab (fun _ _ => eq_refl)) |
       rewrite RiemannInt_P15; ring].
  - assert (Hcont_k : forall x, a <= x <= b -> continuity_pt (fun t => Rsum_nat (fun j => f j t) k) x).
    { clear IH pr_sum prs.
      assert (Hgen : forall m, (m <= S k)%nat -> forall x, a <= x <= b -> continuity_pt (fun t => Rsum_nat (fun j => f j t) m) x).
      { induction m as [| m' IHm]; intros Hm x Hx; cbn [Rsum_nat].
        - apply continuity_pt_const; unfold constant; intros; reflexivity.
        - apply continuity_pt_plus; [exact (IHm ltac:(lia) x Hx) | exact (Hcont m' ltac:(lia) x Hx)]. }
      exact (Hgen k (Nat.le_succ_diag_r k)). }
    assert (pr_k : Riemann_integrable (fun t => Rsum_nat (fun j => f j t) k) a b)
      by (apply continuity_implies_RiemannInt; [exact Hab | exact Hcont_k]).
    assert (pr_add : Riemann_integrable (fun t => Rsum_nat (fun j => f j t) k + 1 * f k t) a b)
      by (apply RiemannInt_P10; [exact pr_k | exact (prs k)]).
    transitivity (RiemannInt pr_add);
      [exact (RiemannInt_P18 pr_sum pr_add Hab (fun x _ => ltac:(cbn [Rsum_nat]; ring))) |].
    rewrite (RiemannInt_P13 pr_k (prs k) pr_add), Rmult_1_l.
    f_equal; exact (IH f prs pr_k Hab (fun j Hj => Hcont j ltac:(lia))).
Qed.

Lemma bohr_exp_mode_lim_0 : forall w : R,
  w <> 0 ->
  forall (pr_re : forall T, 0 < T -> Riemann_integrable (fun t => cos (w * t)) (- T) T)
         (pr_im : forall T, 0 < T -> Riemann_integrable (fun t => sin (w * t)) (- T) T),
  (forall eps, 0 < eps -> exists T0, 0 < T0 /\ forall T (HT : 0 < T), T0 <= T ->
    Rabs (/ (2 * T) * RiemannInt (pr_re T HT)) < eps) /\
  (forall T (HT : 0 < T), RiemannInt (pr_im T HT) = 0).
Proof.
  intros w Hw pr_re pr_im; split.
  - intros eps Heps.
    assert (Hw_pos : 0 < Rabs w) by (apply Rabs_pos_lt; exact Hw).
    exists (1 / (Rabs w * eps) + 1); split; [assert (0 < 1 / (Rabs w * eps)) by (apply Rdiv_lt_0_compat; nra); lra |].
    intros T HT_pos HT.
    eapply Rle_lt_trans; [exact (bohr_cos_avg_bound w T _ Hw HT_pos) |].
    apply Rmult_lt_reg_r with (Rabs w * T); [nra |].
    rewrite Rinv_l by nra.
    assert (1 / (Rabs w * eps) < T) by lra.
    apply Rmult_lt_compat_l with (r := Rabs w * eps) in H; [| nra].
    replace (Rabs w * eps * (1 / (Rabs w * eps))) with 1 in H by (field; split; lra); nra.
  - intros T HT; exact (bohr_sin_int_zero w T _ (Rlt_le _ _ HT)).
Qed.

Lemma continuity_bohr_L : forall M chi Hchi sg Hsg w,
  continuity (fun t => fst (c_mul (dirichlet_L_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (w * t)))) /\
  continuity (fun t => snd (c_mul (dirichlet_L_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (w * t)))).
Proof.
  intros M chi Hchi sg Hsg w.
  exact (continuity_c_mul_exp (dirichlet_L_val M chi Hchi sg Hsg) w
    (proj1 (dirichlet_L_val_continuous M chi Hchi sg Hsg))
    (proj1 (proj2 (dirichlet_L_val_continuous M chi Hchi sg Hsg)))).
Qed.

Lemma continuity_bohr_term : forall chi sg w k,
  continuity (fun t => fst (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)))) /\
  continuity (fun t => snd (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)))).
Proof.
  intros chi sg w k.
  destruct (continuity_dirichlet_term (cyl_decode (chi (S k))) (S k) sg) as [Hr Hi].
  exact (continuity_c_mul_exp (fun t => c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) w Hr Hi).
Qed.

Lemma continuity_cross_term : forall chi sg m n,
  continuity (fun t =>
    if Nat.eqb m n then 0
    else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, t)))
                    (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, t)))))).
Proof.
  intros chi sg m n.
  destruct (Nat.eqb m n); [intro x; apply continuity_pt_const; unfold constant; intros; reflexivity |].
  destruct (continuity_dirichlet_term (cyl_decode (chi (S m))) (S m) sg) as [Hm1 Hm2].
  destruct (continuity_dirichlet_term (cyl_decode (chi (S n))) (S n) sg) as [Hn1 Hn2].
  exact (continuity_c_mul_conj _ _ Hm1 Hm2 Hn1 Hn2).
Qed.

Lemma continuity_cross_sum : forall chi sg K,
  continuity (fun t => Rsum_nat (fun m => Rsum_nat (fun n =>
    if Nat.eqb m n then 0
    else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, t)))
                    (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, t)))))) K) K).
Proof.
  intros chi sg K.
  apply continuity_Rsum_nat; intros m _.
  apply continuity_Rsum_nat; intros n _.
  exact (continuity_cross_term chi sg m n).
Qed.

Theorem unbounded_bohr_fourier_extract_L : forall M chi Hchi sg Hsg (w : R),
  let f := fun t => c_mul (dirichlet_L_val M chi Hchi sg Hsg t) (c_exp_cyl 0 (w * t)) in
  let pr_re := fun T (HT : 0 < T) =>
    @continuity_implies_RiemannInt (fun t => fst (f t)) (- T) T ltac:(lra)
      (fun x _ => proj1 (continuity_bohr_L M chi Hchi sg Hsg w) x) in
  let pr_im := fun T (HT : 0 < T) =>
    @continuity_implies_RiemannInt (fun t => snd (f t)) (- T) T ltac:(lra)
      (fun x _ => proj2 (continuity_bohr_L M chi Hchi sg Hsg w) x) in
  let avg := fun T => match Rlt_dec 0 T with
                      | left HT => (/ (2 * T) * RiemannInt (pr_re T HT), / (2 * T) * RiemannInt (pr_im T HT))
                      | right _ => c_zero
                      end in
  (forall m : nat, (1 <= m)%nat -> w = ln (INR m) ->
    c_lim_inf avg (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0)))) /\
  ((forall n : nat, (1 <= n)%nat -> w <> ln (INR n)) ->
    c_lim_inf avg c_zero).
Proof.
  intros M chi Hchi sg Hsg w f pr_re pr_im avg.
  assert (Hmode_int : forall k (T : R), 0 < T ->
    let c := c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0)) in
    let w' := w - ln (INR (S k)) in
    let g := fun t => c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)) in
    forall (pg_re : Riemann_integrable (fun t => fst (g t)) (- T) T)
           (pg_im : Riemann_integrable (fun t => snd (g t)) (- T) T),
    (w' = 0 -> / (2 * T) * RiemannInt pg_re = fst c /\ / (2 * T) * RiemannInt pg_im = snd c) /\
    (w' <> 0 -> Rabs (/ (2 * T) * RiemannInt pg_re) <= Rabs (fst c) / (Rabs w' * T) /\
                Rabs (/ (2 * T) * RiemannInt pg_im) <= Rabs (snd c) / (Rabs w' * T))).
  { intros k T HT c w' g pg_re pg_im.
    assert (Hge : forall t, g t = c_mul c (c_exp_cyl 0 (w' * t))).
    { intro t; unfold g, c, w', nat_cpow_neg; rewrite c_mul_assoc, c_mul_assoc; f_equal.
      cbn [fst snd]; rewrite <- !c_exp_cyl_add; f_equal; try (unfold cline_add; ring). }
    assert (Hpcos : Riemann_integrable (fun t => cos (w' * t)) (- T) T)
      by (apply continuity_implies_RiemannInt; [lra | intros x _; apply continuity_pt_lin_cos]).
    assert (Hpsin : Riemann_integrable (fun t => sin (w' * t)) (- T) T)
      by (apply continuity_implies_RiemannInt; [lra | intros x _; apply continuity_pt_lin_sin]).
    assert (Hre_eq : RiemannInt pg_re = fst c * RiemannInt Hpcos - snd c * RiemannInt Hpsin).
    { assert (Hl1 : Riemann_integrable (fun t => 0 + fst c * cos (w' * t)) (- T) T)
        by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact Hpcos]).
      assert (Hl2 : Riemann_integrable (fun t => (0 + fst c * cos (w' * t)) + (- snd c) * sin (w' * t)) (- T) T)
        by (apply RiemannInt_P10; [exact Hl1 | exact Hpsin]).
      assert (Hpt : forall x, fst (g x) = 0 + fst c * cos (w' * x) + - snd c * sin (w' * x))
        by (intro x; rewrite Hge, c_exp_cyl_eval, exp_0, !Rmult_1_l; unfold c_mul; cbn [fst snd]; ring).
      transitivity (RiemannInt Hl2);
        [exact (RiemannInt_P18 pg_re Hl2 ltac:(lra) (fun x _ => Hpt x)) |].
      pose proof (RiemannInt_P13 Hl1 Hpsin Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 (- T) T 0) Hpcos Hl1) as HB; rewrite RiemannInt_P15 in HB; unfold fct_cte in *; lra. }
    assert (Him_eq : RiemannInt pg_im = fst c * RiemannInt Hpsin + snd c * RiemannInt Hpcos).
    { assert (Hl1 : Riemann_integrable (fun t => 0 + fst c * sin (w' * t)) (- T) T)
        by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact Hpsin]).
      assert (Hl2 : Riemann_integrable (fun t => (0 + fst c * sin (w' * t)) + snd c * cos (w' * t)) (- T) T)
        by (apply RiemannInt_P10; [exact Hl1 | exact Hpcos]).
      assert (Hpt : forall x, snd (g x) = 0 + fst c * sin (w' * x) + snd c * cos (w' * x))
        by (intro x; rewrite Hge, c_exp_cyl_eval, exp_0, !Rmult_1_l; unfold c_mul; cbn [fst snd]; ring).
      transitivity (RiemannInt Hl2);
        [exact (RiemannInt_P18 pg_im Hl2 ltac:(lra) (fun x _ => Hpt x)) |].
      pose proof (RiemannInt_P13 Hl1 Hpcos Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 (- T) T 0) Hpsin Hl1) as HB; rewrite RiemannInt_P15 in HB; unfold fct_cte in *; lra. }
    rewrite Hre_eq, Him_eq, (bohr_sin_int_zero w' T Hpsin ltac:(lra)), Rmult_0_r, Rmult_0_r.
    split; intro Hw'.
    - assert (H0 : RiemannInt Hpcos = 2 * T).
      { transitivity (RiemannInt (RiemannInt_P14 (- T) T 1));
          [exact (RiemannInt_P18 Hpcos (RiemannInt_P14 (- T) T 1) ltac:(lra) (fun x _ => ltac:(rewrite Hw', Rmult_0_l, cos_0; reflexivity))) |].
        rewrite RiemannInt_P15; ring. }
      rewrite H0; split; field; lra.
    - pose proof (bohr_cos_avg_bound w' T Hpcos Hw' HT) as Hb.
      split; [replace (/ (2 * T) * (fst c * RiemannInt Hpcos - 0)) with (fst c * (/ (2 * T) * RiemannInt Hpcos)) by ring;
              rewrite Rabs_mult; replace (Rabs (fst c) / (Rabs w' * T)) with (Rabs (fst c) * / (Rabs w' * T)) by reflexivity;
              apply Rmult_le_compat_l; [apply Rabs_pos | exact Hb] |
              replace (/ (2 * T) * (0 + snd c * RiemannInt Hpcos)) with (snd c * (/ (2 * T) * RiemannInt Hpcos)) by ring;
              rewrite Rabs_mult; replace (Rabs (snd c) / (Rabs w' * T)) with (Rabs (snd c) * / (Rabs w' * T)) by reflexivity;
              apply Rmult_le_compat_l; [apply Rabs_pos | exact Hb]]. }
  assert (Happrox_T : forall (tgt : C),
    (forall eps, 0 < eps ->
      exists K,
        (forall t, c_abs (c_sub (dirichlet_L_val M chi Hchi sg Hsg t)
                                (dirichlet_L_partial chi (sg, t) K)) < eps / 2) /\
        R_lim_inf (fun T => match Rlt_dec 0 T with
                            | left HT => / (2 * T) * Rsum_nat (fun k =>
                                RiemannInt (@continuity_implies_RiemannInt
                                  (fun t => fst (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t))))
                                  (- T) T ltac:(lra)
                                  (fun x _ => proj1 (continuity_bohr_term chi sg w k) x))) K
                            | right _ => 0
                            end) (fst tgt) /\
        R_lim_inf (fun T => match Rlt_dec 0 T with
                            | left HT => / (2 * T) * Rsum_nat (fun k =>
                                RiemannInt (@continuity_implies_RiemannInt
                                  (fun t => snd (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t))))
                                  (- T) T ltac:(lra)
                                  (fun x _ => proj2 (continuity_bohr_term chi sg w k) x))) K
                            | right _ => 0
                            end) (snd tgt)) ->
    c_lim_inf avg tgt).
  { intros tgt Hax; split; intros eps Heps; destruct (Hax eps Heps) as [K [Htail [Hr Hi]]].
    - destruct (Hr (eps / 2) ltac:(lra)) as [T0 [HT0 HTr]].
      exists T0; split; [exact HT0 | intros T HT].
      assert (HT_pos : 0 < T) by lra.
      unfold avg; destruct (Rlt_dec 0 T) as [HT' | Hno]; [| lra].
      specialize (HTr T HT); destruct (Rlt_dec 0 T) as [HT'' | Hno']; [| lra].
      set (fk := fun k t => fst (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)))).
      assert (Hfk_cont : forall k x, continuity_pt (fk k) x)
        by (intros k x; exact (proj1 (continuity_bohr_term chi sg w k) x)).
      assert (Hpr_sum : Riemann_integrable (fun t => Rsum_nat (fun k => fk k t) K) (- T) T).
      { apply continuity_implies_RiemannInt; [lra | intros x _].
        clear - Hfk_cont; induction K as [| k IH]; cbn [Rsum_nat];
          [apply continuity_pt_const; unfold constant; intros; reflexivity | apply continuity_pt_plus; [exact IH | apply Hfk_cont]]. }
      assert (Hsum_eq := RiemannInt_Rsum_nat fk (- T) T K
        (fun k => @continuity_implies_RiemannInt (fk k) (- T) T ltac:(lra) (fun x _ => Hfk_cont k x))
        Hpr_sum ltac:(lra) (fun k _ x _ => Hfk_cont k x)).
      assert (Hdiff_pr : Riemann_integrable (fun t => fst (f t) + (- 1) * Rsum_nat (fun k => fk k t) K) (- T) T)
        by (apply RiemannInt_P10; [exact (pr_re T HT') | exact Hpr_sum]).
      assert (Hdiff_eq : RiemannInt (pr_re T HT') - RiemannInt Hpr_sum = RiemannInt Hdiff_pr).
      { pose proof (RiemannInt_P13 (pr_re T HT') Hpr_sum Hdiff_pr); lra. }
      assert (Hdiff_bd : Rabs (/ (2 * T) * (RiemannInt (pr_re T HT') - RiemannInt Hpr_sum)) <= eps / 2).
      { rewrite Hdiff_eq, Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
        eapply Rle_trans; [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; lra |
          apply (RiemannInt_abs_le _ (- T) T (eps / 2) Hdiff_pr ltac:(lra))] | right; field; lra].
        - intros x _; apply continuity_pt_plus;
            [exact (proj1 (continuity_bohr_L M chi Hchi sg Hsg w) x) |
             apply continuity_pt_scal; exact (continuity_Rsum_nat fk K (fun k _ => Hfk_cont k) x)].
        - intros x _.
          replace (fst (f x) + (- 1) * Rsum_nat (fun k => fk k x) K)
            with (fst (c_mul (c_sub (dirichlet_L_val M chi Hchi sg Hsg x) (dirichlet_L_partial chi (sg, x) K)) (c_exp_cyl 0 (w * x)))).
          + eapply Rle_trans; [exact (proj1 (c_abs_components _)) |].
            rewrite c_abs_mul, c_exp_cyl_abs, exp_0, Rmult_1_r; left; exact (Htail x).
          + assert (Hlin : Rsum_nat (fun k => fk k x) K = fst (c_mul (dirichlet_L_partial chi (sg, x) K) (c_exp_cyl 0 (w * x)))).
            { unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
              clear - fk.
              induction K as [| k IH]; cbn [Rsum_nat c_sum]; [unfold c_mul, c_zero; cbn [fst snd]; ring |].
              rewrite IH; unfold fk; destruct (c_sum _ k), (c_mul (cyl_decode (chi (S k))) _), (c_exp_cyl 0 _);
                unfold c_add, c_mul; cbn [fst snd]; ring. }
            rewrite Hlin; unfold f; destruct (dirichlet_L_val M chi Hchi sg Hsg x), (dirichlet_L_partial chi (sg, x) K), (c_exp_cyl 0 _);
              unfold c_sub, c_mul; cbn [fst snd]; ring. }
      cbn [fst]; match type of HTr with Rabs (_ * ?s - _) < _ =>
        set (S := s) in HTr;
        assert (Hseq : RiemannInt Hpr_sum = S)
          by (rewrite Hsum_eq; apply Rsum_nat_ext; intros k _; apply RiemannInt_P5);
        rewrite Hseq in Hdiff_bd;
        replace (/ (2 * T) * RiemannInt (pr_re T HT') - fst tgt)
          with (/ (2 * T) * (RiemannInt (pr_re T HT') - S) + (/ (2 * T) * S - fst tgt)) by ring;
        eapply Rle_lt_trans; [apply Rabs_triang |];
        apply Rlt_le_trans with (eps / 2 + eps / 2); [exact (Rplus_le_lt_compat _ _ _ _ Hdiff_bd HTr) | lra]
      end.
    - destruct (Hi (eps / 2) ltac:(lra)) as [T0 [HT0 HTr]].
      exists T0; split; [exact HT0 | intros T HT].
      assert (HT_pos : 0 < T) by lra.
      unfold avg; destruct (Rlt_dec 0 T) as [HT' | Hno]; [| lra].
      specialize (HTr T HT); destruct (Rlt_dec 0 T) as [HT'' | Hno']; [| lra].
      set (fk := fun k t => snd (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t)))).
      assert (Hfk_cont : forall k x, continuity_pt (fk k) x)
        by (intros k x; exact (proj2 (continuity_bohr_term chi sg w k) x)).
      assert (Hpr_sum : Riemann_integrable (fun t => Rsum_nat (fun k => fk k t) K) (- T) T).
      { apply continuity_implies_RiemannInt; [lra | intros x _].
        clear - Hfk_cont; induction K as [| k IH]; cbn [Rsum_nat];
          [apply continuity_pt_const; unfold constant; intros; reflexivity | apply continuity_pt_plus; [exact IH | apply Hfk_cont]]. }
      assert (Hsum_eq := RiemannInt_Rsum_nat fk (- T) T K
        (fun k => @continuity_implies_RiemannInt (fk k) (- T) T ltac:(lra) (fun x _ => Hfk_cont k x))
        Hpr_sum ltac:(lra) (fun k _ x _ => Hfk_cont k x)).
      assert (Hdiff_pr : Riemann_integrable (fun t => snd (f t) + (- 1) * Rsum_nat (fun k => fk k t) K) (- T) T)
        by (apply RiemannInt_P10; [exact (pr_im T HT') | exact Hpr_sum]).
      assert (Hdiff_eq : RiemannInt (pr_im T HT') - RiemannInt Hpr_sum = RiemannInt Hdiff_pr).
      { pose proof (RiemannInt_P13 (pr_im T HT') Hpr_sum Hdiff_pr); lra. }
      assert (Hdiff_bd : Rabs (/ (2 * T) * (RiemannInt (pr_im T HT') - RiemannInt Hpr_sum)) <= eps / 2).
      { rewrite Hdiff_eq, Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
        eapply Rle_trans; [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; lra |
          apply (RiemannInt_abs_le _ (- T) T (eps / 2) Hdiff_pr ltac:(lra))] | right; field; lra].
        - intros x _; apply continuity_pt_plus;
            [exact (proj2 (continuity_bohr_L M chi Hchi sg Hsg w) x) |
             apply continuity_pt_scal; exact (continuity_Rsum_nat fk K (fun k _ => Hfk_cont k) x)].
        - intros x _.
          replace (snd (f x) + (- 1) * Rsum_nat (fun k => fk k x) K)
            with (snd (c_mul (c_sub (dirichlet_L_val M chi Hchi sg Hsg x) (dirichlet_L_partial chi (sg, x) K)) (c_exp_cyl 0 (w * x)))).
          + eapply Rle_trans; [exact (proj1 (proj2 (c_abs_components _))) |].
            rewrite c_abs_mul, c_exp_cyl_abs, exp_0, Rmult_1_r; left; exact (Htail x).
          + assert (Hlin : Rsum_nat (fun k => fk k x) K = snd (c_mul (dirichlet_L_partial chi (sg, x) K) (c_exp_cyl 0 (w * x)))).
            { unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
              clear - fk.
              induction K as [| k IH]; cbn [Rsum_nat c_sum]; [unfold c_mul, c_zero; cbn [fst snd]; ring |].
              rewrite IH; unfold fk; destruct (c_sum _ k), (c_mul (cyl_decode (chi (S k))) _), (c_exp_cyl 0 _);
                unfold c_add, c_mul; cbn [fst snd]; ring. }
            rewrite Hlin; unfold f; destruct (dirichlet_L_val M chi Hchi sg Hsg x), (dirichlet_L_partial chi (sg, x) K), (c_exp_cyl 0 _);
              unfold c_sub, c_mul; cbn [fst snd]; ring. }
      match type of HTr with Rabs (_ * ?s - _) < _ =>
        set (S := s) in HTr;
        assert (Hseq : RiemannInt Hpr_sum = S)
          by (rewrite Hsum_eq; apply Rsum_nat_ext; intros k _; apply RiemannInt_P5);
        rewrite Hseq in Hdiff_bd;
        cbn [snd];
        replace (/ (2 * T) * RiemannInt (pr_im T HT') - snd tgt)
          with (/ (2 * T) * (RiemannInt (pr_im T HT') - S) + (/ (2 * T) * S - snd tgt)) by ring;
        eapply Rle_lt_trans; [apply Rabs_triang |];
        apply Rlt_le_trans with (eps / 2 + eps / 2); [exact (Rplus_le_lt_compat _ _ _ _ Hdiff_bd HTr) | lra]
      end. }
  assert (Hsum_lim : forall K,
    let cre := fun k => if Req_EM_T w (ln (INR (S k))) then fst (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))) else 0 in
    let cim := fun k => if Req_EM_T w (ln (INR (S k))) then snd (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))) else 0 in
    R_lim_inf (fun T => match Rlt_dec 0 T with
      | left HT => / (2 * T) * Rsum_nat (fun k =>
          RiemannInt (@continuity_implies_RiemannInt
            (fun t => fst (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t))))
            (- T) T ltac:(lra)
            (fun x _ => proj1 (continuity_bohr_term chi sg w k) x))) K
      | right _ => 0 end) (Rsum_nat cre K) /\
    R_lim_inf (fun T => match Rlt_dec 0 T with
      | left HT => / (2 * T) * Rsum_nat (fun k =>
          RiemannInt (@continuity_implies_RiemannInt
            (fun t => snd (c_mul (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t))) (c_exp_cyl 0 (w * t))))
            (- T) T ltac:(lra)
            (fun x _ => proj2 (continuity_bohr_term chi sg w k) x))) K
      | right _ => 0 end) (Rsum_nat cim K)).
  { intro K; induction K as [| k [IHr IHi]].
    { split; (intros eps Heps; exists 1; split;
        [lra | intros T HT; destruct (Rlt_dec 0 T); cbn [Rsum_nat]; rewrite ?Rmult_0_r, Rminus_0_r, Rabs_R0; exact Heps]). }
    split; intros eps Heps.
    - destruct (IHr (eps / 2) ltac:(lra)) as [T1 [HT1 H1]].
      set (c := c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))).
      destruct (Req_EM_T w (ln (INR (S k)))) as [Heq | Hne].
      + exists T1; split; [exact HT1 | intros T HT].
        specialize (H1 T HT); destruct (Rlt_dec 0 T) as [HT' |]; [| lra].
        set (pr_rk := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => proj1 (continuity_bohr_term chi sg w k) x)).
        set (pr_ik := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => proj2 (continuity_bohr_term chi sg w k) x)).
        pose proof (proj1 (Hmode_int k T HT' pr_rk pr_ik) ltac:(lra)) as [Hmr _].
        cbn [Rsum_nat]; rewrite Rmult_plus_distr_l.
        destruct (Req_EM_T w (ln (INR (S k)))); [| contradiction].
        match goal with |- Rabs (?A + / (2 * T) * RiemannInt ?p - (?B + ?C)) < _ =>
          rewrite (RiemannInt_P5 p pr_rk), Hmr;
          match type of H1 with Rabs (?A1 - ?B1) < _ =>
            replace A with A1 by (f_equal; apply Rsum_nat_ext; intros j _; apply RiemannInt_P5);
            replace (A1 + C - (B + C)) with (A1 - B1) by ring;
            eapply Rlt_trans; [exact H1 | lra]
          end
        end.
      + assert (Hw' : w - ln (INR (S k)) <> 0) by lra.
        set (B := Rabs (fst c) / Rabs (w - ln (INR (S k)))).
        exists (Rmax T1 (2 * B / eps + 1)); split; [pose proof (Rmax_l T1 (2 * B / eps + 1)); lra |].
        intros T HT.
        assert (HT1' : T1 <= T) by (pose proof (Rmax_l T1 (2 * B / eps + 1)); lra).
        assert (HT2' : 2 * B / eps + 1 <= T) by (pose proof (Rmax_r T1 (2 * B / eps + 1)); lra).
        specialize (H1 T HT1'); destruct (Rlt_dec 0 T) as [HT' |]; [| lra].
        set (pr_rk := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => proj1 (continuity_bohr_term chi sg w k) x)).
        set (pr_ik := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => proj2 (continuity_bohr_term chi sg w k) x)).
        pose proof (proj2 (Hmode_int k T HT' pr_rk pr_ik) Hw') as [Hmr _].
        assert (Hbd_lt : Rabs (fst c) / (Rabs (w - ln (INR (S k))) * T) < eps / 2).
        { assert (HB_nn : 0 <= B) by (unfold B; apply Rdiv_nonneg_local; [apply Rabs_pos | apply Rabs_pos]).
          replace (Rabs (fst c) / (Rabs (w - ln (INR (S k))) * T)) with (B / T) by (unfold B; field; split; [lra | apply Rabs_no_R0; exact Hw']).
          apply Rmult_lt_reg_r with T; [exact HT' |].
          unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
          assert (2 * B / eps < T) by lra.
          apply Rmult_lt_compat_l with (r := eps / 2) in H; [| lra].
          replace (eps / 2 * (2 * B / eps)) with B in H by (field; lra); lra. }
        cbn [Rsum_nat]; rewrite Rmult_plus_distr_l.
        destruct (Req_EM_T w (ln (INR (S k)))); [contradiction |].
        rewrite Rplus_0_r.
        match goal with |- Rabs (?A + / (2 * T) * RiemannInt ?p - ?B) < _ =>
          rewrite (RiemannInt_P5 p pr_rk);
          match type of H1 with Rabs (?A1 - ?B1) < _ =>
            replace A with A1 by (f_equal; apply Rsum_nat_ext; intros j _; apply RiemannInt_P5);
            replace (A1 + / (2 * T) * RiemannInt pr_rk - B) with ((A1 - B1) + / (2 * T) * RiemannInt pr_rk) by ring;
            eapply Rle_lt_trans; [apply Rabs_triang |
              apply Rlt_le_trans with (eps / 2 + eps / 2);
              [exact (Rplus_lt_compat _ _ _ _ H1 (Rle_lt_trans _ _ _ Hmr Hbd_lt)) | lra]]
          end
        end.
    - destruct (IHi (eps / 2) ltac:(lra)) as [T1 [HT1 H1]].
      set (c := c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))).
      destruct (Req_EM_T w (ln (INR (S k)))) as [Heq | Hne].
      + exists T1; split; [exact HT1 | intros T HT].
        specialize (H1 T HT); destruct (Rlt_dec 0 T) as [HT' |]; [| lra].
        set (pr_rk := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => proj1 (continuity_bohr_term chi sg w k) x)).
        set (pr_ik := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => proj2 (continuity_bohr_term chi sg w k) x)).
        pose proof (proj1 (Hmode_int k T HT' pr_rk pr_ik) ltac:(lra)) as [_ Hmi].
        cbn [Rsum_nat]; rewrite Rmult_plus_distr_l.
        destruct (Req_EM_T w (ln (INR (S k)))); [| contradiction].
        match goal with |- Rabs (?A + / (2 * T) * RiemannInt ?p - (?B + ?C)) < _ =>
          rewrite (RiemannInt_P5 p pr_ik), Hmi;
          match type of H1 with Rabs (?A1 - ?B1) < _ =>
            replace A with A1 by (f_equal; apply Rsum_nat_ext; intros j _; apply RiemannInt_P5);
            replace (A1 + C - (B + C)) with (A1 - B1) by ring;
            eapply Rlt_trans; [exact H1 | lra]
          end
        end.
      + assert (Hw' : w - ln (INR (S k)) <> 0) by lra.
        set (B := Rabs (snd c) / Rabs (w - ln (INR (S k)))).
        exists (Rmax T1 (2 * B / eps + 1)); split; [pose proof (Rmax_l T1 (2 * B / eps + 1)); lra |].
        intros T HT.
        assert (HT1' : T1 <= T) by (pose proof (Rmax_l T1 (2 * B / eps + 1)); lra).
        assert (HT2' : 2 * B / eps + 1 <= T) by (pose proof (Rmax_r T1 (2 * B / eps + 1)); lra).
        specialize (H1 T HT1'); destruct (Rlt_dec 0 T) as [HT' |]; [| lra].
        set (pr_rk := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => proj1 (continuity_bohr_term chi sg w k) x)).
        set (pr_ik := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => proj2 (continuity_bohr_term chi sg w k) x)).
        pose proof (proj2 (Hmode_int k T HT' pr_rk pr_ik) Hw') as [_ Hmi].
        assert (Hbd_lt : Rabs (snd c) / (Rabs (w - ln (INR (S k))) * T) < eps / 2).
        { assert (HB_nn : 0 <= B) by (unfold B; apply Rdiv_nonneg_local; [apply Rabs_pos | apply Rabs_pos]).
          replace (Rabs (snd c) / (Rabs (w - ln (INR (S k))) * T)) with (B / T) by (unfold B; field; split; [lra | apply Rabs_no_R0; exact Hw']).
          apply Rmult_lt_reg_r with T; [exact HT' |].
          unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
          assert (2 * B / eps < T) by lra.
          apply Rmult_lt_compat_l with (r := eps / 2) in H; [| lra].
          replace (eps / 2 * (2 * B / eps)) with B in H by (field; lra); lra. }
        cbn [Rsum_nat]; rewrite Rmult_plus_distr_l.
        destruct (Req_EM_T w (ln (INR (S k)))); [contradiction |].
        rewrite Rplus_0_r.
        match goal with |- Rabs (?A + / (2 * T) * RiemannInt ?p - ?B) < _ =>
          rewrite (RiemannInt_P5 p pr_ik);
          match type of H1 with Rabs (?A1 - ?B1) < _ =>
            replace A with A1 by (f_equal; apply Rsum_nat_ext; intros j _; apply RiemannInt_P5);
            replace (A1 + / (2 * T) * RiemannInt pr_ik - B) with ((A1 - B1) + / (2 * T) * RiemannInt pr_ik) by ring;
            eapply Rle_lt_trans; [apply Rabs_triang |
              apply Rlt_le_trans with (eps / 2 + eps / 2);
              [exact (Rplus_lt_compat _ _ _ _ H1 (Rle_lt_trans _ _ _ Hmi Hbd_lt)) | lra]]
          end
        end. }
  split.
  - intros m Hm ->.
    apply Happrox_T; intros eps Heps.
    destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
    set (K := Nat.max N0 m).
    exists K; split; [intro t; exact (HN0 K (Nat.le_max_l _ _) t) |].
    assert (Hln_inj : forall k, ln (INR m) = ln (INR (S k)) <-> S k = m).
    { intro k; split; intro H;
        [assert (INR m = INR (S k)) by (rewrite <- (exp_ln (INR m)), H, exp_ln; [reflexivity | apply lt_0_INR; lia | apply lt_0_INR; lia]);
         symmetry; exact (INR_eq _ _ H0) | rewrite H; reflexivity]. }
    assert (Hpick_r : Rsum_nat (fun k => if Req_EM_T (ln (INR m)) (ln (INR (S k))) then fst (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))) else 0) K =
                      fst (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0)))).
    { assert (Hgen : forall K0, Rsum_nat (fun k => if Req_EM_T (ln (INR m)) (ln (INR (S k))) then fst (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))) else 0) K0 =
        if Nat.ltb (m - 1)%nat K0 then fst (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0))) else 0).
      { induction K0 as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
        rewrite IH; destruct (Req_EM_T (ln (INR m)) (ln (INR (S k)))) as [Heq | Hne].
        - apply Hln_inj in Heq; assert (k = (m - 1)%nat) by lia; subst k.
          replace (Nat.ltb (m - 1)%nat (m - 1)%nat) with false by (symmetry; apply Nat.ltb_irrefl).
          replace (Nat.ltb (m - 1)%nat (S (m - 1)%nat)) with true by (symmetry; apply Nat.ltb_lt; lia).
          rewrite Heq; ring.
        - assert (k <> (m - 1)%nat) by (intro; apply Hne, Hln_inj; lia).
          destruct (Nat.ltb_spec (m - 1)%nat k); destruct (Nat.ltb_spec (m - 1)%nat (S k)); try lia; ring. }
      rewrite Hgen, (proj2 (Nat.ltb_lt (m - 1)%nat K) ltac:(unfold K; lia)); reflexivity. }
    assert (Hpick_i : Rsum_nat (fun k => if Req_EM_T (ln (INR m)) (ln (INR (S k))) then snd (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))) else 0) K =
                      snd (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0)))).
    { assert (Hgen : forall K0, Rsum_nat (fun k => if Req_EM_T (ln (INR m)) (ln (INR (S k))) then snd (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))) else 0) K0 =
        if Nat.ltb (m - 1)%nat K0 then snd (c_mul (cyl_decode (chi m)) (nat_cpow_neg m (sg, 0))) else 0).
      { induction K0 as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
        rewrite IH; destruct (Req_EM_T (ln (INR m)) (ln (INR (S k)))) as [Heq | Hne].
        - apply Hln_inj in Heq; assert (k = (m - 1)%nat) by lia; subst k.
          replace (Nat.ltb (m - 1)%nat (m - 1)%nat) with false by (symmetry; apply Nat.ltb_irrefl).
          replace (Nat.ltb (m - 1)%nat (S (m - 1)%nat)) with true by (symmetry; apply Nat.ltb_lt; lia).
          rewrite Heq; ring.
        - assert (k <> (m - 1)%nat) by (intro; apply Hne, Hln_inj; lia).
          destruct (Nat.ltb_spec (m - 1)%nat k); destruct (Nat.ltb_spec (m - 1)%nat (S k)); try lia; ring. }
      rewrite Hgen, (proj2 (Nat.ltb_lt (m - 1)%nat K) ltac:(unfold K; lia)); reflexivity. }
    pose proof (Hsum_lim K) as [Hr Hi]; rewrite Hpick_r in Hr; rewrite Hpick_i in Hi; exact (conj Hr Hi).
  - intro Hmiss; apply Happrox_T; intros eps Heps.
    destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) (eps / 2) ltac:(lra)) as [N0 HN0].
    exists N0; split; [intro t; exact (HN0 N0 (le_n N0) t) |].
    assert (Hzr : Rsum_nat (fun k => if Req_EM_T w (ln (INR (S k))) then fst (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))) else 0) N0 = 0).
    { clear - Hmiss; induction N0 as [| k IH]; cbn [Rsum_nat]; [ring |].
      rewrite IH; destruct (Req_EM_T w (ln (INR (S k)))) as [Heq | _]; [exfalso; exact (Hmiss (S k) ltac:(lia) Heq) | ring]. }
    assert (Hzi : Rsum_nat (fun k => if Req_EM_T w (ln (INR (S k))) then snd (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, 0))) else 0) N0 = 0).
    { clear - Hmiss; induction N0 as [| k IH]; cbn [Rsum_nat]; [ring |].
      rewrite IH; destruct (Req_EM_T w (ln (INR (S k)))) as [Heq | _]; [exfalso; exact (Hmiss (S k) ltac:(lia) Heq) | ring]. }
    pose proof (Hsum_lim N0) as [Hr Hi]; rewrite Hzr in Hr; rewrite Hzi in Hi; exact (conj Hr Hi).
Qed.

Theorem unbounded_bohr_parseval_L : forall M chi Hchi sg Hsg,
  let pr_n := fun T (HT : 0 < T) =>
    @continuity_implies_RiemannInt (fun t => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg t))
      (- T) T ltac:(lra)
      (fun x _ => proj2 (proj2 (dirichlet_L_val_continuous M chi Hchi sg Hsg)) x) in
  let avg := fun T => match Rlt_dec 0 T with
                      | left HT => / (2 * T) * RiemannInt (pr_n T HT)
                      | right _ => 0
                      end in
  R_lim_inf avg (dirichlet_L_parseval_energy M chi Hchi sg Hsg).
Proof.
  intros M chi Hchi sg Hsg pr_n avg.
  set (E := dirichlet_L_parseval_energy M chi Hchi sg Hsg).
  set (P := pseries_val sg Hsg).
  assert (Hbd_L := proj2 (dirichlet_L_uniform_bound M chi Hchi sg Hsg)).
  assert (Hbd_K := proj1 (dirichlet_L_uniform_bound M chi Hchi sg Hsg)).
  assert (HP_nn : 0 <= P) by (pose proof (Hbd_L 0) as H0; fold P in H0; pose proof (c_abs_nonneg (dirichlet_L_val M chi Hchi sg Hsg 0)); lra).
  assert (Hnorm2_diff : forall a b, c_abs a <= P -> c_abs b <= P ->
    Rabs (c_norm2 a - c_norm2 b) <= 2 * P * c_abs (c_sub a b)).
  { intros a b Ha Hb; rewrite <- !c_abs_sq.
    replace (c_abs a * c_abs a - c_abs b * c_abs b) with ((c_abs a + c_abs b) * (c_abs a - c_abs b)) by ring.
    rewrite Rabs_mult, Rabs_pos_eq by (pose proof (c_abs_nonneg a); pose proof (c_abs_nonneg b); lra).
    assert (Hrev : Rabs (c_abs a - c_abs b) <= c_abs (c_sub a b)).
    { apply Rabs_le; split;
        [pose proof (c_abs_triang a (c_sub b a)); replace (c_add a (c_sub b a)) with b in H by (destruct a, b; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring);
         replace (c_abs (c_sub b a)) with (c_abs (c_sub a b)) in H by (destruct a, b; unfold c_abs, c_norm2, c_sub; cbn [fst snd]; f_equal; ring); lra |
         pose proof (c_abs_triang b (c_sub a b)); replace (c_add b (c_sub a b)) with a in H by (destruct a, b; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring); lra]. }
    pose proof (c_abs_nonneg a); pose proof (c_abs_nonneg b);
    apply Rmult_le_compat; [lra | apply Rabs_pos | lra | exact Hrev]. }
  intros eps Heps.
  destruct (proj2 (dirichlet_L_uniform_tail M chi Hchi sg Hsg) (eps / (6 * (P + 1))) ltac:(apply Rdiv_lt_0_compat; lra)) as [N1 HN1].
  destruct (dirichlet_L_parseval_energy_spec M chi Hchi sg Hsg (eps / 3) ltac:(lra)) as [N2 HN2].
  set (K := Nat.max N1 N2).
  set (EK := Rsum_nat (fun k => c_norm2 (cyl_decode (chi (S k))) * radial_decay (2 * sg) k) K).
  assert (Hcross_bd : forall T (HT : 0 < T),
    let cross := fun m n t =>
      if Nat.eqb m n then 0
      else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, t)))
                      (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, t))))) in
    Rabs (/ (2 * T) * RiemannInt (@continuity_implies_RiemannInt
      (fun t => Rsum_nat (fun m => Rsum_nat (fun n => cross m n t) K) K) (- T) T ltac:(lra)
      (fun x _ => continuity_cross_sum chi sg K x))) <=
    Rsum_nat (fun m => Rsum_nat (fun n =>
      if Nat.eqb m n then 0
      else c_abs (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))) *
           c_abs (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))) /
           (Rabs (ln (INR (S n)) - ln (INR (S m))) * T)) K) K).
  { intros T HT cross.
    set (pair_bd := fun m n =>
      if Nat.eqb m n then 0
      else c_abs (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))) *
           c_abs (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))) /
           (Rabs (ln (INR (S n)) - ln (INR (S m))) * T)).
    assert (Hone : forall m n (pr : Riemann_integrable (cross m n) (- T) T),
      Rabs (/ (2 * T) * RiemannInt pr) <= pair_bd m n).
    { intros m n pr; unfold pair_bd.
      destruct (Nat.eqb_spec m n) as [-> | Hne].
      - assert (Hz : RiemannInt pr = 0).
        { transitivity (RiemannInt (RiemannInt_P14 (- T) T 0));
            [exact (RiemannInt_P18 pr (RiemannInt_P14 (- T) T 0) ltac:(lra) (fun x _ => ltac:(unfold cross; rewrite Nat.eqb_refl; reflexivity))) |
             rewrite RiemannInt_P15; ring]. }
        rewrite Hz, Rmult_0_r, Rabs_R0; lra.
      - set (w := ln (INR (S n)) - ln (INR (S m))).
        assert (Hw : w <> 0).
        { intro Heq; apply Hne; assert (INR (S n) = INR (S m))
            by (rewrite <- (exp_ln (INR (S n))), <- (exp_ln (INR (S m))); [f_equal; unfold w in Heq; lra | apply lt_0_INR; lia | apply lt_0_INR; lia]).
          symmetry; pose proof (INR_eq _ _ H); lia. }
        set (cm := c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))).
        set (cn := c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))).
        set (d := c_mul cm (c_conj cn)).
        assert (Hpcos : Riemann_integrable (fun t => cos (w * t)) (- T) T)
          by (apply continuity_implies_RiemannInt; [lra | intros x _; apply continuity_pt_lin_cos]).
        assert (Hpsin : Riemann_integrable (fun t => sin (w * t)) (- T) T)
          by (apply continuity_implies_RiemannInt; [lra | intros x _; apply continuity_pt_lin_sin]).
        assert (Hrew : forall t, fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, t)))
                                           (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, t))))) =
                                 fst d * cos (w * t) - snd d * sin (w * t)).
        { intro t; unfold d, cm, cn, w, nat_cpow_neg; rewrite !c_exp_cyl_eval.
          destruct (cyl_decode (chi (S m))), (cyl_decode (chi (S n))); unfold c_mul, c_conj; cbn [fst snd].
          replace (- 0 * ln (INR (S m))) with 0 by ring; replace (- 0 * ln (INR (S n))) with 0 by ring.
          rewrite !cos_0, !sin_0.
          replace ((ln (INR (S n)) - ln (INR (S m))) * t) with (- t * ln (INR (S m)) - (- t * ln (INR (S n)))) by ring.
          rewrite cos_minus, sin_minus; ring. }
        assert (Hl1 : Riemann_integrable (fun t => 0 + fst d * cos (w * t)) (- T) T)
          by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact Hpcos]).
        assert (Hl2 : Riemann_integrable (fun t => (0 + fst d * cos (w * t)) + (- snd d) * sin (w * t)) (- T) T)
          by (apply RiemannInt_P10; [exact Hl1 | exact Hpsin]).
        assert (Hpr_eq : RiemannInt pr = RiemannInt Hl2)
          by exact (RiemannInt_P18 pr Hl2 ltac:(lra) (fun x _ => ltac:(unfold cross; rewrite (proj2 (Nat.eqb_neq m n) Hne), Hrew; ring))).
        rewrite Hpr_eq.
        pose proof (RiemannInt_P13 Hl1 Hpsin Hl2) as HA; pose proof (RiemannInt_P13 (RiemannInt_P14 (- T) T 0) Hpcos Hl1) as HB; rewrite RiemannInt_P15 in HB; unfold fct_cte in *.
        rewrite HA, HB.
        rewrite (bohr_sin_int_zero w T Hpsin ltac:(lra)).
        replace (/ (2 * T) * (0 * (T - - T) + fst d * RiemannInt Hpcos + - snd d * 0))
          with (fst d * (/ (2 * T) * RiemannInt Hpcos)) by ring.
        rewrite Rabs_mult.
        eapply Rle_trans; [apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact (proj1 (c_abs_components d)) | exact (bohr_cos_avg_bound w T Hpcos Hw HT)] |].
        assert (Hd_abs : c_abs d = c_abs cm * c_abs cn).
        { unfold d; rewrite c_abs_mul; f_equal; destruct cn; unfold c_abs, c_norm2, c_conj; cbn [fst snd]; f_equal; ring. }
        rewrite Hd_abs; unfold Rdiv; right; ring. }
    assert (Hcross_cont : forall m n x, continuity_pt (cross m n) x)
      by (intros m n x; exact (continuity_cross_term chi sg m n x)).
    assert (Hrow_bd : forall m (pr_row : Riemann_integrable (fun t => Rsum_nat (fun n => cross m n t) K) (- T) T),
      Rabs (/ (2 * T) * RiemannInt pr_row) <= Rsum_nat (fun n => pair_bd m n) K).
    { intros m pr_row.
      rewrite (RiemannInt_Rsum_nat (cross m) (- T) T K
        (fun n => @continuity_implies_RiemannInt (cross m n) (- T) T ltac:(lra) (fun x _ => Hcross_cont m n x))
        pr_row ltac:(lra) (fun n _ x _ => Hcross_cont m n x)).
      clear - Hone; induction K as [| n IH]; cbn [Rsum_nat]; [rewrite Rmult_0_r, Rabs_R0; lra |].
      rewrite Rmult_plus_distr_l; eapply Rle_trans; [apply Rabs_triang |].
      match goal with |- _ + Rabs (/ (2 * T) * RiemannInt ?p) <= _ => pose proof (Hone m n p); lra end. }
    set (pr_outer := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => continuity_cross_sum chi sg K x)).
    assert (Houter := RiemannInt_Rsum_nat (fun m t => Rsum_nat (fun n => cross m n t) K) (- T) T K
      (fun m => @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => continuity_Rsum_nat (cross m) K (fun n _ => Hcross_cont m n) x))
      pr_outer ltac:(lra)
      (fun m _ x _ => continuity_Rsum_nat (cross m) K (fun n _ => Hcross_cont m n) x)).
    match goal with |- Rabs (_ * RiemannInt ?p) <= _ => rewrite (RiemannInt_P5 p pr_outer), Houter end.
    assert (Hgen_out : forall K0,
      Rabs (/ (2 * T) * Rsum_nat (fun k => RiemannInt (@continuity_implies_RiemannInt (fun t => Rsum_nat (fun n => cross k n t) K) (- T) T ltac:(lra) (fun x _ => continuity_Rsum_nat (cross k) K (fun n _ => Hcross_cont k n) x))) K0) <=
      Rsum_nat (fun m => Rsum_nat (fun n => pair_bd m n) K) K0).
    { intro K0; induction K0 as [| m IH]; cbn [Rsum_nat]; [rewrite Rmult_0_r, Rabs_R0; lra |].
      rewrite Rmult_plus_distr_l; eapply Rle_trans; [apply Rabs_triang |].
      match goal with |- _ + Rabs (/ (2 * T) * RiemannInt ?p) <= _ => pose proof (Hrow_bd m p); lra end. }
    exact (Hgen_out K). }
  set (C := Rsum_nat (fun m => Rsum_nat (fun n =>
    if Nat.eqb m n then 0
    else c_abs (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))) *
         c_abs (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))) /
         Rabs (ln (INR (S n)) - ln (INR (S m)))) K) K).
  assert (HC_nn : 0 <= C).
  { unfold C.
    assert (Hgen : forall K0,
      0 <= Rsum_nat (fun m => Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else c_abs (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))) *
             c_abs (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))) /
             Rabs (ln (INR (S n)) - ln (INR (S m)))) K) K0).
    { intro K0; induction K0 as [| m IH]; cbn [Rsum_nat]; [lra |].
      assert (Hr : forall K1, 0 <= Rsum_nat (fun n =>
        if Nat.eqb m n then 0
        else c_abs (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))) *
             c_abs (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))) /
             Rabs (ln (INR (S n)) - ln (INR (S m)))) K1).
      { intro K1; induction K1 as [| n IHn]; cbn [Rsum_nat]; [lra |].
        destruct (Nat.eqb_spec m n); [lra |].
        assert (0 <= c_abs (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))) *
                     c_abs (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))) /
                     Rabs (ln (INR (S n)) - ln (INR (S m))))
          by (apply Rdiv_nonneg_local; [apply Rmult_le_pos; apply c_abs_nonneg | apply Rabs_pos]).
        lra. }
      pose proof (Hr K); lra. }
    exact (Hgen K). }
  exists (3 * C / eps + 1); split; [assert (0 <= 3 * C / eps) by (apply Rdiv_nonneg_local; lra); lra |].
  intros T HT.
  assert (HT_pos : 0 < T) by (assert (0 <= 3 * C / eps) by (apply Rdiv_nonneg_local; lra); lra).
  unfold avg; destruct (Rlt_dec 0 T) as [HT' |]; [| lra].
  assert (Hpk_cont : forall x, continuity_pt (fun t => c_norm2 (dirichlet_L_partial chi (sg, t) K)) x).
  { intro x; unfold c_norm2; destruct (dirichlet_L_partial_continuous chi sg K) as [Hr Hi];
      apply continuity_pt_plus; [apply continuity_pt_mult; apply Hr | apply continuity_pt_mult; apply Hi]. }
  set (pr_k := @continuity_implies_RiemannInt (fun t => c_norm2 (dirichlet_L_partial chi (sg, t) K)) (- T) T ltac:(lra) (fun x _ => Hpk_cont x)).
  assert (Hdiff_pr : Riemann_integrable (fun t => c_norm2 (dirichlet_L_val M chi Hchi sg Hsg t) + (- 1) * c_norm2 (dirichlet_L_partial chi (sg, t) K)) (- T) T)
    by (apply RiemannInt_P10; [exact (pr_n T HT') | exact pr_k]).
  assert (Hdiff1 : Rabs (/ (2 * T) * (RiemannInt (pr_n T HT') - RiemannInt pr_k)) <= eps / 3).
  { replace (RiemannInt (pr_n T HT') - RiemannInt pr_k) with (RiemannInt Hdiff_pr)
      by (pose proof (RiemannInt_P13 (pr_n T HT') pr_k Hdiff_pr); lra).
    rewrite Rabs_mult, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
    eapply Rle_trans; [apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; lra |
      apply (RiemannInt_abs_le _ (- T) T (eps / 3) Hdiff_pr ltac:(lra))] | right; field; lra].
    - intros x _; apply continuity_pt_plus; [exact (proj2 (proj2 (dirichlet_L_val_continuous M chi Hchi sg Hsg)) x) | apply continuity_pt_scal; exact (Hpk_cont x)].
    - intros x _; replace (c_norm2 _ + (- 1) * c_norm2 _) with (c_norm2 (dirichlet_L_val M chi Hchi sg Hsg x) - c_norm2 (dirichlet_L_partial chi (sg, x) K)) by ring.
      eapply Rle_trans; [exact (Hnorm2_diff _ _ (Hbd_L x) (Hbd_K x K)) |].
      pose proof (HN1 K (Nat.le_max_l _ _) x).
      assert (2 * P * (eps / (6 * (P + 1))) <= eps / 3).
      { unfold Rdiv; replace (2 * P * (eps * / (6 * (P + 1)))) with (eps / 3 * (P * / (P + 1))) by (field; lra).
        assert (P * / (P + 1) <= 1) by (apply Rmult_le_reg_r with (P + 1); [lra | rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra]).
        nra. }
      nra. }
  assert (Hdiff2 : Rabs (/ (2 * T) * RiemannInt pr_k - EK) < eps / 3).
  { set (cross := fun m n t => if Nat.eqb m n then 0 else fst (c_mul (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, t))) (c_conj (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, t)))))).
    assert (Hcr_cont : continuity (fun t => Rsum_nat (fun m => Rsum_nat (fun n => cross m n t) K) K))
      by exact (continuity_cross_sum chi sg K).
    set (pr_cr := @continuity_implies_RiemannInt _ (- T) T ltac:(lra) (fun x _ => Hcr_cont x)).
    assert (Hadd_pr : Riemann_integrable (fun t => EK + 1 * Rsum_nat (fun m => Rsum_nat (fun n => cross m n t) K) K) (- T) T)
      by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr_cr]).
    assert (Hpk_eq : RiemannInt pr_k = 2 * T * EK + RiemannInt pr_cr).
    { transitivity (RiemannInt Hadd_pr);
        [exact (RiemannInt_P18 pr_k Hadd_pr ltac:(lra) (fun x _ => ltac:(
          unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1; rewrite c_norm2_c_sum_expand, Rmult_1_l; f_equal;
          apply Rsum_nat_ext; intros k _; rewrite <- c_abs_sq, c_abs_mul, nat_cpow_neg_abs; cbn [fst];
          set (ak := c_abs (cyl_decode (chi (S k)))); set (ek := exp (- sg * ln (INR (S k))));
          replace (ak * ek * (ak * ek)) with ((ak * ak) * (ek * ek)) by ring;
          unfold ak, ek; rewrite c_abs_sq, <- exp_plus; unfold radial_decay; f_equal; f_equal; ring))) |].
      pose proof (RiemannInt_P13 (RiemannInt_P14 (- T) T EK) pr_cr Hadd_pr) as HA; rewrite RiemannInt_P15 in HA; unfold fct_cte in *; lra. }
    rewrite Hpk_eq; replace (/ (2 * T) * (2 * T * EK + RiemannInt pr_cr) - EK) with (/ (2 * T) * RiemannInt pr_cr) by (field; lra).
    pose proof (Hcross_bd T HT') as Hcb; cbn zeta in Hcb.
    match type of Hcb with Rabs (_ * RiemannInt ?p) <= _ =>
      rewrite (RiemannInt_P5 pr_cr p); eapply Rle_lt_trans; [exact Hcb |]
    end.
    assert (Hscale_C : Rsum_nat (fun m => Rsum_nat (fun n =>
      if Nat.eqb m n then 0
      else c_abs (c_mul (cyl_decode (chi (S m))) (nat_cpow_neg (S m) (sg, 0))) *
           c_abs (c_mul (cyl_decode (chi (S n))) (nat_cpow_neg (S n) (sg, 0))) /
           (Rabs (ln (INR (S n)) - ln (INR (S m))) * T)) K) K = C / T).
    { unfold C, Rdiv; rewrite Rmult_comm, <- Rsum_nat_scale; apply Rsum_nat_ext; intros m _.
      rewrite <- Rsum_nat_scale; apply Rsum_nat_ext; intros n _.
      destruct (Nat.eqb_spec m n); [ring | unfold Rdiv; rewrite Rinv_mult; ring]. }
    rewrite Hscale_C; apply Rmult_lt_reg_r with T; [exact HT' |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    assert (3 * C / eps < T) by lra.
    apply Rmult_lt_compat_l with (r := eps / 3) in H; [| lra].
    replace (eps / 3 * (3 * C / eps)) with C in H by (field; lra); lra. }
  pose proof (HN2 K (Nat.le_max_r _ _)) as Hdiff3; unfold R_dist, Rdist in Hdiff3.
  replace (/ (2 * T) * RiemannInt (pr_n T HT') - E)
    with (/ (2 * T) * (RiemannInt (pr_n T HT') - RiemannInt pr_k) + (/ (2 * T) * RiemannInt pr_k - EK) + (EK - E)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang |].
  pose proof (Rabs_triang (/ (2 * T) * (RiemannInt (pr_n T HT') - RiemannInt pr_k)) (/ (2 * T) * RiemannInt pr_k - EK));
  fold EK E in Hdiff3; lra.
Qed.

