(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N27_RebaseIntegralLine.v — Pure 1D SBP Rebase Integral Line.
 *
 *  Extends [N06_RebaseLine] + [N09b_RiemannCalculusLine] + [N13a/b/c] with:
 *    1. Discrete rebase difference / sum & FTC on integer/real sequences.
 *    2. Continuous rebase Jacobian transport of Riemann integrals via [rebase_transport]
 *       and mirror reflection symmetry via [cline_reflect].
 *    3. Exact closed-form integrals of [calpha] (exponential rebase density) and [1/x].
 *    4. Cayley-Ramanujan continued-fraction & Kuttaka step certificates for rebase integrals.
 *
 *  Strictly 1D N-series layer (ZERO P00H+ / P01+ / P85+ / P87+ / P108+ / P200+ imports,
 *  zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith Znumtheory Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings P00G_ReadingDomains
                        N01_SignMirrorLine N05a_ContinuousCore N06_RebaseLine
                        N09_RadialDecayLine N09b_RiemannCalculusLine
                        N13_SignedCFLine N13a_KuttakaSolverLine
                        N13b_RamanujanCFLine N13c_RamanujanExpPadeLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. DISCRETE REBASE SUMS, DIFFERENCES, AND INTEGRAL-SHIFT ACTION           *)
(** ========================================================================= *)

Definition rebase_disc_sum (f : nat -> R) (n : nat) : R :=
  sum_f_R0 f n.

Definition rebase_disc_diff (f : nat -> R) (k : nat) : R :=
  f (S k) - f k.

Fixpoint rebase_code_sum_Z (Mb : Z) (b : nat -> Z) (n : nat) : Z :=
  match n with
  | O => b 0%nat
  | S k => line_add Mb (rebase_code_sum_Z Mb b k) (b (S k))
  end.

Theorem rebase_disc_ftc : forall (f : nat -> R) (n : nat),
  rebase_disc_sum (rebase_disc_diff f) n = f (S n) - f 0%nat.
Proof.
  intros f n. induction n as [| k IH].
  - unfold rebase_disc_sum, rebase_disc_diff; simpl; ring.
  - unfold rebase_disc_sum in *.
    change (sum_f_R0 (rebase_disc_diff f) (S k))
      with (sum_f_R0 (rebase_disc_diff f) k + rebase_disc_diff f (S k)).
    rewrite IH. unfold rebase_disc_diff. ring.
Qed.

Theorem rebase_code_sum_Z_disp : forall (Mb : Z) (b : nat -> Z) (n : nat),
  IZR (rebase_code_sum_Z Mb b n - Mb) =
    rebase_disc_sum (fun k => IZR (b k - Mb)) n.
Proof.
  intros Mb b n. induction n as [| k IH].
  - cbn [rebase_code_sum_Z rebase_disc_sum sum_f_R0]. reflexivity.
  - cbn [rebase_code_sum_Z].
    rewrite line_add_disp, !plus_IZR.
    unfold rebase_disc_sum in *.
    rewrite IH.
    change (sum_f_R0 (fun j => IZR (b j - Mb)) (S k))
      with (sum_f_R0 (fun j => IZR (b j - Mb)) k + IZR (b (S k) - Mb)).
    rewrite !minus_IZR; ring.
Qed.

Theorem calpha_line_integrate_step : forall Qb lnBb Mb b (k : nat),
  0 < Qb ->
  calpha Qb lnBb (IZR Mb) (IZR (line_integrate b k)) =
    calpha Qb lnBb (IZR Mb) (IZR b) * exp (lnBb * IZR (Z.of_nat k) / Qb).
Proof.
  intros Qb lnBb Mb b k HQ.
  unfold calpha, P00F_TwoReadings.geo, line_integrate.
  rewrite plus_IZR.
  replace (lnBb * (IZR b + IZR (Z.of_nat k) - IZR Mb) / Qb)
    with (lnBb * (IZR b - IZR Mb) / Qb + lnBb * IZR (Z.of_nat k) / Qb)
    by (field; lra).
  apply exp_plus.
Qed.

(** ========================================================================= *)
(** 2. CONTINUOUS REBASE JACOBIAN & RIEMANN INTEGRAL TRANSPORT                *)
(** ========================================================================= *)

Definition rebase_jac (Qb lnBb Mb b1 b2 : R) : R :=
  calpha Qb lnBb Mb b1 / calpha Qb lnBb Mb b2.

Lemma rebase_jac_pos : forall Qb lnBb Mb b1 b2,
  0 < Qb -> 0 < rebase_jac Qb lnBb Mb b1 b2.
Proof.
  intros Qb lnBb Mb b1 b2 _.
  unfold rebase_jac, calpha, P00F_TwoReadings.geo.
  apply Rdiv_lt_0_compat; apply exp_pos.
Qed.

Lemma rebase_jac_compose : forall Qb lnBb Mb b1 b2 b3,
  0 < Qb ->
  rebase_jac Qb lnBb Mb b1 b2 * rebase_jac Qb lnBb Mb b2 b3 =
    rebase_jac Qb lnBb Mb b1 b3.
Proof.
  intros Qb lnBb Mb b1 b2 b3 _.
  unfold rebase_jac, calpha, P00F_TwoReadings.geo.
  field; split; apply Rgt_not_eq, exp_pos.
Qed.

Lemma rebase_jac_mirror : forall Qb lnBb Mb b,
  0 < Qb ->
  rebase_jac Qb lnBb Mb (cline_reflect Mb b) b =
    exp (2 * lnBb * (Mb - b) / Qb).
Proof.
  intros Qb lnBb Mb b HQ.
  unfold rebase_jac, calpha, P00F_TwoReadings.geo, cline_reflect, Rdiv.
  rewrite <- exp_Ropp, <- exp_plus.
  f_equal. field; lra.
Qed.

Lemma rebase_transport_affine : forall Qb lnBb Mb Mr b1 b2 u,
  rebase_transport Qb lnBb Mb Mr b1 b2 u =
    rebase_jac Qb lnBb Mb b1 b2 * u + Mr * (1 - rebase_jac Qb lnBb Mb b1 b2).
Proof.
  intros Qb lnBb Mb Mr b1 b2 u.
  unfold rebase_transport, rebase_jac, cline_scale. ring.
Qed.

Lemma RiemannInt_congr_le : forall (f g : R -> R) a1 a2 b1 b2
  (pr1 : Riemann_integrable f a1 b1)
  (pr2 : Riemann_integrable g a2 b2),
  a1 <= b1 -> a1 = a2 -> b1 = b2 ->
  (forall x, a1 <= x <= b1 -> f x = g x) ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros f g a1 a2 b1 b2 pr1 pr2 Hle Ha Hb Hfg.
  subst a2 b2. apply RiemannInt_P18; [exact Hle | intros x Hx; apply Hfg; lra].
Qed.

Theorem rebase_integral_transport : forall Qb lnBb Mb Mr b1 b2 f a b
  (pr1 : Riemann_integrable (fun u => rebase_jac Qb lnBb Mb b1 b2 * f (rebase_transport Qb lnBb Mb Mr b1 b2 u)) a b)
  (pr2 : Riemann_integrable f (rebase_transport Qb lnBb Mb Mr b1 b2 a) (rebase_transport Qb lnBb Mb Mr b1 b2 b)),
  0 < Qb -> a <= b ->
  (forall x, rebase_transport Qb lnBb Mb Mr b1 b2 a <= x <= rebase_transport Qb lnBb Mb Mr b1 b2 b ->
             continuity_pt f x) ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros Qb lnBb Mb Mr b1 b2 f a b pr1 pr2 HQ Hab Hcont.
  set (c := rebase_jac Qb lnBb Mb b1 b2).
  set (d := Mr * (1 - c)).
  assert (Hc : 0 < c) by (apply rebase_jac_pos; exact HQ).
  assert (HT : forall u, rebase_transport Qb lnBb Mb Mr b1 b2 u = c * u + d)
    by (intro u; unfold c, d; apply rebase_transport_affine).
  assert (Hcont' : forall x, c * a + d <= x <= c * b + d -> continuity_pt f x).
  { intros x Hx. apply Hcont. rewrite !HT. exact Hx. }
  assert (pr1' : Riemann_integrable (fun u => c * f (c * u + d)) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros u Hu. apply continuity_pt_scal.
    apply (continuity_pt_comp (fun y => c * y + d) f u).
    - apply derivable_continuous_pt. exists c.
      intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((c * (u + h) + d - (c * u + d)) / h - c) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    - apply Hcont'; nra. }
  assert (pr2' : Riemann_integrable f (c * a + d) (c * b + d)).
  { apply continuity_implies_RiemannInt; [nra | exact Hcont']. }
  transitivity (RiemannInt pr1').
  - apply (RiemannInt_congr_le _ _ a a b b pr1 pr1' Hab eq_refl eq_refl).
    intros u _. unfold c, d. rewrite rebase_transport_affine. reflexivity.
  - rewrite (RiemannInt_lin_subst f c d a b pr1' pr2' Hc Hab Hcont').
    apply (RiemannInt_congr_le _ _ (c * a + d) (rebase_transport Qb lnBb Mb Mr b1 b2 a)
                                    (c * b + d) (rebase_transport Qb lnBb Mb Mr b1 b2 b)
                                    pr2' pr2 ltac:(nra) (eq_sym (HT a)) (eq_sym (HT b))).
    intros x _; reflexivity.
Qed.

Theorem rebase_integral_mirror_reflect : forall Mr f a b
  (pr1 : Riemann_integrable (fun u => f (cline_reflect Mr u)) (cline_reflect Mr b) (cline_reflect Mr a))
  (pr2 : Riemann_integrable f a b),
  a <= b ->
  (forall x, a <= x <= b -> continuity_pt f x) ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros Mr f a b pr1 pr2 Hab Hcont.
  set (g := fun y => f (y + 2 * Mr)).
  assert (Hgcont : forall y, a - 2 * Mr <= y <= b - 2 * Mr -> continuity_pt g y).
  { intros y Hy. unfold g.
    apply (continuity_pt_comp (fun z => z + 2 * Mr) f y).
    - apply derivable_continuous_pt. exists 1.
      intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace (((y + h + 2 * Mr) - (y + 2 * Mr)) / h - 1) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    - apply Hcont; lra. }
  assert (pr_g1 : Riemann_integrable (fun u => g (- u)) (- (b - 2 * Mr)) (- (a - 2 * Mr))).
  { apply continuity_implies_RiemannInt; [lra |].
    intros u Hu. apply (continuity_pt_comp Ropp g u).
    - apply derivable_continuous_pt. exists (- 1).
      intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((- (u + h) - - u) / h - - 1) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    - apply Hgcont; lra. }
  assert (pr_g2 : Riemann_integrable g (a - 2 * Mr) (b - 2 * Mr)).
  { apply continuity_implies_RiemannInt; [lra | exact Hgcont]. }
  assert (pr_shift : Riemann_integrable (fun u => 1 * f (1 * u + 2 * Mr)) (a - 2 * Mr) (b - 2 * Mr)).
  { apply continuity_implies_RiemannInt; [lra |].
    intros u Hu. apply continuity_pt_scal.
    apply (continuity_pt_comp (fun z => 1 * z + 2 * Mr) f u).
    - apply derivable_continuous_pt. exists 1.
      intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
      replace ((1 * (u + h) + 2 * Mr - (1 * u + 2 * Mr)) / h - 1) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    - apply Hcont; lra. }
  assert (pr_ab : Riemann_integrable f (1 * (a - 2 * Mr) + 2 * Mr) (1 * (b - 2 * Mr) + 2 * Mr)).
  { apply continuity_implies_RiemannInt; [lra | intros x Hx; apply Hcont; lra]. }
  transitivity (RiemannInt pr_g1).
  - apply (RiemannInt_congr_le _ _ (cline_reflect Mr b) (- (b - 2 * Mr))
                                  (cline_reflect Mr a) (- (a - 2 * Mr))
                                  pr1 pr_g1
                                  ltac:(unfold cline_reflect; lra)
                                  ltac:(unfold cline_reflect; ring)
                                  ltac:(unfold cline_reflect; ring)).
    intros u _. unfold cline_reflect, g. f_equal; ring.
  - rewrite (RiemannInt_reflect g (a - 2 * Mr) (b - 2 * Mr) pr_g1 pr_g2 ltac:(lra) Hgcont).
    transitivity (RiemannInt pr_shift).
    + apply (RiemannInt_congr_le _ _ (a - 2 * Mr) (a - 2 * Mr) (b - 2 * Mr) (b - 2 * Mr)
                                    pr_g2 pr_shift ltac:(lra) eq_refl eq_refl).
      intros u _. unfold g. replace (1 * u + 2 * Mr) with (u + 2 * Mr) by ring. ring.
    + rewrite (RiemannInt_lin_subst f 1 (2 * Mr) (a - 2 * Mr) (b - 2 * Mr)
                                    pr_shift pr_ab ltac:(lra) ltac:(lra)
                                    (fun x Hx => Hcont x ltac:(lra))).
      apply (RiemannInt_congr_le _ _ (1 * (a - 2 * Mr) + 2 * Mr) a
                                      (1 * (b - 2 * Mr) + 2 * Mr) b
                                      pr_ab pr2 ltac:(lra) ltac:(ring) ltac:(ring)).
      intros x _; reflexivity.
Qed.

(** ========================================================================= *)
(** 3. EXACT REBASE DENSITY & LOGARITHM INTEGRALS                             *)
(** ========================================================================= *)

Lemma derivable_pt_lim_ext_eq : forall f g x l,
  (forall y, f y = g y) -> derivable_pt_lim f x l -> derivable_pt_lim g x l.
Proof.
  intros f g x l Hfg Hf eps Heps.
  destruct (Hf eps Heps) as [del Hdel].
  exists del. intros h Hh1 Hh2.
  rewrite <- !Hfg. apply Hdel; assumption.
Qed.

Lemma derivable_pt_lim_affine : forall c d u,
  derivable_pt_lim (fun x => c * x + d) u c.
Proof.
  intros c d u eps Heps.
  exists (mkposreal 1 ltac:(lra)). intros h Hh _.
  replace ((c * (u + h) + d - (c * u + d)) / h - c) with 0 by (field; exact Hh).
  rewrite Rabs_R0; exact Heps.
Qed.

Lemma calpha_deriv : forall Qb lnBb Mb u,
  0 < Qb ->
  derivable_pt_lim (fun x => calpha Qb lnBb Mb x) u ((lnBb / Qb) * calpha Qb lnBb Mb u).
Proof.
  intros Qb lnBb Mb u HQ.
  assert (Hlin : derivable_pt_lim (fun x => lnBb / Qb * x + (- lnBb * Mb / Qb)) u (lnBb / Qb))
    by apply derivable_pt_lim_affine.
  assert (Hexp : derivable_pt_lim exp (lnBb / Qb * u + (- lnBb * Mb / Qb))
                                      (exp (lnBb / Qb * u + (- lnBb * Mb / Qb))))
    by apply derivable_pt_lim_exp.
  pose proof (derivable_pt_lim_comp
                (fun x => lnBb / Qb * x + (- lnBb * Mb / Qb))
                exp u (lnBb / Qb) (exp (lnBb / Qb * u + (- lnBb * Mb / Qb)))
                Hlin Hexp) as Hcomp.
  apply (derivable_pt_lim_ext_eq
           (fun x => exp (lnBb / Qb * x + (- lnBb * Mb / Qb)))
           (fun x => calpha Qb lnBb Mb x)).
  - intro x. unfold calpha, P00F_TwoReadings.geo. f_equal. field; lra.
  - replace (exp (lnBb / Qb * u + - lnBb * Mb / Qb) * (lnBb / Qb))
      with ((lnBb / Qb) * calpha Qb lnBb Mb u) in Hcomp
      by (unfold calpha, P00F_TwoReadings.geo;
          replace (lnBb * (u - Mb) / Qb) with (lnBb / Qb * u + - lnBb * Mb / Qb) by (field; lra);
          ring).
    exact Hcomp.
Qed.

Theorem rebase_calpha_integral_exact : forall Qb lnBb Mb a b
  (pr : Riemann_integrable (fun u => calpha Qb lnBb Mb u) a b),
  0 < Qb -> lnBb <> 0 -> a <= b ->
  RiemannInt pr = Qb * (calpha Qb lnBb Mb b - calpha Qb lnBb Mb a) / lnBb.
Proof.
  intros Qb lnBb Mb a b pr HQ Hln Hab.
  set (F := fun u => (Qb / lnBb) * calpha Qb lnBb Mb u).
  assert (HF : forall u, a <= u <= b -> derivable_pt_lim F u (calpha Qb lnBb Mb u)).
  { intros u _. unfold F.
    pose proof (derivable_pt_lim_scal (fun x => calpha Qb lnBb Mb x)
                                     (Qb / lnBb) u ((lnBb / Qb) * calpha Qb lnBb Mb u)
                                     (calpha_deriv Qb lnBb Mb u HQ)) as Hs.
    replace (Qb / lnBb * ((lnBb / Qb) * calpha Qb lnBb Mb u))
      with (calpha Qb lnBb Mb u) in Hs by (field; split; lra).
    exact Hs. }
  assert (Hcont : forall u, a <= u <= b -> continuity_pt (fun x => calpha Qb lnBb Mb x) u).
  { intros u _. apply derivable_continuous_pt.
    exists ((lnBb / Qb) * calpha Qb lnBb Mb u). apply calpha_deriv; exact HQ. }
  rewrite (RiemannInt_ftc _ F a b pr Hab Hcont HF).
  unfold F. field; exact Hln.
Qed.

Theorem rebase_log_integral_exact : forall a b
  (pr : Riemann_integrable (fun x => / x) a b),
  0 < a -> a <= b ->
  RiemannInt pr = ln b - ln a.
Proof.
  intros a b pr Ha Hab.
  assert (Hcont : forall x, a <= x <= b -> continuity_pt (fun y => / y) x).
  { intros x Hx. apply continuity_pt_inv.
    - apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id.
    - lra. }
  assert (HF : forall x, a <= x <= b -> derivable_pt_lim ln x (/ x)).
  { intros x Hx. apply derivable_pt_lim_ln; lra. }
  exact (RiemannInt_ftc _ ln a b pr Hab Hcont HF).
Qed.

Theorem calpha_log_integral_exact : forall Qb lnBb Mb b1 b2
  (pr : Riemann_integrable (fun x => / x) (calpha Qb lnBb Mb b1) (calpha Qb lnBb Mb b2)),
  0 < Qb ->
  calpha Qb lnBb Mb b1 <= calpha Qb lnBb Mb b2 ->
  RiemannInt pr = (lnBb / Qb) * (b2 - b1).
Proof.
  intros Qb lnBb Mb b1 b2 pr HQ Hle.
  assert (Hpos : 0 < calpha Qb lnBb Mb b1) by (unfold calpha, P00F_TwoReadings.geo; apply exp_pos).
  rewrite (rebase_log_integral_exact _ _ pr Hpos Hle).
  unfold calpha, P00F_TwoReadings.geo. rewrite !ln_exp.
  field; lra.
Qed.

(** ========================================================================= *)
(** 4. CAYLEY-RAMANUJAN CF & KUTTAKA STEP CERTIFICATES FOR REBASE INTEGRALS   *)
(** ========================================================================= *)

Definition rebase_cayley_u (a b : R) : R :=
  (b - a) / (b + a).

Lemma rebase_cayley_u_bound : forall a b,
  0 < a -> a <= b ->
  0 <= rebase_cayley_u a b /\ rebase_cayley_u a b < 1.
Proof.
  intros a b Ha Hab. unfold rebase_cayley_u. split.
  - unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
  - apply (Rmult_lt_reg_r (b + a)); [lra |].
    replace ((b - a) / (b + a) * (b + a)) with (b - a) by (field; lra). lra.
Qed.

Theorem rebase_ln_cf_converges : forall a b,
  0 < a -> a <= b ->
  let u := rebase_cayley_u a b in
  let acf := fun j => - (INR j * INR j) * (u * u) in
  let bcf := fun j => 2 * INR j + 1 in
  exists L, 0 <= L /\ Un_cv (fun k => gcf_p acf bcf k / gcf_q acf bcf k) L.
Proof.
  intros a b Ha Hab u acf bcf.
  destruct (rebase_cayley_u_bound a b Ha Hab) as [Hu0 Hu1].
  apply ramanujan_ln_cf_converges.
  fold u in Hu0, Hu1.
  rewrite Rabs_pos_eq by exact Hu0. lra.
Qed.

Lemma Un_cv_cayley_quot : forall (s : nat -> R) (L : R),
  0 < L -> Un_cv s L ->
  Un_cv (fun k => (s k - 1) / (s k + 1)) ((L - 1) / (L + 1)).
Proof.
  intros s L HL Hs eps Heps.
  assert (Hd_pos : 0 < (L + 1) * (L / 2 + 1)) by nra.
  assert (Hnum : 0 < eps * ((L + 1) * (L / 2 + 1)) / 2) by nra.
  destruct (Hs (L / 2) ltac:(lra)) as [N1 HN1].
  destruct (Hs (eps * ((L + 1) * (L / 2 + 1)) / 2) Hnum) as [N2 HN2].
  exists (Nat.max N1 N2). intros k Hk.
  pose proof (HN1 k ltac:(lia)) as H1.
  pose proof (HN2 k ltac:(lia)) as H2.
  unfold R_dist in *.
  apply Rabs_def2 in H1.
  assert (Hsk_pos : L / 2 < s k) by lra.
  replace ((s k - 1) / (s k + 1) - (L - 1) / (L + 1))
    with (2 * (s k - L) / ((s k + 1) * (L + 1))) by (field; split; lra).
  unfold Rdiv. rewrite Rabs_mult, Rabs_mult.
  rewrite (Rabs_pos_eq 2) by lra.
  rewrite Rabs_pos_eq with (x := / ((s k + 1) * (L + 1)))
    by (left; apply Rinv_0_lt_compat; nra).
  assert (Hinv : / ((s k + 1) * (L + 1)) <= / ((L + 1) * (L / 2 + 1)))
    by (apply Rinv_le_contravar; nra).
  eapply Rle_lt_trans.
  - apply Rmult_le_compat_l; [pose proof (Rabs_pos (s k - L)); lra | exact Hinv].
  - apply (Rmult_lt_reg_r ((L + 1) * (L / 2 + 1))); [exact Hd_pos |].
    replace (2 * Rabs (s k - L) * / ((L + 1) * (L / 2 + 1)) * ((L + 1) * (L / 2 + 1)))
      with (2 * Rabs (s k - L)) by (field; lra).
    lra.
Qed.

Theorem rebase_log_integral_ram_exp_cf : forall a b
  (pr : Riemann_integrable (fun x => / x) a b),
  0 < a -> a <= b ->
  Un_cv (ram_exp_mobius (RiemannInt pr)) (b / a) /\
  Un_cv (fun k => (ram_exp_mobius (RiemannInt pr) k - 1) /
                  (ram_exp_mobius (RiemannInt pr) k + 1))
        (rebase_cayley_u a b).
Proof.
  intros a b pr Ha Hab.
  assert (Hexp : exp (RiemannInt pr) = b / a).
  { rewrite (rebase_log_integral_exact a b pr Ha Hab).
    unfold Rminus. rewrite exp_plus, exp_Ropp, !exp_ln by lra. reflexivity. }
  assert (Hcv1 : Un_cv (ram_exp_mobius (RiemannInt pr)) (b / a)).
  { rewrite <- Hexp. apply ram_exp_mobius_cv_exp. }
  split; [exact Hcv1 |].
  assert (Hba_pos : 0 < b / a) by (apply Rdiv_lt_0_compat; lra).
  replace (rebase_cayley_u a b) with (((b / a) - 1) / ((b / a) + 1))
    by (unfold rebase_cayley_u; field; lra).
  apply Un_cv_cayley_quot; assumption.
Qed.

Theorem rebase_kuttaka_step_bezout : forall p q : Z,
  (0 < q)%Z -> Z.gcd p q = 1%Z ->
  let st := kuttaka_ext_iter (Z.to_nat (Z.abs q)) p q in
  (Z.abs (ke_a st) = 1)%Z /\
  (ke_a st = m11 (ke_M st) * p + m12 (ke_M st) * q)%Z.
Proof.
  intros p q Hq Hgcd st.
  destruct (kuttaka_bezout_gcd p q) as [_ [Habs Hlin]].
  fold st in Habs, Hlin. rewrite Hgcd in Habs.
  split; assumption.
Qed.
