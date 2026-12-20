(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N30_EllipticLine.v — Pure 1D SBP Elliptic Line.
 *
 *  Extends [N06_RebaseLine] + [N27_RebaseIntegralLine] + [N28_HyperbolicLine]
 *  + [N29_CurveLine] with:
 *    1. Short Weierstrass elliptic curves ([EllipticCurveR]), discriminant,
 *       [j]-invariant, and exact rebase scaling invariance ([ec_rebase]).
 *    2. Chord-and-tangent elliptic group law ([ec_add], [ec_neg]), closure on
 *       the curve, Abelian laws, and weight-(2,3) rebase isomorphism.
 *    3. Complete elliptic integral of the first kind [ell_K] in trigonometric
 *       form on [0, PI/2], exact values/bounds/monotonicity, and rebase transport.
 *    4. Constructive Gauss AGM ([agm_a], [agm_b], [agm_val]), exponential
 *       convergence, rebase-cosh first-step identity, Landen Cayley modulus, and
 *       Lambert CF convergence + Kuttaka coprime curve certificates.
 *
 *  Strictly 1D N-series layer (ZERO P00H+ / P01+ / P85+ / P87+ / P108+ / P200+ imports,
 *  zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith Znumtheory Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import P00_NumberLine P00F_TwoReadings
                        N05a_ContinuousCore N06_RebaseLine
                        N09_RadialDecayLine N09b_RiemannCalculusLine
                        N13_SignedCFLine N13a_KuttakaSolverLine
                        N13b_RamanujanCFLine N13c_RamanujanExpPadeLine
                        N27_RebaseIntegralLine N28_HyperbolicLine N29_CurveLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. SHORT WEIERSTRASS ELLIPTIC CURVES & REBASE j-INVARIANT CONSERVATION    *)
(** ========================================================================= *)

Record EllipticCurveR : Type := mk_ec {
  ec_A : R;
  ec_B : R;
  ec_disc_nz : 4 * (ec_A * ec_A * ec_A) + 27 * (ec_B * ec_B) <> 0
}.

Definition ec_disc (E : EllipticCurveR) : R :=
  - 16 * (4 * (ec_A E * ec_A E * ec_A E) + 27 * (ec_B E * ec_B E)).

Definition ec_j_inv (E : EllipticCurveR) : R :=
  - 1728 * ((4 * ec_A E) * (4 * ec_A E) * (4 * ec_A E)) / ec_disc E.

Lemma ec_disc_nonzero : forall E, ec_disc E <> 0.
Proof.
  intro E. unfold ec_disc. pose proof (ec_disc_nz E). lra.
Qed.

Lemma ec_rebase_disc_nz : forall E u,
  u <> 0 ->
  4 * ((ec_A E * pow u 4) * (ec_A E * pow u 4) * (ec_A E * pow u 4)) +
  27 * ((ec_B E * pow u 6) * (ec_B E * pow u 6)) <> 0.
Proof.
  intros E u Hu.
  replace (4 * ((ec_A E * pow u 4) * (ec_A E * pow u 4) * (ec_A E * pow u 4)) +
           27 * ((ec_B E * pow u 6) * (ec_B E * pow u 6)))
    with ((4 * (ec_A E * ec_A E * ec_A E) + 27 * (ec_B E * ec_B E)) * pow u 12)
    by (simpl pow; ring).
  apply Rmult_integral_contrapositive_currified; [exact (ec_disc_nz E) | apply pow_nonzero; exact Hu].
Qed.

Definition ec_rebase (E : EllipticCurveR) (u : R) (Hu : u <> 0) : EllipticCurveR :=
  mk_ec (ec_A E * pow u 4) (ec_B E * pow u 6) (ec_rebase_disc_nz E u Hu).

Theorem ec_rebase_j_invariant : forall E u (Hu : u <> 0),
  ec_j_inv (ec_rebase E u Hu) = ec_j_inv E.
Proof.
  intros E u Hu.
  pose proof (ec_disc_nonzero E) as Hd.
  pose proof (ec_disc_nonzero (ec_rebase E u Hu)) as Hdr.
  unfold ec_disc in Hd, Hdr; unfold ec_rebase in Hdr; cbn [ec_A ec_B] in Hdr.
  unfold ec_j_inv, ec_disc, ec_rebase; cbn [ec_A ec_B].
  field; split; lra.
Qed.

(** ========================================================================= *)
(** 2. CHORD-AND-TANGENT GROUP LAW & REBASE ISOMORPHISM                       *)
(** ========================================================================= *)

Inductive ECPoint : Type :=
  | ECInf : ECPoint
  | ECAff : R -> R -> ECPoint.

Definition ec_on_curve (E : EllipticCurveR) (P : ECPoint) : Prop :=
  match P with
  | ECInf => True
  | ECAff x y => y * y = x * x * x + ec_A E * x + ec_B E
  end.

Definition ec_neg (P : ECPoint) : ECPoint :=
  match P with
  | ECInf => ECInf
  | ECAff x y => ECAff x (- y)
  end.

Definition ec_add (E : EllipticCurveR) (P Q : ECPoint) : ECPoint :=
  match P, Q with
  | ECInf, _ => Q
  | _, ECInf => P
  | ECAff x1 y1, ECAff x2 y2 =>
      if Req_EM_T x1 x2 then
        if Req_EM_T y1 (- y2) then ECInf
        else
          let lam := (3 * x1 * x1 + ec_A E) / (2 * y1) in
          let x3 := lam * lam - 2 * x1 in
          ECAff x3 (lam * (x1 - x3) - y1)
      else
        let lam := (y2 - y1) / (x2 - x1) in
        let x3 := lam * lam - x1 - x2 in
        ECAff x3 (lam * (x1 - x3) - y1)
  end.

Definition ec_rebase_pt (u : R) (P : ECPoint) : ECPoint :=
  match P with
  | ECInf => ECInf
  | ECAff x y => ECAff (pow u 2 * x) (pow u 3 * y)
  end.

Theorem ec_neg_on_curve : forall E P,
  ec_on_curve E P -> ec_on_curve E (ec_neg P).
Proof.
  intros E [| x y] HP; [exact I |].
  cbn [ec_on_curve ec_neg] in *. lra.
Qed.

Theorem ec_add_on_curve : forall E P Q,
  ec_on_curve E P -> ec_on_curve E Q -> ec_on_curve E (ec_add E P Q).
Proof.
  intros E [| x1 y1] [| x2 y2] HP HQ;
    try exact HQ; try exact HP.
  cbn [ec_on_curve ec_add] in *.
  destruct (Req_EM_T x1 x2) as [Hx | Hx].
  - destruct (Req_EM_T y1 (- y2)) as [Hy | Hy]; [exact I |].
    assert (Hy_eq : y1 = y2 /\ y1 <> 0).
    { subst x2. assert (Hsq : (y1 - y2) * (y1 + y2) = 0) by lra.
      apply Rmult_integral in Hsq. destruct Hsq; [split; lra | exfalso; apply Hy; lra]. }
    destruct Hy_eq as [_ Hy1_nz].
    cbn [ec_on_curve].
    set (lam := (3 * x1 * x1 + ec_A E) / (2 * y1)).
    set (x3 := lam * lam - 2 * x1).
    assert (H2yl : 2 * y1 * lam = 3 * x1 * x1 + ec_A E)
      by (unfold lam; field; exact Hy1_nz).
    transitivity (x1 * x1 * x1 + ec_A E * x1 + ec_B E +
                  ((lam * (x1 - x3) - y1) * (lam * (x1 - x3) - y1) -
                   y1 * y1)); [lra |].
    replace ((lam * (x1 - x3) - y1) * (lam * (x1 - x3) - y1) - y1 * y1)
      with (lam * lam * (x1 - x3) * (x1 - x3) - (2 * y1 * lam) * (x1 - x3)) by ring.
    rewrite H2yl. unfold x3. ring.
  - cbn [ec_on_curve].
    set (lam := (y2 - y1) / (x2 - x1)).
    set (x3 := lam * lam - x1 - x2).
    assert (Hy_diff : y2 - y1 = lam * (x2 - x1))
      by (unfold lam; field; lra).
    assert (Hy2_eq : (y2 - y1) * (y2 + y1) =
                     (x2 - x1) * (x2 * x2 + x1 * x2 + x1 * x1 + ec_A E)).
    { replace ((y2 - y1) * (y2 + y1)) with (y2 * y2 - y1 * y1) by ring.
      rewrite HP, HQ. ring. }
    assert (H2yl : 2 * y1 * lam =
                   x2 * x2 + x1 * x2 + x1 * x1 + ec_A E - lam * lam * (x2 - x1)).
    { assert (Hmul : (x2 - x1) * (2 * y1 * lam) =
                     (x2 - x1) * (x2 * x2 + x1 * x2 + x1 * x1 + ec_A E - lam * lam * (x2 - x1))).
      { replace ((x2 - x1) * (2 * y1 * lam))
          with (lam * (x2 - x1) * (2 * y1)) by ring.
        rewrite <- Hy_diff.
        replace ((y2 - y1) * (2 * y1)) with ((y2 - y1) * (y2 + y1) - (y2 - y1) * (y2 - y1)) by ring.
        rewrite Hy2_eq, Hy_diff. ring. }
      apply (Rmult_eq_reg_l (x2 - x1)); [exact Hmul | lra]. }
    transitivity (x1 * x1 * x1 + ec_A E * x1 + ec_B E +
                  ((lam * (x1 - x3) - y1) * (lam * (x1 - x3) - y1) -
                   y1 * y1)); [lra |].
    replace ((lam * (x1 - x3) - y1) * (lam * (x1 - x3) - y1) - y1 * y1)
      with (lam * lam * (x1 - x3) * (x1 - x3) - (2 * y1 * lam) * (x1 - x3)) by ring.
    rewrite H2yl. unfold x3. ring.
Qed.

Theorem ec_add_inf_l : forall E P, ec_add E ECInf P = P.
Proof.
  intros E [| x y]; reflexivity.
Qed.

Theorem ec_add_inf_r : forall E P, ec_add E P ECInf = P.
Proof.
  intros E [| x y]; reflexivity.
Qed.

Theorem ec_add_neg_r : forall E P,
  ec_on_curve E P -> ec_add E P (ec_neg P) = ECInf.
Proof.
  intros E [| x y] _; [reflexivity |].
  cbn [ec_add ec_neg].
  destruct (Req_EM_T x x) as [_ | Hneq]; [| exfalso; apply Hneq; reflexivity].
  destruct (Req_EM_T y (- (- y))) as [_ | Hneq].
  - reflexivity.
  - exfalso; apply Hneq; ring.
Qed.

Theorem ec_add_comm : forall E P Q,
  ec_on_curve E P -> ec_on_curve E Q -> ec_add E P Q = ec_add E Q P.
Proof.
  intros E [| x1 y1] [| x2 y2] HP HQ; try reflexivity.
  cbn [ec_on_curve ec_add] in *.
  destruct (Req_EM_T x1 x2) as [Hx1 | Hx1], (Req_EM_T x2 x1) as [Hx2 | Hx2];
    try (exfalso; lra).
  - destruct (Req_EM_T y1 (- y2)) as [Hy1 | Hy1], (Req_EM_T y2 (- y1)) as [Hy2 | Hy2];
      try reflexivity; try (exfalso; lra).
    assert (Hy_eq : y1 = y2).
    { subst x2. assert ((y1 - y2) * (y1 + y2) = 0) by lra. nra. }
    subst x2 y2. reflexivity.
  - assert (Hlam : (y2 - y1) / (x2 - x1) = (y1 - y2) / (x1 - x2)) by (field; lra).
    assert (Hx3 : ((y2 - y1) / (x2 - x1)) * ((y2 - y1) / (x2 - x1)) - x1 - x2 =
                  ((y1 - y2) / (x1 - x2)) * ((y1 - y2) / (x1 - x2)) - x2 - x1).
    { rewrite Hlam. ring. }
    f_equal; [exact Hx3 |].
    rewrite Hlam. field; lra.
Qed.

Theorem ec_rebase_pt_on_curve : forall E u (Hu : u <> 0) P,
  ec_on_curve E P -> ec_on_curve (ec_rebase E u Hu) (ec_rebase_pt u P).
Proof.
  intros E u Hu [| x y] HP; [exact I |].
  unfold ec_on_curve, ec_rebase, ec_rebase_pt in *; cbn [ec_A ec_B] in *.
  simpl pow.
  replace (u * (u * (u * 1)) * y * (u * (u * (u * 1)) * y))
    with (u * u * u * u * u * u * (y * y)) by ring.
  rewrite HP. ring.
Qed.

Theorem ec_rebase_pt_hom : forall E u (Hu : u <> 0) P Q,
  ec_on_curve E P -> ec_on_curve E Q ->
  ec_add (ec_rebase E u Hu) (ec_rebase_pt u P) (ec_rebase_pt u Q) =
    ec_rebase_pt u (ec_add E P Q).
Proof.
  intros E u Hu [| x1 y1] [| x2 y2] HP HQ; try reflexivity.
  assert (Hu2 : pow u 2 <> 0) by (apply pow_nonzero; exact Hu).
  assert (Hu3 : pow u 3 <> 0) by (apply pow_nonzero; exact Hu).
  unfold ec_on_curve, ec_add, ec_rebase, ec_rebase_pt in *; cbn [ec_A ec_B] in *.
  destruct (Req_EM_T (pow u 2 * x1) (pow u 2 * x2)) as [Hxr | Hxr],
           (Req_EM_T x1 x2) as [Hx | Hx].
  - destruct (Req_EM_T (pow u 3 * y1) (- (pow u 3 * y2))) as [Hyr | Hyr],
             (Req_EM_T y1 (- y2)) as [Hy | Hy].
    + reflexivity.
    + exfalso; apply Hy. apply (Rmult_eq_reg_l (pow u 3)); [lra | exact Hu3].
    + exfalso; apply Hyr. subst y1. ring.
    + assert (Hy_eq : y1 = y2 /\ y1 <> 0).
      { subst x2. assert ((y1 - y2) * (y1 + y2) = 0) by lra.
        apply Rmult_integral in H. destruct H; [split; lra | exfalso; apply Hy; lra]. }
      destruct Hy_eq as [_ Hy1_nz].
      simpl pow in *.
      f_equal; field; repeat split; assumption.
  - exfalso; apply Hx. apply (Rmult_eq_reg_l (pow u 2)); assumption.
  - exfalso; apply Hxr. rewrite Hx; reflexivity.
  - simpl pow in *. f_equal; field; repeat split; lra.
Qed.

(** ========================================================================= *)
(** 3. COMPLETE ELLIPTIC INTEGRAL K(k) & REBASE TRANSPORT                     *)
(** ========================================================================= *)

Definition ell_K_integrand (k th : R) : R :=
  / sqrt (1 - k * k * (sin th * sin th)).

Lemma ell_K_radicand_pos : forall k th,
  Rabs k < 1 -> 1 - k * k <= 1 - k * k * (sin th * sin th) /\ 0 < 1 - k * k.
Proof.
  intros k th Hk.
  apply Rabs_def2 in Hk.
  assert (Hk2 : 0 <= k * k /\ k * k < 1).
  { pose proof (Rle_0_sqr k) as Hs; unfold Rsqr in Hs. split; [exact Hs | nra]. }
  pose proof (SIN_bound th) as [Hs1 Hs2].
  assert (Hsin2 : 0 <= sin th * sin th /\ sin th * sin th <= 1).
  { pose proof (Rle_0_sqr (sin th)) as Hs; unfold Rsqr in Hs. split; [exact Hs | nra]. }
  split; nra.
Qed.

Lemma sqrt_cont_pos : forall x, 0 < x -> continuity_pt sqrt x.
Proof.
  intros x Hx eps Heps.
  assert (Hsq : 0 < sqrt x) by (apply sqrt_lt_R0; exact Hx).
  exists (Rmin (x / 2) (eps * sqrt x / 2)). split.
  - apply Rmin_pos; nra.
  - intros y [_ Hy].
    cbn [dist R_met] in Hy |- *. unfold R_dist in Hy |- *.
    assert (Hy_pos : 0 < y).
    { apply Rabs_def2 in Hy. pose proof (Rmin_l (x / 2) (eps * sqrt x / 2)). lra. }
    assert (Hsy_pos : 0 < sqrt y) by (apply sqrt_lt_R0; exact Hy_pos).
    replace (sqrt y - sqrt x) with ((y - x) / (sqrt y + sqrt x)).
    + unfold Rdiv. rewrite Rabs_mult, Rabs_pos_eq with (x := / (sqrt y + sqrt x))
        by (left; apply Rinv_0_lt_compat; lra).
      assert (Hinv : / (sqrt y + sqrt x) <= / sqrt x) by (apply Rinv_le_contravar; lra).
      eapply Rle_lt_trans.
      * apply Rmult_le_compat_l; [apply Rabs_pos | exact Hinv].
      * apply (Rmult_lt_reg_r (sqrt x)); [exact Hsq |].
        replace (Rabs (y - x) * / sqrt x * sqrt x) with (Rabs (y - x)) by (field; lra).
        pose proof (Rmin_r (x / 2) (eps * sqrt x / 2)). nra.
    + apply (Rmult_eq_reg_r (sqrt y + sqrt x)); [| lra].
      replace ((y - x) / (sqrt y + sqrt x) * (sqrt y + sqrt x)) with (y - x) by (field; lra).
      replace ((sqrt y - sqrt x) * (sqrt y + sqrt x))
        with (sqrt y * sqrt y - sqrt x * sqrt x) by ring.
      rewrite !sqrt_sqrt by lra. reflexivity.
Qed.

Lemma ell_K_integrand_cont : forall k th,
  Rabs k < 1 -> continuity_pt (ell_K_integrand k) th.
Proof.
  intros k th Hk.
  destruct (ell_K_radicand_pos k th Hk) as [Hrad1 Hrad2].
  assert (Hrad_pos : 0 < 1 - k * k * (sin th * sin th)) by lra.
  assert (Hsq_pos : 0 < sqrt (1 - k * k * (sin th * sin th))) by (apply sqrt_lt_R0; exact Hrad_pos).
  unfold ell_K_integrand.
  apply continuity_pt_inv; [| lra].
  apply (continuity_pt_comp (fun x => 1 - k * k * (sin x * sin x)) sqrt th).
  - apply continuity_pt_minus; [apply continuity_pt_const; intro; reflexivity |].
    apply continuity_pt_mult; [apply continuity_pt_const; intro; reflexivity |].
    apply continuity_pt_mult; apply continuity_sin.
  - apply sqrt_cont_pos; exact Hrad_pos.
Qed.

Lemma ell_K_int_pr : forall k,
  Rabs k < 1 -> Riemann_integrable (ell_K_integrand k) 0 (PI / 2).
Proof.
  intros k Hk.
  apply continuity_implies_RiemannInt.
  - pose proof PI_RGT_0; lra.
  - intros th _; apply ell_K_integrand_cont; exact Hk.
Qed.

Definition ell_K (k : R) (Hk : Rabs k < 1) : R :=
  RiemannInt (ell_K_int_pr k Hk).

Lemma RiemannInt_const_exact : forall c a b
  (pr : Riemann_integrable (fun _ : R => c) a b),
  a <= b -> RiemannInt pr = c * (b - a).
Proof.
  intros c a b pr Hab.
  assert (Hcont : forall x, a <= x <= b -> continuity_pt (fun _ => c) x)
    by (intros x _; apply continuity_pt_const; intro; reflexivity).
  assert (HF : forall x, a <= x <= b -> derivable_pt_lim (fun y => c * y) x c).
  { intros x _. apply (derivable_pt_lim_ext_eq (fun y => c * y + 0));
      [intro; ring | apply derivable_pt_lim_affine]. }
  rewrite (RiemannInt_ftc _ (fun y => c * y) a b pr Hab Hcont HF). ring.
Qed.

Theorem ell_K_zero : forall (H0 : Rabs 0 < 1),
  ell_K 0 H0 = PI / 2.
Proof.
  intro H0. unfold ell_K.
  pose proof PI_RGT_0 as Hpi.
  assert (pr1 : Riemann_integrable (fun _ : R => 1) 0 (PI / 2))
    by (apply continuity_implies_RiemannInt; [lra | intros x _; apply continuity_pt_const; intro; reflexivity]).
  transitivity (RiemannInt pr1).
  - apply (RiemannInt_congr_le _ _ 0 0 (PI / 2) (PI / 2) _ pr1 ltac:(lra) eq_refl eq_refl).
    intros th _. unfold ell_K_integrand.
    replace (1 - 0 * 0 * (sin th * sin th)) with 1 by ring.
    rewrite sqrt_1; field.
  - rewrite (RiemannInt_const_exact 1 0 (PI / 2) pr1 ltac:(lra)). ring.
Qed.

Theorem ell_K_even : forall k (H1 : Rabs k < 1) (H2 : Rabs (- k) < 1),
  ell_K (- k) H2 = ell_K k H1.
Proof.
  intros k H1 H2. unfold ell_K.
  pose proof PI_RGT_0 as Hpi.
  apply (RiemannInt_congr_le _ _ 0 0 (PI / 2) (PI / 2) _ _ ltac:(lra) eq_refl eq_refl).
  intros th _. unfold ell_K_integrand.
  replace (- k * - k) with (k * k) by ring. reflexivity.
Qed.

Theorem ell_K_bounds : forall k (Hk : Rabs k < 1),
  PI / 2 <= ell_K k Hk /\ ell_K k Hk <= (PI / 2) / sqrt (1 - k * k).
Proof.
  intros k Hk. unfold ell_K.
  pose proof PI_RGT_0 as Hpi.
  assert (pr1 : Riemann_integrable (fun _ : R => 1) 0 (PI / 2))
    by (apply continuity_implies_RiemannInt; [lra | intros x _; apply continuity_pt_const; intro; reflexivity]).
  set (ub := / sqrt (1 - k * k)).
  assert (pr2 : Riemann_integrable (fun _ : R => ub) 0 (PI / 2))
    by (apply continuity_implies_RiemannInt; [lra | intros x _; apply continuity_pt_const; intro; reflexivity]).
  destruct (ell_K_radicand_pos k 0 Hk) as [_ Hrad0].
  assert (Hsq0 : 0 < sqrt (1 - k * k)) by (apply sqrt_lt_R0; exact Hrad0).
  split.
  - apply Rle_trans with (r2 := RiemannInt pr1).
    + right. rewrite (RiemannInt_const_exact 1 0 (PI / 2) pr1 ltac:(lra)). ring.
    + apply (RiemannInt_P19 pr1 (ell_K_int_pr k Hk) ltac:(lra)).
      intros th _. destruct (ell_K_radicand_pos k th Hk) as [Hr1 Hr2].
      unfold ell_K_integrand.
      assert (Hle1 : 1 - k * k * (sin th * sin th) <= 1)
        by (pose proof (Rle_0_sqr k) as Hk2; pose proof (Rle_0_sqr (sin th)) as Hs2;
            unfold Rsqr in Hk2, Hs2; nra).
      assert (Hsq_le : sqrt (1 - k * k * (sin th * sin th)) <= 1)
        by (rewrite <- sqrt_1 at 2; apply sqrt_le_1_alt; exact Hle1).
      assert (Hsq_pos : 0 < sqrt (1 - k * k * (sin th * sin th))) by (apply sqrt_lt_R0; lra).
      rewrite <- Rinv_1 at 1. apply Rinv_le_contravar; [exact Hsq_pos | exact Hsq_le].
  - apply Rle_trans with (r2 := RiemannInt pr2).
    + apply (RiemannInt_P19 (ell_K_int_pr k Hk) pr2 ltac:(lra)).
      intros th _. destruct (ell_K_radicand_pos k th Hk) as [Hr1 Hr2].
      unfold ell_K_integrand, ub.
      apply Rinv_le_contravar; [exact Hsq0 | apply sqrt_le_1_alt; exact Hr1].
    + right. rewrite (RiemannInt_const_exact ub 0 (PI / 2) pr2 ltac:(lra)).
      unfold ub; field; lra.
Qed.

Theorem ell_K_monotone : forall k1 k2 (H1 : Rabs k1 < 1) (H2 : Rabs k2 < 1),
  Rabs k1 <= Rabs k2 -> ell_K k1 H1 <= ell_K k2 H2.
Proof.
  intros k1 k2 H1 H2 Hle. unfold ell_K.
  pose proof PI_RGT_0 as Hpi.
  apply RiemannInt_P19; [lra |].
  intros th _.
  destruct (ell_K_radicand_pos k1 th H1) as [Hr1a Hr1b].
  destruct (ell_K_radicand_pos k2 th H2) as [Hr2a Hr2b].
  unfold ell_K_integrand.
  assert (Hk_sq : k1 * k1 <= k2 * k2)
    by (unfold Rabs in Hle; destruct (Rcase_abs k1), (Rcase_abs k2); nra).
  pose proof (Rle_0_sqr (sin th)) as Hs2. unfold Rsqr in Hs2.
  assert (Hrad_le : 1 - k2 * k2 * (sin th * sin th) <= 1 - k1 * k1 * (sin th * sin th)) by nra.
  apply Rinv_le_contravar.
  - apply sqrt_lt_R0; lra.
  - apply sqrt_le_1_alt; exact Hrad_le.
Qed.

Theorem ell_K_rebase_transport : forall Qb lnBb Mb Mr b1 b2 k (Hk : Rabs k < 1)
  (pr1 : Riemann_integrable
           (fun u => rebase_jac Qb lnBb Mb b1 b2 *
                     ell_K_integrand k (rebase_transport Qb lnBb Mb Mr b1 b2 u))
           ((0 - Mr * (1 - rebase_jac Qb lnBb Mb b1 b2)) / rebase_jac Qb lnBb Mb b1 b2)
           ((PI / 2 - Mr * (1 - rebase_jac Qb lnBb Mb b1 b2)) / rebase_jac Qb lnBb Mb b1 b2)),
  0 < Qb ->
  RiemannInt pr1 = ell_K k Hk.
Proof.
  intros Qb lnBb Mb Mr b1 b2 k Hk pr1 HQ.
  pose proof PI_RGT_0 as Hpi.
  set (c := rebase_jac Qb lnBb Mb b1 b2) in *.
  set (a := (0 - Mr * (1 - c)) / c) in *.
  set (b := (PI / 2 - Mr * (1 - c)) / c) in *.
  assert (Hc : 0 < c) by (unfold c; apply rebase_jac_pos; exact HQ).
  assert (Hab : a <= b)
    by (unfold a, b; apply Rmult_le_reg_r with (r := c); [exact Hc |];
        replace ((0 - Mr * (1 - c)) / c * c) with (0 - Mr * (1 - c)) by (field; lra);
        replace ((PI / 2 - Mr * (1 - c)) / c * c) with (PI / 2 - Mr * (1 - c)) by (field; lra);
        lra).
  assert (HTa : rebase_transport Qb lnBb Mb Mr b1 b2 a = 0)
    by (rewrite rebase_transport_affine; fold c; unfold a; field; lra).
  assert (HTb : rebase_transport Qb lnBb Mb Mr b1 b2 b = PI / 2)
    by (rewrite rebase_transport_affine; fold c; unfold b; field; lra).
  assert (pr2 : Riemann_integrable (ell_K_integrand k)
                  (rebase_transport Qb lnBb Mb Mr b1 b2 a)
                  (rebase_transport Qb lnBb Mb Mr b1 b2 b)).
  { apply continuity_implies_RiemannInt; [lra | intros x _; apply ell_K_integrand_cont; exact Hk]. }
  transitivity (RiemannInt pr2).
  - apply (rebase_integral_transport Qb lnBb Mb Mr b1 b2 (ell_K_integrand k) a b pr1 pr2 HQ Hab).
    intros x _; apply ell_K_integrand_cont; exact Hk.
  - unfold ell_K.
    apply (RiemannInt_congr_le _ _ _ 0 _ (PI / 2) pr2 (ell_K_int_pr k Hk) ltac:(lra) HTa HTb).
    intros x _; reflexivity.
Qed.

(** ========================================================================= *)
(** 4. CONSTRUCTIVE GAUSS AGM, HYPERBOLIC STEP & CF/KUTTAKA CERTIFICATES      *)
(** ========================================================================= *)

Definition agm_step (p : R * R) : R * R :=
  ((fst p + snd p) / 2, sqrt (fst p * snd p)).

Fixpoint agm_pair (a0 b0 : R) (n : nat) : R * R :=
  match n with
  | O => (a0, b0)
  | S k => agm_step (agm_pair a0 b0 k)
  end.

Definition agm_a (a0 b0 : R) (n : nat) : R := fst (agm_pair a0 b0 n).
Definition agm_b (a0 b0 : R) (n : nat) : R := snd (agm_pair a0 b0 n).

Lemma am_gm_order : forall x y,
  0 < y -> y <= x ->
  y <= sqrt (x * y) /\ sqrt (x * y) <= (x + y) / 2 /\ (x + y) / 2 <= x.
Proof.
  intros x y Hy Hle.
  assert (Hxy : 0 < x * y) by nra.
  assert (Hsq : 0 < sqrt (x * y)) by (apply sqrt_lt_R0; exact Hxy).
  split.
  - rewrite <- (sqrt_square y) at 1 by lra. apply sqrt_le_1_alt. nra.
  - split; [| lra].
    destruct (Rle_lt_dec (sqrt (x * y)) ((x + y) / 2)) as [Hok | Hbad]; [exact Hok |].
    exfalso.
    assert (H1 : ((x + y) / 2) * ((x + y) / 2) < sqrt (x * y) * sqrt (x * y)) by nra.
    rewrite sqrt_sqrt in H1 by lra.
    pose proof (Rle_0_sqr (x - y)) as Hd. unfold Rsqr in Hd. nra.
Qed.

Lemma agm_step_order : forall a0 b0 n,
  0 < b0 -> b0 <= a0 ->
  b0 <= agm_b a0 b0 n /\
  agm_b a0 b0 n <= agm_b a0 b0 (S n) /\
  agm_b a0 b0 (S n) <= agm_a a0 b0 (S n) /\
  agm_a a0 b0 (S n) <= agm_a a0 b0 n /\
  agm_a a0 b0 n <= a0.
Proof.
  intros a0 b0 n Hb0 Hle.
  assert (Hinv : forall k, b0 <= agm_b a0 b0 k /\ agm_b a0 b0 k <= agm_a a0 b0 k /\ agm_a a0 b0 k <= a0).
  { induction k as [| m [Hb [Hba Ha]]].
    - unfold agm_a, agm_b; cbn; lra.
    - unfold agm_a, agm_b; cbn [agm_pair agm_step fst snd].
      destruct (am_gm_order (fst (agm_pair a0 b0 m)) (snd (agm_pair a0 b0 m))
                  ltac:(unfold agm_b in Hb; lra) Hba) as [H1 [H2 H3]].
      unfold agm_a, agm_b in *; lra. }
  destruct (Hinv n) as [Hbn [Hban Han]].
  unfold agm_a, agm_b in *. cbn [agm_pair agm_step fst snd].
  destruct (am_gm_order (fst (agm_pair a0 b0 n)) (snd (agm_pair a0 b0 n))
              ltac:(lra) Hban) as [H1 [H2 H3]].
  repeat split; lra.
Qed.

Lemma agm_gap_bound : forall a0 b0 n,
  0 < b0 -> b0 <= a0 ->
  agm_a a0 b0 n - agm_b a0 b0 n <= (a0 - b0) / pow 2 n.
Proof.
  intros a0 b0 n Hb0 Hle. induction n as [| k IH].
  - unfold agm_a, agm_b; cbn; lra.
  - destruct (agm_step_order a0 b0 k Hb0 Hle) as [_ [Hb_inc [Hba [Ha_dec _]]]].
    assert (H1 : agm_a a0 b0 (S k) - agm_b a0 b0 (S k) <= (agm_a a0 b0 k - agm_b a0 b0 k) / 2).
    { unfold agm_a, agm_b in *. cbn [agm_pair agm_step fst snd] in *. lra. }
    eapply Rle_trans; [exact H1 |].
    change (pow 2 (S k)) with (2 * pow 2 k).
    assert (H2k : 0 < pow 2 k) by (apply pow_lt; lra).
    replace ((a0 - b0) / (2 * pow 2 k)) with (((a0 - b0) / pow 2 k) / 2) by (field; lra).
    lra.
Qed.

Theorem agm_converges_sig : forall a0 b0,
  0 < b0 -> b0 <= a0 ->
  { L : R | 0 < L /\ Un_cv (agm_a a0 b0) L /\ Un_cv (agm_b a0 b0) L }.
Proof.
  intros a0 b0 Hb0 Hle.
  assert (Hgrow : Un_growing (agm_b a0 b0)).
  { intro n. destruct (agm_step_order a0 b0 n Hb0 Hle) as [_ [Hb _]]. exact Hb. }
  assert (Hbd : bound (EUn (agm_b a0 b0))).
  { exists a0. intros y [n ->].
    destruct (agm_step_order a0 b0 n Hb0 Hle) as [_ [Hb_inc [Hba [Ha_dec Ha]]]]. lra. }
  destruct (completeness (EUn (agm_b a0 b0)) Hbd
              (ex_intro _ (agm_b a0 b0 0%nat) (ex_intro _ 0%nat eq_refl))) as [L HL_lub].
  pose proof (Un_cv_crit_lub (agm_b a0 b0) Hgrow L HL_lub) as HL_b.
  assert (HL_pos : 0 < L).
  { destruct HL_lub as [Hub _].
    assert (Hb0_le : agm_b a0 b0 0%nat <= L)
      by (apply Hub; exists 0%nat; reflexivity).
    unfold agm_b in Hb0_le; cbn in Hb0_le; lra. }
  assert (HL_a : Un_cv (agm_a a0 b0) L).
  { intros eps Heps.
    destruct (HL_b (eps / 2) ltac:(lra)) as [N1 HN1].
    destruct (archimed (2 * (a0 - b0) / eps)) as [HN2 _].
    set (N2 := Z.to_nat (up (2 * (a0 - b0) / eps))).
    exists (Nat.max N1 N2). intros k Hk.
    pose proof (HN1 k ltac:(lia)) as Hb_d.
    destruct (agm_step_order a0 b0 k Hb0 Hle) as [_ [Hb_inc [Hba [Ha_dec _]]]].
    pose proof (agm_gap_bound a0 b0 k Hb0 Hle) as Hgap.
    assert (Hpow_gt : INR k < pow 2 k) by apply INR_lt_pow2.
    assert (Hk_ge : IZR (up (2 * (a0 - b0) / eps)) <= INR k).
    { assert (Hup_nonneg : (0 <= up (2 * (a0 - b0) / eps))%Z).
      { assert (0 <= 2 * (a0 - b0) / eps).
        { unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]. }
        apply le_IZR; simpl IZR; lra. }
      rewrite INR_IZR_INZ. apply IZR_le.
      unfold N2 in Hk. lia. }
    assert (Hgap_eps : (a0 - b0) / pow 2 k < eps / 2).
    { destruct (Req_dec a0 b0) as [-> | Hneq].
      - replace ((b0 - b0) / pow 2 k) with 0 by (unfold Rdiv; ring). lra.
      - assert (Hpow_pos : 0 < pow 2 k) by (apply pow_lt; lra).
        apply (Rmult_lt_reg_r (pow 2 k)); [exact Hpow_pos |].
        replace ((a0 - b0) / pow 2 k * pow 2 k) with (a0 - b0) by (field; lra).
        apply (Rmult_lt_reg_r (/ (eps / 2))); [apply Rinv_0_lt_compat; lra |].
        replace ((a0 - b0) * / (eps / 2)) with (2 * (a0 - b0) / eps) by (field; lra).
        replace (eps / 2 * pow 2 k * / (eps / 2)) with (pow 2 k) by (field; lra).
        lra. }
    unfold R_dist in *.
    pose proof (Rabs_triang (agm_a a0 b0 k - agm_b a0 b0 k) (agm_b a0 b0 k - L)) as Htri.
    replace (agm_a a0 b0 k - agm_b a0 b0 k + (agm_b a0 b0 k - L))
      with (agm_a a0 b0 k - L) in Htri by ring.
    rewrite (Rabs_pos_eq (agm_a a0 b0 k - agm_b a0 b0 k)) in Htri by lra. lra. }
  exists L; repeat split; assumption.
Qed.

Definition agm_val (a0 b0 : R) (Hb0 : 0 < b0) (Hle : b0 <= a0) : R :=
  proj1_sig (agm_converges_sig a0 b0 Hb0 Hle).

Lemma agm_pair_homog : forall c a0 b0 n,
  0 < c ->
  agm_a (c * a0) (c * b0) n = c * agm_a a0 b0 n /\
  agm_b (c * a0) (c * b0) n = c * agm_b a0 b0 n.
Proof.
  intros c a0 b0 n Hc. induction n as [| k [IHa IHb]].
  - unfold agm_a, agm_b; cbn; split; ring.
  - unfold agm_a, agm_b in *; cbn [agm_pair agm_step fst snd] in *.
    rewrite IHa, IHb. split; [field |].
    replace (c * fst (agm_pair a0 b0 k) * (c * snd (agm_pair a0 b0 k)))
      with ((c * c) * (fst (agm_pair a0 b0 k) * snd (agm_pair a0 b0 k))) by ring.
    rewrite sqrt_mult_alt by nra.
    rewrite sqrt_square by lra. reflexivity.
Qed.

Theorem agm_homog : forall c a0 b0 (Hc : 0 < c)
  (Hb0 : 0 < b0) (Hle : b0 <= a0)
  (Hcb : 0 < c * b0) (Hcle : c * b0 <= c * a0),
  agm_val (c * a0) (c * b0) Hcb Hcle = c * agm_val a0 b0 Hb0 Hle.
Proof.
  intros c a0 b0 Hc Hb0 Hle Hcb Hcle.
  unfold agm_val.
  destruct (agm_converges_sig (c * a0) (c * b0) Hcb Hcle) as [L1 [HL1 [Ha1 Hb1]]].
  destruct (agm_converges_sig a0 b0 Hb0 Hle) as [L2 [HL2 [Ha2 Hb2]]].
  cbn [proj1_sig].
  assert (Hsc : Un_cv (agm_a (c * a0) (c * b0)) (c * L2)).
  { intros eps Heps.
    destruct (Ha2 (eps / c) ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN].
    exists N. intros k Hk.
    destruct (agm_pair_homog c a0 b0 k Hc) as [Heq _].
    rewrite Heq. unfold R_dist in *.
    replace (c * agm_a a0 b0 k - c * L2) with (c * (agm_a a0 b0 k - L2)) by ring.
    rewrite Rabs_mult, (Rabs_pos_eq c) by lra.
    pose proof (HN k Hk) as Hd.
    apply (Rmult_lt_reg_r (/ c)); [apply Rinv_0_lt_compat; exact Hc |].
    replace (c * Rabs (agm_a a0 b0 k - L2) * / c)
      with (Rabs (agm_a a0 b0 k - L2)) by (field; lra).
    exact Hd. }
  exact (UL_sequence _ _ _ Ha1 Hsc).
Qed.

Theorem agm_rebase_cosh_ratio : forall Qb lnBb Mb b,
  0 < Qb ->
  agm_a (calpha Qb lnBb Mb b) (calpha Qb lnBb Mb (cline_reflect Mb b)) 1%nat /
  agm_b (calpha Qb lnBb Mb b) (calpha Qb lnBb Mb (cline_reflect Mb b)) 1%nat =
    rebase_cosh Qb lnBb Mb b.
Proof.
  intros Qb lnBb Mb b HQ.
  unfold agm_a, agm_b; cbn [agm_pair agm_step fst snd].
  assert (Hprod : calpha Qb lnBb Mb b * calpha Qb lnBb Mb (cline_reflect Mb b) = 1).
  { unfold calpha, P00F_TwoReadings.geo, cline_reflect.
    rewrite <- exp_plus.
    replace (lnBb * (b - Mb) / Qb + lnBb * (2 * Mb - b - Mb) / Qb) with 0 by (field; lra).
    apply exp_0. }
  rewrite Hprod, sqrt_1.
  unfold rebase_cosh. field.
Qed.

Definition landen_cayley_modulus (k : R) : R :=
  (1 - sqrt (1 - k * k)) / (1 + sqrt (1 - k * k)).

Theorem landen_hyperbolic_lambert_cf_cv : forall x,
  Un_cv (fun n =>
    (1 - (lambert_tanh_cf (x / 2) n) * (lambert_tanh_cf (x / 2) n)) /
    (1 + (lambert_tanh_cf (x / 2) n) * (lambert_tanh_cf (x / 2) n)))
    (/ sbp_cosh x).
Proof.
  intro x.
  set (t := sbp_tanh (x / 2)).
  set (s := lambert_tanh_cf (x / 2)).
  assert (Hs_cv : Un_cv s t) by (unfold s, t; apply lambert_tanh_cf_converges).
  assert (Hs2_cv : Un_cv (fun n => s n * s n) (t * t)) by (apply CV_mult; exact Hs_cv).
  assert (Hlim_eq : (1 - t * t) / (1 + t * t) = / sbp_cosh x).
  { destruct (stereo_hyp_rapidity_exact x) as [Hx _].
    unfold stereo_hyp_x in Hx. fold t in Hx.
    pose proof (sbp_cosh_pos x) as Hc.
    destruct (sbp_tanh_bounds (x / 2)) as [Ht1 Ht2]. fold t in Ht1, Ht2.
    assert (H1t : 1 - t * t <> 0) by nra.
    assert (H2t : 1 + t * t <> 0) by nra.
    rewrite <- Hx. field; split; assumption. }
  rewrite <- Hlim_eq.
  apply Un_cv_div.
  - pose proof (Rle_0_sqr t) as Ht2. unfold Rsqr in Ht2. lra.
  - apply CV_minus; [apply Un_cv_const | exact Hs2_cv].
  - apply CV_plus; [apply Un_cv_const | exact Hs2_cv].
Qed.

Section EllipticKuttaka.
  Local Open Scope Z_scope.

  Theorem ec_rational_point_kuttaka_coprime : forall m n : Z,
    0 < n -> Z.gcd m n = 1 ->
    let st := kuttaka_ext_iter (Z.to_nat (Z.abs n)) m n in
    Z.abs (ke_a st) = 1 /\
    ke_a st = m11 (ke_M st) * m + m12 (ke_M st) * n.
  Proof.
    intros m n Hn Hgcd. cbv zeta.
    destruct (kuttaka_bezout_gcd m n) as [_ [Habs Hlin]].
    rewrite Hgcd in Habs. split; assumption.
  Qed.
End EllipticKuttaka.
