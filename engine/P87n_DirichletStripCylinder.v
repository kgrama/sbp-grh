(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87n_DirichletStripCylinder.v — Direct Critical-Strip Convergence of
    Non-Principal Dirichlet `L(s, chi)` on the Polar Complex Cylinder (`Re(s) > 0`)
    (P87 composed analysis series).

    Singular cylinder-native file (~150 lines, no contour integrals or analytic
    continuation boilerplate): for ANY non-principal Dirichlet cylinder character
    `chi` mod `M` (`P87k_DirichletCylinderL.is_dirichlet_cyl M chi` with zero
    period sum `c_sum_from1 (fun n => cyl_decode (chi n)) M = c_zero`),
      1. `dirichlet_char_sum_bounded`: `c_abs (S_chi N) <= INR M` for all `N`.
      2. `abel_summation_dirichlet`: exact summation-by-parts identity on `C`.
      3. `nat_cpow_neg_step_bound`: MVT cylinder step bound
           `c_abs (n^(-s) - (n+1)^(-s)) <= 2 * (sg + |t|) * n^(-(sg + 1))`.
      4. `dirichlet_L_converges_re_pos`: full complex convergence of
           `dirichlet_L_partial chi s` for ALL `0 < fst s` and ALL `snd s : R`
           (covering the entire critical strip `0 < Re(s) < 1` and `Re(s) = 1`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P87k_DirichletCylinderL
                        P87l_LandauCylinderCriterion.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. PERIODIC CANCELLATION & BOUNDED CHARACTER PARTIAL SUMS                 *)
(** ========================================================================= *)

Definition char_sum (chi : nat -> cyl_val) (N : nat) : C :=
  c_sum_from1 (fun n => cyl_decode (chi n)) N.

Lemma char_sum_shift : forall M chi,
  is_dirichlet_cyl M chi ->
  char_sum chi M = c_zero ->
  forall N, char_sum chi (N + M)%nat = char_sum chi N.
Proof.
  intros M chi Hchi Hzero.
  induction N as [| k IH].
  - cbn [Nat.add]. unfold char_sum in *. rewrite Hzero; reflexivity.
  - replace (S k + M)%nat with (S (k + M)) by lia.
    unfold char_sum, c_sum_from1 in *; cbn [c_sum].
    rewrite IH.
    assert (Hper : cyl_decode (chi (S (k + M))) = cyl_decode (chi (S k))).
    { apply (proj1 (cyl_equiv_iff_decode_eq _ _)).
      replace (S (k + M)) with (S k + M)%nat by lia.
      apply (dchi_per M chi Hchi). }
    rewrite Hper; reflexivity.
Qed.

Lemma char_sum_bounded : forall M chi,
  is_dirichlet_cyl M chi ->
  char_sum chi M = c_zero ->
  forall N, c_abs (char_sum chi N) <= INR M.
Proof.
  intros M chi Hchi Hzero N.
  pose proof (dchi_mod_pos M chi Hchi) as HM.
  assert (Hmod : forall r, (r <= M)%nat -> c_abs (char_sum chi r) <= INR M).
  { intros r Hr. unfold char_sum, c_sum_from1.
    eapply Rle_trans; [apply c_sum_triangle |].
    apply Rle_trans with (INR r); [| apply le_INR; exact Hr].
    clear Hr. induction r as [| k IH]; cbn [Rsum_nat]; [cbn [INR]; lra |].
    rewrite S_INR.
    pose proof (cyl_unit_or_zero_abs_le_1 (chi (S k)) (dchi_unit M chi Hchi (S k))); lra. }
  assert (Hrem : forall q r, char_sum chi (r + q * M)%nat = char_sum chi r).
  { induction q as [| q IH]; intros r.
    - replace (r + 0 * M)%nat with r by lia; reflexivity.
    - replace (r + S q * M)%nat with ((r + q * M) + M)%nat by lia.
      rewrite (char_sum_shift M chi Hchi Hzero), IH; reflexivity. }
  pose proof (Nat.div_mod N M ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound N M ltac:(lia)) as Hlt.
  replace N with (N mod M + (N / M) * M)%nat by lia.
  rewrite Hrem. apply Hmod; lia.
Qed.

(** ========================================================================= *)
(** 2. ABEL SUMMATION & CYLINDER STEP BOUND FOR `0 < Re(s)`                   *)
(** ========================================================================= *)

Lemma abel_summation_dirichlet : forall chi s N,
  dirichlet_L_partial chi (s) (S N) =
    c_add (c_mul (char_sum chi (S N)) (nat_cpow_neg (S N) s))
          (c_sum_from1 (fun n => c_mul (char_sum chi n)
                                       (c_sub (nat_cpow_neg n s) (nat_cpow_neg (S n) s))) N).
Proof.
  intros chi s. induction N as [| k IH].
  - unfold dirichlet_L_partial, dirichlet_partial, char_sum, c_sum_from1; cbn [c_sum].
    destruct (cyl_decode (chi 1%nat)), (nat_cpow_neg 1%nat s);
      unfold c_add, c_mul, c_zero; simpl; f_equal; ring.
  - unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1 in *.
    change (c_sum (fun k0 => c_mul (cyl_decode (chi (S k0))) (nat_cpow_neg (S k0) s)) (S (S k)))
      with (c_add (c_sum (fun k0 => c_mul (cyl_decode (chi (S k0))) (nat_cpow_neg (S k0) s)) (S k))
                  (c_mul (cyl_decode (chi (S (S k)))) (nat_cpow_neg (S (S k)) s))).
    rewrite IH.
    change (c_sum (fun k0 => c_mul (char_sum chi (S k0))
                                   (c_sub (nat_cpow_neg (S k0) s) (nat_cpow_neg (S (S k0)) s))) (S k))
      with (c_add (c_sum (fun k0 => c_mul (char_sum chi (S k0))
                                          (c_sub (nat_cpow_neg (S k0) s) (nat_cpow_neg (S (S k0)) s))) k)
                  (c_mul (char_sum chi (S k))
                         (c_sub (nat_cpow_neg (S k) s) (nat_cpow_neg (S (S k)) s)))).
    assert (Hcs : char_sum chi (S (S k)) = c_add (char_sum chi (S k)) (cyl_decode (chi (S (S k))))).
    { unfold char_sum, c_sum_from1; reflexivity. }
    rewrite Hcs.
    destruct (char_sum chi (S k)), (cyl_decode (chi (S (S k)))),
             (nat_cpow_neg (S k) s), (nat_cpow_neg (S (S k)) s),
             (c_sum (fun k0 => c_mul (char_sum chi (S k0))
                                     (c_sub (nat_cpow_neg (S k0) s) (nat_cpow_neg (S (S k0)) s))) k);
      unfold c_add, c_sub, c_mul; simpl; f_equal; ring.
Qed.

Lemma nat_cpow_neg_step_bound : forall sg t n,
  0 < sg -> (1 <= n)%nat ->
  c_abs (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t))) <=
    2 * (sg + Rabs t) * radial_decay (sg + 1) (n - 1)%nat.
Proof.
  intros sg t n Hsg Hn.
  assert (Hn0 : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Hnlt : INR n < INR (S n)) by (apply lt_INR; lia).
  assert (Hderiv : forall x, 0 < x ->
    derivable_pt_lim (fun u => fst (r_cpow u (- sg, - t))) x
      ((- sg * cos (- t * ln x) + t * sin (- t * ln x)) * exp (- sg * ln x) / x) /\
    derivable_pt_lim (fun u => snd (r_cpow u (- sg, - t))) x
      ((- sg * sin (- t * ln x) - t * cos (- t * ln x)) * exp (- sg * ln x) / x)).
  { intros x Hx.
    assert (Hexp : derivable_pt_lim (fun u => exp (- sg * ln u)) x (exp (- sg * ln x) * (- sg * / x)))
      by (apply (derivable_pt_lim_comp (fun u => - sg * ln u) exp x);
          [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_exp]).
    assert (Hcos : derivable_pt_lim (fun u => cos (- t * ln u)) x (- sin (- t * ln x) * (- t * / x)))
      by (apply (derivable_pt_lim_comp (fun u => - t * ln u) cos x);
          [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_cos]).
    assert (Hsin : derivable_pt_lim (fun u => sin (- t * ln u)) x (cos (- t * ln x) * (- t * / x)))
      by (apply (derivable_pt_lim_comp (fun u => - t * ln u) sin x);
          [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_sin]).
    split.
    - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hcos).
      intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
      rewrite !r_cpow_cartesian; cbn [fst snd].
      replace ((- sg * cos (- t * ln x) + t * sin (- t * ln x)) * exp (- sg * ln x) / x)
        with (exp (- sg * ln x) * (- sg * / x) * cos (- t * ln x) +
              exp (- sg * ln x) * (- sin (- t * ln x) * (- t * / x))) by (field; lra).
      apply Hdel; assumption.
    - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hsin).
      intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
      rewrite !r_cpow_cartesian; cbn [fst snd].
      replace ((- sg * sin (- t * ln x) - t * cos (- t * ln x)) * exp (- sg * ln x) / x)
        with (exp (- sg * ln x) * (- sg * / x) * sin (- t * ln x) +
              exp (- sg * ln x) * (cos (- t * ln x) * (- t * / x))) by (field; lra).
      apply Hdel; assumption. }
  assert (Hdec : forall c, INR n < c -> exp (- sg * ln c) / c <= radial_decay (sg + 1) (n - 1)%nat).
  { intros c Hc. unfold radial_decay. replace (S (n - 1)) with n by lia.
    unfold Rdiv. replace (/ c) with (exp (- ln c)) by (rewrite exp_Ropp, exp_ln by lra; reflexivity).
    rewrite <- exp_plus.
    replace (- sg * ln c + - ln c) with (- (sg + 1) * ln c) by ring.
    pose proof (ln_increasing (INR n) c Hn0 Hc).
    left; apply exp_increasing; nra. }
  assert (Hre_bd : Rabs (fst (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t)))) <=
                   (sg + Rabs t) * radial_decay (sg + 1) (n - 1)%nat).
  { replace (fst (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t))))
      with (fst (r_cpow (INR n) (- sg, - t)) - fst (r_cpow (INR (S n)) (- sg, - t)))
      by (change (nat_cpow_neg n (sg, t)) with (r_cpow (INR n) (- sg, - t));
          change (nat_cpow_neg (S n) (sg, t)) with (r_cpow (INR (S n)) (- sg, - t));
          destruct (r_cpow (INR n) (- sg, - t)), (r_cpow (INR (S n)) (- sg, - t)); reflexivity).
    rewrite Rabs_minus_sym.
    destruct (MVT_cor2 (fun u => fst (r_cpow u (- sg, - t)))
                (fun u => (- sg * cos (- t * ln u) + t * sin (- t * ln u)) * exp (- sg * ln u) / u)
                (INR n) (INR (S n)) Hnlt (fun c Hc => proj1 (Hderiv c ltac:(lra))))
      as [c [Hdiff [Hc1 Hc2]]].
    rewrite Hdiff, S_INR; replace (INR n + 1 - INR n) with 1 by ring; rewrite Rmult_1_r.
    unfold Rdiv; rewrite !Rabs_mult.
    pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
    assert (Htrig : Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) <= sg + Rabs t).
    { eapply Rle_trans; [apply Rabs_triang |].
      rewrite !Rabs_mult, Rabs_Ropp, Rabs_pos_eq by lra.
      assert (Hc : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hs : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      pose proof (Rabs_pos t); nra. }
    rewrite Rabs_pos_eq with (x := exp (- sg * ln c)) by (left; apply exp_pos).
    rewrite Rabs_pos_eq with (x := / c) by (left; apply Rinv_0_lt_compat; lra).
    pose proof (Hdec c Hc1) as Hd. unfold Rdiv in Hd.
    replace (Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * exp (- sg * ln c) * / c)
      with (Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * (exp (- sg * ln c) * / c)) by ring.
    apply Rmult_le_compat; [apply Rabs_pos | left; apply Rmult_lt_0_compat; [apply exp_pos | apply Rinv_0_lt_compat; lra] | exact Htrig | exact Hd]. }
  assert (Him_bd : Rabs (snd (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t)))) <=
                   (sg + Rabs t) * radial_decay (sg + 1) (n - 1)%nat).
  { replace (snd (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t))))
      with (snd (r_cpow (INR n) (- sg, - t)) - snd (r_cpow (INR (S n)) (- sg, - t)))
      by (change (nat_cpow_neg n (sg, t)) with (r_cpow (INR n) (- sg, - t));
          change (nat_cpow_neg (S n) (sg, t)) with (r_cpow (INR (S n)) (- sg, - t));
          destruct (r_cpow (INR n) (- sg, - t)), (r_cpow (INR (S n)) (- sg, - t)); reflexivity).
    rewrite Rabs_minus_sym.
    destruct (MVT_cor2 (fun u => snd (r_cpow u (- sg, - t)))
                (fun u => (- sg * sin (- t * ln u) - t * cos (- t * ln u)) * exp (- sg * ln u) / u)
                (INR n) (INR (S n)) Hnlt (fun c Hc => proj2 (Hderiv c ltac:(lra))))
      as [c [Hdiff [Hc1 Hc2]]].
    rewrite Hdiff, S_INR; replace (INR n + 1 - INR n) with 1 by ring; rewrite Rmult_1_r.
    unfold Rdiv; rewrite !Rabs_mult.
    pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
    assert (Htrig : Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) <= sg + Rabs t).
    { replace (- sg * sin (- t * ln c) - t * cos (- t * ln c))
        with (- sg * sin (- t * ln c) + (- t) * cos (- t * ln c)) by ring.
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite !Rabs_mult, !Rabs_Ropp, Rabs_pos_eq by lra.
      assert (Hc : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      assert (Hs : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
      pose proof (Rabs_pos t); nra. }
    rewrite Rabs_pos_eq with (x := exp (- sg * ln c)) by (left; apply exp_pos).
    rewrite Rabs_pos_eq with (x := / c) by (left; apply Rinv_0_lt_compat; lra).
    pose proof (Hdec c Hc1) as Hd. unfold Rdiv in Hd.
    replace (Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * exp (- sg * ln c) * / c)
      with (Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * (exp (- sg * ln c) * / c)) by ring.
    apply Rmult_le_compat; [apply Rabs_pos | left; apply Rmult_lt_0_compat; [apply exp_pos | apply Rinv_0_lt_compat; lra] | exact Htrig | exact Hd]. }
  destruct (c_sub (nat_cpow_neg n (sg, t)) (nat_cpow_neg (S n) (sg, t))) as [a b];
    unfold c_abs, c_norm2; cbn [fst snd] in *.
  apply Rle_trans with (Rabs a + Rabs b); [| lra].
  rewrite <- (sqrt_square (Rabs a + Rabs b))
    by (pose proof (Rabs_pos a); pose proof (Rabs_pos b); lra).
  apply sqrt_le_1_alt.
  assert (Ha : a * a = Rabs a * Rabs a)
    by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr a); unfold Rsqr in *; lra); reflexivity).
  assert (Hb : b * b = Rabs b * Rabs b)
    by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr b); unfold Rsqr in *; lra); reflexivity).
  pose proof (Rabs_pos a); pose proof (Rabs_pos b); nra.
Qed.

(** ========================================================================= *)
(** 3. MAIN THEOREM: `L(s, chi)` CONVERGES FOR ALL `0 < Re(s)`                *)
(** ========================================================================= *)

Theorem dirichlet_L_converges_re_pos : forall M chi s,
  is_dirichlet_cyl M chi ->
  char_sum chi M = c_zero ->
  0 < fst s ->
  exists L : C, c_lim (dirichlet_L_partial chi s) L.
Proof.
  intros M chi [sg t] Hchi Hzero Hsg; cbn [fst snd] in *.
  destruct (pseries_converges_gt_1 (sg + 1) ltac:(lra)) as [S1 HS1].
  assert (HS1_le : forall N, Rsum_nat (radial_decay (sg + 1)) N <= S1).
  { intros N. destruct (Rle_lt_dec (Rsum_nat (radial_decay (sg + 1)) N) S1) as [Hle | Hgt];
      [exact Hle | exfalso].
    destruct (HS1 ((Rsum_nat (radial_decay (sg + 1)) N - S1) / 2) ltac:(lra)) as [K HK].
    specialize (HK (Nat.max N K) ltac:(lia)).
    pose proof (Rsum_nat_mono (radial_decay (sg + 1)) N (Nat.max N K)
                  (radial_decay_nonneg (sg + 1)) ltac:(lia)).
    unfold R_dist in HK; destruct (Rabs_def2 _ _ HK); lra. }
  set (C0 := INR M * (2 * (sg + Rabs t))).
  assert (HC0 : 0 <= C0) by (unfold C0; pose proof (pos_INR M); pose proof (Rabs_pos t); nra).
  set (term := fun k => c_mul (char_sum chi (S k))
                              (c_sub (nat_cpow_neg (S k) (sg, t)) (nat_cpow_neg (S (S k)) (sg, t)))).
  assert (Hterm_bd : forall k, c_abs (term k) <= C0 * radial_decay (sg + 1) k).
  { intros k. unfold term; rewrite c_abs_mul.
    pose proof (char_sum_bounded M chi Hchi Hzero (S k)) as Hcb.
    pose proof (nat_cpow_neg_step_bound sg t (S k) Hsg ltac:(lia)) as Hsb.
    replace (S k - 1)%nat with k in Hsb by lia.
    unfold C0; replace (INR M * (2 * (sg + Rabs t)) * radial_decay (sg + 1) k)
      with (INR M * (2 * (sg + Rabs t) * radial_decay (sg + 1) k)) by ring.
    apply Rmult_le_compat; [apply c_abs_nonneg | apply c_abs_nonneg | exact Hcb | exact Hsb]. }
  assert (Hg_bd : forall N, Rsum_nat (fun k => C0 * radial_decay (sg + 1) k) N <= C0 * S1).
  { intros N.
    assert (Hsc : Rsum_nat (fun k => C0 * radial_decay (sg + 1) k) N =
                  C0 * Rsum_nat (radial_decay (sg + 1)) N).
    { induction N as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]. }
    rewrite Hsc; apply Rmult_le_compat_l; [exact HC0 | apply HS1_le]. }
  destruct (Rsum_converges_of_dom_bound
              (fun k => fst (term k)) (fun k => C0 * radial_decay (sg + 1) k) (C0 * S1)
              (fun k => Rle_trans _ _ _ (proj1 (c_abs_components (term k))) (Hterm_bd k))
              Hg_bd) as [Lr HLr].
  destruct (Rsum_converges_of_dom_bound
              (fun k => snd (term k)) (fun k => C0 * radial_decay (sg + 1) k) (C0 * S1)
              (fun k => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components (term k)))) (Hterm_bd k))
              Hg_bd) as [Li HLi].
  assert (Hbd_cv : Un_cv (fun N => c_abs (c_mul (char_sum chi (S N)) (nat_cpow_neg (S N) (sg, t)))) 0).
  { intros eps Heps.
    assert (Hexp_cv : Un_cv (fun N => exp (- sg * ln (INR (S N)))) 0).
    { intros e0 He0.
      destruct (archimed (exp (/ sg * ln (/ e0 + 1)))) as [Hu _].
      exists (Z.to_nat (Z.max 0 (up (exp (/ sg * ln (/ e0 + 1)))))).
      intros n Hn; unfold R_dist; rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
      assert (Hbig : exp (/ sg * ln (/ e0 + 1)) < INR (S n)).
      { apply Rlt_le_trans with (IZR (up (exp (/ sg * ln (/ e0 + 1))))); [exact Hu |].
        apply Rle_trans with (IZR (Z.max 0 (up (exp (/ sg * ln (/ e0 + 1)))))); [apply IZR_le; lia |].
        rewrite INR_IZR_INZ; apply IZR_le; rewrite <- (Z2Nat.id (Z.max 0 _)) by lia; lia. }
      assert (Hln : ln (/ e0 + 1) < sg * ln (INR (S n))).
      { apply (Rmult_lt_reg_l (/ sg)); [apply Rinv_0_lt_compat; exact Hsg |].
        rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
        rewrite <- (ln_exp (/ sg * ln (/ e0 + 1))).
        apply ln_increasing; [apply exp_pos | exact Hbig]. }
      apply Rlt_trans with (/ (/ e0 + 1)).
      - replace (- sg * ln (INR (S n))) with (- (sg * ln (INR (S n)))) by ring.
        rewrite exp_Ropp.
        replace (/ (/ e0 + 1)) with (/ exp (ln (/ e0 + 1)))
          by (rewrite exp_ln by (pose proof (Rinv_0_lt_compat e0 He0); lra); reflexivity).
        apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; apply exp_pos | apply exp_increasing; exact Hln].
      - apply (Rmult_lt_reg_l (/ e0 + 1)); [pose proof (Rinv_0_lt_compat e0 He0); lra |].
        rewrite Rinv_r by (pose proof (Rinv_0_lt_compat e0 He0); lra).
        replace ((/ e0 + 1) * e0) with (1 + e0) by (field; lra); lra. }
    destruct (Hexp_cv (eps / (INR M + 1)) ltac:(apply Rdiv_lt_0_compat; [exact Heps | pose proof (pos_INR M); lra])) as [N HN].
    exists N. intros n Hn; specialize (HN n Hn); unfold R_dist in *.
    rewrite Rminus_0_r, Rabs_pos_eq by apply c_abs_nonneg.
    rewrite Rminus_0_r, Rabs_pos_eq in HN by (left; apply exp_pos).
    rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
    pose proof (char_sum_bounded M chi Hchi Hzero (S n)) as Hcb.
    pose proof (exp_pos (- sg * ln (INR (S n)))).
    apply Rle_lt_trans with ((INR M + 1) * exp (- sg * ln (INR (S n)))); [nra |].
    apply (Rmult_lt_reg_l (/ (INR M + 1))); [apply Rinv_0_lt_compat; pose proof (pos_INR M); lra |].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by (pose proof (pos_INR M); lra).
    replace (/ (INR M + 1) * eps) with (eps / (INR M + 1)) by (field; pose proof (pos_INR M); lra).
    exact HN. }
  exists (Lr, Li). split; intros eps Heps.
  - destruct (HLr (eps / 2) ltac:(lra)) as [N1 HN1].
    destruct (Hbd_cv (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (S (Nat.max N1 N2)). intros n Hn.
    destruct n as [| n']; [lia |].
    rewrite abel_summation_dirichlet; unfold c_add, c_sum_from1; cbn [fst].
    change (fun k => c_mul (char_sum chi (S k)) (c_sub (nat_cpow_neg (S k) (sg, t)) (nat_cpow_neg (S (S k)) (sg, t)))) with term.
    rewrite (proj1 (c_sum_components term n')).
    specialize (HN1 n' ltac:(lia)); specialize (HN2 n' ltac:(lia)).
    unfold R_dist in *; rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg.
    replace (fst (c_mul (char_sum chi (S n')) (nat_cpow_neg (S n') (sg, t))) +
             Rsum_nat (fun k => fst (term k)) n' - Lr)
      with (fst (c_mul (char_sum chi (S n')) (nat_cpow_neg (S n') (sg, t))) +
            (Rsum_nat (fun k => fst (term k)) n' - Lr)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |].
    pose proof (proj1 (c_abs_components (c_mul (char_sum chi (S n')) (nat_cpow_neg (S n') (sg, t))))); lra.
  - destruct (HLi (eps / 2) ltac:(lra)) as [N1 HN1].
    destruct (Hbd_cv (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (S (Nat.max N1 N2)). intros n Hn.
    destruct n as [| n']; [lia |].
    rewrite abel_summation_dirichlet; unfold c_add, c_sum_from1; cbn [snd].
    change (fun k => c_mul (char_sum chi (S k)) (c_sub (nat_cpow_neg (S k) (sg, t)) (nat_cpow_neg (S (S k)) (sg, t)))) with term.
    rewrite (proj2 (c_sum_components term n')).
    specialize (HN1 n' ltac:(lia)); specialize (HN2 n' ltac:(lia)).
    unfold R_dist in *; rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg.
    replace (snd (c_mul (char_sum chi (S n')) (nat_cpow_neg (S n') (sg, t))) +
             Rsum_nat (fun k => snd (term k)) n' - Li)
      with (snd (c_mul (char_sum chi (S n')) (nat_cpow_neg (S n') (sg, t))) +
            (Rsum_nat (fun k => snd (term k)) n' - Li)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |].
    pose proof (proj1 (proj2 (c_abs_components (c_mul (char_sum chi (S n')) (nat_cpow_neg (S n') (sg, t)))))); lra.
Qed.
