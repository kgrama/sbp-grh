(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125o_PrimeCylinderSpectralBridge.v — Unconditional Prime-Cylinder to
 *   Spectral Abel-Mellin, Energy, Pole-Subtracted Bohr, and Two-Sided
 *   Critical-Strip Bridge.
 *
 *  Connects the prime-position cylinder ([P02b_PrimePositionCylinder],
 *  [P87ar_PrimeCylinderSum]) directly to the unbounded spectral Fourier /
 *  Bohr / FFT machinery ([P125l1]–[P125n3]) and the critical-strip analytic
 *  continuation, two-sided zero-trapping, and functional-equation modules
 *  ([P87d], [P87e], [P87g], [P87j], [P87am4], [P87ao], [P87ap3], [P87ap3a]):
 *
 *    1. Exact discrete Abel-Mellin transform from prime-cylinder Chebyshev
 *       [psi(N, chi)] and [psi(N) - N] to [-L'/L] and [-zeta'/zeta - zeta]
 *       on [Re(s) > 1] ([prime_cylinder_psi_abel_mellin_eq_neg_log_deriv],
 *       [prime_cylinder_psi_sub_x_pole_cancelled_spectral]).
 *    2. Finite prime-cylinder spectral energy bounded unconditionally by the
 *       unbounded Bohr / radix-4 / radix-13 Parseval energy
 *       ([prime_cylinder_energy_le_spectral_parseval]), plus exact
 *       pole-subtracted Bohr-Fourier spiking on prime powers and vanishing
 *       off prime powers ([pole_subtracted_spectral_bohr_spikes]).
 *    3. Unconditional two-sided critical-strip zero trapping combining the
 *       low-height band ([P87g]), polylogarithmic right collar ([P87j5]),
 *       and mirror symmetry ([P87d]) ([critical_strip_two_sided_zero_trapping]),
 *       packaged with analytic continuation ([P87ap3], [P87ap3a]), primitive
 *       Mellin-theta ([P87ao]), and odd-prime quadratic collar CF ([P87am4])
 *       into [prime_cylinder_spectral_unconditional_bridge].
 *
 *  Every theorem in this module is 100% unconditional. Note honestly that
 *  closing the remaining critical-strip interior [delta <= Re(s) <= 1 - delta]
 *  to [Re(s) = 1/2] (RH / GRH) remains open.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries SeqProp Ranalysis1 RiemannInt.
From SBP Require Import N01_SignMirrorLine
                        N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        N13a_KuttakaSolverLine
                        N13b_RamanujanCFLine
                        N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P85f_ComplexDirichlet
                        P85n1_PrimeAbelCancel
                        P87c_PsiEtaModular
                        P87d_EtaZeroMirror
                        P87e_CylinderEta
                        P87g_LowHeightZeroFree
                        P87j_BoundaryNonVanishing
                        P87k_DirichletCylinderL
                        P87o_QuadraticDirichletCylinder
                        P87w_EulerLogDeriv
                        P87ae2_StripWeilCollarCF
                        P87am3_DirichletPolylogBoundsCore
                        P87am4_DirichletAllTCollar
                        P87an1_ComplexPrimitiveCylCore
                        P87ao_ComplexPrimitiveFunctionalEq
                        P87ap2_HolomorphicBoxIdentity
                        P87ap3a_DirichletLogDerivHol
                        P87ap3_ZetaRegAndDirichletHol
                        P87ar_PrimeCylinderSum
                        P125l1_UnboundedDirichletCore
                        P125l3_UnboundedBohrFourier
                        P125l4_UnboundedGaussFourierZeta
                        P125m3_UnboundedRadixFftTowers
                        P125n1_LogDerivPrimeCylinderCore
                        P125n2_LogDerivUnboundedFftAndBohr
                        P125n3_LogDerivGaussMellinEulerBridge.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. PRIME-CYLINDER CHEBYSHEV psi(N, chi) & ABEL-MELLIN TRANSFORM TO -L'/L  *)
(** ========================================================================= *)

Definition psi_char (chi : nat -> cyl_val) (N : nat) : C :=
  c_sum_from1 (fun n => c_scale (von_mangoldt n) (cyl_decode (chi n))) N.

Lemma chi_triv_decode_one : forall n : nat,
  cyl_decode (chi_triv n) = c_one.
Proof.
  intro n; unfold chi_triv.
  change (cyl_decode (cyl_finite 0 0)) with (c_exp_cyl 0 0).
  rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0.
  unfold c_one; f_equal; ring.
Qed.

Lemma chebyshev_psi_0 : chebyshev_psi 0 = 0.
Proof.
  reflexivity.
Qed.

Lemma chebyshev_psi_S : forall N : nat,
  chebyshev_psi (S N) = chebyshev_psi N + von_mangoldt (S N).
Proof.
  intro N; unfold chebyshev_psi.
  rewrite seq_S, map_app, Rsum_l_app.
  replace (1 + N)%nat with (S N) by lia.
  cbn [map Rsum_l]; ring.
Qed.

Lemma psi_triv_eq_chebyshev_psi : forall N : nat,
  psi_char chi_triv N = (chebyshev_psi N, 0).
Proof.
  intro N; unfold psi_char, c_sum_from1.
  induction N as [| k IH].
  - cbn [c_sum]; rewrite chebyshev_psi_0; reflexivity.
  - cbn [c_sum]; rewrite IH, chi_triv_decode_one, chebyshev_psi_S.
    unfold c_add, c_scale, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_abs_zero_local : c_abs c_zero = 0.
Proof.
  unfold c_abs, c_norm2, c_zero; cbn [fst snd].
  replace (0 * 0 + 0 * 0) with 0 by ring; exact sqrt_0.
Qed.

Lemma psi_char_abs_le_chebyshev : forall M chi,
  is_dirichlet_cyl M chi ->
  forall N : nat, c_abs (psi_char chi N) <= chebyshev_psi N.
Proof.
  intros M chi Hchi N; unfold psi_char, c_sum_from1.
  induction N as [| k IH].
  - cbn [c_sum]; rewrite chebyshev_psi_0, c_abs_zero_local; lra.
  - cbn [c_sum]; rewrite chebyshev_psi_S.
    eapply Rle_trans; [apply c_abs_triang |].
    apply Rplus_le_compat; [exact IH |].
    rewrite c_abs_scale, Rabs_pos_eq by apply von_mangoldt_nonneg.
    pose proof (von_mangoldt_nonneg (S k)) as Hvm.
    pose proof (cyl_unit_or_zero_abs_le_1 _ (dchi_unit M chi Hchi (S k))) as Hu.
    nra.
Qed.

Lemma abel_summation_vm : forall chi s n,
  dirichlet_vm_partial chi s (S n) =
  c_add (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) s))
        (c_sum (fun k => c_mul (psi_char chi (S k)) (abel_step_weight k s)) n).
Proof.
  intros chi s n; induction n as [| k IH].
  - unfold dirichlet_vm_partial, dirichlet_partial, psi_char, c_sum_from1.
    cbn [c_sum].
    destruct (c_scale (von_mangoldt 1%nat) (cyl_decode (chi 1%nat))), (nat_cpow_neg 1%nat s);
      unfold c_add, c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - unfold dirichlet_vm_partial, dirichlet_partial, c_sum_from1 in IH |- *.
    change (c_sum (fun j => c_mul (c_scale (von_mangoldt (S j)) (cyl_decode (chi (S j)))) (nat_cpow_neg (S j) s)) (S (S k)))
      with (c_add (c_sum (fun j => c_mul (c_scale (von_mangoldt (S j)) (cyl_decode (chi (S j)))) (nat_cpow_neg (S j) s)) (S k))
                  (c_mul (c_scale (von_mangoldt (S (S k))) (cyl_decode (chi (S (S k))))) (nat_cpow_neg (S (S k)) s))).
    rewrite IH.
    change (c_sum (fun j => c_mul (psi_char chi (S j)) (abel_step_weight j s)) (S k))
      with (c_add (c_sum (fun j => c_mul (psi_char chi (S j)) (abel_step_weight j s)) k)
                  (c_mul (psi_char chi (S k)) (abel_step_weight k s))).
    assert (HpsiS : psi_char chi (S (S k)) =
      c_add (psi_char chi (S k)) (c_scale (von_mangoldt (S (S k))) (cyl_decode (chi (S (S k)))))).
    { unfold psi_char, c_sum_from1; reflexivity. }
    rewrite HpsiS; unfold abel_step_weight.
    destruct (psi_char chi (S k)),
             (c_scale (von_mangoldt (S (S k))) (cyl_decode (chi (S (S k))))),
             (nat_cpow_neg (S k) s),
             (nat_cpow_neg (S (S k)) s),
             (c_sum (fun j => c_mul (psi_char chi (S j)) (c_sub (nat_cpow_neg (S j) s) (nat_cpow_neg (S (S j)) s))) k);
      unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma abel_summation_zeta : forall s n,
  zeta_partial s (S n) =
  c_add (c_scale (INR (S n)) (nat_cpow_neg (S n) s))
        (c_sum (fun k => c_scale (INR (S k)) (abel_step_weight k s)) n).
Proof.
  intros s n; induction n as [| k IH].
  - unfold zeta_partial, c_sum_from1; cbn [c_sum].
    destruct (nat_cpow_neg 1%nat s); unfold c_add, c_scale, c_zero; cbn [INR fst snd]; f_equal; ring.
  - unfold zeta_partial, c_sum_from1 in IH |- *.
    change (c_sum (fun j => nat_cpow_neg (S j) s) (S (S k)))
      with (c_add (c_sum (fun j => nat_cpow_neg (S j) s) (S k)) (nat_cpow_neg (S (S k)) s)).
    rewrite IH.
    change (c_sum (fun j => c_scale (INR (S j)) (abel_step_weight j s)) (S k))
      with (c_add (c_sum (fun j => c_scale (INR (S j)) (abel_step_weight j s)) k)
                  (c_scale (INR (S k)) (abel_step_weight k s))).
    rewrite (S_INR (S k)); unfold abel_step_weight.
    destruct (nat_cpow_neg (S k) s),
             (nat_cpow_neg (S (S k)) s),
             (c_sum (fun j => c_scale (INR (S j)) (c_sub (nat_cpow_neg (S j) s) (nat_cpow_neg (S (S j)) s))) k);
      unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring.
Qed.

Lemma INR_mul_exp_neg_sg : forall n sg,
  INR (S n) * exp (- sg * ln (INR (S n))) = exp (- (sg - 1) * ln (INR (S n))).
Proof.
  intros n sg.
  assert (Hpos : 0 < INR (S n)) by (apply lt_0_INR; lia).
  rewrite <- (exp_ln (INR (S n))) at 1 by exact Hpos.
  rewrite <- exp_plus; f_equal; ring.
Qed.

Lemma chebyshev_boundary_cv_0 : forall M chi,
  is_dirichlet_cyl M chi ->
  forall sg, 1 < sg -> forall t,
  Un_cv (fun n => c_abs (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) (sg, t)))) 0.
Proof.
  intros M chi Hchi sg Hsg t eps Heps.
  assert (Hln2 : 0 < 2 * ln 2) by (assert (0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra); lra).
  destruct (exp_neg_sg_cv_0 (sg - 1) ltac:(lra) (eps / (2 * ln 2)) (Rdiv_lt_0_compat eps _ Heps Hln2)) as [N HN].
  exists N; intros n Hn; specialize (HN n Hn); unfold R_dist in *.
  rewrite Rminus_0_r, Rabs_pos_eq by apply c_abs_nonneg.
  rewrite Rminus_0_r, Rabs_pos_eq in HN by (left; apply exp_pos).
  rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
  eapply Rle_lt_trans.
  - apply Rmult_le_compat_r; [left; apply exp_pos |].
    exact (Rle_trans _ _ _ (psi_char_abs_le_chebyshev M chi Hchi (S n)) (chebyshev_psi_upper (S n))).
  - rewrite Rmult_assoc, INR_mul_exp_neg_sg.
    apply (Rmult_lt_reg_l (/ (2 * ln 2))); [apply Rinv_0_lt_compat; exact Hln2 |].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
    replace (/ (2 * ln 2) * eps) with (eps / (2 * ln 2)) by (field; lra).
    exact HN.
Qed.

Lemma linear_boundary_cv_0 : forall sg,
  1 < sg -> forall t,
  Un_cv (fun n => c_abs (c_scale (INR (S n)) (nat_cpow_neg (S n) (sg, t)))) 0.
Proof.
  intros sg Hsg t eps Heps.
  destruct (exp_neg_sg_cv_0 (sg - 1) ltac:(lra) eps Heps) as [N HN].
  exists N; intros n Hn; specialize (HN n Hn); unfold R_dist in *.
  rewrite Rminus_0_r, Rabs_pos_eq by apply c_abs_nonneg.
  rewrite Rminus_0_r, Rabs_pos_eq in HN by (left; apply exp_pos).
  rewrite c_abs_scale, Rabs_pos_eq by (apply pos_INR).
  rewrite nat_cpow_neg_abs; cbn [fst].
  rewrite INR_mul_exp_neg_sg; exact HN.
Qed.

Theorem prime_cylinder_psi_abel_mellin_eq_neg_log_deriv :
  forall M chi (Hchi : is_dirichlet_cyl M chi) sg (Hsg : 1 < sg) t,
    c_lim (fun N => c_sum (fun k => c_mul (psi_char chi (S k)) (abel_step_weight k (sg, t))) N)
          (dirichlet_vm_val M chi Hchi sg Hsg t).
Proof.
  intros M chi Hchi sg Hsg t.
  destruct (dirichlet_vm_val_spec M chi Hchi sg Hsg t) as [Hvr Hvi].
  pose proof (chebyshev_boundary_cv_0 M chi Hchi sg Hsg t) as Hbd.
  split; intros eps Heps.
  - destruct (Hvr (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hbd (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (Nat.max N1 N2); intros n Hn.
    pose proof (abel_summation_vm chi (sg, t) n) as Hab.
    assert (Heq : fst (c_sum (fun k => c_mul (psi_char chi (S k)) (abel_step_weight k (sg, t))) n) =
                  fst (dirichlet_vm_partial chi (sg, t) (S n)) -
                  fst (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) (sg, t)))).
    { pose proof (f_equal fst Hab) as Hf; unfold c_add in Hf; cbn [fst] in Hf; lra. }
    rewrite Heq; specialize (HN1 (S n) ltac:(lia)); specialize (HN2 n ltac:(lia)); unfold R_dist in *.
    rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg.
    replace (fst (dirichlet_vm_partial chi (sg, t) (S n)) -
             fst (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) (sg, t))) -
             fst (dirichlet_vm_val M chi Hchi sg Hsg t))
      with ((fst (dirichlet_vm_partial chi (sg, t) (S n)) -
             fst (dirichlet_vm_val M chi Hchi sg Hsg t)) +
            - fst (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) (sg, t)))) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp].
    pose proof (proj1 (c_abs_components (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) (sg, t))))); lra.
  - destruct (Hvi (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hbd (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (Nat.max N1 N2); intros n Hn.
    pose proof (abel_summation_vm chi (sg, t) n) as Hab.
    assert (Heq : snd (c_sum (fun k => c_mul (psi_char chi (S k)) (abel_step_weight k (sg, t))) n) =
                  snd (dirichlet_vm_partial chi (sg, t) (S n)) -
                  snd (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) (sg, t)))).
    { pose proof (f_equal snd Hab) as Hf; unfold c_add in Hf; cbn [snd] in Hf; lra. }
    rewrite Heq; specialize (HN1 (S n) ltac:(lia)); specialize (HN2 n ltac:(lia)); unfold R_dist in *.
    rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg.
    replace (snd (dirichlet_vm_partial chi (sg, t) (S n)) -
             snd (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) (sg, t))) -
             snd (dirichlet_vm_val M chi Hchi sg Hsg t))
      with ((snd (dirichlet_vm_partial chi (sg, t) (S n)) -
             snd (dirichlet_vm_val M chi Hchi sg Hsg t)) +
            - snd (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) (sg, t)))) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp].
    pose proof (proj1 (proj2 (c_abs_components (c_mul (psi_char chi (S n)) (nat_cpow_neg (S n) (sg, t)))))); lra.
Qed.

Theorem prime_cylinder_psi_sub_x_pole_cancelled_spectral :
  forall sg (Hsg : 1 < sg) t,
    c_lim (fun N => c_sum (fun k => c_scale (chebyshev_psi (S k) - INR (S k)) (abel_step_weight k (sg, t))) N)
          (c_sub (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)
                 (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)).
Proof.
  intros sg Hsg t.
  assert (Hz_lim : c_lim (fun N => c_sum (fun k => c_scale (INR (S k)) (abel_step_weight k (sg, t))) N)
                         (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)).
  { destruct (dirichlet_L_val_spec 1 chi_triv chi_triv_is_dirichlet sg Hsg t) as [Hlr Hli].
    pose proof (linear_boundary_cv_0 sg Hsg t) as Hbd.
    split; intros eps Heps.
    - destruct (Hlr (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hbd (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 N2); intros n Hn.
      pose proof (abel_summation_zeta (sg, t) n) as Hab.
      rewrite (zeta_partial_eq_triv (sg, t) (S n)) in Hab.
      assert (Heq : fst (c_sum (fun k => c_scale (INR (S k)) (abel_step_weight k (sg, t))) n) =
                    fst (dirichlet_L_partial chi_triv (sg, t) (S n)) -
                    fst (c_scale (INR (S n)) (nat_cpow_neg (S n) (sg, t)))).
      { pose proof (f_equal fst Hab) as Hf; unfold c_add in Hf; cbn [fst] in Hf; lra. }
      rewrite Heq; specialize (HN1 (S n) ltac:(lia)); specialize (HN2 n ltac:(lia)); unfold R_dist in *.
      rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg.
      replace (fst (dirichlet_L_partial chi_triv (sg, t) (S n)) -
               fst (c_scale (INR (S n)) (nat_cpow_neg (S n) (sg, t))) -
               fst (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t))
        with ((fst (dirichlet_L_partial chi_triv (sg, t) (S n)) -
               fst (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)) +
              - fst (c_scale (INR (S n)) (nat_cpow_neg (S n) (sg, t)))) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp].
      pose proof (proj1 (c_abs_components (c_scale (INR (S n)) (nat_cpow_neg (S n) (sg, t))))); lra.
    - destruct (Hli (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hbd (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 N2); intros n Hn.
      pose proof (abel_summation_zeta (sg, t) n) as Hab.
      rewrite (zeta_partial_eq_triv (sg, t) (S n)) in Hab.
      assert (Heq : snd (c_sum (fun k => c_scale (INR (S k)) (abel_step_weight k (sg, t))) n) =
                    snd (dirichlet_L_partial chi_triv (sg, t) (S n)) -
                    snd (c_scale (INR (S n)) (nat_cpow_neg (S n) (sg, t)))).
      { pose proof (f_equal snd Hab) as Hf; unfold c_add in Hf; cbn [snd] in Hf; lra. }
      rewrite Heq; specialize (HN1 (S n) ltac:(lia)); specialize (HN2 n ltac:(lia)); unfold R_dist in *.
      rewrite Rminus_0_r, Rabs_pos_eq in HN2 by apply c_abs_nonneg.
      replace (snd (dirichlet_L_partial chi_triv (sg, t) (S n)) -
               snd (c_scale (INR (S n)) (nat_cpow_neg (S n) (sg, t))) -
               snd (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t))
        with ((snd (dirichlet_L_partial chi_triv (sg, t) (S n)) -
               snd (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)) +
              - snd (c_scale (INR (S n)) (nat_cpow_neg (S n) (sg, t)))) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp].
      pose proof (proj1 (proj2 (c_abs_components (c_scale (INR (S n)) (nat_cpow_neg (S n) (sg, t)))))); lra. }
  assert (Hvm_lim := prime_cylinder_psi_abel_mellin_eq_neg_log_deriv 1 chi_triv chi_triv_is_dirichlet sg Hsg t).
  assert (Hsub_sum : forall N,
    c_sum (fun k => c_scale (chebyshev_psi (S k) - INR (S k)) (abel_step_weight k (sg, t))) N =
    c_sub (c_sum (fun k => c_mul (psi_char chi_triv (S k)) (abel_step_weight k (sg, t))) N)
          (c_sum (fun k => c_scale (INR (S k)) (abel_step_weight k (sg, t))) N)).
  { intro N; induction N as [| k IH].
    - cbn [c_sum]; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring.
    - cbn [c_sum]; rewrite IH, psi_triv_eq_chebyshev_psi.
      destruct (abel_step_weight k (sg, t)),
               (c_sum (fun j => c_mul (psi_char chi_triv (S j)) (abel_step_weight j (sg, t))) k),
               (c_sum (fun j => c_scale (INR (S j)) (abel_step_weight j (sg, t))) k);
        unfold c_add, c_sub, c_mul, c_scale; cbn [fst snd]; f_equal; ring. }
  destruct Hvm_lim as [Hvr Hvi]; destruct Hz_lim as [Hzr Hzi].
  split; intros eps Heps.
  - destruct (Hvr (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hzr (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (Nat.max N1 N2); intros n Hn; rewrite Hsub_sum.
    specialize (HN1 n ltac:(lia)); specialize (HN2 n ltac:(lia)); unfold R_dist, c_sub in *; cbn [fst] in *.
    replace (fst (c_sum (fun k => c_mul (psi_char chi_triv (S k)) (abel_step_weight k (sg, t))) n) -
             fst (c_sum (fun k => c_scale (INR (S k)) (abel_step_weight k (sg, t))) n) -
             (fst (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t) -
              fst (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)))
      with ((fst (c_sum (fun k => c_mul (psi_char chi_triv (S k)) (abel_step_weight k (sg, t))) n) -
             fst (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)) +
            - (fst (c_sum (fun k => c_scale (INR (S k)) (abel_step_weight k (sg, t))) n) -
               fst (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t))) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra].
  - destruct (Hvi (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Hzi (eps / 2) ltac:(lra)) as [N2 HN2].
    exists (Nat.max N1 N2); intros n Hn; rewrite Hsub_sum.
    specialize (HN1 n ltac:(lia)); specialize (HN2 n ltac:(lia)); unfold R_dist, c_sub in *; cbn [snd] in *.
    replace (snd (c_sum (fun k => c_mul (psi_char chi_triv (S k)) (abel_step_weight k (sg, t))) n) -
             snd (c_sum (fun k => c_scale (INR (S k)) (abel_step_weight k (sg, t))) n) -
             (snd (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t) -
              snd (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)))
      with ((snd (c_sum (fun k => c_mul (psi_char chi_triv (S k)) (abel_step_weight k (sg, t))) n) -
             snd (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)) +
            - (snd (c_sum (fun k => c_scale (INR (S k)) (abel_step_weight k (sg, t))) n) -
               snd (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t))) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra].
Qed.

(** ========================================================================= *)
(** 2. PRIME-CYLINDER ENERGY & POLE-SUBTRACTED BOHR-FOURIER SPECTRUM          *)
(** ========================================================================= *)

Lemma filter_sum_le_local : forall (f : nat -> R) (P : nat -> bool) (l : list nat),
  (forall n, 0 <= f n) ->
  Rsum_l (map f (filter P l)) <= Rsum_l (map f l).
Proof.
  intros f P l Hnn; induction l as [| x xs IH]; simpl; [lra |].
  destruct (P x); simpl; pose proof (Hnn x); lra.
Qed.

Lemma Rsum_l_seq_eq_Rsum_nat : forall (f : nat -> R) (N : nat),
  Rsum_l (map f (seq 1 N)) = Rsum_nat (fun k => f (S k)) N.
Proof.
  intros f N; induction N as [| k IH].
  - reflexivity.
  - rewrite seq_S, map_app, Rsum_l_app, IH.
    replace (1 + k)%nat with (S k) by lia.
    cbn [map Rsum_l Rsum_nat]; ring.
Qed.

Lemma Rsum_nat_nonneg_le_lim : forall (u : nat -> R) (E : R) (X : nat),
  (forall k, 0 <= u k) ->
  Un_cv (Rsum_nat u) E ->
  Rsum_nat u X <= E.
Proof.
  intros u E X Hnn Hcv.
  assert (Hmono : forall a b, (a <= b)%nat -> Rsum_nat u a <= Rsum_nat u b).
  { intros a b Hab; induction Hab as [| m _ IH]; [lra |].
    cbn [Rsum_nat]; pose proof (Hnn m); lra. }
  destruct (Rle_or_lt (Rsum_nat u X) E) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  destruct (Hcv (Rsum_nat u X - E) ltac:(lra)) as [N HN].
  set (n := Nat.max X N).
  pose proof (HN n (Nat.le_max_r _ _)) as Hd; unfold R_dist in Hd.
  pose proof (Hmono X n (Nat.le_max_l _ _)) as Hm.
  assert (Rsum_nat u n - E < Rsum_nat u X - E) by (eapply Rle_lt_trans; [apply Rle_abs | exact Hd]).
  lra.
Qed.

Theorem prime_cylinder_energy_le_spectral_parseval :
  forall (lnB : R) (sg : R) (Hsg : 1 < sg) (X : nat),
    lnB <> 0 ->
    Rsum_l (map (fun p => (bvcyl_inv_rho (pp_cyl lnB p) * bvcyl_inv_rho (pp_cyl lnB p)) *
                          exp (- 2 * sg * ln (INR p)))
                (P02b_PrimePositionCylinder.primes_up_to X)) <=
    dirichlet_vm_parseval_energy 1 chi_triv chi_triv_is_dirichlet sg Hsg.
Proof.
  intros lnB sg Hsg X HlnB.
  set (g := fun n : nat => (von_mangoldt n * von_mangoldt n) * exp (- 2 * sg * ln (INR n))).
  assert (Heq_p :
    Rsum_l (map (fun p => (bvcyl_inv_rho (pp_cyl lnB p) * bvcyl_inv_rho (pp_cyl lnB p)) *
                          exp (- 2 * sg * ln (INR p)))
                (P02b_PrimePositionCylinder.primes_up_to X)) =
    Rsum_l (map g (P02b_PrimePositionCylinder.primes_up_to X))).
  { apply Rsum_l_map_ext; intros p Hp.
    destruct (primes_up_to_all_prime X p Hp) as [_ [Hpr _]].
    pose proof (pp_cyl_von_mangoldt_prime_pow lnB p 1 HlnB Hpr ltac:(lia)) as [Hvm _].
    rewrite Nat.pow_1_r in Hvm; unfold g; rewrite Hvm; reflexivity. }
  rewrite Heq_p.
  assert (Hg_nn : forall n, 0 <= g n).
  { intro n; unfold g; apply Rmult_le_pos; [nra | left; apply exp_pos]. }
  assert (Hle_seq : Rsum_l (map g (P02b_PrimePositionCylinder.primes_up_to X)) <= Rsum_l (map g (seq 1 X))).
  { destruct X as [| [| X']].
    - unfold P02b_PrimePositionCylinder.primes_up_to; simpl; lra.
    - unfold P02b_PrimePositionCylinder.primes_up_to; simpl; unfold g; rewrite von_mangoldt_1; lra.
    - unfold P02b_PrimePositionCylinder.primes_up_to.
      change (seq 1 (S (S X'))) with (1%nat :: seq 2 (S X')).
      change (S (S X') - 1)%nat with (S X').
      cbn [map Rsum_l]; pose proof (Hg_nn 1%nat) as Hg1.
      pose proof (filter_sum_le_local g is_prime_b (seq 2 (S X')) Hg_nn) as Hf; lra. }
  eapply Rle_trans; [exact Hle_seq |].
  rewrite Rsum_l_seq_eq_Rsum_nat.
  set (u := fun k : nat => c_norm2 (c_scale (von_mangoldt (S k)) (cyl_decode (chi_triv (S k)))) *
                           radial_decay (2 * sg) k).
  assert (Heq_u : Rsum_nat (fun k => g (S k)) X = Rsum_nat u X).
  { apply Rsum_nat_ext; intros k _.
    unfold g, u, radial_decay; rewrite chi_triv_decode_one.
    unfold c_scale, c_norm2, c_one; cbn [fst snd]; f_equal; [ring | f_equal; ring]. }
  rewrite Heq_u.
  apply Rsum_nat_nonneg_le_lim.
  - intro k; unfold u, radial_decay; apply Rmult_le_pos;
      [unfold c_norm2; nra | left; apply exp_pos].
  - exact (dirichlet_vm_parseval_energy_spec 1 chi_triv chi_triv_is_dirichlet sg Hsg).
Qed.

Lemma continuity_pt_ext_local : forall f g x,
  (forall t, f t = g t) -> continuity_pt f x -> continuity_pt g x.
Proof.
  intros f g x Heq Hf eps Heps.
  destruct (Hf eps Heps) as [alp [Halp H]]; exists alp; split; [exact Halp |].
  intros y Hy; rewrite <- !Heq; exact (H y Hy).
Qed.

Lemma continuity_pole_sub_bohr : forall sg Hsg w,
  let h := fun t => c_mul (c_sub (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)
                                 (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t))
                          (c_exp_cyl 0 (w * t)) in
  continuity (fun t => fst (h t)) /\ continuity (fun t => snd (h t)).
Proof.
  intros sg Hsg w h; split; intro x.
  - refine (continuity_pt_ext_local _ _ x _
      (continuity_pt_minus _ _ x
        (proj1 (continuity_bohr_vm_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) x)
        (proj1 (continuity_bohr_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) x))).
    intro t; unfold h, minus_fct.
    destruct (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t),
             (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t),
             (c_exp_cyl 0 (w * t));
      unfold c_sub, c_mul; cbn [fst snd]; ring.
  - refine (continuity_pt_ext_local _ _ x _
      (continuity_pt_minus _ _ x
        (proj2 (continuity_bohr_vm_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) x)
        (proj2 (continuity_bohr_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) x))).
    intro t; unfold h, minus_fct.
    destruct (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t),
             (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t),
             (c_exp_cyl 0 (w * t));
      unfold c_sub, c_mul; cbn [fst snd]; ring.
Qed.

Theorem pole_subtracted_spectral_bohr_spikes :
  forall (sg : R) (Hsg : 1 < sg) (lnB w : R),
    lnB <> 0 ->
    let h := fun t => c_mul (c_sub (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)
                                   (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t))
                            (c_exp_cyl 0 (w * t)) in
    let pr_re := fun T (HT : 0 < T) =>
      @continuity_implies_RiemannInt (fun t => fst (h t)) (- T) T ltac:(lra)
        (fun x _ => proj1 (continuity_pole_sub_bohr sg Hsg w) x) in
    let pr_im := fun T (HT : 0 < T) =>
      @continuity_implies_RiemannInt (fun t => snd (h t)) (- T) T ltac:(lra)
        (fun x _ => proj2 (continuity_pole_sub_bohr sg Hsg w) x) in
    let avg := fun T => match Rlt_dec 0 T with
                        | left HT => (/ (2 * T) * RiemannInt (pr_re T HT), / (2 * T) * RiemannInt (pr_im T HT))
                        | right _ => c_zero
                        end in
    (forall p k : nat,
      is_prime_nat p -> (1 <= k)%nat ->
      w = bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k)) ->
      c_lim_inf avg ((bvcyl_inv_rho (pp_cyl lnB p) - 1) * exp (- sg * INR k * ln (INR p)), 0)) /\
    ((forall n : nat, (1 <= n)%nat -> w <> ln (INR n)) ->
      c_lim_inf avg c_zero).
Proof.
  intros sg Hsg lnB w HlnB h pr_re pr_im avg.
  set (f_vm := fun t => c_mul (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t) (c_exp_cyl 0 (w * t))).
  set (f_L := fun t => c_mul (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t) (c_exp_cyl 0 (w * t))).
  set (p_vr := fun T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => fst (f_vm t)) (- T) T ltac:(lra)
    (fun x _ => proj1 (continuity_bohr_vm_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) x)).
  set (p_vi := fun T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => snd (f_vm t)) (- T) T ltac:(lra)
    (fun x _ => proj2 (continuity_bohr_vm_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) x)).
  set (p_lr := fun T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => fst (f_L t)) (- T) T ltac:(lra)
    (fun x _ => proj1 (continuity_bohr_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) x)).
  set (p_li := fun T (HT : 0 < T) => @continuity_implies_RiemannInt (fun t => snd (f_L t)) (- T) T ltac:(lra)
    (fun x _ => proj2 (continuity_bohr_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) x)).
  assert (Havg_re : forall T (HT : 0 < T),
    / (2 * T) * RiemannInt (pr_re T HT) = / (2 * T) * RiemannInt (p_vr T HT) - / (2 * T) * RiemannInt (p_lr T HT)).
  { intros T HT.
    assert (Hd : Riemann_integrable (fun t => fst (f_vm t) + (- 1) * fst (f_L t)) (- T) T)
      by (apply RiemannInt_P10; [exact (p_vr T HT) | exact (p_lr T HT)]).
    assert (Heq : RiemannInt (pr_re T HT) = RiemannInt Hd).
    { apply (RiemannInt_P18 (pr_re T HT) Hd ltac:(lra)); intros x _; cbn beta.
      unfold h, f_vm, f_L; destruct (dirichlet_vm_val _ _ _ _ _ x), (dirichlet_L_val _ _ _ _ _ x), (c_exp_cyl 0 (w * x));
        unfold c_sub, c_mul; cbn [fst snd]; ring. }
    rewrite Heq, (RiemannInt_P13 (p_vr T HT) (p_lr T HT) Hd); ring. }
  assert (Havg_im : forall T (HT : 0 < T),
    / (2 * T) * RiemannInt (pr_im T HT) = / (2 * T) * RiemannInt (p_vi T HT) - / (2 * T) * RiemannInt (p_li T HT)).
  { intros T HT.
    assert (Hd : Riemann_integrable (fun t => snd (f_vm t) + (- 1) * snd (f_L t)) (- T) T)
      by (apply RiemannInt_P10; [exact (p_vi T HT) | exact (p_li T HT)]).
    assert (Heq : RiemannInt (pr_im T HT) = RiemannInt Hd).
    { apply (RiemannInt_P18 (pr_im T HT) Hd ltac:(lra)); intros x _; cbn beta.
      unfold h, f_vm, f_L; destruct (dirichlet_vm_val _ _ _ _ _ x), (dirichlet_L_val _ _ _ _ _ x), (c_exp_cyl 0 (w * x));
        unfold c_sub, c_mul; cbn [fst snd]; ring. }
    rewrite Heq, (RiemannInt_P13 (p_vi T HT) (p_li T HT) Hd); ring. }
  assert (Hsub_lim : forall (Lv Ll : C),
    c_lim_inf (fun T => match Rlt_dec 0 T with left HT => (/ (2 * T) * RiemannInt (p_vr T HT), / (2 * T) * RiemannInt (p_vi T HT)) | right _ => c_zero end) Lv ->
    c_lim_inf (fun T => match Rlt_dec 0 T with left HT => (/ (2 * T) * RiemannInt (p_lr T HT), / (2 * T) * RiemannInt (p_li T HT)) | right _ => c_zero end) Ll ->
    c_lim_inf avg (c_sub Lv Ll)).
  { intros Lv Ll [Hvr Hvi] [Hlr Hli]; split; intros eps Heps.
    - destruct (Hvr (eps / 2) ltac:(lra)) as [T1 [HT1 H1]].
      destruct (Hlr (eps / 2) ltac:(lra)) as [T2 [HT2 H2]].
      exists (Rmax T1 T2); split; [apply Rlt_le_trans with T1; [exact HT1 | apply Rmax_l] |].
      intros T HT; assert (HTp : 0 < T) by (apply Rlt_le_trans with T1; [exact HT1 | eapply Rle_trans; [apply Rmax_l | exact HT]]).
      pose proof (H1 T (Rle_trans _ _ _ (Rmax_l T1 T2) HT)) as A1.
      pose proof (H2 T (Rle_trans _ _ _ (Rmax_r T1 T2) HT)) as A2.
      unfold avg in *; destruct (Rlt_dec 0 T) as [HT' | Hn]; [| contradiction].
      cbn [fst] in A1, A2 |- *; rewrite (Havg_re T HT').
      unfold c_sub; cbn [fst].
      replace (/ (2 * T) * RiemannInt (p_vr T HT') - / (2 * T) * RiemannInt (p_lr T HT') - (fst Lv - fst Ll))
        with ((/ (2 * T) * RiemannInt (p_vr T HT') - fst Lv) + - (/ (2 * T) * RiemannInt (p_lr T HT') - fst Ll)) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra].
    - destruct (Hvi (eps / 2) ltac:(lra)) as [T1 [HT1 H1]].
      destruct (Hli (eps / 2) ltac:(lra)) as [T2 [HT2 H2]].
      exists (Rmax T1 T2); split; [apply Rlt_le_trans with T1; [exact HT1 | apply Rmax_l] |].
      intros T HT; assert (HTp : 0 < T) by (apply Rlt_le_trans with T1; [exact HT1 | eapply Rle_trans; [apply Rmax_l | exact HT]]).
      pose proof (H1 T (Rle_trans _ _ _ (Rmax_l T1 T2) HT)) as A1.
      pose proof (H2 T (Rle_trans _ _ _ (Rmax_r T1 T2) HT)) as A2.
      unfold avg in *; destruct (Rlt_dec 0 T) as [HT' | Hn]; [| contradiction].
      cbn [snd] in A1, A2 |- *; rewrite (Havg_im T HT').
      unfold c_sub; cbn [snd].
      replace (/ (2 * T) * RiemannInt (p_vi T HT') - / (2 * T) * RiemannInt (p_li T HT') - (snd Lv - snd Ll))
        with ((/ (2 * T) * RiemannInt (p_vi T HT') - snd Lv) + - (/ (2 * T) * RiemannInt (p_li T HT') - snd Ll)) by ring.
      eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  split.
  - intros p k Hp Hk Hw.
    pose proof (prime_nat_ge_2 p Hp) as Hp2.
    assert (Hpk1 : (1 <= Nat.pow p k)%nat) by (pose proof (Nat.pow_lower_bound p k ltac:(lia)); lia).
    destruct (prime_cylinder_vm_amplitude lnB p k HlnB Hp Hk) as [Hvm [Hln Hsc]].
    pose proof (proj1 (unbounded_bohr_vm_extract_prime_powers 1 chi_triv chi_triv_is_dirichlet sg Hsg) p k lnB Hp Hk HlnB) as Hv.
    rewrite <- Hw in Hv.
    pose proof (proj1 (unbounded_bohr_fourier_extract_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) (Nat.pow p k) Hpk1 (eq_trans Hw (eq_sym Hln))) as Hl.
    assert (Hlim_eq :
      c_sub (c_mul (c_scale (von_mangoldt (Nat.pow p k)) (cyl_decode (chi_triv (Nat.pow p k)))) (nat_cpow_neg (Nat.pow p k) (sg, 0)))
            (c_mul (cyl_decode (chi_triv (Nat.pow p k))) (nat_cpow_neg (Nat.pow p k) (sg, 0))) =
      ((bvcyl_inv_rho (pp_cyl lnB p) - 1) * exp (- sg * INR k * ln (INR p)), 0)).
    { rewrite chi_triv_decode_one, Hvm.
      unfold nat_cpow_neg; cbn [fst snd]; rewrite (ln_INR_pow p k ltac:(lia)).
      replace (- 0 * (INR k * ln (INR p))) with 0 by ring.
      rewrite c_exp_cyl_eval, cos_0, sin_0.
      replace (- sg * (INR k * ln (INR p))) with (- sg * INR k * ln (INR p)) by ring.
      unfold c_sub, c_mul, c_scale, c_one; cbn [fst snd]; f_equal; ring. }
    rewrite <- Hlim_eq; exact (Hsub_lim _ _ Hv Hl).
  - intros Hw.
    assert (Hnot_pp : forall p k : nat, is_prime_nat p -> (1 <= k)%nat -> w <> INR k * ln (INR p)).
    { intros p k Hp Hk.
      pose proof (prime_nat_ge_2 p Hp) as Hp2.
      assert (Hpk1 : (1 <= Nat.pow p k)%nat) by (pose proof (Nat.pow_lower_bound p k ltac:(lia)); lia).
      rewrite <- (ln_INR_pow p k ltac:(lia)); exact (Hw (Nat.pow p k) Hpk1). }
    pose proof (proj2 (unbounded_bohr_vm_extract_prime_powers 1 chi_triv chi_triv_is_dirichlet sg Hsg) w Hnot_pp) as Hv.
    pose proof (proj2 (unbounded_bohr_fourier_extract_L 1 chi_triv chi_triv_is_dirichlet sg Hsg w) Hw) as Hl.
    replace c_zero with (c_sub c_zero c_zero) by (unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    exact (Hsub_lim _ _ Hv Hl).
Qed.

(** ========================================================================= *)
(** 3. CRITICAL-STRIP ZERO TRAPPING & UNIFIED UNCONDITIONAL MASTER BRIDGE     *)
(** ========================================================================= *)

Theorem critical_strip_two_sided_zero_trapping :
  exists B0 B_zfr : R,
    8 <= B0 /\ 0 < B_zfr /\
    forall sg t : R,
      0 < sg < 1 ->
      (exists E : C, c_lim (eta_partial (sg, t)) E /\ c_is_zero E) ->
      3 < Rabs t /\
      let delta := / (B0 + B_zfr * pow (ln (Rabs t + 3)) 9) in
      delta <= sg /\ sg <= 1 - delta.
Proof.
  destruct polylog_critical_strip_zero_free_region as [B0 [B_zfr [HB0 [HBz Hzfr]]]].
  exists B0, B_zfr; split; [exact HB0 | split; [exact HBz |]].
  intros sg t Hstrip Hzero.
  assert (Ht3 : 3 < Rabs t).
  { destruct (Rle_or_lt (Rabs t) 3) as [Hle | Hgt]; [| exact Hgt].
    exfalso.
    set (rho := sg - 1 / 2).
    assert (Hrho : - (1 / 2) < rho < 1 / 2) by (unfold rho; lra).
    apply (cyl_eta_nonzero_low_height rho t Hrho Hle).
    apply (proj2 (cyl_eta_zero_iff rho t)).
    replace (cyl_to_strip rho t) with (sg, t)
      by (unfold cyl_to_strip, rho, u_sign_mirror; f_equal; ring).
    exact Hzero. }
  assert (Ht_nz : t <> 0).
  { intro Ht0; rewrite Ht0, Rabs_R0 in Ht3; lra. }
  split; [exact Ht3 |].
  destruct (Hzfr t Ht_nz) as [Hd_pos [Hd_18 [_ Hright]]].
  cbn beta; split.
  - destruct (Rle_or_lt (/ (B0 + B_zfr * pow (ln (Rabs t + 3)) 9)) sg) as [Hle | Hlt]; [exact Hle |].
    exfalso.
    apply (Hright (u_not_sign sg)).
    + unfold u_not_sign; lra.
    + exact (proj1 (eta_zero_mirror_iff sg t Hstrip) Hzero).
  - destruct (Rle_or_lt sg (1 - / (B0 + B_zfr * pow (ln (Rabs t + 3)) 9))) as [Hle | Hlt]; [exact Hle |].
    exfalso; exact (Hright sg (conj Hlt (proj2 Hstrip)) Hzero).
Qed.

Theorem prime_cylinder_spectral_unconditional_bridge :
  (* (A) Prime-cylinder -> Spectral on Re(s) > 1 *)
  (forall (lnB sg : R) (Hsg : 1 < sg),
    lnB <> 0 ->
    (forall t : R,
      c_lim (fun N => c_sum (fun k => c_mul (psi_char chi_triv (S k)) (abel_step_weight k (sg, t))) N)
            (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t) /\
      c_lim (fun N => c_sum (fun k => c_scale (chebyshev_psi (S k) - INR (S k)) (abel_step_weight k (sg, t))) N)
            (c_sub (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)
                   (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t))) /\
    (forall X : nat,
      Rsum_l (map (fun p => (bvcyl_inv_rho (pp_cyl lnB p) * bvcyl_inv_rho (pp_cyl lnB p)) *
                            exp (- 2 * sg * ln (INR p)))
                  (P02b_PrimePositionCylinder.primes_up_to X)) <=
      dirichlet_vm_parseval_energy 1 chi_triv chi_triv_is_dirichlet sg Hsg) /\
    (forall X : nat, (1 <= X)%nat ->
      Rabs (pp_mertens_cesaro_cyl X - ln (INR X)) <= 1 + 2 * ln 2)) /\
  (* (B) Analytic continuation across sigma = 1 into Re(s) > 0 *)
  (is_hol_halfplane 0 Z_star Z_star' /\
   is_hol_halfplane 0 eta_val eta_val' /\
   (forall s : C, 0 < fst s -> c_mul (eta_factor s) (Z_star s) = c_mul (c_sub s c_one) (eta_val s)) /\
   (forall q psi, is_hol_halfplane 0 (L_val q psi) (L_deriv_val q psi))) /\
  (* (C) Critical-strip two-sided zero trapping, primitive Mellin-theta & quadratic collar CF *)
  ((exists B0 B_zfr : R,
      8 <= B0 /\ 0 < B_zfr /\
      forall sg t : R,
        0 < sg < 1 ->
        (exists E : C, c_lim (eta_partial (sg, t)) E /\ c_is_zero E) ->
        3 < Rabs t /\
        let delta := / (B0 + B_zfr * pow (ln (Rabs t + 3)) 9) in
        delta <= sg /\ sg <= 1 - delta) /\
   (forall (q : Z) (phi : Z -> R) (Hq : (1 < q)%Z) (Hprim : is_primitive_phase_char q phi),
      let chi := phase_char_cyl q phi in
      let Hchi := phase_char_cyl_is_dirichlet q phi (proj1 Hprim) in
      (forall sg (Hsg : 1 < sg) t,
        c_lim (fun N => c_sum (fun k => c_mul (psi_char chi (S k)) (abel_step_weight k (sg, t))) N)
              (dirichlet_vm_val (Z.to_nat q) chi Hchi sg Hsg t)) /\
      (forall (s L L' : C),
        in_critical_strip s ->
        c_lim (dirichlet_L_partial chi s) L ->
        c_lim (dirichlet_L_partial (phase_char_cyl q (fun n => - phi n)) (1 - fst s, - snd s)) L' ->
        (c_is_zero L <-> c_is_zero L'))) /\
   (forall p : Z, Z.prime p -> (2 < p)%Z ->
      exists B0_p B1_p : R,
        8 <= B0_p /\ 0 < B1_p /\
        forall t : R,
          let u := dirichlet_height_cf_u p t in
          let D_chi := B0_p + B1_p * pow (ln ((1 + u) / (1 - u))) 9 in
          let C_chi := ew_chain zfr_collar_cf_a (zfr_collar_cf_b D_chi) 1 in
          let delta_chi := rm12 C_chi / rm22 C_chi in
          (0 < rm22 C_chi /\ rmat2_det C_chi = - 1) /\
          (0 < delta_chi /\ delta_chi <= 1 / 8 /\
           (/ (B0_p + B1_p)) / pow (ln (IZR p * (Rabs t + 3))) 9 <= delta_chi) /\
          (forall sg, 1 - delta_chi < sg <= 1 ->
             ~ (exists L, c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L /\ c_is_zero L)))).
Proof.
  split.
  - intros lnB sg Hsg HlnB.
    split.
    + intro t; split.
      * exact (prime_cylinder_psi_abel_mellin_eq_neg_log_deriv 1 chi_triv chi_triv_is_dirichlet sg Hsg t).
      * exact (prime_cylinder_psi_sub_x_pole_cancelled_spectral sg Hsg t).
    + split.
      * intro X; exact (prime_cylinder_energy_le_spectral_parseval lnB sg Hsg X HlnB).
      * intros X HX; exact (proj1 (proj2 (proj2 (pp_mertens_cesaro_exact_and_two_sided X HX)))).
  - split.
    + split; [exact Z_star_hol_re_pos |].
      split; [exact eta_val_hol_re_pos |].
      split; [exact Z_star_eta_relation | exact dirichlet_L_nonprinc_hol_re_pos].
    + split; [exact critical_strip_two_sided_zero_trapping |].
      split.
      * intros q phi Hq Hprim chi Hchi; split.
        -- intros sg Hsg t.
           exact (prime_cylinder_psi_abel_mellin_eq_neg_log_deriv (Z.to_nat q) chi Hchi sg Hsg t).
        -- intros s L L' Hstrip HL HL'.
           exact (complex_primitive_L_functional_eq_zero_iff q phi s L L' Hq Hprim Hstrip HL HL').
      * exact qleg_dirichlet_unconditional_zero_free_collar_cf.
Qed.
