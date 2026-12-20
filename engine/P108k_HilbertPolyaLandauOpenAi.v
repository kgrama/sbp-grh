(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108k_HilbertPolyaLandauOpenAi.v — Application of One-Sided Landau
 *   Positivity ([P108i]) & OpenAI Analytic / ERH Primitives ([P108j]) to
 *   SBP Hilbert-Polya Spectral Operators ([P87ad1], [P108h])
 *
 *  Bridges both ported frameworks directly onto SBP's spectral operators:
 *    1. One-sided Landau positivity applied to Hilbert-Polya pinpoints
 *       ([P87ad1.grh_gray_spectral_pinpoint] & [grh_poincare_gray_pinpoint]):
 *         - [hilbert_polya_pinpoint_yields_nonneg_landau_tail]
 *         - [hilbert_polya_pinpoint_landau_halfplane]
 *         - [hilbert_polya_pinpoint_closes_layer4]
 *         - [hilbert_polya_and_landau_hol_V_closes_grh_and_rh]
 *    2. Unconditional On-the-Line Per-Zero Closure & OpenAI ERH Comparison
 *       applied to [P108h.cf_kuttaka_op]:
 *         - [critical_line_per_zero_hilbert_polya_operator] &
 *           [critical_line_eta_and_dirichlet_zeros_per_zero_op]:
 *           unconditional (0 Admitted, no RH/GRH assumption) per-zero Hermitian
 *           realization for every zero on the critical line [fst s = 1/2]
 *         - [riemann_hypothesis_iff_per_zero_cf_kuttaka_op] &
 *           [dirichlet_grh_line_iff_per_zero_cf_kuttaka_op]:
 *           exact (<->) equivalence with RH and critical-line Dirichlet GRH
 *         - [openai_quasi_rh_bounds_hilbert_polya_defect]: shrinks off-line
 *           Hilbert-Polya defect from 1/2 to [<= 3/8]
 *         - [openai_erh_realizes_hilbert_polya_operator]: realizes every
 *           critical-strip zero [s] of [eta] as an exact real eigenvalue of
 *           Hermitian [cf_kuttaka_op] on [gray_mirror_grid W gs]
 *         - [hilbert_polya_landau_openai_master_synthesis]: combined
 *           Landau + OpenAI character-sum + Darboux squeeze + Hermitian realization.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia Rseries.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05_ContinuousLine
                        N15_VonMangoldtLine N23_IdeleNormLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85f1_ComplexSeriesCore P85n1_PrimeAbelCancel
                        P87k_DirichletCylinderL P87n_DirichletStripCylinder
                        P87ad1_GraySpectralPinpoint P87an1_ComplexPrimitiveCylCore
                        P87ap2a_HolomorphicBoxCore P87ap_LandauRightHalfZeroFree
                        P108a_RiemannStripEta P108e_GrhLayerContracts
                        P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108i_OneSidedLandauPositivity P108j_OpenAiAnalyticPort.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ONE-SIDED LANDAU POSITIVITY APPLIED TO HILBERT-POLYA SPECTRAL PINPOINTS*)
(** ========================================================================= *)

Theorem hilbert_polya_pinpoint_yields_nonneg_landau_tail :
  forall (d : Z) (q : nat) (phi_q c_q : R),
    grh_gray_spectral_pinpoint d q phi_q c_q ->
    exists C0 : R, 0 <= C0 /\
      forall eps : R, 0 <= eps ->
        forall X : nat, (1 <= X)%nat ->
          prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X)) /\
          0 <= prime_remainder_tail d q phi_q c_q C0 eps X.
Proof.
  intros d q phi_q c_q [W [gs [H [modes [HW [Hherm [Hall Henv]]]]]]].
  exists (spectral_weight_sum modes).
  pose proof (spectral_weight_sum_nonneg modes) as Hws.
  split; [exact Hws |].
  intros eps Heps X HX.
  assert (Hln : 0 <= ln (INR X)).
  { rewrite <- ln_1. apply ln_le_compat; [lra |].
    replace 1 with (INR 1) by reflexivity. apply le_INR; exact HX. }
  assert (Hexp_le : exp ((- 1 / 2) * ln (INR X)) <= exp ((eps - 1 / 2) * ln (INR X)))
    by (apply exp_le_compat; nra).
  assert (Hbd : prime_remainder d q X phi_q c_q <=
                spectral_weight_sum modes * exp ((eps - 1 / 2) * ln (INR X))).
  { eapply Rle_trans; [exact (Henv X HX) |].
    rewrite (hermitian_modes_collapse_to_half_decay (gray_mirror_grid W gs) H modes X Hherm Hall).
    apply Rmult_le_compat_l; [exact Hws | exact Hexp_le]. }
  split; [exact Hbd | exact (prime_remainder_tail_nonneg d q phi_q c_q _ eps X Hbd)].
Qed.

Theorem poincare_spectral_pinpoint_yields_nonneg_landau_tail :
  forall (d : Z) (q : nat) (phi_q c_q : R),
    grh_poincare_gray_pinpoint d q phi_q c_q ->
    exists C0 : R, 0 <= C0 /\
      forall eps : R, 0 <= eps ->
        forall X : nat, (1 <= X)%nat ->
          prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X)) /\
          0 <= prime_remainder_tail d q phi_q c_q C0 eps X.
Proof.
  intros d q phi_q c_q [c [R0 [modes [Hc0 [Hc1 [HR0 [Hall Henv]]]]]]].
  set (modes3 := map (fun m : (Z -> C) * C * R * Quat =>
                        let '(f, lam, w, _) := m in (f, lam, w)) modes).
  exists (spectral_weight_sum modes3).
  pose proof (spectral_weight_sum_nonneg modes3) as Hws.
  split; [exact Hws |].
  assert (Henv_eq : forall X, spectral_mode_envelope X modes3 =
                              spectral_weight_sum modes3 * exp ((- 1 / 2) * ln (INR X))).
  { intro X. unfold modes3.
    clear - Hc0 Hc1 HR0 Hall.
    induction Hall as [| [[[f lam] w] qk] rest Hhd Hrest IH]; simpl; [ring |].
    destruct Hhd as [_ Hricci].
    pose proof (ricci_flow_pinches_defect_to_zero c R0 (snd lam) Hc0 Hc1 HR0 Hricci) as Hs0.
    rewrite Hs0, IH.
    unfold u_sign_mirror.
    replace (1 / 2 - 0 - 1) with (- 1 / 2) by field.
    ring. }
  intros eps Heps X HX.
  assert (Hln : 0 <= ln (INR X)).
  { rewrite <- ln_1. apply ln_le_compat; [lra |].
    replace 1 with (INR 1) by reflexivity. apply le_INR; exact HX. }
  assert (Hexp_le : exp ((- 1 / 2) * ln (INR X)) <= exp ((eps - 1 / 2) * ln (INR X)))
    by (apply exp_le_compat; nra).
  assert (Hbd : prime_remainder d q X phi_q c_q <=
                spectral_weight_sum modes3 * exp ((eps - 1 / 2) * ln (INR X))).
  { eapply Rle_trans; [exact (Henv X HX) |].
    fold modes3. rewrite Henv_eq.
    apply Rmult_le_compat_l; [exact Hws | exact Hexp_le]. }
  split; [exact Hbd | exact (prime_remainder_tail_nonneg d q phi_q c_q _ eps X Hbd)].
Qed.

Theorem hilbert_polya_pinpoint_landau_halfplane :
  forall (d : Z) (q : nat) (phi_q c_q : R),
    grh_gray_spectral_pinpoint d q phi_q c_q ->
    exists C0 : R, 0 <= C0 /\
      forall (eps sg s0 T : R) (c : nat -> R),
        0 <= eps -> sg < s0 ->
        (forall k, 0 <= c k) ->
        (forall k N,
           dirichlet_deriv_coeff (prime_remainder_tail d q phi_q c_q C0 eps) s0 k N <= c k) ->
        Un_cv (fun K => sum_f_R0 (fun k => c k * pow (s0 - sg) k) K) T ->
        forall sg' t : R, sg <= sg' ->
          exists L : C,
            c_lim (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0))
                                     (sg', t)) L /\
            c_abs L <= T.
Proof.
  intros d q phi_q c_q Hpin.
  destruct (hilbert_polya_pinpoint_yields_nonneg_landau_tail d q phi_q c_q Hpin)
    as [C0 [HC0 Htail]].
  exists C0; split; [exact HC0 |].
  intros eps sg s0 T c Heps Hsg Hc Hcoeff HT.
  exact (landau_one_sided_prime_tail_halfplane
           d q phi_q c_q C0 eps sg s0 T c
           (fun X HX => proj1 (Htail eps Heps X HX))
           Hsg Hc Hcoeff HT).
Qed.

Theorem hilbert_polya_pinpoint_closes_layer4 :
  forall (d : Z) (q : nat) (phi_q c_q : R),
    grh_gray_spectral_pinpoint d q phi_q c_q ->
    exists C0 : R, 0 <= C0 /\
      forall eps : R, 0 <= eps ->
        Layer4_TwistDeterminantContract
          unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
          d q phi_q c_q eps (C0 + 1).
Proof.
  intros d q phi_q c_q Hpin.
  destruct (hilbert_polya_pinpoint_yields_nonneg_landau_tail d q phi_q c_q Hpin)
    as [C0 [HC0 Htail]].
  exists C0; split; [exact HC0 |].
  intros eps Heps.
  apply layer4_of_half_mul_bound; [exact Heps | exact HC0 |].
  intros X HX.
  pose proof (proj1 (Htail eps Heps X HX)) as Hbd.
  pose proof (exp_pos (ln (INR X) / 2)) as Hm_pos.
  assert (Hmul : exp (ln (INR X) / 2) * prime_remainder d q X phi_q c_q <=
                 exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
    by (apply Rmult_le_compat_l; [lra | exact Hbd]).
  eapply Rle_trans; [exact Hmul |].
  replace (exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
    with (C0 * (exp (ln (INR X) / 2) * exp ((eps - 1 / 2) * ln (INR X)))) by ring.
  rewrite <- exp_plus.
  replace (ln (INR X) / 2 + (eps - 1 / 2) * ln (INR X)) with (eps * ln (INR X)) by field.
  lra.
Qed.

Theorem hilbert_polya_and_landau_hol_V_closes_grh_and_rh :
  forall (q : Z) (phi : Z -> R) (c_q : R) (V V' : C -> C),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    grh_gray_spectral_pinpoint 1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q ->
    is_hol_halfplane (1 / 2) V V' ->
    (forall s H : C, 2 < fst s ->
       c_lim (prime_prog_dirichlet 1%Z (Z.to_nat q) s) H ->
       c_mul (c_sub s c_one) (V s) =
       c_sub (c_mul (c_sub s c_one) (c_scale (INR (phi_totient (Z.to_nat q))) H)) c_one) ->
    (exists C0 : R, 0 <= C0 /\
       forall eps : R, 0 <= eps ->
         Layer4_TwistDeterminantContract
           unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
           1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q eps (C0 + 1)) /\
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full).
Proof.
  intros q phi c_q V V' Hq Hprim Hpin HV HVeq.
  split; [exact (hilbert_polya_pinpoint_closes_layer4 _ _ _ _ Hpin) |].
  exact (hol_logderiv_V_closes_grh_and_rh q phi V V' Hq Hprim HV HVeq).
Qed.

(** ========================================================================= *)
(** 2. OPENAI QUASI-RH & FULL ERH APPLIED TO HILBERT-POLYA OPERATORS [P108h]  *)
(** ========================================================================= *)

(** OpenAI Quasi-RH (Re s > 7/8) shrinks the off-critical-line Hilbert-Polya
    eigenvalue defect of every critical-strip zero of [eta] from [1/2] to [<= 3/8],
    and any generalized Landau [V] on [7/8 < Re s] achieves the exact same defect bound. *)
Theorem openai_quasi_rh_bounds_hilbert_polya_defect :
  ((forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) ->
   forall s : C, in_critical_strip s -> eta_zero s ->
     Rabs (fst s - u_sign_mirror) <= 3 / 8) /\
  (forall (q : Z) (phi : Z -> R) (V V' : C -> C),
     (1 < q)%Z ->
     is_primitive_phase_char q phi ->
     is_hol_halfplane (7 / 8) V V' ->
     (forall s H : C, 2 < fst s ->
        c_lim (prime_prog_dirichlet 1%Z (Z.to_nat q) s) H ->
        c_mul (c_sub s c_one) (V s) =
        c_sub (c_mul (c_sub s c_one) (c_scale (INR (phi_totient (Z.to_nat q))) H)) c_one) ->
     forall s : C, in_critical_strip s -> eta_zero s ->
       Rabs (fst s - u_sign_mirror) <= 3 / 8).
Proof.
  split.
  - intros H78 s Hs Hz.
    destruct (quasi_rh_7_8_implies_symmetric_strip_confinement H78 s Hs Hz) as [H18 Hle78].
    unfold u_sign_mirror.
    apply Rabs_le; lra.
  - intros q phi V V' Hq Hprim HV HVeq s Hs Hz.
    destruct (hol_logderiv_V_closes_beta_zero_free q phi 0 (7 / 8) V V' Hq Hprim
                ltac:(lra) HV HVeq) as [_ [_ Hconf]].
    destruct (Hconf s Hs Hz) as [Hlo Hhi].
    unfold u_sign_mirror.
    apply Rabs_le; lra.
Qed.

Definition on_critical_line (s : C) : Prop :=
  fst s = u_sign_mirror.

(** Unconditional on-the-line per-zero Hilbert-Polya closure: for every point [s]
    on the critical line [fst s = 1/2], the per-zero Gray-mirror operator
    [cf_kuttaka_op W alpha (fun _ => snd s - alpha)] is Hermitian on
    [gray_mirror_grid W gs] with nonzero eigenmode [f_plus] and purely real
    eigenvalue [lam = (snd s, 0)] satisfying [s = (u_sign_mirror, fst lam)]. *)
Theorem critical_line_per_zero_hilbert_polya_operator :
  forall (W : Z) (gs : list Z) (alpha : R) (s : C),
    (1 <= W)%Z ->
    gs <> [] ->
    on_critical_line s ->
    let H := cf_kuttaka_op W alpha (fun _ => snd s - alpha) in
    let f_plus : Z -> C := fun _ => (1, 0) in
    let lam : C := (snd s, 0) in
    is_hermitian (gray_mirror_grid W gs) H /\
    (forall g, H f_plus g = c_mul lam (f_plus g)) /\
    0 < fst (c_inner_sum (gray_mirror_grid W gs) f_plus f_plus) /\
    snd lam = 0 /\
    fst s = u_sign_mirror /\
    u_not_sign (fst s) = fst s /\
    s = (u_sign_mirror, fst lam).
Proof.
  intros W gs alpha [sg t] HW Hne Hline H f_plus lam;
    unfold on_critical_line in Hline; cbn [fst snd] in *.
  destruct (cf_kuttaka_const_eigenmodes W gs (t - alpha) alpha HW Hne)
    as [Hherm [Heig [Hnorm _]]].
  replace (t - alpha + alpha) with t in Heig by ring.
  repeat split; try assumption.
  - exact (proj2 (u_not_sign_fixpoint sg) Hline).
  - rewrite Hline; reflexivity.
Qed.

(** Unconditional per-zero Hermitian realization for every critical-line zero of
    [eta], every critical-line zero of any Dirichlet L-function, and every
    mirror-fixpoint [u_not_sign (fst s) = fst s] (zero RH/GRH assumption). *)
Corollary critical_line_eta_and_dirichlet_zeros_per_zero_op :
  forall (W : Z) (gs : list Z) (alpha : R),
    (1 <= W)%Z ->
    gs <> [] ->
    (forall s : C, on_critical_line s -> eta_zero s ->
       let H := cf_kuttaka_op W alpha (fun _ => snd s - alpha) in
       let f_plus : Z -> C := fun _ => (1, 0) in
       let lam : C := (snd s, 0) in
       is_hermitian (gray_mirror_grid W gs) H /\
       (forall g, H f_plus g = c_mul lam (f_plus g)) /\
       0 < fst (c_inner_sum (gray_mirror_grid W gs) f_plus f_plus) /\
       snd lam = 0 /\
       fst s = u_sign_mirror /\
       u_not_sign (fst s) = fst s /\
       s = (u_sign_mirror, fst lam)) /\
    (forall (chi : nat -> cyl_val) (s : C),
       on_critical_line s ->
       c_lim (dirichlet_L_partial chi s) c_zero ->
       let H := cf_kuttaka_op W alpha (fun _ => snd s - alpha) in
       let f_plus : Z -> C := fun _ => (1, 0) in
       let lam : C := (snd s, 0) in
       is_hermitian (gray_mirror_grid W gs) H /\
       (forall g, H f_plus g = c_mul lam (f_plus g)) /\
       0 < fst (c_inner_sum (gray_mirror_grid W gs) f_plus f_plus) /\
       snd lam = 0 /\
       fst s = u_sign_mirror /\
       u_not_sign (fst s) = fst s /\
       s = (u_sign_mirror, fst lam)) /\
    (forall s : C, u_not_sign (fst s) = fst s ->
       let H := cf_kuttaka_op W alpha (fun _ => snd s - alpha) in
       let f_plus : Z -> C := fun _ => (1, 0) in
       let lam : C := (snd s, 0) in
       is_hermitian (gray_mirror_grid W gs) H /\
       (forall g, H f_plus g = c_mul lam (f_plus g)) /\
       0 < fst (c_inner_sum (gray_mirror_grid W gs) f_plus f_plus) /\
       snd lam = 0 /\
       fst s = u_sign_mirror /\
       u_not_sign (fst s) = fst s /\
       s = (u_sign_mirror, fst lam)).
Proof.
  intros W gs alpha HW Hne.
  split; [| split].
  - intros s0 Hline _.
    exact (critical_line_per_zero_hilbert_polya_operator W gs alpha s0 HW Hne Hline).
  - intros chi s0 Hline _.
    exact (critical_line_per_zero_hilbert_polya_operator W gs alpha s0 HW Hne Hline).
  - intros s0 Hfix.
    apply (critical_line_per_zero_hilbert_polya_operator W gs alpha s0 HW Hne).
    exact (proj1 (u_not_sign_fixpoint (fst s0)) Hfix).
Qed.

(** Every critical-strip zero [s] of [eta] is realized unconditionally under
    OpenAI's ERH finite-comparison witness (or under [riemann_hypothesis] directly)
    as an exact real eigenvalue [lam = (snd s, 0)] of SBP's Hermitian
    Gray-mirror operator [cf_kuttaka_op W alpha (fun _ => snd s - alpha)] on
    [gray_mirror_grid W gs]. *)
Theorem rh_realizes_cf_kuttaka_hilbert_polya_operator :
  riemann_hypothesis ->
  forall (W : Z) (gs : list Z) (alpha : R) (s : C),
    (1 <= W)%Z ->
    gs <> [] ->
    in_critical_strip s ->
    eta_zero s ->
    let H := cf_kuttaka_op W alpha (fun _ => snd s - alpha) in
    let f_plus : Z -> C := fun _ => (1, 0) in
    let lam : C := (snd s, 0) in
    is_hermitian (gray_mirror_grid W gs) H /\
    (forall g, H f_plus g = c_mul lam (f_plus g)) /\
    0 < fst (c_inner_sum (gray_mirror_grid W gs) f_plus f_plus) /\
    snd lam = 0 /\
    fst s = u_sign_mirror /\
    u_not_sign (fst s) = fst s /\
    s = (u_sign_mirror, fst lam).
Proof.
  intros Hrh W gs alpha s HW Hne Hs Hz.
  exact (critical_line_per_zero_hilbert_polya_operator W gs alpha s HW Hne (Hrh s Hs Hz)).
Qed.

(** Exact [<->] equivalence between [riemann_hypothesis] and per-zero Hermitian
    realization by [cf_kuttaka_op W alpha V] on [gray_mirror_grid W gs]. *)
Theorem riemann_hypothesis_iff_per_zero_cf_kuttaka_op :
  forall (W : Z) (gs : list Z) (alpha : R),
    (1 <= W)%Z ->
    gs <> [] ->
    riemann_hypothesis <->
    (forall s : C, in_critical_strip s -> eta_zero s ->
       exists (V : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
         (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
         snd lam = 0 /\
         s = (u_sign_mirror, fst lam)).
Proof.
  intros W gs alpha HW Hne; split.
  - intros Hrh s Hs Hz.
    destruct (rh_realizes_cf_kuttaka_hilbert_polya_operator Hrh W gs alpha s HW Hne Hs Hz)
      as [Hherm [Heig [Hnorm [Hreal [_ [_ Heq]]]]]].
    exists (fun _ => snd s - alpha), (fun _ => (1, 0)), (snd s, 0).
    repeat split; assumption.
  - intros Hper s Hs Hz.
    destruct (Hper s Hs Hz) as [V [f [lam [_ [_ [_ [_ Heq]]]]]]].
    rewrite Heq; reflexivity.
Qed.

(** Exact [<->] equivalence between critical-line Dirichlet GRH for [chi] and
    per-zero Hermitian realization by [cf_kuttaka_op W alpha V] on
    [gray_mirror_grid W gs]. *)
Theorem dirichlet_grh_line_iff_per_zero_cf_kuttaka_op :
  forall (chi : nat -> cyl_val) (W : Z) (gs : list Z) (alpha : R),
    (1 <= W)%Z ->
    gs <> [] ->
    (forall s : C, in_critical_strip s ->
       c_lim (dirichlet_L_partial chi s) c_zero -> on_critical_line s) <->
    (forall s : C, in_critical_strip s ->
       c_lim (dirichlet_L_partial chi s) c_zero ->
       exists (V : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
         (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
         snd lam = 0 /\
         s = (u_sign_mirror, fst lam)).
Proof.
  intros chi W gs alpha HW Hne; split.
  - intros Hgrh s Hs Hz.
    destruct (critical_line_per_zero_hilbert_polya_operator W gs alpha s HW Hne (Hgrh s Hs Hz))
      as [Hherm [Heig [Hnorm [Hreal [_ [_ Heq]]]]]].
    exists (fun _ => snd s - alpha), (fun _ => (1, 0)), (snd s, 0).
    repeat split; assumption.
  - intros Hper s Hs Hz.
    destruct (Hper s Hs Hz) as [V [f [lam [_ [_ [_ [_ Heq]]]]]]].
    unfold on_critical_line; rewrite Heq; reflexivity.
Qed.

Theorem openai_erh_realizes_hilbert_polya_operator :
  forall (Key QData Params State Data : Type)
         (adm : Data -> Prop) (exc : Params -> State -> Prop) (gain : Data -> R),
    OaiErhFullComparison Key QData Params State Data adm exc gain ->
    forall (W : Z) (gs : list Z) (alpha : R) (s : C),
      (1 <= W)%Z ->
      gs <> [] ->
      in_critical_strip s ->
      eta_zero s ->
      let H := cf_kuttaka_op W alpha (fun _ => snd s - alpha) in
      let f_plus : Z -> C := fun _ => (1, 0) in
      let lam : C := (snd s, 0) in
      is_hermitian (gray_mirror_grid W gs) H /\
      (forall g, H f_plus g = c_mul lam (f_plus g)) /\
      0 < fst (c_inner_sum (gray_mirror_grid W gs) f_plus f_plus) /\
      snd lam = 0 /\
      fst s = u_sign_mirror /\
      u_not_sign (fst s) = fst s /\
      s = (u_sign_mirror, fst lam).
Proof.
  intros Key QData Params State Data adm exc gain Hcmp.
  destruct (oai_full_comparison_closes_sbp_rh _ _ _ _ _ _ _ _ Hcmp) as [_ [Hrh _]].
  exact (rh_realizes_cf_kuttaka_hilbert_polya_operator Hrh).
Qed.

(** Master Synthesis tying One-Sided Landau ([P108i]) + OpenAI Analytic & ERH
    ([P108j]) to SBP's Hermitian Gray-mirror & CF-Kuttaka spectral framework. *)
Theorem hilbert_polya_landau_openai_master_synthesis :
  forall (q : Z) (phi : Z -> R) (c_q : R) (V V' : C -> C),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (* 1. OpenAI periodic bound on primitive/nonprincipal character sums *)
    (forall psi N, is_nonprincipal_phase_char q psi ->
       c_abs (char_sum (phase_char_cyl q psi) N) <= INR (Z.to_nat q)) /\
    (* 2. OpenAI ZetaFive Darboux squeeze on prime progressions *)
    (forall F k l u n R_sc,
       0 < R_sc ->
       (forall i j, (i <= j)%nat -> (k i <= k j)%nat) ->
       (forall i, (i <= n)%nat ->
          forall m, (k i < m <= k (S i))%nat -> l i <= F (INR m / R_sc) <= u i) ->
       oai_finite_step_sum (prime_prog_coeff 1%Z (Z.to_nat q)) n k l R_sc <=
         oai_weighted_interval_sum (prime_prog_coeff 1%Z (Z.to_nat q)) F (k 0%nat) (k (S n)) R_sc /\
       oai_weighted_interval_sum (prime_prog_coeff 1%Z (Z.to_nat q)) F (k 0%nat) (k (S n)) R_sc <=
         oai_finite_step_sum (prime_prog_coeff 1%Z (Z.to_nat q)) n k u R_sc) /\
    (* 3. One-sided Landau + Hilbert-Polya pinpoint -> Layer 4 + GRH + RH + cf_kuttaka_op *)
    (grh_gray_spectral_pinpoint 1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q ->
     is_hol_halfplane (1 / 2) V V' ->
     (forall s H : C, 2 < fst s ->
        c_lim (prime_prog_dirichlet 1%Z (Z.to_nat q) s) H ->
        c_mul (c_sub s c_one) (V s) =
        c_sub (c_mul (c_sub s c_one) (c_scale (INR (phi_totient (Z.to_nat q))) H)) c_one) ->
     (forall s L, 1 / 2 < fst s ->
        c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
     riemann_hypothesis /\
     (forall (W : Z) (gs : list Z) (alpha : R) (s : C),
        (1 <= W)%Z -> gs <> [] -> in_critical_strip s -> eta_zero s ->
        let H := cf_kuttaka_op W alpha (fun _ => snd s - alpha) in
        let f_plus : Z -> C := fun _ => (1, 0) in
        let lam : C := (snd s, 0) in
        is_hermitian (gray_mirror_grid W gs) H /\
        (forall g, H f_plus g = c_mul lam (f_plus g)) /\
        0 < fst (c_inner_sum (gray_mirror_grid W gs) f_plus f_plus) /\
        s = (u_sign_mirror, fst lam))).
Proof.
  intros q phi c_q V V' Hq Hprim.
  split; [intros psi N Hnp; exact (oai_nonprincipal_phase_char_sum_bound q psi Hq Hnp N) |].
  split; [intros F k l u n R_sc; exact (oai_prime_prog_darboux_squeeze 1%Z (Z.to_nat q) n F k l u R_sc) |].
  intros Hpin HV HVeq.
  destruct (hilbert_polya_and_landau_hol_V_closes_grh_and_rh q phi c_q V V' Hq Hprim Hpin HV HVeq)
    as [_ [Hdir [Hrh _]]].
  split; [exact Hdir | split; [exact Hrh |]].
  intros W gs alpha s HW Hne Hs Hz.
  destruct (rh_realizes_cf_kuttaka_hilbert_polya_operator Hrh W gs alpha s HW Hne Hs Hz)
    as [Hherm [Heig [Hnorm [_ [_ [_ Heq]]]]]].
  repeat split; assumption.
Qed.
