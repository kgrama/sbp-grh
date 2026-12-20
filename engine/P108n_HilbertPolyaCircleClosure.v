(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108n_HilbertPolyaCircleClosure.v — Full Closure of the Hilbert-Polya
 *   Spectral / S^1 / Cayley / Gray-Mirror / GRH Gap Circle
 *
 *  Closes the 4-node Hilbert-Pólya equivalence circle and the return leg from
 *  [P108c.GrhGlobalGaps] (at [eps = 0]) back into [P87ad1.grh_gray_spectral_pinpoint]:
 *    1. Exact [N05b_ContinuousCircle] S^1 mirror-antipode iff ([sin (2*PI*u) = 0 <-> u = 1/2]):
 *         - [sin_2pi_zero_iff_half], [u_closed_to_S1_antipode_iff_mirror]
 *    2. Cayley unitary circle map [(lam - i)/(lam + i)] on critical-strip zeros:
 *         - [cayley_S1_unit_circle_iff_real], [hermitian_eigenvalue_on_cayley_S1]
 *    3. Four-way bi-directional (<->) Hilbert-Pólya Circle for both RH and
 *       Dirichlet GRH (`RH/GRH` <-> `N05b S^1 antipode` <-> `Cayley S^1` <->
 *       per-zero Hermitian [P108h.cf_kuttaka_op] realization):
 *         - [hilbert_polya_circle_four_way_iff_rh]
 *         - [hilbert_polya_circle_four_way_iff_dirichlet_grh]
 *    4. Return leg closing the gap/pinpoint loop:
 *         - [grh_gray_spectral_pinpoint_iff_half_decay]:
 *           [grh_gray_spectral_pinpoint] <-> [O(X^(-1/2))] prime remainder bound
 *         - [grh_gaps_eps0_constructs_hilbert_polya_pinpoint]:
 *           [GrhGlobalGaps] (at [eps = 0]) -> [grh_gray_spectral_pinpoint] +
 *           [grh_poincare_gray_pinpoint] + [Layer4_TwistDeterminantContract]
 *         - [hilbert_polya_circle_full_master_closure]:
 *           fires every node of the Hilbert-Pólya circle simultaneously given
 *           a spectral pinpoint and analytic log-derivative continuation [(V, V')].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia List Reals Lra.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05a_ContinuousCore
                        N05b_ContinuousCircle N05_ContinuousLine
                        N15_VonMangoldtLine N26_ComplexPrimitiveLine
                        P00P_SbpLogHeights P00R_CylinderEquivalence
                        P00W_HeterodyneSeesaw P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder P85f_ComplexDirichlet
                        P85n_PrimeRemainderAbel P87k_DirichletCylinderL
                        P87ad1_GraySpectralPinpoint P87an1_ComplexPrimitiveCylCore
                        P87ap2a_HolomorphicBoxCore
                        P87ap_LandauRightHalfZeroFree
                        P108a_RiemannStripEta
                        P108c_GrhGapContract P108e_GrhLayerContracts
                        P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108i_OneSidedLandauPositivity
                        P108k_HilbertPolyaLandauOpenAi
                        P108m_LatticeCohomGrhBridge.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. EXACT S^1 MIRROR-ANTIPODE CHARACTERIZATION ON (0, 1)                   *)
(** ========================================================================= *)

Lemma sin_2pi_zero_iff_half : forall u : R,
  0 < u < 1 ->
  (sin (2 * PI * u) = 0 <-> u = 1 / 2).
Proof.
  intros u [H0 H1]. pose proof PI_RGT_0 as Hpi. split.
  - intro Hsin.
    destruct (Rtotal_order u (1 / 2)) as [Hlt | [Heq | Hgt]]; [| exact Heq |].
    + exfalso.
      assert (Hp : 0 < sin (2 * PI * u)) by (apply sin_gt_0; nra).
      lra.
    + exfalso.
      assert (Hp : 0 < sin (2 * PI * u - PI)) by (apply sin_gt_0; nra).
      rewrite sin_minus, cos_PI, sin_PI in Hp.
      lra.
  - intros ->.
    replace (2 * PI * (1 / 2)) with PI by field.
    exact sin_PI.
Qed.

Theorem u_closed_to_S1_antipode_iff_mirror : forall u : R,
  in_unit_open u ->
  (u_closed_to_S1 u = (-1, 0) <-> snd (u_closed_to_S1 u) = 0) /\
  (snd (u_closed_to_S1 u) = 0 <-> u_closed_to_S1 (u_not_sign u) = u_closed_to_S1 u) /\
  (u_closed_to_S1 (u_not_sign u) = u_closed_to_S1 u <-> u = u_sign_mirror).
Proof.
  intros u Hu. split; [| split].
  - split.
    + intro Heq. rewrite Heq. reflexivity.
    + intro Hs. unfold u_closed_to_S1 in Hs; cbn [snd] in Hs.
      apply (proj1 (sin_2pi_zero_iff_half u Hu)) in Hs.
      rewrite Hs. exact u_closed_to_S1_sign_mirror_antipode.
  - split.
    + intro Hs. rewrite u_closed_to_S1_not_sign_conj.
      destruct (u_closed_to_S1 u) as [x y]; cbn [fst snd] in *.
      f_equal. lra.
    + intro Heq. rewrite u_closed_to_S1_not_sign_conj in Heq.
      destruct (u_closed_to_S1 u) as [x y]; cbn [fst snd] in *.
      injection Heq as Hy. lra.
  - split.
    + intro Heq. rewrite u_closed_to_S1_not_sign_conj in Heq.
      assert (Hs : snd (u_closed_to_S1 u) = 0).
      { destruct (u_closed_to_S1 u) as [x y]; cbn [fst snd] in *.
        injection Heq as Hy. lra. }
      unfold u_closed_to_S1 in Hs; cbn [snd] in Hs.
      exact (proj1 (sin_2pi_zero_iff_half u Hu) Hs).
    + intros ->. unfold u_sign_mirror, u_not_sign.
      replace (1 - 1 / 2) with (1 / 2) by lra. reflexivity.
Qed.

(** ========================================================================= *)
(** 2. CAYLEY UNITARY CIRCLE TRANSFORM (lam - i) / (lam + i) ON S^1           *)
(** ========================================================================= *)

Definition c_norm2 (z : C) : R := fst z * fst z + snd z * snd z.

Definition cayley_S1_num (lam : C) : C := (fst lam, snd lam - 1).

Definition cayley_S1_den (lam : C) : C := (fst lam, snd lam + 1).

Definition cayley_S1_norm2 (lam : C) : R :=
  c_norm2 (cayley_S1_num lam) / c_norm2 (cayley_S1_den lam).

Definition cayley_S1 (lam : C) : C :=
  let d := c_norm2 (cayley_S1_den lam) in
  ((fst lam * fst lam + (snd lam - 1) * (snd lam + 1)) / d,
   ((snd lam - 1) * fst lam - fst lam * (snd lam + 1)) / d).

Theorem cayley_S1_den_pos_strip : forall s : C,
  in_critical_strip s ->
  0 < c_norm2 (cayley_S1_den (snd s, u_sign_mirror - fst s)).
Proof.
  intros [sg t] [H0 H1].
  unfold cayley_S1_den, c_norm2, u_sign_mirror; cbn [fst snd] in *.
  nra.
Qed.

Theorem cayley_S1_norm2_eq : forall lam : C,
  0 < c_norm2 (cayley_S1_den lam) ->
  c_norm2 (cayley_S1 lam) = cayley_S1_norm2 lam.
Proof.
  intros [lr li] Hden.
  unfold cayley_S1, cayley_S1_norm2, cayley_S1_num, cayley_S1_den, c_norm2 in *;
    cbn [fst snd] in *.
  field. lra.
Qed.

Theorem cayley_S1_unit_circle_iff_real : forall lam : C,
  0 < c_norm2 (cayley_S1_den lam) ->
  (c_norm2 (cayley_S1 lam) = 1 <-> snd lam = 0).
Proof.
  intros [lr li] Hden. rewrite cayley_S1_norm2_eq by exact Hden.
  unfold cayley_S1_norm2, cayley_S1_num, cayley_S1_den, c_norm2 in *;
    cbn [fst snd] in *.
  split; intro H.
  - assert (Heq : lr * lr + (li - 1) * (li - 1) = lr * lr + (li + 1) * (li + 1)).
    { apply (Rmult_eq_reg_r (/ (lr * lr + (li + 1) * (li + 1)))).
      - unfold Rdiv in H. rewrite H. field. lra.
      - apply Rinv_neq_0_compat; lra. }
    lra.
  - subst li. field. lra.
Qed.

Theorem hermitian_eigenvalue_on_cayley_S1 :
  forall {A : Type} (xs : list A) (H : (A -> C) -> (A -> C)) (f : A -> C) (lam : C),
    is_hermitian xs H ->
    (forall x, H f x = c_mul lam (f x)) ->
    0 < fst (c_inner_sum xs f f) ->
    0 < c_norm2 (cayley_S1_den lam) /\ c_norm2 (cayley_S1 lam) = 1.
Proof.
  intros A xs H f lam Hherm Heig Hnorm.
  destruct (hilbert_polya_self_adj_eigenvalue_real xs H f lam Hherm Heig Hnorm) as [Hreal _].
  assert (Hden : 0 < c_norm2 (cayley_S1_den lam)).
  { unfold cayley_S1_den, c_norm2; cbn [fst snd]. rewrite Hreal. nra. }
  split; [exact Hden |].
  exact (proj2 (cayley_S1_unit_circle_iff_real lam Hden) Hreal).
Qed.

(** ========================================================================= *)
(** 3. FOUR-WAY HILBERT-POLYA CIRCLE EQUIVALENCE (RH & DIRICHLET GRH)         *)
(** ========================================================================= *)

Theorem hilbert_polya_circle_four_way_iff_rh :
  forall (W : Z) (gs : list Z) (alpha : R),
    (1 <= W)%Z ->
    gs <> [] ->
    let P_S1 :=
      forall s : C, in_critical_strip s -> eta_zero s -> u_closed_to_S1 (fst s) = (-1, 0) in
    let P_cayley :=
      forall s : C, in_critical_strip s -> eta_zero s ->
        c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 in
    let P_op :=
      forall s : C, in_critical_strip s -> eta_zero s ->
        exists (V : Z -> R) (f : Z -> C) (lam : C),
          is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
          (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
          0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
          snd lam = 0 /\
          s = (u_sign_mirror, fst lam) in
    (riemann_hypothesis <-> P_S1) /\
    (P_S1 <-> P_cayley) /\
    (P_cayley <-> P_op).
Proof.
  intros W gs alpha HW Hne P_S1 P_cayley P_op.
  assert (Hrh_S1 : riemann_hypothesis <-> P_S1).
  { split.
    - intros Hrh s Hs Hz. rewrite (Hrh s Hs Hz). exact u_closed_to_S1_sign_mirror_antipode.
    - intros HS1 s Hs Hz.
      destruct (u_closed_to_S1_antipode_iff_mirror (fst s) Hs) as [H1 [H2 H3]].
      apply (proj1 H3), (proj1 H2), (proj1 H1). exact (HS1 s Hs Hz). }
  assert (Hrh_cayley : riemann_hypothesis <-> P_cayley).
  { split.
    - intros Hrh s Hs Hz.
      pose proof (cayley_S1_den_pos_strip s Hs) as Hden.
      apply (proj2 (cayley_S1_unit_circle_iff_real _ Hden)).
      cbn [snd]. pose proof (Hrh s Hs Hz) as Heq. lra.
    - intros Hcay s Hs Hz.
      pose proof (cayley_S1_den_pos_strip s Hs) as Hden.
      pose proof (proj1 (cayley_S1_unit_circle_iff_real _ Hden) (Hcay s Hs Hz)) as H0.
      cbn [snd] in H0. lra. }
  pose proof (riemann_hypothesis_iff_per_zero_cf_kuttaka_op W gs alpha HW Hne) as Hrh_op.
  fold P_op in Hrh_op.
  split; [exact Hrh_S1 |].
  split; [tauto | tauto].
Qed.

Theorem hilbert_polya_circle_four_way_iff_dirichlet_grh :
  forall (chi : nat -> cyl_val) (W : Z) (gs : list Z) (alpha : R),
    (1 <= W)%Z ->
    gs <> [] ->
    let P_line :=
      forall s : C, in_critical_strip s ->
        c_lim (dirichlet_L_partial chi s) c_zero -> on_critical_line s in
    let P_S1 :=
      forall s : C, in_critical_strip s ->
        c_lim (dirichlet_L_partial chi s) c_zero -> u_closed_to_S1 (fst s) = (-1, 0) in
    let P_cayley :=
      forall s : C, in_critical_strip s ->
        c_lim (dirichlet_L_partial chi s) c_zero ->
        c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 in
    let P_op :=
      forall s : C, in_critical_strip s ->
        c_lim (dirichlet_L_partial chi s) c_zero ->
        exists (V : Z -> R) (f : Z -> C) (lam : C),
          is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
          (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
          0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
          snd lam = 0 /\
          s = (u_sign_mirror, fst lam) in
    (P_line <-> P_S1) /\
    (P_S1 <-> P_cayley) /\
    (P_cayley <-> P_op).
Proof.
  intros chi W gs alpha HW Hne P_line P_S1 P_cayley P_op.
  assert (Hline_S1 : P_line <-> P_S1).
  { split.
    - intros Hl s Hs Hz. rewrite (Hl s Hs Hz). exact u_closed_to_S1_sign_mirror_antipode.
    - intros HS1 s Hs Hz.
      destruct (u_closed_to_S1_antipode_iff_mirror (fst s) Hs) as [H1 [H2 H3]].
      unfold on_critical_line.
      apply (proj1 H3), (proj1 H2), (proj1 H1). exact (HS1 s Hs Hz). }
  assert (Hline_cayley : P_line <-> P_cayley).
  { split.
    - intros Hl s Hs Hz.
      pose proof (cayley_S1_den_pos_strip s Hs) as Hden.
      apply (proj2 (cayley_S1_unit_circle_iff_real _ Hden)).
      cbn [snd]. pose proof (Hl s Hs Hz) as Heq. unfold on_critical_line in Heq. lra.
    - intros Hcay s Hs Hz.
      pose proof (cayley_S1_den_pos_strip s Hs) as Hden.
      pose proof (proj1 (cayley_S1_unit_circle_iff_real _ Hden) (Hcay s Hs Hz)) as H0.
      cbn [snd] in H0. unfold on_critical_line. lra. }
  pose proof (dirichlet_grh_line_iff_per_zero_cf_kuttaka_op chi W gs alpha HW Hne) as Hline_op.
  fold P_line P_op in Hline_op.
  split; [exact Hline_S1 |].
  split; [tauto | tauto].
Qed.

(** ========================================================================= *)
(** 4. RETURN LEG CLOSURE: GrhGlobalGaps <-> grh_gray_spectral_pinpoint <-> L4*)
(** ========================================================================= *)

Theorem grh_gray_spectral_pinpoint_iff_half_decay :
  forall (d : Z) (q : nat) (phi_q c_q : R),
    grh_gray_spectral_pinpoint d q phi_q c_q <->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        prime_remainder d q X phi_q c_q <= C0 * exp ((- 1 / 2) * ln (INR X)).
Proof.
  intros d q phi_q c_q; split.
  - intro Hpin.
    destruct (hilbert_polya_pinpoint_yields_nonneg_landau_tail d q phi_q c_q Hpin)
      as [C0 [HC0 Htail]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    pose proof (proj1 (Htail 0 ltac:(lra) X HX)) as Hbd.
    replace (0 - 1 / 2) with (- 1 / 2) in Hbd by lra.
    exact Hbd.
  - intros [C0 [HC0 Hbd]].
    destruct (cf_kuttaka_const_eigenmodes 1%Z [0%Z] 0 0 ltac:(lia) ltac:(discriminate))
      as [Hherm [Heig [Hnorm _]]].
    replace (0 + 0) with 0 in Heig by lra.
    exists 1%Z, [0%Z], (cf_kuttaka_op 1%Z 0 (fun _ => 0)), [(fun _ : Z => (1, 0), (0, 0), C0)].
    repeat split; try lia; [exact Hherm | |].
    + constructor; [split; assumption | constructor].
    + intros X HX.
      cbn [spectral_mode_envelope snd].
      rewrite Rabs_pos_eq by exact HC0.
      unfold u_sign_mirror.
      replace (1 / 2 - 0 - 1) with (- 1 / 2) by lra.
      pose proof (Hbd X HX) as Hle. lra.
Qed.

Theorem grh_gaps_eps0_constructs_hilbert_polya_pinpoint :
  forall (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (d : Z) (q : nat) (phi_q c_q C0 : R),
    0 <= C0 ->
    (forall X : nat, (1 <= X)%nat ->
       exists m h_main V delta rowDim err_lo err_hi diag off_diag,
         GrhGlobalGaps Place pbase arch_norm pnorm
                       (INR X) 0 C0 m h_main V delta rowDim
                       (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag) ->
    grh_gray_spectral_pinpoint d q phi_q c_q /\
    grh_poincare_gray_pinpoint d q phi_q c_q /\
    exists C1 : R, 0 <= C1 /\
      forall eps : R, 0 <= eps ->
        Layer4_TwistDeterminantContract
          unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
          d q phi_q c_q eps (C1 + 1).
Proof.
  intros Place pbase arch_norm pnorm d q phi_q c_q C0 HC0 Hgaps.
  assert (Hhalf : exists C : R, 0 <= C /\
    forall X : nat, (1 <= X)%nat ->
      prime_remainder d q X phi_q c_q <= C * exp ((- 1 / 2) * ln (INR X))).
  { exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hgaps X HX) as (m & h_main & V & delta & rowDim & err_lo & err_hi & diag & off_diag & G).
    pose proof (grh_gaps_imply_prime_remainder_decay
                  Place pbase arch_norm pnorm d q X phi_q c_q 0 C0
                  m h_main V delta rowDim err_lo err_hi diag off_diag G) as Hrem.
    replace (0 - 1 / 2) with (- 1 / 2) in Hrem by lra.
    exact Hrem. }
  pose proof (proj2 (grh_gray_spectral_pinpoint_iff_half_decay d q phi_q c_q) Hhalf) as Hpin.
  split; [exact Hpin |].
  split; [exact (gray_hermitian_implies_poincare_pinpoint d q phi_q c_q Hpin) |].
  exact (hilbert_polya_pinpoint_closes_layer4 d q phi_q c_q Hpin).
Qed.

Theorem hilbert_polya_circle_full_master_closure :
  forall (q : Z) (phi : Z -> R) (c_q : R) (V V' : C -> C)
         (W : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W)%Z ->
    gs <> [] ->
    grh_gray_spectral_pinpoint 1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q ->
    is_hol_halfplane (1 / 2) V V' ->
    (forall s H : C, 2 < fst s ->
       c_lim (prime_prog_dirichlet 1%Z (Z.to_nat q) s) H ->
       c_mul (c_sub s c_one) (V s) =
       c_sub (c_mul (c_sub s c_one) (c_scale (INR (phi_totient (Z.to_nat q))) H)) c_one) ->
    grh_poincare_gray_pinpoint 1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q /\
    (exists C0 : R, 0 <= C0 /\
       forall eps : R, 0 <= eps ->
         Layer4_TwistDeterminantContract
           unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
           1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q eps (C0 + 1)) /\
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    riemann_hypothesis /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V_op) /\
         (forall g, cf_kuttaka_op W alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
         snd lam = 0 /\
         s = (u_sign_mirror, fst lam)).
Proof.
  intros q phi c_q V V' W gs alpha Hq Hprim HW Hne Hpin HV HVeq.
  split; [exact (gray_hermitian_implies_poincare_pinpoint _ _ _ _ Hpin) |].
  destruct (hilbert_polya_and_landau_hol_V_closes_grh_and_rh q phi c_q V V' Hq Hprim Hpin HV HVeq)
    as [HL4 [Hdir [Hrh _]]].
  split; [exact HL4 |].
  split; [exact Hdir |].
  split; [exact Hrh |].
  destruct (hilbert_polya_circle_four_way_iff_rh W gs alpha HW Hne) as [H1 [H2 H3]].
  intros s Hs Hz.
  split; [exact (proj1 H1 Hrh s Hs Hz) |].
  split; [exact (proj1 H2 (proj1 H1 Hrh) s Hs Hz) |].
  exact (proj1 H3 (proj1 H2 (proj1 H1 Hrh)) s Hs Hz).
Qed.
