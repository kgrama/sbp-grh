(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108w_PrimeBlowupFilterErh.v — Prime Blow-Up Filter <-> ERH Closure
 *   (RH, Coprime/Primitive Dirichlet GRH, Eisenstein & Quadratic/Abelian ERH)
 *
 *  Wires SBP's blow-up / Leray / BKM contraction filter ([P87ah2], [P116d])
 *  directly onto the prime-remainder fluctuation gain tracked by ERH
 *  ([P108o], [P108p], [P108q2], [P108t], [P108u], [P108v]):
 *    1. Scale-shifted prime gain [prime_erh_gain_eps q c_q eps X] (= |prime_rem| * X^(1/2 - eps))
 *       and compactified prime fluctuation field [prime_compact_field_eps q c_q eps] on [[0, 1]].
 *       (At [eps > 0], boundedness is fully consistent with Littlewood's Omega oscillation.)
 *    2. Converse ([not_rh_forces_eps_prime_blowup_dual]): [~ critical_line_eta] forces
 *       [ns_blowup_dual_pinpoint] on [prime_compact_field_eps q c_q eps] for some [eps > 0]
 *       (and at [eps = 0]), refuting [P116a.ns_regularity_pinpoint] & any Leray telescope.
 *    3. Forward closure ([prime_eps_blowup_filter_closes_rh_and_grh],
 *       [leray_and_bkm_prime_blowup_filter_closes_rh_and_grh]):
 *       filtering prime blow-up for all [eps > 0] (directly or via discrete Leray
 *       energy telescoping / BKM Gronwall control from [P87ah2]) discharges
 *       [critical_line_eta], [riemann_hypothesis], [OaiErhFullComparison], two-sided
 *       Dirichlet GRH for [(q, phi)], and the 4-way Hilbert-Polya circle.
 *    4. Global ERH closure ([prime_blowup_filter_all_primitive_closes_full_erh]):
 *       filtering [prime_compact_field_eps q c_q eps] across primitive moduli [q > 1]
 *       simultaneously discharges RH, every coprime-supported Dirichlet GRH ([P108t]),
 *       Eisenstein Dedekind ERH ([P108u]), and every odd-prime quadratic &
 *       multiquadratic Dedekind zeta ERH ([P108v]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp Classical.
From SBP Require Import N05_ContinuousLine N15_VonMangoldtLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P03e_HalfSpacePolyhedron
                        P85f_ComplexDirichlet P85f1_ComplexSeriesCore P85n1_PrimeAbelCancel
                        P87ad1_GraySpectralPinpoint P87ah2_LargeData3DLerayContraction
                        P87an1_ComplexPrimitiveCylCore P87k_DirichletCylinderL
                        P108a_RiemannStripEta P108e_GrhLayerContracts
                        P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108j_OpenAiAnalyticPort P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation P108p_ErhUnifiedFrontier
                        P108q1_RamanujanCfStepCore P108q2_CfGrhRhResolution
                        P108s_FiniteConductorIdealChar P108t_PrimitiveConductorGrhDescent
                        P108u1_EisensteinChi3Core P108u_EisensteinDedekindZetaErh
                        P108v_QuadraticAbelianErh
                        P116a_MillenniumFrameworks P116d_MillenniumStructuralClosure.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. COMPACTIFIED SCALE-SHIFTED PRIME FIELD & CF STEP-ERROR BRIDGE          *)
(** ========================================================================= *)

Definition prime_erh_gain_eps (q : Z) (c_q eps : R) (X : nat) : R :=
  Rabs (prime_rem_q q c_q X) * exp ((1 / 2 - eps) * ln (INR X)).

Definition prime_gain_eps_blowup_dual (q : Z) (c_q eps : R) : Prop :=
  forall B : R, exists X : nat, (1 <= X)%nat /\ B < prime_erh_gain_eps q c_q eps X.

Definition prime_compact_field_eps (q : Z) (c_q eps t : R) : R :=
  if Rlt_le_dec t 1 then prime_erh_gain_eps q c_q eps (Z.to_nat (up (/ (1 - t)))) else 0.

Lemma prime_erh_gain_eps_0_eq : forall (q : Z) (c_q : R) (X : nat),
  prime_erh_gain_eps q c_q 0 X = prime_erh_gain q c_q X.
Proof.
  intros q c_q X; unfold prime_erh_gain_eps, prime_erh_gain, prime_rem_q.
  replace (1 / 2 - 0) with (1 / 2) by ring; reflexivity.
Qed.

Lemma prime_compact_field_eps_hits_ge_2 : forall (q : Z) (c_q eps : R) (X : nat),
  (2 <= X)%nat ->
  let t := 1 - / (INR X - 1 / 2) in
  0 <= t <= 1 /\ prime_compact_field_eps q c_q eps t = prime_erh_gain_eps q c_q eps X.
Proof.
  intros q c_q eps X HX t.
  assert (HX_R : 2 <= INR X) by (replace 2 with (INR 2) by (cbn [INR]; ring); apply le_INR; exact HX).
  set (y := INR X - 1 / 2).
  assert (Hy_ge : 3 / 2 <= y) by (unfold y; lra).
  assert (Hy_pos : 0 < y) by lra.
  assert (Hinv_lt1 : / y < 1) by (rewrite <- Rinv_1; apply Rinv_lt_contravar; lra).
  assert (Hinv_pos : 0 < / y) by (apply Rinv_0_lt_compat; exact Hy_pos).
  assert (Ht_bnd : 0 <= t /\ t < 1) by (unfold t; fold y; lra).
  split; [lra |].
  unfold prime_compact_field_eps; destruct (Rlt_le_dec t 1) as [Hlt | Hge]; [| lra].
  replace (1 - t) with (/ y) by (unfold t; fold y; ring).
  rewrite Rinv_inv.
  destruct (archimed y) as [Hu_gt Hu_le].
  assert (Hlt1 : (up y - Z.of_nat X < 1)%Z)
    by (apply lt_IZR; rewrite minus_IZR, <- INR_IZR_INZ; cbn [IZR]; unfold y in *; lra).
  assert (Hgt_m1 : (- 1 < up y - Z.of_nat X)%Z)
    by (apply lt_IZR; rewrite minus_IZR, <- INR_IZR_INZ; cbn [IZR]; unfold y in *; lra).
  assert (Hup_eq : up y = Z.of_nat X) by lia.
  rewrite Hup_eq, Nat2Z.id; reflexivity.
Qed.

Lemma prime_gain_eps_blowup_iff_ns_blowup_dual : forall (q : Z) (c_q eps : R),
  prime_gain_eps_blowup_dual q c_q eps <->
  ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps).
Proof.
  intros q c_q eps; split.
  - intros Hblow; exists 1; split; [lra |].
    intro M.
    destruct (Hblow (Rmax M (prime_erh_gain_eps q c_q eps 1%nat))) as [X [HX1 Hgt]].
    assert (HX2 : (2 <= X)%nat).
    { destruct (le_lt_dec 2 X) as [H2 | H1]; [exact H2 |].
      assert (Heq1 : X = 1%nat) by lia; subst X.
      pose proof (Rmax_r M (prime_erh_gain_eps q c_q eps 1%nat)); lra. }
    destruct (prime_compact_field_eps_hits_ge_2 q c_q eps X HX2) as [[Ht0 Ht1] Heq].
    exists (1 - / (INR X - 1 / 2)); repeat split; try assumption.
    rewrite Heq; pose proof (Rmax_l M (prime_erh_gain_eps q c_q eps 1%nat)); lra.
  - intros [T [_ Hns]] B.
    destruct (Hns (Rmax 0 B)) as [t [_ Hgt]].
    unfold prime_compact_field_eps in Hgt; destruct (Rlt_le_dec t 1) as [Ht1 | Hge].
    + set (y := / (1 - t)) in *.
      assert (Hy_pos : 0 < y) by (unfold y; apply Rinv_0_lt_compat; lra).
      destruct (archimed y) as [Hu_gt _].
      assert (Hu_pos : (0 < up y)%Z) by (apply lt_IZR; cbn [IZR]; lra).
      exists (Z.to_nat (up y)); split; [lia |].
      pose proof (Rmax_r 0 B); lra.
    + pose proof (Rmax_l 0 B); lra.
Qed.

Lemma prime_gain_eps_bounded_of_not_ns_blowup : forall (q : Z) (c_q eps : R),
  ~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps) ->
  exists B : R, 0 <= B /\ forall X : nat, (1 <= X)%nat -> prime_erh_gain_eps q c_q eps X <= B.
Proof.
  intros q c_q eps Hno.
  assert (Hnb : ~ prime_gain_eps_blowup_dual q c_q eps)
    by (intro Hb; apply Hno; apply (proj1 (prime_gain_eps_blowup_iff_ns_blowup_dual q c_q eps)); exact Hb).
  unfold prime_gain_eps_blowup_dual in Hnb; apply not_all_ex_not in Hnb; destruct Hnb as [B HB].
  exists (Rmax 0 B); split; [apply Rmax_l |].
  intros X HX; destruct (Rle_lt_dec (prime_erh_gain_eps q c_q eps X) B) as [Hle | Hgt].
  - eapply Rle_trans; [exact Hle | apply Rmax_r].
  - exfalso; apply HB; exists X; split; assumption.
Qed.

Lemma not_ns_blowup_eps_implies_cf_step_error_decay : forall (q : Z) (c_q : R),
  (forall eps : R, 0 < eps -> ~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps)) ->
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        exists W : CfPrimeStepWitness q c_q X,
          exp (ln (INR X) / 2) *
          (cf_scale q c_q X W *
           cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) <=
          C0 * exp (eps * ln (INR X)).
Proof.
  intros q c_q Hno eps Heps.
  destruct (prime_gain_eps_bounded_of_not_ns_blowup q c_q eps (Hno eps Heps)) as [B [HB0 Hbd]].
  exists B; split; [exact HB0 |].
  intros X HX.
  destruct (prime_rem_to_exact_cf_step_witness q c_q X HX) as [W [Ha [Hb [HK [Hsc [_ Hgain]]]]]].
  exists W; rewrite Ha, Hb, HK, Hsc, Rmult_1_l, Hgain.
  unfold prime_erh_gain.
  pose proof (Hbd X HX) as Hbe; unfold prime_erh_gain_eps in Hbe.
  assert (Hexp_eq : exp ((1 / 2) * ln (INR X)) =
                    exp ((1 / 2 - eps) * ln (INR X)) * exp (eps * ln (INR X))).
  { rewrite <- exp_plus; f_equal; ring. }
  rewrite Hexp_eq, <- Rmult_assoc.
  apply Rmult_le_compat_r; [left; apply exp_pos | exact Hbe].
Qed.

(** ========================================================================= *)
(** 2. CONVERSE: OFF-LINE ZERO FORCES PRIME BLOW-UP & REFUTES REGULARITY      *)
(** ========================================================================= *)

Theorem not_rh_forces_eps_prime_blowup_dual :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (~ critical_line_eta) ->
    (ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q 0) /\
     forall (nu E_0 : R) (E D : R -> R),
       ~ ns_regularity_pinpoint nu E_0 E D (prime_compact_field_eps q c_q 0)) /\
    (exists eps : R, 0 < eps /\
       ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps) /\
       forall (nu E_0 : R) (E D : R -> R),
         ~ ns_regularity_pinpoint nu E_0 E D (prime_compact_field_eps q c_q eps)).
Proof.
  intros q phi c_q Hq Hprim Hncl.
  assert (H0 : ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q 0)).
  { apply (proj1 (prime_gain_eps_blowup_iff_ns_blowup_dual q c_q 0)).
    intro B; destruct (not_critical_line_forces_erh_s_lower q phi c_q Hq Hprim Hncl B)
      as [X [HX [_ Hgt]]].
    exists X; split; [exact HX | rewrite prime_erh_gain_eps_0_eq; exact Hgt]. }
  split; [split; [exact H0 | intros nu E_0 E D; exact (ns_blowup_dual_refutes_regularity_pinpoint nu E_0 E D _ H0)] |].
  assert (Hnrh : ~ riemann_hypothesis) by (intro Hrh; apply Hncl; exact Hrh).
  destruct (not_rh_forces_universal_prime_oscillation Hnrh) as [theta [[Hth1 Hth2] Hosc]].
  set (eps := (theta - 1 / 2) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  assert (Heps_blow : ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps)).
  { apply (proj1 (prime_gain_eps_blowup_iff_ns_blowup_dual q c_q eps)).
    intro B; set (C0 := Rmax 0 B).
    destruct (Hosc q phi c_q Hq Hprim C0 ltac:(unfold C0; apply Rmax_l) 1%nat) as [X [HX Hgt]].
    exists X; split; [exact HX |].
    assert (Hln : 0 <= ln (INR X)).
    { rewrite <- ln_1; apply ln_le_compat; [lra |].
      replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX. }
    assert (Hprod : 1 <= exp ((theta - 1) * ln (INR X)) * exp ((1 / 2 - eps) * ln (INR X))).
    { rewrite <- exp_plus; replace ((theta - 1) * ln (INR X) + (1 / 2 - eps) * ln (INR X))
        with (eps * ln (INR X)) by (unfold eps; field).
      assert (Hex_nn : 0 <= eps * ln (INR X)) by nra.
      rewrite <- exp_0 at 1; destruct Hex_nn as [Hlt | <-]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    unfold prime_erh_gain_eps, prime_rem_q.
    pose proof (exp_pos ((1 / 2 - eps) * ln (INR X))) as HEp.
    pose proof (Rmax_l 0 B); pose proof (Rmax_r 0 B).
    eapply Rle_lt_trans with (C0 * 1); [unfold C0; lra |].
    eapply Rle_lt_trans with (C0 * exp ((theta - 1) * ln (INR X)) * exp ((1 / 2 - eps) * ln (INR X))).
    - rewrite Rmult_assoc; apply Rmult_le_compat_l; [unfold C0; lra | exact Hprod].
    - apply Rmult_lt_compat_r; [exact HEp | exact Hgt]. }
  exists eps; split; [exact Heps | split; [exact Heps_blow |]].
  intros nu E_0 E D; exact (ns_blowup_dual_refutes_regularity_pinpoint nu E_0 E D _ Heps_blow).
Qed.

(** ========================================================================= *)
(** 3. BLOW-UP & LERAY/BKM FILTER ON PRIMES CLOSES FULL ERH & HP             *)
(** ========================================================================= *)

Theorem prime_eps_blowup_filter_closes_rh_and_grh :
  forall (q : Z) (phi : Z -> R) (c_q : R) (W_op : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W_op)%Z -> gs <> [] ->
    (forall eps : R, 0 < eps -> ~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps)) ->
    ErhPrimeGainUpperFrontier q c_q /\
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
    inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
      nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) -> s <> (1, 0) -> ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full) /\
    (forall s L, 0 < fst s < 1 / 2 -> c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s L, 1 / 2 < fst s -> c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s L, in_critical_strip s -> c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
       c_is_zero L -> fst s = 1 / 2) /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
         snd lam = 0 /\ s = (u_sign_mirror, fst lam)).
Proof.
  intros q phi c_q W_op gs alpha Hq Hprim HW Hgs Hfilter.
  pose proof (not_ns_blowup_eps_implies_cf_step_error_decay q c_q Hfilter) as Hcf.
  destruct (any_cf_step_error_resolves_grh_and_rh q phi c_q W_op gs alpha Hq Hprim HW Hgs Hcf)
    as [_ [_ [Hfront [Hcmp [Hoai [Hcl [Hrh [Hml Hhp]]]]]]]].
  destruct (primitive_cf_step_error_closes_two_sided_grh q phi c_q W_op gs alpha Hq Hprim HW Hgs Hcf)
    as [Hgl [Hgr Hgc]].
  exact (conj Hfront (conj Hcmp (conj Hoai (conj Hcl (conj Hrh (conj Hml (conj Hgl (conj Hgr (conj Hgc Hhp))))))))).
Qed.

(** Leray energy-dissipation OR BKM Gronwall blow-up filter on primes closes RH & GRH. *)
Theorem leray_or_bkm_prime_filter_closes_rh_and_grh :
  forall (q : Z) (phi : Z -> R) (c_q : R) (W_op : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W_op)%Z -> gs <> [] ->
    (forall eps : R, 0 < eps ->
       exists (E_p Omega_p : nat -> R) (nu dt : R),
         0 < nu /\ 0 < dt /\
         (forall n : nat, 0 <= E_p n) /\
         (forall n : nat, 0 <= Omega_p n) /\
         (forall n : nat, prime_erh_gain_eps q c_q eps (S n) <= Omega_p n) /\
         ((forall n : nat, E_p (S n) + 2 * nu * dt * Omega_p n <= E_p n) \/
          exists (lam1 C_S B_bkm : R), 0 < lam1 /\ 0 < C_S /\
            (forall n : nat, Omega_p (S n) <= Omega_p n + dt * (C_S * Omega_p n * sqrt (Omega_p n) - nu * lam1 * Omega_p n)) /\
            (forall n : nat, dt * C_S * rsum_seq (fun j => sqrt (Omega_p j)) n <= B_bkm))) ->
    critical_line_eta /\
    riemann_hypothesis /\
    (forall s L, in_critical_strip s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> c_is_zero L -> fst s = 1 / 2) /\
    (forall eps : R, 0 < eps -> ~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps)).
Proof.
  intros q phi c_q W_op gs alpha Hq Hprim HW Hgs Hdom.
  assert (Hfilt : forall eps : R, 0 < eps -> ~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps)).
  { intros eps Heps Hblow.
    destruct (Hdom eps Heps) as [E_p [Omega_p [nu [dt [Hnu [Hdt [HE [HOm [Hle Hmech]]]]]]]]].
    assert (Hbd : exists B : R, forall X : nat, (1 <= X)%nat -> prime_erh_gain_eps q c_q eps X <= B).
    { destruct Hmech as [Hleray | [lam1 [C_S [B_bkm [Hlam [HCS [Hst Hbkm]]]]]]].
      - exists (E_p 0%nat / (2 * nu * dt)); intros X HX.
        destruct X as [| n]; [lia |].
        eapply Rle_trans; [exact (Hle n) |].
        exact (proj2 (proj2 (leray_discrete_energy_telescoping E_p Omega_p nu dt Hnu Hdt HE HOm Hleray n))).
      - exists (exp B_bkm * Omega_p 0%nat); intros X HX.
        destruct X as [| n]; [lia |].
        eapply Rle_trans; [exact (Hle n) |].
        exact (proj2 (proj2 (ns_3d_large_data_bkm_gronwall_bound Omega_p nu lam1 C_S dt Hnu Hlam HCS Hdt HOm Hst) n B_bkm (Hbkm n))). }
    destruct Hbd as [B HB].
    destruct (proj2 (prime_gain_eps_blowup_iff_ns_blowup_dual q c_q eps) Hblow B) as [X [HX Hgt]].
    pose proof (HB X HX); lra. }
  destruct (prime_eps_blowup_filter_closes_rh_and_grh q phi c_q W_op gs alpha Hq Hprim HW Hgs Hfilt)
    as [_ [_ [_ [Hcl [Hrh [_ [_ [_ [Hgc _]]]]]]]]].
  exact (conj Hcl (conj Hrh (conj Hgc Hfilt))).
Qed.

(** Character-wise prime blow-up filter closes ALL coprime/primitive Dirichlet GRH,
    Eisenstein Dedekind zeta ERH, and all odd-prime quadratic/multiquadratic Dedekind ERH. *)
Theorem prime_blowup_filter_all_primitive_closes_full_erh :
  forall (W_op : Z) (gs : list Z) (alpha : R),
    (1 <= W_op)%Z -> gs <> [] ->
    (forall q : Z, (1 < q)%Z ->
       exists c_q : R, forall eps : R, 0 < eps ->
         ~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps)) ->
    critical_line_eta /\
    riemann_hypothesis /\
    (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
       (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
          forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
       (forall s L, in_critical_strip s ->
          c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
    (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
    (forall (p : Z), Z.prime p -> (2 < p)%Z ->
       forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
    (forall (p0 : Z) (ps : list Z),
       Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
       forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2).
Proof.
  intros W_op gs alpha HW Hgs Hfilt.
  assert (Hcf : forall q : Z, (1 < q)%Z ->
    exists c_q : R, forall eps : R, 0 < eps -> exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        exists W : CfPrimeStepWitness q c_q X,
          exp (ln (INR X) / 2) *
          (cf_scale q c_q X W * cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) <=
          C0 * exp (eps * ln (INR X))).
  { intros q Hq; destruct (Hfilt q Hq) as [c_q Hc]; exists c_q;
      exact (not_ns_blowup_eps_implies_cf_step_error_decay q c_q Hc). }
  destruct (Hcf 3%Z ltac:(lia)) as [c_3 Hcf3].
  destruct (eis_dedekind_erh_and_hp_closure_via_cf_frontier c_3 W_op gs alpha HW Hgs Hcf3)
    as [Heis [_ [_ [_ [Hcl [Hrh _]]]]]].
  split; [exact Hcl | split; [exact Hrh | split]].
  - intros M chi Hchi.
    destruct (coprime_supported_grh_and_rh_via_kuttaka_descent M chi W_op gs alpha Hchi HW Hgs)
      as [f [phi [Hf1 [_ [Hpm [Hp1 Hp_gt]]]]]].
    destruct (Nat.eq_dec f 1%nat) as [-> | Hne1].
    + left; exists phi; split; [exact Hpm | exact (Hp1 eq_refl)].
    + right; destruct (Hp_gt ltac:(lia)) as [_ Hgrh].
      destruct (Hcf (Z.of_nat f) ltac:(lia)) as [c_f Hcff].
      exact (proj1 (proj2 (proj2 (Hgrh c_f Hcff)))).
  - split; [exact Heis | split].
    + intros p Hp Hp2 s Hs.
      destruct (Hcf p ltac:(lia)) as [c_p Hcfp].
      exact (proj1 (quad_dedekind_erh_and_hp_closure_via_cf_frontier p c_p W_op gs alpha Hp Hp2 HW Hgs Hcfp) s Hs).
    + intros p0 ps Hps s Hs.
      assert (Hfa : Forall (fun p => exists c_p : R,
        forall eps : R, 0 < eps -> exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exists W : CfPrimeStepWitness p c_p X,
              exp (ln (INR X) / 2) *
              (cf_scale p c_p X W * cf_step_err (cf_a p c_p X W) (cf_b p c_p X W) (cf_K p c_p X W)) <=
              C0 * exp (eps * ln (INR X))) (p0 :: ps)).
      { eapply Forall_impl; [| exact Hps]; intros p [_ Hp2]; exact (Hcf p ltac:(lia)). }
      exact (proj2 (proj2 (multiquadratic_dedekind_erh_and_hp_closure p0 ps W_op gs alpha Hps HW Hgs Hfa)) s Hs).
Qed.

(** Explicit converse: if [~ critical_line_eta], NO bounded Leray prime telescope
    can dominate [prime_erh_gain_eps q c_q eps] for all [eps > 0]. *)
Theorem not_rh_refutes_leray_prime_filter :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (~ critical_line_eta) ->
    exists eps : R, 0 < eps /\
      ~ (exists (E_p Omega_p : nat -> R) (nu dt : R),
           0 < nu /\ 0 < dt /\
           (forall n : nat, 0 <= E_p n) /\
           (forall n : nat, 0 <= Omega_p n) /\
           (forall n : nat, prime_erh_gain_eps q c_q eps (S n) <= Omega_p n) /\
           (forall n : nat, E_p (S n) + 2 * nu * dt * Omega_p n <= E_p n)).
Proof.
  intros q phi c_q Hq Hprim Hncl.
  destruct (not_rh_forces_eps_prime_blowup_dual q phi c_q Hq Hprim Hncl)
    as [_ [eps [Heps [Hblow _]]]].
  exists eps; split; [exact Heps |].
  intros [E_p [Omega_p [nu [dt [Hnu [Hdt [HE [HOm [Hle Hleray]]]]]]]]].
  destruct (proj2 (prime_gain_eps_blowup_iff_ns_blowup_dual q c_q eps) Hblow (E_p 0%nat / (2 * nu * dt)))
    as [X [HX Hgt]].
  destruct X as [| n]; [lia |].
  pose proof (Hle n) as H1.
  pose proof (proj2 (proj2 (leray_discrete_energy_telescoping E_p Omega_p nu dt Hnu Hdt HE HOm Hleray n))) as H2.
  lra.
Qed.
