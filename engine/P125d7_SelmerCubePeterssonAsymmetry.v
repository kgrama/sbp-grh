(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d7_SelmerCubePeterssonAsymmetry.v — Symmetric Petersson Sqrt Wall vs.
 *   Parity-Asymmetric Selmer Cubes & Asymmetric Discretization Trigger.
 *
 *  Formalizes the structural distinction and discretization trigger described
 *  in the companion monographs ([sbp-elliptic-serre-class.tex],
 *  [rh-discretization-monograph.tex], [ns-erh.tex], [a-sign-is-a-wasted-bit.tex]):
 *    1. [selmer_cube_parity_asymmetry]: Petersson's local wall [|a| <= 2*sqrt p]
 *       is symmetric 2-fold ([a <-> -a]) with strict integer gap [a^2 <= 4p - 1],
 *       whereas a Selmer cylinder lives in the discrete cube [B_m^r] of volume
 *       [m^r] ([m^3] for [r = 3]) with parity-asymmetric mirrors:
 *         - odd [m]:  neg-mirror fixed <= 1 ({0}^r) & comp-mirror fixed <= 1;
 *         - even [m]: neg-mirror fixed <= 2^r (2-torsion {0, m/2}^r) while
 *                     comp-mirror fixed = 0 (strictly virtual for r >= 1).
 *    2. [selmer_cube_triggers_asymmetric_discretization]: applying
 *       [P125a.usb_three_regime_stability_dichotomy] to [selmer_vs_petersson_usb]
 *       (P = m^r, Q = band) vs. its reciprocal mirror [petersson_vs_selmer_usb]
 *       (P = band, Q = m^r): whenever [Q < m^r], the forward cube carrier
 *       enters [RegUnstable] ([kuttaka_rebase_is_affine = false], triggering
 *       discretization/rebase and finite-time blow-up past the cubic fold
 *       [4/9 * Om_star]), while the mirror side stays [RegStable] or
 *       [RegMetastable] ([kuttaka_rebase_is_affine = true], [rhs <= 0]).
 *    3. [prime_cube_vs_petersson_sqrt_asymmetry]: unconditionally for every
 *       prime [p >= 2], comparing the cube [p^3] against Petersson's [2*sqrt p]
 *       puts the forward carrier in [RegUnstable] and its mirror in [RegStable];
 *       at [p = 2], rank [r = 1] ([2^1 = 2] vs [2*sqrt 2]) sits strictly in
 *       [RegMetastable] (affine yet semicritically amplifying above the fold),
 *       so stepping [r = 1 -> 3] drives the crossing into discretization.
 *    4. [selmer_cube_asymmetry_vs_budget_wall]: contrasts direct [p^3] vs
 *       [2*sqrt p] discretization triggering with the logarithmic Selmer
 *       budget [err_lo + err_hi <= ln (m^r) <= C0 * exp (eps * ln X)] used in
 *       [P125d6.pp_selmer_mirror_wedge_hyp].
 *    5. [selmer_cube_petersson_virtual_mirror_alignment]: for every prime [p],
 *       integer modulus [m > 0], and rank [r], the exact mirror alignment
 *       [selmer_cube_vol m r = petersson_band p] is strictly impossible
 *       (virtual on Z, via [P125d6.prime_not_square_Z]); consequently the
 *       forward and mirror carriers NEVER share affinity -- exactly one is
 *       affine and the other triggers [RegUnstable] discretization.
 *    6. [selmer_petersson_usb_xor_discharge]: lifts Section 5 to [P120]
 *       [DomainAffineWitness] XOR discharge: for every prime [p], [m > 0], [r],
 *       exactly one of [U_fwd := selmer_vs_petersson_usb m r (petersson_band p)]
 *       and [U_mir := petersson_vs_selmer_usb m r (petersson_band p)] admits a
 *       [DomainAffineWitness], discharging both simultaneously is [False]
 *       (virtual equality), and the winning witness extracts its strict square
 *       gap ([(m^r)^2 <= 4p - 1] or [4p + 1 <= (m^r)^2]).
 *
 *  Scope note: Every theorem in this file is 100% unconditional. It captures
 *  the asymmetric discretization trigger between Selmer cubes and the
 *  Petersson sqrt wall; it does NOT claim to discharge the open global
 *  cross-prime Petersson-Siegel wedge [pp_wedge_hyp] at [beta < 1].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia.
From SBP Require Import N19_ResidueModLine
                        P00R_CylinderEquivalence
                        P00V_SelmerCylinder
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P116d_MillenniumStructuralClosure
                        P116e_NSInstabilityAndForcedBridge
                        P116f_NDNavierStokesKuttakaCF
                        P116i_NsPhaseTransitionCriticality
                        P120_UniversalSolverWitness
                        P125a_ThreeRegimeStabilityLaw
                        P125d6_PeterssonSqrtWedge.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 0. CARRIERS: PETERSSON SQRT BAND & SELMER CUBE VOLUME                     *)
(** ========================================================================= *)

Definition petersson_band (p : nat) : R :=
  2 * sqrt (INR p).

Definition selmer_cube_vol (m : Z) (r : nat) : R :=
  INR ((Z.to_nat m) ^ r).

Definition selmer_vs_petersson_usb (m : Z) (r : nat) (Q : R) : UniversalSolverBase :=
  mk_std_usb unit
    (fun _ => cyl_finite (selmer_cube_vol m r) 0)
    (fun _ => selmer_cube_vol m r)
    (fun _ => pos_guard Q)
    (pos_guard_nondeg unit (fun _ => selmer_cube_vol m r) (fun _ => Q)).

Definition petersson_vs_selmer_usb (m : Z) (r : nat) (Q : R) : UniversalSolverBase :=
  mk_std_usb unit
    (fun _ => cyl_finite Q 0)
    (fun _ => Q)
    (fun _ => pos_guard (selmer_cube_vol m r))
    (pos_guard_nondeg unit (fun _ => Q) (fun _ => selmer_cube_vol m r)).

Lemma selmer_cube_vol_pos : forall (m : Z) (r : nat),
  (0 < m)%Z -> 0 < selmer_cube_vol m r.
Proof.
  intros m r Hm; unfold selmer_cube_vol.
  apply lt_0_INR.
  assert (Hnz : ((Z.to_nat m) ^ r <> 0)%nat) by (apply Nat.pow_nonzero; lia).
  lia.
Qed.

Lemma selmer_cube_vol_3 : forall m : Z,
  (0 <= m)%Z -> selmer_cube_vol m 3%nat = IZR m * IZR m * IZR m.
Proof.
  intros m Hm; unfold selmer_cube_vol.
  change ((Z.to_nat m) ^ 3)%nat with (Z.to_nat m * (Z.to_nat m * (Z.to_nat m * 1)))%nat.
  rewrite !mult_INR, !INR_IZR_INZ, Z2Nat.id by exact Hm.
  cbn [INR]; ring.
Qed.

(** ========================================================================= *)
(** 1. SYMMETRIC PETERSSON SQRT VS. PARITY-ASYMMETRIC SELMER CUBES            *)
(** ========================================================================= *)

Theorem selmer_cube_parity_asymmetry :
  forall {G : Type} (m : Z) (active_gens : list G)
         (fixed_neg fixed_comp : list (G -> Z)) (p : nat) (a : Z),
    (0 < m)%Z ->
    Z.prime (Z.of_nat p) ->
    Rabs (IZR a) <= petersson_band p ->
    NoDup (map (cocycle_vec m active_gens) fixed_neg) ->
    Forall (fun c => vec_neg_mirror m (cocycle_vec m active_gens c) =
                     cocycle_vec m active_gens c) fixed_neg ->
    NoDup (map (cocycle_vec m active_gens) fixed_comp) ->
    Forall (fun c => vec_comp_mirror m (cocycle_vec m active_gens c) =
                     cocycle_vec m active_gens c) fixed_comp ->
    (* Symmetric 2-fold Petersson sqrt wall *)
    (Rabs (IZR (- a)) <= petersson_band p /\
     (a * a <= 4 * Z.of_nat p - 1)%Z /\
     / (4 * sqrt (INR p)) <= petersson_band p - Rabs (IZR a)) /\
    (* Parity-asymmetric Selmer cube mirrors *)
    ((m mod 2 = 1)%Z ->
       (length fixed_neg <= 1)%nat /\ (length fixed_comp <= 1)%nat) /\
    ((m mod 2 = 0)%Z -> (1 <= length active_gens)%nat ->
       (length fixed_neg <= 2 ^ (length active_gens))%nat /\
       length fixed_comp = 0%nat).
Proof.
  intros G m active_gens fixed_neg fixed_comp p a Hm Hp Hbd Hnd_n Hfix_n Hnd_c Hfix_c.
  assert (Hopp : Rabs (IZR (- a)) <= petersson_band p)
    by (rewrite opp_IZR, Rabs_Ropp; exact Hbd).
  assert (HbdZ : Rabs (IZR a) <= 2 * sqrt (IZR (Z.of_nat p)))
    by (unfold petersson_band in Hbd; rewrite INR_IZR_INZ in Hbd; exact Hbd).
  destruct (petersson_int_strict_margin (Z.of_nat p) a Hp HbdZ) as [Hsq [_ Hgap]].
  rewrite <- INR_IZR_INZ in Hgap.
  split; [exact (conj Hopp (conj Hsq Hgap)) |].
  split.
  - intro Hodd.
    split.
    + exact (selmer_neg_mirror_fixed_bound_odd m active_gens fixed_neg Hm Hodd Hnd_n Hfix_n).
    + exact (selmer_comp_mirror_fixed_bound_odd m active_gens fixed_comp Hm Hodd Hnd_c Hfix_c).
  - intros Heven Hgen.
    split.
    + exact (selmer_neg_mirror_fixed_bound_even m active_gens fixed_neg Hm Heven Hnd_n Hfix_n).
    + exact (selmer_comp_mirror_fixed_bound_even m active_gens fixed_comp Hm Heven Hgen Hfix_c).
Qed.

(** ========================================================================= *)
(** 2. ASYMMETRIC 3-REGIME DISCRETIZATION TRIGGER (P125a + P116i)             *)
(** ========================================================================= *)

Theorem selmer_cube_triggers_asymmetric_discretization :
  forall (m : Z) (r : nat) (Q nu lam1 C_S : R),
    (0 < m)%Z ->
    0 < Q ->
    0 < nu -> 0 < lam1 -> 0 < C_S ->
    Q < selmer_cube_vol m r ->
    let U_fwd := selmer_vs_petersson_usb m r Q in
    let U_mir := petersson_vs_selmer_usb m r Q in
    (* Forward cube / band enters RegUnstable and triggers discretization wrap *)
    usb_stability_regime U_fwd tt = RegUnstable /\
    kuttaka_rebase_is_affine (usb_P U_fwd tt) (usb_Q_den U_fwd tt) = false /\
    Rabs (kuttaka_rebase_val (usb_P U_fwd tt) (usb_Q_den U_fwd tt)) <= 1 /\
    (let rf := (nu * lam1 / C_S) * (selmer_cube_vol m r / Q) in
     let Om_f := rf * rf in
     ns_instability_omega nu lam1 C_S < Om_f /\
     0 < ns_enstrophy_rhs nu lam1 C_S Om_f /\
     (exists ens_ode : R -> R, ens_ode 0 = Om_f /\ ns_blowup_dual_pinpoint ens_ode)) /\
    (* Inverted mirror band / cube stays affine (RegStable or RegMetastable) *)
    (usb_stability_regime U_mir tt = RegStable \/
     usb_stability_regime U_mir tt = RegMetastable) /\
    kuttaka_rebase_is_affine (usb_P U_mir tt) (usb_Q_den U_mir tt) = true /\
    (let rm := (nu * lam1 / C_S) * (Q / selmer_cube_vol m r) in
     ns_enstrophy_rhs nu lam1 C_S (rm * rm) <= 0) /\
    (* Cubic saddle-node thresholds (4/9 fold, 4/27 critical forcing) *)
    ns_fold_omega nu lam1 C_S = (4 / 9) * ns_instability_omega nu lam1 C_S /\
    ns_critical_forcing nu lam1 C_S =
      (4 / 27) * (nu * lam1) * ns_instability_omega nu lam1 C_S.
Proof.
  intros m r Q nu lam1 C_S Hm HQ Hnu Hlam HCS Hgt U_fwd U_mir.
  pose proof (selmer_cube_vol_pos m r Hm) as Hvol_pos.
  (* Forward: usb_P = selmer_cube_vol m r > Q = usb_Q_den *)
  assert (HQ_fwd : usb_Q_den U_fwd tt = Q)
    by (cbn [usb_Q_den U_fwd selmer_vs_petersson_usb mk_std_usb]; exact (pos_guard_eq Q HQ)).
  assert (HP_fwd : usb_P U_fwd tt = selmer_cube_vol m r) by reflexivity.
  assert (Hreg_fwd : usb_stability_regime U_fwd tt = RegUnstable).
  { unfold usb_stability_regime; rewrite HP_fwd, HQ_fwd, (Rabs_pos_eq (selmer_cube_vol m r) ltac:(lra)).
    destruct (Rle_lt_dec (selmer_cube_vol m r) ((2 / 3) * Q)); [lra |].
    destruct (Rle_lt_dec (selmer_cube_vol m r) Q); [lra | reflexivity]. }
  pose proof (usb_three_regime_stability_dichotomy U_fwd nu lam1 C_S tt
                Hnu Hlam HCS ltac:(rewrite HQ_fwd; exact HQ)) as Hdf.
  rewrite Hreg_fwd in Hdf; cbn zeta in Hdf.
  rewrite HP_fwd, HQ_fwd, (Rabs_pos_eq (selmer_cube_vol m r) ltac:(lra)) in Hdf.
  destruct Hdf as [_ [HOm_f [Hrhs_f [Haff_f [Hblow_f Hproj_f]]]]].
  (* Mirror: usb_P = Q < selmer_cube_vol m r = usb_Q_den *)
  assert (HQ_mir : usb_Q_den U_mir tt = selmer_cube_vol m r)
    by (cbn [usb_Q_den U_mir petersson_vs_selmer_usb mk_std_usb]; exact (pos_guard_eq _ Hvol_pos)).
  assert (HP_mir : usb_P U_mir tt = Q) by reflexivity.
  pose proof (usb_three_regime_stability_dichotomy U_mir nu lam1 C_S tt
                Hnu Hlam HCS ltac:(rewrite HQ_mir; exact Hvol_pos)) as Hdm.
  assert (Hreg_mir :
    (usb_stability_regime U_mir tt = RegStable \/
     usb_stability_regime U_mir tt = RegMetastable) /\
    kuttaka_rebase_is_affine (usb_P U_mir tt) (usb_Q_den U_mir tt) = true /\
    ns_enstrophy_rhs nu lam1 C_S
      (((nu * lam1 / C_S) * (Q / selmer_cube_vol m r)) *
       ((nu * lam1 / C_S) * (Q / selmer_cube_vol m r))) <= 0).
  { unfold usb_stability_regime in Hdm |- *.
    rewrite HP_mir, HQ_mir, (Rabs_pos_eq Q ltac:(lra)) in Hdm |- *.
    destruct (Rle_lt_dec Q ((2 / 3) * selmer_cube_vol m r)) as [Hst | Hmeta].
    - destruct Hdm as [_ [_ [Hrhs_m [Haff_m _]]]].
      exact (conj (or_introl eq_refl) (conj Haff_m Hrhs_m)).
    - destruct (Rle_lt_dec Q (selmer_cube_vol m r)) as [Hle | Hbad]; [| lra].
      destruct Hdm as [_ [_ [_ [_ [Hrhs_m [Haff_m _]]]]]].
      exact (conj (or_intror eq_refl) (conj Haff_m Hrhs_m)). }
  destruct Hreg_mir as [Hrm [Haff_m Hrhs_m]].
  rewrite HP_mir, HQ_mir in Haff_m.
  rewrite HP_fwd, HQ_fwd, HP_mir, HQ_mir.
  exact (conj Hreg_fwd (conj Haff_f (conj Hproj_f
          (conj (conj HOm_f (conj Hrhs_f Hblow_f))
          (conj Hrm (conj Haff_m (conj Hrhs_m (conj eq_refl eq_refl)))))))).
Qed.

(** ========================================================================= *)
(** 3. PRIME CUBE (p^3) VS. PETERSSON SQRT (2*sqrt p) & r=1 -> r=3 CROSSING   *)
(** ========================================================================= *)

Theorem prime_cube_vs_petersson_sqrt_asymmetry :
  (forall p : nat, Z.prime (Z.of_nat p) ->
     let Q := petersson_band p in
     let m := Z.of_nat p in
     Q < (2 / 3) * selmer_cube_vol m 3%nat /\
     usb_stability_regime (selmer_vs_petersson_usb m 3%nat Q) tt = RegUnstable /\
     kuttaka_rebase_is_affine (selmer_cube_vol m 3%nat) (pos_guard Q) = false /\
     usb_stability_regime (petersson_vs_selmer_usb m 3%nat Q) tt = RegStable /\
     kuttaka_rebase_is_affine Q (pos_guard (selmer_cube_vol m 3%nat)) = true) /\
  (* At p = 2, rank r = 1 sits strictly in RegMetastable (affine yet amplifying) *)
  ((2 / 3) * petersson_band 2 < selmer_cube_vol 2%Z 1%nat /\
   selmer_cube_vol 2%Z 1%nat <= petersson_band 2 /\
   usb_stability_regime (selmer_vs_petersson_usb 2%Z 1%nat (petersson_band 2)) tt = RegMetastable /\
   kuttaka_rebase_is_affine (selmer_cube_vol 2%Z 1%nat) (pos_guard (petersson_band 2)) = true /\
   (* Whereas cube rank r = 3 crosses into RegUnstable (triggers discretization) *)
   usb_stability_regime (selmer_vs_petersson_usb 2%Z 3%nat (petersson_band 2)) tt = RegUnstable /\
   kuttaka_rebase_is_affine (selmer_cube_vol 2%Z 3%nat) (pos_guard (petersson_band 2)) = false).
Proof.
  assert (Hcube_gap : forall p : nat, (2 <= p)%nat ->
    petersson_band p < (2 / 3) * selmer_cube_vol (Z.of_nat p) 3%nat).
  { intros p Hp.
    assert (HpR : 2 <= INR p) by (replace 2 with (INR 2%nat) by reflexivity; apply le_INR; exact Hp).
    assert (Hsp : 0 < sqrt (INR p)) by (apply sqrt_lt_R0; lra).
    assert (Hsq : sqrt (INR p) * sqrt (INR p) = INR p) by (apply sqrt_sqrt; lra).
    unfold petersson_band; rewrite selmer_cube_vol_3 by lia.
    rewrite <- INR_IZR_INZ.
    assert (Hp5 : 9 < INR p * INR p * INR p * INR p * INR p).
    { assert (H2 : 4 <= INR p * INR p) by nra.
      assert (H3 : 8 <= INR p * INR p * INR p) by nra.
      assert (H4 : 16 <= INR p * INR p * INR p * INR p) by nra.
      nra. }
    assert (Hsq_lt : (2 * sqrt (INR p)) * (2 * sqrt (INR p)) <
                     ((2 / 3) * (INR p * INR p * INR p)) * ((2 / 3) * (INR p * INR p * INR p))).
    { assert (Hlhs : (2 * sqrt (INR p)) * (2 * sqrt (INR p)) = 4 * INR p) by nra.
      assert (Hrhs : ((2 / 3) * (INR p * INR p * INR p)) * ((2 / 3) * (INR p * INR p * INR p)) =
                     (4 / 9) * INR p * (INR p * INR p * INR p * INR p * INR p)) by field.
      rewrite Hlhs, Hrhs; nra. }
    assert (Hrhs_pos : 0 < (2 / 3) * (INR p * INR p * INR p)) by nra.
    nra. }
  assert (H2_sq : sqrt (INR 2%nat) * sqrt (INR 2%nat) = 2)
    by (apply sqrt_sqrt; simpl; lra).
  assert (H2_sp : 0 < sqrt (INR 2%nat)) by (apply sqrt_lt_R0; simpl; lra).
  assert (H2_vol1 : selmer_cube_vol 2%Z 1%nat = 2)
    by (unfold selmer_cube_vol; simpl; lra).
  assert (H2_band : petersson_band 2 = 2 * sqrt (INR 2%nat)) by reflexivity.
  assert (H2_meta_lo : (2 / 3) * petersson_band 2 < selmer_cube_vol 2%Z 1%nat).
  { rewrite H2_band, H2_vol1.
    assert (Hsq : ((2 / 3) * (2 * sqrt (INR 2%nat))) * ((2 / 3) * (2 * sqrt (INR 2%nat))) < 2 * 2)
      by nra.
    nra. }
  assert (H2_meta_hi : selmer_cube_vol 2%Z 1%nat <= petersson_band 2).
  { rewrite H2_band, H2_vol1.
    assert (Hsq : 2 * 2 <= (2 * sqrt (INR 2%nat)) * (2 * sqrt (INR 2%nat))) by nra.
    nra. }
  split.
  - intros p Hp Q m.
    pose proof (Z.prime_ge_2 (Z.of_nat p) Hp) as Hp2Z.
    assert (Hp2 : (2 <= p)%nat) by lia.
    assert (Hgap : Q < (2 / 3) * selmer_cube_vol m 3%nat) by exact (Hcube_gap p Hp2).
    assert (HQ_pos : 0 < Q) by (unfold Q, petersson_band; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0, lt_0_INR; lia]).
    assert (Hvol_pos : 0 < selmer_cube_vol m 3%nat) by (apply selmer_cube_vol_pos; lia).
    assert (Hfwd_reg : usb_stability_regime (selmer_vs_petersson_usb m 3%nat Q) tt = RegUnstable).
    { unfold usb_stability_regime; cbn [usb_P usb_Q_den selmer_vs_petersson_usb mk_std_usb].
      rewrite (pos_guard_eq Q HQ_pos), (Rabs_pos_eq (selmer_cube_vol m 3%nat) ltac:(lra)).
      destruct (Rle_lt_dec (selmer_cube_vol m 3%nat) ((2 / 3) * Q)); [lra |].
      destruct (Rle_lt_dec (selmer_cube_vol m 3%nat) Q); [lra | reflexivity]. }
    assert (Hfwd_aff : kuttaka_rebase_is_affine (selmer_cube_vol m 3%nat) (pos_guard Q) = false).
    { unfold kuttaka_rebase_is_affine; rewrite (pos_guard_eq Q HQ_pos).
      rewrite (Rabs_pos_eq (selmer_cube_vol m 3%nat) ltac:(lra)), (Rabs_pos_eq Q ltac:(lra)).
      destruct (Rle_lt_dec (selmer_cube_vol m 3%nat) Q); [lra | reflexivity]. }
    assert (Hmir_reg : usb_stability_regime (petersson_vs_selmer_usb m 3%nat Q) tt = RegStable).
    { unfold usb_stability_regime; cbn [usb_P usb_Q_den petersson_vs_selmer_usb mk_std_usb].
      rewrite (pos_guard_eq _ Hvol_pos), (Rabs_pos_eq Q ltac:(lra)).
      destruct (Rle_lt_dec Q ((2 / 3) * selmer_cube_vol m 3%nat)); [reflexivity | lra]. }
    assert (Hmir_aff : kuttaka_rebase_is_affine Q (pos_guard (selmer_cube_vol m 3%nat)) = true).
    { unfold kuttaka_rebase_is_affine; rewrite (pos_guard_eq _ Hvol_pos).
      rewrite (Rabs_pos_eq Q ltac:(lra)), (Rabs_pos_eq (selmer_cube_vol m 3%nat) ltac:(lra)).
      destruct (Rle_lt_dec Q (selmer_cube_vol m 3%nat)); [reflexivity | lra]. }
    exact (conj Hgap (conj Hfwd_reg (conj Hfwd_aff (conj Hmir_reg Hmir_aff)))).
  - assert (H2Q_pos : 0 < petersson_band 2) by (rewrite H2_band; lra).
    assert (H2_reg1 : usb_stability_regime (selmer_vs_petersson_usb 2%Z 1%nat (petersson_band 2)) tt = RegMetastable).
    { unfold usb_stability_regime; cbn [usb_P usb_Q_den selmer_vs_petersson_usb mk_std_usb].
      rewrite (pos_guard_eq _ H2Q_pos), (Rabs_pos_eq (selmer_cube_vol 2%Z 1%nat) ltac:(lra)).
      destruct (Rle_lt_dec (selmer_cube_vol 2%Z 1%nat) ((2 / 3) * petersson_band 2)); [lra |].
      destruct (Rle_lt_dec (selmer_cube_vol 2%Z 1%nat) (petersson_band 2)); [reflexivity | lra]. }
    assert (H2_aff1 : kuttaka_rebase_is_affine (selmer_cube_vol 2%Z 1%nat) (pos_guard (petersson_band 2)) = true).
    { unfold kuttaka_rebase_is_affine; rewrite (pos_guard_eq _ H2Q_pos).
      rewrite (Rabs_pos_eq (selmer_cube_vol 2%Z 1%nat) ltac:(lra)), (Rabs_pos_eq (petersson_band 2) ltac:(lra)).
      destruct (Rle_lt_dec (selmer_cube_vol 2%Z 1%nat) (petersson_band 2)); [reflexivity | lra]. }
    assert (H2_gap3 : petersson_band 2 < (2 / 3) * selmer_cube_vol 2%Z 3%nat)
      by exact (Hcube_gap 2%nat ltac:(lia)).
    assert (H2_reg3 : usb_stability_regime (selmer_vs_petersson_usb 2%Z 3%nat (petersson_band 2)) tt = RegUnstable).
    { unfold usb_stability_regime; cbn [usb_P usb_Q_den selmer_vs_petersson_usb mk_std_usb].
      rewrite (pos_guard_eq _ H2Q_pos), (Rabs_pos_eq (selmer_cube_vol 2%Z 3%nat) ltac:(lra)).
      destruct (Rle_lt_dec (selmer_cube_vol 2%Z 3%nat) ((2 / 3) * petersson_band 2)); [lra |].
      destruct (Rle_lt_dec (selmer_cube_vol 2%Z 3%nat) (petersson_band 2)); [lra | reflexivity]. }
    assert (H2_aff3 : kuttaka_rebase_is_affine (selmer_cube_vol 2%Z 3%nat) (pos_guard (petersson_band 2)) = false).
    { unfold kuttaka_rebase_is_affine; rewrite (pos_guard_eq _ H2Q_pos).
      rewrite (Rabs_pos_eq (selmer_cube_vol 2%Z 3%nat) ltac:(lra)), (Rabs_pos_eq (petersson_band 2) ltac:(lra)).
      destruct (Rle_lt_dec (selmer_cube_vol 2%Z 3%nat) (petersson_band 2)); [lra | reflexivity]. }
    exact (conj H2_meta_lo (conj H2_meta_hi (conj H2_reg1 (conj H2_aff1 (conj H2_reg3 H2_aff3))))).
Qed.

(** ========================================================================= *)
(** 4. CONTRAST WITH P125d6 LOGARITHMIC SELMER BUDGET                         *)
(** ========================================================================= *)

Theorem selmer_cube_asymmetry_vs_budget_wall :
  forall (lnB : R) (p X : nat) (eps C0 err_lo err_hi : R),
    lnB <> 0 ->
    Z.prime (Z.of_nat p) ->
    err_lo + err_hi <= ln (selmer_cube_vol (Z.of_nat p) 3%nat) ->
    3 * ln (INR p) <= C0 * exp (eps * bvcyl_inv_rho (pp_cyl lnB X)) ->
    (* Direct cube vs. sqrt always triggers discretization *)
    kuttaka_rebase_is_affine (selmer_cube_vol (Z.of_nat p) 3%nat)
                             (pos_guard (petersson_band p)) = false /\
    kuttaka_rebase_is_affine (petersson_band p)
                             (pos_guard (selmer_cube_vol (Z.of_nat p) 3%nat)) = true /\
    (* Log-scale cube volume fits the P125d6 wedge error budget *)
    err_lo + err_hi <= C0 * exp (eps * bvcyl_inv_rho (pp_cyl lnB X)).
Proof.
  intros lnB p X eps C0 err_lo err_hi HlnB Hp Herr Hbud.
  pose proof (Z.prime_ge_2 (Z.of_nat p) Hp) as Hp2Z.
  assert (HpR : 0 < INR p) by (apply lt_0_INR; lia).
  destruct (proj1 prime_cube_vs_petersson_sqrt_asymmetry p Hp)
    as [_ [_ [Haff_f [_ Haff_m]]]].
  assert (Hln3 : ln (selmer_cube_vol (Z.of_nat p) 3%nat) = 3 * ln (INR p)).
  { rewrite selmer_cube_vol_3 by lia.
    rewrite <- INR_IZR_INZ, ln_mult, ln_mult by nra; ring. }
  split; [exact Haff_f | split; [exact Haff_m | lra]].
Qed.

(** ========================================================================= *)
(** 5. VIRTUAL MIRROR ALIGNMENT: INTEGER SELMER CUBE NEVER HITS 2 * sqrt p    *)
(** ========================================================================= *)

Theorem selmer_cube_petersson_virtual_mirror_alignment :
  forall (p : nat) (m : Z) (r : nat),
    Z.prime (Z.of_nat p) ->
    (0 < m)%Z ->
    let V := selmer_cube_vol m r in
    let Q := petersson_band p in
    let VZ := Z.of_nat ((Z.to_nat m) ^ r) in
    (* Exact alignment V = Q is virtual (empty on integers) *)
    V <> Q /\
    (1 <= Z.abs (VZ * VZ - 4 * Z.of_nat p))%Z /\
    (* Strictly asymmetric affine XOR: exactly one mirror side triggers discretization *)
    ((V < Q /\
      (VZ * VZ <= 4 * Z.of_nat p - 1)%Z /\
      kuttaka_rebase_is_affine V (pos_guard Q) = true /\
      kuttaka_rebase_is_affine Q (pos_guard V) = false /\
      usb_stability_regime (petersson_vs_selmer_usb m r Q) tt = RegUnstable) \/
     (Q < V /\
      (4 * Z.of_nat p + 1 <= VZ * VZ)%Z /\
      kuttaka_rebase_is_affine V (pos_guard Q) = false /\
      kuttaka_rebase_is_affine Q (pos_guard V) = true /\
      usb_stability_regime (selmer_vs_petersson_usb m r Q) tt = RegUnstable)).
Proof.
  intros p m r Hp Hm V Q VZ.
  pose proof (Z.prime_ge_2 (Z.of_nat p) Hp) as Hp2Z.
  assert (HpR : 0 < INR p) by (apply lt_0_INR; lia).
  assert (Hsp : 0 < sqrt (INR p)) by (apply sqrt_lt_R0; exact HpR).
  assert (Hsqp : sqrt (INR p) * sqrt (INR p) = INR p) by (apply sqrt_sqrt; lra).
  assert (HV_pos : 0 < V) by (unfold V; exact (selmer_cube_vol_pos m r Hm)).
  assert (HQ_pos : 0 < Q) by (unfold Q, petersson_band; lra).
  assert (HV_eq : V = IZR VZ) by (unfold V, selmer_cube_vol, VZ; apply INR_IZR_INZ).
  assert (HQ_sq : Q * Q = IZR (4 * Z.of_nat p)).
  { unfold Q, petersson_band; rewrite mult_IZR, <- INR_IZR_INZ; cbn [IZR]; nra. }
  destruct (prime_not_square_Z (Z.of_nat p) VZ 2%Z Hp ltac:(lia)) as [HneqZ HgapZ].
  replace (Z.of_nat p * (2 * 2))%Z with (4 * Z.of_nat p)%Z in HneqZ, HgapZ by ring.
  assert (HneqR : V <> Q).
  { intro Heq; apply HneqZ, eq_IZR.
    rewrite mult_IZR, <- HV_eq, Heq, HQ_sq; reflexivity. }
  split; [exact HneqR | split; [exact HgapZ |]].
  destruct (Rtotal_order V Q) as [Hlt | [Heq | Hgt]]; [| contradiction |].
  - left.
    assert (Hsq_lt : IZR (VZ * VZ) < IZR (4 * Z.of_nat p))
      by (rewrite mult_IZR, <- HV_eq, <- HQ_sq; nra).
    apply lt_IZR in Hsq_lt.
    assert (Haff_f : kuttaka_rebase_is_affine V (pos_guard Q) = true).
    { unfold kuttaka_rebase_is_affine; rewrite (pos_guard_eq Q HQ_pos).
      rewrite (Rabs_pos_eq V ltac:(lra)), (Rabs_pos_eq Q ltac:(lra)).
      destruct (Rle_lt_dec V Q); [reflexivity | lra]. }
    assert (Haff_m : kuttaka_rebase_is_affine Q (pos_guard V) = false).
    { unfold kuttaka_rebase_is_affine; rewrite (pos_guard_eq V HV_pos).
      rewrite (Rabs_pos_eq Q ltac:(lra)), (Rabs_pos_eq V ltac:(lra)).
      destruct (Rle_lt_dec Q V); [lra | reflexivity]. }
    assert (Hreg_m : usb_stability_regime (petersson_vs_selmer_usb m r Q) tt = RegUnstable).
    { unfold usb_stability_regime; cbn [usb_P usb_Q_den petersson_vs_selmer_usb mk_std_usb].
      fold V; rewrite (pos_guard_eq V HV_pos), (Rabs_pos_eq Q ltac:(lra)).
      destruct (Rle_lt_dec Q ((2 / 3) * V)); [lra |].
      destruct (Rle_lt_dec Q V); [lra | reflexivity]. }
    assert (Hsq_m1 : (VZ * VZ <= 4 * Z.of_nat p - 1)%Z)
      by exact (proj1 (Z.lt_le_pred _ _) Hsq_lt).
    exact (conj Hlt (conj Hsq_m1 (conj Haff_f (conj Haff_m Hreg_m)))).
  - right.
    assert (Hsq_gt : IZR (4 * Z.of_nat p) < IZR (VZ * VZ))
      by (rewrite (mult_IZR VZ VZ), <- HV_eq, <- HQ_sq; nra).
    apply lt_IZR in Hsq_gt.
    assert (Haff_f : kuttaka_rebase_is_affine V (pos_guard Q) = false).
    { unfold kuttaka_rebase_is_affine; rewrite (pos_guard_eq Q HQ_pos).
      rewrite (Rabs_pos_eq V ltac:(lra)), (Rabs_pos_eq Q ltac:(lra)).
      destruct (Rle_lt_dec V Q); [lra | reflexivity]. }
    assert (Haff_m : kuttaka_rebase_is_affine Q (pos_guard V) = true).
    { unfold kuttaka_rebase_is_affine; rewrite (pos_guard_eq V HV_pos).
      rewrite (Rabs_pos_eq Q ltac:(lra)), (Rabs_pos_eq V ltac:(lra)).
      destruct (Rle_lt_dec Q V); [reflexivity | lra]. }
    assert (Hreg_f : usb_stability_regime (selmer_vs_petersson_usb m r Q) tt = RegUnstable).
    { unfold usb_stability_regime; cbn [usb_P usb_Q_den selmer_vs_petersson_usb mk_std_usb].
      fold V; rewrite (pos_guard_eq Q HQ_pos), (Rabs_pos_eq V ltac:(lra)).
      destruct (Rle_lt_dec V ((2 / 3) * Q)); [lra |].
      destruct (Rle_lt_dec V Q); [lra | reflexivity]. }
    assert (Hsq_p1 : (4 * Z.of_nat p + 1 <= VZ * VZ)%Z)
      by (apply (proj2 (Z.le_succ_l (4 * Z.of_nat p) (VZ * VZ))); exact Hsq_gt).
    exact (conj Hgt (conj Hsq_p1 (conj Haff_f (conj Haff_m Hreg_f)))).
Qed.

(** ========================================================================= *)
(** 6. UNIVERSAL SOLVER (P120) XOR DISCHARGE OF THE VIRTUAL MIRROR SPLIT      *)
(** ========================================================================= *)

Theorem selmer_petersson_usb_xor_discharge :
  forall (p : nat) (m : Z) (r : nat),
    Z.prime (Z.of_nat p) ->
    (0 < m)%Z ->
    let V := selmer_cube_vol m r in
    let Q := petersson_band p in
    let VZ := Z.of_nat ((Z.to_nat m) ^ r) in
    let U_fwd := selmer_vs_petersson_usb m r Q in
    let U_mir := petersson_vs_selmer_usb m r Q in
    (* Dual discharge is strictly impossible (V = Q is virtual) *)
    ~ (DomainAffineWitness U_fwd (fun _ => True) /\
       DomainAffineWitness U_mir (fun _ => True)) /\
    (* Exact XOR discharge with strict integer square gap extraction *)
    ((DomainAffineWitness U_fwd (fun _ => True) /\
      ~ DomainAffineWitness U_mir (fun _ => True) /\
      V < Q /\
      (VZ * VZ <= 4 * Z.of_nat p - 1)%Z) \/
     (DomainAffineWitness U_mir (fun _ => True) /\
      ~ DomainAffineWitness U_fwd (fun _ => True) /\
      Q < V /\
      (4 * Z.of_nat p + 1 <= VZ * VZ)%Z)).
Proof.
  intros p m r Hp Hm V Q VZ U_fwd U_mir.
  pose proof (Z.prime_ge_2 (Z.of_nat p) Hp) as Hp2Z.
  assert (HV_pos : 0 < V) by (unfold V; exact (selmer_cube_vol_pos m r Hm)).
  assert (HQ_pos : 0 < Q)
    by (unfold Q, petersson_band; apply Rmult_lt_0_compat; [lra | apply sqrt_lt_R0, lt_0_INR; lia]).
  destruct (selmer_cube_petersson_virtual_mirror_alignment p m r Hp Hm) as [_ [_ Hxor]].
  fold V Q VZ in Hxor.
  assert (Hno_dual :
    ~ (DomainAffineWitness U_fwd (fun _ => True) /\
       DomainAffineWitness U_mir (fun _ => True))).
  { intros [Wf Wm].
    pose proof (daw_affine U_fwd (fun _ => True) Wf tt I) as Hf.
    pose proof (daw_affine U_mir (fun _ => True) Wm tt I) as Hm_aff.
    cbn [usb_P usb_Q_den U_fwd U_mir selmer_vs_petersson_usb petersson_vs_selmer_usb mk_std_usb]
      in Hf, Hm_aff.
    fold V Q in Hf, Hm_aff.
    destruct Hxor as [[_ [_ [_ [Hfm _]]]] | [_ [_ [Hff _]]]]; congruence. }
  split; [exact Hno_dual |].
  destruct Hxor as [[Hlt [Hsq [Haf [Ham _]]]] | [Hgt [Hsq [Haf [Ham _]]]]].
  - left.
    assert (Wf : DomainAffineWitness U_fwd (fun _ => True)).
    { apply daw_of_le; intros [] _.
      cbn [usb_P usb_Q_den U_fwd selmer_vs_petersson_usb mk_std_usb]; fold V Q.
      rewrite (pos_guard_eq Q HQ_pos); lra. }
    assert (Hnm : ~ DomainAffineWitness U_mir (fun _ => True))
      by (intro Wm; exact (Hno_dual (conj Wf Wm))).
    exact (conj Wf (conj Hnm (conj Hlt Hsq))).
  - right.
    assert (Wm : DomainAffineWitness U_mir (fun _ => True)).
    { apply daw_of_le; intros [] _.
      cbn [usb_P usb_Q_den U_mir petersson_vs_selmer_usb mk_std_usb]; fold V Q.
      rewrite (pos_guard_eq V HV_pos); lra. }
    assert (Hnf : ~ DomainAffineWitness U_fwd (fun _ => True))
      by (intro Wf; exact (Hno_dual (conj Wf Wm))).
    exact (conj Wm (conj Hnf (conj Hgt Hsq))).
Qed.
