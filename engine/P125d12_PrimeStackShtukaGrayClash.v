(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d12_PrimeStackShtukaGrayClash.v — Base-Free Prime-Stack Shtuka-Entropy
 *   Polyhedron Coupled to the Prime-Stack Gray Spiral & Clash Engine.
 *
 *  Zero-duplication, base-independent global coupling of:
 *    - Base Prime-Stack Shtuka Entropy ([P02c4_PrimeShtukaEntropy] via [P02c_PrimeStack])
 *    - Half-Space Polyhedra & Fejér/Relaxation Dynamics ([P03e], [P03e1])
 *    - Unified Rigid-Collision Clash Structure ([P03g_RigidCollisionStructure])
 *    - Prime-Stack Gray-Spiral CF Cancellation ([P125d9_GraySpiralPrimeCF])
 *    - Mod-4 Gray-LSB Cesàro Race & Strip Mirror ([P125d10_PrimeStackErh])
 *
 *  No shared base ([lnB]) is assumed anywhere in the global statements:
 *    - Every prime [p] may carry its own independent base [lnB_p p <> 0].
 *    - Every scale [X] may carry its own independent base [lnB_X X <> 0].
 *    - Polar/cylinder realizations agree with the base-free global objects.
 *
 *  Scope (explicit and mathematically honest):
 *    1. Unconditional ([psgc_shtuka_polyhedron_rigid_collision],
 *       [psgc_shtuka_gray_lsb_force_polyhedron]): embeds the base-free
 *       prime-stack Shtuka-entropy cost bound and its mod-4 Gray-LSB parity
 *       split directly into feasible 4D [P03e] polyhedra via
 *       [P03g.RigidCollisionStructure], with Fejér/relaxation convergence,
 *       Gaussian seesaw energy, and arbitrary per-prime base realizations.
 *    2. Unconditional ([psgc_polyhedron_coupled_to_gray_spiral],
 *       [psgc_shtuka_budget_clash_contradiction],
 *       [psgc_force_polyhedron_infeasible_clash],
 *       [psgc_asymptotic_clash_contradiction]): couples both base-free Shtuka
 *       polyhedra to [pgray_chi4_cesaro_cyl], [gray_spiral_petersson_cf_and_cyl],
 *       [pcx_strip_mirror_cayley_and_idele], and [shtuka_line_frob_compat] with
 *       independent per-prime [lnB_p] and polar [lnB_r] realizations; proves
 *       finite-window, infeasible-polyhedron, and asymptotic clash contradictions.
 *    3. Honest multi-prime frontier ([PrimeStackShtukaGrayClash],
 *       [psgc_multi_prime_clash_per_scale_base_invariance],
 *       [psgc_multi_prime_clash_iff_wedge],
 *       [psgc_multi_prime_clash_unconditional_at_beta_1],
 *       [psgc_clash_erh_closure_and_anti_cheat]): base-free multi-prime clash
 *       contract, arbitrary per-scale [lnB_X] invariance, unconditional
 *       [beta = 1] inhabitation, exact [<->] equivalence to [pp_wedge_hyp] /
 *       [Hdec_beta_prop] / [pp_gray_discrepancy_bound] for [beta < 1],
 *       conditional ERH/RH and [pcx] strip exclusion at [beta = 1/2], and
 *       anti-cheat [~ riemann_hypothesis] converse. Crossing [beta = 1 -> beta < 1]
 *       remains open.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N07_ComplexLine
                        N13b_RamanujanCFLine
                        N15_VonMangoldtLine
                        N23_IdeleNormLine N26_ComplexPrimitiveLine
                        N31_ShtukaLine N31a_ShtukaEntropyLine
                        P00C_Integers P00J_PolarMirrorCylinder
                        P00W_HeterodyneSeesaw P00Z_ShtukaCylinder
                        P01_BaseVariantCylinder P02c_PrimeStack
                        P03a_SiegelBoundCylinder P03b_PeterssonBoundCylinder
                        P03e_HalfSpacePolyhedron P03e1_PolyhedronFejerRelax
                        P03g_RigidCollisionStructure
                        P85f1_ComplexSeriesCore P85n1_PrimeAbelCancel
                        P87k_DirichletCylinderL
                        P87an1_ComplexPrimitiveCylCore
                        P87ap4c_BetaAbelCont P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta P108c_GrhGapContract
                        P108n_HilbertPolyaCircleClosure
                        P125d5_HilbertPolyaInStrip
                        P125d6_PeterssonSqrtWedge
                        P125d8_PeterssonUpperCylSupply
                        P125d9_GraySpiralPrimeCF
                        P125d10_PrimeStackErh.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. BASE-FREE PRIME-STACK SHTUKA-ENTROPY & GRAY-LSB FORCE POLYHEDRA        *)
(** ========================================================================= *)

Lemma psgc_rfs_loss_aux_nonneg :
  forall (Sys : RatFilteredSystem) (p : Z) (j : nat) (ws : list R),
    Z.prime p ->
    (j + length ws <= length (rfs_cutoffs Sys))%nat ->
    Forall (fun w => 0 < w) ws ->
    0 <= rfs_loss_aux Sys p j ws.
Proof.
  intros Sys p j ws Hp.
  revert j.
  induction ws as [| w tl IH]; intros j Hlen Hpos; simpl; [lra |].
  inversion Hpos as [| ? ? Hw Htl]; subst.
  cbn [length] in Hlen.
  destruct (rfs_stage_loss_bounds Sys p j ltac:(lia) Hp) as [[Hst_lo _] _].
  pose proof (IH (S j) ltac:(lia) Htl) as Hrest.
  nra.
Qed.

Lemma psgc_rfs_local_loss_nonneg :
  forall (S : RatFilteredSystem) (p : Z),
    Z.prime p ->
    0 <= rfs_local_loss S p.
Proof.
  intros S p Hp.
  unfold rfs_local_loss.
  apply psgc_rfs_loss_aux_nonneg.
  - exact Hp.
  - rewrite (rfs_wt_len S); lia.
  - exact (rfs_wt_pos S).
Qed.

Lemma psgc_weighted_loss_nonneg :
  forall (S : RatFilteredSystem) (ps : list nat),
    Forall (fun p => Z.prime (Z.of_nat p)) ps ->
    0 <= shtuka_weighted_loss_sum S ps.
Proof.
  intros S ps Hpr.
  unfold shtuka_weighted_loss_sum.
  apply rlist_sum_nonneg.
  rewrite Forall_map.
  eapply Forall_impl; [| exact Hpr].
  intros p Hp.
  apply Rmult_le_pos.
  - exact (psgc_rfs_local_loss_nonneg S (Z.of_nat p) Hp).
  - pose proof (Z.prime_ge_2 _ Hp) as Hp2.
    left; rewrite <- ln_1; apply ln_increasing; [lra | exact (lt_INR 1 p ltac:(lia))].
Qed.

Theorem psgc_shtuka_polyhedron_rigid_collision :
  forall (S : RatFilteredSystem) (bs : list R) (M : nat) (m diag : R),
    0 < m ->
    0 < diag ->
    length bs = length (rfs_cutoffs S) ->
    Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
    let L := shtuka_weighted_loss_sum S (primes_up_to M) in
    let C := shtuka_matrix_entropy_cost bs (rfs_weights S) in
    let B := m * C + diag in
    0 <= L /\
    L <= C /\
    (exists RC : RigidCollisionStructure unit unit,
       rc_adm RC tt tt /\
       rc_rigid_lower RC tt tt = - m * C /\
       rc_coupled_upper RC tt tt = - m * L) /\
    (exists x_star : list R,
       length x_star = 4%nat /\
       in_polyhedron (grh_polyhedron_4 B m diag L) x_star /\
       (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 4%nat ->
          Forall (fun hs => forall k : nat,
            hs_defect hs (poly_relax_iter c x_star pt0 k) <=
            pow (1 - c) k * hs_defect hs pt0) (grh_polyhedron_4 B m diag L) /\
          (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0) (nth i x_star 0))) /\
       (forall hs x, In hs (grh_polyhedron_4 B m diag L) ->
          length (hs_normal hs) = 4%nat -> length x = 4%nat ->
          0 < rdot (hs_normal hs) (hs_normal hs) ->
          in_halfspace hs (proj_halfspace hs x) /\
          rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
            rvec_norm2 (rvec_sub x x_star) -
            (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs))) /\
    (forall lnB_p : nat -> R,
       (forall p : nat, In p (primes_up_to M) -> lnB_p p <> 0) ->
       L = rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) *
                                    bvcyl_inv_rho (pp_cyl (lnB_p p) p))
                          (primes_up_to M))).
Proof.
  intros S bs M m diag Hm Hdiag Hlen Hdom L C B.
  destruct (pstack_shtuka_entropy_bound S bs M Hlen Hdom) as [Hbound _].
  assert (Hpr : Forall (fun p => Z.prime (Z.of_nat p)) (primes_up_to M))
    by (rewrite Forall_forall; exact (pstack_primes_up_to_Zprime M)).
  assert (HL_nn : 0 <= L) by exact (psgc_weighted_loss_nonneg S (primes_up_to M) Hpr).
  set (RC := mk_rigid_collision unit unit
               (fun _ _ => - m * L)
               (fun _ _ => - m * C)
               (fun _ _ => - m * L)
               (fun _ _ => True)
               (fun _ _ _ => ltac:(fold L C in Hbound; nra))
               (fun _ _ _ => ltac:(lra))).
  pose proof (rigid_collision_to_grh_polyhedron RC tt tt 0 m L (m * C) 0 diag B
                I Hm Hdiag ltac:(cbn [rc_rigid_lower RC]; lra)
                ltac:(cbn [rc_coupled_upper RC]; lra) ltac:(unfold B; lra)) as Hpoly.
  split; [exact HL_nn |].
  split; [exact Hbound |].
  split; [exists RC; repeat split |].
  split; [exact Hpoly |].
  intros lnB_p HlnB_p.
  exact (pstack_weighted_loss_eq_per_prime_inv_rho lnB_p S (primes_up_to M) HlnB_p).
Qed.

Theorem psgc_shtuka_gray_lsb_force_polyhedron :
  forall (S : RatFilteredSystem) (bs : list R) (M : nat) (m diag off_diag : R),
    0 < m ->
    0 < diag ->
    Rabs off_diag <= diag / 2 ->
    length bs = length (rfs_cutoffs S) ->
    Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
    let bit0 := fun p : nat => Z.testbit (pgray_val p) 0%Z in
    let ps1  := filter bit0 (primes_up_to M) in
    let ps3  := filter (fun p : nat => negb (bit0 p)) (primes_up_to M) in
    let L1   := shtuka_weighted_loss_sum S ps1 in
    let L3   := shtuka_weighted_loss_sum S ps3 in
    let C    := shtuka_matrix_entropy_cost bs (rfs_weights S) in
    let B    := m * C + diag in
    0 <= L1 /\
    0 <= L3 /\
    L1 + L3 = shtuka_weighted_loss_sum S (primes_up_to M) /\
    Rabs (L1 - L3) <= C /\
    (exists x_star : list R,
       length x_star = 4%nat /\
       in_polyhedron (grh_force_polyhedron_2sided B m diag (L1 - L3)) x_star /\
       (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 4%nat ->
          Forall (fun hs => forall k : nat,
            hs_defect hs (poly_relax_iter c x_star pt0 k) <=
            pow (1 - c) k * hs_defect hs pt0)
            (grh_force_polyhedron_2sided B m diag (L1 - L3)) /\
          (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0) (nth i x_star 0))) /\
       (let f_s := fun _ : R => sqrt diag in
        inner_sum [0] (het_lift [0] (gauss_het_kernel 1) f_s)
                      (het_lift [0] (gauss_het_kernel 1) f_s) = diag /\
        (exists h_main V_norm e_lo e_hi,
           x_star = [h_main; V_norm; e_lo; e_hi] /\
           SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                          h_main V_norm 0 1 e_lo /\
           PeterssonUpperCyl h_main V_norm 0 1 m (Rabs (L1 - L3)) e_hi diag off_diag) /\
        Rabs (L1 - L3) <= (B - diag) / m)) /\
    (forall (lnB_p1 lnB_p3 : nat -> R),
       (forall p : nat, In p ps1 -> lnB_p1 p <> 0) ->
       (forall p : nat, In p ps3 -> lnB_p3 p <> 0) ->
       shtuka_weighted_loss_sum S (primes_up_to M) =
         rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) *
                                  bvcyl_inv_rho (pp_cyl (lnB_p1 p) p)) ps1) +
         rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) *
                                  bvcyl_inv_rho (pp_cyl (lnB_p3 p) p)) ps3)).
Proof.
  intros S bs M m diag off_diag Hm Hdiag Hoff Hlen Hdom bit0 ps1 ps3 L1 L3 C B.
  destruct (pstack_shtuka_loss_gray_lsb_partition S bs M Hlen Hdom)
    as [Hsplit [H1_le [H3_le Hper]]].
  assert (Hpr1 : Forall (fun p => Z.prime (Z.of_nat p)) ps1).
  { rewrite Forall_forall; intros p Hin.
    apply filter_In in Hin as [Hin _]; exact (pstack_primes_up_to_Zprime M p Hin). }
  assert (Hpr3 : Forall (fun p => Z.prime (Z.of_nat p)) ps3).
  { rewrite Forall_forall; intros p Hin.
    apply filter_In in Hin as [Hin _]; exact (pstack_primes_up_to_Zprime M p Hin). }
  assert (HL1_nn : 0 <= L1) by exact (psgc_weighted_loss_nonneg S ps1 Hpr1).
  assert (HL3_nn : 0 <= L3) by exact (psgc_weighted_loss_nonneg S ps3 Hpr3).
  assert (Habs : Rabs (L1 - L3) <= C).
  { unfold Rabs; destruct (Rcase_abs (L1 - L3));
      change (shtuka_weighted_loss_sum S (filter (fun p : nat => Z.testbit (pgray_val p) 0%Z) (primes_up_to M))) with L1 in H1_le;
      change (shtuka_weighted_loss_sum S (filter (fun p : nat => negb (Z.testbit (pgray_val p) 0%Z)) (primes_up_to M))) with L3 in H3_le;
      change (shtuka_matrix_entropy_cost bs (rfs_weights S)) with C in H1_le, H3_le;
      lra. }
  set (RC := mk_rigid_collision unit unit
               (fun _ _ => - m * Rabs (L1 - L3))
               (fun _ _ => - m * C)
               (fun _ _ => - m * Rabs (L1 - L3))
               (fun _ _ => True)
               (fun _ _ _ => ltac:(nra))
               (fun _ _ _ => ltac:(lra))).
  pose proof (rigid_collision_to_grh_force_polyhedron_2sided
                RC tt tt 0 m (L1 - L3) (m * C) 0 diag off_diag B
                I Hm Hdiag Hoff ltac:(cbn [rc_rigid_lower RC]; lra)
                ltac:(cbn [rc_coupled_upper RC]; lra) ltac:(unfold B; lra)) as Hpoly.
  split; [exact HL1_nn |].
  split; [exact HL3_nn |].
  split; [symmetry; exact Hsplit |].
  split; [exact Habs |].
  split; [exact Hpoly |].
  exact Hper.
Qed.

(** ========================================================================= *)
(** 2. DECOUPLED POLYHEDRON <-> GRAY-SPIRAL COUPLING & CLASH CONTRADICTIONS   *)
(** ========================================================================= *)

Theorem psgc_polyhedron_coupled_to_gray_spiral :
  forall (S : RatFilteredSystem) (bs : list R) (M k j1 j2 m_idx n_idx : nat)
         (Wr Wt : Z) (lnB_p : nat -> R) (lnB_r theta m diag off_diag t : R),
    0 < m ->
    0 < diag ->
    Rabs off_diag <= diag / 2 ->
    (1 <= M)%nat ->
    (k < length (primes_up_to M))%nat ->
    (m_idx < n_idx <= length (primes_up_to M))%nat ->
    (3 <= Wr)%Z ->
    (2 <= Wt)%Z ->
    (0 <= Z.of_nat k < Hr Wr - 2)%Z ->
    (j1 < length (rfs_cutoffs S))%nat ->
    (j2 < length (rfs_cutoffs S))%nat ->
    (nth j1 (rfs_cutoffs S) 0%nat <= nth j2 (rfs_cutoffs S) 0%nat)%nat ->
    length bs = length (rfs_cutoffs S) ->
    Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
    (forall q : nat, In q (primes_up_to M) -> lnB_p q <> 0) ->
    lnB_r <> 0 ->
    let ps    := primes_up_to M in
    let bit0  := fun q : nat => Z.testbit (pgray_val q) 0%Z in
    let ps1   := filter bit0 ps in
    let ps3   := filter (fun q : nat => negb (bit0 q)) ps in
    let L_tot := shtuka_weighted_loss_sum S ps in
    let L1    := shtuka_weighted_loss_sum S ps1 in
    let L3    := shtuka_weighted_loss_sum S ps3 in
    let C     := shtuka_matrix_entropy_cost bs (rfs_weights S) in
    let v     := fun j : nat => gray_spiral_sign (j - 1) * pet_floor_term ps j in
    let S_cf  := fun r : nat => gcf_p (euler_cf_a v) (euler_cf_b v) r /
                                gcf_q (euler_cf_a v) (euler_cf_b v) r in
    let p_m   := nth m_idx ps 2%nat in
    let p     := prime_at M k in
    (* 1. Base-free Shtuka-entropy polyhedron & Gray-LSB force polyhedron + per-prime bases *)
    ((exists x_s x_r : list R,
        length x_s = 4%nat /\
        in_polyhedron (grh_polyhedron_4 (m * C + diag) m diag L_tot) x_s /\
        length x_r = 4%nat /\
        in_polyhedron (grh_force_polyhedron_2sided (m * C + diag) m diag (L1 - L3)) x_r) /\
     L_tot = rlist_sum (map (fun q => rfs_local_loss S (Z.of_nat q) *
                                      bvcyl_inv_rho (pp_cyl (lnB_p q) q)) ps)) /\
    (* 2. Base-free mod-4 Gray-LSB Cesàro race coupled into a 4D force polyhedron *)
    (pgray_chi4_cesaro_cyl M =
       pp_res_cesaro_cyl 4%nat 1%nat M - pp_res_cesaro_cyl 4%nat 3%nat M /\
     Rabs (pgray_chi4_cesaro_cyl M) <= ln (INR M) + 1 + 2 * ln 2 /\
     exists x_c : list R,
       length x_c = 4%nat /\
       in_polyhedron
         (grh_force_polyhedron_2sided (ln (INR M) + 1 + 2 * ln 2 + diag) 1 diag
            (pgray_chi4_cesaro_cyl M))
         x_c) /\
    (* 3. Base-free alternating Gray-spiral CF cancellation coupled into a 4D force polyhedron *)
    (Rabs (S_cf n_idx - S_cf m_idx) <= / (4 * sqrt (INR p_m)) /\
     exists x_cf : list R,
       length x_cf = 4%nat /\
       in_polyhedron
         (grh_force_polyhedron_2sided (1 / 4 + diag) (sqrt (INR p_m)) diag
            (S_cf n_idx - S_cf m_idx))
         x_cf) /\
    (* 4. Base-free strip mirror, Frobenius Shtuka intercept & independent polar realization *)
    (in_critical_strip (pcx_strip_pt Wr Wt k p t) /\
     pcx_strip_recip Wr Wt k p t =
       (1 - fst (pcx_strip_pt Wr Wt k p t), snd (pcx_strip_pt Wr Wt k p t)) /\
     1 / 2 < fst (pcx_strip_pt Wr Wt k p t) /\
     c_norm2 (cayley_S1 (hp_strip_lam (pcx_strip_recip Wr Wt k p t))) *
       c_norm2 (cayley_S1 (hp_strip_lam (pcx_strip_pt Wr Wt k p t))) = 1 /\
     idele_norm (strip_idele (pcx_strip_recip Wr Wt k p t)) *
       idele_norm (strip_idele (pcx_strip_pt Wr Wt k p t)) = 1 /\
     Z.prime (Z.of_nat p) /\
     mat_frob_pow (Z.of_nat p) (rfs_reduce_at S (Z.of_nat p) j1) =
       rfs_reduce_at S (Z.of_nat p) j1 /\
     rfs_local_dim S (Z.of_nat p) j1 <= rfs_local_dim S (Z.of_nat p) j2 /\
     rfs_local_loss S (Z.of_nat p) * ln (INR p) =
       rfs_frob_local_loss S (Z.of_nat p) * bvcyl_inv_rho (pp_cyl (lnB_p p) p) /\
     ((2 < p)%nat -> (Z.testbit (pgray_val p) 0%Z = true <-> (p mod 4 = 1)%nat)) /\
     bvc_to_S2 (bvc_fin (pp_cyl lnB_r p)) = pp_to_S2 p /\
     exp (bvcyl_inv_rho (pp_cyl lnB_r p)) * cos theta = pp_polar_re p theta /\
     exp (bvcyl_inv_rho (pp_cyl lnB_r p)) * sin theta = pp_polar_im p theta).
Proof.
  intros S bs M k j1 j2 m_idx n_idx Wr Wt lnB_p lnB_r theta m diag off_diag t
         Hm Hdiag Hoff HM Hk Hmn HWr HWt Hkr Hj1 Hj2 Hjle Hlen Hdom HlnB_p HlnB_r
         ps bit0 ps1 ps3 L_tot L1 L3 C v S_cf p_m p.
  (* Part 1: Base-free Shtuka polyhedron & Gray-LSB Shtuka-race force polyhedron *)
  destruct (psgc_shtuka_polyhedron_rigid_collision S bs M m diag Hm Hdiag Hlen Hdom)
    as [_ [_ [_ [[x_s [Hxs_len [Hxs_in _]]] Hper_tot]]]].
  destruct (psgc_shtuka_gray_lsb_force_polyhedron S bs M m diag off_diag Hm Hdiag Hoff Hlen Hdom)
    as [_ [_ [_ [_ [[x_r [Hxr_len [Hxr_in _]]] _]]]]].
  (* Part 2: Base-free mod-4 Gray-LSB Cesàro race force polyhedron *)
  destruct (pgray_chi4_cesaro_exact_and_cyl M HM) as [Hchi_race [Hchi_bd _]].
  assert (Hchi_feas : 1 * Rabs (pgray_chi4_cesaro_cyl M) + diag <=
                      ln (INR M) + 1 + 2 * ln 2 + diag) by lra.
  destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff
                     (ln (INR M) + 1 + 2 * ln 2 + diag)
                     1 diag (pgray_chi4_cesaro_cyl M) ltac:(lra)) Hchi_feas)
    as [hm_c [V_c [el_c [eh_c Hxc_in]]]].
  (* Part 3: Base-free alternating Gray-spiral CF cancellation force polyhedron *)
  destruct (gray_spiral_petersson_cf_and_cyl M m_idx n_idx Hmn) as [Hcf_bd _].
  change (Rabs (S_cf n_idx - S_cf m_idx) <= / (4 * sqrt (INR p_m))) in Hcf_bd.
  assert (Hpm_in : In p_m ps) by (unfold p_m, ps in *; apply nth_In; lia).
  pose proof (Z.prime_ge_2 _ (pstack_primes_up_to_Zprime M p_m Hpm_in)) as Hpm2.
  assert (Hspm_pos : 0 < sqrt (INR p_m)) by (apply sqrt_lt_R0, lt_0_INR; lia).
  assert (Hcf_feas : sqrt (INR p_m) * Rabs (S_cf n_idx - S_cf m_idx) + diag <= 1 / 4 + diag).
  { apply Rplus_le_compat_r.
    apply Rmult_le_compat_l with (r := sqrt (INR p_m)) in Hcf_bd; [| lra].
    replace (sqrt (INR p_m) * / (4 * sqrt (INR p_m))) with (1 / 4) in Hcf_bd
      by (field; lra).
    exact Hcf_bd. }
  destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff
                     (1 / 4 + diag) (sqrt (INR p_m)) diag
                     (S_cf n_idx - S_cf m_idx) Hspm_pos) Hcf_feas)
    as [hm_cf [V_cf [el_cf [eh_cf Hxcf_in]]]].
  (* Part 4: Base-free strip mirror, Frobenius Shtuka intercept & independent polar base *)
  destruct (pcx_strip_mirror_cayley_and_idele Wr Wt k p t HWr HWt Hkr)
    as [Hs_strip [_ [Hs_rec [Hs_gt [_ [_ [_ [Hcayley [_ [_ Hid_prod]]]]]]]]]].
  assert (Hp_in : In p ps) by (unfold p, prime_at, ps; exact (nth_In _ _ Hk)).
  pose proof (pstack_primes_up_to_Zprime M p Hp_in) as HpZ.
  pose proof (Z.prime_ge_2 _ HpZ) as Hp2.
  destruct (shtuka_line_frob_compat S (Z.of_nat p) j1 j2 HpZ Hj1 Hj2 Hjle)
    as [Hfrob [_ Hmono]].
  destruct (sc_frob_preserves_cylinder_loss_and_dim 1 S p HpZ) as [_ [Hfloss _]].
  assert (Hfrob_per : rfs_local_loss S (Z.of_nat p) * ln (INR p) =
                      rfs_frob_local_loss S (Z.of_nat p) * bvcyl_inv_rho (pp_cyl (lnB_p p) p)).
  { rewrite (pp_inv_rho_eq_ln (lnB_p p) p (HlnB_p p Hp_in)), Hfloss; reflexivity. }
  destruct (prime_stack_rebase_coherence lnB_r 1 p theta HlnB_r ltac:(lra) ltac:(lia))
    as [_ [Hs2 [Hpre Hpim]]].
  assert (Hlsb : (2 < p)%nat -> (Z.testbit (pgray_val p) 0%Z = true <-> (p mod 4 = 1)%nat))
    by (intro Hgt2; exact (proj1 (pgray_val_odd_prime_lsb_is_mod4 M k Hk Hgt2))).
  split.
  - split.
    + exists x_s, x_r; exact (conj Hxs_len (conj Hxs_in (conj Hxr_len Hxr_in))).
    + exact (Hper_tot lnB_p HlnB_p).
  - split.
    + refine (conj Hchi_race (conj Hchi_bd _)).
      exists [hm_c; V_c; el_c; eh_c]; exact (conj eq_refl Hxc_in).
    + split.
      * refine (conj Hcf_bd _).
        exists [hm_cf; V_cf; el_cf; eh_cf]; exact (conj eq_refl Hxcf_in).
      * exact (conj Hs_strip (conj Hs_rec (conj Hs_gt (conj Hcayley (conj Hid_prod
                 (conj HpZ (conj Hfrob (conj Hmono (conj Hfrob_per
                   (conj Hlsb (conj Hs2 (conj Hpre Hpim)))))))))))).
Qed.

Theorem psgc_shtuka_budget_clash_contradiction :
  forall (S : RatFilteredSystem) (bs : list R) (M : nat) (B_lo : R),
    length bs = length (rfs_cutoffs S) ->
    Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
    B_lo <= shtuka_weighted_loss_sum S (primes_up_to M) ->
    shtuka_matrix_entropy_cost bs (rfs_weights S) < B_lo ->
    False.
Proof.
  intros S bs M B_lo Hlen Hdom Hlo Hhi.
  destruct (pstack_shtuka_entropy_bound S bs M Hlen Hdom) as [Hcap _].
  set (RC := mk_rigid_collision unit unit
               (fun _ _ => shtuka_weighted_loss_sum S (primes_up_to M) - B_lo)
               (fun _ _ => 0)
               (fun _ _ => shtuka_matrix_entropy_cost bs (rfs_weights S) - B_lo)
               (fun _ _ => True)
               (fun _ _ _ => ltac:(lra))
               (fun _ _ _ => ltac:(lra))).
  exact (rigid_collision_neg_upper_contradiction RC tt tt I
           ltac:(cbn [rc_rigid_lower RC]; lra)
           ltac:(cbn [rc_coupled_upper RC]; lra)).
Qed.

Theorem psgc_force_polyhedron_infeasible_clash :
  forall (B m diag rem : R),
    0 < m ->
    B < m * Rabs rem + diag ->
    ~ exists x_star : list R,
        length x_star = 4%nat /\
        in_polyhedron (grh_force_polyhedron_2sided B m diag rem) x_star.
Proof.
  intros B m diag rem Hm Hlt [x_star [Hlen Hin]].
  destruct x_star as [| h_main [| V_norm [| e_lo [| e_hi [| ? ?]]]]];
    cbn [length] in Hlen; try discriminate.
  pose proof (proj1 (grh_force_polyhedron_2sided_feasible_iff B m diag rem Hm)
                (ex_intro _ h_main (ex_intro _ V_norm (ex_intro _ e_lo (ex_intro _ e_hi Hin)))))
    as Hfeas.
  lra.
Qed.

Theorem psgc_asymptotic_clash_contradiction :
  forall {Scale Data : Type} (RC : RigidCollisionStructure Scale Data),
    (forall R_val : R, exists s d, rc_adm RC s d /\ R_val <= rc_rigid_lower RC s d) ->
    (exists B : R, forall s d, rc_adm RC s d -> rc_coupled_upper RC s d <= B) ->
    False.
Proof.
  intros Scale Data RC Hunb Hcap.
  exact (rigid_collision_contradiction RC Hunb Hcap).
Qed.

(** ========================================================================= *)
(** 3. BASE-FREE MULTI-PRIME SHTUKA-GRAY CLASH FRONTIER                       *)
(** ========================================================================= *)

Definition PrimeStackShtukaGrayClash
    (q_n : nat) (phi_q c_q beta : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        exists (diag : R) (x_star : list R),
          0 < diag /\
          length x_star = 4%nat /\
          in_polyhedron
            (grh_force_polyhedron_2sided
               (C0 * exp (eps * ln (INR X)) + diag)
               (exp ((1 - beta) * ln (INR X)))
               diag
               (prime_remainder 1%Z q_n X phi_q c_q))
            x_star.

Theorem psgc_multi_prime_clash_per_scale_base_invariance :
  forall (lnB_X : nat -> R) (q_n : nat) (phi_q c_q beta : R),
    (forall X : nat, (1 <= X)%nat -> lnB_X X <> 0) ->
    PrimeStackShtukaGrayClash q_n phi_q c_q beta <->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists (diag : R) (x_star : list R),
             0 < diag /\
             length x_star = 4%nat /\
             in_polyhedron
               (grh_force_polyhedron_2sided
                  (C0 * exp (eps * bvcyl_inv_rho (pp_cyl (lnB_X X) X)) + diag)
                  (exp ((1 - beta) * bvcyl_inv_rho (pp_cyl (lnB_X X) X)))
                  diag
                  (pp_prime_rem_cyl 1%Z q_n X phi_q c_q))
               x_star).
Proof.
  intros lnB_X q_n phi_q c_q beta HlnB_X.
  split; intros H eps Heps; destruct (H eps Heps) as [C0 [HC0 Hx]];
    exists C0; split; try exact HC0; intros X HX;
    destruct (Hx X HX) as [diag [x_star [Hdiag [Hlen Hin]]]];
    exists diag, x_star; split; try exact Hdiag; split; try exact Hlen;
    rewrite (pp_inv_rho_eq_ln (lnB_X X) X (HlnB_X X HX)) in *;
    rewrite (proj1 (proj2 (pp_prog_sum_cyl_exact_and_step 1%Z q_n X phi_q c_q))) in *;
    exact Hin.
Qed.

Theorem psgc_multi_prime_clash_iff_wedge :
  forall (q_n : nat) (phi_q c_q beta : R),
    (PrimeStackShtukaGrayClash q_n phi_q c_q beta <->
     pp_wedge_hyp q_n phi_q c_q beta) /\
    (0 < phi_q -> 0 < beta < 1 ->
       (PrimeStackShtukaGrayClash q_n phi_q c_q beta <->
        Hdec_beta_prop q_n phi_q c_q beta)).
Proof.
  intros q_n phi_q c_q beta.
  assert (Hiff_w : PrimeStackShtukaGrayClash q_n phi_q c_q beta <->
                   pp_wedge_hyp q_n phi_q c_q beta).
  { unfold pp_wedge_hyp, pp_prime_rem_cyl.
    rewrite (siegel_petersson_wedge_iff_decay
               (fun X => prime_remainder 1%Z q_n X phi_q c_q) beta).
    split; intros H eps Heps; destruct (H eps Heps) as [C0 [HC0 Hx]];
      exists C0; split; [exact HC0 | | exact HC0 |]; intros X HX.
    - destruct (Hx X HX) as [diag [x_star [Hdiag [Hlen Hin]]]].
      destruct x_star as [| h_main [| V_norm [| e_lo [| e_hi [| ? ?]]]]];
        cbn [length] in Hlen; try discriminate.
      pose proof (proj1 (grh_force_polyhedron_2sided_feasible_iff
                           (C0 * exp (eps * ln (INR X)) + diag)
                           (exp ((1 - beta) * ln (INR X))) diag
                           (prime_remainder 1%Z q_n X phi_q c_q) (exp_pos _))
                    (ex_intro _ h_main
                       (ex_intro _ V_norm (ex_intro _ e_lo (ex_intro _ e_hi Hin)))))
        as Hfeas.
      apply (Rmult_le_reg_l (exp ((1 - beta) * ln (INR X)))); [apply exp_pos |].
      apply Rle_trans with (C0 * exp (eps * ln (INR X))); [lra | right].
      replace (exp ((1 - beta) * ln (INR X)) * (C0 * exp ((beta - 1 + eps) * ln (INR X))))
        with (C0 * (exp ((1 - beta) * ln (INR X)) * exp ((beta - 1 + eps) * ln (INR X)))) by ring.
      rewrite <- exp_plus; f_equal; f_equal; ring.
    - pose proof (Hx X HX) as Hbd.
      assert (Hmul : exp ((1 - beta) * ln (INR X)) *
                     Rabs (prime_remainder 1%Z q_n X phi_q c_q) <=
                     C0 * exp (eps * ln (INR X))).
      { apply Rmult_le_compat_l with (r := exp ((1 - beta) * ln (INR X))) in Hbd;
          [| left; apply exp_pos].
        eapply Rle_trans; [exact Hbd | right].
        replace (exp ((1 - beta) * ln (INR X)) * (C0 * exp ((beta - 1 + eps) * ln (INR X))))
          with (C0 * (exp ((1 - beta) * ln (INR X)) * exp ((beta - 1 + eps) * ln (INR X)))) by ring.
        rewrite <- exp_plus; f_equal; f_equal; ring. }
      assert (Hfeas : exp ((1 - beta) * ln (INR X)) *
                      Rabs (prime_remainder 1%Z q_n X phi_q c_q) + 1 <=
                      C0 * exp (eps * ln (INR X)) + 1) by lra.
      destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff
                         (C0 * exp (eps * ln (INR X)) + 1)
                         (exp ((1 - beta) * ln (INR X))) 1
                         (prime_remainder 1%Z q_n X phi_q c_q) (exp_pos _)) Hfeas)
        as [h_main [V_norm [e_lo [e_hi Hin]]]].
      exists 1, [h_main; V_norm; e_lo; e_hi]; split; [lra | exact (conj eq_refl Hin)]. }
  split; [exact Hiff_w |].
  intros Hphi Hbeta.
  pose proof (pp_wedge_hyp_iff_pp_sum_beta_cancel q_n phi_q c_q beta) as Hcan.
  pose proof (pp_sum_beta_cancel_rebase_and_Hdec q_n phi_q c_q beta Hphi Hbeta) as Hdec.
  tauto.
Qed.

Theorem psgc_multi_prime_clash_unconditional_at_beta_1 :
  forall (q_n : nat) (phi_q c_q : R),
    0 < phi_q ->
    PrimeStackShtukaGrayClash q_n phi_q c_q 1.
Proof.
  intros q_n phi_q c_q Hphi.
  exact (proj2 (proj1 (psgc_multi_prime_clash_iff_wedge q_n phi_q c_q 1))
           (pp_wedge_hyp_unconditional_at_beta_1 q_n phi_q c_q Hphi)).
Qed.

Theorem psgc_clash_erh_closure_and_anti_cheat :
  forall (q : Z) (phi : Z -> R) (c_q beta C_G : R) (G : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    0 <= C_G ->
    (forall X : nat, (1 <= X)%nat ->
       Rabs (G X) <= C_G * exp ((beta - 1) * ln (INR X))) ->
    let q_n   := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    PrimeStackShtukaGrayClash q_n phi_q c_q 1 /\
    (PrimeStackShtukaGrayClash q_n phi_q c_q beta <->
     pp_gray_discrepancy_bound q_n phi_q c_q beta G) /\
    (PrimeStackShtukaGrayClash q_n phi_q c_q beta <->
     pp_wedge_hyp q_n phi_q c_q beta) /\
    (PrimeStackShtukaGrayClash q_n phi_q c_q beta ->
     PrimeStackErhConsequences q phi beta) /\
    (beta = 1 / 2 -> ~ riemann_hypothesis ->
       ~ PrimeStackShtukaGrayClash q_n phi_q c_q (1 / 2)).
Proof.
  intros q phi c_q beta C_G G Hq Hprim Hbeta HCG HG q_n phi_q.
  assert (Hphi_pos : 0 < phi_q) by exact (phi_totient_pos_of_gt1 q Hq).
  assert (Hclash1 : PrimeStackShtukaGrayClash q_n phi_q c_q 1)
    by exact (psgc_multi_prime_clash_unconditional_at_beta_1 q_n phi_q c_q Hphi_pos).
  pose proof (proj1 (psgc_multi_prime_clash_iff_wedge q_n phi_q c_q beta)) as Hcw.
  destruct (prime_stack_erh_closure q phi c_q beta C_G G Hq Hprim Hbeta HCG HG)
    as [_ [Hdw Hclose]].
  assert (Hcd : PrimeStackShtukaGrayClash q_n phi_q c_q beta <->
                pp_gray_discrepancy_bound q_n phi_q c_q beta G) by tauto.
  assert (Hfwd : PrimeStackShtukaGrayClash q_n phi_q c_q beta ->
                 PrimeStackErhConsequences q phi beta)
    by (intro Hc; exact (Hclose (proj1 Hcd Hc))).
  split; [exact Hclash1 |].
  split; [exact Hcd |].
  split; [exact Hcw |].
  split; [exact Hfwd |].
  intro Hb_half; subst beta.
  exact (prime_stack_erh_anti_cheat q phi (PrimeStackShtukaGrayClash q_n phi_q c_q (1 / 2)) Hfwd).
Qed.
