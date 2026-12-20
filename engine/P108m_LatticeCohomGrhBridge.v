(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108m_LatticeCohomGrhBridge.v — Conditional GRH / Layer-1–4 Collision
 *   Bridge Over SBP Lattice Math (N17a / P00P1), Cohomology Base-Change (P00V1 / N20a),
 *   Finite Schemes (P00O1), and Finite Weil Seesaw (P87z1).
 *
 *  Wires all newly ported lattice, finite-arithmetic, and cohomology modules
 *  directly into [P108c_GrhGapContract.GrhGlobalGaps] and
 *  [P108e_GrhLayerContracts.layers_1_to_4_imply_grh_collision] (0 Admitted,
 *  0 custom Axiom, 0 vm_compute), explicitly isolating the remaining open
 *  analytic-automorphic hypotheses needed for an unconditional proof:
 *    1. Gap 1 (Theorem B) Witnesses:
 *         - [selmer_base_change_witnesses_gap1_budget] (via P00V1)
 *         - [twisted_lattice_rebase_witnesses_gap1_budget] (via N17a + P00P1 + N27)
 *         - [kisin_elem_div_rebase_gap1_budget] (via P03c + P00P1)
 *    2. Gap 2 (Theorem C) Witnesses:
 *         - [adelic_lattice_product_witnesses_siegel_cyl] (via P00P1 -> P03a)
 *         - [sublattice_defect_tightens_siegel_shell]
 *    3. Gap 3 (Theorem A) Witnesses:
 *         - [finite_seesaw_gram_witnesses_petersson_cyl] (via P87z1 -> P03b)
 *         - [hecke_p_neighbour_margin_witnesses_petersson_cyl] (via N17a -> P03b)
 *    4. End-to-End Conditional Closure:
 *         - [lattice_cohom_witnesses_grh_global_gaps]
 *         - [lattice_cohom_closes_layer4_and_grh_conditional]
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia List Reals Lra.
From SBP Require Import N05_ContinuousLine N06_RebaseLine N13_SignedCFLine
                        N17_SiegelPigeonholeLine N17a_LatticeCovolumeLine
                        N19_ResidueModLine N20_AffineCocycleLine
                        N20a_BlochKatoCohomLine N27_RebaseIntegralLine
                        P00O1_FiniteSchemeCharts P00P_SbpLogHeights
                        P00P1_TwistedLatticeHeights P00T_ArakelovDivisor
                        P00V_SelmerCylinder P00V1_CohomologyBaseChange
                        P00W_HeterodyneSeesaw P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder P03c_KisinJumpFrame
                        P85f_ComplexDirichlet P85n_PrimeRemainderAbel
                        P87k_DirichletCylinderL P87z1_FiniteWeilSeesaw
                        P108a_RiemannStripEta P108c_GrhGapContract
                        P108e_GrhLayerContracts P108i_OneSidedLandauPositivity
                        P108k_HilbertPolyaLandauOpenAi.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GAP 1 (THEOREM B): COHOMOLOGY BASE-CHANGE & REBASE LATTICE BUDGETS     *)
(** ========================================================================= *)

Theorem selmer_base_change_witnesses_gap1_budget :
  forall {H G : Type} (m_sel : Z) (mulH : H -> H -> H) (mulG : G -> G -> G)
         (phi : H -> G) (psi : G -> H) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (gens : list G) (cs : list (G -> Z))
         (x eps C0 err_lo err_hi : R),
    (0 < m_sel)%Z ->
    (1 <= length cs)%nat ->
    (forall u v, phi (mulH u v) = mulG (phi u) (phi v)) ->
    (forall g, phi (psi g) = g) ->
    Forall pred_ext locals ->
    NoDup (map (cocycle_vec m_sel (map psi gens)) (map (fun c h => c (phi h)) cs)) ->
    Forall (in_selmer_cylinder m_sel mulG chi locals) cs ->
    err_lo + err_hi <= ln (INR (length cs)) ->
    INR (length gens) * ln (IZR m_sel) <= C0 * exp (eps * ln x) ->
    err_lo + err_hi <= C0 * exp (eps * ln x).
Proof.
  intros H G m_sel mulH mulG phi psi chi locals gens cs x eps C0 err_lo err_hi
         Hm Hcs Hhom Hsec Hext Hnd Hsel Herr Hbd.
  pose proof (selmer_base_change_count_bound
                m_sel mulH mulG phi psi chi locals gens cs
                Hm Hhom Hsec Hext Hnd Hsel) as Hcnt.
  assert (HcsR : 0 < INR (length cs)) by (apply lt_0_INR; lia).
  assert (HleR : INR (length cs) <= INR ((Z.to_nat m_sel) ^ (length gens))%nat)
    by (apply le_INR; exact Hcnt).
  assert (Hln_le : ln (INR (length cs)) <= ln (INR ((Z.to_nat m_sel) ^ (length gens))%nat)).
  { destruct (Rle_lt_or_eq_dec _ _ HleR) as [Hlt | ->];
      [left; apply ln_increasing; lra | right; reflexivity]. }
  rewrite ln_pow_INR in Hln_le by lia.
  replace (INR (Z.to_nat m_sel)) with (IZR m_sel) in Hln_le
    by (rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity).
  lra.
Qed.

Theorem twisted_lattice_rebase_witnesses_gap1_budget :
  forall (Qb lnBb Mb b x eps C0 err_lo err_hi : R) (A : mat2) (d1 d2 : Z),
    0 < Qb ->
    (0 < d1)%Z ->
    (0 < d2)%Z ->
    lat_elem_div A d1 d2 ->
    err_lo + err_hi <= ln (twisted_lat_covol Qb lnBb Mb b A) ->
    lnBb * (b - Mb) / Qb + (ln (IZR d1) + ln (IZR d2)) <= C0 * exp (eps * ln x) ->
    sbp_log_bound true (twisted_lat_covol Qb lnBb Mb b A) (C0 * exp (eps * ln x)) /\
    err_lo + err_hi <= C0 * exp (eps * ln x).
Proof.
  intros Qb lnBb Mb b x eps C0 err_lo err_hi A d1 d2 HQ Hd1 Hd2 Hdiv Herr Hbd.
  pose proof (lat_elem_div_covol A d1 d2 Hdiv) as Hcov.
  assert (HA_pos : (0 < lat_covol A)%Z) by nia.
  pose proof (lat_elem_div_log_covol A d1 d2 Hd1 Hd2 Hdiv) as Hlog_ed.
  pose proof (twisted_lat_log_covol_formula Qb lnBb Mb b A HQ HA_pos) as Hlog_tw.
  assert (Hreb_le : lnBb * (b - Mb) / Qb + lat_log_covol A <= C0 * exp (eps * ln x))
    by (rewrite Hlog_ed; exact Hbd).
  split.
  - apply twisted_lat_height_log_bound; assumption.
  - lra.
Qed.

Theorem kisin_elem_div_rebase_gap1_budget :
  forall (Qb lnBb Mb b x eps C0 err_lo err_hi : R) (p : Z) (j1 j2 : nat) (A : mat2),
    0 < Qb ->
    (0 < p)%Z ->
    (j1 <= j2)%nat ->
    is_kisin_jump_frame p j1 j2 A ->
    err_lo + err_hi <= ln (twisted_lat_covol Qb lnBb Mb b A) ->
    lnBb * (b - Mb) / Qb + INR (j1 + j2) * ln (IZR p) <= C0 * exp (eps * ln x) ->
    sbp_log_bound true (twisted_lat_covol Qb lnBb Mb b A) (C0 * exp (eps * ln x)) /\
    err_lo + err_hi <= C0 * exp (eps * ln x).
Proof.
  intros Qb lnBb Mb b x eps C0 err_lo err_hi p j1 j2 A HQ Hp Hj Hframe Herr Hbd.
  pose proof (kisin_jump_det_eq p j1 j2 A Hp Hframe) as Hdet.
  assert (HA_pos : (0 < lat_covol A)%Z).
  { unfold lat_covol. rewrite Hdet. apply Z.pow_pos_nonneg; lia. }
  pose proof (kisin_jump_log_denom_eq p j1 j2 A Hp Hframe) as Hlog_k.
  pose proof (twisted_lat_log_covol_formula Qb lnBb Mb b A HQ HA_pos) as Hlog_tw.
  assert (Hlog_A : lat_log_covol A = INR (j1 + j2) * ln (IZR p))
    by (unfold lat_log_covol, lat_covol; exact Hlog_k).
  assert (Hreb_le : lnBb * (b - Mb) / Qb + lat_log_covol A <= C0 * exp (eps * ln x))
    by (rewrite Hlog_A; exact Hbd).
  split.
  - apply twisted_lat_height_log_bound; assumption.
  - lra.
Qed.

(** ========================================================================= *)
(** 2. GAP 2 (THEOREM C): ADELIC LATTICE FAMILIES -> SIEGEL LOWER CYLINDER    *)
(** ========================================================================= *)

Theorem adelic_lattice_product_witnesses_siegel_cyl :
  forall (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (c1 c2 h_main V delta rowDim err_lo : R)
         (L1 L2 : Place -> mat2),
    (forall H, H <> 0 -> 0 < arch_norm H) ->
    (forall a b, arch_norm (a * b) = arch_norm a * arch_norm b) ->
    (forall p x, 0 <= pnorm p x) ->
    (forall p a b, pnorm p (a * b) = pnorm p a * pnorm p b) ->
    (forall H, H <> 0 ->
       exists T : list Place,
         (forall p, In p T -> 0 < pnorm p H) /\
         ln (arch_norm H) + Rsum (map (fun p => ln (pnorm p H)) T) = 0) ->
    sbp_height_le Place pbase arch_norm pnorm c1 (fun p => IZR (lat_covol (L1 p))) ->
    sbp_height_le Place pbase arch_norm pnorm c2 (fun p => IZR (lat_covol (L2 p))) ->
    cline_add 0 c1 c2 <= (V + 2 * delta) / rowDim - h_main + err_lo ->
    (forall p, pnorm p 1 <= pnorm p (IZR (lat_covol (mat2_mul (L1 p) (L2 p))))) ->
    SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo /\
    h_main <= (V + 2 * delta) / rowDim + err_lo.
Proof.
  intros Place pbase arch_norm pnorm c1 c2 h_main V delta rowDim err_lo L1 L2
         Harch_pos Harch_mul Hpnorm_nonneg Hpnorm_mul Hprod H1 H2 Hle Hfloor.
  pose proof (adelic_lattice_family_height_mul
                Place pbase arch_norm pnorm
                Harch_pos Harch_mul Hpnorm_nonneg Hpnorm_mul
                c1 c2 L1 L2 H1 H2) as Hmul.
  assert (Hs_one : sbp_height_le Place pbase arch_norm pnorm
                     ((V + 2 * delta) / rowDim - h_main + err_lo) (fun _ => 1)).
  { eapply (sbp_height_mono Place pbase arch_norm pnorm Hpnorm_nonneg Hpnorm_mul);
      [exact Hmul | exact Hle | exact Hfloor]. }
  assert (HS : SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo)
    by (apply mk_siegel_lower_cyl; [exact Harch_pos | exact Hprod | exact Hs_one]).
  split; [exact HS | exact (siegel_cyl_lower_shell _ _ _ _ _ _ _ _ _ HS)].
Qed.

Theorem sublattice_defect_tightens_siegel_shell :
  forall (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (A B : mat2) (h_main V delta rowDim err_lo : R),
    (0 < lat_covol A)%Z ->
    lat_sublattice A B ->
    SiegelLowerCyl Place pbase arch_norm pnorm
      (h_main + lat_corank_defect A B) V delta rowDim err_lo ->
    0 <= lat_corank_defect A B /\
    h_main <= (V + 2 * delta) / rowDim + err_lo.
Proof.
  intros Place pbase arch_norm pnorm A B h_main V delta rowDim err_lo HA Hsub HS.
  destruct (lat_sublattice_defect_nonneg A B HA Hsub) as [Hdef _].
  pose proof (siegel_cyl_lower_shell _ _ _ _ _ _ _ _ _ HS) as Hshell.
  split; [exact Hdef | lra].
Qed.

(** ========================================================================= *)
(** 3. GAP 3 (THEOREM A): FINITE SEESAW GRAM & HECKE NEIGHBOURS -> P03b       *)
(** ========================================================================= *)

Theorem finite_seesaw_gram_witnesses_petersson_cyl :
  forall {A B : Type} (xs : list A) (ys : list B)
         (K : A -> B -> R) (f : A -> R) (g : B -> R)
         (h_main V delta rowDim m remainder err_hi : R),
    let diag := inner_sum ys (het_lift xs K f) (het_lift xs K f) in
    let off_diag := inner_sum xs f (het_lift_adj ys K g) in
    0 < m ->
    0 < diag ->
    Rabs (inner_sum ys (het_lift xs K f) g) <= diag / 2 ->
    (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi ->
    PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag off_diag /\
    0 <= diag * inner_sum ys g g - off_diag * off_diag.
Proof.
  intros A B xs ys K f g h_main V delta rowDim m remainder err_hi diag off_diag
         Hm Hdiag Hoff Hshell.
  assert (Hadj : off_diag = inner_sum ys (het_lift xs K f) g).
  { unfold off_diag. symmetry. exact (finite_seesaw_adjoint xs ys K f g). }
  assert (HP : PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag off_diag).
  { apply mk_petersson_upper_cyl; try assumption.
    rewrite Hadj. exact Hoff. }
  split; [exact HP |].
  unfold diag. rewrite Hadj.
  exact (gram2_det_nonneg ys (het_lift xs K f) g).
Qed.

Lemma sum_list_R_map_abs_le :
  forall {T : Type} (xs : list T) (f : T -> R) (B : R),
    0 <= B ->
    (forall x, In x xs -> Rabs (f x) <= B) ->
    Rabs (sum_list_R (map f xs)) <= INR (length xs) * B.
Proof.
  intros T xs f B HB. induction xs as [| x rest IH]; intros Hbd.
  - cbn [map sum_list_R length INR]. rewrite Rabs_R0. lra.
  - cbn [map sum_list_R length]. rewrite S_INR.
    pose proof (Rabs_triang (f x) (sum_list_R (map f rest))) as Htri.
    assert (Hx : Rabs (f x) <= B) by (apply Hbd; left; reflexivity).
    assert (Hrest : Rabs (sum_list_R (map f rest)) <= INR (length rest) * B)
      by (apply IH; intros y Hy; apply Hbd; right; exact Hy).
    lra.
Qed.

Theorem hecke_p_neighbour_margin_witnesses_petersson_cyl :
  forall (p : Z) (err_fn : mat2 -> R)
         (B h_main V delta rowDim m remainder err_hi diag : R),
    (0 < p)%Z ->
    0 <= B ->
    (forall A, In A (lat_std_neighbours p) -> Rabs (err_fn A) <= B) ->
    0 < m ->
    0 < diag ->
    INR (S (Z.to_nat p)) * B <= diag / 2 ->
    (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi ->
    PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag
      (sum_list_R (map err_fn (lat_std_neighbours p))).
Proof.
  intros p err_fn B h_main V delta rowDim m remainder err_hi diag
         Hp HB Hbd Hm Hdiag Hmargin Hshell.
  apply mk_petersson_upper_cyl; try assumption.
  pose proof (sum_list_R_map_abs_le (lat_std_neighbours p) err_fn B HB Hbd) as Hsum.
  rewrite (lat_std_neighbours_count p Hp) in Hsum.
  lra.
Qed.

(** ========================================================================= *)
(** 4. UNIFIED CONDITIONAL LATTICE-COHOMOLOGY GRH COLLISION BRIDGE            *)
(** ========================================================================= *)

Theorem lattice_cohom_witnesses_grh_global_gaps :
  forall {A B_sp : Type}
         (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (Qb lnBb Mb b : R) (A_lat : mat2) (d1 d2 : Z)
         (c1 c2 : R) (L1 L2 : Place -> mat2)
         (xs : list A) (ys : list B_sp) (K : A -> B_sp -> R)
         (f : A -> R) (g : B_sp -> R)
         (d : Z) (q X : nat) (phi_q c_q eps C0 m h_main V delta rowDim err_lo err_hi : R),
    (1 <= X)%nat ->
    0 <= C0 ->
    exp (ln (INR X) / 2) <= m ->
    0 < Qb ->
    (0 < d1)%Z ->
    (0 < d2)%Z ->
    lat_elem_div A_lat d1 d2 ->
    err_lo + err_hi <= ln (twisted_lat_covol Qb lnBb Mb b A_lat) ->
    lnBb * (b - Mb) / Qb + (ln (IZR d1) + ln (IZR d2)) <= C0 * exp (eps * ln (INR X)) ->
    (forall H, H <> 0 -> 0 < arch_norm H) ->
    (forall u v, arch_norm (u * v) = arch_norm u * arch_norm v) ->
    (forall p x, 0 <= pnorm p x) ->
    (forall p u v, pnorm p (u * v) = pnorm p u * pnorm p v) ->
    (forall H, H <> 0 ->
       exists T : list Place,
         (forall p, In p T -> 0 < pnorm p H) /\
         ln (arch_norm H) + Rsum (map (fun p => ln (pnorm p H)) T) = 0) ->
    sbp_height_le Place pbase arch_norm pnorm c1 (fun p => IZR (lat_covol (L1 p))) ->
    sbp_height_le Place pbase arch_norm pnorm c2 (fun p => IZR (lat_covol (L2 p))) ->
    cline_add 0 c1 c2 <= (V + 2 * delta) / rowDim - h_main + err_lo ->
    (forall p, pnorm p 1 <= pnorm p (IZR (lat_covol (mat2_mul (L1 p) (L2 p))))) ->
    let diag := inner_sum ys (het_lift xs K f) (het_lift xs K f) in
    let off_diag := inner_sum xs f (het_lift_adj ys K g) in
    0 < diag ->
    Rabs (inner_sum ys (het_lift xs K f) g) <= diag / 2 ->
    (V + 2 * delta) / rowDim <= h_main - m * prime_remainder d q X phi_q c_q + err_hi ->
    GrhGlobalGaps Place pbase arch_norm pnorm
                  (INR X) eps C0 m h_main V delta rowDim
                  (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag /\
    prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X)).
Proof.
  intros A B_sp Place pbase arch_norm pnorm Qb lnBb Mb b A_lat d1 d2 c1 c2 L1 L2
         xs ys K f g d q X phi_q c_q eps C0 m h_main V delta rowDim err_lo err_hi
         HX HC0 Hm_scale HQ Hd1 Hd2 Hdiv Herr Hbd
         Harch_pos Harch_mul Hpnorm_nonneg Hpnorm_mul Hprod H1 H2 Hle Hfloor
         diag off_diag Hdiag Hoff Hshell.
  assert (HXpos : 0 < INR X) by (apply lt_0_INR; lia).
  assert (Hm_pos : 0 < m) by (pose proof (exp_pos (ln (INR X) / 2)); lra).
  destruct (twisted_lattice_rebase_witnesses_gap1_budget
              Qb lnBb Mb b (INR X) eps C0 err_lo err_hi A_lat d1 d2
              HQ Hd1 Hd2 Hdiv Herr Hbd) as [_ Hgap1].
  destruct (adelic_lattice_product_witnesses_siegel_cyl
              Place pbase arch_norm pnorm c1 c2 h_main V delta rowDim err_lo
              L1 L2 Harch_pos Harch_mul Hpnorm_nonneg Hpnorm_mul Hprod
              H1 H2 Hle Hfloor) as [HS _].
  destruct (finite_seesaw_gram_witnesses_petersson_cyl
              xs ys K f g h_main V delta rowDim m
              (prime_remainder d q X phi_q c_q) err_hi
              Hm_pos Hdiag Hoff Hshell) as [HP _].
  assert (HG : GrhGlobalGaps Place pbase arch_norm pnorm
                 (INR X) eps C0 m h_main V delta rowDim
                 (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag)
    by (exact (mk_grh_global_gaps Place pbase arch_norm pnorm
                 (INR X) eps C0 m h_main V delta rowDim
                 (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag
                 HXpos HC0 Hm_scale Hgap1 HS HP)).
  split; [exact HG |].
  exact (grh_gaps_imply_prime_remainder_decay
           Place pbase arch_norm pnorm d q X phi_q c_q eps C0
           m h_main V delta rowDim err_lo err_hi diag off_diag HG).
Qed.

Theorem lattice_cohom_closes_layer4_and_grh_conditional :
  forall (M : nat) (chi : nat -> cyl_val)
         (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (d : Z) (q : nat) (phi_q c_q : R),
    Layer1_LandauDirichletContract M chi d q phi_q c_q ->
    (forall H, H <> 0 -> 0 < arch_norm H) ->
    (forall u v, arch_norm (u * v) = arch_norm u * arch_norm v) ->
    (forall p x, 0 <= pnorm p x) ->
    (forall p u v, pnorm p (u * v) = pnorm p u * pnorm p v) ->
    (forall H, H <> 0 ->
       exists T : list Place,
         (forall p, In p T -> 0 < pnorm p H) /\
         ln (arch_norm H) + Rsum (map (fun p => ln (pnorm p H)) T) = 0) ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists (A_sp B_sp : Type)
                  (Qb lnBb Mb b : R) (A_lat : mat2) (d1 d2 : Z)
                  (c1 c2 : R) (L1 L2 : Place -> mat2)
                  (xs : list A_sp) (ys : list B_sp) (K : A_sp -> B_sp -> R)
                  (f : A_sp -> R) (g : B_sp -> R)
                  (m h_main V delta rowDim err_lo err_hi : R),
             exp (ln (INR X) / 2) <= m /\
             0 < Qb /\ (0 < d1)%Z /\ (0 < d2)%Z /\
             lat_elem_div A_lat d1 d2 /\
             err_lo + err_hi <= ln (twisted_lat_covol Qb lnBb Mb b A_lat) /\
             lnBb * (b - Mb) / Qb + (ln (IZR d1) + ln (IZR d2)) <= C0 * exp (eps * ln (INR X)) /\
             sbp_height_le Place pbase arch_norm pnorm c1 (fun p => IZR (lat_covol (L1 p))) /\
             sbp_height_le Place pbase arch_norm pnorm c2 (fun p => IZR (lat_covol (L2 p))) /\
             cline_add 0 c1 c2 <= (V + 2 * delta) / rowDim - h_main + err_lo /\
             (forall p, pnorm p 1 <= pnorm p (IZR (lat_covol (mat2_mul (L1 p) (L2 p))))) /\
             0 < inner_sum ys (het_lift xs K f) (het_lift xs K f) /\
             Rabs (inner_sum ys (het_lift xs K f) g) <=
               inner_sum ys (het_lift xs K f) (het_lift xs K f) / 2 /\
             (V + 2 * delta) / rowDim <=
               h_main - m * prime_remainder d q X phi_q c_q + err_hi) ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists m h_main V delta rowDim err_lo err_hi diag off_diag,
             GrhGlobalGaps Place pbase arch_norm pnorm
               (INR X) eps C0 m h_main V delta rowDim
               (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag /\
             prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X))) /\
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) /\
    riemann_hypothesis.
Proof.
  intros M chi Place pbase arch_norm pnorm d q phi_q c_q
         L1 Harch_pos Harch_mul Hpnorm_nonneg Hpnorm_mul Hprod Hopen.
  assert (HL4 : forall eps : R, 0 < eps ->
    exists C0 : R, Layer4_TwistDeterminantContract Place pbase arch_norm pnorm d q phi_q c_q eps C0).
  { intros eps Heps.
    destruct (Hopen eps Heps) as [C0 [HC0 HX]].
    exists C0.
    apply mk_layer4_twist_determinant; [exact HC0 |].
    intros X HXg.
    destruct (HX X HXg) as
      (A_sp & B_sp & Qb & lnBb & Mb & b & A_lat & d1 & d2 & c1 & c2 & L1_lat & L2_lat &
       xs & ys & K & f & g & m & h_main & V & delta & rowDim & err_lo & err_hi &
       Hm_scale & HQ & Hd1 & Hd2 & Hdiv & Herr & Hbd & Hlat1 & Hlat2 & Hle & Hfloor &
       Hdiag & Hoff & Hshell).
    destruct (lattice_cohom_witnesses_grh_global_gaps
                Place pbase arch_norm pnorm
                Qb lnBb Mb b A_lat d1 d2 c1 c2 L1_lat L2_lat
                xs ys K f g d q X phi_q c_q eps C0 m h_main V delta rowDim err_lo err_hi
                HXg HC0 Hm_scale HQ Hd1 Hd2 Hdiv Herr Hbd
                Harch_pos Harch_mul Hpnorm_nonneg Hpnorm_mul Hprod
                Hlat1 Hlat2 Hle Hfloor Hdiag Hoff Hshell) as [HG _].
    exists m, h_main, V, delta, rowDim, err_lo, err_hi,
           (inner_sum ys (het_lift xs K f) (het_lift xs K f)),
           (inner_sum xs f (het_lift_adj ys K g)).
    split; [exact (gg_m_scale _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HG) |].
    split; [exact (gap1_selmer_cft_budget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HG) |].
    split; [exact (gap2_siegel_cyl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HG) |].
    exact (gap3_petersson_cyl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HG). }
  exact (layers_1_to_4_imply_grh_collision
           M chi Place pbase arch_norm pnorm d q phi_q c_q L1 HL4).
Qed.
