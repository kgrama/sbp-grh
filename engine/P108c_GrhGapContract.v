(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108c_GrhGapContract.v — 3-Gap GRH Contract, P00 Cylinder Witnesses,
 *   Polar-Window / Kisin Builders, and Unit-Frame Rebase
 *
 *  Decomposed GRH contract layer of [P108_Riemann]:
 *    - [GrhGlobalGaps], [grh_gaps_imply_one_sided_decay],
 *      [grh_gaps_and_polar_log_deriv_zero_free], [grh_gaps_imply_prime_remainder_decay],
 *      [grh_gaps_imply_landau_polar_zero_free]
 *    - [polar_window_constructs_petersson_witness],
 *      [polar_window_and_siegel_imply_decay_witness]
 *    - [kisin_jump_frame_witnesses_selmer_budget], [grh_global_gaps_non_vacuous]
 *    - [selmer_cylinder_witnesses_gap1_budget], [grh_gaps_of_p00_cylinders],
 *      [grh_unit_frame_rebase_iff].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Lia Reals Lra List.
From SBP Require Import N05_ContinuousLine N12_QuadraticLine N13_SignedCFLine
                        N15_VonMangoldtLine
                        P00P_SbpLogHeights P00R_CylinderEquivalence P00R1_StarHeightSandwich
                        P00T_ArakelovDivisor P00V_SelmerCylinder
                        P00W_HeterodyneSeesaw P01_BaseVariantCylinder
                        P03a_SiegelBoundCylinder P03b_PeterssonBoundCylinder
                        P03c_KisinJumpFrame
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85n_PrimeRemainderAbel
                        P87l_LandauCylinderCriterion
                        P87q_PolarLogDerivPole P87r_PolarWindowIntercepts
                        P87ab_PrimeRemainderLogDeriv.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 9. GRH 3-GAP TRACKING CONTRACT (MERGED FROM P202j_GrhGapBridge)           *)
(** ========================================================================= *)

Record GrhGlobalGaps
    (Place : Type) (pbase : Place -> R)
    (arch_norm : R -> R) (pnorm : Place -> R -> R)
    (x eps C m h_main V delta rowDim remainder err_lo err_hi diag off_diag : R) : Prop :=
  mk_grh_global_gaps {
    gg_x_pos    : 0 < x;
    gg_C_nonneg : 0 <= C;
    gg_m_scale  : exp (ln x / 2) <= m;

    (** GAP 1 (Global CFT / Chebotarev): Selmer denominator & error budget. *)
    gap1_selmer_cft_budget : err_lo + err_hi <= C * exp (eps * ln x);

    (** GAP 2 (P03a): Siegel-Weil / Rallis lower-height bound cylinder. *)
    gap2_siegel_cyl :
      SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo;

    (** GAP 3 (P03b): Petersson second-moment / spanning upper bound cylinder. *)
    gap3_petersson_cyl :
      PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag off_diag
  }.

Theorem grh_gaps_imply_one_sided_decay :
  forall Place pbase arch_norm pnorm
         x eps C m h_main V delta rowDim remainder err_lo err_hi diag off_diag,
  GrhGlobalGaps Place pbase arch_norm pnorm
                x eps C m h_main V delta rowDim remainder err_lo err_hi diag off_diag ->
  remainder <= C * exp ((eps - 1 / 2) * ln x).
Proof.
  intros Place pbase arch_norm pnorm
         x eps C m h_main V delta rowDim remainder err_lo err_hi diag off_diag G.
  assert (Hrem : remainder <= (err_lo + err_hi) / m).
  { eapply petersson_siegel_collision.
    - exact (gap2_siegel_cyl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G).
    - exact (gap3_petersson_cyl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G). }
  eapply star_scale_bound_cyl;
    [ exact (gg_x_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)
    | exact (gg_C_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)
    | exact (gg_m_scale _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)
    | exact (gap1_selmer_cft_budget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)
    | exact Hrem ].
Qed.

Theorem grh_gaps_and_polar_log_deriv_zero_free :
  forall Place pbase arch_norm pnorm
         x eps C m h_main V delta rowDim remainder err_lo err_hi diag off_diag
         (rho theta rho' : R -> R) a b M,
  GrhGlobalGaps Place pbase arch_norm pnorm
                x eps C m h_main V delta rowDim remainder err_lo err_hi diag off_diag ->
  a < b -> 0 <= M ->
  (forall u, a < u <= b -> derivable_pt_lim rho u (rho' u)) ->
  (forall u, a < u <= b -> rho' u <= M) ->
  remainder <= C * exp ((eps - 1 / 2) * ln x) /\
  (forall u, a < u <= b ->
     0 < exp (rho b - M * (b - a)) /\
     exp (rho b - M * (b - a)) <= c_abs (cyl_decode (cyl_finite (rho u) (theta u)))).
Proof.
  intros Place pbase arch_norm pnorm
         x eps C m h_main V delta rowDim remainder err_lo err_hi diag off_diag
         rho theta rho' a b M G Hab HM Hder Hbd.
  split.
  - eapply grh_gaps_imply_one_sided_decay; exact G.
  - intros u Hu.
    apply (polar_bounded_log_deriv_no_zero rho theta rho' a b M Hab HM Hder Hbd u Hu).
Qed.

(** ========================================================================= *)
(** 10. CONCRETE N15 VON MANGOLDT PRIME-SUM REMAINDER BINDING (VIA P85n/P87ab)*)
(** ========================================================================= *)

(** Instantiates [grh_gaps_imply_one_sided_decay] directly on the concrete
    [P85n_PrimeRemainderAbel.prime_remainder] ([N15] + [N12]). *)
Corollary grh_gaps_imply_prime_remainder_decay :
  forall Place pbase arch_norm pnorm
         d q X phi_q c_q eps C0 m h_main V delta rowDim err_lo err_hi diag off_diag,
  GrhGlobalGaps Place pbase arch_norm pnorm
                (INR X) eps C0 m h_main V delta rowDim
                (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag ->
  prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X)).
Proof.
  intros Place pbase arch_norm pnorm
         d q X phi_q c_q eps C0 m h_main V delta rowDim err_lo err_hi diag off_diag G.
  eapply grh_gaps_imply_one_sided_decay; exact G.
Qed.

(** End-to-end Gap-4 wiring: uniform [GrhGlobalGaps] on [prime_remainder]
    for all [n >= 1] feeds [P85n_PrimeRemainderAbel] + [P87ab_PrimeRemainderLogDeriv]
    to yield Landau half-plane convergence and polar zero-freeness. *)
Theorem grh_gaps_imply_landau_polar_zero_free :
  forall Place pbase arch_norm pnorm
         d q phi_q c_q C0 eps sg0 M (rho theta rho' : R -> R) a b,
  (forall n, (1 <= n)%nat ->
     exists m h_main V delta rowDim err_lo err_hi diag off_diag,
       GrhGlobalGaps Place pbase arch_norm pnorm
                     (INR n) eps C0 m h_main V delta rowDim
                     (prime_remainder d q n phi_q c_q) err_lo err_hi diag off_diag) ->
  (forall K,
     fst (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (sg0, 0) K) <= M) ->
  0 <= M -> sg0 <= a -> a < b ->
  (forall u, a < u <= b -> derivable_pt_lim rho u (rho' u)) ->
  (forall u, a < u <= b -> rho' u <= M) ->
  (forall u th, a < u <= b ->
     exists L : C,
       c_lim (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (u, th)) L /\
       c_abs L <= M) /\
  (forall u, a < u <= b ->
     0 < exp (rho b - M * (b - a)) /\
     exp (rho b - M * (b - a)) <= c_abs (cyl_decode (cyl_finite (rho u) (theta u)))) /\
  ~ (forall e, 0 < e -> exists u, a < u <= b /\ c_abs (cyl_decode (cyl_finite (rho u) (theta u))) < e).
Proof.
  intros Place pbase arch_norm pnorm d q phi_q c_q C0 eps sg0 M rho theta rho' a b
         Hgaps Hbd HM Hsg0 Hab Hder Hrho.
  apply (prime_remainder_landau_blocks_polar_zero d q phi_q c_q C0 eps sg0 M rho theta rho' a b);
    try assumption.
  intros n Hn.
  destruct (Hgaps n Hn) as [m [h_main [V [delta [rowDim [err_lo [err_hi [diag [off_diag G]]]]]]]]].
  eapply grh_gaps_imply_prime_remainder_decay; exact G.
Qed.

(** ========================================================================= *)
(** 11. P87r TWO-INTERCEPT POLAR WINDOW WITNESS FOR P03b & GRH DECAY          *)
(** ========================================================================= *)

Theorem polar_window_constructs_petersson_witness :
  forall (w h_main V delta remainder : R -> R)
         rowDim m err_hi diag off_diag a b R0 B I_L I_R I_F I_eps,
  0 < m -> 0 < diag -> Rabs off_diag <= diag / 2 ->
  0 < a -> a < b -> 2 <= R0 -> 0 <= B ->
  (forall u, 0 < u -> 0 <= w u) ->
  let F := fun u => (V u + 2 * delta u) / rowDim - (h_main u - m * remainder u) in
  (forall u, 0 < u -> - B * exp u <= F u - err_hi) ->
  improper_int_pos (fun v => w v * (B * exp ((R0 - 2) * a) * exp (- R0 * v) +
                                    B * exp (- b) * exp (- v) +
                                    exp (- 3 * v) * (F v - err_hi)))
                   (I_L + I_R + I_F - I_eps) ->
  I_L + I_R + I_F < I_eps ->
  exists u, a <= u <= b /\
    PeterssonUpperCyl (h_main u) (V u) (delta u) rowDim m (remainder u) err_hi diag off_diag.
Proof.
  intros w h_main V delta remainder rowDim m err_hi diag off_diag
         a b R0 B I_L I_R I_F I_eps
         Hm Hdiag Hoff Ha Hab HR0 HB Hw F Hlow Hint Hlt.
  destruct (two_intercept_window_exists w F a b R0 B err_hi I_L I_R I_F I_eps
              Ha Hab HR0 HB Hw Hlow Hint Hlt) as [u [Hu HFu]].
  exists u. split; [exact Hu |].
  apply mk_petersson_upper_cyl; [exact Hm | exact Hdiag | exact Hoff |].
  unfold F in HFu. lra.
Qed.

Theorem polar_window_and_siegel_imply_decay_witness :
  forall Place pbase arch_norm pnorm
         (w h_main V delta remainder : R -> R)
         x eps0 C rowDim m err_lo err_hi diag off_diag a b R0 B I_L I_R I_F I_eps,
  0 < x -> 0 <= C -> exp (ln x / 2) <= m ->
  err_lo + err_hi <= C * exp (eps0 * ln x) ->
  0 < diag -> Rabs off_diag <= diag / 2 ->
  0 < a -> a < b -> 2 <= R0 -> 0 <= B ->
  (forall u, 0 < u -> 0 <= w u) ->
  let F := fun u => (V u + 2 * delta u) / rowDim - (h_main u - m * remainder u) in
  (forall u, 0 < u -> - B * exp u <= F u - err_hi) ->
  improper_int_pos (fun v => w v * (B * exp ((R0 - 2) * a) * exp (- R0 * v) +
                                    B * exp (- b) * exp (- v) +
                                    exp (- 3 * v) * (F v - err_hi)))
                   (I_L + I_R + I_F - I_eps) ->
  I_L + I_R + I_F < I_eps ->
  (forall u, a <= u <= b ->
    SiegelLowerCyl Place pbase arch_norm pnorm (h_main u) (V u) (delta u) rowDim err_lo) ->
  exists u, a <= u <= b /\ remainder u <= C * exp ((eps0 - 1 / 2) * ln x).
Proof.
  intros Place pbase arch_norm pnorm w h_main V delta remainder
         x eps0 C rowDim m err_lo err_hi diag off_diag a b R0 B I_L I_R I_F I_eps
         Hx HC Hm_scale Hbud Hdiag Hoff Ha Hab HR0 HB Hw F Hlow Hint Hlt HS.
  assert (Hm : 0 < m) by (pose proof (exp_pos (ln x / 2)); lra).
  destruct (polar_window_constructs_petersson_witness w h_main V delta remainder
              rowDim m err_hi diag off_diag a b R0 B I_L I_R I_F I_eps
              Hm Hdiag Hoff Ha Hab HR0 HB Hw Hlow Hint Hlt) as [u [Hu HP]].
  exists u. split; [exact Hu |].
  eapply grh_gaps_imply_one_sided_decay.
  eapply mk_grh_global_gaps;
    [exact Hx | exact HC | exact Hm_scale | exact Hbud | exact (HS u Hu) | exact HP].
Qed.

(** ========================================================================= *)
(** 12. P03c KISIN JUMP-FRAME BUDGET WITNESS & NON-VACUITY OF GrhGlobalGaps   *)
(** ========================================================================= *)

Theorem kisin_jump_frame_witnesses_selmer_budget :
  forall (p : Z) (j1 j2 : nat) (A : mat2) (x eps C err_lo err_hi : R),
  (0 < p)%Z ->
  is_kisin_jump_frame p j1 j2 A ->
  err_lo + err_hi <= ln (IZR (Z.abs (mat2_det A))) ->
  INR (j1 + j2) * ln (IZR p) <= C * exp (eps * ln x) ->
  err_lo + err_hi <= C * exp (eps * ln x).
Proof.
  intros p j1 j2 A x eps C err_lo err_hi Hp Hframe Herr Hbd.
  rewrite (kisin_jump_log_denom_eq p j1 j2 A Hp Hframe) in Herr.
  lra.
Qed.

Theorem grh_global_gaps_non_vacuous :
  exists (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (x eps C m h_main V delta rowDim remainder err_lo err_hi diag off_diag : R),
    GrhGlobalGaps Place pbase arch_norm pnorm
                  x eps C m h_main V delta rowDim remainder err_lo err_hi diag off_diag.
Proof.
  exists unit, (fun _ => exp 1), Rabs, (fun _ H => / Rabs H),
         1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0.
  apply mk_grh_global_gaps.
  - lra.
  - lra.
  - rewrite ln_1. replace (0 / 2) with 0 by lra. rewrite exp_0. lra.
  - rewrite ln_1. replace (0 * 0) with 0 by ring. rewrite exp_0. lra.
  - apply mk_siegel_lower_cyl.
    + intros H Hnz. apply Rabs_pos_lt; exact Hnz.
    + intros H Hnz. exists [tt]. split.
      * intros p _. apply Rinv_0_lt_compat, Rabs_pos_lt; exact Hnz.
      * simpl. rewrite ln_Rinv by (apply Rabs_pos_lt; exact Hnz). ring.
    + exists 1, 0, (fun _ => 0). repeat split.
      * lra.
      * intros _. lra.
      * rewrite cval_exp_0_1, exp_0, Rabs_R1. lra.
      * intros _. rewrite Rmult_1_l, Rabs_R1, Rinv_1, Rmult_0_l, cval_exp_0_1, exp_0. lra.
      * intros T.
        assert (Hsum0 : forall T' : list unit,
                  Rsum (map (fun _ : unit => 0 * ln (exp 1)) T') = 0).
        { intros T'. induction T' as [| u0 rest IH]; simpl; [reflexivity | rewrite IH; ring]. }
        rewrite Hsum0. lra.
  - apply mk_petersson_upper_cyl; try lra.
    rewrite Rabs_R0. lra.
Qed.

(** ========================================================================= *)
(** 13. P00 CYLINDER WITNESS BUILDERS (P00V + P00T + P00P + P00W)             *)
(** ========================================================================= *)

Lemma ln_pow_INR : forall b k : nat,
  (1 <= b)%nat ->
  ln (INR (b ^ k)%nat) = INR k * ln (INR b).
Proof.
  intros b k Hb. induction k as [| k' IH].
  - cbn [Nat.pow INR]. rewrite ln_1. ring.
  - cbn [Nat.pow]. rewrite mult_INR, S_INR.
    assert (HbR : 0 < INR b) by (apply lt_0_INR; lia).
    assert (HkR : 0 < INR (b ^ k')%nat).
    { apply lt_0_INR. pose proof (Nat.pow_nonzero b k' ltac:(lia)); lia. }
    rewrite ln_mult by assumption. rewrite IH. ring.
Qed.

(** [P00V_SelmerCylinder] directly witnesses [gap1_selmer_cft_budget]:
    any [NoDup] Selmer cylinder [cs] on [active_gens] mod [m_sel] satisfies
    [ln |cs| <= length active_gens * ln m_sel], discharging Gap 1 whenever
    the active generator count fits inside [C0 * exp (eps * ln x)]. *)
Theorem selmer_cylinder_witnesses_gap1_budget :
  forall {G : Type} (m_sel : Z) (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (active_gens : list G) (cs : list (G -> Z))
         (x eps C0 err_lo err_hi : R),
  (0 < m_sel)%Z ->
  (1 <= length cs)%nat ->
  NoDup (map (cocycle_vec m_sel active_gens) cs) ->
  Forall (in_selmer_cylinder m_sel mulG chi locals) cs ->
  err_lo + err_hi <= ln (INR (length cs)) ->
  INR (length active_gens) * ln (IZR m_sel) <= C0 * exp (eps * ln x) ->
  err_lo + err_hi <= C0 * exp (eps * ln x).
Proof.
  intros G m_sel mulG chi locals active_gens cs x eps C0 err_lo err_hi
         Hm Hcs Hnd Hsel Herr Hbd.
  pose proof (selmer_cylinder_active_count_bound m_sel mulG chi locals active_gens cs Hm Hnd Hsel) as Hcnt.
  assert (HcsR : 0 < INR (length cs)) by (apply lt_0_INR; lia).
  assert (HleR : INR (length cs) <= INR ((Z.to_nat m_sel) ^ (length active_gens))%nat)
    by (apply le_INR; exact Hcnt).
  assert (Hln_le : ln (INR (length cs)) <= ln (INR ((Z.to_nat m_sel) ^ (length active_gens))%nat)).
  { destruct (Rle_lt_or_eq_dec _ _ HleR) as [Hlt | ->];
      [left; apply ln_increasing; lra | right; reflexivity]. }
  rewrite ln_pow_INR in Hln_le by lia.
  replace (INR (Z.to_nat m_sel)) with (IZR m_sel) in Hln_le.
  - lra.
  - rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity.
Qed.

(** Composes all three [P00*] cylinders ([P00V] Selmer + [P00T]/[P00P]/[P00W]
    Arakelov-seesaw Siegel + [P00W] heterodyne-moment Petersson) into a
    complete [GrhGlobalGaps] witness and directly yields the one-sided decay
    bound on [prime_remainder d q X phi_q c_q]. *)
Theorem grh_gaps_of_p00_cylinders :
  forall {G A B : Type}
         (m_sel : Z) (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (active_gens : list G) (cs : list (G -> Z))
         (xs : list A) (ys : list B) (K : A -> B -> R) (f : A -> R) (g : B -> R)
         (facs : list (nat * nat))
         (d : Z) (q X : nat) (phi_q c_q eps C0 m h_main V delta rowDim err_lo err_hi : R),
  (1 <= X)%nat -> 0 <= C0 -> exp (ln (INR X) / 2) <= m ->
  (0 < m_sel)%Z -> (1 <= length cs)%nat ->
  NoDup (map (cocycle_vec m_sel active_gens) cs) ->
  Forall (in_selmer_cylinder m_sel mulG chi locals) cs ->
  err_lo + err_hi <= ln (INR (length cs)) ->
  INR (length active_gens) * ln (IZR m_sel) <= C0 * exp (eps * ln (INR X)) ->
  Forall (fun pe => (1 <= fst pe)%nat) facs ->
  let diag := inner_sum ys (het_lift xs K f) (het_lift xs K f) in
  let off_diag := inner_sum xs f (het_lift_adj ys K g) in
  0 < diag ->
  Rabs (inner_sum ys (het_lift xs K f) g) <= diag / 2 ->
  diag + ad_deg 1 (ad_principal_list 1 facs) <= (V + 2 * delta) / rowDim - h_main + err_lo ->
  (V + 2 * delta) / rowDim <= h_main - m * prime_remainder d q X phi_q c_q + err_hi ->
  GrhGlobalGaps unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                (INR X) eps C0 m h_main V delta rowDim
                (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag /\
  prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X)).
Proof.
  intros G A B m_sel mulG chi locals active_gens cs xs ys K f g facs
         d q X phi_q c_q eps C0 m h_main V delta rowDim err_lo err_hi
         HX HC0 Hm_sc Hm_sel Hcs Hnd Hsel Herr Hbd Hfacs diag off_diag
         Hdiag Hoff Hsiegel Hpet.
  assert (HXR : 0 < INR X) by (apply lt_0_INR; lia).
  assert (Hm_pos : 0 < m) by (pose proof (exp_pos (ln (INR X) / 2)); lra).
  assert (HG : GrhGlobalGaps unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                 (INR X) eps C0 m h_main V delta rowDim
                 (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag).
  { apply mk_grh_global_gaps; [exact HXR | exact HC0 | exact Hm_sc | | |].
    - eapply selmer_cylinder_witnesses_gap1_budget; eassumption.
    - eapply siegel_cyl_of_arakelov_seesaw; [exact Hfacs | exact Hsiegel].
    - eapply petersson_cyl_of_heterodyne_moment;
        [exact Hm_pos | exact Hdiag | exact Hoff | exact Hpet]. }
  split; [exact HG | eapply grh_gaps_imply_prime_remainder_decay; exact HG].
Qed.

(** Unit-frame rebase ([P01_BaseVariantCylinder.bvcyl_unit_frame]) applied to
    [GrhGlobalGaps] at scale [1 < x]: rebasing [lnB := ln x] normalizes
    [sqrt x] to variant coordinate [1/2], [x^eps] to [eps], and the decay
    conclusion [remainder <= C0 * x^(eps - 1/2)] to variant coordinate
    [eps - 1/2] (exact [<->], zero ULP loss). *)
Theorem grh_unit_frame_rebase_iff :
  forall x eps C0 m err_sum remainder,
  1 < x -> 0 < C0 -> 0 < m -> 0 < err_sum -> 0 < remainder ->
  (exp (ln x / 2) <= m <->
   bv_rho (bvcyl_unit_frame x (1 / 2)) <= ln m / ln x) /\
  (err_sum <= C0 * exp (eps * ln x) <->
   (ln err_sum - ln C0) / ln x <= bv_rho (bvcyl_unit_frame x eps)) /\
  (remainder <= C0 * exp ((eps - 1 / 2) * ln x) <->
   (ln remainder - ln C0) / ln x <= bv_rho (bvcyl_unit_frame x (eps - 1 / 2))).
Proof.
  intros x eps C0 m err_sum remainder Hx HC0 Hm Herr Hrem.
  assert (Hln : 0 < ln x) by (rewrite <- ln_1; apply ln_increasing; lra).
  repeat split.
  - intros Hle.
    assert (Hl : ln (exp (ln x / 2)) <= ln m).
    { destruct Hle as [Hlt | ->]; [left; apply ln_increasing; [apply exp_pos | exact Hlt] | right; reflexivity]. }
    rewrite ln_exp in Hl. unfold bvcyl_unit_frame; cbn [bv_rho].
    apply Rmult_le_reg_r with (r := ln x); [exact Hln |].
    replace (ln m / ln x * ln x) with (ln m) by (field; lra). lra.
  - intros Hle. unfold bvcyl_unit_frame in Hle; cbn [bv_rho] in Hle.
    pose proof (Rmult_le_compat_r (ln x) (1 / 2) (ln m / ln x) ltac:(lra) Hle) as Hmul.
    replace (ln m / ln x * ln x) with (ln m) in Hmul by (field; lra).
    assert (He : exp (ln x / 2) <= exp (ln m)).
    { assert (H2 : ln x / 2 <= ln m) by lra.
      destruct H2 as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    rewrite exp_ln in He by exact Hm; exact He.
  - apply (proj1 (bvcyl_unit_frame_scale_le_iff x C0 err_sum eps Hx HC0 Herr)).
  - apply (proj2 (bvcyl_unit_frame_scale_le_iff x C0 err_sum eps Hx HC0 Herr)).
  - apply (proj1 (bvcyl_unit_frame_scale_le_iff x C0 remainder (eps - 1 / 2) Hx HC0 Hrem)).
  - apply (proj2 (bvcyl_unit_frame_scale_le_iff x C0 remainder (eps - 1 / 2) Hx HC0 Hrem)).
Qed.

