(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03a_SiegelBoundCylinder.v — Siegel-Weil / Rallis Lower-Height Bound Cylinder
 *
 *  Built strictly on [Stdlib] + [N21_EisensteinLine] + [P00P_SbpLogHeights] +
 *  [P00W_HeterodyneSeesaw] (zero higher-P imports, zero [vm_compute], zero
 *  [Admitted], zero custom [Axiom]):
 *    1. Finite Eisenstein sum positivity [eisenstein_sum_pos] off the [(0, 0)]
 *       SBP sentinel ([N21_EisensteinLine]).
 *    2. Finite heterodyne lift squared-norm non-negativity
 *       [het_lift_norm_sq_nonneg] ([P00W_HeterodyneSeesaw]).
 *    3. [SiegelLowerCyl]: packages the adelic product formula + Siegel-Weil /
 *       Rallis height bound on [1], proving the exact lower radial shell
 *       [siegel_cyl_lower_shell : h_main <= (V + 2 * delta) / rowDim + err_lo].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith List Reals Lra.
From SBP Require Import N11_GaussianLine N21_EisensteinLine P00P_SbpLogHeights
                        P00T_ArakelovDivisor P00W_HeterodyneSeesaw.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. FINITE EISENSTEIN POSITIVITY & HETERODYNE LIFT NORM                    *)
(** ========================================================================= *)

Fixpoint eisenstein_finite_sum (s x y : R) (pts : list (Z * Z)) : R :=
  match pts with
  | [] => 0
  | (m, n) :: rest => eisenstein_term s x y m n + eisenstein_finite_sum s x y rest
  end.

Theorem eisenstein_finite_sum_nonneg : forall s x y pts,
  0 < y ->
  Forall (fun p => fst p <> 0%Z \/ snd p <> 0%Z) pts ->
  0 <= eisenstein_finite_sum s x y pts.
Proof.
  intros s x y pts Hy Hall.
  induction Hall as [| [m n] rest Hmn Hrest IH]; simpl; [lra |].
  pose proof (eisenstein_term_pos s x y m n Hy Hmn). lra.
Qed.

Theorem het_lift_norm_sq_nonneg : forall {A B : Type}
    (xs : list A) (ys : list B) (K : A -> B -> R) (f : A -> R),
  0 <= inner_sum ys (het_lift xs K f) (het_lift xs K f).
Proof.
  intros A B xs ys K f.
  induction ys as [| y rest IH]; simpl; [lra |].
  pose proof (Rle_0_sqr (het_lift xs K f y)) as Hsq.
  unfold Rsqr in Hsq. lra.
Qed.

(** ========================================================================= *)
(** 2. SIEGEL-WEIL / RALLIS LOWER-HEIGHT BOUND CYLINDER                       *)
(** ========================================================================= *)

Record SiegelLowerCyl
    (Place : Type) (pbase : Place -> R)
    (arch_norm : R -> R) (pnorm : Place -> R -> R)
    (h_main V delta rowDim err_lo : R) : Prop :=
  mk_siegel_lower_cyl {
    slc_arch_pos : forall H, H <> 0 -> 0 < arch_norm H;
    slc_prod_formula : forall H, H <> 0 ->
      exists T : list Place,
        (forall p, In p T -> 0 < pnorm p H) /\
        ln (arch_norm H) + Rsum (map (fun p => ln (pnorm p H)) T) = 0;
    slc_height_one :
      sbp_height_le Place pbase arch_norm pnorm
        ((V + 2 * delta) / rowDim - h_main + err_lo) (fun _ => 1)
  }.

(** The Siegel-Weil / Rallis lower-height cylinder yields the exact lower
    radial shell via [P00P_SbpLogHeights.sbp_height_nonneg_of_one]. *)
Theorem siegel_cyl_lower_shell :
  forall Place pbase arch_norm pnorm h_main V delta rowDim err_lo,
  SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo ->
  h_main <= (V + 2 * delta) / rowDim + err_lo.
Proof.
  intros Place pbase arch_norm pnorm h_main V delta rowDim err_lo S.
  pose proof (sbp_height_nonneg_of_one Place pbase arch_norm pnorm
                (slc_arch_pos _ _ _ _ _ _ _ _ _ S)
                (slc_prod_formula _ _ _ _ _ _ _ _ _ S)
                ((V + 2 * delta) / rowDim - h_main + err_lo)
                (slc_height_one _ _ _ _ _ _ _ _ _ S)) as Hnn.
  lra.
Qed.

(** ========================================================================= *)
(** 3. P00T + P00W + P00P CYLINDER WITNESS FOR SiegelLowerCyl                 *)
(** ========================================================================= *)

(** Constructs a concrete [SiegelLowerCyl] witness directly from:
    - [P00T_ArakelovDivisor.arakelov_product_formula] on [facs], and
    - [P00W_HeterodyneSeesaw] squared lift norm
      [inner_sum ys (het_lift xs K f) (het_lift xs K f) >= 0]. *)
Theorem siegel_cyl_of_arakelov_seesaw :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R) (f : A -> R)
         (facs : list (nat * nat)) (h_main V delta rowDim err_lo : R),
  Forall (fun pe => (1 <= fst pe)%nat) facs ->
  inner_sum ys (het_lift xs K f) (het_lift xs K f) +
    ad_deg 1 (ad_principal_list 1 facs) <=
    (V + 2 * delta) / rowDim - h_main + err_lo ->
  SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                 h_main V delta rowDim err_lo.
Proof.
  intros A B xs ys K f facs h_main V delta rowDim err_lo Hfacs Hbd.
  rewrite (arakelov_product_formula 1 facs ltac:(lra) Hfacs) in Hbd.
  pose proof (het_lift_norm_sq_nonneg xs ys K f) as Hnorm.
  apply mk_siegel_lower_cyl.
  - intros H Hnz. apply Rabs_pos_lt; exact Hnz.
  - intros H Hnz. exists [tt]. split.
    + intros p _. apply Rinv_0_lt_compat, Rabs_pos_lt; exact Hnz.
    + simpl. rewrite ln_Rinv by (apply Rabs_pos_lt; exact Hnz). ring.
  - exists 1, 0, (fun _ => 0). repeat split.
    + lra.
    + intros _. lra.
    + rewrite cval_exp_0_1, exp_0, Rabs_R1. lra.
    + intros _. rewrite Rmult_1_l, Rabs_R1, Rinv_1, Rmult_0_l, cval_exp_0_1, exp_0. lra.
    + intros T.
      assert (Hsum0 : forall T' : list unit,
                Rsum (map (fun _ : unit => 0 * ln (exp 1)) T') = 0).
      { intros T'. induction T' as [| u0 rest IH]; simpl; [reflexivity | rewrite IH; ring]. }
      rewrite Hsum0. lra.
Qed.

(** ========================================================================= *)
(** 4. CLOSED SIEGEL-WEIL / RALLIS BOUND CYLINDER OVER H_bar AND [0, +inf]    *)
(** ========================================================================= *)

(** Closed heterodyne lift squared-norm non-negativity and self-adjoint
    seesaw identity across the full closed Gaussian time line [0, +inf]. *)
Theorem het_lift_ext_norm_sq_nonneg :
  forall (tau : gauss_time_ext) (xs ys : list R) (f : R -> R),
  gt_valid tau ->
  0 <= inner_sum ys (het_lift xs (gauss_het_kernel_ext tau) f)
                    (het_lift xs (gauss_het_kernel_ext tau) f) /\
  inner_sum ys (het_lift xs (gauss_het_kernel_ext tau) f)
               (het_lift xs (gauss_het_kernel_ext tau) f) =
  inner_sum xs f
    (het_lift ys (gauss_het_kernel_ext tau)
       (het_lift xs (gauss_het_kernel_ext tau) f)).
Proof.
  intros tau xs ys f Hvalid. split.
  - apply het_lift_norm_sq_nonneg.
  - apply gauss_het_seesaw_ext_self_adj; exact Hvalid.
Qed.

(** Boundary characterization at [tau = gt_zero]: rank-1 constant-projection
    bound [INR (length ys) * (inner_sum xs f (fun _ => 1))^2 >= 0]. *)
Theorem het_lift_ext_zero_norm_sq :
  forall (xs ys : list R) (f : R -> R),
  inner_sum ys (het_lift xs (gauss_het_kernel_ext gt_zero) f)
               (het_lift xs (gauss_het_kernel_ext gt_zero) f) =
  INR (length ys) * (inner_sum xs f (fun _ => 1)) ^ 2 /\
  0 <= INR (length ys) * (inner_sum xs f (fun _ => 1)) ^ 2.
Proof.
  intros xs ys f. split.
  - induction ys as [| y rest IH].
    + simpl. ring.
    + simpl (inner_sum (y :: rest) _ _).
      rewrite gauss_het_lift_zero_const, IH.
      simpl length. rewrite S_INR. ring.
  - pose proof (pos_INR (length ys)). simpl. nra.
Qed.

(** Boundary characterization at [tau = gt_inf]: exact diagonal energy
    [inner_sum ys f f >= 0] on duplicate-free [xs] covering [ys]. *)
Theorem het_lift_ext_inf_norm_sq :
  forall (xs ys : list R) (f : R -> R),
  NoDup xs ->
  Forall (fun y => In y xs) ys ->
  inner_sum ys (het_lift xs (gauss_het_kernel_ext gt_inf) f)
               (het_lift xs (gauss_het_kernel_ext gt_inf) f) =
  inner_sum ys f f /\
  0 <= inner_sum ys f f.
Proof.
  intros xs ys f Hnd Hall.
  induction Hall as [| y rest Hy Hrest [IHeq IHnn]]; simpl.
  - split; [reflexivity | lra].
  - rewrite (gauss_het_lift_inf_diag xs f y Hnd Hy), IHeq.
    split; [reflexivity |].
    pose proof (Rle_0_sqr (f y)) as Hsq. unfold Rsqr in Hsq. lra.
Qed.

(** Closed Siegel-Weil / Rallis cylinder witness over every [tau] in [[0, +inf]]. *)
Theorem siegel_cyl_of_arakelov_seesaw_ext :
  forall (tau : gauss_time_ext) (xs ys : list R) (f : R -> R)
         (facs : list (nat * nat)) (h_main V delta rowDim err_lo : R),
  gt_valid tau ->
  Forall (fun pe => (1 <= fst pe)%nat) facs ->
  inner_sum ys (het_lift xs (gauss_het_kernel_ext tau) f)
               (het_lift xs (gauss_het_kernel_ext tau) f) +
    ad_deg 1 (ad_principal_list 1 facs) <=
    (V + 2 * delta) / rowDim - h_main + err_lo ->
  SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                 h_main V delta rowDim err_lo.
Proof.
  intros tau xs ys f facs h_main V delta rowDim err_lo _ Hfacs Hbd.
  eapply siegel_cyl_of_arakelov_seesaw; [exact Hfacs | exact Hbd].
Qed.

(** Cusp-closed finite Eisenstein sum over [H_bar = H U {inf} U Q]:
    matches [eisenstein_finite_sum] on interior points [uhp_int x y] and
    vanishes on boundary cusps [uhp_inf] and [uhp_cusp p q]. *)
Definition eisenstein_sum_ext (s : R) (z : uhp_ext) (pairs : list (Z * Z)) : R :=
  match z with
  | uhp_int x y  => eisenstein_finite_sum s x y pairs
  | uhp_inf      => 0
  | uhp_cusp _ _ => 0
  end.

Theorem eisenstein_sum_ext_nonneg : forall s z pairs,
  uhp_valid z ->
  Forall (fun p => fst p <> 0%Z \/ snd p <> 0%Z) pairs ->
  0 <= eisenstein_sum_ext s z pairs.
Proof.
  intros s [x y | | p q] pairs Hz Hall; simpl in *.
  - apply eisenstein_finite_sum_nonneg; assumption.
  - lra.
  - lra.
Qed.

Theorem eisenstein_sum_ext_T_invar : forall s z pairs,
  eisenstein_sum_ext s (uhp_T z) pairs =
  eisenstein_sum_ext s z (map (fun p => (fst p, (fst p + snd p)%Z)) pairs).
Proof.
  intros s [x y | | p q] pairs; simpl.
  - induction pairs as [| [m n] rest IH]; simpl; [reflexivity |].
    rewrite eisenstein_term_T_invar, IH. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** Every rational boundary cusp [uhp_cusp p q] ([q <> 0]) on the closed
    Siegel cylinder reduces to [uhp_inf] in finitely many modular steps and
    shares its vanishing boundary Eisenstein value. *)
Theorem eisenstein_cusp_orbit_to_inf : forall s p q pairs,
  q <> 0%Z ->
  uhp_mod_orbit (uhp_cusp p q) uhp_inf /\
  eisenstein_sum_ext s (uhp_cusp p q) pairs = eisenstein_sum_ext s uhp_inf pairs.
Proof.
  intros s p q pairs Hq. split.
  - apply uhp_cusp_reduces_to_inf; exact Hq.
  - reflexivity.
Qed.
