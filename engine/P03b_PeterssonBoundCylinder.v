(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03b_PeterssonBoundCylinder.v — Petersson Second-Moment / Spanning
 *   Upper-Covolume Bound Cylinder
 *
 *  Built strictly on [Stdlib] + [P00P_SbpLogHeights] + [P00W_HeterodyneSeesaw] +
 *  [P03a_SiegelBoundCylinder] (zero higher-P imports, zero [vm_compute], zero
 *  [Admitted], zero custom [Axiom]):
 *    1. Diagonal + off-diagonal second-moment spanning witness
 *       [petersson_second_moment_pos]: when [Rabs off_diag <= diag / 2] with
 *       [0 < diag], the second moment [diag + off_diag >= diag / 2 > 0]
 *       (uniform non-vanishing / spanning margin).
 *    2. [PeterssonUpperCyl]: packages the Petersson spanning / derivative
 *       upper covolume shell
 *         [(V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi].
 *    3. [petersson_siegel_collision]: colliding [P03a_SiegelBoundCylinder] with
 *       [P03b_PeterssonBoundCylinder] cancels [h_main] and [(V + 2*delta)/rowDim]
 *       to yield [remainder <= (err_lo + err_hi) / m].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Lia List Reals Lra.
From SBP Require Import N11_GaussianLine N22_HadamardLine P00P_SbpLogHeights
                        P00T_ArakelovDivisor P00W_HeterodyneSeesaw
                        P03a_SiegelBoundCylinder.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. DIAGONAL / OFF-DIAGONAL SECOND-MOMENT SPANNING MARGIN                  *)
(** ========================================================================= *)

Theorem petersson_second_moment_pos : forall diag off_diag,
  0 < diag ->
  Rabs off_diag <= diag / 2 ->
  0 < diag / 2 /\ diag / 2 <= diag + off_diag.
Proof.
  intros diag off_diag Hdiag Hoff.
  unfold Rabs in Hoff. destruct (Rcase_abs off_diag); lra.
Qed.

(** ========================================================================= *)
(** 2. PETERSSON UPPER-COVOLUME BOUND CYLINDER & COLLISION WITH P03a          *)
(** ========================================================================= *)

Record PeterssonUpperCyl
    (h_main V delta rowDim m remainder err_hi diag off_diag : R) : Prop :=
  mk_petersson_upper_cyl {
    puc_m_pos        : 0 < m;
    puc_diag_pos     : 0 < diag;
    puc_off_diag_le  : Rabs off_diag <= diag / 2;
    puc_upper_shell  :
      (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi
  }.

Theorem petersson_cyl_spanning_margin :
  forall h_main V delta rowDim m remainder err_hi diag off_diag,
  PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag off_diag ->
  0 < diag / 2 /\ diag / 2 <= diag + off_diag.
Proof.
  intros h_main V delta rowDim m remainder err_hi diag off_diag P.
  apply petersson_second_moment_pos;
    [exact (puc_diag_pos _ _ _ _ _ _ _ _ _ P)
    | exact (puc_off_diag_le _ _ _ _ _ _ _ _ _ P)].
Qed.

(** Direct collision of [P03a_SiegelBoundCylinder] and
    [P03b_PeterssonBoundCylinder] cancels [h_main] and [(V + 2*delta)/rowDim]. *)
Theorem petersson_siegel_collision :
  forall Place pbase arch_norm pnorm
         h_main V delta rowDim m remainder err_lo err_hi diag off_diag,
  SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo ->
  PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag off_diag ->
  remainder <= (err_lo + err_hi) / m.
Proof.
  intros Place pbase arch_norm pnorm
         h_main V delta rowDim m remainder err_lo err_hi diag off_diag S P.
  pose proof (siegel_cyl_lower_shell _ _ _ _ _ _ _ _ _ S) as Hlo.
  pose proof (puc_m_pos _ _ _ _ _ _ _ _ _ P) as Hm.
  pose proof (puc_upper_shell _ _ _ _ _ _ _ _ _ P) as Hhi.
  assert (Hmr : m * remainder <= err_lo + err_hi) by lra.
  apply (Rmult_le_reg_l m); [exact Hm |].
  unfold Rdiv.
  replace (m * ((err_lo + err_hi) * / m)) with (err_lo + err_hi) by (field; lra).
  exact Hmr.
Qed.

(** ========================================================================= *)
(** 3. P00W HETERODYNE SECOND-MOMENT WITNESS FOR PeterssonUpperCyl            *)
(** ========================================================================= *)

(** Constructs a concrete [PeterssonUpperCyl] witness directly from the
    [P00W_HeterodyneSeesaw] inner product:
      - [diag := <het_lift xs K f, het_lift xs K f>_ys]
      - [off_diag := <f, het_lift_adj ys K g>_xs = <het_lift xs K f, g>_ys]
        (via [heterodyne_seesaw_exact]). *)
Theorem petersson_cyl_of_heterodyne_moment :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R)
         (f : A -> R) (g : B -> R)
         (h_main V delta rowDim m remainder err_hi : R),
  0 < m ->
  let diag := inner_sum ys (het_lift xs K f) (het_lift xs K f) in
  let off_diag := inner_sum xs f (het_lift_adj ys K g) in
  0 < diag ->
  Rabs (inner_sum ys (het_lift xs K f) g) <= diag / 2 ->
  (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi ->
  PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag off_diag.
Proof.
  intros A B xs ys K f g h_main V delta rowDim m remainder err_hi
         Hm diag off_diag Hdiag Hoff Hshell.
  apply mk_petersson_upper_cyl; [exact Hm | exact Hdiag | | exact Hshell].
  unfold off_diag. rewrite <- heterodyne_seesaw_exact. exact Hoff.
Qed.

(** ========================================================================= *)
(** 4. CLOSED PETERSSON BOUND CYLINDER & COLLISION OVER [0, +inf]             *)
(** ========================================================================= *)

(** Closed Petersson second-moment diagonal + off-diagonal two-sided spanning
    sandwich and exact mirror-sign invariance ([off_diag -> - off_diag]) over
    every valid time [tau] in [[0, +inf]]. *)
Theorem petersson_second_moment_ext_pos :
  forall (tau : gauss_time_ext) (xs ys : list R) (f : R -> R) (off_diag : R),
  gt_valid tau ->
  let diag := inner_sum ys (het_lift xs (gauss_het_kernel_ext tau) f)
                           (het_lift xs (gauss_het_kernel_ext tau) f) in
  0 < diag ->
  Rabs off_diag <= diag / 2 ->
  (0 < diag / 2 /\ diag / 2 <= diag + off_diag /\ diag + off_diag <= 3 * diag / 2) /\
  (0 < diag / 2 /\ diag / 2 <= diag - off_diag /\ diag - off_diag <= 3 * diag / 2).
Proof.
  intros tau xs ys f off_diag _ diag Hdiag Hoff.
  unfold Rabs in Hoff. destruct (Rcase_abs off_diag); lra.
Qed.

(** Closed boundary spanning margin at [tau = gt_zero]:
    uses [het_lift_ext_zero_norm_sq] to identify the diagonal with the rank-1
    constant-projection energy [INR (length ys) * (inner_sum xs f (fun _ => 1))^2]. *)
Theorem petersson_zero_boundary_span :
  forall (xs ys : list R) (f : R -> R) (off_diag : R),
  let diag := inner_sum ys (het_lift xs (gauss_het_kernel_ext gt_zero) f)
                           (het_lift xs (gauss_het_kernel_ext gt_zero) f) in
  let bnd := INR (length ys) * (inner_sum xs f (fun _ => 1)) ^ 2 in
  0 < bnd ->
  Rabs off_diag <= diag / 2 ->
  0 < bnd / 2 /\ bnd / 2 <= diag + off_diag /\ diag + off_diag <= 3 * bnd / 2.
Proof.
  intros xs ys f off_diag diag bnd Hbnd Hoff.
  destruct (het_lift_ext_zero_norm_sq xs ys f) as [Hdiag_eq _].
  fold diag in Hdiag_eq. fold bnd in Hdiag_eq.
  rewrite Hdiag_eq in Hoff |- *.
  unfold Rabs in Hoff. destruct (Rcase_abs off_diag); lra.
Qed.

(** Closed boundary spanning margin at [tau = gt_inf]:
    uses [het_lift_ext_inf_norm_sq] on duplicate-free [xs] covering [ys] to
    identify the diagonal with the exact diagonal energy [inner_sum ys f f]. *)
Theorem petersson_inf_boundary_span :
  forall (xs ys : list R) (f : R -> R) (off_diag : R),
  NoDup xs ->
  Forall (fun y => In y xs) ys ->
  let diag := inner_sum ys (het_lift xs (gauss_het_kernel_ext gt_inf) f)
                           (het_lift xs (gauss_het_kernel_ext gt_inf) f) in
  let energy := inner_sum ys f f in
  0 < energy ->
  Rabs off_diag <= energy / 2 ->
  0 < energy / 2 /\ energy / 2 <= diag + off_diag /\ diag + off_diag <= 3 * energy / 2.
Proof.
  intros xs ys f off_diag Hnd Hall diag energy Hpos Hoff.
  destruct (het_lift_ext_inf_norm_sq xs ys f Hnd Hall) as [Hdiag_eq _].
  fold diag in Hdiag_eq. fold energy in Hdiag_eq.
  rewrite Hdiag_eq.
  unfold Rabs in Hoff. destruct (Rcase_abs off_diag); lra.
Qed.

(** Closed Petersson-Siegel collision uniformly across [[0, +inf]]:
    collides [P03a_SiegelBoundCylinder.siegel_cyl_of_arakelov_seesaw_ext] for
    any valid [tau : gauss_time_ext] with [PeterssonUpperCyl]. *)
Theorem petersson_siegel_collision_ext :
  forall (tau : gauss_time_ext) (xs ys : list R) (f : R -> R)
         (facs : list (nat * nat))
         (h_main V delta rowDim m remainder err_lo err_hi diag off_diag : R),
  gt_valid tau ->
  Forall (fun pe => (1 <= fst pe)%nat) facs ->
  inner_sum ys (het_lift xs (gauss_het_kernel_ext tau) f)
               (het_lift xs (gauss_het_kernel_ext tau) f) +
    ad_deg 1 (ad_principal_list 1 facs) <=
    (V + 2 * delta) / rowDim - h_main + err_lo ->
  PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag off_diag ->
  remainder <= (err_lo + err_hi) / m.
Proof.
  intros tau xs ys f facs h_main V delta rowDim m remainder err_lo err_hi
         diag off_diag Hvalid Hfacs Hbd P.
  eapply petersson_siegel_collision; [| exact P].
  exact (siegel_cyl_of_arakelov_seesaw_ext
           tau xs ys f facs h_main V delta rowDim err_lo Hvalid Hfacs Hbd).
Qed.

(** ========================================================================= *)
(** 4. HADAMARD-POINCARE EXACT SECOND-MOMENT & PETERSSON CYLINDER WITNESS     *)
(** ========================================================================= *)

Definition hadamard_poincare_diag (W : nat) : R :=
  IZR (2 ^ Z.of_nat W).

Lemma hadamard_poincare_diag_pos : forall W,
  0 < hadamard_poincare_diag W.
Proof.
  intro W. unfold hadamard_poincare_diag.
  apply IZR_lt.
  apply Z.pow_pos_nonneg; lia.
Qed.

(** [N22_HadamardLine] discrete Poincare basis gives an exact spanning
    second-moment family with [diag = 2^W > 0] and [off_diag = 0]. *)
Theorem hadamard_poincare_petersson_span : forall W xs,
  length xs = Nat.pow 2 W ->
  let diag := hadamard_poincare_diag W in
  0 < diag /\
  (forall m, (m < Nat.pow 2 W)%nat ->
     IZR (dot_Z xs (hadamard_poincare_row W m)) = IZR (nth m (fwht W xs) 0%Z)) /\
  (forall m n, (m < Nat.pow 2 W)%nat -> (n < Nat.pow 2 W)%nat ->
     IZR (dot_Z (hadamard_poincare_row W m) (hadamard_poincare_row W n)) =
     if Nat.eqb m n then diag else 0) /\
  IZR (sum_sq_Z (fwht W xs)) = diag * IZR (sum_sq_Z xs) /\
  (0 < diag / 2 /\ diag / 2 <= diag + 0).
Proof.
  intros W xs Hlen diag.
  pose proof (hadamard_poincare_full_span_parseval W xs Hlen) as [Hrep [Hgram [_ Hpar]]].
  pose proof (hadamard_poincare_diag_pos W) as Hpos.
  unfold diag in *.
  repeat split.
  - exact Hpos.
  - intros m Hm. rewrite Hrep by exact Hm. reflexivity.
  - intros m n Hm Hn. rewrite Hgram by assumption.
    destruct (Nat.eqb m n); reflexivity.
  - rewrite Hpar, mult_IZR. reflexivity.
  - lra.
  - lra.
Qed.

Theorem hadamard_poincare_petersson_upper_cyl :
  forall W h_main V delta rowDim m remainder err_hi,
  0 < m ->
  (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi ->
  PeterssonUpperCyl h_main V delta rowDim m remainder err_hi
                    (hadamard_poincare_diag W) 0.
Proof.
  intros W h_main V delta rowDim m remainder err_hi Hm Hshell.
  pose proof (hadamard_poincare_diag_pos W) as Hpos.
  apply mk_petersson_upper_cyl; try assumption.
  rewrite Rabs_R0. lra.
Qed.

Theorem hadamard_poincare_siegel_collision :
  forall W Place pbase arch_norm pnorm
         h_main V delta rowDim m remainder err_lo err_hi,
  0 < m ->
  SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo ->
  (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi ->
  PeterssonUpperCyl h_main V delta rowDim m remainder err_hi
                    (hadamard_poincare_diag W) 0 /\
  remainder <= (err_lo + err_hi) / m.
Proof.
  intros W Place pbase arch_norm pnorm
         h_main V delta rowDim m remainder err_lo err_hi Hm HS Hshell.
  pose proof (hadamard_poincare_petersson_upper_cyl
                W h_main V delta rowDim m remainder err_hi Hm Hshell) as HP.
  split; [exact HP |].
  exact (petersson_siegel_collision
           Place pbase arch_norm pnorm h_main V delta rowDim m remainder
           err_lo err_hi (hadamard_poincare_diag W) 0 HS HP).
Qed.
