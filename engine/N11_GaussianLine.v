(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N11_GaussianLine.v — The 1D Mirrored Gaussian Kernel Line.
    Pure 1D Gaussian axis `gauss_kernel t x := exp (- PI * t * x * x)`
    on the SBP number lines (`N01_SignMirrorLine` even symmetry `x |-> -x`,
    `N02_RadialLogLine` radial mirror `t |-> / t`):

      1. Kernel & Mirror Symmetries:
         - `gauss_kernel_pos`, `gauss_kernel_nonneg`, `gauss_kernel_0`
         - `gauss_kernel_even`:          `gauss_kernel t (- x) = gauss_kernel t x`
         - `gauss_kernel_scaling`:       `gauss_kernel t (x / sqrt t) = gauss_kernel 1 x`
         - `gauss_kernel_radial_mirror`: `gauss_kernel (/ t) x = gauss_kernel t (x / t)`

      2. Single-Point Super-Exponential & Shifted Decay Bounds:
         - `pow_exp_INR`, `gauss_decay_le_geom`, `gauss_shift_decay_bound`

      3. Exact 1st & 2nd Derivatives (for Fourier ODE & Integration by Parts):
         - `gauss_kernel_deriv`, `gauss_kernel_deriv2`

    Sums, periodization, and Poisson/theta transforms live in `P85g_PoissonTheta.v`.
    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra Lia.
From SBP Require Import N01_SignMirrorLine N02_RadialLogLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GAUSSIAN KERNEL & MIRROR SYMMETRIES                                    *)
(** ========================================================================= *)

Definition gauss_kernel (t x : R) : R :=
  exp (- PI * t * x * x).

Lemma gauss_kernel_pos : forall t x, 0 < gauss_kernel t x.
Proof. intros t x. unfold gauss_kernel. apply exp_pos. Qed.

Lemma gauss_kernel_nonneg : forall t x, 0 <= gauss_kernel t x.
Proof. intros t x. left. apply gauss_kernel_pos. Qed.

Lemma gauss_kernel_0 : forall t, gauss_kernel t 0 = 1.
Proof.
  intros t. unfold gauss_kernel.
  replace (- PI * t * 0 * 0) with 0 by ring. apply exp_0.
Qed.

(** Sign-mirror even symmetry (`N01_SignMirrorLine`: `x |-> -x`). *)
Theorem gauss_kernel_even : forall t x,
  gauss_kernel t (- x) = gauss_kernel t x.
Proof.
  intros t x. unfold gauss_kernel. f_equal; ring.
Qed.

(** Scaling symmetry `g_t(x / sqrt t) = g_1(x)` for `0 < t`. *)
Theorem gauss_kernel_scaling : forall t x,
  0 < t -> gauss_kernel t (x / sqrt t) = gauss_kernel 1 x.
Proof.
  intros t x Ht. unfold gauss_kernel. f_equal.
  assert (Hsq : 0 < sqrt t) by (apply sqrt_lt_R0; exact Ht).
  unfold Rdiv.
  replace (- PI * t * (x * / sqrt t) * (x * / sqrt t))
    with (- PI * (t * (/ sqrt t * / sqrt t)) * x * x) by ring.
  rewrite <- Rinv_mult, sqrt_sqrt by lra.
  field. lra.
Qed.

(** Radial-mirror scaling (`N02_RadialLogLine`: `t |-> / t`). *)
Theorem gauss_kernel_radial_mirror : forall t x,
  0 < t -> gauss_kernel (/ t) x = gauss_kernel t (x / t).
Proof.
  intros t x Ht. unfold gauss_kernel. f_equal. field. lra.
Qed.

(** ========================================================================= *)
(** 2. SUPER-EXPONENTIAL & SHIFTED POINTWISE DECAY BOUNDS                     *)
(** ========================================================================= *)

Lemma pow_exp_INR : forall c k,
  pow (exp c) k = exp (INR k * c).
Proof.
  intros c. induction k as [| m IH]; cbn [pow].
  - cbn [INR]. replace (0 * c) with 0 by ring. symmetry; apply exp_0.
  - rewrite IH, S_INR, <- exp_plus. f_equal; ring.
Qed.

Lemma gauss_decay_le_geom : forall t k,
  0 < t ->
  gauss_kernel t (INR (S k)) <= pow (exp (- PI * t)) (S k).
Proof.
  intros t k Ht. unfold gauss_kernel. rewrite pow_exp_INR.
  assert (Hge : INR (S k) <= INR (S k) * INR (S k)).
  { assert (H1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    nra. }
  pose proof PI_RGT_0.
  assert (Hpit : 0 < PI * t) by nra.
  assert (He : - PI * t * INR (S k) * INR (S k) <= INR (S k) * (- PI * t)) by nra.
  destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

(** Elementary square-sum inequality: `(a + b)^2 <= 2 * (a^2 + b^2)`. *)
Lemma sq_sum_le_2_sum_sq : forall a b : R,
  (a + b) * (a + b) <= 2 * (a * a + b * b).
Proof.
  intros a b. pose proof (Rle_0_sqr (a - b)) as H. unfold Rsqr in H. lra.
Qed.

(** Universal shifted Gaussian decay bound: for any `|y| <= M` and `u >= 0`,
    `gauss_kernel t (y + u) <= exp (PI * t * (M + 1)^2) * exp (- PI * t * u)`. *)
Theorem gauss_shift_decay_bound : forall t y M u,
  0 < t -> 0 <= M -> 0 <= u -> Rabs y <= M ->
  gauss_kernel t (y + u) <= exp (PI * t * (M + 1) * (M + 1)) * exp (- PI * t * u).
Proof.
  intros t y M u Ht HM Hu Hy.
  unfold gauss_kernel. rewrite <- exp_plus.
  assert (Hya : - M <= y <= M) by (unfold Rabs in Hy; destruct (Rcase_abs y); lra).
  assert (Hsum : u + 1 <= (y + u) + (M + 1)) by lra.
  pose proof (sq_sum_le_2_sum_sq (y + u) (M + 1)) as H2sq.
  assert (Hsq : u <= (y + u) * (y + u) + (M + 1) * (M + 1)) by nra.
  pose proof PI_RGT_0.
  assert (Hpit : 0 < PI * t) by nra.
  assert (He : - PI * t * (y + u) * (y + u) <=
               PI * t * (M + 1) * (M + 1) + - PI * t * u) by nra.
  destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

(** ========================================================================= *)
(** 3. EXACT GAUSSIAN 1ST & 2ND DERIVATIVES                                   *)
(** ========================================================================= *)

Theorem gauss_kernel_deriv : forall t x,
  derivable_pt_lim (gauss_kernel t) x (- 2 * PI * t * x * gauss_kernel t x).
Proof.
  intros t x. unfold gauss_kernel.
  assert (Hpoly : derivable_pt_lim (fun u => - PI * t * u * u) x (- 2 * PI * t * x)).
  { assert (Hid : derivable_pt_lim (fun u => u) x 1) by apply derivable_pt_lim_id.
    assert (Hsq : derivable_pt_lim (fun u => u * u) x (1 * x + x * 1))
      by exact (derivable_pt_lim_mult (fun u => u) (fun u => u) x 1 1 Hid Hid).
    assert (Hsc : derivable_pt_lim (fun u => (- PI * t) * (u * u)) x ((- PI * t) * (1 * x + x * 1)))
      by (apply derivable_pt_lim_scal; exact Hsq).
    intros eps Heps. destruct (Hsc eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
    specialize (Hd h Hh Hhd).
    replace ((- PI * t * (x + h) * (x + h) - - PI * t * x * x) / h - - 2 * PI * t * x)
      with (((- PI * t) * ((x + h) * (x + h)) - (- PI * t) * (x * x)) / h - (- PI * t) * (1 * x + x * 1))
      by (field; exact Hh).
    exact Hd. }
  replace (- 2 * PI * t * x * exp (- PI * t * x * x))
    with (exp (- PI * t * x * x) * (- 2 * PI * t * x)) by ring.
  exact (derivable_pt_lim_comp (fun u => - PI * t * u * u) exp x
           (- 2 * PI * t * x) (exp (- PI * t * x * x)) Hpoly (derivable_pt_lim_exp _)).
Qed.

Theorem gauss_kernel_deriv2 : forall t x,
  derivable_pt_lim (fun u => - 2 * PI * t * u * gauss_kernel t u) x
    ((4 * PI * PI * t * t * x * x - 2 * PI * t) * gauss_kernel t x).
Proof.
  intros t x.
  assert (H1 : derivable_pt_lim (fun u => - 2 * PI * t * u) x (- 2 * PI * t)).
  { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
    replace ((- 2 * PI * t * (x + h) - - 2 * PI * t * x) / h - - 2 * PI * t) with 0
      by (field; exact Hh).
    rewrite Rabs_R0; exact Heps. }
  pose proof (gauss_kernel_deriv t x) as H2.
  replace ((4 * PI * PI * t * t * x * x - 2 * PI * t) * gauss_kernel t x)
    with (- 2 * PI * t * gauss_kernel t x +
          (- 2 * PI * t * x) * (- 2 * PI * t * x * gauss_kernel t x)) by ring.
  exact (derivable_pt_lim_mult (fun u => - 2 * PI * t * u) (gauss_kernel t) x _ _ H1 H2).
Qed.

(** ========================================================================= *)
(** 4. CLOSED GAUSSIAN TIME HALF-SPACE `[0, +inf] x R` & BOUNDARY LIMITS      *)
(** ========================================================================= *)

(** Extended Gaussian time parameter closing `(0, +inf)` to `[0, +inf]`. *)
Inductive gauss_time_ext : Type :=
  | gt_zero
  | gt_pos (t : R)
  | gt_inf.

(** Validity predicate on `[0, +inf]`: interior points satisfy `0 < t`. *)
Definition gt_valid (tau : gauss_time_ext) : Prop :=
  match tau with
  | gt_zero  => True
  | gt_pos t => 0 < t
  | gt_inf   => True
  end.

(** Radial time mirror on `[0, +inf]`: swaps `0 <-> +inf` and inverts `t |-> / t`. *)
Definition gt_radial_mirror (tau : gauss_time_ext) : gauss_time_ext :=
  match tau with
  | gt_zero  => gt_inf
  | gt_pos t => gt_pos (/ t)
  | gt_inf   => gt_zero
  end.

(** Closed Gaussian kernel on `[0, +inf] x R`:
    - `gt_zero`: continuous `t -> 0+` limit `exp 0 = 1`,
    - `gt_pos t`: interior kernel `gauss_kernel t x`,
    - `gt_inf`: pointwise `t -> +inf` limit (`1` at `x = 0`, `0` for `x <> 0`). *)
Definition gauss_kernel_ext (tau : gauss_time_ext) (x : R) : R :=
  match tau with
  | gt_zero  => 1
  | gt_pos t => gauss_kernel t x
  | gt_inf   => if Req_EM_T x 0 then 1 else 0
  end.

Theorem gt_radial_mirror_invol : forall tau,
  gt_valid tau -> gt_radial_mirror (gt_radial_mirror tau) = tau.
Proof.
  intros [| t |] Hvalid; simpl in *; try reflexivity.
  f_equal. apply Rinv_inv.
Qed.

Theorem gt_radial_mirror_preserves_valid : forall tau,
  gt_valid tau -> gt_valid (gt_radial_mirror tau).
Proof.
  intros [| t |] Hvalid; simpl in *; try exact I.
  apply Rinv_0_lt_compat. exact Hvalid.
Qed.

Theorem gt_radial_mirror_swaps_endpoints :
  gt_radial_mirror gt_zero = gt_inf /\ gt_radial_mirror gt_inf = gt_zero.
Proof.
  split; reflexivity.
Qed.

Theorem gt_radial_mirror_unique_fixpoint : forall t,
  0 < t -> (gt_radial_mirror (gt_pos t) = gt_pos t <-> t = 1).
Proof.
  intros t Ht. split.
  - intros Heq. injection Heq as Hinv.
    assert (Hsq : t * t = 1).
    { rewrite <- Hinv at 1. field. lra. }
    nra.
  - intros ->. simpl. f_equal. field.
Qed.

Theorem gauss_kernel_ext_bounds : forall tau x,
  gt_valid tau ->
  0 <= gauss_kernel_ext tau x <= 1 /\
  gauss_kernel_ext tau 0 = 1 /\
  gauss_kernel_ext tau (- x) = gauss_kernel_ext tau x /\
  gauss_kernel_ext gt_zero x = 1.
Proof.
  intros [| t |] x Hvalid; simpl in *.
  - repeat split; lra.
  - repeat split.
    + apply gauss_kernel_nonneg.
    + unfold gauss_kernel.
      pose proof PI_RGT_0.
      assert (Hpit : 0 < PI * t) by nra.
      assert (Hle : - PI * t * x * x <= 0) by nra.
      rewrite <- exp_0.
      destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
    + apply gauss_kernel_0.
    + apply gauss_kernel_even.
  - repeat split.
    + destruct (Req_EM_T x 0); lra.
    + destruct (Req_EM_T x 0); lra.
    + destruct (Req_EM_T 0 0) as [_ | Hneq]; [reflexivity | exfalso; apply Hneq; reflexivity].
    + destruct (Req_EM_T (- x) 0) as [Hnx | Hnx];
      destruct (Req_EM_T x 0) as [Hx | Hx]; try reflexivity; exfalso; lra.
Qed.

(** Boundary closure limit as `t -> 0+`: `gauss_kernel t x -> 1`. *)
Theorem gauss_kernel_zero_limit : forall x eps,
  0 < eps ->
  exists delta, 0 < delta /\
    forall t, 0 < t < delta -> Rabs (gauss_kernel t x - 1) < eps.
Proof.
  intros x eps Heps.
  destruct (derivable_pt_lim_exp 0 1 Rlt_0_1) as [d Hd].
  pose proof PI_RGT_0 as Hpi.
  set (denom := PI * x * x + 1).
  assert (Hdenom : 0 < denom) by (unfold denom; nra).
  set (m := Rmin d (eps / 2)).
  assert (Hm : 0 < m).
  { unfold m. apply Rmin_pos; [exact (cond_pos d) | lra]. }
  exists (m / denom). split.
  - apply Rdiv_lt_0_compat; assumption.
  - intros t [Ht Htd]. unfold gauss_kernel.
    set (h := - PI * t * x * x).
    destruct (Req_dec h 0) as [Hh0 | Hhne].
    + rewrite Hh0, exp_0. replace (1 - 1) with 0 by ring.
      rewrite Rabs_R0. exact Heps.
    + assert (Hpit : 0 < PI * t) by nra.
      assert (Habs_h : Rabs h = PI * t * x * x).
      { unfold h. rewrite Rabs_left1; [ring | nra]. }
      assert (Hhm : Rabs h < m).
      { rewrite Habs_h.
        assert (Hmul : t * denom < m).
        { apply Rmult_lt_compat_r with (r := denom) in Htd; [| exact Hdenom].
          unfold Rdiv in Htd. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Htd by lra.
          exact Htd. }
        unfold denom in Hmul. lra. }
      assert (Hhd : Rabs h < d) by (eapply Rlt_le_trans; [exact Hhm | apply Rmin_l]).
      specialize (Hd h Hhne Hhd).
      rewrite Rplus_0_l, exp_0 in Hd.
      assert (Hquot : Rabs ((exp h - 1) / h) < 2).
      { apply Rabs_def2 in Hd. apply Rabs_def1; lra. }
      unfold Rdiv in Hquot. rewrite Rabs_mult, Rabs_inv in Hquot.
      assert (Habs_pos : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hhne).
      apply Rmult_lt_compat_r with (r := Rabs h) in Hquot; [| exact Habs_pos].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hquot by lra.
      assert (Hheps : Rabs h < eps / 2) by (eapply Rlt_le_trans; [exact Hhm | apply Rmin_r]).
      lra.
Qed.

(** Boundary closure limit as `t -> +inf` for `x <> 0`: `gauss_kernel t x -> 0`. *)
Theorem gauss_kernel_inf_limit : forall x eps,
  x <> 0 -> 0 < eps ->
  exists T, 0 < T /\
    forall t, T < t -> Rabs (gauss_kernel t x - 0) < eps.
Proof.
  intros x eps Hx Heps.
  pose proof PI_RGT_0 as Hpi.
  assert (Hx2 : 0 < x * x) by nra.
  assert (Hpix2 : 0 < PI * x * x) by nra.
  exists (/ (eps * (PI * x * x))). split.
  - apply Rinv_0_lt_compat. nra.
  - intros t Ht. unfold gauss_kernel.
    rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
    set (u := PI * t * x * x).
    assert (Hu_gt : / eps < u).
    { unfold u.
      apply Rmult_lt_compat_r with (r := PI * x * x) in Ht; [| exact Hpix2].
      replace (/ (eps * (PI * x * x)) * (PI * x * x)) with (/ eps) in Ht by (field; lra).
      nra. }
    assert (Hu_pos : 0 < u).
    { eapply Rlt_trans; [apply Rinv_0_lt_compat; exact Heps | exact Hu_gt]. }
    assert (Hexp_gt : / eps < exp u).
    { pose proof (exp_ineq1 u ltac:(lra)) as Hineq. lra. }
    replace (- PI * t * x * x) with (- u) by (unfold u; ring).
    rewrite exp_Ropp.
    rewrite <- (Rinv_inv eps).
    apply Rinv_lt_contravar; [| exact Hexp_gt].
    apply Rmult_lt_0_compat; [apply Rinv_0_lt_compat; exact Heps | apply exp_pos].
Qed.
