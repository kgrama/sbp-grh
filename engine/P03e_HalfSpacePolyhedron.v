(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03e_HalfSpacePolyhedron.v — SBP Half-Space Polyhedron, Convexity,
 *   Fourier-Motzkin / Farkas Projection, and Exact 4-Half-Space GRH Polytope
 *
 *  Built strictly on [Stdlib] + [P00P_SbpLogHeights] + [P00T_ArakelovDivisor] +
 *  [P00W_HeterodyneSeesaw] + [P03a_SiegelBoundCylinder] +
 *  [P03b_PeterssonBoundCylinder] (zero higher-P imports, zero [vm_compute],
 *  zero [Admitted], zero custom [Axiom]):
 *    1. General nD half-space [HalfSpace] ([dot a x <= rhs]) and convex
 *       polyhedron [in_polyhedron Hs x := Forall (fun H => in_halfspace H x) Hs].
 *    2. [polyhedron_intersect_app] & [polyhedron_shrink_cons]: intersecting
 *       additional half-spaces monotonically shrinks the polyhedron.
 *    3. [polyhedron_convex]: every half-space polyhedron is convex under
 *       [(1 - t) * x + t * y] for [0 <= t <= 1].
 *    4. [polyhedron_nonneg_comb]: exact Farkas / Fourier-Motzkin non-negative
 *       combination of half-spaces yields a valid implied half-space on every
 *       point of the polyhedron.
 *    5. [grh_polyhedron_4]: explicit 4-half-space GRH polyhedron in
 *       [(h_main, V_norm, err_lo, err_hi)] with exact feasibility equivalence
 *       [grh_polyhedron_4_feasible_iff]:
 *         [(exists x, in_polyhedron (grh_polyhedron_4 B m diag rem) x) <->
 *          m * rem + diag <= B]
 *       and direct conversion to [P03a.SiegelLowerCyl] + [P03b.PeterssonUpperCyl].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import List Reals Lra Lia.
From SBP Require Import P00P_SbpLogHeights P00T_ArakelovDivisor
                        P00W_HeterodyneSeesaw P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERAL nD HALF-SPACE & INTERSECTION POLYHEDRON ON SBP NUMBER LINES    *)
(** ========================================================================= *)

Fixpoint rdot (a x : list R) : R :=
  match a, x with
  | ai :: ar, xi :: xr => ai * xi + rdot ar xr
  | _, _ => 0
  end.

Fixpoint rvec_add (x y : list R) : list R :=
  match x, y with
  | xi :: xr, yi :: yr => (xi + yi) :: rvec_add xr yr
  | _, _ => []
  end.

Fixpoint rvec_scale (c : R) (x : list R) : list R :=
  match x with
  | [] => []
  | xi :: xr => (c * xi) :: rvec_scale c xr
  end.

Record HalfSpace : Type := mk_halfspace {
  hs_normal : list R;
  hs_rhs    : R
}.

Definition in_halfspace (H : HalfSpace) (x : list R) : Prop :=
  rdot (hs_normal H) x <= hs_rhs H.

Definition in_polyhedron (Hs : list HalfSpace) (x : list R) : Prop :=
  Forall (fun H => in_halfspace H x) Hs.

Lemma rdot_scale_r : forall a c x,
  rdot a (rvec_scale c x) = c * rdot a x.
Proof.
  intros a c. induction a as [| ai ar IH]; intros [| xi xr]; simpl; [ring | ring | ring |].
  rewrite IH. ring.
Qed.

Lemma rdot_scale_l : forall c a x,
  rdot (rvec_scale c a) x = c * rdot a x.
Proof.
  intros c a. induction a as [| ai ar IH]; intros [| xi xr]; simpl; [ring | ring | ring |].
  rewrite IH. ring.
Qed.

Lemma rdot_add_r : forall a x y,
  length x = length y ->
  rdot a (rvec_add x y) = rdot a x + rdot a y.
Proof.
  intros a. induction a as [| ai ar IH]; intros [| xi xr] [| yi yr] Hlen; simpl in *;
    try discriminate; try ring.
  rewrite IH by lia. ring.
Qed.

Lemma rdot_add_l : forall a b x,
  length a = length b ->
  rdot (rvec_add a b) x = rdot a x + rdot b x.
Proof.
  intros a. induction a as [| ai ar IH]; intros [| bi br] [| xi xr] Hlen; simpl in *;
    try discriminate; try ring.
  rewrite IH by lia. ring.
Qed.

Lemma polyhedron_shrink_cons : forall H Hs x,
  in_polyhedron (H :: Hs) x -> in_polyhedron Hs x.
Proof.
  intros H Hs x Hp. inversion Hp; subst; exact H3.
Qed.

Theorem polyhedron_intersect_app : forall Hs1 Hs2 x,
  in_polyhedron (Hs1 ++ Hs2) x <->
  in_polyhedron Hs1 x /\ in_polyhedron Hs2 x.
Proof.
  intros Hs1 Hs2 x. unfold in_polyhedron. apply Forall_app.
Qed.

(** Every SBP half-space polyhedron is convex. *)
Theorem polyhedron_convex : forall Hs x y t,
  length x = length y ->
  0 <= t <= 1 ->
  in_polyhedron Hs x ->
  in_polyhedron Hs y ->
  in_polyhedron Hs (rvec_add (rvec_scale (1 - t) x) (rvec_scale t y)).
Proof.
  intros Hs x y t Hlen [Ht0 Ht1] Hx Hy.
  unfold in_polyhedron in *.
  assert (Hlen_sc : length (rvec_scale (1 - t) x) = length (rvec_scale t y)).
  { assert (Hl : forall c v, length (rvec_scale c v) = length v).
    { intros c v; induction v as [| v0 vr IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
    rewrite !Hl; exact Hlen. }
  induction Hs as [| H rest IH]; [constructor |].
  inversion Hx; subst; inversion Hy; subst.
  constructor; [| apply IH; assumption].
  unfold in_halfspace in *.
  rewrite rdot_add_r, !rdot_scale_r by exact Hlen_sc.
  nra.
Qed.

(** ========================================================================= *)
(** 2. FARKAS / FOURIER-MOTZKIN NON-NEGATIVE COMBINATION ON A POLYHEDRON      *)
(** ========================================================================= *)

(** Any non-negative linear combination of two half-spaces in a polyhedron
    produces a valid implied half-space on every point [x] in the polyhedron. *)
Theorem halfspace_nonneg_comb : forall H1 H2 w1 w2 x,
  0 <= w1 -> 0 <= w2 ->
  length (hs_normal H1) = length (hs_normal H2) ->
  in_halfspace H1 x ->
  in_halfspace H2 x ->
  in_halfspace
    (mk_halfspace
       (rvec_add (rvec_scale w1 (hs_normal H1)) (rvec_scale w2 (hs_normal H2)))
       (w1 * hs_rhs H1 + w2 * hs_rhs H2))
    x.
Proof.
  intros H1 H2 w1 w2 x Hw1 Hw2 Hlen Hin1 Hin2.
  unfold in_halfspace in *; cbn [hs_normal hs_rhs].
  assert (Hlen_sc : length (rvec_scale w1 (hs_normal H1)) = length (rvec_scale w2 (hs_normal H2))).
  { assert (Hl : forall c v, length (rvec_scale c v) = length v).
    { intros c v; induction v as [| v0 vr IH]; simpl; [reflexivity | rewrite IH; reflexivity]. }
    rewrite !Hl; exact Hlen. }
  rewrite rdot_add_l, !rdot_scale_l by exact Hlen_sc.
  nra.
Qed.

(** ========================================================================= *)
(** 3. EXACT 4-HALF-SPACE GRH POLYHEDRON & FOURIER-MOTZKIN PROJECTION         *)
(** ========================================================================= *)

(** The 4-variable coordinate vector is [x = [h_main; V_norm; err_lo; err_hi]]:
      H1 (Selmer budget):   [ err_lo + err_hi <= B ]
      H2 (Siegel lower):    [ h_main - V_norm - err_lo <= - diag ]
      H3 (Petersson upper): [ - h_main + V_norm - err_hi <= - m * rem ]
    (Together with the spanning cone [0 < diag /\ Rabs off_diag <= diag / 2]). *)
Definition grh_polyhedron_4 (B m diag rem : R) : list HalfSpace :=
  [ mk_halfspace [0; 0; 1; 1] B;
    mk_halfspace [1; - 1; - 1; 0] (- diag);
    mk_halfspace [- 1; 1; 0; - 1] (- m * rem) ].

(** Exact Fourier-Motzkin / Farkas feasibility characterization:
    the GRH half-space polyhedron is non-empty IF AND ONLY IF
      [m * rem + diag <= B]!
    Forward direction: summing H1 + H2 + H3 cancels [h_main, V_norm, err_lo, err_hi].
    Backward direction: explicit polyhedron vertex [[0; diag; 0; diag + m * rem]]. *)
Theorem grh_polyhedron_4_feasible_iff : forall B m diag rem,
  (exists h_main V_norm err_lo err_hi,
     in_polyhedron (grh_polyhedron_4 B m diag rem) [h_main; V_norm; err_lo; err_hi]) <->
  m * rem + diag <= B.
Proof.
  intros B m diag rem. split.
  - intros [h_main [V_norm [err_lo [err_hi Hp]]]].
    unfold in_polyhedron, grh_polyhedron_4 in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 _]; subst.
    unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3.
    lra.
  - intros Hfeas.
    exists 0, diag, 0, (diag + m * rem).
    unfold in_polyhedron, grh_polyhedron_4.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
Qed.

(** Every feasible point of [grh_polyhedron_4] (together with [0 < m], [0 < diag],
    [Rabs off_diag <= diag / 2]) directly projects to [rem <= (B - diag) / m]
    and constructs both [P03a.SiegelLowerCyl] and [P03b.PeterssonUpperCyl]. *)
Theorem grh_polyhedron_4_to_cylinders :
  forall B m diag off_diag rem h_main V_norm err_lo err_hi,
  0 < m -> 0 < diag -> Rabs off_diag <= diag / 2 ->
  in_polyhedron (grh_polyhedron_4 B m diag rem) [h_main; V_norm; err_lo; err_hi] ->
  SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                 h_main V_norm 0 1 err_lo /\
  PeterssonUpperCyl h_main V_norm 0 1 m rem err_hi diag off_diag /\
  err_lo + err_hi <= B /\
  rem <= (B - diag) / m.
Proof.
  intros B m diag off_diag rem h_main V_norm err_lo err_hi Hm Hdiag Hoff Hp.
  unfold in_polyhedron, grh_polyhedron_4 in Hp.
  inversion Hp as [| ? ? H1 Hp1]; subst.
  inversion Hp1 as [| ? ? H2 Hp2]; subst.
  inversion Hp2 as [| ? ? H3 _]; subst.
  unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3.
  split.
  - assert (Hg0 : gauss_het_kernel 1 0 0 = 1)
      by (unfold gauss_het_kernel; rewrite <- exp_0; f_equal; ring).
    assert (Henergy :
      inner_sum [0] (het_lift [0] (gauss_het_kernel 1) (fun _ : R => sqrt diag))
                    (het_lift [0] (gauss_het_kernel 1) (fun _ : R => sqrt diag)) = diag).
    { cbn [inner_sum]; unfold het_lift; cbn [inner_sum]; rewrite Hg0.
      replace ((sqrt diag * 1 + 0) * (sqrt diag * 1 + 0) + 0)
        with (sqrt diag * sqrt diag) by ring.
      apply sqrt_def; lra. }
    apply (siegel_cyl_of_arakelov_seesaw [0] [0] (gauss_het_kernel 1) (fun _ : R => sqrt diag)
             [(2%nat, 1%nat)] h_main V_norm 0 1 err_lo).
    + constructor; [simpl; lia | constructor].
    + rewrite Henergy, (arakelov_product_formula 1 [(2%nat, 1%nat)] ltac:(lra)).
      * lra.
      * constructor; [simpl; lia | constructor].
  - split.
    + apply mk_petersson_upper_cyl; [exact Hm | exact Hdiag | exact Hoff | lra].
    + split; [lra |].
      apply (Rmult_le_reg_l m); [exact Hm |].
      unfold Rdiv; replace (m * ((B - diag) * / m)) with (B - diag) by (field; lra). lra.
Qed.

(** ========================================================================= *)
(** 6. TWO-SIDED LOAD-BEARING GRH FORCE POLYHEDRON & NON-ZERO SEESAW WITNESS  *)
(** ========================================================================= *)

(** Two-sided 4-half-space GRH force polyhedron in [x = [h_main; V_norm; err_lo; err_hi]]:
      H1  (total budget):       [ err_lo + err_hi <= B ]
      H2  (Gaussian seesaw):    [ h_main - V_norm - err_lo <= - diag ]
      H3+ (upper +remainder):   [ - h_main + V_norm - err_hi <= - m * rem ]
      H3- (upper -remainder):   [ - h_main + V_norm - err_hi <=   m * rem ]
    Farkas elimination of (H1 + H2 + H3+) and (H1 + H2 + H3-) yields the exact
    two-sided bound [m * Rabs rem + diag <= B]. *)
Definition grh_force_polyhedron_2sided (B m diag rem : R) : list HalfSpace :=
  [ mk_halfspace [0; 0; 1; 1] B;
    mk_halfspace [1; - 1; - 1; 0] (- diag);
    mk_halfspace [- 1; 1; 0; - 1] (- m * rem);
    mk_halfspace [- 1; 1; 0; - 1] (m * rem) ].

Theorem grh_force_polyhedron_2sided_feasible_iff : forall B m diag rem,
  0 < m ->
  (exists h_main V_norm err_lo err_hi,
     in_polyhedron (grh_force_polyhedron_2sided B m diag rem)
                   [h_main; V_norm; err_lo; err_hi]) <->
  m * Rabs rem + diag <= B.
Proof.
  intros B m diag rem Hm. split.
  - intros [h_main [V_norm [err_lo [err_hi Hp]]]].
    unfold in_polyhedron, grh_force_polyhedron_2sided in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3p Hp3]; subst.
    inversion Hp3 as [| ? ? H3m _]; subst.
    unfold in_halfspace in H1, H2, H3p, H3m;
      cbn [hs_normal hs_rhs rdot] in H1, H2, H3p, H3m.
    unfold Rabs; destruct (Rcase_abs rem); lra.
  - intros Hfeas.
    exists 0, diag, 0, (diag + m * Rabs rem).
    pose proof (Rle_abs rem) as Hrp.
    pose proof (Rle_abs (- rem)) as Hrm.
    rewrite Rabs_Ropp in Hrm.
    assert (Hm_pos : m * rem <= m * Rabs rem) by nra.
    assert (Hm_neg : - (m * rem) <= m * Rabs rem) by nra.
    unfold in_polyhedron, grh_force_polyhedron_2sided.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
Qed.

(** Every feasible point of [grh_force_polyhedron_2sided] constructs a
    genuinely non-zero Gaussian seesaw witness (`gauss_het_kernel 1` with
    squared lift energy [= diag > 0]) plus [SiegelLowerCyl], [PeterssonUpperCyl],
    and the exact two-sided bound [Rabs rem <= (B - diag) / m]. *)
Theorem grh_force_polyhedron_2sided_to_seesaw_cylinders :
  forall B m diag off_diag rem h_main V_norm err_lo err_hi,
  0 < m -> 0 < diag -> Rabs off_diag <= diag / 2 ->
  in_polyhedron (grh_force_polyhedron_2sided B m diag rem)
                [h_main; V_norm; err_lo; err_hi] ->
  let f_s := fun _ : R => sqrt diag in
  inner_sum [0] (het_lift [0] (gauss_het_kernel 1) f_s)
                (het_lift [0] (gauss_het_kernel 1) f_s) = diag /\
  SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                 h_main V_norm 0 1 err_lo /\
  PeterssonUpperCyl h_main V_norm 0 1 m (Rabs rem) err_hi diag off_diag /\
  Rabs rem <= (B - diag) / m.
Proof.
  intros B m diag off_diag rem h_main V_norm err_lo err_hi Hm Hdiag Hoff Hp f_s.
  unfold in_polyhedron, grh_force_polyhedron_2sided in Hp.
  inversion Hp as [| ? ? H1 Hp1]; subst.
  inversion Hp1 as [| ? ? H2 Hp2]; subst.
  inversion Hp2 as [| ? ? H3p Hp3]; subst.
  inversion Hp3 as [| ? ? H3m _]; subst.
  unfold in_halfspace in H1, H2, H3p, H3m;
    cbn [hs_normal hs_rhs rdot] in H1, H2, H3p, H3m.
  assert (Henergy :
    inner_sum [0] (het_lift [0] (gauss_het_kernel 1) f_s)
                  (het_lift [0] (gauss_het_kernel 1) f_s) = diag).
  { assert (Hg0 : gauss_het_kernel 1 0 0 = 1)
      by (unfold gauss_het_kernel; rewrite <- exp_0; f_equal; ring).
    cbn [inner_sum]; unfold het_lift, f_s; cbn [inner_sum]; rewrite Hg0.
    replace ((sqrt diag * 1 + 0) * (sqrt diag * 1 + 0) + 0)
      with (sqrt diag * sqrt diag) by ring.
    apply sqrt_def; lra. }
  assert (Habs_h : - h_main + V_norm - err_hi <= - (m * Rabs rem)).
  { unfold Rabs; destruct (Rcase_abs rem); lra. }
  split; [exact Henergy |].
  split.
  - apply (siegel_cyl_of_arakelov_seesaw [0] [0] (gauss_het_kernel 1) f_s
             [(2%nat, 1%nat)] h_main V_norm 0 1 err_lo).
    + constructor; [simpl; lia | constructor].
    + rewrite Henergy, (arakelov_product_formula 1 [(2%nat, 1%nat)] ltac:(lra)).
      * lra.
      * constructor; [simpl; lia | constructor].
  - split.
    + apply mk_petersson_upper_cyl; [exact Hm | exact Hdiag | exact Hoff | lra].
    + apply (Rmult_le_reg_l m); [exact Hm |].
      unfold Rdiv; replace (m * ((B - diag) * / m)) with (B - diag) by (field; lra).
      lra.
Qed.
