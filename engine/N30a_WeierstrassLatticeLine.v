(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N30a_WeierstrassLatticeLine.v — Pure 1D/N-Series Weierstrass Orthogonal Triads
 *   and General d-Dimensional Lattice Intercepts.
 *
 *  Extends [N30_EllipticLine] with:
 *    1. 3D orthogonal Weierstrass curve triads on coordinate planes (xy, yz, xz)
 *       and shifted planes through P0 = (x0, y0, z0), with exact tangent dot-product
 *       characterization ([weierstrass_triad_ortho_iff]).
 *    2. Family A (critical-point orthonormal triad at arbitrary P0, including the
 *       concrete smooth unit triad at (1, 1, 1) with y^2 = x^3 - 3x + 3, Delta = -2160)
 *       and Family B (unique smooth triple intercept on xy/yz/xz at (0, 0, 0),
 *       forcing B_i = 0 and j = 1728 on all three curves).
 *    3. General d-dimensional lattice Lambda = M Z^d (d >= 2) modeled by a cyclic
 *       chain of d Weierstrass curves pulled back by M^{-1}(x - p):
 *         - common intercept at p with physical tangent vectors A_k v_{k+1},
 *         - Gram-matrix inner products and orthogonality iff G = M^T M is diagonal,
 *         - exact 2-torsion axis intercepts at p +/- v_k generating Lambda,
 *         - exact SBP weight-(2,3) rebase invariance ([ec_rebase]).
 *    4. Intrinsic 2D face Bravais classification: square (j = 1728), hexagonal
 *       (j = 0), rectangular (three real distinct roots => Delta > 0), and
 *       rhombic/centered (Delta < 0).
 *
 *  Strictly 1D N-series layer (ZERO P00H+ / P01+ / P85+ / P87+ / P108+ / P200+ imports,
 *  zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Reals Lra Lia.
From SBP Require Import N30_EllipticLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. 3D VECTORS & ORTHOGONAL WEIERSTRASS TRIAD TANGENT CHARACTERIZATION     *)
(** ========================================================================= *)

Definition Vec3 : Type := (R * R * R)%type.

Definition v3_x (v : Vec3) : R := fst (fst v).
Definition v3_y (v : Vec3) : R := snd (fst v).
Definition v3_z (v : Vec3) : R := snd v.

Definition v3_dot (u v : Vec3) : R :=
  v3_x u * v3_x v + v3_y u * v3_y v + v3_z u * v3_z v.

Definition v3_norm2 (v : Vec3) : R := v3_dot v v.

Definition v3_ortho (u v : Vec3) : Prop := v3_dot u v = 0.

(** Three Weierstrass elliptic curves in the planes z = z0 (xy), x = x0 (yz),
    and y = y0 (xz). *)
Definition on_E_xy (E1 : EllipticCurveR) (z0 : R) (P : Vec3) : Prop :=
  v3_z P = z0 /\ ec_on_curve E1 (ECAff (v3_x P) (v3_y P)).

Definition on_E_yz (E2 : EllipticCurveR) (x0 : R) (P : Vec3) : Prop :=
  v3_x P = x0 /\ ec_on_curve E2 (ECAff (v3_y P) (v3_z P)).

Definition on_E_xz (E3 : EllipticCurveR) (y0 : R) (P : Vec3) : Prop :=
  v3_y P = y0 /\ ec_on_curve E3 (ECAff (v3_z P) (v3_x P)).

(** Implicit tangent vectors of E_xy, E_yz, E_xz at P0 = (x0, y0, z0):
      2y dy = (3x^2 + A1) dx  =>  T_xy = (2y, 3x^2 + A1, 0), and cyclically. *)
Definition T_xy (E1 : EllipticCurveR) (P0 : Vec3) : Vec3 :=
  (2 * v3_y P0, 3 * v3_x P0 * v3_x P0 + ec_A E1, 0).

Definition T_yz (E2 : EllipticCurveR) (P0 : Vec3) : Vec3 :=
  (0, 2 * v3_z P0, 3 * v3_y P0 * v3_y P0 + ec_A E2).

Definition T_xz (E3 : EllipticCurveR) (P0 : Vec3) : Vec3 :=
  (3 * v3_z P0 * v3_z P0 + ec_A E3, 0, 2 * v3_x P0).

Theorem weierstrass_triad_dot_products : forall E1 E2 E3 P0,
  v3_dot (T_xy E1 P0) (T_yz E2 P0) =
    (3 * v3_x P0 * v3_x P0 + ec_A E1) * (2 * v3_z P0) /\
  v3_dot (T_yz E2 P0) (T_xz E3 P0) =
    (3 * v3_y P0 * v3_y P0 + ec_A E2) * (2 * v3_x P0) /\
  v3_dot (T_xz E3 P0) (T_xy E1 P0) =
    (3 * v3_z P0 * v3_z P0 + ec_A E3) * (2 * v3_y P0).
Proof.
  intros E1 E2 E3 [[x0 y0] z0].
  unfold v3_dot, T_xy, T_yz, T_xz, v3_x, v3_y, v3_z; cbn [fst snd].
  repeat split; ring.
Qed.

Theorem weierstrass_triad_ortho_iff : forall E1 E2 E3 P0,
  (v3_ortho (T_xy E1 P0) (T_yz E2 P0) /\
   v3_ortho (T_yz E2 P0) (T_xz E3 P0) /\
   v3_ortho (T_xz E3 P0) (T_xy E1 P0)) <->
  ((3 * v3_x P0 * v3_x P0 + ec_A E1 = 0 \/ v3_z P0 = 0) /\
   (3 * v3_y P0 * v3_y P0 + ec_A E2 = 0 \/ v3_x P0 = 0) /\
   (3 * v3_z P0 * v3_z P0 + ec_A E3 = 0 \/ v3_y P0 = 0)).
Proof.
  intros E1 E2 E3 P0.
  destruct (weierstrass_triad_dot_products E1 E2 E3 P0) as [H12 [H23 H31]].
  unfold v3_ortho. rewrite H12, H23, H31.
  split.
  - intros [Ha [Hb Hc]].
    apply Rmult_integral in Ha. apply Rmult_integral in Hb. apply Rmult_integral in Hc.
    repeat split; lra.
  - intros [Ha [Hb Hc]].
    repeat split; [destruct Ha; nra | destruct Hb; nra | destruct Hc; nra].
Qed.

(** ========================================================================= *)
(** 2. FAMILY A (CRITICAL-POINT FRAME) & FAMILY B (COORDINATE PLANES j=1728)  *)
(** ========================================================================= *)

Lemma familyA_disc_nz : forall u0 v0 : R,
  v0 <> 0 ->
  v0 * v0 + 4 * (u0 * u0 * u0) <> 0 ->
  4 * ((- 3 * u0 * u0) * (- 3 * u0 * u0) * (- 3 * u0 * u0)) +
  27 * ((v0 * v0 + 2 * u0 * u0 * u0) * (v0 * v0 + 2 * u0 * u0 * u0)) <> 0.
Proof.
  intros u0 v0 Hv Hsum.
  replace (4 * ((- 3 * u0 * u0) * (- 3 * u0 * u0) * (- 3 * u0 * u0)) +
           27 * ((v0 * v0 + 2 * u0 * u0 * u0) * (v0 * v0 + 2 * u0 * u0 * u0)))
    with (27 * (v0 * v0) * (v0 * v0 + 4 * (u0 * u0 * u0))) by ring.
  apply Rmult_integral_contrapositive_currified; [| exact Hsum].
  apply Rmult_integral_contrapositive_currified; [lra |].
  apply Rmult_integral_contrapositive_currified; exact Hv.
Qed.

Definition familyA_curve (u0 v0 : R)
  (Hv : v0 <> 0) (Hsum : v0 * v0 + 4 * (u0 * u0 * u0) <> 0) : EllipticCurveR :=
  mk_ec (- 3 * u0 * u0) (v0 * v0 + 2 * u0 * u0 * u0) (familyA_disc_nz u0 v0 Hv Hsum).

Theorem familyA_disc_eq : forall u0 v0 Hv Hsum,
  ec_disc (familyA_curve u0 v0 Hv Hsum) =
    - 432 * (v0 * v0) * (v0 * v0 + 4 * (u0 * u0 * u0)).
Proof.
  intros u0 v0 Hv Hsum. unfold ec_disc, familyA_curve; cbn [ec_A ec_B]. ring.
Qed.

Theorem familyA_triad_orthogonal : forall x0 y0 z0
  (Hx : x0 <> 0) (Hy : y0 <> 0) (Hz : z0 <> 0)
  (Hxy : y0 * y0 + 4 * (x0 * x0 * x0) <> 0)
  (Hyz : z0 * z0 + 4 * (y0 * y0 * y0) <> 0)
  (Hzx : x0 * x0 + 4 * (z0 * z0 * z0) <> 0),
  let P0 : Vec3 := (x0, y0, z0) in
  let E1 := familyA_curve x0 y0 Hy Hxy in
  let E2 := familyA_curve y0 z0 Hz Hyz in
  let E3 := familyA_curve z0 x0 Hx Hzx in
  on_E_xy E1 z0 P0 /\
  on_E_yz E2 x0 P0 /\
  on_E_xz E3 y0 P0 /\
  0 < v3_norm2 (T_xy E1 P0) /\
  0 < v3_norm2 (T_yz E2 P0) /\
  0 < v3_norm2 (T_xz E3 P0) /\
  v3_ortho (T_xy E1 P0) (T_yz E2 P0) /\
  v3_ortho (T_yz E2 P0) (T_xz E3 P0) /\
  v3_ortho (T_xz E3 P0) (T_xy E1 P0).
Proof.
  intros x0 y0 z0 Hx Hy Hz Hxy Hyz Hzx.
  cbv zeta.
  unfold on_E_xy, on_E_yz, on_E_xz, ec_on_curve,
         v3_norm2, v3_ortho, v3_dot, T_xy, T_yz, T_xz,
         familyA_curve, v3_x, v3_y, v3_z; cbn [fst snd ec_A ec_B].
  repeat split; try ring.
  - assert (Hy2 : 0 < y0 * y0) by (destruct (Rtotal_order y0 0) as [H | [H | H]]; nra). nra.
  - assert (Hz2 : 0 < z0 * z0) by (destruct (Rtotal_order z0 0) as [H | [H | H]]; nra). nra.
  - assert (Hx2 : 0 < x0 * x0) by (destruct (Rtotal_order x0 0) as [H | [H | H]]; nra). nra.
Qed.

(** Concrete smooth symmetric unit triad at P0 = (1, 1, 1):
    y^2 = x^3 - 3x + 3 on each plane, Delta = -2160 <> 0. *)
Theorem familyA_unit_111 :
  let E := familyA_curve 1 1 ltac:(lra) ltac:(lra) in
  let P0 : Vec3 := (1, 1, 1) in
  ec_A E = - 3 /\ ec_B E = 3 /\ ec_disc E = - 2160 /\
  on_E_xy E 1 P0 /\ on_E_yz E 1 P0 /\ on_E_xz E 1 P0 /\
  v3_ortho (T_xy E P0) (T_yz E P0) /\
  v3_ortho (T_yz E P0) (T_xz E P0) /\
  v3_ortho (T_xz E P0) (T_xy E P0).
Proof.
  cbv zeta.
  unfold on_E_xy, on_E_yz, on_E_xz, ec_on_curve, v3_ortho, v3_dot,
         T_xy, T_yz, T_xz, ec_disc, familyA_curve, v3_x, v3_y, v3_z;
    cbn [fst snd ec_A ec_B].
  repeat split; ring.
Qed.

(** Family B: Coordinate planes xy (z=0), yz (x=0), xz (y=0). *)
Lemma familyB_disc_nz : forall A : R,
  A <> 0 ->
  4 * (A * A * A) + 27 * (0 * 0) <> 0.
Proof.
  intros A HA.
  replace (4 * (A * A * A) + 27 * (0 * 0)) with (4 * A * A * A) by ring.
  repeat (apply Rmult_integral_contrapositive_currified; try exact HA); lra.
Qed.

Definition familyB_curve (A : R) (HA : A <> 0) : EllipticCurveR :=
  mk_ec A 0 (familyB_disc_nz A HA).

Theorem familyB_disc_eq : forall A (HA : A <> 0),
  ec_disc (familyB_curve A HA) = - 64 * (A * A * A).
Proof.
  intros A HA. unfold ec_disc, familyB_curve; cbn [ec_A ec_B]. ring.
Qed.

Theorem familyB_j_inv_1728 : forall A (HA : A <> 0),
  ec_j_inv (familyB_curve A HA) = 1728.
Proof.
  intros A HA. unfold ec_j_inv, ec_disc, familyB_curve; cbn [ec_A ec_B].
  field; exact HA.
Qed.

(** Uniqueness theorem on the three coordinate planes xy (z=0), yz (x=0), xz (y=0):
    any common triple intercept is (0, 0, 0), forcing B_i = 0, A_i <> 0, j = 1728,
    and mutual orthogonality of the tangent triad (y_hat, z_hat, x_hat). *)
Theorem coord_planes_unique_triple_intercept : forall E1 E2 E3 P,
  on_E_xy E1 0 P ->
  on_E_yz E2 0 P ->
  on_E_xz E3 0 P ->
  P = (0, 0, 0) /\
  ec_B E1 = 0 /\ ec_B E2 = 0 /\ ec_B E3 = 0 /\
  ec_A E1 <> 0 /\ ec_A E2 <> 0 /\ ec_A E3 <> 0 /\
  ec_j_inv E1 = 1728 /\ ec_j_inv E2 = 1728 /\ ec_j_inv E3 = 1728 /\
  0 < v3_norm2 (T_xy E1 P) /\
  0 < v3_norm2 (T_yz E2 P) /\
  0 < v3_norm2 (T_xz E3 P) /\
  v3_ortho (T_xy E1 P) (T_yz E2 P) /\
  v3_ortho (T_yz E2 P) (T_xz E3 P) /\
  v3_ortho (T_xz E3 P) (T_xy E1 P).
Proof.
  intros E1 E2 E3 [[x y] z] [Hz Hc1] [Hx Hc2] [Hy Hc3].
  unfold v3_x, v3_y, v3_z in *; cbn [fst snd] in *.
  subst x y z.
  unfold ec_on_curve in Hc1, Hc2, Hc3.
  assert (HB1 : ec_B E1 = 0) by lra.
  assert (HB2 : ec_B E2 = 0) by lra.
  assert (HB3 : ec_B E3 = 0) by lra.
  assert (HA1 : ec_A E1 <> 0).
  { intro H0. pose proof (ec_disc_nz E1) as Hd. rewrite H0, HB1 in Hd. lra. }
  assert (HA2 : ec_A E2 <> 0).
  { intro H0. pose proof (ec_disc_nz E2) as Hd. rewrite H0, HB2 in Hd. lra. }
  assert (HA3 : ec_A E3 <> 0).
  { intro H0. pose proof (ec_disc_nz E3) as Hd. rewrite H0, HB3 in Hd. lra. }
  assert (Hj : forall E, ec_B E = 0 -> ec_A E <> 0 -> ec_j_inv E = 1728).
  { intros E HB HA. unfold ec_j_inv, ec_disc. rewrite HB.
    field; exact HA. }
  repeat split; try reflexivity; try assumption;
    try (apply Hj; assumption);
    unfold v3_norm2, v3_ortho, v3_dot, T_xy, T_yz, T_xz, v3_x, v3_y, v3_z; cbn [fst snd].
  - assert (0 < ec_A E1 * ec_A E1) by (destruct (Rtotal_order (ec_A E1) 0) as [H | [H | H]]; nra). lra.
  - assert (0 < ec_A E2 * ec_A E2) by (destruct (Rtotal_order (ec_A E2) 0) as [H | [H | H]]; nra). lra.
  - assert (0 < ec_A E3 * ec_A E3) by (destruct (Rtotal_order (ec_A E3) 0) as [H | [H | H]]; nra). lra.
  - ring.
  - ring.
  - ring.
Qed.

Theorem familyB_triad_orthogonal : forall A1 A2 A3
  (H1 : A1 <> 0) (H2 : A2 <> 0) (H3 : A3 <> 0),
  let E1 := familyB_curve A1 H1 in
  let E2 := familyB_curve A2 H2 in
  let E3 := familyB_curve A3 H3 in
  let O3 : Vec3 := (0, 0, 0) in
  on_E_xy E1 0 O3 /\ on_E_yz E2 0 O3 /\ on_E_xz E3 0 O3 /\
  ec_j_inv E1 = 1728 /\ ec_j_inv E2 = 1728 /\ ec_j_inv E3 = 1728 /\
  v3_ortho (T_xy E1 O3) (T_yz E2 O3) /\
  v3_ortho (T_yz E2 O3) (T_xz E3 O3) /\
  v3_ortho (T_xz E3 O3) (T_xy E1 O3).
Proof.
  intros A1 A2 A3 H1 H2 H3. cbv zeta.
  assert (Ho1 : on_E_xy (familyB_curve A1 H1) 0 (0, 0, 0))
    by (unfold on_E_xy, ec_on_curve, familyB_curve, v3_x, v3_y, v3_z; cbn; split; ring).
  assert (Ho2 : on_E_yz (familyB_curve A2 H2) 0 (0, 0, 0))
    by (unfold on_E_yz, ec_on_curve, familyB_curve, v3_x, v3_y, v3_z; cbn; split; ring).
  assert (Ho3 : on_E_xz (familyB_curve A3 H3) 0 (0, 0, 0))
    by (unfold on_E_xz, ec_on_curve, familyB_curve, v3_x, v3_y, v3_z; cbn; split; ring).
  destruct (coord_planes_unique_triple_intercept _ _ _ _ Ho1 Ho2 Ho3)
    as [_ [_ [_ [_ [_ [_ [_ [Hj1 [Hj2 [Hj3 [_ [_ [_ [Ht1 [Ht2 Ht3]]]]]]]]]]]]]]].
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

(** For A = -1 (y^2 = x^3 - x), the axis intercepts (y = 0) are exactly {-1, 0, 1}. *)
Theorem familyB_neg1_2torsion_axis_intercepts : forall x : R,
  ec_on_curve (familyB_curve (- 1) ltac:(lra)) (ECAff x 0) <->
  (x = - 1 \/ x = 0 \/ x = 1).
Proof.
  intro x. unfold ec_on_curve, familyB_curve; cbn [ec_A ec_B].
  split.
  - intro H.
    assert (Hfac : x * (x - 1) * (x + 1) = 0) by lra.
    apply Rmult_integral in Hfac. destruct Hfac as [H1 | H2]; [| lra].
    apply Rmult_integral in H1. destruct H1; lra.
  - intros [-> | [-> | ->]]; ring.
Qed.

(** ========================================================================= *)
(** 3. GENERAL d-DIMENSIONAL LATTICE Lambda = M Z^d VIA CYCLIC PULLBACK       *)
(** ========================================================================= *)

(** Finite sum over indices 0 .. n - 1. *)
Fixpoint rsum (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 0
  | S k => rsum k f + f k
  end.

Lemma rsum_ext : forall n f g,
  (forall i, (i < n)%nat -> f i = g i) ->
  rsum n f = rsum n g.
Proof.
  induction n as [| k IH]; intros f g H; cbn [rsum]; [reflexivity |].
  rewrite (IH f g) by (intros i Hi; apply H; lia).
  rewrite H by lia. reflexivity.
Qed.

Lemma rsum_zero : forall n f,
  (forall i, (i < n)%nat -> f i = 0) ->
  rsum n f = 0.
Proof.
  induction n as [| k IH]; intros f H; cbn [rsum]; [reflexivity |].
  rewrite IH by (intros i Hi; apply H; lia).
  rewrite H by lia. ring.
Qed.

Lemma rsum_add : forall n f g,
  rsum n (fun i => f i + g i) = rsum n f + rsum n g.
Proof.
  induction n as [| k IH]; intros f g; cbn [rsum]; [ring |].
  rewrite IH. ring.
Qed.

Lemma rsum_scale : forall n c f,
  rsum n (fun i => c * f i) = c * rsum n f.
Proof.
  induction n as [| k IH]; intros c f; cbn [rsum]; [ring |].
  rewrite IH. ring.
Qed.

Lemma rsum_kronecker : forall n k (Hk : (k < n)%nat) f,
  rsum n (fun i => (if Nat.eq_dec i k then 1 else 0) * f i) = f k.
Proof.
  induction n as [| m IH]; intros k Hk f; [lia |].
  cbn [rsum].
  destruct (Nat.eq_dec m k) as [Heq | Hneq].
  - subst k.
    rewrite rsum_zero by (intros i Hi; destruct (Nat.eq_dec i m); [lia | ring]).
    ring.
  - rewrite (IH k ltac:(lia) f). ring.
Qed.

Definition VecN : Type := nat -> R.

Definition vn_add (u v : VecN) : VecN := fun i => u i + v i.
Definition vn_sub (u v : VecN) : VecN := fun i => u i - v i.
Definition vn_scale (c : R) (u : VecN) : VecN := fun i => c * u i.
Definition vn_dot (d : nat) (u v : VecN) : R := rsum d (fun i => u i * v i).
Definition vn_ebasis (k : nat) : VecN := fun i => if Nat.eq_dec i k then 1 else 0.

Definition mat_vec (d : nat) (M : nat -> nat -> R) (u : VecN) : VecN :=
  fun i => rsum d (fun j => M i j * u j).

Lemma mat_vec_ext : forall d M u v i,
  (forall j, (j < d)%nat -> u j = v j) ->
  mat_vec d M u i = mat_vec d M v i.
Proof.
  intros d M u v i H. unfold mat_vec.
  apply rsum_ext. intros j Hj. rewrite H by exact Hj. reflexivity.
Qed.

Lemma mat_vec_add : forall d M u v i,
  mat_vec d M (vn_add u v) i = mat_vec d M u i + mat_vec d M v i.
Proof.
  intros d M u v i. unfold mat_vec, vn_add.
  rewrite <- rsum_add. apply rsum_ext; intros j _; ring.
Qed.

Lemma mat_vec_scale : forall d M c u i,
  mat_vec d M (vn_scale c u) i = c * mat_vec d M u i.
Proof.
  intros d M c u i. unfold mat_vec, vn_scale.
  rewrite <- rsum_scale. apply rsum_ext; intros j _; ring.
Qed.

Lemma mat_vec_ebasis : forall d M k i,
  (k < d)%nat ->
  mat_vec d M (vn_ebasis k) i = M i k.
Proof.
  intros d M k i Hk. unfold mat_vec, vn_ebasis.
  replace (rsum d (fun j => M i j * (if Nat.eq_dec j k then 1 else 0)))
    with (rsum d (fun j => (if Nat.eq_dec j k then 1 else 0) * M i j))
    by (apply rsum_ext; intros j _; ring).
  apply (rsum_kronecker d k Hk (fun j => M i j)).
Qed.

(** An arbitrary d-dimensional lattice basis M in GL_d(R) with explicit inverse M^{-1}. *)
Record LatticeBasis (d : nat) : Type := mk_lattice_basis {
  lb_dim_ge2 : (2 <= d)%nat;
  lb_mat : nat -> nat -> R;
  lb_inv : nat -> nat -> R;
  lb_inv_l : forall u i, (i < d)%nat -> mat_vec d lb_inv (mat_vec d lb_mat u) i = u i;
  lb_inv_r : forall x i, (i < d)%nat -> mat_vec d lb_mat (mat_vec d lb_inv x) i = x i
}.

(** The k-th basis vector v_k = M e_k of the lattice. *)
Definition lb_vec {d : nat} (B : LatticeBasis d) (k : nat) : VecN :=
  fun i => lb_mat d B i k.

(** The Gram matrix G_{ij} = v_i . v_j of the lattice basis. *)
Definition lb_gram {d : nat} (B : LatticeBasis d) (i j : nat) : R :=
  vn_dot d (lb_vec B i) (lb_vec B j).

(** Lattice membership: p in Lambda = M Z^d. *)
Definition in_lattice {d : nat} (B : LatticeBasis d) (p : VecN) : Prop :=
  exists z : nat -> Z, forall i, (i < d)%nat ->
    p i = mat_vec d (lb_mat d B) (fun j => IZR (z j)) i.

(** Lattice coordinates u = M^{-1}(x - p). *)
Definition lat_coords {d : nat} (B : LatticeBasis d) (p x : VecN) : VecN :=
  mat_vec d (lb_inv d B) (vn_sub x p).

Lemma lat_coords_origin : forall d (B : LatticeBasis d) p i,
  (i < d)%nat ->
  lat_coords B p p i = 0.
Proof.
  intros d B p i Hi. unfold lat_coords, vn_sub, mat_vec.
  apply rsum_zero. intros j _. ring.
Qed.

Lemma lat_coords_shift_basis : forall d (B : LatticeBasis d) p k c i,
  (k < d)%nat -> (i < d)%nat ->
  lat_coords B p (vn_add p (vn_scale c (lb_vec B k))) i =
    c * vn_ebasis k i.
Proof.
  intros d B p k c i Hk Hi.
  unfold lat_coords.
  assert (Hsub : forall j, (j < d)%nat ->
    vn_sub (vn_add p (vn_scale c (lb_vec B k))) p j =
    mat_vec d (lb_mat d B) (vn_scale c (vn_ebasis k)) j).
  { intros j Hj.
    rewrite mat_vec_scale, mat_vec_ebasis by exact Hk.
    unfold vn_sub, vn_add, vn_scale, lb_vec. ring. }
  rewrite (mat_vec_ext d (lb_inv d B) _ _ i Hsub).
  rewrite (lb_inv_l d B (vn_scale c (vn_ebasis k)) i Hi).
  unfold vn_scale. reflexivity.
Qed.

(** Cyclic next index k' = (k + 1) mod d. *)
Definition cyc_next (d k : nat) : nat := Nat.modulo (S k) d.

Lemma cyc_next_lt : forall d k, (2 <= d)%nat -> (cyc_next d k < d)%nat.
Proof.
  intros d k Hd. unfold cyc_next. apply Nat.mod_upper_bound. lia.
Qed.

Lemma cyc_next_neq : forall d k, (2 <= d)%nat -> (k < d)%nat -> cyc_next d k <> k.
Proof.
  intros d k Hd Hk. unfold cyc_next.
  destruct (Nat.eq_dec (S k) d) as [Heq | Hneq].
  - rewrite Heq, Nat.Div0.mod_same. lia.
  - rewrite Nat.mod_small by lia. lia.
Qed.

(** Cyclic d-curve Weierstrass pullback E_k(p) for an arbitrary lattice basis B:
    in lattice coordinates u = M^{-1}(x - p), u_j = 0 off the 2-plane (k, k')
    and u_{k'}^2 = u_k^3 + A_k u_k (smooth Family B curve on each cyclic plane). *)
Definition cyclic_weierstrass_on {d : nat} (B : LatticeBasis d) (p : VecN)
  (A : nat -> R) (k : nat) (x : VecN) : Prop :=
  let u := lat_coords B p x in
  let k' := cyc_next d k in
  (forall j, (j < d)%nat -> j <> k -> j <> k' -> u j = 0) /\
  u k' * u k' = u k * u k * u k + A k * u k.

(** Theorem 1: The lattice point p is a common intercept of all d curves E_k(p). *)
Theorem general_lattice_common_intercept : forall d (B : LatticeBasis d) p A k,
  (k < d)%nat ->
  cyclic_weierstrass_on B p A k p.
Proof.
  intros d B p A k Hk.
  pose proof (lb_dim_ge2 d B) as Hd.
  pose proof (cyc_next_lt d k Hd) as Hk'.
  unfold cyclic_weierstrass_on.
  split.
  - intros j Hj _ _. apply lat_coords_origin; exact Hj.
  - rewrite !lat_coords_origin by assumption. ring.
Qed.

(** Pushforward of the canonical curve tangent A_k e_{k'} at u = 0 to physical R^d. *)
Definition cyclic_phys_tangent {d : nat} (B : LatticeBasis d) (A : nat -> R) (k : nat) : VecN :=
  mat_vec d (lb_mat d B) (vn_scale (A k) (vn_ebasis (cyc_next d k))).

(** Theorem 2: The physical tangent of E_k(p) at p is A_k * v_{k'}, and the pairwise
    inner products of the d tangents equal A_i A_j G_{i', j'}.
    In particular, the d curves intersect mutually orthogonally iff G is diagonal. *)
Theorem general_lattice_basis_tangents : forall d (B : LatticeBasis d) A k1 k2,
  (k1 < d)%nat -> (k2 < d)%nat ->
  (forall i, cyclic_phys_tangent B A k1 i = A k1 * lb_vec B (cyc_next d k1) i) /\
  vn_dot d (cyclic_phys_tangent B A k1) (cyclic_phys_tangent B A k2) =
    A k1 * A k2 * lb_gram B (cyc_next d k1) (cyc_next d k2).
Proof.
  intros d B A k1 k2 Hk1 Hk2.
  pose proof (lb_dim_ge2 d B) as Hd.
  pose proof (cyc_next_lt d k1 Hd) as Hk1'.
  pose proof (cyc_next_lt d k2 Hd) as Hk2'.
  assert (Htan : forall k, (k < d)%nat ->
    forall i, cyclic_phys_tangent B A k i = A k * lb_vec B (cyc_next d k) i).
  { intros k Hk i. unfold cyclic_phys_tangent, lb_vec.
    rewrite mat_vec_scale, mat_vec_ebasis by (apply cyc_next_lt; exact Hd).
    reflexivity. }
  split; [apply Htan; exact Hk1 |].
  unfold lb_gram, vn_dot.
  rewrite <- rsum_scale.
  apply rsum_ext; intros i Hi.
  rewrite (Htan k1 Hk1 i), (Htan k2 Hk2 i). ring.
Qed.

(** Theorem 3: For A_k = -1 (u_{k'}^2 = u_k^3 - u_k), every shifted neighbor
    p + s * v_k (s in {-1, +1}) is an exact 2-torsion intercept (u_{k'} = 0)
    of curve E_k(p), and lies in Lambda whenever p in Lambda. *)
Theorem general_lattice_2torsion_generators : forall d (B : LatticeBasis d) p k (s : Z),
  (k < d)%nat ->
  (s = 1 \/ s = - 1)%Z ->
  let x := vn_add p (vn_scale (IZR s) (lb_vec B k)) in
  cyclic_weierstrass_on B p (fun _ => - 1) k x /\
  lat_coords B p x (cyc_next d k) = 0 /\
  (in_lattice B p -> in_lattice B x).
Proof.
  intros d B p k s Hk Hs. cbv zeta.
  pose proof (lb_dim_ge2 d B) as Hd.
  pose proof (cyc_next_lt d k Hd) as Hk'.
  pose proof (cyc_next_neq d k Hd Hk) as Hneq.
  assert (HsR : IZR s = 1 \/ IZR s = - 1) by (destruct Hs as [-> | ->]; [left | right]; reflexivity).
  repeat split.
  - intros j Hj Hjk Hjk'.
    rewrite lat_coords_shift_basis by assumption.
    unfold vn_ebasis. destruct (Nat.eq_dec j k); [lia | ring].
  - rewrite !lat_coords_shift_basis by assumption.
    unfold vn_ebasis.
    destruct (Nat.eq_dec (cyc_next d k) k); [lia |].
    destruct (Nat.eq_dec k k); [| lia].
    destruct HsR as [-> | ->]; ring.
  - rewrite lat_coords_shift_basis by assumption.
    unfold vn_ebasis. destruct (Nat.eq_dec (cyc_next d k) k); [lia | ring].
  - intros [z Hz].
    exists (fun j => if Nat.eq_dec j k then (z j + s)%Z else z j).
    intros i Hi.
    unfold vn_add, vn_scale, lb_vec.
    rewrite (Hz i Hi).
    rewrite <- (mat_vec_ebasis d (lb_mat d B) k i Hk).
    rewrite <- mat_vec_scale, <- mat_vec_add.
    apply mat_vec_ext; intros j Hj.
    unfold vn_add, vn_scale, vn_ebasis.
    destruct (Nat.eq_dec j k) as [-> | Hjnk].
    + rewrite plus_IZR. ring.
    + ring.
Qed.

(** Theorem 4 (Exactness): Any point x on E_k(p) (with A_k = -1) lying on the
    2-torsion axis (u_{k'} = 0) equals p, p + v_k, or p - v_k on all coordinates 0..d-1. *)
Theorem general_lattice_axis_intercepts_exact : forall d (B : LatticeBasis d) p k x,
  (k < d)%nat ->
  cyclic_weierstrass_on B p (fun _ => - 1) k x ->
  lat_coords B p x (cyc_next d k) = 0 ->
  (forall i, (i < d)%nat -> x i = p i) \/
  (forall i, (i < d)%nat -> x i = vn_add p (lb_vec B k) i) \/
  (forall i, (i < d)%nat -> x i = vn_sub p (lb_vec B k) i).
Proof.
  intros d B p k x Hk [Hoff Hcurve] Haxis.
  rewrite Haxis in Hcurve.
  assert (Huk : lat_coords B p x k = 0 \/ lat_coords B p x k = 1 \/ lat_coords B p x k = - 1).
  { assert (Hfac : lat_coords B p x k * (lat_coords B p x k - 1) * (lat_coords B p x k + 1) = 0) by lra.
    apply Rmult_integral in Hfac. destruct Hfac as [H1 | H2]; [| right; right; lra].
    apply Rmult_integral in H1. destruct H1; [left; lra | right; left; lra]. }
  assert (Hrec : forall i, (i < d)%nat ->
    x i - p i = mat_vec d (lb_mat d B) (lat_coords B p x) i).
  { intros i Hi. unfold lat_coords.
    rewrite (lb_inv_r d B (vn_sub x p) i Hi). unfold vn_sub. reflexivity. }
  assert (Hcoord : forall c,
    lat_coords B p x k = c ->
    forall i, (i < d)%nat -> x i = p i + c * lb_vec B k i).
  { intros c Hc i Hi.
    assert (H1 := Hrec i Hi).
    assert (H2 : mat_vec d (lb_mat d B) (lat_coords B p x) i =
                 mat_vec d (lb_mat d B) (vn_scale c (vn_ebasis k)) i).
    { apply mat_vec_ext; intros j Hj.
      unfold vn_scale, vn_ebasis.
      destruct (Nat.eq_dec j k) as [-> | Hjnk].
      - lra.
      - destruct (Nat.eq_dec j (cyc_next d k)) as [-> | Hjnk'].
        + rewrite Haxis. ring.
        + rewrite (Hoff j Hj Hjnk Hjnk'). ring. }
    rewrite H2, mat_vec_scale, mat_vec_ebasis in H1 by exact Hk.
    unfold lb_vec. lra. }
  destruct Huk as [H0 | [H1 | Hm1]].
  - left. intros i Hi. rewrite (Hcoord 0 H0 i Hi). ring.
  - right; left. intros i Hi. rewrite (Hcoord 1 H1 i Hi). unfold vn_add. ring.
  - right; right. intros i Hi. rewrite (Hcoord (- 1) Hm1 i Hi). unfold vn_sub. ring.
Qed.

(** Theorem 5: Weight-(2,3) SBP rebasing of any cyclic lattice face curve preserves
    j = 1728 and maps every curve point (u_k, u_{k'}) onto the rebased curve. *)
Theorem general_lattice_rebase_preserves_j : forall A (HA : A <> 0) u (Hu : u <> 0) uk uk',
  uk' * uk' = uk * uk * uk + A * uk ->
  ec_j_inv (ec_rebase (familyB_curve A HA) u Hu) = 1728 /\
  ec_on_curve (ec_rebase (familyB_curve A HA) u Hu) (ec_rebase_pt u (ECAff uk uk')).
Proof.
  intros A HA u Hu uk uk' Hpt. split.
  - rewrite ec_rebase_j_invariant. apply familyB_j_inv_1728.
  - apply ec_rebase_pt_on_curve.
    unfold ec_on_curve, familyB_curve; cbn [ec_A ec_B]; lra.
Qed.

(** ========================================================================= *)
(** 4. INTRINSIC 2D BRAVAIS FACE CLASSIFICATION (j=1728, j=0, Delta>0, <0)    *)
(** ========================================================================= *)

(** Hexagonal / triangular 2D face (tau = e^{i*pi/3}): A = 0, B <> 0 => j = 0. *)
Lemma hexagonal_disc_nz : forall B : R,
  B <> 0 -> 4 * (0 * 0 * 0) + 27 * (B * B) <> 0.
Proof.
  intros B HB.
  replace (4 * (0 * 0 * 0) + 27 * (B * B)) with (27 * B * B) by ring.
  repeat (apply Rmult_integral_contrapositive_currified; try exact HB); lra.
Qed.

Definition hexagonal_face_curve (B : R) (HB : B <> 0) : EllipticCurveR :=
  mk_ec 0 B (hexagonal_disc_nz B HB).

Theorem hexagonal_face_j_inv_0 : forall B (HB : B <> 0),
  ec_j_inv (hexagonal_face_curve B HB) = 0.
Proof.
  intros B HB. unfold ec_j_inv, ec_disc, hexagonal_face_curve; cbn [ec_A ec_B].
  field; exact HB.
Qed.

(** Rectangular / orthorhombic 2D face (tau = i*r): three distinct real 2-torsion
    roots e1 > e2 > e3 with e1 + e2 + e3 = 0 give strictly positive discriminant
    Delta = 16 * (e1 - e2)^2 * (e2 - e3)^2 * (e1 - e3)^2 > 0. *)
Lemma rectangular_disc_pos_aux : forall e1 e2 e3 : R,
  e1 + e2 + e3 = 0 ->
  e3 < e2 -> e2 < e1 ->
  let A := e1 * e2 + e2 * e3 + e3 * e1 in
  let B := - (e1 * e2 * e3) in
  4 * (A * A * A) + 27 * (B * B) =
    - ((e1 - e2) * (e1 - e2) * (e2 - e3) * (e2 - e3) * (e1 - e3) * (e1 - e3)) /\
  4 * (A * A * A) + 27 * (B * B) < 0.
Proof.
  intros e1 e2 e3 Hsum H32 H21. cbv zeta.
  assert (He3 : e3 = - e1 - e2) by lra.
  assert (Hid :
    4 * ((e1 * e2 + e2 * e3 + e3 * e1) * (e1 * e2 + e2 * e3 + e3 * e1) *
         (e1 * e2 + e2 * e3 + e3 * e1)) +
    27 * ((- (e1 * e2 * e3)) * (- (e1 * e2 * e3))) =
    - ((e1 - e2) * (e1 - e2) * (e2 - e3) * (e2 - e3) * (e1 - e3) * (e1 - e3))).
  { rewrite He3. ring. }
  split; [exact Hid |].
  rewrite Hid.
  assert (H12 : 0 < (e1 - e2) * (e1 - e2)) by nra.
  assert (H23 : 0 < (e2 - e3) * (e2 - e3)) by nra.
  assert (H13 : 0 < (e1 - e3) * (e1 - e3)) by nra.
  assert (H123 : 0 < ((e1 - e2) * (e1 - e2)) * ((e2 - e3) * (e2 - e3))) by nra.
  assert (Hall : 0 < (((e1 - e2) * (e1 - e2)) * ((e2 - e3) * (e2 - e3))) * ((e1 - e3) * (e1 - e3))) by nra.
  replace ((e1 - e2) * (e1 - e2) * (e2 - e3) * (e2 - e3) * (e1 - e3) * (e1 - e3))
    with ((((e1 - e2) * (e1 - e2)) * ((e2 - e3) * (e2 - e3))) * ((e1 - e3) * (e1 - e3))) by ring.
  lra.
Qed.

Theorem rectangular_face_three_real_roots_disc_pos : forall e1 e2 e3 : R,
  e1 + e2 + e3 = 0 ->
  e3 < e2 -> e2 < e1 ->
  exists E : EllipticCurveR,
    ec_A E = e1 * e2 + e2 * e3 + e3 * e1 /\
    ec_B E = - (e1 * e2 * e3) /\
    0 < ec_disc E /\
    ec_on_curve E (ECAff e1 0) /\
    ec_on_curve E (ECAff e2 0) /\
    ec_on_curve E (ECAff e3 0).
Proof.
  intros e1 e2 e3 Hsum H32 H21.
  destruct (rectangular_disc_pos_aux e1 e2 e3 Hsum H32 H21) as [_ Hneg].
  exists (mk_ec (e1 * e2 + e2 * e3 + e3 * e1) (- (e1 * e2 * e3)) ltac:(lra)).
  unfold ec_disc, ec_on_curve; cbn [ec_A ec_B].
  assert (He3 : e3 = - e1 - e2) by lra.
  repeat split; try lra; rewrite He3; ring.
Qed.

(** Rhombic / centered 2D face (tau = 1/2 + i*r): A > 0 (or 4A^3 + 27B^2 > 0)
    gives strictly negative discriminant Delta < 0 (1 real 2-torsion root). *)
Theorem rhombic_face_disc_neg : forall A B : R,
  0 < A ->
  exists E : EllipticCurveR,
    ec_A E = A /\ ec_B E = B /\ ec_disc E < 0.
Proof.
  intros A B HA.
  assert (Hpos : 0 < 4 * (A * A * A) + 27 * (B * B)).
  { assert (HA2 : 0 < A * A) by nra.
    assert (HA3 : 0 < A * A * A) by nra.
    assert (HB2 : 0 <= B * B) by nra. lra. }
  exists (mk_ec A B ltac:(lra)).
  unfold ec_disc; cbn [ec_A ec_B]. lra.
Qed.
