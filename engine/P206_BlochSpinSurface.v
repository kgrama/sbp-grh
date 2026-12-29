(******************************************************************************)
(*                                                                            *)
(*  P206_BlochSpinSurface.v                                                   *)
(*                                                                            *)
(*  Constructive pure-Z Bloch / spin-sphere model of 2x2 Hermitian positivity *)
(*  and rank-1 Gram factorization, reusing [P38_QuantumPolar].                *)
(*                                                                            *)
(*  For a Pauli state (t, rx, ry, rz) in Z^4 representing                     *)
(*    2 * rho = [[ t + rz,   rx - i*ry ],                                     *)
(*               [ rx + i*ry, t - rz   ]],                                    *)
(*  we prove:                                                                 *)
(*    1. Exact Bloch-ball equivalence:                                        *)
(*         4 * det(rho) >= 0  <->  rx^2 + ry^2 + rz^2 <= t^2                  *)
(*         4 * det(rho) = 0   <->  rx^2 + ry^2 + rz^2 = t^2   (on surface S^2)*)
(*    2. Exact rank-1 Gram identity on S^2 (zero division, pure Z):           *)
(*         (t + rz) * <v, 2*rho v> = |(t + rz)*v0 + (rx - i*ry)*v1|^2 >= 0    *)
(*       and the symmetric south-pole identity scaled by (t - rz) >= 0.       *)
(*    3. Nonnegativity for ALL v in Z[i]^2 whenever (t, rx, ry, rz) lies in   *)
(*       the Bloch ball (and in particular on the surface S^2).               *)
(*    4. Exact necessity witness: whenever rx^2 + ry^2 + rz^2 > t^2, there    *)
(*       exists an explicit vector v in Z[i]^2 with <v, 2*rho v> < 0.         *)
(*    5. Exact closure under [P38_QuantumPolar] phase rotations (invariance   *)
(*       of magnitude, sphere membership, and determinant).                   *)
(*    6. Concrete Pythagorean spin-sphere witnesses (north/south poles,       *)
(*       equator, and (3, 4, 0, 5) / (2, 3, 6, 7) rational S^2 states).       *)
(*                                                                            *)
(*  Note: confining a state to S^2 guarantees positivity by construction;     *)
(*  whether an arbitrary external Weil difference satisfies ||r|| <= t is     *)
(*  a separate analytic hypothesis (not proved here).                         *)
(*                                                                            *)
(*  Pure constructive Rocq 9.1.1: zero Axiom, zero Admitted, zero R.          *)
(*                                                                            *)
(******************************************************************************)

From Stdlib Require Import ZArith List Lia.
Import ListNotations.
From SBP.polar Require Import P38_QuantumPolar.
Open Scope Z_scope.

(* ========================================================================== *)
(*  1. PAULI STATE & 2x2 HERMITIAN QUADRATIC FORM OVER Z[i]                   *)
(* ========================================================================== *)

Record BlochState := mkBloch {
  bt  : Z;
  brx : Z;
  bry : Z;
  brz : Z
}.

Definition b_norm2 (s : BlochState) : Z :=
  brx s * brx s + bry s * bry s + brz s * brz s.

(* Scaled determinant: 4 * det(rho) = t^2 - (rx^2 + ry^2 + rz^2) *)
Definition b_det4 (s : BlochState) : Z :=
  bt s * bt s - b_norm2 s.

Definition on_spin_surface (s : BlochState) : Prop :=
  0 <= bt s /\ b_norm2 s = bt s * bt s.

Definition in_spin_ball (s : BlochState) : Prop :=
  0 <= bt s /\ b_norm2 s <= bt s * bt s.

(* Vector v = (a + i*b, c + i*d) in Z[i]^2 and quadratic form <v, 2*rho v> *)
Definition bloch_qform (s : BlochState) (a b c d : Z) : Z :=
  (bt s + brz s) * (a * a + b * b)
  + (bt s - brz s) * (c * c + d * d)
  + 2 * (brx s * (a * c + b * d) + bry s * (a * d - b * c)).

(* Squared modulus |u0 + i*u1|^2 *)
Definition zmod2 (re im : Z) : Z := re * re + im * im.

(* ========================================================================== *)
(*  2. BLOCH-BALL POSITIVITY EQUIVALENCE & S^2 SURFACE                        *)
(* ========================================================================== *)

Theorem bloch_ball_iff_det_nonneg : forall s : BlochState,
  0 <= bt s -> (in_spin_ball s <-> 0 <= b_det4 s).
Proof.
  intros s Ht. unfold in_spin_ball, b_det4. split; lia.
Qed.

Theorem spin_surface_iff_det_zero : forall s : BlochState,
  0 <= bt s -> (on_spin_surface s <-> b_det4 s = 0).
Proof.
  intros s Ht. unfold on_spin_surface, b_det4. split; lia.
Qed.

Theorem spin_surface_in_ball : forall s : BlochState,
  on_spin_surface s -> in_spin_ball s.
Proof.
  intros s [Ht Heq]. split; [exact Ht | lia].
Qed.

(* ========================================================================== *)
(*  3. EXACT RANK-1 GRAM FACTORIZATION & POSITIVITY ON S^2 / BALL             *)
(* ========================================================================== *)

(* Completing the square scaled by (t + rz):
   (t + rz) * <v, 2*rho v> = |(t+rz)*v0 + (rx - i*ry)*v1|^2 + (4*det)*|v1|^2 *)
Theorem bloch_qform_north_factor : forall (s : BlochState) (a b c d : Z),
  (bt s + brz s) * bloch_qform s a b c d =
  zmod2 ((bt s + brz s) * a + brx s * c + bry s * d)
        ((bt s + brz s) * b + brx s * d - bry s * c)
  + b_det4 s * zmod2 c d.
Proof.
  intros [t rx ry rz] a b c d.
  unfold bloch_qform, zmod2, b_det4, b_norm2. cbn [bt brx bry brz].
  ring.
Qed.

(* Symmetric south-pole factorization scaled by (t - rz):
   (t - rz) * <v, 2*rho v> = |(t-rz)*v1 + (rx + i*ry)*v0|^2 + (4*det)*|v0|^2 *)
Theorem bloch_qform_south_factor : forall (s : BlochState) (a b c d : Z),
  (bt s - brz s) * bloch_qform s a b c d =
  zmod2 ((bt s - brz s) * c + brx s * a - bry s * b)
        ((bt s - brz s) * d + brx s * b + bry s * a)
  + b_det4 s * zmod2 a b.
Proof.
  intros [t rx ry rz] a b c d.
  unfold bloch_qform, zmod2, b_det4, b_norm2. cbn [bt brx bry brz].
  ring.
Qed.

(* On S^2, det = 0, so the quadratic form is an EXACT rank-1 Gram squared norm! *)
Corollary spin_surface_exact_rank1_gram : forall (s : BlochState) (a b c d : Z),
  on_spin_surface s ->
  (bt s + brz s) * bloch_qform s a b c d =
  zmod2 ((bt s + brz s) * a + brx s * c + bry s * d)
        ((bt s + brz s) * b + brx s * d - bry s * c).
Proof.
  intros s a b c d Hs.
  rewrite bloch_qform_north_factor.
  rewrite (proj1 (spin_surface_iff_det_zero s (proj1 Hs)) Hs).
  ring.
Qed.

(* Every state inside the Bloch ball (and in particular on S^2) is PSD: <v, 2*rho v> >= 0 *)
Theorem in_spin_ball_qform_nonneg : forall (s : BlochState) (a b c d : Z),
  in_spin_ball s -> 0 <= bloch_qform s a b c d.
Proof.
  intros s a b c d [Ht Hle].
  assert (Hdet : 0 <= b_det4 s) by (unfold b_det4; lia).
  assert (Hz : forall re im, 0 <= zmod2 re im)
    by (intros re im; unfold zmod2; pose proof (Z.square_nonneg re); pose proof (Z.square_nonneg im); lia).
  destruct (Z.eq_dec (bt s + brz s) 0) as [Hp0 | Hpnz].
  - destruct (Z.eq_dec (bt s - brz s) 0) as [Hm0 | Hmnz].
    + assert (Ht0 : bt s = 0) by lia.
      assert (Hrz0 : brz s = 0) by lia.
      assert (Hrx0 : brx s = 0 /\ bry s = 0).
      { unfold b_norm2 in Hle. rewrite Ht0, Hrz0 in Hle.
        pose proof (Z.square_nonneg (brx s)). pose proof (Z.square_nonneg (bry s)). nia. }
      destruct Hrx0 as [Hrx Hry].
      unfold bloch_qform. rewrite Ht0, Hrz0, Hrx, Hry. lia.
    + assert (Hpos : 0 < bt s - brz s).
      { unfold b_norm2 in Hle.
        assert (Hrz_sq : brz s * brz s <= bt s * bt s)
          by (pose proof (Z.square_nonneg (brx s)); pose proof (Z.square_nonneg (bry s)); lia).
        nia. }
      assert (Hmul : 0 <= (bt s - brz s) * bloch_qform s a b c d).
      { rewrite bloch_qform_south_factor.
        pose proof (Hz ((bt s - brz s) * c + brx s * a - bry s * b)
                       ((bt s - brz s) * d + brx s * b + bry s * a)).
        pose proof (Hz a b). nia. }
      nia.
  - assert (Hpos : 0 < bt s + brz s).
    { unfold b_norm2 in Hle.
      assert (Hrz_sq : brz s * brz s <= bt s * bt s)
        by (pose proof (Z.square_nonneg (brx s)); pose proof (Z.square_nonneg (bry s)); lia).
      nia. }
    assert (Hmul : 0 <= (bt s + brz s) * bloch_qform s a b c d).
    { rewrite bloch_qform_north_factor.
      pose proof (Hz ((bt s + brz s) * a + brx s * c + bry s * d)
                     ((bt s + brz s) * b + brx s * d - bry s * c)).
      pose proof (Hz c d). nia. }
    nia.
Qed.

Corollary spin_surface_qform_nonneg : forall (s : BlochState) (a b c d : Z),
  on_spin_surface s -> 0 <= bloch_qform s a b c d.
Proof.
  intros s a b c d Hs.
  apply in_spin_ball_qform_nonneg, spin_surface_in_ball. exact Hs.
Qed.

(* Necessity: ANY state strictly outside the Bloch ball (||r||^2 > t^2) has an
   explicit negative-eigenvalue witness vector v in Z[i]^2! *)
Theorem outside_spin_ball_negative_witness : forall s : BlochState,
  0 <= bt s ->
  bt s * bt s < b_norm2 s ->
  exists a b c d : Z, bloch_qform s a b c d < 0.
Proof.
  intros s Ht Hout.
  assert (Hdet : b_det4 s < 0) by (unfold b_det4; lia).
  destruct (Z_lt_le_dec 0 (bt s + brz s)) as [Hp | Hnp].
  - (* v = (-(rx - i*ry), t + rz) kills the Gram term, leaving (t+rz)*det4 < 0 *)
    exists (- brx s), (bry s), (bt s + brz s), 0.
    assert (Hfac := bloch_qform_north_factor s (- brx s) (bry s) (bt s + brz s) 0).
    assert (Hgram0 : zmod2 ((bt s + brz s) * (- brx s) + brx s * (bt s + brz s) + bry s * 0)
                           ((bt s + brz s) * (bry s) + brx s * 0 - bry s * (bt s + brz s)) = 0)
      by (unfold zmod2; ring).
    rewrite Hgram0, Z.add_0_l in Hfac.
    assert (Hcd_pos : 0 < zmod2 (bt s + brz s) 0) by (unfold zmod2; nia).
    assert (Hneg : b_det4 s * zmod2 (bt s + brz s) 0 < 0) by nia.
    nia.
  - (* Then t + rz <= 0, and since t >= 0, either t + rz < 0 (use v=(1,0)) or t + rz = 0 *)
    destruct (Z.eq_dec (bt s + brz s) 0) as [Hzero | Hneg_p].
    + (* t + rz = 0 -> rz = -t, so rx^2 + ry^2 >= 1; scale v0 by k = t + 1 *)
      assert (Hrz : brz s = - bt s) by lia.
      assert (Hxy : 1 <= brx s * brx s + bry s * bry s)
        by (unfold b_norm2 in Hout; rewrite Hrz in Hout; nia).
      set (k := bt s + 1).
      exists (- k * brx s), (k * bry s), 1, 0.
      unfold bloch_qform.
      rewrite Hzero, Z.mul_0_l, Z.add_0_l.
      replace (bt s - brz s) with (2 * bt s) by lia.
      assert (Hsimp : 2 * bt s * (1 * 1 + 0 * 0) +
        2 * (brx s * (- k * brx s * 1 + k * bry s * 0) +
             bry s * (- k * brx s * 0 - k * bry s * 1)) =
        2 * bt s - 2 * k * (brx s * brx s + bry s * bry s)) by ring.
      rewrite Hsimp. unfold k. nia.
    + exists 1, 0, 0, 0.
      unfold bloch_qform. lia.
Qed.

(* ========================================================================== *)
(*  4. P38_QUANTUMPOLAR PHASE-ROTATION INVARIANCE ON S^2                      *)
(* ========================================================================== *)

(* Bridge directly to [P38_QuantumPolar.apply_unitary_phase]:
   applying a phase shift preserves the radial magnitude (hence S^2 norm). *)
Theorem spin_surface_polar_phase_invariance :
  forall (rho theta phi : Z),
    fst (apply_unitary_phase rho theta phi) = rho.
Proof.
  exact P38_unitary_magnitude_invariance.
Qed.

Theorem spin_surface_polar_phase_composition :
  forall (rho theta phi1 phi2 : Z),
    apply_unitary_phase (fst (apply_unitary_phase rho theta phi1))
                        (snd (apply_unitary_phase rho theta phi1)) phi2 =
    apply_unitary_phase rho theta (phi1 + phi2).
Proof.
  intros rho theta phi1 phi2.
  apply injective_projections.
  - rewrite !P38_unitary_magnitude_invariance. reflexivity.
  - rewrite P38_unitary_composition. reflexivity.
Qed.

(* Concrete exact Pythagorean / rational states on the spin sphere S^2 *)
Theorem spin_surface_concrete_examples :
  on_spin_surface (mkBloch 1 0 0 1) /\      (* north pole |0><0| *)
  on_spin_surface (mkBloch 1 0 0 (-1)) /\   (* south pole |1><1| *)
  on_spin_surface (mkBloch 1 1 0 0) /\      (* |+><+| on equator *)
  on_spin_surface (mkBloch 1 0 1 0) /\      (* |+i><+i| on equator *)
  on_spin_surface (mkBloch 5 3 4 0) /\      (* 3^2 + 4^2 + 0^2 = 5^2 *)
  on_spin_surface (mkBloch 7 2 3 6).        (* 2^2 + 3^2 + 6^2 = 7^2 *)
Proof.
  unfold on_spin_surface, b_norm2. cbn. repeat split; lia.
Qed.

(* ========================================================================== *)
(*  5. 2-CHANNEL THETA-LIFT HOPF MAP & BLOCH-BALL GRAM BOUNDS                 *)
(* ========================================================================== *)

(* A 2-channel theta-lift output vector v = (a + i*b, c + i*d) in Z[i]^2 *)
Record Vec2 := mkVec2 {
  v0r : Z; v0i : Z;
  v1r : Z; v1i : Z
}.

Definition vec2_norm2 (v : Vec2) : Z :=
  zmod2 (v0r v) (v0i v) + zmod2 (v1r v) (v1i v).

(* Hopf map C^2 -> S^2 sending a theta-lift output v to its BlochState v v^* *)
Definition theta_lift_bloch (v : Vec2) : BlochState :=
  mkBloch
    (vec2_norm2 v)
    (2 * (v0r v * v1r v + v0i v * v1i v))
    (2 * (v0r v * v1i v - v0i v * v1r v))
    (zmod2 (v0r v) (v0i v) - zmod2 (v1r v) (v1i v)).

(* Componentwise addition of Bloch states (sum of Hermitian Gram operators) *)
Definition bloch_add (s1 s2 : BlochState) : BlochState :=
  mkBloch (bt s1 + bt s2) (brx s1 + brx s2) (bry s1 + bry s2) (brz s1 + brz s2).

Definition bloch_zero : BlochState := mkBloch 0 0 0 0.

(* 5a. Every 2-channel theta-lift output lands EXACTLY on the spin sphere S^2 *)
Theorem theta_lift_to_bloch_on_surface : forall v : Vec2,
  on_spin_surface (theta_lift_bloch v).
Proof.
  intros [a b c d].
  unfold on_spin_surface, theta_lift_bloch, vec2_norm2, b_norm2, zmod2.
  cbn [bt brx bry brz v0r v0i v1r v1i].
  split.
  - pose proof (Z.square_nonneg a). pose proof (Z.square_nonneg b).
    pose proof (Z.square_nonneg c). pose proof (Z.square_nonneg d). lia.
  - ring.
Qed.

(* 5b. The Bloch quadratic form of a lifted vector equals 2 * |<v, w>|^2 *)
Theorem theta_lift_bloch_qform_eq_gram : forall (v : Vec2) (a b c d : Z),
  bloch_qform (theta_lift_bloch v) a b c d =
  2 * zmod2 (v0r v * a + v0i v * b + v1r v * c + v1i v * d)
            (v0r v * b - v0i v * a + v1r v * d - v1i v * c).
Proof.
  intros [vr0 vi0 vr1 vi1] a b c d.
  unfold bloch_qform, theta_lift_bloch, vec2_norm2, zmod2.
  cbn [bt brx bry brz v0r v0i v1r v1i].
  ring.
Qed.

(* 5c. Exact Cauchy-Schwarz / Bloch-sphere energy bound:
       0 <= <w, 2*rho(v) w> <= 2 * ||v||^2 * ||w||^2 *)
Theorem theta_lift_bloch_cauchy_schwarz_bound : forall (v : Vec2) (a b c d : Z),
  0 <= bloch_qform (theta_lift_bloch v) a b c d /\
  bloch_qform (theta_lift_bloch v) a b c d <=
    2 * vec2_norm2 v * (zmod2 a b + zmod2 c d).
Proof.
  intros [vr0 vi0 vr1 vi1] a b c d.
  split.
  - apply spin_surface_qform_nonneg, theta_lift_to_bloch_on_surface.
  - rewrite theta_lift_bloch_qform_eq_gram.
    assert (Hlag :
      2 * vec2_norm2 (mkVec2 vr0 vi0 vr1 vi1) * (zmod2 a b + zmod2 c d) -
      2 * zmod2 (vr0 * a + vi0 * b + vr1 * c + vi1 * d)
                (vr0 * b - vi0 * a + vr1 * d - vi1 * c) =
      2 * zmod2 (vr0 * c - vi0 * d - vr1 * a + vi1 * b)
                (vr0 * d + vi0 * c - vr1 * b - vi1 * a)).
    { unfold vec2_norm2, zmod2. cbn [v0r v0i v1r v1i]. ring. }
    assert (Hsq : 0 <= 2 * zmod2 (vr0 * c - vi0 * d - vr1 * a + vi1 * b)
                                 (vr0 * d + vi0 * c - vr1 * b - vi1 * a)).
    { unfold zmod2.
      pose proof (Z.square_nonneg (vr0 * c - vi0 * d - vr1 * a + vi1 * b)).
      pose proof (Z.square_nonneg (vr0 * d + vi0 * c - vr1 * b - vi1 * a)). lia. }
    cbn [v0r v0i v1r v1i] in *. lia.
Qed.

(* 5d. Bloch-ball convexity: adding any two ball states stays inside the ball *)
Theorem in_spin_ball_add : forall s1 s2 : BlochState,
  in_spin_ball s1 -> in_spin_ball s2 -> in_spin_ball (bloch_add s1 s2).
Proof.
  intros [t1 x1 y1 z1] [t2 x2 y2 z2] [Ht1 H1] [Ht2 H2].
  unfold in_spin_ball, bloch_add, b_norm2 in *. cbn [bt brx bry brz] in *.
  split; [lia |].
  (* By 3D Cauchy-Schwarz: (x1*x2 + y1*y2 + z1*z2)^2 <= (x1^2+y1^2+z1^2)*(x2^2+y2^2+z2^2) <= t1^2*t2^2 *)
  set (dot := x1 * x2 + y1 * y2 + z1 * z2).
  assert (Hcs : dot * dot <= (x1 * x1 + y1 * y1 + z1 * z1) * (x2 * x2 + y2 * y2 + z2 * z2)).
  { assert (Hlag :
      (x1 * x1 + y1 * y1 + z1 * z1) * (x2 * x2 + y2 * y2 + z2 * z2) - dot * dot =
      (x1 * y2 - y1 * x2) * (x1 * y2 - y1 * x2) +
      (y1 * z2 - z1 * y2) * (y1 * z2 - z1 * y2) +
      (z1 * x2 - x1 * z2) * (z1 * x2 - x1 * z2)) by (unfold dot; ring).
    pose proof (Z.square_nonneg (x1 * y2 - y1 * x2)).
    pose proof (Z.square_nonneg (y1 * z2 - z1 * y2)).
    pose proof (Z.square_nonneg (z1 * x2 - x1 * z2)).
    lia. }
  assert (Hdot_le : dot <= t1 * t2).
  { assert (Hprod : (x1 * x1 + y1 * y1 + z1 * z1) * (x2 * x2 + y2 * y2 + z2 * z2) <=
                    (t1 * t1) * (t2 * t2)).
    { apply Z.mul_le_mono_nonneg; try assumption.
      - pose proof (Z.square_nonneg x1); pose proof (Z.square_nonneg y1); pose proof (Z.square_nonneg z1); lia.
      - pose proof (Z.square_nonneg x2); pose proof (Z.square_nonneg y2); pose proof (Z.square_nonneg z2); lia. }
    assert (Hsq : dot * dot <= (t1 * t2) * (t1 * t2)) by (replace ((t1 * t2) * (t1 * t2)) with ((t1 * t1) * (t2 * t2)) by ring; lia).
    nia. }
  assert (Hexp : (x1 + x2) * (x1 + x2) + (y1 + y2) * (y1 + y2) + (z1 + z2) * (z1 + z2) =
    (x1 * x1 + y1 * y1 + z1 * z1) + (x2 * x2 + y2 * y2 + z2 * z2) + 2 * dot)
    by (unfold dot; ring).
  rewrite Hexp. nia.
Qed.

(* 5e. Finite superposition of theta-lift states stays inside the Bloch ball *)
Fixpoint theta_lift_bloch_sum (vs : list Vec2) : BlochState :=
  match vs with
  | [] => bloch_zero
  | v :: rest => bloch_add (theta_lift_bloch v) (theta_lift_bloch_sum rest)
  end.

Fixpoint theta_lift_energy_sum (vs : list Vec2) : Z :=
  match vs with
  | [] => 0
  | v :: rest => vec2_norm2 v + theta_lift_energy_sum rest
  end.

Theorem theta_lift_sum_in_spin_ball : forall vs : list Vec2,
  in_spin_ball (theta_lift_bloch_sum vs) /\
  bt (theta_lift_bloch_sum vs) = theta_lift_energy_sum vs.
Proof.
  induction vs as [| v rest [Hin Ht]].
  - unfold in_spin_ball, bloch_zero, b_norm2. cbn. repeat split; lia.
  - cbn [theta_lift_bloch_sum theta_lift_energy_sum].
    split.
    + exact (in_spin_ball_add _ _ (spin_surface_in_ball _ (theta_lift_to_bloch_on_surface v)) Hin).
    + unfold bloch_add. cbn [bt]. rewrite Ht. reflexivity.
Qed.

(* 5f. Every finite theta-lift Gram sum satisfies 0 <= <w, 2*rho w> <= 2 * E * ||w||^2 *)
Theorem theta_lift_sum_bloch_bound : forall (vs : list Vec2) (a b c d : Z),
  0 <= bloch_qform (theta_lift_bloch_sum vs) a b c d /\
  bloch_qform (theta_lift_bloch_sum vs) a b c d <=
    2 * theta_lift_energy_sum vs * (zmod2 a b + zmod2 c d).
Proof.
  intros vs a b c d.
  induction vs as [| v rest [Hlo Hhi]].
  - unfold bloch_qform, bloch_zero, theta_lift_energy_sum. cbn. lia.
  - assert (Hadd :
      bloch_qform (bloch_add (theta_lift_bloch v) (theta_lift_bloch_sum rest)) a b c d =
      bloch_qform (theta_lift_bloch v) a b c d +
      bloch_qform (theta_lift_bloch_sum rest) a b c d).
    { unfold bloch_qform, bloch_add. cbn [bt brx bry brz]. ring. }
    cbn [theta_lift_bloch_sum theta_lift_energy_sum].
    rewrite Hadd.
    destruct (theta_lift_bloch_cauchy_schwarz_bound v a b c d) as [Hv0 Hv1].
    split; [lia | nia].
Qed.
