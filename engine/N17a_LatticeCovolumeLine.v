(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N17a_LatticeCovolumeLine.v — Pure 1D/2D Integer Lattice Covolume, Colength,
 *   Gram Discriminant, Smith Elementary Divisors, p-Neighbours & Minkowski Boxes
 *   (N17a pure N-series layer; CNN-placed extension of N13 + N13a + N17).
 *
 *  Built strictly on `Stdlib` + `N13_SignedCFLine` + `N13a_KuttakaSolverLine` +
 *  `N17_SiegelPigeonholeLine` (zero `P*` imports, zero `vm_compute`, zero
 *  `Admitted`, zero custom `Axiom`):
 *    1. 2D Lattice Gram matrix, adjugate, covolume (`|det|`) & colength (`N`).
 *    2. Multiplicativity of covolume/colength under sublattices and unimodular
 *       equivalence (`lat_sublattice_index_mul`, `lat_colength_mul`).
 *    3. Smith Normal Form / Elementary Divisors `(d1 | d2)` and shared GCD-divisor
 *       invariance (`lat_elem_div_covol`, `lat_elem_div_gcd_invariant`).
 *    4. `p`-Neighbour lattices, dual neighbours, and the `p + 1` distinct standard
 *       Hecke neighbours for `1 < p` (`lat_p_neighbour_dual`,
 *       `lat_std_neighbours_count`, `lat_std_neighbours_nodup`).
 *    5. Constructive Minkowski / Siegel lattice-box short vectors
 *       (`minkowski_linear_box_nonzero`, `minkowski_mod_lattice_collision`).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia List.
From SBP Require Import N13_SignedCFLine N13a_KuttakaSolverLine N17_SiegelPigeonholeLine.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. LATTICE BASIS MATRICES, GRAM DISCRIMINANT, COVOLUME & COLENGTH         *)
(** ========================================================================= *)

Definition mat2_trans (A : mat2) : mat2 :=
  mk_mat2 (m11 A) (m21 A) (m12 A) (m22 A).

Definition mat2_gram (A : mat2) : mat2 :=
  mat2_mul (mat2_trans A) A.

Definition lat_adj (A : mat2) : mat2 :=
  mk_mat2 (m22 A) (- m12 A) (- m21 A) (m11 A).

Definition mat2_scaleZ (k : Z) (A : mat2) : mat2 :=
  mk_mat2 (k * m11 A) (k * m12 A) (k * m21 A) (k * m22 A).

Definition lat_covol (A : mat2) : Z :=
  Z.abs (mat2_det A).

Definition lat_colength (A : mat2) : nat :=
  Z.to_nat (lat_covol A).

Definition mat2_is_unimod (U : mat2) : Prop :=
  mat2_det U = 1 \/ mat2_det U = -1.

Definition lat_vec_mul (A : mat2) (v : Z * Z) : Z * Z :=
  (m11 A * fst v + m12 A * snd v,
   m21 A * fst v + m22 A * snd v).

Definition lat_sublattice (A B : mat2) : Prop :=
  exists C : mat2, A = mat2_mul B C.

Definition lat_equiv (A B : mat2) : Prop :=
  exists U : mat2, mat2_is_unimod U /\ A = mat2_mul B U.

Definition lat_elem_div (A : mat2) (d1 d2 : Z) : Prop :=
  0 <= d1 /\ 0 <= d2 /\ (d1 | d2) /\
  exists U V : mat2,
    mat2_is_unimod U /\
    mat2_is_unimod V /\
    mat2_mul (mat2_mul U A) V = mk_mat2 d1 0 0 d2.

Definition lat_is_p_neighbour (p : Z) (A : mat2) : Prop :=
  0 < p /\ lat_covol A = p.

Definition lat_std_neighbours (p : Z) : list mat2 :=
  mk_mat2 p 0 0 1 ::
  map (fun r => mk_mat2 1 (Z.of_nat r) 0 p) (seq 0 (Z.to_nat p)).

Lemma mat2_mul_id_l : forall A, mat2_mul mat2_id A = A.
Proof.
  intros [a b c d]. unfold mat2_mul, mat2_id; cbn [m11 m12 m21 m22]. f_equal; ring.
Qed.

Lemma mat2_scaleZ_mul_l : forall k A B,
  mat2_mul (mat2_scaleZ k A) B = mat2_scaleZ k (mat2_mul A B).
Proof.
  intros k [a b c d] [e f g h].
  unfold mat2_scaleZ, mat2_mul; cbn [m11 m12 m21 m22]. f_equal; ring.
Qed.

Lemma mat2_scaleZ_mul_r : forall k A B,
  mat2_mul A (mat2_scaleZ k B) = mat2_scaleZ k (mat2_mul A B).
Proof.
  intros k [a b c d] [e f g h].
  unfold mat2_scaleZ, mat2_mul; cbn [m11 m12 m21 m22]. f_equal; ring.
Qed.

Theorem mat2_det_trans : forall A,
  mat2_det (mat2_trans A) = mat2_det A.
Proof.
  intros [a b c d]. unfold mat2_trans, mat2_det; cbn [m11 m12 m21 m22]. ring.
Qed.

Theorem lat_gram_det_sq : forall A,
  mat2_det (mat2_gram A) = mat2_det A * mat2_det A.
Proof.
  intros A. unfold mat2_gram. rewrite mat2_det_mul, mat2_det_trans. reflexivity.
Qed.

Theorem lat_gram_det_nonneg : forall A,
  0 <= mat2_det (mat2_gram A).
Proof.
  intros A. rewrite lat_gram_det_sq. nia.
Qed.

(** ========================================================================= *)
(** 2. MULTIPLICATIVITY OF COVOLUME & COLENGTH UNDER SUBLATTICES              *)
(** ========================================================================= *)

Theorem lat_covol_nonneg : forall A,
  0 <= lat_covol A.
Proof.
  intro A. unfold lat_covol. apply Z.abs_nonneg.
Qed.

Theorem lat_covol_mul : forall A B,
  lat_covol (mat2_mul A B) = lat_covol A * lat_covol B.
Proof.
  intros A B. unfold lat_covol.
  rewrite mat2_det_mul, Z.abs_mul. reflexivity.
Qed.

Theorem lat_covol_unimod_l : forall U A,
  mat2_is_unimod U ->
  lat_covol (mat2_mul U A) = lat_covol A.
Proof.
  intros U A [Hu | Hu]; rewrite lat_covol_mul; unfold lat_covol at 1;
    rewrite Hu; lia.
Qed.

Theorem lat_covol_unimod_r : forall A U,
  mat2_is_unimod U ->
  lat_covol (mat2_mul A U) = lat_covol A.
Proof.
  intros A U [Hu | Hu]; rewrite lat_covol_mul; unfold lat_covol at 2;
    rewrite Hu; lia.
Qed.

Theorem lat_covol_equiv : forall A B,
  lat_equiv A B ->
  lat_covol A = lat_covol B.
Proof.
  intros A B [U [HU ->]].
  apply lat_covol_unimod_r; exact HU.
Qed.

Theorem lat_sublattice_index_mul : forall A B C,
  A = mat2_mul B C ->
  lat_covol A = lat_covol B * lat_covol C /\ (lat_covol B | lat_covol A).
Proof.
  intros A B C ->.
  rewrite lat_covol_mul. split; [reflexivity |].
  exists (lat_covol C). ring.
Qed.

Theorem lat_colength_mul : forall A B,
  lat_colength (mat2_mul A B) = (lat_colength A * lat_colength B)%nat.
Proof.
  intros A B. unfold lat_colength.
  rewrite lat_covol_mul, Z2Nat.inj_mul;
    [reflexivity | apply lat_covol_nonneg | apply lat_covol_nonneg].
Qed.

(** ========================================================================= *)
(** 3. ADJUGATE DIAGONALIZATION & ELEMENTARY DIVISOR INVARIANCE               *)
(** ========================================================================= *)

Theorem lat_mul_adj_diag : forall A,
  mat2_mul A (lat_adj A) = mat2_scaleZ (mat2_det A) mat2_id.
Proof.
  intros [a b c d].
  unfold mat2_mul, lat_adj, mat2_scaleZ, mat2_id, mat2_det; cbn [m11 m12 m21 m22].
  f_equal; ring.
Qed.

Theorem lat_adj_mul_diag : forall A,
  mat2_mul (lat_adj A) A = mat2_scaleZ (mat2_det A) mat2_id.
Proof.
  intros [a b c d].
  unfold mat2_mul, lat_adj, mat2_scaleZ, mat2_id, mat2_det; cbn [m11 m12 m21 m22].
  f_equal; ring.
Qed.

Theorem lat_elem_div_covol : forall A d1 d2,
  lat_elem_div A d1 d2 ->
  lat_covol A = d1 * d2.
Proof.
  intros A d1 d2 [Hd1 [Hd2 [_ [U [V [HU [HV Heq]]]]]]].
  assert (Hcov : lat_covol (mat2_mul (mat2_mul U A) V) = lat_covol (mk_mat2 d1 0 0 d2))
    by (rewrite Heq; reflexivity).
  rewrite lat_covol_unimod_r, lat_covol_unimod_l in Hcov by assumption.
  rewrite Hcov. unfold lat_covol, mat2_det; cbn [m11 m12 m21 m22].
  replace (d1 * d2 - 0 * 0) with (d1 * d2) by ring.
  apply Z.abs_eq. nia.
Qed.

Lemma div_scaleZ_iff_opp : forall d1 s x,
  (s = 1 \/ s = -1) -> (d1 | s * x) -> (d1 | x).
Proof.
  intros d1 s x [-> | ->] H.
  - rewrite Z.mul_1_l in H; exact H.
  - replace x with (- (-1 * x)) by ring.
    apply Z.divide_opp_r; exact H.
Qed.

Theorem lat_elem_div_gcd_invariant : forall A d1 d2,
  lat_elem_div A d1 d2 ->
  (d1 | m11 A) /\ (d1 | m12 A) /\ (d1 | m21 A) /\ (d1 | m22 A).
Proof.
  intros A d1 d2 [_ [_ [[q Hq] [U [V [HU [HV Heq]]]]]]].
  set (D := mk_mat2 d1 0 0 d2).
  assert (HD_fact : D = mat2_scaleZ d1 (mk_mat2 1 0 0 q)).
  { unfold D, mat2_scaleZ; cbn [m11 m12 m21 m22]. rewrite Hq. f_equal; ring. }
  assert (Hleft : mat2_mul (mat2_mul (lat_adj U) (mat2_mul (mat2_mul U A) V)) (lat_adj V) =
                  mat2_scaleZ (mat2_det U * mat2_det V) A).
  { rewrite <- (mat2_mul_assoc U A V), (mat2_mul_assoc (lat_adj U) U (mat2_mul A V)).
    rewrite lat_adj_mul_diag, mat2_scaleZ_mul_l, mat2_mul_id_l.
    rewrite mat2_scaleZ_mul_l, <- mat2_mul_assoc, lat_mul_adj_diag, mat2_scaleZ_mul_r, mat2_mul_id_r.
    unfold mat2_scaleZ; destruct A as [a11 a12 a21 a22]; cbn [m11 m12 m21 m22]; f_equal; ring. }
  assert (Hright : mat2_mul (mat2_mul (lat_adj U) (mat2_mul (mat2_mul U A) V)) (lat_adj V) =
                   mat2_scaleZ d1 (mat2_mul (mat2_mul (lat_adj U) (mk_mat2 1 0 0 q)) (lat_adj V))).
  { fold D in Heq. rewrite Heq, HD_fact.
    rewrite mat2_scaleZ_mul_r, !mat2_scaleZ_mul_l. reflexivity. }
  pose (B := mat2_mul (mat2_mul (lat_adj U) (mk_mat2 1 0 0 q)) (lat_adj V)).
  assert (Hmat : mat2_scaleZ (mat2_det U * mat2_det V) A = mat2_scaleZ d1 B)
    by (unfold B; rewrite <- Hleft, Hright; reflexivity).
  assert (Hs : mat2_det U * mat2_det V = 1 \/ mat2_det U * mat2_det V = -1)
    by (destruct HU as [-> | ->]; destruct HV as [-> | ->]; lia).
  assert (E11 : mat2_det U * mat2_det V * m11 A = d1 * m11 B)
    by (exact (f_equal m11 Hmat)).
  assert (E12 : mat2_det U * mat2_det V * m12 A = d1 * m12 B)
    by (exact (f_equal m12 Hmat)).
  assert (E21 : mat2_det U * mat2_det V * m21 A = d1 * m21 B)
    by (exact (f_equal m21 Hmat)).
  assert (E22 : mat2_det U * mat2_det V * m22 A = d1 * m22 B)
    by (exact (f_equal m22 Hmat)).
  repeat split.
  - apply div_scaleZ_iff_opp with (mat2_det U * mat2_det V); [exact Hs | exists (m11 B); rewrite E11, Z.mul_comm; reflexivity].
  - apply div_scaleZ_iff_opp with (mat2_det U * mat2_det V); [exact Hs | exists (m12 B); rewrite E12, Z.mul_comm; reflexivity].
  - apply div_scaleZ_iff_opp with (mat2_det U * mat2_det V); [exact Hs | exists (m21 B); rewrite E21, Z.mul_comm; reflexivity].
  - apply div_scaleZ_iff_opp with (mat2_det U * mat2_det V); [exact Hs | exists (m22 B); rewrite E22, Z.mul_comm; reflexivity].
Qed.

(** ========================================================================= *)
(** 4. p-NEIGHBOUR LATTICES & THE p + 1 DISTINCT STANDARD HECKE NEIGHBOURS    *)
(** ========================================================================= *)

Theorem lat_det_adj : forall A,
  mat2_det (lat_adj A) = mat2_det A.
Proof.
  intros [a b c d]. unfold lat_adj, mat2_det; cbn [m11 m12 m21 m22]. ring.
Qed.

Theorem lat_p_neighbour_dual : forall p A,
  lat_is_p_neighbour p A ->
  lat_is_p_neighbour p (lat_adj A) /\
  (mat2_mul A (lat_adj A) = mk_mat2 p 0 0 p \/
   mat2_mul A (lat_adj A) = mk_mat2 (- p) 0 0 (- p)).
Proof.
  intros p A [Hp Hcov]. split.
  - split; [exact Hp |]. unfold lat_covol. rewrite lat_det_adj. exact Hcov.
  - rewrite lat_mul_adj_diag. unfold mat2_scaleZ, mat2_id; cbn [m11 m12 m21 m22].
    unfold lat_covol in Hcov.
    assert (Hdet : mat2_det A = p \/ mat2_det A = - p) by lia.
    destruct Hdet as [-> | ->]; [left | right]; f_equal; ring.
Qed.

Theorem lat_std_neighbours_count : forall p,
  0 < p ->
  length (lat_std_neighbours p) = S (Z.to_nat p).
Proof.
  intros p _. unfold lat_std_neighbours.
  cbn [length]. rewrite length_map, length_seq. reflexivity.
Qed.

Theorem lat_std_neighbours_all_index_p : forall p A,
  0 < p ->
  In A (lat_std_neighbours p) ->
  lat_is_p_neighbour p A.
Proof.
  intros p A Hp Hin. unfold lat_std_neighbours in Hin.
  destruct Hin as [<- | Hmap].
  - split; [exact Hp |].
    unfold lat_covol, mat2_det; cbn [m11 m12 m21 m22]. lia.
  - apply in_map_iff in Hmap as [r [<- Hr]].
    split; [exact Hp |].
    unfold lat_covol, mat2_det; cbn [m11 m12 m21 m22]. lia.
Qed.

Theorem lat_std_neighbours_nodup : forall p,
  1 < p ->
  NoDup (lat_std_neighbours p).
Proof.
  intros p Hp. unfold lat_std_neighbours.
  constructor.
  - intros Hin. apply in_map_iff in Hin as [r [Heq _]].
    assert (Hm : m11 (mk_mat2 1 (Z.of_nat r) 0 p) = m11 (mk_mat2 p 0 0 1))
      by (rewrite Heq; reflexivity).
    cbn [m11] in Hm. lia.
  - apply NoDup_map_inj; [| apply seq_NoDup].
    intros r1 r2 Heq.
    assert (Hm : m12 (mk_mat2 1 (Z.of_nat r1) 0 p) = m12 (mk_mat2 1 (Z.of_nat r2) 0 p))
      by (rewrite Heq; reflexivity).
    cbn [m12] in Hm. lia.
Qed.

(** ========================================================================= *)
(** 5. MINKOWSKI / SIEGEL LATTICE-BOX SHORT VECTORS                           *)
(** ========================================================================= *)

Theorem minkowski_linear_box_nonzero :
  forall (M N B H : nat) (A : list (list Z)),
    length A = M ->
    (forall r, In r A -> length r = N /\ forall a, In a r -> Z.abs a <= Z.of_nat B) ->
    ((2 * (N * B * H) + 1) ^ M < (S H) ^ N)%nat ->
    exists x : list Z,
      length x = N /\
      x <> repeat 0 N /\
      mat_vec_Z A x = repeat 0 M /\
      (forall v, In v x -> Z.abs v <= Z.of_nat H).
Proof.
  intros M N B H A HlenA Hrows Hcard.
  apply (siegel_lemma M N B H A); assumption.
Qed.

Theorem minkowski_mod_lattice_collision :
  forall (m R : nat) (a b : Z),
    (0 < Z.of_nat m) ->
    (m < (S R) * (S R))%nat ->
    exists x y : Z,
      (x <> 0 \/ y <> 0) /\
      Z.abs x <= Z.of_nat R /\
      Z.abs y <= Z.of_nat R /\
      (Z.of_nat m | a * x + b * y).
Proof.
  intros m R a b Hm Hcard.
  set (M := Z.of_nat m).
  set (dom := cart_pow (box_1d R) 2%nat).
  set (cod := map Z.of_nat (seq 0%nat m)).
  set (f := fun v : list Z => (a * nth 0%nat v 0 + b * nth 1%nat v 0) mod M).
  destruct (box_1d_spec R) as [Hb_len [Hb_nd Hb_in]].
  assert (Hdom_nd : NoDup dom) by (apply cart_pow_NoDup; exact Hb_nd).
  assert (Hdom_len : length dom = ((S R) * (S R))%nat).
  { unfold dom. rewrite cart_pow_length, Hb_len. simpl. nia. }
  assert (Hcod_len : length cod = m).
  { unfold cod. rewrite length_map, length_seq. reflexivity. }
  assert (Hmap : forall v, In v dom -> In (f v) cod).
  { intros v _. unfold cod. apply in_map_iff.
    exists (Z.to_nat (f v)).
    pose proof (Z.mod_pos_bound (a * nth 0%nat v 0 + b * nth 1%nat v 0) M Hm) as Hbd.
    change ((a * nth 0%nat v 0 + b * nth 1%nat v 0) mod M) with (f v) in Hbd.
    unfold M in Hbd.
    split; [lia | apply in_seq; lia]. }
  destruct (pigeonhole_list (list_eq_dec Z.eq_dec) Z.eq_dec f dom cod Hdom_nd Hmap
              ltac:(rewrite Hcod_len, Hdom_len; exact Hcard)) as [v1 [v2 [Hv1 [Hv2 [Hne Hfeq]]]]].
  apply in_cart_pow_iff in Hv1 as [Hv1_len Hv1_in].
  apply in_cart_pow_iff in Hv2 as [Hv2_len Hv2_in].
  destruct v1 as [| x1 [| y1 [| ? ?]]]; try (cbn [length] in Hv1_len; discriminate).
  destruct v2 as [| x2 [| y2 [| ? ?]]]; try (cbn [length] in Hv2_len; discriminate).
  assert (Hx1 : 0 <= x1 <= Z.of_nat R) by (apply Hb_in, Hv1_in; left; reflexivity).
  assert (Hy1 : 0 <= y1 <= Z.of_nat R) by (apply Hb_in, Hv1_in; right; left; reflexivity).
  assert (Hx2 : 0 <= x2 <= Z.of_nat R) by (apply Hb_in, Hv2_in; left; reflexivity).
  assert (Hy2 : 0 <= y2 <= Z.of_nat R) by (apply Hb_in, Hv2_in; right; left; reflexivity).
  exists (x1 - x2), (y1 - y2). repeat split; [| lia | lia |].
  - destruct (Z.eq_dec x1 x2) as [Ex | Nx]; [| left; lia].
    destruct (Z.eq_dec y1 y2) as [Ey | Ny]; [| right; lia].
    subst x2 y2. exfalso; exact (Hne eq_refl).
  - unfold f in Hfeq. cbn [nth] in Hfeq.
    pose proof (Z.div_mod (a * x1 + b * y1) M ltac:(unfold M; lia)) as Hdm1.
    pose proof (Z.div_mod (a * x2 + b * y2) M ltac:(unfold M; lia)) as Hdm2.
    exists ((a * x1 + b * y1) / M - (a * x2 + b * y2) / M).
    replace (a * (x1 - x2) + b * (y1 - y2)) with ((a * x1 + b * y1) - (a * x2 + b * y2)) by ring.
    rewrite Hdm1 at 1. rewrite Hdm2 at 1. rewrite Hfeq. ring.
Qed.
