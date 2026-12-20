(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00U_KuttakaNumberField.v — Quadratic Number-Field Cylinders via
 *   *Kuttaka* / Pell Units, Multiplicative Norm & Normalized Height
 *
 *  Base [P00*] number-field cylinder layer (depends only on [Stdlib] +
 *  [N13_SignedCFLine] + [P00S_ProjCylinder] + [P00T_ArakelovDivisor]):
 *    1. Quadratic order [Z[sqrt D]] with Brahmagupta-Fibonacci multiplicative
 *       norm [qi_norm_mul] and conjugation identity [qi_mul_conj].
 *    2. *Kuttaka* / Pell unit group ([qi_norm D u = +-1]): closed under
 *       multiplication, conjugation, and powers; explicit [D = 2] fundamental
 *       unit [(1, 1)] generating [x^2 - 2*y^2 = (-1)^n].
 *    3. Degree-2 normalized log-height [quad_abs_height]: exact additivity
 *       under multiplication, vanishing on all Pell units, rebase scaling,
 *       and quadratic discriminant box count.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Lia Reals Lra.
Import ListNotations.
From SBP Require Import N13_SignedCFLine N19_ResidueModLine N20_AffineCocycleLine
                        P00S_ProjCylinder P00T_ArakelovDivisor.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. QUADRATIC ORDER Z[sqrt D] & MULTIPLICATIVE NORM                        *)
(** ========================================================================= *)

(** Element [a + b * sqrt D] represented as [(a, b) : Z * Z]. *)
Definition QuadInt : Type := (Z * Z)%type.

Definition qi_one : QuadInt := (1, 0).

Definition qi_add (x y : QuadInt) : QuadInt :=
  (fst x + fst y, snd x + snd y).

Definition qi_neg (x : QuadInt) : QuadInt :=
  (- fst x, - snd x).

Definition qi_conj (x : QuadInt) : QuadInt :=
  (fst x, - snd x).

Definition qi_mul (D : Z) (x y : QuadInt) : QuadInt :=
  (fst x * fst y + D * snd x * snd y,
   fst x * snd y + snd x * fst y).

Fixpoint qi_pow (D : Z) (x : QuadInt) (n : nat) : QuadInt :=
  match n with
  | 0%nat => qi_one
  | S k => qi_mul D x (qi_pow D x k)
  end.

Definition qi_norm (D : Z) (x : QuadInt) : Z :=
  fst x * fst x - D * snd x * snd x.

Definition qi_trace (x : QuadInt) : Z :=
  2 * fst x.

(** Brahmagupta-Fibonacci / quadratic norm multiplicativity. *)
Theorem qi_norm_mul : forall D x y,
  qi_norm D (qi_mul D x y) = qi_norm D x * qi_norm D y.
Proof.
  intros D [a1 b1] [a2 b2]. unfold qi_norm, qi_mul; simpl. ring.
Qed.

Theorem qi_norm_conj : forall D x,
  qi_norm D (qi_conj x) = qi_norm D x.
Proof.
  intros D [a b]. unfold qi_norm, qi_conj; simpl. ring.
Qed.

Theorem qi_mul_conj : forall D x,
  qi_mul D x (qi_conj x) = (qi_norm D x, 0).
Proof.
  intros D [a b]. unfold qi_mul, qi_conj, qi_norm; simpl. f_equal; ring.
Qed.

Theorem qi_norm_pow : forall D x n,
  qi_norm D (qi_pow D x n) = (qi_norm D x) ^ (Z.of_nat n).
Proof.
  intros D x n. induction n as [| k IH]; cbn [qi_pow].
  - unfold qi_norm, qi_one; cbn [fst snd Z.of_nat Z.pow]. ring.
  - rewrite qi_norm_mul, IH, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.

(** ========================================================================= *)
(** 2. KUTTAKA / PELL UNIT GROUP (N(u) = +-1)                                 *)
(** ========================================================================= *)

Definition is_pell_unit (D : Z) (u : QuadInt) : Prop :=
  qi_norm D u = 1 \/ qi_norm D u = -1.

Theorem pell_unit_one : forall D, is_pell_unit D qi_one.
Proof.
  intros D. left. unfold qi_norm, qi_one; cbn [fst snd]. ring.
Qed.

Theorem pell_unit_mul_closed : forall D u v,
  is_pell_unit D u -> is_pell_unit D v -> is_pell_unit D (qi_mul D u v).
Proof.
  intros D u v [Hu | Hu] [Hv | Hv]; unfold is_pell_unit;
    rewrite qi_norm_mul, Hu, Hv; lia.
Qed.

Theorem pell_unit_conj_closed : forall D u,
  is_pell_unit D u -> is_pell_unit D (qi_conj u).
Proof.
  intros D u Hu. unfold is_pell_unit in *. rewrite qi_norm_conj. exact Hu.
Qed.

Theorem pell_unit_pow_closed : forall D u n,
  is_pell_unit D u -> is_pell_unit D (qi_pow D u n).
Proof.
  intros D u n Hu. induction n as [| k IH]; simpl.
  - apply pell_unit_one.
  - apply pell_unit_mul_closed; assumption.
Qed.

(** Exact *kuttaka* fundamental unit [(1, 1)] for [Q(sqrt 2)]:
    [qi_pow 2 (1, 1) n] solves [x^2 - 2*y^2 = (-1)^n] for every [n : nat]. *)
Theorem kuttaka_pell_sqrt2_orbit : forall n : nat,
  qi_norm 2 (qi_pow 2 (1, 1) n) = (-1) ^ Z.of_nat n /\
  is_pell_unit 2 (qi_pow 2 (1, 1) n).
Proof.
  intros n. split.
  - rewrite qi_norm_pow. unfold qi_norm; simpl. reflexivity.
  - apply pell_unit_pow_closed. right. unfold qi_norm; simpl. reflexivity.
Qed.

(** ========================================================================= *)
(** 3. DEGREE-2 NORMALIZED LOG-HEIGHT & QUADRATIC DISCRIMINANT COUNT          *)
(** ========================================================================= *)

Open Scope R_scope.

Definition quad_abs_height (lnB : R) (D : Z) (x : QuadInt) : R :=
  pc_log_rho lnB (Z.to_nat (Z.abs (qi_norm D x))) / 2.

(** Exact additivity of quadratic norm-height on the SBP log-cylinder. *)
Theorem quad_abs_height_mul : forall lnB D x y,
  qi_norm D x <> 0%Z -> qi_norm D y <> 0%Z ->
  quad_abs_height lnB D (qi_mul D x y) =
  quad_abs_height lnB D x + quad_abs_height lnB D y.
Proof.
  intros lnB D x y Hx Hy. unfold quad_abs_height.
  rewrite qi_norm_mul, Z.abs_mul, Z2Nat.inj_mul by lia.
  rewrite pc_log_rho_mul by lia. lra.
Qed.

(** Every Pell unit has exact norm-height [0] in every log-base [lnB <> 0]. *)
Theorem quad_abs_height_pell_unit_zero : forall lnB D u,
  lnB <> 0 -> is_pell_unit D u ->
  quad_abs_height lnB D u = 0.
Proof.
  intros lnB D u HlnB [Hu | Hu]; unfold quad_abs_height;
    rewrite Hu; replace (Z.to_nat (Z.abs _)) with 1%nat by reflexivity;
    rewrite (pc_log_rho_1 lnB HlnB); lra.
Qed.

(** Rebasing [lnB1 -> lnB2] scales [quad_abs_height] by [lnB1 / lnB2]. *)
Theorem quad_abs_height_rebase_scale : forall lnB1 lnB2 D x,
  lnB1 <> 0 -> lnB2 <> 0 ->
  quad_abs_height lnB2 D x = (lnB1 / lnB2) * quad_abs_height lnB1 D x.
Proof.
  intros lnB1 lnB2 D x H1 H2. unfold quad_abs_height, pc_log_rho.
  field; split; assumption.
Qed.

(** Quadratic discriminant count: any duplicate-free list of positive
    squarefree-order parameters [1 <= D <= X] has length [<= X]. *)
Theorem quad_discr_count_bound : forall (X : nat) (Ds : list nat),
  NoDup Ds ->
  (forall D, In D Ds -> (1 <= D <= X)%nat) ->
  (length Ds <= X)%nat.
Proof.
  intros X Ds Hnd Hbound.
  assert (Hincl : incl Ds (seq 1 X)).
  { intros D HD. apply in_seq. pose proof (Hbound D HD). lia. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hle.
  rewrite length_seq in Hle. exact Hle.
Qed.

(** ========================================================================= *)
(** 4. CONCRETE QUADRATIC GALOIS GROUP Gal(Q(sqrt D)/Q) ~= Z/2Z               *)
(** ========================================================================= *)

Open Scope Z_scope.

Definition quad_gal_act (s : bool) (x : QuadInt) : QuadInt :=
  if s then qi_conj x else x.

Definition quad_gal_sign (s : bool) : Z :=
  if s then -1 else 1.

Theorem quad_gal_act_id : forall x,
  quad_gal_act false x = x.
Proof. intros x. reflexivity. Qed.

Theorem quad_gal_act_comp : forall s1 s2 x,
  quad_gal_act (xorb s1 s2) x = quad_gal_act s1 (quad_gal_act s2 x).
Proof.
  intros [|] [|] [a b]; unfold quad_gal_act, qi_conj; cbn [xorb fst snd];
    f_equal; ring.
Qed.

Theorem quad_gal_act_add : forall s x y,
  quad_gal_act s (qi_add x y) = qi_add (quad_gal_act s x) (quad_gal_act s y).
Proof.
  intros [|] [a1 b1] [a2 b2]; unfold quad_gal_act, qi_add, qi_conj;
    cbn [fst snd]; f_equal; ring.
Qed.

Theorem quad_gal_act_mul : forall s D x y,
  quad_gal_act s (qi_mul D x y) = qi_mul D (quad_gal_act s x) (quad_gal_act s y).
Proof.
  intros [|] D [a1 b1] [a2 b2]; unfold quad_gal_act, qi_mul, qi_conj;
    cbn [fst snd]; f_equal; ring.
Qed.

Theorem quad_gal_act_norm : forall s D x,
  qi_norm D (quad_gal_act s x) = qi_norm D x.
Proof.
  intros [|] D x; [apply qi_norm_conj | reflexivity].
Qed.

(** The sign character [quad_gal_sign : Gal(Q(sqrt D)/Q) -> {+1, -1}] is a
    multiplicative residue character modulo every [m > 0]. *)
Theorem quad_gal_sign_is_res_char : forall m,
  0 < m -> is_res_char m xorb false quad_gal_sign.
Proof.
  intros m Hm. split.
  - apply res_eq_refl.
  - intros [|] [|]; unfold quad_gal_sign; cbn [xorb];
      apply res_eq_iff_divide; [exact Hm | | exact Hm | | exact Hm | | exact Hm |];
      exists 0; ring.
Qed.

(** ========================================================================= *)
(** 5. COMPACT S^1 CLOSURE OF THE QUADRATIC PELL HYPERBOLA                    *)
(** ========================================================================= *)

Open Scope R_scope.

Definition qi_pell_to_S1 (D : Z) (x : QuadInt) : R * R :=
  let a := IZR (fst x) in
  let b := IZR (snd x) in
  let d := IZR D in
  let r2 := a * a + d * b * b in
  ((a * a - d * b * b) / r2, (2 * a * b * sqrt d) / r2).

Lemma qi_pell_denom_pos : forall D x,
  (0 < D)%Z -> (fst x <> 0 \/ snd x <> 0)%Z ->
  0 < IZR (fst x) * IZR (fst x) + IZR D * IZR (snd x) * IZR (snd x).
Proof.
  intros D [a b] HD Hnz; simpl in *.
  assert (Hd : 0 < IZR D) by (apply IZR_lt; exact HD).
  destruct Hnz as [Ha | Hb].
  - assert (HaR : IZR a <> 0) by (intro H; apply Ha, eq_IZR; exact H).
    assert (Hb2 : 0 <= IZR b * IZR b) by nra.
    replace (IZR D * IZR b * IZR b) with (IZR D * (IZR b * IZR b)) by ring.
    nra.
  - assert (HbR : IZR b <> 0) by (intro H; apply Hb, eq_IZR; exact H).
    assert (Hb2 : 0 < IZR b * IZR b) by nra.
    replace (IZR D * IZR b * IZR b) with (IZR D * (IZR b * IZR b)) by ring.
    nra.
Qed.

Theorem qi_pell_to_S1_closure : forall D x,
  (0 < D)%Z -> (fst x <> 0 \/ snd x <> 0)%Z ->
  let '(X, Y) := qi_pell_to_S1 D x in
  (* 1. Exact unit-circle closure X^2 + Y^2 = 1 *)
  X * X + Y * Y = 1 /\
  (* 2. X-coordinate equals normalized Pell norm qi_norm D x / (a^2 + D*b^2) *)
  X = IZR (qi_norm D x) /
        (IZR (fst x) * IZR (fst x) + IZR D * IZR (snd x) * IZR (snd x)) /\
  (* 3. Galois conjugation mirror qi_conj reflects Y -> -Y *)
  qi_pell_to_S1 D (qi_conj x) = (X, - Y) /\
  (* 4. Rational unit (1, 0) sits at (1, 0); purely irrational (0, 1) at (-1, 0) *)
  qi_pell_to_S1 D (1%Z, 0%Z) = (1, 0) /\
  qi_pell_to_S1 D (0%Z, 1%Z) = (-1, 0).
Proof.
  intros D [a b] HD Hnz.
  pose proof (qi_pell_denom_pos D (a, b) HD Hnz) as Hden. simpl in Hden.
  assert (Hd : 0 < IZR D) by (apply IZR_lt; exact HD).
  assert (Hsq : sqrt (IZR D) * sqrt (IZR D) = IZR D) by (apply sqrt_def; lra).
  unfold qi_pell_to_S1, qi_norm, qi_conj; simpl.
  rewrite minus_IZR, !mult_IZR, opp_IZR.
  split.
  - replace (2 * IZR a * IZR b * sqrt (IZR D) /
              (IZR a * IZR a + IZR D * IZR b * IZR b) *
             (2 * IZR a * IZR b * sqrt (IZR D) /
              (IZR a * IZR a + IZR D * IZR b * IZR b)))
      with (4 * IZR a * IZR a * IZR b * IZR b * (sqrt (IZR D) * sqrt (IZR D)) /
             ((IZR a * IZR a + IZR D * IZR b * IZR b) *
              (IZR a * IZR a + IZR D * IZR b * IZR b))) by (field; lra).
    rewrite Hsq. field; lra.
  - split; [f_equal; ring |].
    split; [f_equal; field; lra |].
    split; [f_equal; field | f_equal; field; lra].
Qed.

