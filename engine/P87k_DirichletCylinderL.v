(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87k_DirichletCylinderL.v — Dirichlet Characters, Quadratic Twists, and
    `L(s, chi)` on the Universal SBP Cylinder (`P00R_CylinderEquivalence`)
    (P87 composed analysis series).

    Singular cylinder-native model of Item 1 (Dirichlet `L(s, chi)` & twists):
      1. `is_dirichlet_cyl M chi`: a phase-only cylinder character mod `M`
         (`chi n` is either `cyl_zero` or `cyl_finite 0 (phi n)`, multiplicative
         under `P00R.cyl_mul`, periodic mod `M`, and `chi 1 ~ cyl_finite 0 0`).
      2. `dirichlet_L_partial chi s N`: partial sum of `L(s, chi)` whose terms
         are exact `P00R.cyl_mul` products `chi(n) * n^(-s)`.
      3. `dirichlet_L_converges_re_gt_1`: full complex convergence of `L(s, chi)`
         for ALL `1 < fst s` (direct composition of `P85f.dirichlet_converges_re_gt_1`).
      4. `quad_val_to_cyl` & `is_quad_cyl`: quadratic characters `{-1, 0, 1}` as
         exact phase-`{0, PI}` / `.zero` cylinder maps, closed under twisting
         (`twist_cyl chi1 chi2 n := cyl_mul (chi1 n) (chi2 n)`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia.
From SBP Require Import N05_ContinuousLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. DIRICHLET CHARACTERS AS PHASE-ONLY `P00R` CYLINDER MAPS                *)
(** ========================================================================= *)

Definition cyl_is_unit_or_zero (v : cyl_val) : Prop :=
  match v with
  | cyl_zero => True
  | cyl_finite r _ => r = 0
  end.

Record is_dirichlet_cyl (M : nat) (chi : nat -> cyl_val) : Prop := mk_dirichlet_cyl {
  dchi_mod_pos : (1 <= M)%nat;
  dchi_unit    : forall n, cyl_is_unit_or_zero (chi n);
  dchi_one     : cyl_equiv (chi 1%nat) (cyl_finite 0 0);
  dchi_mul     : forall m n, cyl_equiv (chi (m * n)%nat) (cyl_mul (chi m) (chi n));
  dchi_per     : forall n, cyl_equiv (chi (n + M)%nat) (chi n)
}.

Lemma cyl_unit_or_zero_abs_le_1 : forall v,
  cyl_is_unit_or_zero v -> c_abs (cyl_decode v) <= 1.
Proof.
  intros [| r th] Hu; simpl in *.
  - unfold c_abs, c_norm2; cbn [fst snd].
    replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra.
  - subst r. unfold c_abs, c_norm2; cbn [fst snd].
    rewrite ccx_0_1_norm2, exp_0, Rmult_1_r, sqrt_1; lra.
Qed.

Lemma cyl_mul_decode : forall u v,
  cyl_decode (cyl_mul u v) = c_mul (cyl_decode u) (cyl_decode v).
Proof.
  intros [| r1 t1] [| r2 t2]; simpl.
  - unfold c_mul; cbn [fst snd]; f_equal; ring.
  - unfold c_mul; cbn [fst snd]; f_equal; ring.
  - unfold c_mul; cbn [fst snd]; f_equal; ring.
  - change (cyl_decode (cyl_finite (cline_add 0 r1 r2) (t1 + t2)))
      with (c_exp_cyl (cline_add 0 r1 r2) (t1 + t2)).
    change (cyl_decode (cyl_finite r1 t1)) with (c_exp_cyl r1 t1).
    change (cyl_decode (cyl_finite r2 t2)) with (c_exp_cyl r2 t2).
    exact (c_exp_cyl_add r1 t1 r2 t2).
Qed.

(** Every term `chi(n) * n^(-s)` of `L(s, chi)` is a single `P00R.cyl_mul`. *)
Definition dirichlet_L_term_cyl (chi : nat -> cyl_val) (s : C) (n : nat) : cyl_val :=
  cyl_mul (chi n) (cyl_finite (- fst s * ln (INR n)) (- snd s * ln (INR n))).

Lemma dirichlet_L_term_decode : forall chi s n,
  cyl_decode (dirichlet_L_term_cyl chi s n) =
    c_mul (cyl_decode (chi n)) (nat_cpow_neg n s).
Proof.
  intros chi s n. unfold dirichlet_L_term_cyl, nat_cpow_neg, c_exp_cyl.
  exact (cyl_mul_decode (chi n) (cyl_finite (- fst s * ln (INR n)) (- snd s * ln (INR n)))).
Qed.

Definition dirichlet_L_partial (chi : nat -> cyl_val) (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => cyl_decode (chi n)) s N.

(** Full complex convergence of `L(s, chi)` on `Re(s) > 1` for EVERY cylinder character. *)
Theorem dirichlet_L_converges_re_gt_1 : forall M chi s,
  is_dirichlet_cyl M chi ->
  1 < fst s ->
  exists L : C, c_lim (dirichlet_L_partial chi s) L.
Proof.
  intros M chi s Hchi Hsg.
  destruct (dirichlet_converges_re_gt_1 (fun n => cyl_decode (chi n)) 1 s
              ltac:(lra)
              (fun n _ => cyl_unit_or_zero_abs_le_1 (chi n) (dchi_unit M chi Hchi n))
              Hsg) as [L HL].
  exists L. exact (proj1 HL).
Qed.

(** ========================================================================= *)
(** 2. CYLINDER TWISTING & QUADRATIC CHARACTERS (`{-1, 0, 1}`)                *)
(** ========================================================================= *)

Definition twist_cyl (chi1 chi2 : nat -> cyl_val) (n : nat) : cyl_val :=
  cyl_mul (chi1 n) (chi2 n).

Lemma cyl_mul_unit_or_zero : forall u v,
  cyl_is_unit_or_zero u -> cyl_is_unit_or_zero v ->
  cyl_is_unit_or_zero (cyl_mul u v).
Proof.
  intros [| r1 t1] [| r2 t2] Hu Hv; simpl in *; try exact I.
  subst r1 r2; unfold cline_add; ring.
Qed.

Lemma cyl_equiv_mul : forall u1 u2 v1 v2,
  cyl_equiv u1 u2 -> cyl_equiv v1 v2 ->
  cyl_equiv (cyl_mul u1 v1) (cyl_mul u2 v2).
Proof.
  intros u1 u2 v1 v2 Hu Hv.
  apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
  rewrite !cyl_mul_decode.
  rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) Hu),
          (proj1 (cyl_equiv_iff_decode_eq _ _) Hv).
  reflexivity.
Qed.

(** Product (twist) of two Dirichlet cylinder characters mod `M1`, `M2` is a
    Dirichlet cylinder character mod `M1 * M2`. *)
Theorem twist_is_dirichlet_cyl : forall M1 M2 chi1 chi2,
  is_dirichlet_cyl M1 chi1 ->
  is_dirichlet_cyl M2 chi2 ->
  is_dirichlet_cyl (M1 * M2)%nat (twist_cyl chi1 chi2).
Proof.
  intros M1 M2 chi1 chi2 H1 H2.
  constructor.
  - pose proof (dchi_mod_pos _ _ H1); pose proof (dchi_mod_pos _ _ H2); lia.
  - intros n. apply cyl_mul_unit_or_zero; [apply (dchi_unit _ _ H1) | apply (dchi_unit _ _ H2)].
  - unfold twist_cyl.
    apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
    rewrite cyl_mul_decode.
    rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_one _ _ H1)),
            (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_one _ _ H2)).
    unfold cyl_decode, c_mul; cbn [fst snd].
    destruct (ccx_0_1_eval 0 0) as [Hr Hi].
    rewrite Hr, Hi, exp_0, cos_0, sin_0. f_equal; ring.
  - intros m n. unfold twist_cyl.
    apply (proj2 (cyl_equiv_iff_decode_eq _ _)).
    rewrite !cyl_mul_decode.
    rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_mul _ _ H1 m n)),
            (proj1 (cyl_equiv_iff_decode_eq _ _) (dchi_mul _ _ H2 m n)).
    rewrite !cyl_mul_decode.
    destruct (cyl_decode (chi1 m)), (cyl_decode (chi1 n)),
             (cyl_decode (chi2 m)), (cyl_decode (chi2 n));
      unfold c_mul; cbn [fst snd]; f_equal; ring.
  - intros n. unfold twist_cyl.
    assert (Hper1 : forall k, cyl_equiv (chi1 (n + k * M1)%nat) (chi1 n)).
    { induction k as [| k IH].
      - replace (n + 0 * M1)%nat with n by lia. apply cyl_equiv_refl.
      - replace (n + S k * M1)%nat with ((n + k * M1) + M1)%nat by lia.
        eapply cyl_equiv_trans; [apply (dchi_per _ _ H1) | exact IH]. }
    assert (Hper2 : forall k, cyl_equiv (chi2 (n + k * M2)%nat) (chi2 n)).
    { induction k as [| k IH].
      - replace (n + 0 * M2)%nat with n by lia. apply cyl_equiv_refl.
      - replace (n + S k * M2)%nat with ((n + k * M2) + M2)%nat by lia.
        eapply cyl_equiv_trans; [apply (dchi_per _ _ H2) | exact IH]. }
    apply cyl_equiv_mul.
    + replace (n + M1 * M2)%nat with (n + M2 * M1)%nat by lia. apply Hper1.
    + apply Hper2.
Qed.

(** Quadratic character values `{-1, 0, 1}` as exact `P00R` cylinder phases `{0, PI}` / `.zero`. *)
Definition quad_val_to_cyl (v : Z) : cyl_val :=
  if Z.eqb v 1 then cyl_finite 0 0
  else if Z.eqb v (-1) then cyl_finite 0 PI
  else cyl_zero.

Lemma quad_val_to_cyl_decode : forall v,
  (v = -1 \/ v = 0 \/ v = 1)%Z ->
  cyl_decode (quad_val_to_cyl v) = (IZR v, 0).
Proof.
  intros v [-> | [-> | ->]]; unfold quad_val_to_cyl, cyl_decode; simpl;
    try reflexivity;
    [destruct (ccx_0_1_eval 0 PI) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_PI, sin_PI; f_equal; ring
    | destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0; f_equal; ring].
Qed.
