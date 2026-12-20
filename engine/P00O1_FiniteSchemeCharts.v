(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00O1_FiniteSchemeCharts.v — Finite Affine Schemes Spec(Z/mZ[x]/(f)),
 *   Dual-Number Ring Z[eps]/(eps^2), Zariski Tangent Spaces, Etale Rigidity,
 *   Idempotent Splitting & Finite Two-Chart Mayer-Vietoris Gluing.
 *
 *  CNN-placed extension of [P00O_UniversalDomains] and [N19_ResidueModLine]
 *  matching `EtaleCharts`, `ProperBaseChange/{LineCharts,SubringSplitting}`,
 *  `DenseSubfunctors`, and `Deformation/TangentCount` in finite form.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia List Bool.
From SBP Require Import N19_ResidueModLine P00O_UniversalDomains.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. FINITE DUAL-NUMBER RING Z[eps]/(eps^2) & HORNER TAYLOR DERIVATIVE      *)
(** ========================================================================= *)

Definition DualZ : Type := (Z * Z)%type.

Definition dual_add (a b : DualZ) : DualZ :=
  (fst a + fst b, snd a + snd b).

Definition dual_mul (a b : DualZ) : DualZ :=
  (fst a * fst b, fst a * snd b + snd a * fst b).

Definition dual_eps : DualZ := (0, 1).

Theorem dual_eps_sq_zero :
  dual_mul dual_eps dual_eps = (0, 0).
Proof.
  reflexivity.
Qed.

Theorem dual_mul_comm : forall a b,
  dual_mul a b = dual_mul b a.
Proof.
  intros [a1 a2] [b1 b2]. unfold dual_mul; cbn [fst snd].
  f_equal; ring.
Qed.

Theorem dual_mul_assoc : forall a b c,
  dual_mul (dual_mul a b) c = dual_mul a (dual_mul b c).
Proof.
  intros [a1 a2] [b1 b2] [c1 c2]. unfold dual_mul; cbn [fst snd].
  f_equal; ring.
Qed.

Fixpoint eval_poly (f : list Z) (x : Z) : Z :=
  match f with
  | [] => 0
  | c :: tl => c + x * eval_poly tl x
  end.

Fixpoint eval_poly_dual (f : list Z) (x : DualZ) : DualZ :=
  match f with
  | [] => (0, 0)
  | c :: tl => dual_add (c, 0) (dual_mul x (eval_poly_dual tl x))
  end.

Fixpoint poly_add (f g : list Z) : list Z :=
  match f, g with
  | [], _ => g
  | _, [] => f
  | a :: fa, b :: gb => (a + b) :: poly_add fa gb
  end.

Fixpoint deriv_poly (f : list Z) : list Z :=
  match f with
  | [] => []
  | _ :: tl => poly_add tl (0 :: deriv_poly tl)
  end.

Lemma eval_poly_add : forall f g x,
  eval_poly (poly_add f g) x = eval_poly f x + eval_poly g x.
Proof.
  induction f as [| a fa IH]; intros g x; destruct g as [| b gb]; simpl;
    [ring | ring | ring |].
  rewrite IH. ring.
Qed.

Theorem eval_poly_dual_taylor : forall f x dx,
  eval_poly_dual f (x, dx) = (eval_poly f x, eval_poly (deriv_poly f) x * dx).
Proof.
  induction f as [| c tl IH]; intros x dx; simpl.
  - f_equal; ring.
  - rewrite IH. unfold dual_add, dual_mul; cbn [fst snd].
    rewrite eval_poly_add. simpl.
    f_equal; ring.
Qed.

(** ========================================================================= *)
(** 2. FINITE AFFINE SCHEMES V(f), ZARISKI TANGENT SPACES & ETALE RIGIDITY    *)
(** ========================================================================= *)

Definition on_affine_scheme (m : Z) (f : list Z) (x : Z) : Prop :=
  res_eq m (eval_poly f x) 0.

Definition in_zariski_tangent (m : Z) (f : list Z) (x dx : Z) : Prop :=
  on_affine_scheme m f x /\ res_eq m (eval_poly (deriv_poly f) x * dx) 0.

Theorem zariski_tangent_iff_dual_point : forall m f x dx,
  (res_eq m (fst (eval_poly_dual f (x, dx))) 0 /\
   res_eq m (snd (eval_poly_dual f (x, dx))) 0) <->
  in_zariski_tangent m f x dx.
Proof.
  intros m f x dx. rewrite eval_poly_dual_taylor. reflexivity.
Qed.

Theorem etale_rigidity_unique_lift : forall m f x dx,
  0 < m ->
  res_unit m (eval_poly (deriv_poly f) x) ->
  in_zariski_tangent m f x dx ->
  res_eq m dx 0.
Proof.
  intros m f x dx Hm Hu [_ Htan].
  eapply res_unit_cancel; [exact Hm | exact Hu |].
  rewrite Z.mul_0_r. exact Htan.
Qed.

(** ========================================================================= *)
(** 3. IDEMPOTENT PARTITION & FINITE TWO-CHART MAYER-VIETORIS GLUING          *)
(** ========================================================================= *)

Theorem idempotent_ortho : forall m e,
  0 < m ->
  res_eq m (e * e) e ->
  res_eq m (e * (1 - e)) 0 /\
  res_eq m ((1 - e) * (1 - e)) (1 - e).
Proof.
  intros m e Hm He. split.
  - replace (e * (1 - e)) with (e - e * e) by ring.
    eapply res_eq_trans.
    + apply res_sub_compat; [exact Hm | apply res_eq_refl | exact He].
    + replace (e - e) with 0 by ring. apply res_eq_refl.
  - replace ((1 - e) * (1 - e)) with ((1 - 2 * e) + e * e) by ring.
    eapply res_eq_trans.
    + apply res_add_compat; [exact Hm | apply res_eq_refl | exact He].
    + replace (1 - 2 * e + e) with (1 - e) by ring. apply res_eq_refl.
Qed.

Theorem idempotent_split_unique : forall m e,
  0 < m ->
  (forall a, res_eq m a (e * a + (1 - e) * a)) /\
  (forall a b,
     res_eq m (e * a) (e * b) ->
     res_eq m ((1 - e) * a) ((1 - e) * b) ->
     res_eq m a b).
Proof.
  intros m e Hm. split.
  - intros a. replace a with (e * a + (1 - e) * a) at 1 by ring. apply res_eq_refl.
  - intros a b H1 H2.
    replace a with (e * a + (1 - e) * a) by ring.
    replace b with (e * b + (1 - e) * b) by ring.
    apply res_add_compat; assumption.
Qed.

Definition mv_glue {X Y : Type} (U : X -> bool) (fU fV : X -> Y) (x : X) : Y :=
  if U x then fU x else fV x.

Theorem mayer_vietoris_finite_glue :
  forall {X Y : Type} (U V : X -> bool) (fU fV : X -> Y),
  (forall x, U x = true -> V x = true -> fU x = fV x) ->
  forall g : X -> Y,
  (forall x, U x = true -> g x = fU x) ->
  (forall x, V x = true -> g x = fV x) ->
  forall x, (U x = true \/ V x = true) ->
    g x = mv_glue U fU fV x /\
    (U x = true -> mv_glue U fU fV x = fU x) /\
    (V x = true -> mv_glue U fU fV x = fV x).
Proof.
  intros X Y U V fU fV Hover g HgU HgV x Hcov.
  unfold mv_glue. destruct (U x) eqn:HU.
  - split; [apply HgU; exact HU |].
    split; [intros _; reflexivity |].
    intros HV. apply Hover; [exact HU | exact HV].
  - destruct Hcov as [Hc | HV]; [congruence |].
    split; [apply HgV; exact HV |].
    split; [intros Hc; congruence |].
    intros _; reflexivity.
Qed.

Definition in_bool {X : Type} (eq_dec : forall x y : X, {x = y} + {x <> y})
    (x : X) (l : list X) : bool :=
  if in_dec eq_dec x l then true else false.

Lemma filter_split_length : forall {X : Type} (p : X -> bool) (l : list X),
  (length (filter (fun x => negb (p x)) l) + length (filter p l) = length l)%nat.
Proof.
  intros X p l. induction l as [| x xs IH]; simpl; [reflexivity |].
  destruct (p x); simpl; lia.
Qed.

Theorem mayer_vietoris_nodup_count :
  forall {X : Type} (eq_dec : forall x y : X, {x = y} + {x <> y}) (u v : list X),
  (length u + length v =
   length (u ++ filter (fun x => negb (in_bool eq_dec x u)) v) +
   length (filter (fun x => in_bool eq_dec x u) v))%nat.
Proof.
  intros X eq_dec u v.
  rewrite length_app.
  pose proof (filter_split_length (fun x => in_bool eq_dec x u) v) as Hflt.
  lia.
Qed.
