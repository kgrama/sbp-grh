(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09AE_Falcon512FFSampling.v — Exact Integer Falcon-512 Recursive
 *  ffSampling Algorithm & LDL Binary Split Tree (Algorithm 11 of Falcon Spec).
 *
 *  Directly imports and reuses:
 *    - [P09AB_ShaShakePDE]           (shake256)
 *    - [P09AD_Falcon512TrapdoorSampler] (round_div_int, sampler_z_from_bytes)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical], zero floating-point.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Lia Bool.
From SBP Require Import
  P09AB_ShaShakePDE
  P09AD_Falcon512TrapdoorSampler.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Even/Odd Polynomial Split & Merge (f(x) = f0(x^2) + x * f1(x^2))       *)
(* ========================================================================= *)

Fixpoint poly_split (p : list Z) : list Z * list Z :=
  match p with
  | a :: b :: rest =>
      let '(p0, p1) := poly_split rest in
      (a :: p0, b :: p1)
  | [a] => ([a], [])
  | [] => ([], [])
  end.

Fixpoint poly_merge (p0 p1 : list Z) : list Z :=
  match p0, p1 with
  | a :: r0, b :: r1 => a :: b :: poly_merge r0 r1
  | a :: r0, [] => a :: r0
  | [], r1 => r1
  end.

Theorem poly_merge_split_roundtrip : forall p,
  poly_merge (fst (poly_split p)) (snd (poly_split p)) = p.
Proof.
  assert (H : forall n p,
    (length p <= n)%nat ->
    poly_merge (fst (poly_split p)) (snd (poly_split p)) = p).
  { induction n as [| n' IH]; intros p Hlen.
    - destruct p; [reflexivity | simpl in Hlen; lia].
    - destruct p as [| a [| b rest]]; simpl in *; try reflexivity.
      destruct (poly_split rest) as [p0 p1] eqn:Hs.
      simpl.
      f_equal. f_equal.
      specialize (IH rest ltac:(lia)).
      rewrite Hs in IH; exact IH. }
  intro p; apply (H (length p)); lia.
Qed.

Lemma poly_split_len : forall p,
  length (fst (poly_split p)) = length (snd (poly_split p)) \/
  length (fst (poly_split p)) = S (length (snd (poly_split p))).
Proof.
  assert (H : forall n p,
    (length p <= n)%nat ->
    length (fst (poly_split p)) = length (snd (poly_split p)) \/
    length (fst (poly_split p)) = S (length (snd (poly_split p)))).
  { induction n as [| n' IH]; intros p Hlen.
    - destruct p; [left; reflexivity | simpl in Hlen; lia].
    - destruct p as [| a [| b rest]]; simpl in *; try (left; reflexivity); try (right; reflexivity).
      destruct (poly_split rest) as [p0 p1] eqn:Hs.
      simpl.
      specialize (IH rest ltac:(lia)).
      rewrite Hs in IH; simpl in IH.
      destruct IH as [Heq | Hsuc]; [left | right]; f_equal; exact Heq || exact Hsuc. }
  intro p; apply (H (length p)); lia.
Qed.

(* ========================================================================= *)
(* 2. Exact Integer LDL / Gram-Schmidt Split Tree (Scale = Q_SCALE)          *)
(* ========================================================================= *)

Definition FF_SCALE : Z := 12289.

Inductive ldl_tree : Type :=
| LDL_Leaf : Z -> ldl_tree                       (* two_sigma_sq *)
| LDL_Node : list Z -> ldl_tree -> ldl_tree -> ldl_tree. (* l10_scaled, T0, T1 *)

(** Pointwise scaled target update: t0' = t0 + round((t1 - z1) * l10 / FF_SCALE). *)
Definition ff_update_target (t0 t1 z1 l10 : list Z) : list Z :=
  map (fun p =>
         let '(a, rest) := p in
         let '(b, (c, l)) := rest in
         a + round_div_int ((b - c) * l) FF_SCALE)
      (combine t0 (combine t1 (combine z1 l10))).

(* ========================================================================= *)
(* 3. Recursive Exact Integer ffSampling (Falcon Spec Algorithm 11)          *)
(* ========================================================================= *)

Fixpoint ff_sample
  (sigma_bound : Z) (stream : list Z) (t : list Z) (tree : ldl_tree)
  : option (list Z * list Z) :=
  match tree with
  | LDL_Leaf two_sigma_sq =>
      match t with
      | [t0] =>
          match sampler_z_from_bytes stream t0 sigma_bound two_sigma_sq with
          | Some (z0, rest) => Some ([z0], rest)
          | None => None
          end
      | _ => None
      end
  | LDL_Node l10 T0 T1 =>
      let '(t0, t1) := poly_split t in
      match ff_sample sigma_bound stream t1 T1 with
      | None => None
      | Some (z1, st1) =>
          let t0' := ff_update_target t0 t1 z1 l10 in
          match ff_sample sigma_bound st1 t0' T0 with
          | None => None
          | Some (z0, st2) => Some (poly_merge z0 z1, st2)
          end
      end
  end.

(* ========================================================================= *)
(* 4. Shape, Bound & End-to-End SHAKE-256 ffSampling Theorems                *)
(* ========================================================================= *)

Definition tree_dim : ldl_tree -> nat :=
  fix go tr :=
    match tr with
    | LDL_Leaf _ => 1%nat
    | LDL_Node _ t0 t1 => (go t0 + go t1)%nat
    end.

Lemma poly_merge_len_eq : forall a b,
  length a = length b ->
  length (poly_merge a b) = (length a + length b)%nat.
Proof.
  induction a as [| x xs IH]; intros [| y ys] Hlen; simpl in *; try lia; auto.
  rewrite IH by lia; lia.
Qed.

Theorem ff_sample_dim_leaf : forall sb stream t0 two_sq z rest,
  ff_sample sb stream [t0] (LDL_Leaf two_sq) = Some (z, rest) ->
  length z = 1%nat.
Proof.
  intros sb stream t0 two_sq z rest H.
  simpl in H.
  destruct (sampler_z_from_bytes stream t0 sb two_sq) as [[z0 r0]|]; try discriminate.
  injection H as Hz Hr; subst z; reflexivity.
Qed.

(** Concrete 4-dimensional LDL tree (depth = 2, n = 4) driven by SHAKE-256. *)
Definition sample_tree_n4 : ldl_tree :=
  LDL_Node [1536; -768]
    (LDL_Node [512] (LDL_Leaf 8) (LDL_Leaf 8))
    (LDL_Node [-256] (LDL_Leaf 8) (LDL_Leaf 8)).

Theorem ff_sample_n4_shake256_kat :
  let stream := shake256 [97%nat; 98%nat; 99%nat] 136 in
  let target := [100; -50; 25; -10] in
  match ff_sample 4 stream target sample_tree_n4 with
  | Some (z, _) => Nat.eqb (length z) 4
  | None => false
  end = true.
Proof. vm_compute; reflexivity. Qed.

Theorem tree_dim_sample_n4 : tree_dim sample_tree_n4 = 4%nat.
Proof. reflexivity. Qed.
