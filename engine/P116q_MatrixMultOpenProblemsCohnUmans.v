(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116q_MatrixMultOpenProblemsCohnUmans.v — Cohn-Umans Group-Theoretic
 *   Matrix Multiplication & Triple Product Property (TPP embeds matrix
 *   multiplication into finite group algebra C[G]; explicit S_3 TPP witness
 *   for <2,2,2> inside a group of order 6).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Rpower Lra.
From SBP Require Import P03e_HalfSpacePolyhedron P116n_MatrixMultiplication
                        P116q_MatrixMultOpenProblemsLaderman.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 4. COHN-UMANS GROUP-THEORETIC MATRIX MULTIPLICATION & S3 TPP WITNESS      *)
(** ========================================================================= *)

Record FinGroup : Type := mk_fingroup {
  g_car : Type;
  g_eqb : g_car -> g_car -> bool;
  g_mul : g_car -> g_car -> g_car;
  g_inv : g_car -> g_car;
  g_one : g_car;
  g_elems : list g_car;
  g_eqb_eq : forall x y, g_eqb x y = true <-> x = y;
  g_mul_assoc : forall x y z, g_mul x (g_mul y z) = g_mul (g_mul x y) z;
  g_one_l : forall x, g_mul g_one x = x;
  g_one_r : forall x, g_mul x g_one = x;
  g_inv_l : forall x, g_mul (g_inv x) x = g_one;
  g_inv_r : forall x, g_mul x (g_inv x) = g_one;
  g_elems_nodup : NoDup g_elems;
  g_elems_all : forall x, In x g_elems
}.

Definition satisfies_TPP (Gr : FinGroup) (S T U : list (g_car Gr)) : Prop :=
  NoDup S /\ NoDup T /\ NoDup U /\
  forall s1 s2 t1 t2 u1 u2,
    In s1 S -> In s2 S ->
    In t1 T -> In t2 T ->
    In u1 U -> In u2 U ->
    g_mul Gr (g_mul Gr (g_mul Gr (g_inv Gr s1) s2) (g_mul Gr (g_inv Gr t1) t2))
             (g_mul Gr (g_inv Gr u1) u2) = g_one Gr ->
    s1 = s2 /\ t1 = t2 /\ u1 = u2.

Fixpoint sum_list {X : Type} (l : list X) (f : X -> R) : R :=
  match l with
  | [] => 0
  | x :: rest => f x + sum_list rest f
  end.

Lemma sum_list_ext : forall {X : Type} (l : list X) (f g : X -> R),
  (forall x, In x l -> f x = g x) ->
  sum_list l f = sum_list l g.
Proof.
  intros X l. induction l as [| x rest IH]; intros f g Hext; cbn [sum_list]; [reflexivity |].
  rewrite (Hext x (or_introl eq_refl)), (IH f g ltac:(intros y Hy; apply Hext; right; exact Hy)).
  reflexivity.
Qed.

Lemma sum_list_0 : forall {X : Type} (l : list X), sum_list l (fun _ => 0) = 0.
Proof. induction l; cbn [sum_list]; [reflexivity | lra]. Qed.

Lemma sum_list_single : forall {X : Type} (l : list X) (a : X) (f : X -> R),
  NoDup l -> In a l ->
  (forall x, In x l -> x <> a -> f x = 0) ->
  sum_list l f = f a.
Proof.
  intros X l. induction l as [| x rest IH]; intros a f Hnd Hin Hz; [inversion Hin |].
  inversion Hnd as [| ? ? Hni Hnd']; subst.
  cbn [sum_list]. destruct Hin as [-> | Hin'].
  - rewrite (sum_list_ext rest f (fun _ => 0)).
    + rewrite sum_list_0. ring.
    + intros y Hy. apply Hz; [right; exact Hy |].
      intro Heq; subst y; contradiction.
  - rewrite (Hz x (or_introl eq_refl) ltac:(intro Heq; subst x; contradiction)).
    rewrite (IH a f Hnd' Hin' ltac:(intros y Hy; apply Hz; right; exact Hy)).
    ring.
Qed.

Lemma sum_list_add : forall {X : Type} (l : list X) (f g : X -> R),
  sum_list l (fun x => f x + g x) = sum_list l f + sum_list l g.
Proof. induction l; cbn [sum_list]; intros f g; [ring | rewrite IHl; ring]. Qed.

Lemma sum_list_scale_l : forall {X : Type} (l : list X) (c : R) (f : X -> R),
  sum_list l (fun x => c * f x) = c * sum_list l f.
Proof. induction l; cbn [sum_list]; intros c f; [ring | rewrite IHl; ring]. Qed.

Lemma sum_list_scale_r : forall {X : Type} (l : list X) (f : X -> R) (c : R),
  sum_list l (fun x => f x * c) = sum_list l f * c.
Proof. induction l; cbn [sum_list]; intros f c; [ring | rewrite IHl; ring]. Qed.

Lemma sum_list_swap : forall {X Y : Type} (lx : list X) (ly : list Y) (f : X -> Y -> R),
  sum_list lx (fun x => sum_list ly (fun y => f x y)) =
  sum_list ly (fun y => sum_list lx (fun x => f x y)).
Proof.
  intros X Y lx. induction lx as [| x rest IH]; intros ly f; cbn [sum_list].
  - symmetry. apply sum_list_0.
  - rewrite IH, sum_list_add. reflexivity.
Qed.

Definition group_alg_mul (Gr : FinGroup) (a b : g_car Gr -> R) (g : g_car Gr) : R :=
  sum_list (g_elems Gr) (fun h1 =>
    sum_list (g_elems Gr) (fun h2 =>
      if g_eqb Gr (g_mul Gr h1 h2) g then a h1 * b h2 else 0)).

Lemma tpp_pair_unique : forall (Gr : FinGroup) (S T U : list (g_car Gr)) s s' t t' u u',
  satisfies_TPP Gr S T U ->
  In s S -> In s' S -> In t T -> In t' T -> In u U -> In u' U ->
  g_mul Gr (g_mul Gr s (g_inv Gr t)) (g_mul Gr t' (g_inv Gr u')) =
  g_mul Gr s' (g_inv Gr u) ->
  s' = s /\ t = t' /\ u' = u.
Proof.
  intros Gr S T U s s' t t' u u' [_ [_ [_ Htp]]] Hs Hs' Ht Ht' Hu Hu' Heq.
  apply (Htp s' s t t' u' u Hs' Hs Ht Ht' Hu' Hu).
  assert (Hre :
    g_mul Gr (g_mul Gr (g_mul Gr (g_inv Gr s') s) (g_mul Gr (g_inv Gr t) t'))
             (g_mul Gr (g_inv Gr u') u) =
    g_mul Gr (g_inv Gr s')
             (g_mul Gr (g_mul Gr (g_mul Gr s (g_inv Gr t)) (g_mul Gr t' (g_inv Gr u'))) u)).
  { rewrite !g_mul_assoc. reflexivity. }
  rewrite Hre, Heq.
  rewrite <- (g_mul_assoc Gr s' (g_inv Gr u) u), (g_inv_l Gr u), g_one_r.
  apply g_inv_l.
Qed.

Lemma group_sum_pull_pairs :
  forall (Gr : FinGroup) {X Y : Type} (lx : list X) (ly : list Y)
         (phi : X -> Y -> g_car Gr) (C : X -> Y -> R) (F : g_car Gr -> R),
  sum_list (g_elems Gr) (fun h =>
    sum_list lx (fun x => sum_list ly (fun y =>
      if g_eqb Gr (phi x y) h then C x y else 0)) * F h) =
  sum_list lx (fun x => sum_list ly (fun y => C x y * F (phi x y))).
Proof.
  intros Gr X Y lx ly phi C F.
  rewrite (sum_list_ext (g_elems Gr) _ (fun h =>
    sum_list lx (fun x => sum_list ly (fun y =>
      if g_eqb Gr (phi x y) h then C x y * F h else 0)))).
  - rewrite sum_list_swap. apply sum_list_ext. intros x _.
    rewrite sum_list_swap. apply sum_list_ext. intros y _.
    rewrite (sum_list_single (g_elems Gr) (phi x y) _ (g_elems_nodup Gr) (g_elems_all Gr _)).
    + rewrite (proj2 (g_eqb_eq Gr _ _) eq_refl). reflexivity.
    + intros h _ Hne. destruct (g_eqb Gr (phi x y) h) eqn:Eb; [| reflexivity].
      apply (g_eqb_eq Gr) in Eb. congruence.
  - intros h _. rewrite <- sum_list_scale_r. apply sum_list_ext. intros x _.
    rewrite <- sum_list_scale_r. apply sum_list_ext. intros y _.
    destruct (g_eqb Gr (phi x y) h); ring.
Qed.

Theorem cohn_umans_tpp_embeds_mm :
  forall (Gr : FinGroup) (S T U : list (g_car Gr))
         (A B : g_car Gr -> g_car Gr -> R),
  satisfies_TPP Gr S T U ->
  let a_G := fun g : g_car Gr =>
    sum_list S (fun s => sum_list T (fun t =>
      if g_eqb Gr (g_mul Gr s (g_inv Gr t)) g then A s t else 0)) in
  let b_G := fun g : g_car Gr =>
    sum_list T (fun t' => sum_list U (fun u' =>
      if g_eqb Gr (g_mul Gr t' (g_inv Gr u')) g then B t' u' else 0)) in
  forall s u, In s S -> In u U ->
    group_alg_mul Gr a_G b_G (g_mul Gr s (g_inv Gr u)) =
    sum_list T (fun t => A s t * B t u).
Proof.
  intros Gr S T U A B Htp a_G b_G s' u Hs' Hu.
  unfold group_alg_mul.
  set (g0 := g_mul Gr s' (g_inv Gr u)).
  rewrite (sum_list_ext (g_elems Gr) _ (fun h1 =>
    a_G h1 * sum_list (g_elems Gr) (fun h2 =>
      b_G h2 * (if g_eqb Gr (g_mul Gr h1 h2) g0 then 1 else 0)))).
  - rewrite (sum_list_ext (g_elems Gr) _ (fun h1 =>
      a_G h1 * sum_list T (fun t' => sum_list U (fun u' =>
        B t' u' * (if g_eqb Gr (g_mul Gr h1 (g_mul Gr t' (g_inv Gr u'))) g0 then 1 else 0))))).
    + unfold a_G at 1.
      rewrite (group_sum_pull_pairs Gr S T (fun s t => g_mul Gr s (g_inv Gr t)) A).
      pose proof Htp as Htp_full.
      destruct Htp as [HndS [HndT [HndU Htp_law]]].
      rewrite (sum_list_single S s' _ HndS Hs').
      * apply sum_list_ext. intros t Ht.
        rewrite <- sum_list_scale_l.
        rewrite (sum_list_single T t _ HndT Ht).
        -- rewrite <- sum_list_scale_l.
           rewrite (sum_list_single U u _ HndU Hu).
           ++ rewrite <- (g_mul_assoc Gr s' (g_inv Gr t) (g_mul Gr t (g_inv Gr u))).
              rewrite (g_mul_assoc Gr (g_inv Gr t) t (g_inv Gr u)), g_inv_l, g_one_l.
              fold g0. rewrite (proj2 (g_eqb_eq Gr _ _) eq_refl). ring.
           ++ intros u' Hu' Hne.
              destruct (g_eqb Gr (g_mul Gr (g_mul Gr s' (g_inv Gr t)) (g_mul Gr t (g_inv Gr u'))) g0) eqn:Eb; [| ring].
              apply (g_eqb_eq Gr) in Eb.
              destruct (tpp_pair_unique Gr S T U s' s' t t u u' Htp_full Hs' Hs' Ht Ht Hu Hu' Eb)
                as [_ [_ Hequ]].
              exfalso; apply Hne; exact Hequ.
        -- intros t' Ht' Hne.
           rewrite (sum_list_ext U _ (fun _ => 0)); [rewrite sum_list_0; ring |].
           intros u' Hu'.
           destruct (g_eqb Gr (g_mul Gr (g_mul Gr s' (g_inv Gr t)) (g_mul Gr t' (g_inv Gr u'))) g0) eqn:Eb; [| ring].
           apply (g_eqb_eq Gr) in Eb.
           destruct (tpp_pair_unique Gr S T U s' s' t t' u u' Htp_full Hs' Hs' Ht Ht' Hu Hu' Eb)
             as [_ [Heqt _]].
           exfalso; apply Hne; symmetry; exact Heqt.
      * intros s Hs Hne.
        rewrite (sum_list_ext T _ (fun _ => 0)); [apply sum_list_0 |].
        intros t Ht.
        rewrite (sum_list_ext T _ (fun _ => 0)); [rewrite sum_list_0; ring |].
        intros t' Ht'. rewrite (sum_list_ext U _ (fun _ => 0)); [apply sum_list_0 |].
        intros u' Hu'.
        destruct (g_eqb Gr (g_mul Gr (g_mul Gr s (g_inv Gr t)) (g_mul Gr t' (g_inv Gr u'))) g0) eqn:Eb; [| ring].
        apply (g_eqb_eq Gr) in Eb.
        destruct (tpp_pair_unique Gr S T U s s' t t' u u' Htp_full Hs Hs' Ht Ht' Hu Hu' Eb)
          as [Heqs _].
        exfalso; apply Hne; symmetry; exact Heqs.
    + intros h1 _. f_equal. unfold b_G.
      apply (group_sum_pull_pairs Gr T U (fun t' u' => g_mul Gr t' (g_inv Gr u')) B).
  - intros h1 _. rewrite <- sum_list_scale_l. apply sum_list_ext. intros h2 _.
    destruct (g_eqb Gr (g_mul Gr h1 h2) g0); ring.
Qed.

(** Explicit S_3 (order 6) group and Triple Product Property witness for <2, 2, 2>. *)
Inductive S3Elem : Type :=
  | s3_e
  | s3_12
  | s3_13
  | s3_23
  | s3_123
  | s3_132.

Definition s3_eqb (x y : S3Elem) : bool :=
  match x, y with
  | s3_e, s3_e | s3_12, s3_12 | s3_13, s3_13 | s3_23, s3_23
  | s3_123, s3_123 | s3_132, s3_132 => true
  | _, _ => false
  end.

Definition s3_mul (x y : S3Elem) : S3Elem :=
  match x, y with
  | s3_e, y => y
  | x, s3_e => x
  | s3_12, s3_12 => s3_e   | s3_12, s3_13 => s3_132 | s3_12, s3_23 => s3_123
  | s3_12, s3_123 => s3_23 | s3_12, s3_132 => s3_13
  | s3_13, s3_12 => s3_123 | s3_13, s3_13 => s3_e   | s3_13, s3_23 => s3_132
  | s3_13, s3_123 => s3_12 | s3_13, s3_132 => s3_23
  | s3_23, s3_12 => s3_132 | s3_23, s3_13 => s3_123 | s3_23, s3_23 => s3_e
  | s3_23, s3_123 => s3_13 | s3_23, s3_132 => s3_12
  | s3_123, s3_12 => s3_13 | s3_123, s3_13 => s3_23 | s3_123, s3_23 => s3_12
  | s3_123, s3_123 => s3_132 | s3_123, s3_132 => s3_e
  | s3_132, s3_12 => s3_23 | s3_132, s3_13 => s3_12 | s3_132, s3_23 => s3_13
  | s3_132, s3_123 => s3_e | s3_132, s3_132 => s3_123
  end.

Definition s3_inv (x : S3Elem) : S3Elem :=
  match x with
  | s3_123 => s3_132
  | s3_132 => s3_123
  | y => y
  end.

Definition s3_elems : list S3Elem :=
  [s3_e; s3_12; s3_13; s3_23; s3_123; s3_132].

Definition S3_group : FinGroup.
Proof.
  refine (mk_fingroup S3Elem s3_eqb s3_mul s3_inv s3_e s3_elems
            _ _ _ _ _ _ _ _).
  - intros x y; destruct x, y; cbn; split; intro H; try reflexivity; discriminate.
  - intros x y z; destruct x, y, z; reflexivity.
  - intros x; destruct x; reflexivity.
  - intros x; destruct x; reflexivity.
  - intros x; destruct x; reflexivity.
  - intros x; destruct x; reflexivity.
  - unfold s3_elems.
    repeat constructor; cbn; intuition discriminate.
  - intros x; destruct x; unfold s3_elems; cbn; tauto.
Defined.

Theorem s3_tpp_2x2x2 :
  satisfies_TPP S3_group [s3_e; s3_12] [s3_e; s3_13] [s3_e; s3_23].
Proof.
  split; [| split; [| split]].
  - repeat constructor; cbn; intuition discriminate.
  - repeat constructor; cbn; intuition discriminate.
  - repeat constructor; cbn; intuition discriminate.
  - intros x1 x2 y1 y2 z1 z2 Hs1 Hs2 Ht1 Ht2 Hu1 Hu2 Heq.
    cbn [In] in Hs1, Hs2, Ht1, Ht2, Hu1, Hu2.
    destruct Hs1 as [<- | [<- | []]];
    destruct Hs2 as [<- | [<- | []]];
    destruct Ht1 as [<- | [<- | []]];
    destruct Ht2 as [<- | [<- | []]];
    destruct Hu1 as [<- | [<- | []]];
    destruct Hu2 as [<- | [<- | []]];
    cbn in Heq; try discriminate; repeat split; reflexivity.
Qed.

(** Cohn-Umans conjecture: for every eps > 0, finite groups admit TPP subsets
    (or simultaneous TPP families) realizing omega <= 2 + eps. *)
Definition cohn_umans_conjecture_pinpoint : Prop :=
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall k : nat, (1 <= k)%nat ->
        exists (Gr : FinGroup) (S T U : list (g_car Gr)),
          satisfies_TPP Gr S T U /\
          (k <= length S)%nat /\ (k <= length T)%nat /\ (k <= length U)%nat /\
          INR (length (g_elems Gr)) <= C * Rpower (INR k) (2 + eps).

Definition tpp_capacity_polyhedron (lb cap ub : R) : list HalfSpace :=
  bounded_val_polyhedron lb ub cap.

Theorem tpp_capacity_polyhedron_feasible_iff : forall lb cap ub : R,
  (exists u : R, in_polyhedron (tpp_capacity_polyhedron lb cap ub) [u]) <->
  (lb <= cap /\ cap <= ub).
Proof. intros lb cap ub. apply bounded_val_polyhedron_feasible_iff. Qed.
