(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N17_SiegelPigeonholeLine.v — Pure 1D Finite Pigeonhole & Universal
 *   Siegel's Lemma (Integer-Kernel Height Bound).
 *
 *  Pure 1D arithmetic/combinatorial layer (zero P* imports):
 *    1. Constructive finite pigeonhole principle (`pigeonhole_list`) via
 *       `NoDup_incl_length`.
 *    2. Integer Cartesian boxes (`box_nd`, `sym_box_nd`) with exact cardinalities
 *       `(S H) ^ N` and `(2 * R + 1) ^ M`.
 *    3. Linear algebra over `Z` (`dot_Z`, `mat_vec_Z`, `vec_sub_Z`) with exact
 *       linearity and `L_infty` entry bounds.
 *    4. Universal **Siegel's Lemma** (`siegel_lemma`): for any `M x N` integer
 *       matrix `A` with entries bounded by `B >= 0`, and any `H : nat` with
 *       `(2 * (N * B * H) + 1) ^ M < (S H) ^ N`, there exists a **nonzero**
 *       integer vector `x` of length `N` such that:
 *         - `mat_vec_Z A x = repeat 0%Z M` (`A x = 0`),
 *         - `x <> repeat 0%Z N`,
 *         - `forall v, In v x -> Z.abs v <= Z.of_nat H`.
 *
 *  Zero `vm_compute`, zero `Admitted`, zero custom `Axiom`.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List FinFun Lia.

Import ListNotations.
Open Scope nat_scope.

(** ========================================================================= *)
(** 1. CONSTRUCTIVE FINITE PIGEONHOLE PRINCIPLE                               *)
(** ========================================================================= *)

Lemma list_inj_or_collision :
  forall {A B : Type}
    (eqA : forall x y : A, {x = y} + {x <> y})
    (eqB : forall x y : B, {x = y} + {x <> y})
    (f : A -> B) (l : list A),
  NoDup l ->
  (exists x1 x2, In x1 l /\ In x2 l /\ x1 <> x2 /\ f x1 = f x2) \/
  NoDup (map f l).
Proof.
  intros A B eqA eqB f l Hnd.
  induction Hnd as [| x xs Hnin Hnd IH].
  - right. constructor.
  - destruct IH as [[x1 [x2 [H1 [H2 [Hne Hfeq]]]]] | Hnd_map].
    + left. exists x1, x2. repeat split; [right; exact H1 | right; exact H2 | exact Hne | exact Hfeq].
    + destruct (in_dec eqB (f x) (map f xs)) as [Hin | Hnin_map].
      * apply in_map_iff in Hin as [y [Hfy Hyin]].
        left. exists x, y. repeat split;
          [left; reflexivity | right; exact Hyin | intros ->; exact (Hnin Hyin) | symmetry; exact Hfy].
      * right. cbn [map]. constructor; assumption.
Qed.

Theorem pigeonhole_list :
  forall {A B : Type}
    (eqA : forall x y : A, {x = y} + {x <> y})
    (eqB : forall x y : B, {x = y} + {x <> y})
    (f : A -> B) (dom : list A) (cod : list B),
  NoDup dom ->
  (forall x, In x dom -> In (f x) cod) ->
  length cod < length dom ->
  exists x1 x2, In x1 dom /\ In x2 dom /\ x1 <> x2 /\ f x1 = f x2.
Proof.
  intros A B eqA eqB f dom cod Hnd Hmap Hlt.
  destruct (list_inj_or_collision eqA eqB f dom Hnd) as [Hcol | Hnd_map]; [exact Hcol |].
  exfalso.
  assert (Hincl : incl (map f dom) cod).
  { intros y Hy. apply in_map_iff in Hy as [x [<- Hx]]. apply Hmap; exact Hx. }
  pose proof (NoDup_incl_length Hnd_map Hincl) as Hle.
  rewrite length_map in Hle. lia.
Qed.

(** ========================================================================= *)
(** 2. INTEGER CARTESIAN BOXES & EXACT CARDINALITIES                          *)
(** ========================================================================= *)

Definition box_1d (H : nat) : list Z :=
  map Z.of_nat (seq 0 (S H)).

Definition sym_box_1d (R : nat) : list Z :=
  map (fun k => (Z.of_nat k - Z.of_nat R)%Z) (seq 0 (2 * R + 1)).

Fixpoint cart_pow (base : list Z) (N : nat) : list (list Z) :=
  match N with
  | O => [[]]
  | S N' => flat_map (fun v => map (cons v) (cart_pow base N')) base
  end.

Lemma NoDup_flat_map_cons : forall (base : list Z) (rest : list (list Z)),
  NoDup base -> NoDup rest ->
  NoDup (flat_map (fun v => map (cons v) rest) base).
Proof.
  intros base rest Hb Hr.
  induction Hb as [| v vs Hnin Hb IH]; cbn [flat_map]; [constructor |].
  apply NoDup_app.
  - apply Injective_map_NoDup; [intros x y H; injection H; auto | exact Hr].
  - exact IH.
  - intros l Hin1 Hin2.
    apply in_map_iff in Hin1 as [t [<- _]].
    apply in_flat_map in Hin2 as [v' [Hv' Hin2']].
    apply in_map_iff in Hin2' as [t' [Heq _]].
    injection Heq as <- _. exact (Hnin Hv').
Qed.

Lemma length_flat_map_const : forall {A B : Type} (f : A -> list B) (k : nat) (l : list A),
  (forall x, length (f x) = k) ->
  length (flat_map f l) = length l * k.
Proof.
  intros A B f k l Hk. induction l as [| x xs IH]; cbn [flat_map length]; [lia |].
  rewrite length_app, Hk, IH. lia.
Qed.

Lemma cart_pow_length : forall base N,
  length (cart_pow base N) = (length base) ^ N.
Proof.
  intros base N. induction N as [| N' IH]; cbn [cart_pow length Nat.pow]; [reflexivity |].
  rewrite (length_flat_map_const _ (length (cart_pow base N'))); [rewrite IH; lia |].
  intros v. rewrite length_map. reflexivity.
Qed.

Lemma cart_pow_NoDup : forall base N,
  NoDup base -> NoDup (cart_pow base N).
Proof.
  intros base N Hb. induction N as [| N' IH]; cbn [cart_pow].
  - constructor; [intros [] | constructor].
  - apply NoDup_flat_map_cons; assumption.
Qed.

Lemma in_cart_pow_iff : forall base N x,
  In x (cart_pow base N) <-> (length x = N /\ forall v, In v x -> In v base).
Proof.
  intros base N. induction N as [| N' IH]; intros x; cbn [cart_pow].
  - destruct x as [| v vs]; cbn [In length]; split.
    + intros [_ | []]; split; [reflexivity | intros _ []].
    + intros _. left; reflexivity.
    + intros [H | []]; discriminate.
    + intros [H _]; discriminate.
  - rewrite in_flat_map. split.
    + intros [v [Hv Hin]]. apply in_map_iff in Hin as [t [<- Ht]].
      apply IH in Ht as [Hlen Hall].
      cbn [length]. split; [lia |].
      intros w [<- | Hw]; [exact Hv | apply Hall; exact Hw].
    + destruct x as [| v vs]; cbn [length]; [lia |].
      intros [Hlen Hall].
      exists v. split; [apply Hall; left; reflexivity |].
      apply in_map_iff. exists vs. split; [reflexivity |].
      apply IH. split; [lia | intros w Hw; apply Hall; right; exact Hw].
Qed.

Lemma box_1d_spec : forall H,
  length (box_1d H) = S H /\
  NoDup (box_1d H) /\
  (forall v, In v (box_1d H) <-> (0 <= v <= Z.of_nat H)%Z).
Proof.
  intros H. unfold box_1d. split; [| split; [| intros v; split]].
  - rewrite length_map, length_seq. reflexivity.
  - apply Injective_map_NoDup; [intros x y E; lia | apply seq_NoDup].
  - intros Hin. apply in_map_iff in Hin as [k [<- Hk]]. apply in_seq in Hk. lia.
  - intros [Hlo Hhi]. apply in_map_iff. exists (Z.to_nat v).
    split; [lia | apply in_seq; lia].
Qed.

Lemma sym_box_1d_spec : forall R,
  length (sym_box_1d R) = 2 * R + 1 /\
  (forall v, (- Z.of_nat R <= v <= Z.of_nat R)%Z -> In v (sym_box_1d R)).
Proof.
  intros R. unfold sym_box_1d. split.
  - rewrite length_map, length_seq. reflexivity.
  - intros v Hv. apply in_map_iff. exists (Z.to_nat (v + Z.of_nat R)%Z).
    split; [lia | apply in_seq; lia].
Qed.

(** ========================================================================= *)
(** 3. LINEAR ALGEBRA OVER Z & ENTRY BOUNDS                                   *)
(** ========================================================================= *)

Fixpoint dot_Z (r x : list Z) : Z :=
  match r, x with
  | a :: rs, v :: xs => (a * v + dot_Z rs xs)%Z
  | _, _ => 0%Z
  end.

Definition mat_vec_Z (A : list (list Z)) (x : list Z) : list Z :=
  map (fun r => dot_Z r x) A.

Fixpoint vec_sub_Z (x y : list Z) : list Z :=
  match x, y with
  | a :: xs, b :: ys => (a - b)%Z :: vec_sub_Z xs ys
  | _, _ => []
  end.

Lemma dot_Z_sub : forall r x y,
  length x = length y ->
  dot_Z r (vec_sub_Z x y) = (dot_Z r x - dot_Z r y)%Z.
Proof.
  induction r as [| a rs IH]; intros [| v1 xs] [| v2 ys] Hlen;
    cbn [dot_Z vec_sub_Z length] in *; try lia; try ring.
  rewrite IH by lia. ring.
Qed.

Lemma dot_Z_bound : forall r x B H,
  (0 <= B)%Z ->
  (forall a, In a r -> (Z.abs a <= B)%Z) ->
  (forall v, In v x -> (0 <= v <= Z.of_nat H)%Z) ->
  (Z.abs (dot_Z r x) <= Z.of_nat (length r) * B * Z.of_nat H)%Z.
Proof.
  induction r as [| a rs IH]; intros [| v xs] B H HB Ha Hv;
    cbn [dot_Z length]; try lia.
  assert (Ha1 : (Z.abs a <= B)%Z) by (apply Ha; left; reflexivity).
    assert (Hv1 : (0 <= v <= Z.of_nat H)%Z) by (apply Hv; left; reflexivity).
    specialize (IH xs B H HB
                  (fun c Hc => Ha c (or_intror Hc))
                  (fun w Hw => Hv w (or_intror Hw))).
    pose proof (Z.abs_triangle (a * v)%Z (dot_Z rs xs)).
    rewrite Z.abs_mul, (Z.abs_eq v) in * by lia.
    assert (Hterm : (Z.abs a * v <= B * Z.of_nat H)%Z) by nia.
    rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat (length rs)) * B * Z.of_nat H)%Z
      with (B * Z.of_nat H + Z.of_nat (length rs) * B * Z.of_nat H)%Z by ring.
    lia.
Qed.

Lemma vec_sub_Z_length : forall x y,
  length x = length y -> length (vec_sub_Z x y) = length x.
Proof.
  induction x as [| a xs IH]; intros [| b ys] Hlen; cbn [vec_sub_Z length] in *; try lia.
  f_equal. apply IH. lia.
Qed.

Lemma vec_sub_Z_nonzero : forall x y,
  length x = length y -> x <> y ->
  vec_sub_Z x y <> repeat 0%Z (length x).
Proof.
  induction x as [| a xs IH]; intros [| b ys] Hlen Hne; cbn [vec_sub_Z length repeat] in *; try lia.
  - exfalso; exact (Hne eq_refl).
  - intros Heq. injection Heq as Hab Htl.
    assert (a = b) by lia. subst b.
    apply (IH ys ltac:(lia) ltac:(intros ->; exact (Hne eq_refl)) Htl).
Qed.

Lemma vec_sub_Z_bound : forall x y H,
  (forall v, In v x -> (0 <= v <= Z.of_nat H)%Z) ->
  (forall v, In v y -> (0 <= v <= Z.of_nat H)%Z) ->
  forall w, In w (vec_sub_Z x y) -> (Z.abs w <= Z.of_nat H)%Z.
Proof.
  induction x as [| a xs IH]; intros [| b ys] H Hx Hy w Hw;
    cbn [vec_sub_Z In] in *; try contradiction.
  destruct Hw as [<- | Hw'].
  - assert (0 <= a <= Z.of_nat H)%Z by (apply Hx; left; reflexivity).
    assert (0 <= b <= Z.of_nat H)%Z by (apply Hy; left; reflexivity).
    lia.
  - apply (IH ys H (fun u Hu => Hx u (or_intror Hu)) (fun u Hu => Hy u (or_intror Hu)) w Hw').
Qed.

Lemma map_const_repeat : forall {A B : Type} (f : A -> B) (c : B) (l : list A),
  (forall x, In x l -> f x = c) ->
  map f l = repeat c (length l).
Proof.
  intros A B f c l H. induction l as [| x xs IH]; cbn [map repeat length]; [reflexivity |].
  rewrite (H x ltac:(left; reflexivity)), IH; [reflexivity | intros y Hy; apply H; right; exact Hy].
Qed.

Lemma map_eq_in : forall {A B : Type} (f g : A -> B) (l : list A),
  map f l = map g l -> forall x, In x l -> f x = g x.
Proof.
  intros A B f g l. induction l as [| a xs IH]; intros Heq x Hx; [destruct Hx |].
  cbn [map] in Heq. injection Heq as Hfa Htl.
  destruct Hx as [<- | Hxs]; [exact Hfa | exact (IH Htl x Hxs)].
Qed.

(** ========================================================================= *)
(** 4. UNIVERSAL SIEGEL'S LEMMA (INTEGER-KERNEL HEIGHT BOUND)                 *)
(** ========================================================================= *)

Theorem siegel_lemma : forall (M N B H : nat) (A : list (list Z)),
  length A = M ->
  (forall r, In r A -> length r = N /\ forall a, In a r -> (Z.abs a <= Z.of_nat B)%Z) ->
  (2 * (N * B * H) + 1) ^ M < (S H) ^ N ->
  exists x : list Z,
    length x = N /\
    x <> repeat 0%Z N /\
    mat_vec_Z A x = repeat 0%Z M /\
    (forall v, In v x -> (Z.abs v <= Z.of_nat H)%Z).
Proof.
  intros M N B H A HlenA Hrows Hcard.
  set (dom := cart_pow (box_1d H) N).
  set (R := N * B * H).
  set (cod := cart_pow (sym_box_1d R) M).
  destruct (box_1d_spec H) as [Hb_len [Hb_nd Hb_in]].
  destruct (sym_box_1d_spec R) as [Hs_len Hs_in].
  assert (Hdom_nd : NoDup dom) by (apply cart_pow_NoDup; exact Hb_nd).
  assert (Hdom_len : length dom = (S H) ^ N) by (unfold dom; rewrite cart_pow_length, Hb_len; reflexivity).
  assert (Hcod_len : length cod = (2 * R + 1) ^ M) by (unfold cod; rewrite cart_pow_length, Hs_len; reflexivity).
  assert (Hmap : forall x, In x dom -> In (mat_vec_Z A x) cod).
  { intros x Hx.
    apply in_cart_pow_iff in Hx as [Hx_len Hx_in].
    apply in_cart_pow_iff. split.
    - unfold mat_vec_Z. rewrite length_map. exact HlenA.
    - intros y Hy. unfold mat_vec_Z in Hy. apply in_map_iff in Hy as [r [<- Hr]].
      apply Hs_in.
      destruct (Hrows r Hr) as [Hr_len Hr_bnd].
      pose proof (dot_Z_bound r x (Z.of_nat B) H ltac:(lia) Hr_bnd
                    (fun v Hv => proj1 (Hb_in v) (Hx_in v Hv))) as Hd.
      rewrite Hr_len in Hd.
      assert (HR : Z.of_nat R = (Z.of_nat N * Z.of_nat B * Z.of_nat H)%Z)
        by (unfold R; rewrite !Nat2Z.inj_mul; ring).
      lia. }
  destruct (pigeonhole_list (list_eq_dec Z.eq_dec) (list_eq_dec Z.eq_dec)
              (mat_vec_Z A) dom cod Hdom_nd Hmap ltac:(unfold R in Hcod_len; lia))
    as [x1 [x2 [Hx1 [Hx2 [Hne Hfeq]]]]].
  apply in_cart_pow_iff in Hx1 as [Hx1_len Hx1_in].
  apply in_cart_pow_iff in Hx2 as [Hx2_len Hx2_in].
  exists (vec_sub_Z x1 x2). repeat split.
  - rewrite vec_sub_Z_length; lia.
  - rewrite <- Hx1_len. apply vec_sub_Z_nonzero; [lia | exact Hne].
  - unfold mat_vec_Z. rewrite <- HlenA. apply map_const_repeat.
    intros r Hr. rewrite dot_Z_sub by lia.
    assert (Heq : dot_Z r x1 = dot_Z r x2) by (exact (map_eq_in _ _ A Hfeq r Hr)).
    lia.
  - apply (vec_sub_Z_bound x1 x2 H
             (fun v Hv => proj1 (Hb_in v) (Hx1_in v Hv))
             (fun v Hv => proj1 (Hb_in v) (Hx2_in v Hv))).
Qed.

Lemma NoDup_map_on : forall {A B : Type} (f : A -> B) (l : list A),
  NoDup l ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup (map f l).
Proof.
  intros A B f l Hnd.
  induction Hnd as [| x xs Hnin Hnd IH]; intros Hinj; cbn [map].
  - constructor.
  - constructor.
    + intros Hin. apply in_map_iff in Hin as [y [Hfy Hy]].
      assert (Heq : y = x) by (apply Hinj; [right; exact Hy | left; reflexivity | exact Hfy]).
      subst y. exact (Hnin Hy).
    + apply IH. intros a b Ha Hb.
      apply Hinj; [right; exact Ha | right; exact Hb].
Qed.

Lemma NoDup_map_inj : forall {A B : Type} (f : A -> B) (l : list A),
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hinj Hnd.
  apply NoDup_map_on; [exact Hnd |].
  intros x y _ _ Heq; exact (Hinj x y Heq).
Qed.
