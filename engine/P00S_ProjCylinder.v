(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00S_ProjCylinder.v — Higher-Dimensional Projective Cylinders, Weil
 *   Log-Height, First Main Theorem & Canonical Slope
 *
 *  Base [P00*] cylinder layer for [(k+1)]-fold projective coordinates over
 *  positive naturals (zero dependency on [P02*]/[P1xx]/[P2xx]):
 *    1. Coordinate max/product/scaling lemmas & radical power bound ([N16]).
 *    2. Projective log-height [pc_coord_proj_height] with exact scale
 *       invariance and log-base rebase scaling.
 *    3. Unconditional First Main Theorem on cylinders ([m_D + N_D = h]) and
 *       truncated radical counting bound.
 *    4. Canonical divisor slope [K_X = (d - k - 1) H] and general-type
 *       criterion [d >= k + 2].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
Import ListNotations.
From SBP Require Import N16_RadicalLine N17_SiegelPigeonholeLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. (k+1)-FOLD COORDINATE MAX, PRODUCT, SCALING & RADICAL POWER BOUND      *)
(** ========================================================================= *)

Fixpoint list_max_nat (l : list nat) : nat :=
  match l with
  | [] => 0%nat
  | x :: tl => Nat.max x (list_max_nat tl)
  end.

Fixpoint list_prod_nat (l : list nat) : nat :=
  match l with
  | [] => 1%nat
  | x :: tl => (x * list_prod_nat tl)%nat
  end.

Lemma list_max_nat_pos : forall l,
  l <> [] -> Forall (fun x => (1 <= x)%nat) l -> (1 <= list_max_nat l)%nat.
Proof.
  intros l Hne Hpos. destruct Hpos as [| x tl Hx Htl]; [contradiction |].
  simpl. lia.
Qed.

Lemma list_max_nat_mul_r : forall q l,
  list_max_nat (map (fun x => (x * q)%nat) l) = (list_max_nat l * q)%nat.
Proof.
  intros q l. induction l as [| x tl IH]; simpl; [lia |].
  rewrite IH, Nat.mul_max_distr_r. reflexivity.
Qed.

Lemma list_max_nat_Forall_le : forall l,
  Forall (fun x => (x <= list_max_nat l)%nat) l.
Proof.
  induction l as [| x tl IH]; simpl; [constructor |].
  constructor; [lia |].
  eapply Forall_impl; [| exact IH]. intros y Hy.
  eapply Nat.le_trans; [exact Hy | apply Nat.le_max_r].
Qed.

Lemma list_prod_nat_pos : forall l,
  Forall (fun x => (1 <= x)%nat) l -> (1 <= list_prod_nat l)%nat.
Proof.
  intros l H. induction H as [| x tl Hx Htl IH]; simpl; [lia |].
  nia.
Qed.

Lemma list_prod_le_max_pow : forall l M,
  Forall (fun x => (x <= M)%nat) l ->
  (list_prod_nat l <= M ^ length l)%nat.
Proof.
  intros l M H. induction H as [| x tl Hx Htl IH]; simpl; [lia |].
  nia.
Qed.

Lemma rad_list_pow_le : forall d l,
  (1 <= d)%nat ->
  Forall (fun x => (1 <= x)%nat) l ->
  (rad (list_prod_nat (map (fun x => (x ^ d)%nat) l)) <= list_prod_nat l)%nat.
Proof.
  intros d l Hd Hpos.
  induction Hpos as [| x tl Hx Htl IH]; simpl.
  - rewrite rad_1. lia.
  - assert (Hxd : (1 <= x ^ d)%nat) by (pose proof (Nat.pow_nonzero x d ltac:(lia)); lia).
    assert (Htlp : (1 <= list_prod_nat (map (fun y => (y ^ d)%nat) tl))%nat).
    { apply list_prod_nat_pos. rewrite Forall_map.
      apply Forall_impl with (P := fun y => (1 <= y)%nat); [| exact Htl].
      intros y Hy. pose proof (Nat.pow_nonzero y d ltac:(lia)). lia. }
    pose proof (rad_mul_le (x ^ d) (list_prod_nat (map (fun y => (y ^ d)%nat) tl)) Hxd Htlp) as Hmul.
    pose proof (rad_pow_le_rad x d Hx Hd) as Hpow.
    pose proof (rad_le x Hx) as Hrx.
    nia.
Qed.

(** ========================================================================= *)
(** 2. PROJECTIVE LOG-HEIGHT & SCALE / REBASE INVARIANCE                      *)
(** ========================================================================= *)

Definition pc_log_rho (lnB : R) (n : nat) : R :=
  ln (INR n) / lnB.

Lemma pc_log_rho_1 : forall lnB,
  lnB <> 0 -> pc_log_rho lnB 1%nat = 0.
Proof.
  intros lnB HlnB. unfold pc_log_rho. simpl. rewrite ln_1. field; exact HlnB.
Qed.

Lemma pc_log_rho_mul : forall lnB a b,
  (1 <= a)%nat -> (1 <= b)%nat ->
  pc_log_rho lnB (a * b)%nat = pc_log_rho lnB a + pc_log_rho lnB b.
Proof.
  intros lnB a b Ha Hb. unfold pc_log_rho.
  rewrite mult_INR, ln_mult; [lra | apply lt_0_INR; lia | apply lt_0_INR; lia].
Qed.

Lemma pc_log_rho_pow : forall lnB p e,
  lnB <> 0 -> (1 <= p)%nat ->
  pc_log_rho lnB (p ^ e)%nat = INR e * pc_log_rho lnB p.
Proof.
  intros lnB p e HlnB Hp. induction e as [| e IH].
  - simpl. rewrite (pc_log_rho_1 lnB HlnB). lra.
  - replace (p ^ S e)%nat with (p * p ^ e)%nat by reflexivity.
    assert (Hpe : (1 <= p ^ e)%nat) by (pose proof (Nat.pow_nonzero p e ltac:(lia)); lia).
    rewrite pc_log_rho_mul by assumption.
    rewrite IH, S_INR. lra.
Qed.

Lemma pc_log_rho_strict_inc : forall lnB m n,
  0 < lnB -> (1 <= m)%nat -> (m < n)%nat ->
  pc_log_rho lnB m < pc_log_rho lnB n.
Proof.
  intros lnB m n HlnB Hm Hmn. unfold pc_log_rho, Rdiv.
  apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact HlnB |].
  apply ln_increasing; [apply lt_0_INR; lia | apply lt_INR; exact Hmn].
Qed.

Definition pc_coord_height (lnB : R) (l : list nat) : R :=
  pc_log_rho lnB (list_max_nat l).

Definition pc_coord_proj_height (lnB : R) (g : nat) (l : list nat) : R :=
  pc_coord_height lnB l - pc_log_rho lnB g.

Theorem pc_coord_height_scale_add : forall lnB q l,
  l <> [] -> Forall (fun x => (1 <= x)%nat) l -> (1 <= q)%nat ->
  pc_coord_height lnB (map (fun x => (x * q)%nat) l) =
  pc_coord_height lnB l + pc_log_rho lnB q.
Proof.
  intros lnB q l Hne Hpos Hq. unfold pc_coord_height.
  rewrite list_max_nat_mul_r.
  apply pc_log_rho_mul; [apply list_max_nat_pos; assumption | exact Hq].
Qed.

Theorem pc_coord_proj_height_scale_invariant : forall lnB q g l,
  l <> [] -> Forall (fun x => (1 <= x)%nat) l ->
  (1 <= q)%nat -> (1 <= g)%nat ->
  pc_coord_proj_height lnB (q * g)%nat (map (fun x => (x * q)%nat) l) =
  pc_coord_proj_height lnB g l.
Proof.
  intros lnB q g l Hne Hpos Hq Hg. unfold pc_coord_proj_height.
  rewrite pc_coord_height_scale_add by assumption.
  rewrite pc_log_rho_mul by assumption.
  lra.
Qed.

Theorem pc_coord_height_rebase_scale : forall lnB1 lnB2 l,
  lnB1 <> 0 -> lnB2 <> 0 ->
  pc_coord_height lnB2 l = (lnB1 / lnB2) * pc_coord_height lnB1 l.
Proof.
  intros lnB1 lnB2 l H1 H2. unfold pc_coord_height, pc_log_rho.
  field; split; assumption.
Qed.

(** ========================================================================= *)
(** 3. FIRST MAIN THEOREM ON CYLINDERS (m_D + N_D = h)                        *)
(** ========================================================================= *)

Definition cyl_proximity (lnB : R) (max_n res : nat) : R :=
  pc_log_rho lnB max_n - pc_log_rho lnB res.

Definition cyl_counting (lnB : R) (res : nat) : R :=
  pc_log_rho lnB res.

(** Unconditional First Main Theorem on any cylinder:
    proximity [m_D] + counting [N_D] equals height [h]. *)
Theorem cyl_first_main_theorem : forall lnB max_n res,
  cyl_proximity lnB max_n res + cyl_counting lnB res = pc_log_rho lnB max_n.
Proof.
  intros lnB max_n res. unfold cyl_proximity, cyl_counting. lra.
Qed.

(** Truncated counting [N_D^{(1)} = pc_log_rho lnB (rad res)] is bounded above
    by full counting [N_D = pc_log_rho lnB res]. *)
Theorem cyl_truncated_counting_le : forall lnB res,
  0 < lnB -> (1 <= res)%nat ->
  pc_log_rho lnB (rad res) <= cyl_counting lnB res.
Proof.
  intros lnB res HlnB Hres. unfold cyl_counting.
  pose proof (rad_pos res) as Hrpos.
  pose proof (rad_le res Hres) as Hrle.
  destruct (Nat.eq_dec (rad res) res) as [Heq | Hneq].
  - rewrite Heq. lra.
  - left. apply pc_log_rho_strict_inc; [exact HlnB | exact Hrpos | lia].
Qed.

(** ========================================================================= *)
(** 4. CANONICAL SLOPE & GENERAL-TYPE HYPERSURFACES                           *)
(** ========================================================================= *)

(** Canonical divisor slope [K_X = (d - k - 1) H] of a degree-[d] hypersurface
    in [P^k] (represented as a [(k+1)]-fold cylinder). *)
Definition canonical_slope (d k : nat) : Z :=
  (Z.of_nat d - Z.of_nat k - 1)%Z.

Definition is_general_type_hypersurface (d k : nat) : Prop :=
  (0 < canonical_slope d k)%Z.

Theorem general_type_iff_deg_ge : forall d k,
  is_general_type_hypersurface d k <-> (k + 2 <= d)%nat.
Proof.
  intros d k. unfold is_general_type_hypersurface, canonical_slope. lia.
Qed.

(** ========================================================================= *)
(** 5. NORTHCOTT LATTICE-BOX FINITENESS VIA [N17_SiegelPigeonholeLine]        *)
(** ========================================================================= *)

(** Every duplicate-free list of [(k+1)]-cylinder coordinate tuples with
    maximum coordinate [<= H] has cardinality at most [(S H) ^ (k + 1)],
    directly from [N17_SiegelPigeonholeLine.cart_pow (box_1d H) (k + 1)]. *)
Theorem northcott_coord_box_count : forall (k H : nat) (pts : list (list nat)),
  NoDup pts ->
  (forall l, In l pts -> length l = (k + 1)%nat /\ (list_max_nat l <= H)%nat) ->
  (length pts <= (S H) ^ (k + 1))%nat.
Proof.
  intros k H pts Hnd Hbound.
  set (Zpts := map (map Z.of_nat) pts).
  assert (HndZ : NoDup Zpts).
  { unfold Zpts. clear Hbound. induction Hnd as [| x xs Hnin Hnd' IH]; simpl; [constructor |].
    constructor; [| exact IH].
    intros Hin. apply in_map_iff in Hin as [y [Heq Hy]].
    apply Hnin.
    assert (Hyx : y = x).
    { clear Zpts Hnin Hnd' IH Hy. revert x Heq. induction y as [| a ta IHy]; intros [| b tb] Heq; simpl in Heq;
        try discriminate; [reflexivity |].
      inversion Heq. f_equal; [lia | apply IHy; assumption]. }
    subst y. exact Hy. }
  assert (Hincl : incl Zpts (cart_pow (box_1d H) (k + 1))).
  { intros zl Hin. unfold Zpts in Hin. apply in_map_iff in Hin as [l [<- Hl]].
    destruct (Hbound l Hl) as [Hlen Hmax].
    apply in_cart_pow_iff. split.
    - rewrite length_map. exact Hlen.
    - intros z Hz. apply in_map_iff in Hz as [x [<- Hx]].
      apply (proj2 (proj2 (box_1d_spec H))).
      pose proof (Forall_forall (fun y => (y <= list_max_nat l)%nat) l) as [Hfa _].
      pose proof (Hfa (list_max_nat_Forall_le l) x Hx) as Hxle.
      lia. }
  pose proof (NoDup_incl_length HndZ Hincl) as Hlen_le.
  unfold Zpts in Hlen_le. rewrite length_map, cart_pow_length in Hlen_le.
  destruct (box_1d_spec H) as [Hbox_len _].
  rewrite Hbox_len in Hlen_le. exact Hlen_le.
Qed.

(** ========================================================================= *)
(** 6. PROJECTIVE CYLINDER MIRROR INTERCEPTS AS EXPLICIT BOUNDS               *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 6.1 General (k+1)-Fold Coordinate Reversal Mirror & Height Preservation   *)
(** ------------------------------------------------------------------------- *)

Definition pc_rev_mirror (l : list nat) : list nat := rev l.

Lemma list_max_nat_app : forall l1 l2,
  list_max_nat (l1 ++ l2) = Nat.max (list_max_nat l1) (list_max_nat l2).
Proof.
  intros l1 l2. induction l1 as [| x tl IH]; simpl; [lia |].
  rewrite IH. lia.
Qed.

Lemma list_max_nat_rev : forall l,
  list_max_nat (rev l) = list_max_nat l.
Proof.
  induction l as [| x tl IH]; simpl; [reflexivity |].
  rewrite list_max_nat_app, IH. simpl. lia.
Qed.

Lemma list_prod_nat_app : forall l1 l2,
  list_prod_nat (l1 ++ l2) = (list_prod_nat l1 * list_prod_nat l2)%nat.
Proof.
  intros l1 l2. induction l1 as [| x tl IH]; simpl; [lia |].
  rewrite IH. lia.
Qed.

Lemma list_prod_nat_rev : forall l,
  list_prod_nat (rev l) = list_prod_nat l.
Proof.
  induction l as [| x tl IH]; simpl; [reflexivity |].
  rewrite list_prod_nat_app, IH. simpl. lia.
Qed.

Theorem pc_rev_mirror_involutive : forall l,
  pc_rev_mirror (pc_rev_mirror l) = l.
Proof.
  intros l. unfold pc_rev_mirror. apply rev_involutive.
Qed.

Theorem pc_rev_mirror_preserves_height : forall lnB g l,
  pc_coord_height lnB (pc_rev_mirror l) = pc_coord_height lnB l /\
  pc_coord_proj_height lnB g (pc_rev_mirror l) = pc_coord_proj_height lnB g l.
Proof.
  intros lnB g l. unfold pc_coord_proj_height, pc_coord_height, pc_rev_mirror.
  rewrite list_max_nat_rev. split; reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 6.2 Positive Projective Cylinder [x : y] Log-Ratio Mirror Bounds          *)
(** ------------------------------------------------------------------------- *)

Definition pc_log_ratio (lnB : R) (x y : nat) : R :=
  pc_log_rho lnB x - pc_log_rho lnB y.

Lemma pc_log_rho_nonneg : forall lnB n,
  0 < lnB -> (1 <= n)%nat -> 0 <= pc_log_rho lnB n.
Proof.
  intros lnB n HlnB Hn.
  destruct (Nat.eq_dec n 1%nat) as [-> | Hneq].
  - rewrite pc_log_rho_1 by lra. lra.
  - left. rewrite <- (pc_log_rho_1 lnB ltac:(lra)).
    apply pc_log_rho_strict_inc; [exact HlnB | lia | lia].
Qed.

Lemma pc_log_rho_mono : forall lnB m n,
  0 < lnB -> (1 <= m)%nat -> (m <= n)%nat ->
  pc_log_rho lnB m <= pc_log_rho lnB n.
Proof.
  intros lnB m n HlnB Hm Hmn.
  destruct (Nat.eq_dec m n) as [-> | Hneq]; [lra |].
  left. apply pc_log_rho_strict_inc; [exact HlnB | exact Hm | lia].
Qed.

Theorem pc_log_ratio_swap : forall lnB x y,
  pc_log_ratio lnB y x = - pc_log_ratio lnB x y.
Proof.
  intros lnB x y. unfold pc_log_ratio. lra.
Qed.

Theorem pc_log_ratio_scale_invariant : forall lnB q x y,
  (1 <= q)%nat -> (1 <= x)%nat -> (1 <= y)%nat ->
  pc_log_ratio lnB (x * q)%nat (y * q)%nat = pc_log_ratio lnB x y.
Proof.
  intros lnB q x y Hq Hx Hy. unfold pc_log_ratio.
  rewrite !pc_log_rho_mul by assumption. lra.
Qed.

Theorem pc_log_ratio_rebase_scale : forall lnB1 lnB2 x y,
  lnB1 <> 0 -> lnB2 <> 0 ->
  pc_log_ratio lnB2 x y = (lnB1 / lnB2) * pc_log_ratio lnB1 x y.
Proof.
  intros lnB1 lnB2 x y H1 H2. unfold pc_log_ratio, pc_log_rho.
  field; split; assumption.
Qed.

Theorem pc_log_ratio_intercept_bounds : forall lnB x y,
  0 < lnB -> (1 <= x)%nat -> (1 <= y)%nat ->
  pc_coord_height lnB [y; x] = pc_coord_height lnB [x; y] /\
  Rabs (pc_log_ratio lnB y x) = Rabs (pc_log_ratio lnB x y) /\
  pc_coord_height lnB [x; y] - pc_log_rho lnB (Nat.min x y) =
    Rabs (pc_log_ratio lnB x y) /\
  pc_coord_height lnB [x; y] =
    (pc_log_rho lnB x + pc_log_rho lnB y + Rabs (pc_log_ratio lnB x y)) / 2 /\
  0 <= Rabs (pc_log_ratio lnB x y) <= pc_coord_height lnB [x; y] /\
  (pc_log_ratio lnB x y = 0 <-> x = y).
Proof.
  intros lnB x y HlnB Hx Hy.
  assert (Hmax_swap : list_max_nat [y; x] = list_max_nat [x; y]) by (simpl; lia).
  assert (Hmax_xy : list_max_nat [x; y] = Nat.max x y) by (simpl; lia).
  assert (Hx0 : 0 <= pc_log_rho lnB x) by (apply pc_log_rho_nonneg; assumption).
  assert (Hy0 : 0 <= pc_log_rho lnB y) by (apply pc_log_rho_nonneg; assumption).
  split.
  - unfold pc_coord_height. rewrite Hmax_swap. reflexivity.
  - split.
    + rewrite pc_log_ratio_swap, Rabs_Ropp. reflexivity.
    + unfold pc_coord_height, pc_log_ratio. rewrite Hmax_xy.
      destruct (le_lt_dec x y) as [Hle | Hlt].
      * assert (Hmax : Nat.max x y = y) by lia.
        assert (Hmin : Nat.min x y = x) by lia.
        rewrite Hmax, Hmin.
        pose proof (pc_log_rho_mono lnB x y HlnB Hx Hle) as Hrmono.
        rewrite Rabs_left1 by lra.
        repeat split; try lra.
        -- intros Heq. destruct (Nat.eq_dec x y) as [Heq' | Hneq]; [exact Heq' |].
           pose proof (pc_log_rho_strict_inc lnB x y HlnB Hx ltac:(lia)). lra.
        -- intros ->. lra.
      * assert (Hmax : Nat.max x y = x) by lia.
        assert (Hmin : Nat.min x y = y) by lia.
        rewrite Hmax, Hmin.
        pose proof (pc_log_rho_strict_inc lnB y x HlnB Hy Hlt) as Hrlt.
        rewrite Rabs_pos_eq by lra.
        repeat split; try lra.
        intros Heq. exfalso. lia.
Qed.

Theorem pc_log_ratio_proj_height_bounds : forall lnB g x y,
  0 < lnB -> (1 <= g)%nat -> (g <= x)%nat -> (g <= y)%nat ->
  pc_coord_proj_height lnB g [y; x] = pc_coord_proj_height lnB g [x; y] /\
  0 <= Rabs (pc_log_ratio lnB x y) <= pc_coord_proj_height lnB g [x; y] /\
  pc_coord_proj_height lnB g [x; y] <= pc_coord_height lnB [x; y].
Proof.
  intros lnB g x y HlnB Hg Hgx Hgy.
  assert (Hx : (1 <= x)%nat) by lia.
  assert (Hy : (1 <= y)%nat) by lia.
  destruct (pc_log_ratio_intercept_bounds lnB x y HlnB Hx Hy)
    as [Hswap [_ [Hdiff [_ [Habs_nonneg _]]]]].
  pose proof (pc_log_rho_mono lnB g (Nat.min x y) HlnB Hg ltac:(lia)) as Hgmin.
  pose proof (pc_log_rho_nonneg lnB g HlnB Hg) as Hg0.
  unfold pc_coord_proj_height.
  rewrite Hswap. repeat split; lra.
Qed.

Theorem pc_log_ratio_strict_separation : forall lnB x y,
  0 < lnB -> (1 <= x)%nat -> (1 <= y)%nat ->
  ((x < y)%nat ->
     pc_log_ratio lnB x y < 0 /\
     0 < pc_log_ratio lnB y x /\
     pc_coord_height lnB [x; y] = pc_log_rho lnB y) /\
  ((y < x)%nat ->
     0 < pc_log_ratio lnB x y /\
     pc_log_ratio lnB y x < 0 /\
     pc_coord_height lnB [x; y] = pc_log_rho lnB x) /\
  (x = y ->
     pc_log_ratio lnB x y = 0 /\
     pc_coord_height lnB [x; y] = pc_log_rho lnB x).
Proof.
  intros lnB x y HlnB Hx Hy.
  unfold pc_log_ratio, pc_coord_height. simpl.
  split; [intro H; repeat split | split; [intro H; repeat split | intro H; repeat split]].
  - pose proof (pc_log_rho_strict_inc lnB x y HlnB Hx H). lra.
  - pose proof (pc_log_rho_strict_inc lnB x y HlnB Hx H). lra.
  - replace (Nat.max x (Nat.max y 0%nat)) with y by lia. reflexivity.
  - pose proof (pc_log_rho_strict_inc lnB y x HlnB Hy H). lra.
  - pose proof (pc_log_rho_strict_inc lnB y x HlnB Hy H). lra.
  - replace (Nat.max x (Nat.max y 0%nat)) with x by lia. reflexivity.
  - subst y. lra.
  - subst y. replace (Nat.max x (Nat.max x 0%nat)) with x by lia. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 6.3 Signed Homogeneous Projective Cylinder [x : y] Mirrors & Distinctness *)
(** ------------------------------------------------------------------------- *)

Definition pc_proj_eq (p q : Z * Z) : Prop :=
  (fst p * snd q = snd p * fst q)%Z.

Definition pc_Z_coords (p : Z * Z) : list nat :=
  [Z.to_nat (Z.abs (fst p)); Z.to_nat (Z.abs (snd p))].

Definition pc_Z_height (lnB : R) (p : Z * Z) : R :=
  pc_coord_height lnB (pc_Z_coords p).

Definition pc_Z_proj_height (lnB : R) (g : nat) (p : Z * Z) : R :=
  pc_coord_proj_height lnB g (pc_Z_coords p).

Definition pc_mirror_swap (p : Z * Z) : Z * Z := (snd p, fst p).
Definition pc_mirror_neg_x (p : Z * Z) : Z * Z := ((- fst p)%Z, snd p).
Definition pc_mirror_neg_y (p : Z * Z) : Z * Z := (fst p, (- snd p)%Z).

Definition pc_swap_offset (p : Z * Z) : Z :=
  (Z.abs (fst p) - Z.abs (snd p))%Z.

Theorem pc_Z_mirrors_involutive : forall p,
  pc_mirror_swap (pc_mirror_swap p) = p /\
  pc_mirror_neg_x (pc_mirror_neg_x p) = p /\
  pc_mirror_neg_y (pc_mirror_neg_y p) = p /\
  pc_proj_eq (pc_mirror_neg_x p) (pc_mirror_neg_y p).
Proof.
  intros [x y]. unfold pc_mirror_swap, pc_mirror_neg_x, pc_mirror_neg_y, pc_proj_eq.
  simpl. split; [reflexivity | split; [f_equal; lia | split; [f_equal; lia | nia]]].
Qed.

Theorem pc_Z_mirrors_preserve_height : forall lnB g p,
  pc_Z_height lnB (pc_mirror_swap p) = pc_Z_height lnB p /\
  pc_Z_proj_height lnB g (pc_mirror_swap p) = pc_Z_proj_height lnB g p /\
  pc_Z_height lnB (pc_mirror_neg_x p) = pc_Z_height lnB p /\
  pc_Z_proj_height lnB g (pc_mirror_neg_x p) = pc_Z_proj_height lnB g p /\
  pc_Z_height lnB (pc_mirror_neg_y p) = pc_Z_height lnB p /\
  pc_Z_proj_height lnB g (pc_mirror_neg_y p) = pc_Z_proj_height lnB g p.
Proof.
  intros lnB g [x y].
  unfold pc_Z_proj_height, pc_Z_height, pc_coord_proj_height, pc_coord_height,
         pc_Z_coords, pc_mirror_swap, pc_mirror_neg_x, pc_mirror_neg_y.
  simpl.
  rewrite !Z.abs_opp.
  assert (Hswap : Nat.max (Z.to_nat (Z.abs y)) (Nat.max (Z.to_nat (Z.abs x)) 0%nat) =
                  Nat.max (Z.to_nat (Z.abs x)) (Nat.max (Z.to_nat (Z.abs y)) 0%nat)) by lia.
  rewrite Hswap. repeat split; reflexivity.
Qed.

Theorem pc_Z_swap_mirror_intercept_bounds : forall p,
  (pc_proj_eq (pc_mirror_swap p) p <-> Z.abs (fst p) = Z.abs (snd p)) /\
  pc_swap_offset (pc_mirror_swap p) = (- pc_swap_offset p)%Z /\
  Z.abs (pc_swap_offset (pc_mirror_swap p)) = Z.abs (pc_swap_offset p) /\
  (Z.max (Z.abs (fst p)) (Z.abs (snd p)) =
     Z.min (Z.abs (fst p)) (Z.abs (snd p)) + Z.abs (pc_swap_offset p))%Z /\
  (0 <= Z.abs (pc_swap_offset p) <= Z.max (Z.abs (fst p)) (Z.abs (snd p)))%Z /\
  ((Z.abs (fst p) < Z.abs (snd p))%Z ->
     (pc_swap_offset p <= -1 /\ 1 <= pc_swap_offset (pc_mirror_swap p))%Z) /\
  ((Z.abs (snd p) < Z.abs (fst p))%Z ->
     (1 <= pc_swap_offset p /\ pc_swap_offset (pc_mirror_swap p) <= -1)%Z).
Proof.
  intros [x y].
  unfold pc_proj_eq, pc_mirror_swap, pc_swap_offset. simpl.
  repeat split; try lia; intros; nia.
Qed.

Theorem pc_Z_sign_mirror_intercept_bounds : forall p,
  (pc_proj_eq (pc_mirror_neg_x p) p <-> (fst p = 0 \/ snd p = 0)%Z) /\
  (pc_proj_eq (pc_mirror_neg_y p) p <-> (fst p = 0 \/ snd p = 0)%Z) /\
  (fst (pc_mirror_neg_x p) * snd (pc_mirror_neg_x p) = - (fst p * snd p))%Z /\
  (fst (pc_mirror_neg_y p) * snd (pc_mirror_neg_y p) = - (fst p * snd p))%Z /\
  (fst (pc_mirror_swap p) * snd (pc_mirror_swap p) = fst p * snd p)%Z /\
  ((fst p <> 0 /\ snd p <> 0)%Z ->
     (1 <= Z.abs (fst p) * Z.abs (snd p) <=
        Z.max (Z.abs (fst p)) (Z.abs (snd p)) *
        Z.max (Z.abs (fst p)) (Z.abs (snd p)))%Z) /\
  ((0 < fst p * snd p)%Z ->
     (1 <= fst p * snd p /\
      fst (pc_mirror_neg_x p) * snd (pc_mirror_neg_x p) <= -1)%Z) /\
  ((fst p * snd p < 0)%Z ->
     (fst p * snd p <= -1 /\
      1 <= fst (pc_mirror_neg_x p) * snd (pc_mirror_neg_x p))%Z).
Proof.
  intros [x y].
  unfold pc_proj_eq, pc_mirror_neg_x, pc_mirror_neg_y, pc_mirror_swap. simpl.
  repeat split; try nia; intro H; nia.
Qed.

Theorem pc_Z_mirrors_distinct_and_disjoint_intercepts : forall p,
  (fst p <> 0 \/ snd p <> 0)%Z ->
  ~ pc_proj_eq (pc_mirror_swap p) (pc_mirror_neg_x p) /\
  ~ pc_proj_eq (pc_mirror_swap p) (pc_mirror_neg_y p) /\
  ~ (pc_proj_eq (pc_mirror_swap p) p /\ pc_proj_eq (pc_mirror_neg_x p) p) /\
  (pc_proj_eq (pc_mirror_swap p) p ->
     (1 <= Z.max (Z.abs (fst p)) (Z.abs (snd p)) /\
      Z.abs (fst p) = Z.max (Z.abs (fst p)) (Z.abs (snd p)) /\
      Z.abs (snd p) = Z.max (Z.abs (fst p)) (Z.abs (snd p)))%Z) /\
  (pc_proj_eq (pc_mirror_neg_x p) p ->
     (1 <= Z.max (Z.abs (fst p)) (Z.abs (snd p)) /\
      Z.abs (pc_swap_offset p) = Z.max (Z.abs (fst p)) (Z.abs (snd p)))%Z).
Proof.
  intros [x y] Hnz.
  unfold pc_proj_eq, pc_mirror_swap, pc_mirror_neg_x, pc_mirror_neg_y,
         pc_swap_offset in *.
  simpl in *.
  repeat split; intros; nia.
Qed.

(** ========================================================================= *)
(** 7. COMPACT RP^1 ~= S^1 PROJECTIVE CIRCLE CLOSURE                          *)
(** ========================================================================= *)

Definition pc_to_S1 (p : Z * Z) : R * R :=
  let x := IZR (fst p) in
  let y := IZR (snd p) in
  let r2 := x * x + y * y in
  ((x * x - y * y) / r2, (2 * x * y) / r2).

Lemma pc_r2_pos : forall p : Z * Z,
  (fst p <> 0 \/ snd p <> 0)%Z ->
  0 < IZR (fst p) * IZR (fst p) + IZR (snd p) * IZR (snd p).
Proof.
  intros [x y] [Hx | Hy]; simpl in *.
  - assert (Hne : IZR x <> 0) by (intro H; apply Hx, eq_IZR; exact H). nra.
  - assert (Hne : IZR y <> 0) by (intro H; apply Hy, eq_IZR; exact H). nra.
Qed.

Theorem pc_to_S1_on_circle : forall p : Z * Z,
  (fst p <> 0 \/ snd p <> 0)%Z ->
  let '(X, Y) := pc_to_S1 p in
  X * X + Y * Y = 1.
Proof.
  intros [x y] Hnz.
  pose proof (pc_r2_pos (x, y) Hnz) as Hr2. simpl in Hr2.
  unfold pc_to_S1; simpl. field; lra.
Qed.

Theorem pc_to_S1_scale_invariant : forall (k : Z) (p : Z * Z),
  (k <> 0)%Z -> (fst p <> 0 \/ snd p <> 0)%Z ->
  pc_to_S1 ((k * fst p)%Z, (k * snd p)%Z) = pc_to_S1 p.
Proof.
  intros k [x y] Hk Hnz.
  pose proof (pc_r2_pos (x, y) Hnz) as Hr2. simpl in Hr2.
  assert (HkR : IZR k <> 0) by (intro H; apply Hk, eq_IZR; exact H).
  assert (Hk2 : 0 < IZR k * IZR k) by nra.
  assert (Hden : IZR k * IZR x * (IZR k * IZR x) + IZR k * IZR y * (IZR k * IZR y) <> 0).
  { replace (IZR k * IZR x * (IZR k * IZR x) + IZR k * IZR y * (IZR k * IZR y))
      with ((IZR k * IZR k) * (IZR x * IZR x + IZR y * IZR y)) by ring.
    nra. }
  unfold pc_to_S1; simpl. rewrite !mult_IZR.
  f_equal; (field; split; [lra | exact Hden]).
Qed.

Theorem pc_to_S1_boundary_and_mirrors :
  pc_to_S1 (1%Z, 0%Z) = (1, 0) /\
  pc_to_S1 (0%Z, 1%Z) = (-1, 0) /\
  pc_to_S1 (1%Z, 1%Z) = (0, 1) /\
  (forall p : Z * Z,
     (fst p <> 0 \/ snd p <> 0)%Z ->
     let '(X, Y) := pc_to_S1 p in
     pc_to_S1 (pc_mirror_swap p) = (- X, Y) /\
     pc_to_S1 (pc_mirror_neg_x p) = (X, - Y)).
Proof.
  split; [unfold pc_to_S1; simpl; f_equal; field |].
  split; [unfold pc_to_S1; simpl; f_equal; field |].
  split; [unfold pc_to_S1; simpl; f_equal; field |].
  intros [x y] Hnz.
  pose proof (pc_r2_pos (x, y) Hnz) as Hr2. simpl in Hr2.
  unfold pc_to_S1, pc_mirror_swap, pc_mirror_neg_x; simpl.
  rewrite opp_IZR.
  split; f_equal; field; lra.
Qed.
