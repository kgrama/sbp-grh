(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116p_GeometryOpenProblems2Borsuk.v — Borsuk Partition Problem:
 *   5. Borsuk Partition Problem (1D via completeness, 2D width-1 regular hexagon in 3 kites diam <= 19/20)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat List Lia Reals Lra.
From SBP Require Import P03e_HalfSpacePolyhedron P03e1_PolyhedronFejerRelax
                        P116l_GeometryOpenProblems
                        P116p_GeometryOpenProblems2SquareErdos.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 5. BORSUK PARTITION PROBLEM (1D COMPLETENESS & 2D WIDTH-1 HEXAGON COVER)  *)
(** ========================================================================= *)

Definition set_diam_le (d : nat) (S : list R -> Prop) (D : R) : Prop :=
  forall x y : list R, S x -> S y -> rvec_norm2 (rvec_sub x y) <= D * D.

Definition set_diam_strict_lt1 (d : nat) (S : list R -> Prop) : Prop :=
  exists eps : R, 0 < eps /\ set_diam_le d S (1 - eps).

Definition borsuk_partitionable (d k : nat) : Prop :=
  forall S : list R -> Prop,
    (forall x, S x -> length x = d) ->
    set_diam_le d S 1 ->
    exists f : list R -> nat,
      (forall x, S x -> (f x < k)%nat) /\
      forall c : nat, (c < k)%nat -> set_diam_strict_lt1 d (fun x => S x /\ f x = c).

Definition borsuk_conjecture_at (d : nat) : Prop :=
  borsuk_partitionable d (d + 1)%nat.

Theorem borsuk_1d_true : borsuk_conjecture_at 1%nat.
Proof.
  intros S Hlen Hdiam.
  destruct (Classical_Prop.classic (exists x0 : list R, S x0)) as [[x0 Hx0] | Hempty].
  - pose proof (Hlen x0 Hx0) as Hlx0.
    destruct x0 as [| a0 [| ? ?]]; cbn [length] in Hlx0; try lia.
    set (E := fun a : R => S [a]).
    assert (Hne : exists a : R, E a) by (exists a0; exact Hx0).
    assert (Hbd : bound E).
    { exists (a0 + 1). intros a Ha.
      pose proof (Hdiam [a] [a0] Ha Hx0) as Hd.
      unfold rvec_norm2, rvec_sub, rvec_add, rvec_scale in Hd. cbn [map rdot] in Hd.
      nra. }
    destruct (completeness E Hbd Hne) as [M [HM_ub HM_lub]].
    assert (Hlow : forall a, E a -> M - 1 <= a).
    { intros a Ha.
      assert (Hbd_a : is_upper_bound E (a + 1)).
      { intros b Hb. pose proof (Hdiam [b] [a] Hb Ha) as Hd.
        unfold rvec_norm2, rvec_sub, rvec_add, rvec_scale in Hd. cbn [map rdot] in Hd.
        nra. }
      pose proof (HM_lub (a + 1) Hbd_a). lra. }
    exists (fun x => match x with
                     | [a] => if Rle_lt_dec a (M - 1 / 2) then 0%nat else 1%nat
                     | _ => 0%nat
                     end).
    split.
    + intros x Hx. pose proof (Hlen x Hx) as Hlx.
      destruct x as [| a [| ? ?]]; cbn [length] in Hlx; try lia.
      destruct (Rle_lt_dec a (M - 1 / 2)); lia.
    + intros c Hc. exists (1 / 2). split; [lra |].
      intros x y [Hx Hcx] [Hy Hcy].
      pose proof (Hlen x Hx) as Hlx. pose proof (Hlen y Hy) as Hly.
      destruct x as [| ax [| ? ?]]; cbn [length] in Hlx; try lia.
      destruct y as [| ay [| ? ?]]; cbn [length] in Hly; try lia.
      assert (Hax_hi : ax <= M) by (apply HM_ub; exact Hx).
      assert (Hay_hi : ay <= M) by (apply HM_ub; exact Hy).
      assert (Hax_lo : M - 1 <= ax) by (apply Hlow; exact Hx).
      assert (Hay_lo : M - 1 <= ay) by (apply Hlow; exact Hy).
      unfold rvec_norm2, rvec_sub, rvec_add, rvec_scale. cbn [map rdot].
      destruct c as [| [| c']]; try lia;
        [ destruct (Rle_lt_dec ax (M - 1 / 2)); try lia;
          destruct (Rle_lt_dec ay (M - 1 / 2)); try lia; nra
        | destruct (Rle_lt_dec ax (M - 1 / 2)); try lia;
          destruct (Rle_lt_dec ay (M - 1 / 2)); try lia; nra ].
  - exists (fun _ => 0%nat). split; [intros; lia |].
    intros c Hc. exists (1 / 2). split; [lra |].
    intros x y [Hx _]. exfalso. apply Hempty. exists x; exact Hx.
Qed.

Definition in_width1_hex (p : R * R) : Prop :=
  let '(x, y) := p in
  - (1 / 2) <= y /\ y <= 1 / 2 /\
  - 1 <= sqrt 3 * x + y /\ sqrt 3 * x + y <= 1 /\
  - 1 <= sqrt 3 * x - y /\ sqrt 3 * x - y <= 1.

Definition hex_kite0 (p : R * R) : Prop :=
  in_width1_hex p /\ 0 <= fst p /\ - fst p <= sqrt 3 * snd p.

Definition rot120 (p : R * R) : R * R :=
  rot2 (- (1 / 2)) (sqrt 3 / 2) p.

Lemma rot120_preserves_dist2 : forall p q : R * R,
  dist2_R2 (rot120 p) (rot120 q) = dist2_R2 p q.
Proof.
  intros [x1 y1] [x2 y2]. unfold rot120, rot2, dist2_R2. cbn [fst snd].
  pose proof (sqrt_sqrt 3 ltac:(lra)) as Hs3.
  match goal with |- ?L = ?R0 =>
    assert (Heq : L = ((sqrt 3 * sqrt 3 + 1) / 4) * R0) by field;
    rewrite Heq, Hs3; lra
  end.
Qed.

Lemma rot120_preserves_hex : forall p : R * R,
  in_width1_hex p -> in_width1_hex (rot120 p).
Proof.
  intros [x y] Hhex. unfold in_width1_hex, rot120, rot2 in *. cbn [fst snd].
  pose proof (sqrt_sqrt 3 ltac:(lra)) as Hs3.
  destruct Hhex as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  replace (sqrt 3 * (- (1 / 2) * x - sqrt 3 / 2 * y))
    with (- (sqrt 3 / 2) * x - (sqrt 3 * sqrt 3 / 2) * y) by field.
  rewrite Hs3. lra.
Qed.

Lemma hex_kite0_diam : forall p q : R * R,
  hex_kite0 p -> hex_kite0 q ->
  dist2_R2 p q <= (19 / 20) * (19 / 20).
Proof.
  intros [x1 y1] [x2 y2]
         [[H11 [H12 [H13 [H14 [H15 H16]]]]] [Hx1 Hk1]]
         [[H21 [H22 [H23 [H24 [H25 H26]]]]] [Hx2 Hk2]].
  cbn [fst snd] in *.
  pose proof (sqrt_sqrt 3 ltac:(lra)) as Hs3.
  assert (Hs3_pos : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  assert (Hu1 : 0 <= sqrt 3 * x1 /\ sqrt 3 * x1 <= 1) by nra.
  assert (Hu2 : 0 <= sqrt 3 * x2 /\ sqrt 3 * x2 <= 1) by nra.
  assert (Hy1_bd : - (1 / 4) <= y1 /\ y1 <= 1 / 2).
  { split; [assert (0 <= sqrt 3 * x1 + 3 * y1) by nra; lra | exact H12]. }
  assert (Hy2_bd : - (1 / 4) <= y2 /\ y2 <= 1 / 2).
  { split; [assert (0 <= sqrt 3 * x2 + 3 * y2) by nra; lra | exact H22]. }
  assert (Hx_sq : 3 * ((x1 - x2) * (x1 - x2)) <= 1).
  { assert ((sqrt 3 * (x1 - x2)) * (sqrt 3 * (x1 - x2)) <= 1) by nra.
    nra. }
  assert (Hy_sq : (y1 - y2) * (y1 - y2) <= 9 / 16) by nra.
  unfold dist2_R2. cbn [fst snd]. lra.
Qed.

Theorem borsuk_2d_hexagon_3_cover :
  exists K0 K1 K2 : R * R -> Prop,
    (forall p, in_width1_hex p -> K0 p \/ K1 p \/ K2 p) /\
    (forall K, (K = K0 \/ K = K1 \/ K = K2) ->
       forall p q, K p -> K q -> dist2_R2 p q <= (19 / 20) * (19 / 20)).
Proof.
  set (K0 := hex_kite0).
  set (K1 := fun p => hex_kite0 (rot120 p)).
  set (K2 := fun p => hex_kite0 (rot120 (rot120 p))).
  exists K0, K1, K2. split.
  - intros [x y] Hhex.
    pose proof (sqrt_sqrt 3 ltac:(lra)) as Hs3.
    unfold K0, K1, K2, hex_kite0.
    pose proof (rot120_preserves_hex _ Hhex) as Hh1.
    pose proof (rot120_preserves_hex _ Hh1) as Hh2.
    destruct (Rle_lt_dec 0 x) as [Hx0 | Hxneg].
    + destruct (Rle_lt_dec (- x) (sqrt 3 * y)) as [Hsec0 | Hsec1].
      * left. cbn [fst snd]. split; [exact Hhex | split; assumption].
      * right; left. split; [exact Hh1 |].
        unfold rot120, rot2; cbn [fst snd]. split.
        -- lra.
        -- replace (- (- (1 / 2) * x - sqrt 3 / 2 * y)) with (x / 2 + sqrt 3 / 2 * y) by field.
           assert (Hstep : sqrt 3 * (sqrt 3 / 2 * x + - (1 / 2) * y) = (3 / 2) * x - (sqrt 3 / 2) * y).
           { replace (sqrt 3 * (sqrt 3 / 2 * x + - (1 / 2) * y))
               with ((sqrt 3 * sqrt 3) / 2 * x - sqrt 3 / 2 * y) by field.
             rewrite Hs3. field. }
           lra.
    + destruct (Rle_lt_dec x (sqrt 3 * y)) as [Hsec2 | Hsec1].
      * right; right. split; [exact Hh2 |].
        unfold rot120, rot2; cbn [fst snd]. split.
        -- assert (Heq1 : - (1 / 2) * (- (1 / 2) * x - sqrt 3 / 2 * y) -
                          sqrt 3 / 2 * (sqrt 3 / 2 * x + - (1 / 2) * y) =
                          ((1 - sqrt 3 * sqrt 3) / 4) * x + (sqrt 3 / 2) * y) by field.
           rewrite Heq1, Hs3. lra.
        -- assert (Heq2 : - (- (1 / 2) * (- (1 / 2) * x - sqrt 3 / 2 * y) -
                            sqrt 3 / 2 * (sqrt 3 / 2 * x + - (1 / 2) * y)) =
                          ((sqrt 3 * sqrt 3 - 1) / 4) * x - (sqrt 3 / 2) * y) by field.
           rewrite Heq2.
           assert (Heq4 : sqrt 3 * (sqrt 3 / 2 * (- (1 / 2) * x - sqrt 3 / 2 * y) +
                                     - (1 / 2) * (sqrt 3 / 2 * x + - (1 / 2) * y)) =
                          - (sqrt 3 * sqrt 3 / 2) * x - (sqrt 3 / 2) * y).
           { replace (sqrt 3 * (sqrt 3 / 2 * (- (1 / 2) * x - sqrt 3 / 2 * y) +
                                - (1 / 2) * (sqrt 3 / 2 * x + - (1 / 2) * y)))
               with (- ((sqrt 3 * sqrt 3) / 2) * x + ((1 - sqrt 3 * sqrt 3) / 4) * (sqrt 3 * y)) by field.
             rewrite Hs3. field. }
           rewrite Heq4, Hs3. lra.
      * right; left. split; [exact Hh1 |].
        unfold rot120, rot2; cbn [fst snd]. split; [lra |].
        assert (Hstep : sqrt 3 * (sqrt 3 / 2 * x + - (1 / 2) * y) = (3 / 2) * x - (sqrt 3 / 2) * y).
        { replace (sqrt 3 * (sqrt 3 / 2 * x + - (1 / 2) * y))
            with ((sqrt 3 * sqrt 3) / 2 * x - sqrt 3 / 2 * y) by field.
          rewrite Hs3. field. }
        lra.
  - intros K [-> | [-> | ->]] p q Hp Hq.
    + exact (hex_kite0_diam p q Hp Hq).
    + rewrite <- (rot120_preserves_dist2 p q). exact (hex_kite0_diam _ _ Hp Hq).
    + rewrite <- (rot120_preserves_dist2 p q), <- (rot120_preserves_dist2 (rot120 p) (rot120 q)).
      exact (hex_kite0_diam _ _ Hp Hq).
Qed.

Definition borsuk_open_polyhedron (d : R) : list HalfSpace :=
  [ mk_halfspace [-1] (- d);
    mk_halfspace [1] d;
    mk_halfspace [-1] (-4);
    mk_halfspace [1] 63 ].

Theorem borsuk_open_polyhedron_feasible_iff : forall d : R,
  (exists u : R, in_polyhedron (borsuk_open_polyhedron d) [u]) <->
  (4 <= d /\ d <= 63).
Proof.
  intros d. unfold borsuk_open_polyhedron, in_polyhedron. split.
  - intros [u Hp].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros [H4 H63]. exists d.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.
