(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116p_GeometryOpenProblems2SquareErdos.v — Inscribed Square & Erdos Distance Problems:
 *   3. Inscribed Square / Toeplitz Conjecture (circles, ellipses, centrally symmetric star curves via IVT)
 *   4. Erdos Unit-Distance & Distinct-Distances (2-circle 2-point cap, no K_{2,3}, line n-1 lower bound)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat List Lia Reals Rpower Ranalysis1 Ranalysis4 Lra.
From SBP Require Import P03e_HalfSpacePolyhedron P116l_GeometryOpenProblems.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 3. INSCRIBED SQUARE PROBLEM (TOEPLITZ CONJECTURE)                         *)
(** ========================================================================= *)

Definition dist2_R2 (p q : R * R) : R :=
  (fst p - fst q) * (fst p - fst q) + (snd p - snd q) * (snd p - snd q).

Definition is_square_R2 (p1 p2 p3 p4 : R * R) : Prop :=
  exists s : R,
    0 < s /\
    dist2_R2 p1 p2 = s /\ dist2_R2 p2 p3 = s /\
    dist2_R2 p3 p4 = s /\ dist2_R2 p4 p1 = s /\
    dist2_R2 p1 p3 = 2 * s /\ dist2_R2 p2 p4 = 2 * s.

Definition toeplitz_inscribed_square_conjecture : Prop :=
  forall gamma : R -> R * R,
    (forall t, continuity_pt (fun u => fst (gamma u)) t /\ continuity_pt (fun u => snd (gamma u)) t) ->
    gamma 0 = gamma 1 ->
    (forall t1 t2, 0 <= t1 -> t1 < t2 -> t2 < 1 -> gamma t1 <> gamma t2) ->
    exists t1 t2 t3 t4 : R,
      0 <= t1 /\ t1 < t2 /\ t2 < t3 /\ t3 < t4 /\ t4 < 1 /\
      is_square_R2 (gamma t1) (gamma t2) (gamma t3) (gamma t4).

Theorem inscribed_square_circle : forall r : R,
  0 < r ->
  exists p1 p2 p3 p4 : R * R,
    (forall p, In p [p1; p2; p3; p4] -> fst p * fst p + snd p * snd p = r * r) /\
    is_square_R2 p1 p2 p3 p4.
Proof.
  intros r Hr. exists (r, 0), (0, r), (-r, 0), (0, -r). split.
  - intros p Hp. cbn [In] in Hp.
    destruct Hp as [<- | [<- | [<- | [<- | []]]]]; cbn [fst snd]; ring.
  - exists (2 * r * r). unfold dist2_R2. cbn [fst snd]. repeat split; nra.
Qed.

Theorem inscribed_square_ellipse : forall a b : R,
  0 < a -> 0 < b ->
  exists p1 p2 p3 p4 : R * R,
    (forall p, In p [p1; p2; p3; p4] -> (fst p / a) * (fst p / a) + (snd p / b) * (snd p / b) = 1) /\
    is_square_R2 p1 p2 p3 p4.
Proof.
  intros a b Ha Hb.
  set (den := sqrt (a * a + b * b)).
  assert (Hden_sq : den * den = a * a + b * b) by (unfold den; apply sqrt_sqrt; nra).
  assert (Hden_pos : 0 < den) by (unfold den; apply sqrt_lt_R0; nra).
  set (t := (a * b) / den).
  assert (Ht_pos : 0 < t) by (unfold t; apply Rdiv_lt_0_compat; nra).
  exists (t, t), (-t, t), (-t, -t), (t, -t). split.
  - intros p Hp. cbn [In] in Hp.
    assert (Hel : (t / a) * (t / a) + (t / b) * (t / b) = 1).
    { unfold t.
      replace ((a * b / den / a) * (a * b / den / a) + (a * b / den / b) * (a * b / den / b))
        with ((a * a + b * b) / (den * den)) by (field; repeat split; lra).
      rewrite Hden_sq. field. nra. }
    destruct Hp as [<- | [<- | [<- | [<- | []]]]]; cbn [fst snd];
      try exact Hel;
      replace ((- t / a) * (- t / a)) with ((t / a) * (t / a)) by (field; lra);
      try replace ((- t / b) * (- t / b)) with ((t / b) * (t / b)) by (field; lra);
      exact Hel.
  - exists (4 * t * t). unfold dist2_R2. cbn [fst snd]. repeat split; nra.
Qed.

Theorem inscribed_square_centrally_symmetric_star : forall rad_fn : R -> R,
  continuity rad_fn ->
  (forall th, 0 < rad_fn th) ->
  (forall th, rad_fn (th + PI) = rad_fn th) ->
  exists th : R,
    is_square_R2
      (rad_fn th * cos th, rad_fn th * sin th)
      (rad_fn (th + PI / 2) * cos (th + PI / 2), rad_fn (th + PI / 2) * sin (th + PI / 2))
      (rad_fn (th + PI) * cos (th + PI), rad_fn (th + PI) * sin (th + PI))
      (rad_fn (th + 3 * PI / 2) * cos (th + 3 * PI / 2), rad_fn (th + 3 * PI / 2) * sin (th + 3 * PI / 2)).
Proof.
  intros rad_fn Hcont Hpos Hper.
  set (g := fun th => rad_fn th - rad_fn (th + PI / 2)).
  assert (Hg_cont : continuity g).
  { unfold g. apply continuity_minus; [exact Hcont |].
    change (fun th => rad_fn (th + PI / 2)) with (comp rad_fn (fun th => th + PI / 2)).
    apply continuity_comp; [| exact Hcont].
    intros x eps Heps. exists eps. split; [exact Heps |].
    intros y [_ Hy]. cbn [dist R_met] in *. unfold R_dist in *.
    replace (y + PI / 2 - (x + PI / 2)) with (y - x) by ring. exact Hy. }
  assert (Hg_pi2 : g (PI / 2) = - g 0).
  { unfold g. replace (PI / 2 + PI / 2) with (0 + PI) by field. rewrite Hper, Rplus_0_l. ring. }
  assert (Hroot : exists th : R, rad_fn th = rad_fn (th + PI / 2)).
  { destruct (Rtotal_order (g 0) 0) as [Hneg | [Hz | Hpos0]].
    - destruct (IVT g 0 (PI / 2) Hg_cont ltac:(pose proof PI_RGT_0; lra) Hneg ltac:(lra)) as [th [_ Hth]].
      exists th. unfold g in Hth. lra.
    - exists 0. unfold g in Hz. lra.
    - set (gneg := fun th => - g th).
      assert (Hgneg_cont : continuity gneg) by (apply continuity_opp; exact Hg_cont).
      destruct (IVT gneg 0 (PI / 2) Hgneg_cont ltac:(pose proof PI_RGT_0; lra)
                  ltac:(unfold gneg; lra) ltac:(unfold gneg; lra)) as [th [_ Hth]].
      exists th. unfold gneg, g in Hth. lra. }
  destruct Hroot as [th Hrad_eq].
  exists th.
  set (r0 := rad_fn th).
  assert (Hr1 : rad_fn (th + PI / 2) = r0) by (unfold r0; symmetry; exact Hrad_eq).
  assert (Hr2 : rad_fn (th + PI) = r0) by (unfold r0; apply Hper).
  assert (Hr3 : rad_fn (th + 3 * PI / 2) = r0).
  { replace (th + 3 * PI / 2) with ((th + PI / 2) + PI) by field. rewrite Hper. exact Hr1. }
  rewrite Hr1, Hr2, Hr3. fold r0.
  assert (Hc1 : cos (th + PI / 2) = - sin th) by (rewrite cos_plus, cos_PI2, sin_PI2; ring).
  assert (Hs1 : sin (th + PI / 2) = cos th) by (rewrite sin_plus, cos_PI2, sin_PI2; ring).
  assert (Hc2 : cos (th + PI) = - cos th) by (rewrite cos_plus, cos_PI, sin_PI; ring).
  assert (Hs2 : sin (th + PI) = - sin th) by (rewrite sin_plus, cos_PI, sin_PI; ring).
  assert (Hc3 : cos (th + 3 * PI / 2) = sin th).
  { replace (th + 3 * PI / 2) with ((th + PI / 2) + PI) by field.
    rewrite cos_plus, cos_PI, sin_PI, Hc1. ring. }
  assert (Hs3 : sin (th + 3 * PI / 2) = - cos th).
  { replace (th + 3 * PI / 2) with ((th + PI / 2) + PI) by field.
    rewrite sin_plus, cos_PI, sin_PI, Hs1. ring. }
  rewrite Hc1, Hs1, Hc2, Hs2, Hc3, Hs3.
  pose proof (sin2_cos2 th) as Hsc. unfold Rsqr in Hsc.
  exists (2 * r0 * r0).
  assert (Hr0_pos : 0 < r0) by apply Hpos.
  unfold dist2_R2. cbn [fst snd].
  repeat split; [nra | | | | | | ];
    [ transitivity (2 * r0 * r0 * (sin th * sin th + cos th * cos th)); [ring | rewrite Hsc; ring]
    | transitivity (2 * r0 * r0 * (sin th * sin th + cos th * cos th)); [ring | rewrite Hsc; ring]
    | transitivity (2 * r0 * r0 * (sin th * sin th + cos th * cos th)); [ring | rewrite Hsc; ring]
    | transitivity (2 * r0 * r0 * (sin th * sin th + cos th * cos th)); [ring | rewrite Hsc; ring]
    | transitivity (4 * r0 * r0 * (sin th * sin th + cos th * cos th)); [ring | rewrite Hsc; ring]
    | transitivity (4 * r0 * r0 * (sin th * sin th + cos th * cos th)); [ring | rewrite Hsc; ring] ].
Qed.

(** ========================================================================= *)
(** 4. ERDOS UNIT-DISTANCE & DISTINCT-DISTANCES PROBLEMS                      *)
(** ========================================================================= *)

Fixpoint count_unit_with (p : R * R) (pts : list (R * R)) : nat :=
  match pts with
  | [] => 0%nat
  | q :: qs =>
      ((if Req_EM_T (dist2_R2 p q) 1 then 1%nat else 0%nat) + count_unit_with p qs)%nat
  end.

Fixpoint count_unit_pairs (pts : list (R * R)) : nat :=
  match pts with
  | [] => 0%nat
  | p :: ps => (count_unit_with p ps + count_unit_pairs ps)%nat
  end.

Definition erdos_unit_distance_conjecture : Prop :=
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall pts : list (R * R), (1 <= length pts)%nat ->
        INR (count_unit_pairs pts) <= C * Rpower (INR (length pts)) (1 + eps).

Lemma unit_circle_line_at_most_2 : forall dx dy k u1 v1 u2 v2 u3 v3 : R,
  (dx <> 0 \/ dy <> 0) ->
  dx * u1 + dy * v1 = k -> dx * u2 + dy * v2 = k -> dx * u3 + dy * v3 = k ->
  u1 * u1 + v1 * v1 = 1 -> u2 * u2 + v2 * v2 = 1 -> u3 * u3 + v3 * v3 = 1 ->
  (u1 = u2 /\ v1 = v2) \/ (u1 = u3 /\ v1 = v3) \/ (u2 = u3 /\ v2 = v3).
Proof.
  intros dx dy k u1 v1 u2 v2 u3 v3 Hnz Hl1 Hl2 Hl3 Hc1 Hc2 Hc3.
  assert (Hquad : forall A B C r1 r2 r3 : R,
    0 < A ->
    A * r1 * r1 + B * r1 + C = 0 ->
    A * r2 * r2 + B * r2 + C = 0 ->
    A * r3 * r3 + B * r3 + C = 0 ->
    r1 = r2 \/ r1 = r3 \/ r2 = r3).
  { intros A B C r1 r2 r3 HA Hq1 Hq2 Hq3.
    destruct (Req_dec r1 r2) as [-> | H12]; [left; reflexivity |].
    destruct (Req_dec r1 r3) as [-> | H13]; [right; left; reflexivity |].
    destruct (Req_dec r2 r3) as [-> | H23]; [right; right; reflexivity |].
    exfalso.
    assert (H12' : (r1 - r2) * (A * (r1 + r2) + B) = 0) by nra.
    assert (H13' : (r1 - r3) * (A * (r1 + r3) + B) = 0) by nra.
    destruct (Rmult_integral _ _ H12') as [| Ha12]; [lra |].
    destruct (Rmult_integral _ _ H13') as [| Ha13]; [lra |].
    assert (A * (r2 - r3) = 0) by lra. nra. }
  destruct Hnz as [Hdx | Hdy].
  - set (A := dx * dx + dy * dy). set (B := -2 * k * dy). set (C := k * k - dx * dx).
    assert (HA : 0 < A) by (unfold A; nra).
    assert (Hq : forall u v, dx * u + dy * v = k -> u * u + v * v = 1 -> A * v * v + B * v + C = 0).
    { intros u v Hl Hc. unfold A, B, C.
      assert (dx * u = k - dy * v) by lra.
      nra. }
    destruct (Hquad A B C v1 v2 v3 HA (Hq u1 v1 Hl1 Hc1) (Hq u2 v2 Hl2 Hc2) (Hq u3 v3 Hl3 Hc3))
      as [Hv | [Hv | Hv]];
      [ left; split; [| exact Hv]; assert (dx * (u1 - u2) = 0) by (rewrite Hv in Hl1; lra); nra
      | right; left; split; [| exact Hv]; assert (dx * (u1 - u3) = 0) by (rewrite Hv in Hl1; lra); nra
      | right; right; split; [| exact Hv]; assert (dx * (u2 - u3) = 0) by (rewrite Hv in Hl2; lra); nra ].
  - set (A := dx * dx + dy * dy). set (B := -2 * k * dx). set (C := k * k - dy * dy).
    assert (HA : 0 < A) by (unfold A; nra).
    assert (Hq : forall u v, dx * u + dy * v = k -> u * u + v * v = 1 -> A * u * u + B * u + C = 0).
    { intros u v Hl Hc. unfold A, B, C.
      assert (dy * v = k - dx * u) by lra.
      nra. }
    destruct (Hquad A B C u1 u2 u3 HA (Hq u1 v1 Hl1 Hc1) (Hq u2 v2 Hl2 Hc2) (Hq u3 v3 Hl3 Hc3))
      as [Hu | [Hu | Hu]];
      [ left; split; [exact Hu |]; assert (dy * (v1 - v2) = 0) by (rewrite Hu in Hl1; lra); nra
      | right; left; split; [exact Hu |]; assert (dy * (v1 - v3) = 0) by (rewrite Hu in Hl1; lra); nra
      | right; right; split; [exact Hu |]; assert (dy * (v2 - v3) = 0) by (rewrite Hu in Hl2; lra); nra ].
Qed.

Theorem unit_circles_at_most_2_intersections : forall c1 c2 p1 p2 p3 : R * R,
  c1 <> c2 ->
  p1 <> p2 -> p1 <> p3 -> p2 <> p3 ->
  unit_dist_R2 c1 p1 -> unit_dist_R2 c2 p1 ->
  unit_dist_R2 c1 p2 -> unit_dist_R2 c2 p2 ->
  unit_dist_R2 c1 p3 -> unit_dist_R2 c2 p3 ->
  False.
Proof.
  intros [a1 b1] [a2 b2] [x1 y1] [x2 y2] [x3 y3] Hc H12 H13 H23
         Hu11 Hu21 Hu12 Hu22 Hu13 Hu23.
  unfold unit_dist_R2 in *. cbn [fst snd] in *.
  set (dx := a2 - a1). set (dy := b2 - b1).
  assert (Hnz : dx <> 0 \/ dy <> 0).
  { destruct (Req_dec dx 0), (Req_dec dy 0); [exfalso; apply Hc; f_equal; unfold dx, dy in *; lra | right; lra | left; lra | left; lra]. }
  set (u1 := x1 - a1). set (v1 := y1 - b1).
  set (u2 := x2 - a1). set (v2 := y2 - b1).
  set (u3 := x3 - a1). set (v3 := y3 - b1).
  set (k := (dx * dx + dy * dy) / 2).
  assert (Hl : forall x y,
    (a1 - x) * (a1 - x) + (b1 - y) * (b1 - y) = 1 ->
    (a2 - x) * (a2 - x) + (b2 - y) * (b2 - y) = 1 ->
    dx * (x - a1) + dy * (y - b1) = k /\ (x - a1) * (x - a1) + (y - b1) * (y - b1) = 1).
  { intros x y H1 H2. unfold k, dx, dy. split; [| nra].
    assert (Hid : 2 * ((a2 - a1) * (x - a1) + (b2 - b1) * (y - b1)) =
      ((a1 - x) * (a1 - x) + (b1 - y) * (b1 - y)) - ((a2 - x) * (a2 - x) + (b2 - y) * (b2 - y)) +
      ((a2 - a1) * (a2 - a1) + (b2 - b1) * (b2 - b1))) by ring.
    rewrite H1, H2 in Hid. apply Rmult_eq_reg_l with 2; [rewrite Hid; field | lra]. }
  destruct (Hl x1 y1 Hu11 Hu21) as [Hl1 Hc1].
  destruct (Hl x2 y2 Hu12 Hu22) as [Hl2 Hc2].
  destruct (Hl x3 y3 Hu13 Hu23) as [Hl3 Hc3].
  destruct (unit_circle_line_at_most_2 dx dy k u1 v1 u2 v2 u3 v3 Hnz Hl1 Hl2 Hl3 Hc1 Hc2 Hc3)
    as [[Hu Hv] | [[Hu Hv] | [Hu Hv]]];
    unfold u1, u2, u3, v1, v2, v3 in Hu, Hv;
    [apply H12 | apply H13 | apply H23]; f_equal; lra.
Qed.

Theorem unit_dist_graph_no_K23 : forall c1 c2 p1 p2 p3 : R * R,
  c1 <> c2 -> p1 <> p2 -> p1 <> p3 -> p2 <> p3 ->
  ~ (unit_dist_R2 c1 p1 /\ unit_dist_R2 c2 p1 /\
     unit_dist_R2 c1 p2 /\ unit_dist_R2 c2 p2 /\
     unit_dist_R2 c1 p3 /\ unit_dist_R2 c2 p3).
Proof.
  intros c1 c2 p1 p2 p3 Hc H12 H13 H23 [A [B [C [D [E F]]]]].
  exact (unit_circles_at_most_2_intersections c1 c2 p1 p2 p3 Hc H12 H13 H23 A B C D E F).
Qed.

Theorem line_points_unit_pairs : forall n : nat,
  (1 <= n)%nat ->
  count_unit_pairs (map (fun k => (INR k, 0)) (seq 0%nat n)) = (n - 1)%nat.
Proof.
  assert (Hgen : forall n m : nat, (1 <= n)%nat ->
    count_unit_pairs (map (fun k => (INR k, 0)) (seq m n)) = (n - 1)%nat).
  { induction n as [| n' IH]; intros m Hn; [lia |].
    cbn [seq map count_unit_pairs].
    destruct n' as [| n''].
    - cbn [seq map count_unit_with count_unit_pairs]. lia.
    - rewrite (IH (S m) ltac:(lia)).
      assert (Htail : forall l a,
        (forall k, In k l -> (S a < k)%nat) ->
        count_unit_with (INR a, 0) (map (fun k => (INR k, 0)) l) = 0%nat).
      { induction l as [| x xs IHl]; intros a Hgt; cbn [map count_unit_with]; [reflexivity |].
        assert (Hx : (S a < x)%nat) by (apply Hgt; left; reflexivity).
        assert (Hne : dist2_R2 (INR a, 0) (INR x, 0) <> 1).
        { unfold dist2_R2. cbn [fst snd].
          assert (INR a + 2 <= INR x).
          { replace (INR a + 2) with (INR (S (S a))) by (rewrite !S_INR; ring).
            apply le_INR; exact Hx. }
          nra. }
        destruct (Req_EM_T _ 1); [contradiction |].
        rewrite (IHl a ltac:(intros; apply Hgt; right; assumption)). reflexivity. }
      replace (seq (S m) (S n'')) with ((S m) :: seq (S (S m)) n'') by reflexivity.
      cbn [map count_unit_with].
      assert (Hadj : dist2_R2 (INR m, 0) (INR (S m), 0) = 1).
      { unfold dist2_R2. cbn [fst snd]. rewrite S_INR. ring. }
      destruct (Req_EM_T (dist2_R2 (INR m, 0) (INR (S m), 0)) 1); [| contradiction].
      rewrite Htail by (intros k Hk; apply in_seq in Hk; lia).
      lia. }
  intros n Hn. exact (Hgen n 0%nat Hn).
Qed.

Definition erdos_unit_exp_polyhedron (alpha : R) : list HalfSpace :=
  [ mk_halfspace [-1] (- alpha);
    mk_halfspace [1] alpha;
    mk_halfspace [-1] (-1);
    mk_halfspace [1] (4 / 3) ].

Theorem erdos_unit_exp_polyhedron_feasible_iff : forall alpha : R,
  (exists u : R, in_polyhedron (erdos_unit_exp_polyhedron alpha) [u]) <->
  (1 <= alpha /\ alpha <= 4 / 3).
Proof.
  intros alpha. unfold erdos_unit_exp_polyhedron, in_polyhedron. split.
  - intros [u Hp].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros [H1 H43]. exists alpha.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.
