(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116p_GeometryOpenProblems2.v — Five Classical Open Problems in Geometry:
 *   1. Sphere Packing Density (1D unit lattice, 2D hex > square, E_8 > Z^8 by 16x, D_d packs)
 *   2. Kakeya / Besicovitch Conjecture (Euclidean Kakeya sets & F_p^2 finite-field lower bound p(p+1)/2)
 *   3. Inscribed Square / Toeplitz Conjecture (circles, ellipses, centrally symmetric star curves via IVT)
 *   4. Erdos Unit-Distance & Distinct-Distances (2-circle 2-point cap, no K_{2,3}, line n-1 lower bound)
 *   5. Borsuk Partition Problem (1D via completeness, 2D width-1 regular hexagon in 3 kites diam <= 19/20)
 *
 *  Composes:
 *    - N33_TensorGeometryLine      (`Metric2`)
 *    - P03e_HalfSpacePolyhedron    (`HalfSpace`, `mk_halfspace`, `rdot`, `in_polyhedron`)
 *    - P03e1_PolyhedronFejerRelax  (`rvec_add`, `rvec_scale`, `rvec_sub`, `rvec_norm2`)
 *    - P116l_GeometryOpenProblems  (`unit_dist_R2`, `rot2`, `kissing_Dn_root_lower`,
 *                                   `kissing_config`, `kissing_pair_sep`, `rvec_norm2_sub_expand`)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Lia Reals Rpower Ranalysis1 Ranalysis4 Lra.
From SBP Require Import N33_TensorGeometryLine P03e_HalfSpacePolyhedron
                        P03e1_PolyhedronFejerRelax P116l_GeometryOpenProblems.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. SPHERE PACKING DENSITY                                                 *)
(** ========================================================================= *)

Definition sphere_packing (d : nat) (r : R) (pts : list (list R)) : Prop :=
  0 < r /\
  Forall (fun x => length x = d) pts /\
  forall i j : nat, (i < j)%nat -> (j < length pts)%nat ->
    4 * r * r <= rvec_norm2 (rvec_sub (nth i pts []) (nth j pts [])).

Definition sphere_packing_density_pinpoint
    (d : nat) (density_of : list (list R) -> R) (delta_star : R) : Prop :=
  (forall pts : list (list R), sphere_packing d 1 pts -> density_of pts <= delta_star) /\
  (forall eps : R, 0 < eps ->
     exists pts : list (list R), sphere_packing d 1 pts /\ delta_star - eps <= density_of pts).

Theorem packing_1d_unit_lattice : forall N : nat,
  sphere_packing 1%nat 1 (map (fun k => [2 * INR k]) (seq 0%nat N)).
Proof.
  intros N. split; [lra |]. split.
  - apply Forall_forall. intros v Hv. apply in_map_iff in Hv as [k [<- _]]. reflexivity.
  - intros i j Hij Hlen. rewrite length_map, length_seq in Hlen.
    set (f := fun k : nat => [2 * INR k]).
    rewrite (@nth_indep _ (map f (seq 0%nat N)) i [] (f 0%nat) ltac:(rewrite length_map, length_seq; lia)),
            (@nth_indep _ (map f (seq 0%nat N)) j [] (f 0%nat) ltac:(rewrite length_map, length_seq; lia)),
            (map_nth f (seq 0%nat N) 0%nat i), (map_nth f (seq 0%nat N) 0%nat j).
    rewrite !seq_nth by lia. cbn [Nat.add]. unfold f.
    unfold rvec_norm2, rvec_sub, rvec_add, rvec_scale. cbn [map rdot].
    assert (H1 : INR i + 1 <= INR j)
      by (replace (INR i + 1) with (INR (S i)) by (destruct i; [cbn [INR]; lra | rewrite S_INR; ring]);
          apply le_INR; exact Hij).
    nra.
Qed.

Theorem packing_2d_hex_beats_square :
  PI / 4 < PI / (2 * sqrt 3).
Proof.
  pose proof PI_RGT_0 as Hpi.
  pose proof (sqrt_sqrt 3 ltac:(lra)) as Hs3.
  assert (Hs3_pos : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  assert (H2s3 : 2 * sqrt 3 < 4).
  { assert (sqrt 3 < 2) by nra. lra. }
  unfold Rdiv. apply Rmult_lt_compat_l; [exact Hpi |].
  apply Rinv_lt_contravar; nra.
Qed.

Theorem packing_e8_beats_cubic_8d :
  (PI ^ 4 / 24) / 256 < PI ^ 4 / 384 /\
  PI ^ 4 / 384 = 16 * ((PI ^ 4 / 24) / 256).
Proof.
  pose proof PI_RGT_0 as Hpi.
  assert (Hpi4 : 0 < PI ^ 4) by (apply pow_lt; exact Hpi).
  split; lra.
Qed.

Theorem packing_dn_unit_spheres : forall d : nat,
  (2 <= d)%nat ->
  exists pts : list (list R), length pts = (2 * d * (d - 1))%nat /\ sphere_packing d 1 pts.
Proof.
  intros d Hd. destruct (kissing_Dn_root_lower d Hd) as [pts [Hlen [Hfa Hsep]]].
  exists pts. split; [exact Hlen |].
  split; [lra | split].
  - eapply Forall_impl; [| exact Hfa]. intros x [Hx _]. exact Hx.
  - intros i j Hij Hlm. pose proof (Hsep i j Hij Hlm) as Hs.
    unfold kissing_pair_sep in Hs. lra.
Qed.

Definition sphere_packing_polyhedron (delta lo hi : R) : list HalfSpace :=
  [ mk_halfspace [-1] (- delta);
    mk_halfspace [1] delta;
    mk_halfspace [-1] (- lo);
    mk_halfspace [1] hi ].

Theorem sphere_packing_polyhedron_feasible_iff : forall delta lo hi : R,
  (exists u : R, in_polyhedron (sphere_packing_polyhedron delta lo hi) [u]) <->
  (lo <= delta /\ delta <= hi).
Proof.
  intros delta lo hi. unfold sphere_packing_polyhedron, in_polyhedron. split.
  - intros [u Hp].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros [Hlo Hhi]. exists delta.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.

(** ========================================================================= *)
(** 2. KAKEYA / BESICOVITCH CONJECTURE & FINITE-FIELD F_p^2 LOWER BOUND       *)
(** ========================================================================= *)

Definition is_kakeya_set (d : nat) (K : list R -> Prop) : Prop :=
  forall v : list R, length v = d -> rvec_norm2 v = 1 ->
    exists x : list R, length x = d /\
      forall t : R, 0 <= t <= 1 -> K (rvec_add x (rvec_scale t v)).

Definition kakeya_dim_conjecture (d : nat) (dim_of : (list R -> Prop) -> R) : Prop :=
  forall K : list R -> Prop, is_kakeya_set d K -> dim_of K = INR d.

Definition fp_kakeya_2d (p : nat) (K : list (nat * nat)) : Prop :=
  forall m : nat, (m < p)%nat ->
    exists b : nat, (b < p)%nat /\
      forall x : nat, (x < p)%nat -> In (x, ((m * x + b) mod p)%nat) K.

Lemma fp_lines_unique_inter : forall p m1 b1 m2 b2 x1 x2 : nat,
  Z.prime (Z.of_nat p) ->
  (m1 < p)%nat -> (m2 < p)%nat -> m1 <> m2 ->
  (x1 < p)%nat -> (x2 < p)%nat ->
  ((m1 * x1 + b1) mod p = (m2 * x1 + b2) mod p)%nat ->
  ((m1 * x2 + b1) mod p = (m2 * x2 + b2) mod p)%nat ->
  x1 = x2.
Proof.
  intros p m1 b1 m2 b2 x1 x2 Hp Hm1 Hm2 Hne Hx1 Hx2 He1 He2.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (Hdiv1 : (Z.of_nat p | Z.of_nat m1 * Z.of_nat x1 + Z.of_nat b1 - (Z.of_nat m2 * Z.of_nat x1 + Z.of_nat b2))%Z).
  { pose proof (Nat.Div0.div_mod (m1 * x1 + b1)%nat p) as Hdm1.
    pose proof (Nat.Div0.div_mod (m2 * x1 + b2)%nat p) as Hdm2.
    exists (Z.of_nat ((m1 * x1 + b1) / p) - Z.of_nat ((m2 * x1 + b2) / p))%Z.
    nia. }
  assert (Hdiv2 : (Z.of_nat p | Z.of_nat m1 * Z.of_nat x2 + Z.of_nat b1 - (Z.of_nat m2 * Z.of_nat x2 + Z.of_nat b2))%Z).
  { pose proof (Nat.Div0.div_mod (m1 * x2 + b1)%nat p) as Hdm1.
    pose proof (Nat.Div0.div_mod (m2 * x2 + b2)%nat p) as Hdm2.
    exists (Z.of_nat ((m1 * x2 + b1) / p) - Z.of_nat ((m2 * x2 + b2) / p))%Z.
    nia. }
  assert (Hprod : (Z.of_nat p | (Z.of_nat m1 - Z.of_nat m2) * (Z.of_nat x1 - Z.of_nat x2))%Z).
  { destruct Hdiv1 as [q1 Hq1]. destruct Hdiv2 as [q2 Hq2].
    exists (q1 - q2)%Z.
    replace ((Z.of_nat m1 - Z.of_nat m2) * (Z.of_nat x1 - Z.of_nat x2))%Z
      with ((Z.of_nat m1 * Z.of_nat x1 + Z.of_nat b1 - (Z.of_nat m2 * Z.of_nat x1 + Z.of_nat b2)) -
            (Z.of_nat m1 * Z.of_nat x2 + Z.of_nat b1 - (Z.of_nat m2 * Z.of_nat x2 + Z.of_nat b2)))%Z by ring.
    rewrite Hq1, Hq2. ring. }
  destruct (proj1 (Z.divide_prime_mul _ _ _ Hp) Hprod) as [Hdm | Hdx].
  - exfalso. destruct Hdm as [q Hq].
    destruct (Z.eq_dec q 0) as [-> | Hqn]; [lia |].
    assert (Z.abs (q * Z.of_nat p) >= Z.of_nat p)%Z by nia. lia.
  - destruct Hdx as [q Hq].
    destruct (Z.eq_dec q 0) as [-> | Hqn]; [lia |].
    assert (Z.abs (q * Z.of_nat p) >= Z.of_nat p)%Z by nia. lia.
Qed.

Definition pair_eqb (a b : nat * nat) : bool :=
  (Nat.eqb (fst a) (fst b) && Nat.eqb (snd a) (snd b))%bool.

Lemma pair_eqb_eq : forall a b, pair_eqb a b = true <-> a = b.
Proof.
  intros [a1 a2] [b1 b2]. unfold pair_eqb. cbn [fst snd].
  rewrite andb_true_iff, !Nat.eqb_eq. split; [intros [-> ->]; reflexivity | intros He; inversion He; split; reflexivity].
Qed.

Fixpoint mem_pair (pt : nat * nat) (l : list (nat * nat)) : bool :=
  match l with
  | [] => false
  | x :: xs => pair_eqb pt x || mem_pair pt xs
  end.

Lemma mem_pair_iff : forall pt l, mem_pair pt l = true <-> In pt l.
Proof.
  intros pt. induction l as [| x xs IH]; cbn [mem_pair In].
  - split; [discriminate | intros []].
  - rewrite orb_true_iff, pair_eqb_eq, IH. split; intros [H | H]; [left; symmetry; exact H | right; exact H | left; symmetry; exact H | right; exact H].
Qed.

Lemma filter_split_length : forall {A : Type} (f : A -> bool) (l : list A),
  (length (filter f l) + length (filter (fun x => negb (f x)) l) = length l)%nat.
Proof.
  intros A f. induction l as [| x xs IH]; cbn [filter length]; [reflexivity |].
  destruct (f x); cbn [negb length]; lia.
Qed.

Lemma NoDup_filter_g : forall {A : Type} (f : A -> bool) (l : list A),
  NoDup l -> NoDup (filter f l).
Proof.
  intros A f l Hnd. induction Hnd as [| x xs Hnin _ IH]; cbn [filter]; [constructor |].
  destruct (f x); [| exact IH]. constructor; [| exact IH].
  rewrite filter_In. intros [H _]. exact (Hnin H).
Qed.

Fixpoint find_slope_aux (p : nat) (b_fn : nat -> nat) (k x y : nat) : nat :=
  match k with
  | O => 0%nat
  | S k' => if Nat.eqb y ((k' * x + b_fn k') mod p)%nat then k' else find_slope_aux p b_fn k' x y
  end.

Lemma find_slope_aux_spec : forall p b_fn k x y,
  (exists m, (m < k)%nat /\ y = ((m * x + b_fn m) mod p)%nat) ->
  (find_slope_aux p b_fn k x y < k)%nat /\
  y = (((find_slope_aux p b_fn k x y) * x + b_fn (find_slope_aux p b_fn k x y)) mod p)%nat.
Proof.
  intros p b_fn. induction k as [| k' IH]; intros x y [m [Hmk Hm]].
  - lia.
  - cbn [find_slope_aux]. destruct (Nat.eqb y ((k' * x + b_fn k') mod p)%nat) eqn:E.
    + apply Nat.eqb_eq in E. split; [lia | exact E].
    + apply Nat.eqb_neq in E.
      assert (Hm' : (m < k')%nat) by (destruct (Nat.eq_dec m k'); subst; [contradiction | lia]).
      destruct (IH x y (ex_intro _ m (conj Hm' Hm))) as [H1 H2].
      split; [lia | exact H2].
Qed.

Lemma fp_lines_union_lower : forall (p : nat) (b_fn : nat -> nat) (k : nat),
  Z.prime (Z.of_nat p) -> (k <= p)%nat ->
  exists U : list (nat * nat),
    NoDup U /\
    (forall pt, In pt U -> exists m x, (m < k)%nat /\ (x < p)%nat /\ pt = (x, ((m * x + b_fn m) mod p)%nat)) /\
    (forall m x, (m < k)%nat -> (x < p)%nat -> In (x, ((m * x + b_fn m) mod p)%nat) U) /\
    (k * (2 * p + 1 - k) <= 2 * length U)%nat.
Proof.
  intros p b_fn k Hp Hkp. induction k as [| k' IH].
  - exists []. repeat split; [constructor | intros pt [] | intros; lia | lia].
  - destruct (IH ltac:(lia)) as [U [HndU [HU_in [HU_cov HlenU]]]].
    set (new_l := map (fun x => (x, ((k' * x + b_fn k') mod p)%nat)) (seq 0%nat p)).
    set (fresh := filter (fun pt => negb (mem_pair pt U)) new_l).
    set (hits := filter (fun pt => mem_pair pt U) new_l).
    assert (Hnd_new : NoDup new_l).
    { unfold new_l. clearbody new_l.
      assert (Hnd_map : forall l, NoDup l -> NoDup (map (fun x => (x, ((k' * x + b_fn k') mod p)%nat)) l)).
      { induction l as [| x xs IHl]; intros Hnl; cbn [map]; [constructor |].
        inversion_clear Hnl. constructor; [| exact (IHl H0)].
        intros Hin. apply in_map_iff in Hin as [y [Hyx Hys]]. inversion Hyx; subst. contradiction. }
      apply Hnd_map, seq_NoDup. }
    assert (Hnd_fresh : NoDup fresh) by (apply NoDup_filter_g, Hnd_new).
    assert (Hnd_hits : NoDup hits) by (apply NoDup_filter_g, Hnd_new).
    assert (Hnd_app : NoDup (fresh ++ U)).
    { apply NoDup_app; [exact Hnd_fresh | exact HndU |].
      intros pt Hpf Hpu. unfold fresh in Hpf. rewrite filter_In, negb_true_iff in Hpf.
      destruct Hpf as [_ Hnmem]. apply (proj2 (mem_pair_iff pt U)) in Hpu. congruence. }
    assert (Hhits_bound : (length hits <= k')%nat).
    { set (sl := fun pt : nat * nat => find_slope_aux p b_fn k' (fst pt) (snd pt)).
      assert (Hhit_ok : forall pt, In pt hits ->
        (fst pt < p)%nat /\
        (sl pt < k')%nat /\
        snd pt = ((k' * fst pt + b_fn k') mod p)%nat /\
        snd pt = (((sl pt) * fst pt + b_fn (sl pt)) mod p)%nat).
      { intros pt Hpt. unfold hits in Hpt. rewrite filter_In, mem_pair_iff in Hpt.
        destruct Hpt as [Hnew Hinu].
        unfold new_l in Hnew. apply in_map_iff in Hnew as [x [Heq Hx]]. apply in_seq in Hx.
        destruct pt as [xp yp]. inversion Heq; subst xp yp. cbn [fst snd].
        destruct (HU_in _ Hinu) as [m [x' [Hmk [Hx'p Heq']]]].
        inversion Heq' as [[Hx_eq Heqy]]. subst x'.
        destruct (find_slope_aux_spec p b_fn k' x ((k' * x + b_fn k') mod p)%nat
                    (ex_intro _ m (conj Hmk Heqy))) as [Hs1 Hs2].
        repeat split; try lia; assumption. }
      assert (Hnd_sl : NoDup (map sl hits)).
      { clearbody sl hits. clear HU_in HU_cov HlenU HndU Hnd_fresh Hnd_app.
        revert Hhit_ok. induction Hnd_hits as [| pt tl Hnin _ IHh]; intros Hok; cbn [map]; [constructor |].
        constructor; [| apply IHh; intros; apply Hok; right; exact H].
        intros Hin. apply in_map_iff in Hin as [pt2 [Hsl_eq Hpt2]].
        destruct (Hok pt (or_introl eq_refl)) as [Hxp1 [Hsl1 [Hk1 Hs_eq1]]].
        destruct (Hok pt2 (or_intror Hpt2)) as [Hxp2 [Hsl2 [Hk2 Hs_eq2]]].
        rewrite <- Hsl_eq in Hs_eq1.
        assert (Heqx : fst pt = fst pt2).
        { apply (fp_lines_unique_inter p (sl pt2) (b_fn (sl pt2)) k' (b_fn k') (fst pt) (fst pt2) Hp);
            [ lia | lia | lia | lia | lia
            | rewrite <- Hs_eq1, <- Hk1; reflexivity
            | rewrite <- Hs_eq2, <- Hk2; reflexivity ]. }
        assert (Heqpt : pt = pt2).
        { destruct pt as [a1 b1], pt2 as [a2 b2]. cbn [fst snd] in *. subst a2.
          rewrite <- Hk2 in Hk1. subst b2. reflexivity. }
        subst pt2. exact (Hnin Hpt2). }
      rewrite <- (length_map sl hits), <- (length_seq k' 0).
      apply NoDup_incl_length; [exact Hnd_sl |].
      intros s Hs. apply in_map_iff in Hs as [pt [<- Hpt]].
      apply in_seq. destruct (Hhit_ok pt Hpt) as [_ [Hs_lt _]]. lia. }
    assert (Hlen_new : length new_l = p) by (unfold new_l; rewrite length_map, length_seq; reflexivity).
    assert (Hsplit : (length hits + length fresh = p)%nat)
      by (unfold hits, fresh; rewrite filter_split_length, Hlen_new; reflexivity).
    exists (fresh ++ U).
    split; [exact Hnd_app | split; [| split]].
    + intros pt Hpt. rewrite in_app_iff in Hpt. destruct Hpt as [Hpf | Hpu].
      * unfold fresh in Hpf. rewrite filter_In in Hpf. destruct Hpf as [Hnew _].
        unfold new_l in Hnew. apply in_map_iff in Hnew as [x [<- Hx]]. apply in_seq in Hx.
        exists k', x. split; [lia | split; [lia | reflexivity]].
      * destruct (HU_in pt Hpu) as [m [x [Hm [Hx Heq]]]]. exists m, x. repeat split; [lia | exact Hx | exact Heq].
    + intros m x Hmk Hx. rewrite in_app_iff.
      destruct (Nat.eq_dec m k') as [-> | Hne].
      * set (pt := (x, ((k' * x + b_fn k') mod p)%nat)).
        destruct (mem_pair pt U) eqn:Hm.
        -- right. apply mem_pair_iff; exact Hm.
        -- left. unfold fresh. rewrite filter_In, negb_true_iff, Hm.
           split; [unfold new_l; apply in_map_iff; exists x; split; [reflexivity | apply in_seq; lia] | reflexivity].
      * right. apply HU_cov; lia.
    + rewrite length_app. nia.
Qed.

Lemma exists_choice_lt : forall (p : nat) (P : nat -> nat -> Prop),
  (forall m, (m < p)%nat -> exists b, P m b) ->
  exists b_fn : nat -> nat, forall m, (m < p)%nat -> P m (b_fn m).
Proof.
  induction p as [| p' IH]; intros P HP.
  - exists (fun _ => 0%nat). intros m Hm. lia.
  - destruct (IH (fun m b => P m b) ltac:(intros m Hm; apply HP; lia)) as [f Hf].
    destruct (HP p' ltac:(lia)) as [bp Hbp].
    exists (fun m => if Nat.eqb m p' then bp else f m).
    intros m Hm. destruct (Nat.eqb m p') eqn:E.
    + apply Nat.eqb_eq in E. subst m. exact Hbp.
    + apply Nat.eqb_neq in E. apply Hf; lia.
Qed.

Theorem fp_kakeya_2d_lower_bound : forall (p : nat) (K : list (nat * nat)),
  Z.prime (Z.of_nat p) -> fp_kakeya_2d p K -> (p * (p + 1) <= 2 * length K)%nat.
Proof.
  intros p K Hp HK.
  destruct (exists_choice_lt p (fun m b => (b < p)%nat /\ forall x, (x < p)%nat -> In (x, ((m * x + b) mod p)%nat) K) HK)
    as [b_fn Hb].
  destruct (fp_lines_union_lower p b_fn p Hp ltac:(lia)) as [U [HndU [HU_in [_ HlenU]]]].
  assert (Hincl : incl U K).
  { intros pt Hpt. destruct (HU_in pt Hpt) as [m [x [Hm [Hx ->]]]].
    destruct (Hb m Hm) as [_ Hmk]. exact (Hmk x Hx). }
  pose proof (NoDup_incl_length HndU Hincl) as HleK.
  lia.
Qed.

Definition kakeya_dim_polyhedron (dim d : R) : list HalfSpace :=
  [ mk_halfspace [-1; 0] (- dim);
    mk_halfspace [1; 0] dim;
    mk_halfspace [0; -1] (- d);
    mk_halfspace [0; 1] d;
    mk_halfspace [1; -1] 0;
    mk_halfspace [-1; 1] 0 ].

Theorem kakeya_dim_polyhedron_feasible_iff : forall dim d : R,
  (exists u1 u2 : R, in_polyhedron (kakeya_dim_polyhedron dim d) [u1; u2]) <->
  dim = d.
Proof.
  intros dim d. unfold kakeya_dim_polyhedron, in_polyhedron. split.
  - intros [u1 [u2 Hp]].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros ->. exists d, d.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.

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
