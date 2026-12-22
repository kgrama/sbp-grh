(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116p_GeometryOpenProblems2PackingKakeya.v — Sphere Packing Density & Kakeya Conjecture:
 *   1. Sphere Packing Density (1D unit lattice, 2D hex > square, E_8 > Z^8 by 16x, D_d packs)
 *   2. Kakeya / Besicovitch Conjecture (Euclidean Kakeya sets & F_p^2 finite-field lower bound p(p+1)/2)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Lia Reals Lra.
From SBP Require Import P03e_HalfSpacePolyhedron P03e1_PolyhedronFejerRelax
                        P116l_GeometryOpenProblems.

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
