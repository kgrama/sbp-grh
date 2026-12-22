(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap1a_UnitSubgroupExtCoset.v — Coset Subgroup Extension H -> <H, g>
    and Dual Extension D -> D' (P87 composed analysis series, strictly below
    P108/P117).

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra FinFun.
From SBP Require Import N05_ContinuousLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N17_SiegelPigeonholeLine
                        N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87an1_ComplexPrimitiveCylCore P87ao1a_FiniteComplexSums
                        P87ao2a_TwistedThetaCore
                        P87ap1a_UnitSubgroupExtCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. SUBGROUP EXTENSION H -> <H, g> AND DUAL EXTENSION D -> D'              *)
(** ========================================================================= *)

Definition coset_ext_list (q_n : nat) (H : list nat) (g d : nat) : list nat :=
  flat_map (fun k => map (fun h => mul_q q_n h (pow_q q_n g k)) H) (seq 0 d).

Definition find_coset_k (q_n : nat) (q : Z) (H : list nat) (g d x : nat) : nat :=
  match find (fun k => mem_nat (mul_q q_n x (inv_q q (pow_q q_n g k))) H) (seq 0 d) with
  | Some k => k
  | None => 0%nat
  end.

Definition ext_char (q_n : nat) (q : Z) (H : list nat) (g d j : nat) (f : nat -> R) (x : nat) : R :=
  let k := find_coset_k q_n q H g d x in
  let h := mul_q q_n x (inv_q q (pow_q q_n g k)) in
  f h + INR k * ((f (pow_q q_n g d) + 2 * PI * INR j) / INR d).

Lemma coset_pow_diff_in_H : forall q H g d k1 k2,
  (1 < q)%Z -> is_subgroup q H -> In g (U_q (Z.to_nat q)) ->
  (k1 < d)%nat -> (k2 < d)%nat ->
  (forall k, (1 <= k < d)%nat -> ~ In (pow_q (Z.to_nat q) g k) H) ->
  In (mul_q (Z.to_nat q) (pow_q (Z.to_nat q) g k1) (inv_q q (pow_q (Z.to_nat q) g k2))) H ->
  k1 = k2.
Proof.
  intros q H g d k1 k2 Hq HH Hg Hk1 Hk2 Hmin Hin.
  set (q_n := Z.to_nat q) in *.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  assert (Hinv_qn : forall a, In a (U_q q_n) -> In (inv_q q a) (U_q q_n) /\ mul_q q_n a (inv_q q a) = 1%nat)
    by (intro a; exact (inv_q_spec q a Hq)).
  assert (Hinv_pow : forall k,
    mul_q q_n (pow_q q_n g k) (inv_q q (pow_q q_n g k)) = 1%nat).
  { intros k. exact (proj2 (Hinv_qn (pow_q q_n g k) (pow_q_in_U_q q_n g k Hq2 Hg))). }
  destruct (Nat.lt_total k1 k2) as [Hlt | [Heq | Hgt]].
  - exfalso. apply (Hmin (k2 - k1)%nat ltac:(lia)).
    destruct HH as [_ [Hsub [_ [Hmul HinvH]]]].
    assert (Hu1 : In (mul_q q_n (pow_q q_n g k1) (inv_q q (pow_q q_n g k2))) (U_q q_n)) by (apply Hsub; exact Hin).
    pose proof (HinvH _ Hin) as Hinv_in.
    assert (Heq_inv : inv_q q (mul_q q_n (pow_q q_n g k1) (inv_q q (pow_q q_n g k2))) = pow_q q_n g (k2 - k1)).
    { eapply unit_mul_cancel_l; [exact Hq | apply Hsub; exact Hinv_in | apply pow_q_in_U_q; [exact Hq2 | exact Hg] | exact Hu1 |].
      change (Z.to_nat q) with q_n.
      rewrite (proj2 (Hinv_qn _ Hu1)).
      rewrite (mul_q_assoc q_n (pow_q q_n g k1) (inv_q q (pow_q q_n g k2)) (pow_q q_n g (k2 - k1)) Hq2).
      rewrite (mul_q_comm q_n (inv_q q (pow_q q_n g k2)) (pow_q q_n g (k2 - k1))).
      rewrite <- (mul_q_assoc q_n (pow_q q_n g k1) (pow_q q_n g (k2 - k1)) (inv_q q (pow_q q_n g k2)) Hq2).
      rewrite <- (pow_q_add q_n g k1 (k2 - k1) Hq2 Hg).
      replace (k1 + (k2 - k1))%nat with k2 by lia.
      symmetry; apply Hinv_pow. }
    rewrite <- Heq_inv; exact Hinv_in.
  - exact Heq.
  - exfalso. apply (Hmin (k1 - k2)%nat ltac:(lia)).
    assert (Heq_pow : mul_q q_n (pow_q q_n g k1) (inv_q q (pow_q q_n g k2)) = pow_q q_n g (k1 - k2)).
    { replace k1 with ((k1 - k2) + k2)%nat at 1 by lia.
      rewrite (pow_q_add q_n g (k1 - k2) k2 Hq2 Hg), (mul_q_assoc q_n _ _ _ Hq2), Hinv_pow.
      apply mul_q_1_r; [exact Hq2 | apply pow_q_in_U_q; [exact Hq2 | exact Hg]]. }
    rewrite <- Heq_pow; exact Hin.
Qed.

Lemma coset_ext_unique : forall q H g d h1 k1 h2 k2,
  (1 < q)%Z -> is_subgroup q H -> In g (U_q (Z.to_nat q)) ->
  (forall k, (1 <= k < d)%nat -> ~ In (pow_q (Z.to_nat q) g k) H) ->
  In h1 H -> (k1 < d)%nat ->
  In h2 H -> (k2 < d)%nat ->
  mul_q (Z.to_nat q) h1 (pow_q (Z.to_nat q) g k1) =
  mul_q (Z.to_nat q) h2 (pow_q (Z.to_nat q) g k2) ->
  k1 = k2 /\ h1 = h2.
Proof.
  intros q H g d h1 k1 h2 k2 Hq HH Hg Hmin Hh1 Hk1 Hh2 Hk2 Heq.
  set (q_n := Z.to_nat q) in *.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  pose proof HH as [_ [Hsub [_ [Hmul HinvH]]]].
  assert (Hu1 : In h1 (U_q q_n)) by (apply Hsub; exact Hh1).
  assert (Hu2 : In h2 (U_q q_n)) by (apply Hsub; exact Hh2).
  assert (Hgk1 : In (pow_q q_n g k1) (U_q q_n)) by (apply pow_q_in_U_q; [exact Hq2 | exact Hg]).
  assert (Hgk2 : In (pow_q q_n g k2) (U_q q_n)) by (apply pow_q_in_U_q; [exact Hq2 | exact Hg]).
  assert (Hinv_in : In (mul_q q_n (pow_q q_n g k1) (inv_q q (pow_q q_n g k2))) H).
  { assert (Hrw : mul_q q_n (pow_q q_n g k1) (inv_q q (pow_q q_n g k2)) = mul_q q_n (inv_q q h1) h2).
    { pose proof (inv_q_spec q h1 Hq Hu1) as [Hiu1 Hi1]. fold q_n in Hiu1, Hi1.
      pose proof (inv_q_spec q (pow_q q_n g k2) Hq Hgk2) as [Hiuk2 Hik2]. fold q_n in Hiuk2, Hik2.
      apply (f_equal (mul_q q_n (inv_q q h1))) in Heq.
      rewrite <- !mul_q_assoc, (mul_q_comm q_n (inv_q q h1) h1), Hi1, mul_q_1_l in Heq;
        [| exact Hq2 | exact Hgk1 | exact Hq2 | exact Hq2].
      apply (f_equal (fun z => mul_q q_n z (inv_q q (pow_q q_n g k2)))) in Heq.
      rewrite Heq, mul_q_assoc, Hik2, mul_q_1_r;
        [reflexivity | exact Hq2 | apply mul_q_in_U_q; [exact Hq2 | exact Hiu1 | exact Hu2] | exact Hq2]. }
    rewrite Hrw. apply Hmul; [apply HinvH; exact Hh1 | exact Hh2]. }
  assert (Hk_eq : k1 = k2)
    by (eapply coset_pow_diff_in_H; [exact Hq | exact HH | exact Hg | exact Hk1 | exact Hk2 | exact Hmin | exact Hinv_in]).
  split; [exact Hk_eq |].
  subst k2.
  rewrite (mul_q_comm q_n h1), (mul_q_comm q_n h2) in Heq.
  eapply unit_mul_cancel_l; [exact Hq | exact Hu1 | exact Hu2 | exact Hgk1 | exact Heq].
Qed.

Lemma flat_map_NoDup_disjoint : forall {A : Type} (f : A -> list nat) (l : list A),
  NoDup l ->
  (forall a, In a l -> NoDup (f a)) ->
  (forall a b x, In a l -> In b l -> In x (f a) -> In x (f b) -> a = b) ->
  NoDup (flat_map f l).
Proof.
  intros A f l Hnd Hndf Hdisj. induction l as [| a rest IH]; [constructor |].
  inversion Hnd as [| ? ? Hnot Hndrest]; subst.
  simpl. apply NoDup_app; [apply Hndf; left; reflexivity | apply IH; [exact Hndrest | intros; apply Hndf; right; assumption | intros x y z H1 H2; apply Hdisj; right; assumption] |].
  intros x Hxa Hxrest. apply in_flat_map in Hxrest. destruct Hxrest as [b [Hb Hxb]].
  assert (a = b) by (eapply Hdisj; [left; reflexivity | right; exact Hb | exact Hxa | exact Hxb]).
  subst; contradiction.
Qed.

Lemma coset_mul_reassoc : forall q_n h1 k1 h2 k2 g,
  (2 <= q_n)%nat -> In g (U_q q_n) ->
  mul_q q_n (mul_q q_n h1 (pow_q q_n g k1)) (mul_q q_n h2 (pow_q q_n g k2)) =
  mul_q q_n (mul_q q_n h1 h2) (pow_q q_n g (k1 + k2)).
Proof.
  intros q_n h1 k1 h2 k2 g Hq2 Hg.
  rewrite <- (mul_q_assoc q_n (mul_q q_n h1 (pow_q q_n g k1)) h2 (pow_q q_n g k2) Hq2).
  rewrite (mul_q_comm q_n (mul_q q_n h1 (pow_q q_n g k1)) h2).
  rewrite <- (mul_q_assoc q_n h2 h1 (pow_q q_n g k1) Hq2), (mul_q_comm q_n h2 h1).
  rewrite (mul_q_assoc q_n (mul_q q_n h1 h2) (pow_q q_n g k1) (pow_q q_n g k2) Hq2).
  rewrite <- (pow_q_add q_n g k1 k2 Hq2 Hg). reflexivity.
Qed.

Lemma coset_ext_subgroup_spec : forall q H g d,
  (1 < q)%Z -> is_subgroup q H -> In g (U_q (Z.to_nat q)) ->
  (2 <= d)%nat ->
  In (pow_q (Z.to_nat q) g d) H ->
  (forall k, (1 <= k < d)%nat -> ~ In (pow_q (Z.to_nat q) g k) H) ->
  let H' := coset_ext_list (Z.to_nat q) H g d in
  is_subgroup q H' /\
  length H' = (d * length H)%nat /\
  (forall x, In x H -> In x H') /\
  In g H' /\
  (forall h k, In h H -> (k < d)%nat ->
     find_coset_k (Z.to_nat q) q H g d (mul_q (Z.to_nat q) h (pow_q (Z.to_nat q) g k)) = k /\
     mul_q (Z.to_nat q) (mul_q (Z.to_nat q) h (pow_q (Z.to_nat q) g k)) (inv_q q (pow_q (Z.to_nat q) g k)) = h).
Proof.
  intros q H g d Hq HH Hg Hd Hind Hmin H'.
  set (q_n := Z.to_nat q) in *.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  pose proof HH as [HndH [HsubH [H1H [HmulH HinvH]]]].
  assert (Hnd' : NoDup H').
  { unfold H', coset_ext_list. apply flat_map_NoDup_disjoint; [apply seq_NoDup | |].
    - intros k Hk. apply NoDup_map_on; [exact HndH |].
      intros h1 h2 Hh1 Hh2 Heq.
      eapply (proj2 (coset_ext_unique q H g d h1 k h2 k Hq HH Hg Hmin Hh1 ltac:(apply in_seq in Hk; lia) Hh2 ltac:(apply in_seq in Hk; lia) Heq)).
    - intros k1 k2 x Hk1 Hk2 Hx1 Hx2.
      apply in_seq in Hk1; apply in_seq in Hk2.
      apply in_map_iff in Hx1; destruct Hx1 as [h1 [<- Hh1]].
      apply in_map_iff in Hx2; destruct Hx2 as [h2 [Heq Hh2]].
      symmetry; exact (proj1 (coset_ext_unique q H g d h2 k2 h1 k1 Hq HH Hg Hmin Hh2 ltac:(lia) Hh1 ltac:(lia) Heq)). }
  assert (Hlen' : length H' = (d * length H)%nat).
  { unfold H', coset_ext_list.
    assert (Hfm_len : forall ks : list nat,
      length (flat_map (fun k => map (fun h => mul_q q_n h (pow_q q_n g k)) H) ks) = (length ks * length H)%nat).
    { clear. induction ks as [| k ks IH]; [reflexivity |].
      cbn [flat_map length]. rewrite length_app, length_map, IH. ring. }
    rewrite Hfm_len, length_seq. reflexivity. }
  assert (Hsub' : forall x, In x H' -> In x (U_q q_n)).
  { intros x Hx. unfold H', coset_ext_list in Hx.
    apply in_flat_map in Hx; destruct Hx as [k [_ Hxk]].
    apply in_map_iff in Hxk; destruct Hxk as [h [<- Hh]].
    apply mul_q_in_U_q; [exact Hq2 | apply HsubH; exact Hh | apply pow_q_in_U_q; assumption]. }
  assert (Hin_rep : forall h k, In h H -> (k < d)%nat -> In (mul_q q_n h (pow_q q_n g k)) H').
  { intros h k Hh Hk. unfold H', coset_ext_list. apply in_flat_map.
    exists k; split; [apply in_seq; lia | apply in_map_iff; exists h; split; [reflexivity | exact Hh]]. }
  assert (Hincl : forall x, In x H -> In x H').
  { intros x Hx. rewrite <- (mul_q_1_r q_n x Hq2 (HsubH x Hx)).
    change 1%nat with (pow_q q_n g 0). apply Hin_rep; [exact Hx | lia]. }
  assert (Hg_in : In g H').
  { assert (Hg1 : g = mul_q q_n 1%nat (pow_q q_n g 1%nat))
      by (simpl; rewrite mul_q_1_r, mul_q_1_l; [reflexivity | exact Hq2 | exact Hg | exact Hq2 | exact Hg]).
    rewrite Hg1; apply Hin_rep; [exact H1H | lia]. }
  assert (Hmul_step : forall h1 k1 h2 k2,
    In h1 H -> (k1 < d)%nat -> In h2 H -> (k2 < d)%nat ->
    exists h3 k3, In h3 H /\ (k3 < d)%nat /\
      mul_q q_n (mul_q q_n h1 (pow_q q_n g k1)) (mul_q q_n h2 (pow_q q_n g k2)) =
      mul_q q_n h3 (pow_q q_n g k3)).
  { intros h1 k1 h2 k2 Hh1 Hk1 Hh2 Hk2.
    assert (Hu1 : In h1 (U_q q_n)) by (apply HsubH; exact Hh1).
    assert (Hu2 : In h2 (U_q q_n)) by (apply HsubH; exact Hh2).
    assert (Hpow_mul : mul_q q_n (mul_q q_n h1 (pow_q q_n g k1)) (mul_q q_n h2 (pow_q q_n g k2)) =
                       mul_q q_n (mul_q q_n h1 h2) (pow_q q_n g (k1 + k2)))
      by (exact (coset_mul_reassoc q_n h1 k1 h2 k2 g Hq2 Hg)).
    destruct (le_lt_dec d (k1 + k2)) as [Hge | Hlt].
    - exists (mul_q q_n (mul_q q_n h1 h2) (pow_q q_n g d)), (k1 + k2 - d)%nat.
      split; [apply HmulH; [apply HmulH; assumption | exact Hind] |].
      split; [lia |].
      rewrite Hpow_mul, (mul_q_assoc q_n (mul_q q_n h1 h2) _ _ Hq2).
      rewrite <- (pow_q_add q_n g d (k1 + k2 - d) Hq2 Hg).
      replace (d + (k1 + k2 - d))%nat with (k1 + k2)%nat by lia. reflexivity.
    - exists (mul_q q_n h1 h2), (k1 + k2)%nat.
      split; [apply HmulH; assumption | split; [exact Hlt | exact Hpow_mul]]. }
  assert (Hmul' : forall x y, In x H' -> In y H' -> In (mul_q q_n x y) H').
  { intros x y Hx Hy. unfold H', coset_ext_list in Hx, Hy.
    apply in_flat_map in Hx; destruct Hx as [k1 [Hk1 Hxk1]]; apply in_seq in Hk1.
    apply in_map_iff in Hxk1; destruct Hxk1 as [h1 [<- Hh1]].
    apply in_flat_map in Hy; destruct Hy as [k2 [Hk2 Hyk2]]; apply in_seq in Hk2.
    apply in_map_iff in Hyk2; destruct Hyk2 as [h2 [<- Hh2]].
    destruct (Hmul_step h1 k1 h2 k2 Hh1 ltac:(lia) Hh2 ltac:(lia)) as [h3 [k3 [Hh3 [Hk3 ->]]]].
    apply Hin_rep; assumption. }
  assert (Hinv' : forall x, In x H' -> In (inv_q q x) H').
  { intros x Hx. unfold H', coset_ext_list in Hx.
    apply in_flat_map in Hx; destruct Hx as [k [Hk Hxk]]; apply in_seq in Hk.
    apply in_map_iff in Hxk; destruct Hxk as [h [<- Hh]].
    assert (Hu_x : In (mul_q q_n h (pow_q q_n g k)) (U_q q_n))
      by (apply mul_q_in_U_q; [exact Hq2 | apply HsubH; exact Hh | apply pow_q_in_U_q; [exact Hq2 | exact Hg]]).
    destruct k as [| k'].
    - simpl. rewrite (mul_q_1_r q_n h Hq2 (HsubH h Hh)). apply Hincl, HinvH; exact Hh.
    - set (k2 := (d - S k')%nat).
      set (h2 := mul_q q_n (inv_q q h) (inv_q q (pow_q q_n g d))).
      assert (Hh2 : In h2 H) by (apply HmulH; [apply HinvH; exact Hh | apply HinvH; exact Hind]).
      assert (Heq_inv : inv_q q (mul_q q_n h (pow_q q_n g (S k'))) = mul_q q_n h2 (pow_q q_n g k2)).
      { assert (Hu2 : In (mul_q q_n h2 (pow_q q_n g k2)) (U_q q_n))
          by (apply mul_q_in_U_q; [exact Hq2 | apply HsubH; exact Hh2 | apply pow_q_in_U_q; [exact Hq2 | exact Hg]]).
        assert (Hinv_qn : forall a, In a (U_q q_n) -> In (inv_q q a) (U_q q_n) /\ mul_q q_n a (inv_q q a) = 1%nat)
          by (intro a; exact (inv_q_spec q a Hq)).
        eapply unit_mul_cancel_l; [exact Hq | apply (proj1 (Hinv_qn _ Hu_x)) | exact Hu2 | exact Hu_x |].
        change (Z.to_nat q) with q_n.
        rewrite (proj2 (Hinv_qn _ Hu_x)).
        unfold h2, k2.
        rewrite (mul_q_assoc q_n h (pow_q q_n g (S k')) _ Hq2).
        rewrite (mul_q_comm q_n (pow_q q_n g (S k')) (mul_q q_n (mul_q q_n (inv_q q h) (inv_q q (pow_q q_n g d))) (pow_q q_n g (d - S k')))).
        rewrite (mul_q_assoc q_n (mul_q q_n (inv_q q h) (inv_q q (pow_q q_n g d))) (pow_q q_n g (d - S k')) (pow_q q_n g (S k')) Hq2).
        rewrite <- (pow_q_add q_n g (d - S k') (S k') Hq2 Hg).
        replace (d - S k' + S k')%nat with d by lia.
        rewrite (mul_q_assoc q_n (inv_q q h) (inv_q q (pow_q q_n g d)) (pow_q q_n g d) Hq2).
        rewrite (mul_q_comm q_n (inv_q q (pow_q q_n g d)) (pow_q q_n g d)).
        rewrite (proj2 (Hinv_qn (pow_q q_n g d) (pow_q_in_U_q q_n g d Hq2 Hg))).
        rewrite (mul_q_1_r q_n (inv_q q h) Hq2 (proj1 (Hinv_qn h (HsubH h Hh)))).
        rewrite (proj2 (Hinv_qn h (HsubH h Hh))). reflexivity. }
      rewrite Heq_inv. apply Hin_rep; [exact Hh2 | unfold k2; lia]. }
  assert (Hfind : forall h k, In h H -> (k < d)%nat ->
    find_coset_k q_n q H g d (mul_q q_n h (pow_q q_n g k)) = k /\
    mul_q q_n (mul_q q_n h (pow_q q_n g k)) (inv_q q (pow_q q_n g k)) = h).
  { intros h k Hh Hk.
    assert (Hinv_qn : forall a, In a (U_q q_n) -> In (inv_q q a) (U_q q_n) /\ mul_q q_n a (inv_q q a) = 1%nat)
      by (intro a; exact (inv_q_spec q a Hq)).
    assert (Heq_h : mul_q q_n (mul_q q_n h (pow_q q_n g k)) (inv_q q (pow_q q_n g k)) = h).
    { rewrite (mul_q_assoc q_n _ _ _ Hq2).
      rewrite (proj2 (Hinv_qn (pow_q q_n g k) (pow_q_in_U_q q_n g k Hq2 Hg))).
      apply mul_q_1_r; [exact Hq2 | apply HsubH; exact Hh]. }
    split; [| exact Heq_h].
    unfold find_coset_k.
    destruct (find (fun k0 => mem_nat (mul_q q_n (mul_q q_n h (pow_q q_n g k)) (inv_q q (pow_q q_n g k0))) H) (seq 0 d))
      as [k0 |] eqn:Efind.
    - pose proof (find_some _ _ Efind) as [Hin_k0 Hmem_k0].
      apply in_seq in Hin_k0; apply mem_nat_iff in Hmem_k0.
      assert (Hdiff_in : In (mul_q q_n (pow_q q_n g k) (inv_q q (pow_q q_n g k0))) H).
      { assert (Hrw : mul_q q_n (pow_q q_n g k) (inv_q q (pow_q q_n g k0)) =
                      mul_q q_n (inv_q q h) (mul_q q_n (mul_q q_n h (pow_q q_n g k)) (inv_q q (pow_q q_n g k0)))).
        { rewrite <- (mul_q_assoc q_n (inv_q q h) (mul_q q_n h (pow_q q_n g k)) _ Hq2).
          rewrite <- (mul_q_assoc q_n (inv_q q h) h (pow_q q_n g k) Hq2).
          rewrite (mul_q_comm q_n (inv_q q h) h), (proj2 (Hinv_qn h (HsubH h Hh))).
          rewrite (mul_q_1_l q_n (pow_q q_n g k) Hq2 (pow_q_in_U_q q_n g k Hq2 Hg)). reflexivity. }
        rewrite Hrw; apply HmulH; [apply HinvH; exact Hh | exact Hmem_k0]. }
      symmetry. eapply coset_pow_diff_in_H;
        [exact Hq | exact HH | exact Hg | exact Hk | lia | exact Hmin | exact Hdiff_in].
    - exfalso.
      assert (Habs : mem_nat (mul_q q_n (mul_q q_n h (pow_q q_n g k)) (inv_q q (pow_q q_n g k))) H = true)
        by (rewrite Heq_h; apply mem_nat_iff; exact Hh).
      pose proof (find_none _ _ Efind k ltac:(apply in_seq; lia)) as Hfalse.
      rewrite Hfalse in Habs; discriminate. }
  repeat split; try assumption; [exact (Hincl 1%nat H1H) | exact (proj1 (Hfind _ _ H0 H1)) | exact (proj2 (Hfind _ _ H0 H1))].
Qed.
