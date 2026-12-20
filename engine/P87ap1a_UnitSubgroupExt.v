(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap1a_UnitSubgroupExt.v — Unit Group U_q = (Z/qZ)^* and Coset Subgroup
    Extension (P87 composed analysis series, strictly below P108/P117).

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra FinFun.
From SBP Require Import N05_ContinuousLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N17_SiegelPigeonholeLine
                        N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87an1_ComplexPrimitiveCylCore P87ao1a_FiniteComplexSums
                        P87ao2a_TwistedThetaCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. FINITE SUM PERMUTATION HELPERS                                         *)
(** ========================================================================= *)

Fixpoint remove_nat_first (a : nat) (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: xs => if Nat.eqb x a then xs else x :: remove_nat_first a xs
  end.

Lemma in_remove_nat_first_iff : forall a x l,
  NoDup l -> In a l ->
  (In x (remove_nat_first a l) <-> In x l /\ x <> a).
Proof.
  intros a x l Hnd Ha. induction l as [| y ys IH]; [inversion Ha |].
  inversion Hnd as [| ? ? Hnot Hndys]; subst.
  simpl. destruct (Nat.eqb_spec y a) as [<- | Hne].
  - split; [intros Hinx; split; [right; exact Hinx | intros ->; contradiction]
           | intros [[-> | Hinx] Hneq]; [contradiction | exact Hinx]].
  - destruct Ha as [<- | Hina]; [contradiction |].
    destruct (IH Hndys Hina) as [H1 H2].
    split.
    + intros [-> | Hinx]; [split; [left; reflexivity | exact Hne] |].
      destruct (H1 Hinx) as [Hin Hneq]; split; [right; exact Hin | exact Hneq].
    + intros [[-> | Hinx] Hneq]; [left; reflexivity | right; apply H2; split; assumption].
Qed.

Lemma NoDup_remove_nat_first : forall a l,
  NoDup l -> NoDup (remove_nat_first a l).
Proof.
  intros a l Hnd. induction l as [| y ys IH]; [constructor |].
  inversion Hnd as [| ? ? Hnot Hndys]; subst.
  simpl. destruct (Nat.eqb_spec y a) as [<- | Hne]; [exact Hndys |].
  constructor; [| exact (IH Hndys)].
  intros Hin. apply Hnot.
  clear IH Hnot Hnd Hndys. induction ys as [| z zs IHz]; [inversion Hin |].
  simpl in Hin. destruct (Nat.eqb_spec z a) as [-> | Hne'].
  - right; exact Hin.
  - destruct Hin as [-> | Hin']; [left; reflexivity | right; apply IHz; exact Hin'].
Qed.

Lemma c_sum_l_remove_nat_first : forall (f : nat -> C) a l,
  In a l ->
  c_sum_l (map f l) = c_add (f a) (c_sum_l (map f (remove_nat_first a l))).
Proof.
  intros f a l Hin. induction l as [| y ys IH]; [inversion Hin |].
  simpl. destruct (Nat.eqb_spec y a) as [-> | Hne]; [reflexivity |].
  destruct Hin as [-> | Hin']; [contradiction |].
  rewrite (IH Hin'). simpl.
  destruct (f y), (f a), (c_sum_l (map f (remove_nat_first a ys)));
    unfold c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_sum_l_perm_nat : forall (f : nat -> C) l1 l2,
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 <-> In x l2) ->
  c_sum_l (map f l1) = c_sum_l (map f l2).
Proof.
  intros f l1. induction l1 as [| x xs IH]; intros l2 Hnd1 Hnd2 Hiff.
  - destruct l2 as [| y ys]; [reflexivity |].
    exfalso. pose proof (proj2 (Hiff y) (or_introl eq_refl)) as Hin; inversion Hin.
  - inversion Hnd1 as [| ? ? Hnot Hndxs]; subst.
    assert (Hx2 : In x l2) by (apply Hiff; left; reflexivity).
    rewrite (c_sum_l_remove_nat_first f x l2 Hx2).
    simpl. f_equal. apply IH; [exact Hndxs | apply NoDup_remove_nat_first; exact Hnd2 |].
    intros y. rewrite (in_remove_nat_first_iff x y l2 Hnd2 Hx2). split.
    + intros Hin. split; [apply Hiff; right; exact Hin | intros ->; contradiction].
    + intros [Hin Hneq]. destruct (proj2 (Hiff y) Hin) as [-> | Hy]; [contradiction | exact Hy].
Qed.

Lemma Rsum_l_perm_nat : forall (f : nat -> R) l1 l2,
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 <-> In x l2) ->
  Rsum_l (map f l1) = Rsum_l (map f l2).
Proof.
  intros f l1 l2 Hnd1 Hnd2 Hiff.
  pose proof (c_sum_l_perm_nat (fun n => (f n, 0)) l1 l2 Hnd1 Hnd2 Hiff) as Heq.
  apply (f_equal fst) in Heq.
  assert (Hfst : forall l, fst (c_sum_l (map (fun n => (f n, 0)) l)) = Rsum_l (map f l)).
  { clear. induction l as [| x xs IH]; [reflexivity | simpl; rewrite IH; reflexivity]. }
  rewrite !Hfst in Heq; exact Heq.
Qed.

Lemma length_perm_nat : forall l1 l2 : list nat,
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 <-> In x l2) ->
  length l1 = length l2.
Proof.
  intros l1 l2 Hnd1 Hnd2 Hiff.
  pose proof (Rsum_l_perm_nat (fun _ => 1) l1 l2 Hnd1 Hnd2 Hiff) as Heq.
  assert (Hlen : forall l : list nat, Rsum_l (map (fun _ => 1) l) = INR (length l)).
  { clear. induction l as [| x xs IH]; [reflexivity |].
    cbn [map Rsum_l length]. rewrite S_INR, IH; ring. }
  rewrite !Hlen in Heq. apply INR_eq; exact Heq.
Qed.

Lemma NoDup_filter_nat : forall (p : nat -> bool) (l : list nat),
  NoDup l -> NoDup (filter p l).
Proof.
  intros p l Hnd. induction l as [| x xs IH]; [constructor |].
  inversion Hnd as [| ? ? Hnot Hndxs]; subst.
  simpl. destruct (p x); [| apply IH; exact Hndxs].
  constructor; [| apply IH; exact Hndxs].
  intros Hin. apply filter_In in Hin. exact (Hnot (proj1 Hin)).
Qed.

(** ========================================================================= *)
(** 2. MULTIPLICATIVE UNIT GROUP U_q = (Z/qZ)^*                               *)
(** ========================================================================= *)

Lemma bezout_implies_gcd_1 : forall a b u v : Z,
  (u * a + v * b = 1)%Z -> Z.gcd a b = 1%Z.
Proof.
  intros a b u v Hlin.
  apply Z.divide_antisym_nonneg; [apply Z.gcd_nonneg | lia | | apply Z.divide_1_l].
  rewrite <- Hlin. apply Z.divide_add_r;
    [apply Z.divide_mul_r, Z.gcd_divide_l | apply Z.divide_mul_r, Z.gcd_divide_r].
Qed.

Definition U_q (q_n : nat) : list nat :=
  filter (fun a => Z.eqb (kuttaka_gcd_z (Z.of_nat a) (Z.of_nat q_n)) 1%Z) (seq 1 q_n).

Definition mul_q (q_n a b : nat) : nat := (a * b) mod q_n.

Fixpoint pow_q (q_n a k : nat) : nat :=
  match k with
  | O => 1%nat
  | S k' => mul_q q_n a (pow_q q_n a k')
  end.

Definition inv_q (q : Z) (a : nat) : nat :=
  Z.to_nat (kuttaka_mod_inv q (Z.of_nat a) mod q).

Lemma U_q_NoDup : forall q_n, NoDup (U_q q_n).
Proof.
  intro q_n. unfold U_q. apply NoDup_filter_nat, seq_NoDup.
Qed.

Lemma gcd_Z_of_nat : forall a q_n : nat,
  Z.gcd (Z.of_nat a) (Z.of_nat q_n) = Z.of_nat (Nat.gcd a q_n).
Proof.
  intros a q_n.
  apply Z.divide_antisym_nonneg; [apply Z.gcd_nonneg | lia | |].
  - assert (Hg0 : (0 <= Z.gcd (Z.of_nat a) (Z.of_nat q_n))%Z) by apply Z.gcd_nonneg.
    destruct (Z.gcd_divide_l (Z.of_nat a) (Z.of_nat q_n)) as [ka Hka].
    destruct (Z.gcd_divide_r (Z.of_nat a) (Z.of_nat q_n)) as [kq Hkq].
    set (g := Z.to_nat (Z.gcd (Z.of_nat a) (Z.of_nat q_n))).
    assert (Hg_eq : Z.of_nat g = Z.gcd (Z.of_nat a) (Z.of_nat q_n)) by (unfold g; lia).
    assert (Hda : Nat.divide g a).
    { exists (Z.to_nat (Z.abs ka)).
      destruct (Z.le_gt_cases 0%Z ka); apply Nat2Z.inj; rewrite Nat2Z.inj_mul, Z2Nat.id by lia; nia. }
    assert (Hd_q : Nat.divide g q_n).
    { exists (Z.to_nat (Z.abs kq)).
      destruct (Z.le_gt_cases 0%Z kq); apply Nat2Z.inj; rewrite Nat2Z.inj_mul, Z2Nat.id by lia; nia. }
    destruct (Nat.gcd_greatest a q_n g Hda Hd_q) as [m Hm].
    exists (Z.of_nat m). rewrite Hm, Nat2Z.inj_mul, Hg_eq. reflexivity.
  - apply Z.gcd_greatest.
    + destruct (Nat.gcd_divide_l a q_n) as [ka Hka]. exists (Z.of_nat ka). rewrite <- Nat2Z.inj_mul, <- Hka; reflexivity.
    + destruct (Nat.gcd_divide_r a q_n) as [kq Hkq]. exists (Z.of_nat kq). rewrite <- Nat2Z.inj_mul, <- Hkq; reflexivity.
Qed.

Lemma U_q_eq_totient_filter : forall q_n,
  U_q q_n = filter (fun a => Nat.eqb (Nat.gcd a q_n) 1) (seq 1 q_n).
Proof.
  intro q_n. unfold U_q. apply filter_ext; intros a.
  rewrite kuttaka_gcd_z_eq, gcd_Z_of_nat.
  destruct (Nat.eqb_spec (Nat.gcd a q_n) 1%nat) as [-> | Hne].
  - reflexivity.
  - apply Z.eqb_neq. lia.
Qed.

Lemma U_q_iff : forall q_n a,
  (2 <= q_n)%nat ->
  (In a (U_q q_n) <-> (1 <= a < q_n)%nat /\ Nat.gcd a q_n = 1%nat).
Proof.
  intros q_n a Hq. rewrite U_q_eq_totient_filter, filter_In, in_seq, Nat.eqb_eq.
  split.
  - intros [Hseq Hgcd]. split; [| exact Hgcd].
    destruct (Nat.eq_dec a q_n) as [-> | Hne]; [| lia].
    rewrite Nat.gcd_diag in Hgcd. lia.
  - intros [Hrng Hgcd]. split; [lia | exact Hgcd].
Qed.

Lemma U_q_one : forall q_n, (2 <= q_n)%nat -> In 1%nat (U_q q_n).
Proof.
  intros q_n Hq. apply U_q_iff; [exact Hq |]. split; [lia |].
  apply Nat2Z.inj. rewrite <- gcd_Z_of_nat. apply Z.gcd_1_l.
Qed.

Lemma res_unit_mul_nat : forall q_n a b,
  (2 <= q_n)%nat ->
  Nat.gcd a q_n = 1%nat -> Nat.gcd b q_n = 1%nat ->
  Nat.gcd (mul_q q_n a b) q_n = 1%nat.
Proof.
  intros q_n a b Hq Ha Hb.
  assert (Hka : kuttaka_gcd_z (Z.of_nat a) (Z.of_nat q_n) = 1%Z)
    by (rewrite kuttaka_gcd_z_eq, gcd_Z_of_nat; lia).
  assert (Hkb : kuttaka_gcd_z (Z.of_nat b) (Z.of_nat q_n) = 1%Z)
    by (rewrite kuttaka_gcd_z_eq, gcd_Z_of_nat; lia).
  destruct (kuttaka_bezout_coprime_z _ _ Hka) as [ua [va Hua]].
  destruct (kuttaka_bezout_coprime_z _ _ Hkb) as [ub [vb Hub]].
  pose proof (Z.div_mod (Z.of_nat a * Z.of_nat b) (Z.of_nat q_n) ltac:(lia)) as Hdm.
  assert (Hbez : ((ua * ub) * ((Z.of_nat a * Z.of_nat b) mod Z.of_nat q_n) +
                  (va * ub * Z.of_nat b + vb + ua * ub * ((Z.of_nat a * Z.of_nat b) / Z.of_nat q_n)) * Z.of_nat q_n = 1)%Z).
  { replace ((Z.of_nat a * Z.of_nat b) mod Z.of_nat q_n)%Z
      with (Z.of_nat a * Z.of_nat b - Z.of_nat q_n * ((Z.of_nat a * Z.of_nat b) / Z.of_nat q_n))%Z by lia.
    transitivity ((ua * Z.of_nat a + va * Z.of_nat q_n) * (ub * Z.of_nat b) + vb * Z.of_nat q_n)%Z;
      [ring | rewrite Hua; ring_simplify; exact Hub]. }
  assert (Hzu : Z.gcd (Z.of_nat (mul_q q_n a b)) (Z.of_nat q_n) = 1%Z).
  { unfold mul_q. rewrite Nat2Z.inj_mod, Nat2Z.inj_mul.
    eapply bezout_implies_gcd_1; exact Hbez. }
  rewrite gcd_Z_of_nat in Hzu; lia.
Qed.

Lemma mul_q_in_U_q : forall q_n a b,
  (2 <= q_n)%nat ->
  In a (U_q q_n) -> In b (U_q q_n) -> In (mul_q q_n a b) (U_q q_n).
Proof.
  intros q_n a b Hq Ha Hb.
  apply U_q_iff in Ha; [| exact Hq]. apply U_q_iff in Hb; [| exact Hq].
  apply U_q_iff; [exact Hq |].
  assert (Hg : Nat.gcd (mul_q q_n a b) q_n = 1%nat) by (apply res_unit_mul_nat; intuition).
  split; [| exact Hg].
  unfold mul_q in *. pose proof (Nat.mod_upper_bound (a * b) q_n ltac:(lia)).
  destruct (Nat.eq_dec ((a * b) mod q_n) 0) as [H0 | Hnz]; [| lia].
  rewrite H0, Nat.gcd_0_l in Hg. lia.
Qed.

Lemma mul_q_1_l : forall q_n a,
  (2 <= q_n)%nat -> In a (U_q q_n) -> mul_q q_n 1%nat a = a.
Proof.
  intros q_n a Hq Ha. apply U_q_iff in Ha; [| exact Hq].
  unfold mul_q. rewrite Nat.mul_1_l. apply Nat.mod_small. lia.
Qed.

Lemma mul_q_1_r : forall q_n a,
  (2 <= q_n)%nat -> In a (U_q q_n) -> mul_q q_n a 1%nat = a.
Proof.
  intros q_n a Hq Ha. apply U_q_iff in Ha; [| exact Hq].
  unfold mul_q. rewrite Nat.mul_1_r. apply Nat.mod_small. lia.
Qed.

Lemma mul_q_comm : forall q_n a b, mul_q q_n a b = mul_q q_n b a.
Proof.
  intros q_n a b. unfold mul_q. rewrite Nat.mul_comm. reflexivity.
Qed.

Lemma mul_q_assoc : forall q_n a b c,
  (2 <= q_n)%nat -> mul_q q_n (mul_q q_n a b) c = mul_q q_n a (mul_q q_n b c).
Proof.
  intros q_n a b c Hq. unfold mul_q.
  rewrite Nat.Div0.mul_mod_idemp_l, Nat.Div0.mul_mod_idemp_r by lia.
  rewrite Nat.mul_assoc. reflexivity.
Qed.

Lemma inv_q_spec : forall q a,
  (1 < q)%Z -> In a (U_q (Z.to_nat q)) ->
  In (inv_q q a) (U_q (Z.to_nat q)) /\ mul_q (Z.to_nat q) a (inv_q q a) = 1%nat.
Proof.
  intros q a Hq Ha.
  set (q_n := Z.to_nat q) in *.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  apply U_q_iff in Ha; [| exact Hq2].
  assert (Hcop : Z.gcd (Z.of_nat a) q = 1%Z).
  { replace q with (Z.of_nat q_n) by (unfold q_n; lia). rewrite gcd_Z_of_nat; lia. }
  pose proof (kuttaka_mod_inv_spec q (Z.of_nat a) ltac:(lia) Hcop) as Hinv.
  set (uZ := kuttaka_mod_inv q (Z.of_nat a) mod q).
  assert (Hu_bnd : (0 <= uZ < q)%Z) by (unfold uZ; apply Z.mod_pos_bound; lia).
  assert (HmulZ : (Z.of_nat a * uZ) mod q = 1%Z).
  { unfold uZ. rewrite Z.mul_mod_idemp_r, Hinv by lia. apply Z.mod_small; lia. }
  assert (Hu_unit : Z.gcd uZ q = 1%Z).
  { pose proof (Z.div_mod (Z.of_nat a * uZ) q ltac:(lia)) as Hdm.
    rewrite HmulZ in Hdm.
    apply (bezout_implies_gcd_1 uZ q (Z.of_nat a) (- (Z.of_nat a * uZ / q))%Z).
    lia. }
  assert (Hmul_nat : mul_q q_n a (inv_q q a) = 1%nat).
  { unfold mul_q, inv_q. apply Nat2Z.inj.
    rewrite Nat2Z.inj_mod, Nat2Z.inj_mul, Z2Nat.id by lia.
    replace (Z.of_nat q_n) with q by (unfold q_n; lia). exact HmulZ. }
  assert (Hu_gcd : Nat.gcd (inv_q q a) q_n = 1%nat).
  { apply Nat2Z.inj. rewrite <- gcd_Z_of_nat.
    unfold inv_q; rewrite Z2Nat.id by lia.
    replace (Z.of_nat q_n) with q by (unfold q_n; lia). exact Hu_unit. }
  split; [| exact Hmul_nat].
  apply U_q_iff; [exact Hq2 |]. split; [| exact Hu_gcd].
  destruct (Nat.eq_dec (inv_q q a) 0) as [H0 | Hnz].
  - rewrite H0 in Hmul_nat. unfold mul_q in Hmul_nat. rewrite Nat.mul_0_r, Nat.Div0.mod_0_l in Hmul_nat. discriminate.
  - assert (Hu_lt : (Z.to_nat uZ < q_n)%nat) by (unfold q_n; lia).
    unfold inv_q in Hnz |- *. change (Z.to_nat (kuttaka_mod_inv q (Z.of_nat a) mod q)) with (Z.to_nat uZ) in Hnz |- *. lia.
Qed.

Lemma pow_q_in_U_q : forall q_n a k,
  (2 <= q_n)%nat -> In a (U_q q_n) -> In (pow_q q_n a k) (U_q q_n).
Proof.
  intros q_n a k Hq Ha. induction k as [| k' IH]; simpl;
    [apply U_q_one; exact Hq | apply mul_q_in_U_q; assumption].
Qed.

Lemma pow_q_add : forall q_n a k1 k2,
  (2 <= q_n)%nat -> In a (U_q q_n) ->
  pow_q q_n a (k1 + k2) = mul_q q_n (pow_q q_n a k1) (pow_q q_n a k2).
Proof.
  intros q_n a k1 k2 Hq Ha. induction k1 as [| k1' IH]; simpl.
  - symmetry; apply mul_q_1_l; [exact Hq | apply pow_q_in_U_q; assumption].
  - rewrite IH, mul_q_assoc; [reflexivity | exact Hq].
Qed.

(** ========================================================================= *)
(** 3. SUBGROUP PREDICATE, SUBGROUP CHARACTERS, AND DUAL LISTS                *)
(** ========================================================================= *)

Definition is_subgroup (q : Z) (H : list nat) : Prop :=
  NoDup H /\
  (forall x, In x H -> In x (U_q (Z.to_nat q))) /\
  In 1%nat H /\
  (forall x y, In x H -> In y H -> In (mul_q (Z.to_nat q) x y) H) /\
  (forall x, In x H -> In (inv_q q x) H).

Definition is_sub_char (q_n : nat) (H : list nat) (f : nat -> R) : Prop :=
  (cos (f 1%nat) = 1 /\ sin (f 1%nat) = 0) /\
  (forall x y, In x H -> In y H ->
     cos (f (mul_q q_n x y)) = cos (f x + f y) /\
     sin (f (mul_q q_n x y)) = sin (f x + f y)).

Definition is_sub_dual (q_n : nat) (H : list nat) (D : list (nat -> R)) : Prop :=
  length D = length H /\
  (forall f, In f D -> is_sub_char q_n H f) /\
  (forall x, In x H ->
     c_sum_l (map (fun f => (cos (f x), sin (f x))) D) =
     if Nat.eqb x 1%nat then (INR (length H), 0) else c_zero).

Lemma subgroup_pow_in : forall q H g k,
  (1 < q)%Z -> is_subgroup q H -> In g H -> In (pow_q (Z.to_nat q) g k) H.
Proof.
  intros q H g k Hq [Hnd [Hsub [H1 [Hmul _]]]] Hg.
  induction k as [| k' IH]; simpl; [exact H1 | apply Hmul; assumption].
Qed.

Lemma unit_mul_cancel_l : forall q x y a,
  (1 < q)%Z ->
  In x (U_q (Z.to_nat q)) -> In y (U_q (Z.to_nat q)) -> In a (U_q (Z.to_nat q)) ->
  mul_q (Z.to_nat q) a x = mul_q (Z.to_nat q) a y -> x = y.
Proof.
  intros q x y a Hq Hx Hy Ha Heq.
  set (q_n := Z.to_nat q) in *.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  destruct (inv_q_spec q a Hq Ha) as [Hu Hinv]. fold q_n in Hu, Hinv.
  apply (f_equal (mul_q q_n (inv_q q a))) in Heq.
  rewrite <- !mul_q_assoc in Heq by exact Hq2.
  rewrite (mul_q_comm q_n (inv_q q a) a), Hinv in Heq.
  rewrite !mul_q_1_l in Heq; assumption.
Qed.

Lemma U_q_pow_return : forall q g,
  (1 < q)%Z -> In g (U_q (Z.to_nat q)) ->
  exists d : nat, (1 <= d)%nat /\ pow_q (Z.to_nat q) g d = 1%nat.
Proof.
  intros q g Hq Hg.
  set (q_n := Z.to_nat q) in *.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  set (ks := seq 1 (S (length (U_q q_n)))).
  set (vals := map (pow_q q_n g) ks).
  assert (Hnot_nd : ~ NoDup vals).
  { intros Hnd.
    assert (Hsub : incl vals (U_q q_n)).
    { intros v Hv. apply in_map_iff in Hv. destruct Hv as [k [<- _]].
      apply pow_q_in_U_q; assumption. }
    pose proof (NoDup_incl_length Hnd Hsub) as Hincl.
    unfold vals, ks in Hincl. rewrite length_map, length_seq in Hincl. lia. }
  assert (Hdup : forall (f : nat -> nat) l,
    NoDup l -> ~ NoDup (map f l) ->
    exists i j, In i l /\ In j l /\ i <> j /\ f i = f j).
  { clear. intros f l Hndl. induction l as [| a rest IH]; intros Hnot.
    - exfalso; apply Hnot; constructor.
    - inversion Hndl as [| ? ? Hnot_a Hndrest]; subst.
      simpl in Hnot.
      destruct (in_dec Nat.eq_dec (f a) (map f rest)) as [Hin | Hnin].
      + apply in_map_iff in Hin. destruct Hin as [b [Hb Hrest]].
        assert (Hne : a <> b) by (intros ->; contradiction).
        exists a, b; split; [left; reflexivity | split; [right; exact Hrest | split; [exact Hne | symmetry; exact Hb]]].
      + assert (Hnnd : ~ NoDup (map f rest)) by (intros Hnd; apply Hnot; constructor; assumption).
        destruct (IH Hndrest Hnnd) as [i [j [Hi [Hj [Hne Heq]]]]].
        exists i, j; split; [right; exact Hi | split; [right; exact Hj | split; assumption]]. }
  destruct (Hdup (pow_q q_n g) ks (seq_NoDup _ _) Hnot_nd) as [i [j [Hi [Hj [Hne Heq]]]]].
  assert (Hdiff : forall a b, (a < b)%nat -> pow_q q_n g a = pow_q q_n g b ->
    exists d : nat, (1 <= d)%nat /\ pow_q q_n g d = 1%nat).
  { clear -Hq Hq2 Hg. intros a b Hab Heq.
    exists (b - a)%nat. split; [lia |].
    replace b with (a + (b - a))%nat in Heq by lia.
    rewrite (pow_q_add q_n g a (b - a) Hq2 Hg) in Heq.
    rewrite <- (mul_q_1_r q_n (pow_q q_n g a) Hq2 (pow_q_in_U_q q_n g a Hq2 Hg)) in Heq at 1.
    symmetry. eapply unit_mul_cancel_l; [exact Hq | apply U_q_one; exact Hq2
      | apply pow_q_in_U_q; [exact Hq2 | exact Hg] | apply pow_q_in_U_q; [exact Hq2 | exact Hg] | exact Heq]. }
  destruct (Nat.lt_total i j) as [Hlt | [Heqi | Hgt]].
  - exact (Hdiff i j Hlt Heq).
  - contradiction.
  - exact (Hdiff j i Hgt (eq_sym Heq)).
Qed.

Definition mem_nat (x : nat) (l : list nat) : bool :=
  existsb (Nat.eqb x) l.

Lemma mem_nat_iff : forall x l, mem_nat x l = true <-> In x l.
Proof.
  intros x l. unfold mem_nat. rewrite existsb_exists. split.
  - intros [y [Hin Heq]]. apply Nat.eqb_eq in Heq; subst; exact Hin.
  - intros Hin. exists x; split; [exact Hin | apply Nat.eqb_refl].
Qed.

Lemma subgroup_min_order : forall q H g,
  (1 < q)%Z -> is_subgroup q H -> In g (U_q (Z.to_nat q)) -> ~ In g H ->
  exists d : nat,
    (2 <= d)%nat /\
    In (pow_q (Z.to_nat q) g d) H /\
    (forall k, (1 <= k < d)%nat -> ~ In (pow_q (Z.to_nat q) g k) H).
Proof.
  intros q H g Hq HH Hg Hnot.
  destruct (U_q_pow_return q g Hq Hg) as [d0 [Hd0 Hp0]].
  destruct HH as [Hnd [Hsub [H1 [Hmul HinvH]]]].
  assert (Hex : exists d, (1 <= d)%nat /\ In (pow_q (Z.to_nat q) g d) H)
    by (exists d0; split; [exact Hd0 | rewrite Hp0; exact H1]).
  assert (Hmin : forall N, (exists k, (1 <= k <= N)%nat /\ mem_nat (pow_q (Z.to_nat q) g k) H = true) ->
    exists d, (1 <= d <= N)%nat /\ In (pow_q (Z.to_nat q) g d) H /\
      (forall k, (1 <= k < d)%nat -> ~ In (pow_q (Z.to_nat q) g k) H)).
  { clear. induction N as [| n IH]; intros [k [Hk Hmem]]; [lia |].
    destruct (mem_nat (pow_q (Z.to_nat q) g 1) H) eqn:E1.
    - exists 1%nat. split; [lia |]. split; [apply mem_nat_iff; exact E1 | intros ? ?; lia].
    - destruct (le_lt_dec k n) as [Hle | Hgt].
      + destruct (IH ltac:(exists k; split; [lia | exact Hmem])) as [d [Hd [Hin Hlt]]].
        exists d; split; [lia | split; assumption].
      + destruct (existsb (fun j => mem_nat (pow_q (Z.to_nat q) g (S j)) H) (seq 0 n)) eqn:Eex.
        * apply existsb_exists in Eex. destruct Eex as [j [Hj Hmemj]].
          apply in_seq in Hj.
          destruct (IH ltac:(exists (S j); split; [lia | exact Hmemj])) as [d [Hd [Hin Hlt]]].
          exists d; split; [lia | split; assumption].
        * exists (S n). split; [lia |].
          split; [apply mem_nat_iff; replace (S n) with k by lia; exact Hmem |].
          intros m Hm Hinm.
          destruct m as [| m']; [lia |].
          assert (Hinseq : In m' (seq 0 n)) by (apply in_seq; lia).
          assert (Ht : existsb (fun j => mem_nat (pow_q (Z.to_nat q) g (S j)) H) (seq 0 n) = true).
          { apply existsb_exists. exists m'; split; [exact Hinseq | apply mem_nat_iff; exact Hinm]. }
          rewrite Eex in Ht; discriminate. }
  destruct (Hmin d0 ltac:(exists d0; split; [lia | apply mem_nat_iff; rewrite Hp0; exact H1]))
    as [d [Hd [Hind Hlt]]].
  exists d. split; [| split; [exact Hind | exact Hlt]].
  destruct (Nat.eq_dec d 1) as [-> | Hne]; [| lia].
  exfalso; apply Hnot. simpl in Hind.
  rewrite (mul_q_1_r (Z.to_nat q) g ltac:(lia) Hg) in Hind; exact Hind.
Qed.

(** ========================================================================= *)
(** 4. SUBGROUP EXTENSION H -> <H, g> AND DUAL EXTENSION D -> D'              *)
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
