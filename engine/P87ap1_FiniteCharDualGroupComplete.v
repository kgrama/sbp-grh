(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap1_FiniteCharDualGroupComplete.v — Dual Completeness & Character Lifting
    (P87 composed analysis series, strictly below P108/P117).

    Provides:
      - [sub_dual_complete] & [sub_dual_trivial_split]: inner-product completeness
      - [lift_char], [lift_char_is_phase_char]: lifting [U_q] characters to [Z -> R]
      - [finite_char_dual_group_exists]: full character list [chi0 :: nonprinc] mod [q]
        containing [phi], of exact length [euler_totient (Z.to_nat q)], with
        exact orthogonality on every [n : nat].

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N17_SiegelPigeonholeLine
                        N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P87d_EtaZeroMirror
                        P87an1_ComplexPrimitiveCylCore P87ao1a_FiniteComplexSums
                        P87ao2a_TwistedThetaCore
                        P87ap1a_UnitSubgroupExt
                        P87ap1_FiniteCharDualGroupCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 2. INNER-PRODUCT COMPLETENESS & PRINCIPAL CHARACTER SPLIT                 *)
(** ========================================================================= *)

Lemma c_sum_l_inner_swap : forall q_n H D psi,
  is_subgroup (Z.of_nat q_n) H ->
  is_sub_dual q_n H D ->
  is_sub_char q_n H psi ->
  c_sum_l (map (fun f =>
    c_sum_l (map (fun x => c_mul (cos (f x), sin (f x)) (cos (psi x), - sin (psi x))) H)) D) =
  (INR (length H), 0).
Proof.
  intros q_n H D psi [Hnd [_ [H1H _]]] [_ [_ Hortho]] [[Hpsi1_c Hpsi1_s] _].
  rewrite c_sum_l_swap.
  assert (Hinner :
    c_sum_l (map (fun x => c_sum_l (map (fun f =>
      c_mul (cos (f x), sin (f x)) (cos (psi x), - sin (psi x))) D)) H) =
    c_sum_l (map (fun x => if Nat.eqb x 1%nat then (INR (length H), 0) else c_zero) H)).
  { f_equal; apply map_ext_in; intros x Hx.
    replace (map (fun f => c_mul (cos (f x), sin (f x)) (cos (psi x), - sin (psi x))) D)
      with (map (c_mul (cos (psi x), - sin (psi x))) (map (fun f => (cos (f x), sin (f x))) D))
      by (rewrite map_map; apply map_ext; intros f; unfold c_mul; cbn [fst snd]; f_equal; ring).
    rewrite <- c_sum_l_scale_mul, (Hortho x Hx).
    destruct (Nat.eqb_spec x 1%nat) as [-> | Hne].
    - rewrite Hpsi1_c, Hpsi1_s; unfold c_mul; cbn [fst snd]; f_equal; ring.
    - unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring. }
  rewrite Hinner.
  set (H1 := 1%nat :: remove_nat_first 1%nat H).
  assert (Hnd1 : NoDup H1) by (constructor; [intros Hin; apply in_remove_nat_first_iff in Hin; [lia | exact Hnd | exact H1H] | apply NoDup_remove_nat_first; exact Hnd]).
  assert (Hiff : forall x, In x H <-> In x H1).
  { intros x; unfold H1; simpl. rewrite in_remove_nat_first_iff by assumption.
    destruct (Nat.eq_dec x 1%nat) as [-> | Hne]; [split; [intros; left; reflexivity | intros _; exact H1H] | split; [intros Hx; right; split; assumption | intros [Heq | [Hx _]]; [subst x; contradiction | exact Hx]]]. }
  rewrite (c_sum_l_perm_nat _ H H1 Hnd Hnd1 Hiff).
  unfold H1; cbn [map c_sum_l Nat.eqb].
  assert (Hz : forall l, (forall x, In x l -> x <> 1%nat) ->
    c_sum_l (map (fun x => if Nat.eqb x 1%nat then (INR (length H), 0) else c_zero) l) = c_zero).
  { clear. induction l as [| y ys IH]; intros Hne; [reflexivity |].
    simpl. rewrite (proj2 (Nat.eqb_neq y 1%nat) (Hne y (or_introl eq_refl))).
    rewrite IH by (intros x Hx; apply Hne; right; exact Hx).
    unfold c_zero, c_add; cbn [fst snd]; f_equal; ring. }
  rewrite Hz by (intros x Hx; apply in_remove_nat_first_iff in Hx; [exact (proj2 Hx) | exact Hnd | exact H1H]).
  unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
Qed.

Lemma sub_char_inner_nonzero_eq : forall q f psi,
  (1 < q)%Z ->
  let q_n := Z.to_nat q in
  is_sub_char q_n (U_q q_n) f ->
  is_sub_char q_n (U_q q_n) psi ->
  c_sum_l (map (fun x => c_mul (cos (f x), sin (f x)) (cos (psi x), - sin (psi x))) (U_q q_n)) <> c_zero ->
  forall x, In x (U_q q_n) -> cos (f x) = cos (psi x) /\ sin (f x) = sin (psi x).
Proof.
  intros q f psi Hq q_n [_ Hfmul] [_ Hpsimul] Hnz y Hy.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  set (w := c_mul (cos (f y), sin (f y)) (cos (psi y), - sin (psi y))).
  set (Su := c_sum_l (map (fun x => c_mul (cos (f x), sin (f x)) (cos (psi x), - sin (psi x))) (U_q q_n))).
  assert (Hperm : NoDup (map (fun x => mul_q q_n x y) (U_q q_n)) /\
                  (forall z, In z (map (fun x => mul_q q_n x y) (U_q q_n)) <-> In z (U_q q_n))).
  { split.
    - apply NoDup_map_on; [apply U_q_NoDup |].
      intros a b Ha Hb Heq.
      rewrite (mul_q_comm q_n a y), (mul_q_comm q_n b y) in Heq.
      exact (unit_mul_cancel_l q a b y Hq Ha Hb Hy Heq).
    - intros z; split.
      + intros Hin. apply in_map_iff in Hin; destruct Hin as [a [<- Ha]].
        apply mul_q_in_U_q; assumption.
      + intros Hz. destruct (inv_q_spec q y Hq Hy) as [Huy Hinv]. fold q_n in Huy, Hinv.
        apply in_map_iff. exists (mul_q q_n z (inv_q q y)).
        split; [rewrite (mul_q_assoc q_n _ _ _ Hq2), (mul_q_comm q_n (inv_q q y) y), Hinv; apply mul_q_1_r; assumption
               | apply mul_q_in_U_q; assumption]. }
  assert (Hfix : c_mul w Su = Su).
  { unfold Su at 1. rewrite c_sum_l_scale_mul, map_map.
    transitivity (c_sum_l (map (fun x =>
      c_mul (cos (f (mul_q q_n x y)), sin (f (mul_q q_n x y)))
            (cos (psi (mul_q q_n x y)), - sin (psi (mul_q q_n x y)))) (U_q q_n))).
    - f_equal; apply map_ext_in; intros x Hx.
      destruct (Hfmul x y Hx Hy) as [Hfc Hfs], (Hpsimul x y Hx Hy) as [Hpc Hps].
      rewrite Hfc, Hfs, Hpc, Hps, !cos_plus, !sin_plus.
      unfold w, c_mul; cbn [fst snd]; f_equal; ring.
    - rewrite <- map_map with (f := fun x => mul_q q_n x y)
        (g := fun z => c_mul (cos (f z), sin (f z)) (cos (psi z), - sin (psi z))).
      apply c_sum_l_perm_nat; [exact (proj1 Hperm) | apply U_q_NoDup | exact (proj2 Hperm)]. }
  assert (Hmul0 : c_mul (c_sub w c_one) Su = c_zero).
  { replace (c_mul (c_sub w c_one) Su) with (c_sub (c_mul w Su) Su)
      by (destruct w, Su; unfold c_mul, c_sub, c_one; cbn [fst snd]; f_equal; ring).
    rewrite Hfix; destruct Su; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring. }
  apply (proj1 (c_mul_zero_iff _ _)) in Hmul0.
  destruct Hmul0 as [Hw1 | HS0]; [| contradiction].
  assert (Hweq : w = c_one).
  { destruct w as [wx wy]; unfold c_sub, c_one, c_zero in Hw1; injection Hw1 as Hr Hi; unfold c_one; f_equal; lra. }
  unfold w, c_mul, c_one in Hweq; injection Hweq as Hre Him.
  pose proof (sin2_cos2 (psi y)) as Hsc; unfold Rsqr in Hsc.
  split;
    [replace (cos (f y)) with (cos (f y) * (sin (psi y) * sin (psi y) + cos (psi y) * cos (psi y))) by (rewrite Hsc; ring);
     replace (cos (f y) * (sin (psi y) * sin (psi y) + cos (psi y) * cos (psi y)))
       with (cos (psi y) * (cos (f y) * cos (psi y) - sin (f y) * - sin (psi y)) -
             sin (psi y) * (cos (f y) * - sin (psi y) + sin (f y) * cos (psi y))) by ring;
     rewrite Hre, Him; ring
    | replace (sin (f y)) with (sin (f y) * (sin (psi y) * sin (psi y) + cos (psi y) * cos (psi y))) by (rewrite Hsc; ring);
      replace (sin (f y) * (sin (psi y) * sin (psi y) + cos (psi y) * cos (psi y)))
        with (sin (psi y) * (cos (f y) * cos (psi y) - sin (f y) * - sin (psi y)) +
              cos (psi y) * (cos (f y) * - sin (psi y) + sin (f y) * cos (psi y))) by ring;
      rewrite Hre, Him; ring].
Qed.

Lemma c_zero_dec_l : forall z : C, {z = c_zero} + {z <> c_zero}.
Proof.
  intros [x y]. destruct (Req_EM_T x 0) as [-> | Hx].
  - destruct (Req_EM_T y 0) as [-> | Hy]; [left; reflexivity | right; intro H; injection H; contradiction].
  - right; intro H; injection H; contradiction.
Qed.

Lemma sub_dual_complete : forall q D psi,
  (1 < q)%Z ->
  is_sub_dual (Z.to_nat q) (U_q (Z.to_nat q)) D ->
  is_sub_char (Z.to_nat q) (U_q (Z.to_nat q)) psi ->
  exists f, In f D /\
    forall x, In x (U_q (Z.to_nat q)) -> cos (f x) = cos (psi x) /\ sin (f x) = sin (psi x).
Proof.
  intros q D psi Hq HD Hpsi.
  set (q_n := Z.to_nat q) in *.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  assert (HH : is_subgroup q (U_q q_n)).
  { repeat split.
    - apply U_q_NoDup.
    - intros x Hx; exact Hx.
    - apply U_q_one; exact Hq2.
    - intros x y Hx Hy; apply mul_q_in_U_q; assumption.
    - intros x Hx; exact (proj1 (inv_q_spec q x Hq Hx)). }
  assert (HHZ : is_subgroup (Z.of_nat q_n) (U_q q_n)).
  { replace (Z.of_nat q_n) with q by (unfold q_n; lia); exact HH. }
  pose proof (c_sum_l_inner_swap q_n (U_q q_n) D psi HHZ HD Hpsi) as Hsum.
  assert (Hnz_len : (INR (length (U_q q_n)), 0) <> c_zero).
  { intros Heq. unfold c_zero in Heq; injection Heq as Hr.
    pose proof (U_q_one q_n Hq2) as H1u.
    destruct (U_q q_n); [inversion H1u | simpl length in Hr; rewrite S_INR in Hr; pose proof (pos_INR (length l)); lra]. }
  rewrite <- Hsum in Hnz_len.
  assert (Hex : exists f, In f D /\
    c_sum_l (map (fun x => c_mul (cos (f x), sin (f x)) (cos (psi x), - sin (psi x))) (U_q q_n)) <> c_zero).
  { clear -Hnz_len. induction D as [| f fs IH]; [exfalso; apply Hnz_len; reflexivity |].
    simpl in Hnz_len.
    set (S0 := c_sum_l (map (fun x => c_mul (cos (f x), sin (f x)) (cos (psi x), - sin (psi x))) (U_q q_n))) in *.
    destruct (c_zero_dec_l S0) as [H0 | Hnz].
    - rewrite H0 in Hnz_len.
      destruct (IH ltac:(intro Heq; apply Hnz_len; rewrite Heq; unfold c_add, c_zero; cbn [fst snd]; f_equal; ring)) as [g [Hg Hgnz]].
      exists g; split; [right; exact Hg | exact Hgnz].
    - exists f; split; [left; reflexivity | exact Hnz]. }
  destruct Hex as [f [HfD Hfnz]].
  exists f; split; [exact HfD |].
  exact (sub_char_inner_nonzero_eq q f psi Hq (proj1 (proj2 HD) f HfD) Hpsi Hfnz).
Qed.

Lemma c_sum_l_c_one : forall {A : Type} (l : list A),
  c_sum_l (map (fun _ => c_one) l) = (INR (length l), 0).
Proof.
  induction l as [| a l IH]; [reflexivity |].
  cbn [map c_sum_l length]. rewrite S_INR, IH; unfold c_add, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Definition is_trivial_on (l : list nat) (f : nat -> R) : Prop :=
  forall x, In x l -> cos (f x) = 1 /\ sin (f x) = 0.

Lemma list_exists_not_trivial : forall (l : list nat) (f : nat -> R),
  ~ is_trivial_on l f ->
  exists x, In x l /\ (cos (f x) <> 1 \/ sin (f x) <> 0).
Proof.
  intros l f. induction l as [| y ys IH]; intros Hnot.
  - exfalso; apply Hnot; intros x Hx; inversion Hx.
  - destruct (Req_dec (cos (f y)) 1) as [Hc1 | Hcne];
      [destruct (Req_dec (sin (f y)) 0) as [Hs0 | Hsne] |].
    + destruct (IH ltac:(intro Htr; apply Hnot; intros x [<- | Hx]; [split; assumption | exact (Htr x Hx)]))
        as [z [Hz Hne]].
      exists z; split; [right; exact Hz | exact Hne].
    + exists y; split; [left; reflexivity | right; exact Hsne].
    + exists y; split; [left; reflexivity | left; exact Hcne].
Qed.

Lemma c_sum_l_inner_0_val : forall q f,
  (1 < q)%Z ->
  let q_n := Z.to_nat q in
  is_sub_char q_n (U_q q_n) f ->
  (c_sum_l (map (fun x => (cos (f x), sin (f x))) (U_q q_n)) = (INR (length (U_q q_n)), 0) /\
   is_trivial_on (U_q q_n) f) \/
  (c_sum_l (map (fun x => (cos (f x), sin (f x))) (U_q q_n)) = c_zero /\
   exists x, In x (U_q q_n) /\ (cos (f x) <> 1 \/ sin (f x) <> 0)).
Proof.
  intros q f Hq q_n Hf.
  assert (Hpsi0 : is_sub_char q_n (U_q q_n) (fun _ => 0))
    by (split; [rewrite cos_0, sin_0; split; reflexivity | intros; rewrite Rplus_0_l, cos_0, sin_0; split; reflexivity]).
  assert (Hrw : map (fun x => c_mul (cos (f x), sin (f x)) (cos 0, - sin 0)) (U_q q_n) =
                map (fun x => (cos (f x), sin (f x))) (U_q q_n)).
  { apply map_ext; intros x; rewrite cos_0, sin_0; unfold c_mul; cbn [fst snd]; f_equal; ring. }
  destruct (c_zero_dec_l (c_sum_l (map (fun x => (cos (f x), sin (f x))) (U_q q_n)))) as [Hz | Hnz].
  - right; split; [exact Hz |].
    apply list_exists_not_trivial. intros Htr.
    assert (Hones : c_sum_l (map (fun x => (cos (f x), sin (f x))) (U_q q_n)) =
                    c_sum_l (map (fun _ => c_one) (U_q q_n))).
    { f_equal; apply map_ext_in; intros x Hx; destruct (Htr x Hx) as [Hc Hs]; rewrite Hc, Hs; reflexivity. }
    assert (Hlen : c_sum_l (map (fun _ : nat => c_one) (U_q q_n)) = (INR (length (U_q q_n)), 0))
      by apply c_sum_l_c_one.
    rewrite Hones, Hlen in Hz. unfold c_zero in Hz; injection Hz as Hr.
    pose proof (U_q_one q_n ltac:(unfold q_n; lia)) as H1u.
    destruct (U_q q_n); [inversion H1u | simpl length in Hr; rewrite S_INR in Hr; pose proof (pos_INR (length l)); lra].
  - left.
    rewrite <- Hrw in Hnz.
    pose proof (sub_char_inner_nonzero_eq q f (fun _ => 0) Hq Hf Hpsi0 Hnz) as Heq0.
    assert (Htr : is_trivial_on (U_q q_n) f).
    { intros x Hx; destruct (Heq0 x Hx) as [Hc Hs]; rewrite cos_0 in Hc; rewrite sin_0 in Hs; split; assumption. }
    split; [| exact Htr].
    transitivity (c_sum_l (map (fun _ : nat => c_one) (U_q q_n))).
    + f_equal; apply map_ext_in; intros x Hx; destruct (Htr x Hx) as [Hc Hs]; rewrite Hc, Hs; reflexivity.
    + apply c_sum_l_c_one.
Qed.

Lemma sub_dual_trivial_split : forall q D,
  (1 < q)%Z ->
  let q_n := Z.to_nat q in
  is_sub_dual q_n (U_q q_n) D ->
  exists (f0 : nat -> R) (rest : list (nat -> R)),
    (forall f, In f (f0 :: rest) <-> In f D) /\
    length (f0 :: rest) = length D /\
    (forall n, c_sum_l (map (fun f => (cos (f n), sin (f n))) (f0 :: rest)) =
               c_sum_l (map (fun f => (cos (f n), sin (f n))) D)) /\
    is_trivial_on (U_q q_n) f0 /\
    (forall f, In f rest ->
       is_sub_char q_n (U_q q_n) f /\
       exists x, In x (U_q q_n) /\ (cos (f x) <> 1 \/ sin (f x) <> 0)).
Proof.
  intros q D Hq q_n HD.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  assert (Hpsi0 : is_sub_char q_n (U_q q_n) (fun _ => 0))
    by (split; [rewrite cos_0, sin_0; split; reflexivity | intros; rewrite Rplus_0_l, cos_0, sin_0; split; reflexivity]).
  destruct (sub_dual_complete q D (fun _ => 0) Hq HD Hpsi0) as [f0 [Hf0D Hf0_eq]].
  assert (Htr0 : is_trivial_on (U_q q_n) f0).
  { intros x Hx; destruct (Hf0_eq x Hx) as [Hc Hs]; rewrite cos_0 in Hc; rewrite sin_0 in Hs; split; assumption. }
  assert (Hsplit : forall (l : list (nat -> R)) (g0 : nat -> R),
    In g0 l ->
    exists rest : list (nat -> R),
      (forall f, In f (g0 :: rest) <-> In f l) /\
      length (g0 :: rest) = length l /\
      (forall F : (nat -> R) -> C,
         c_sum_l (map F (g0 :: rest)) = c_sum_l (map F l))).
  { clear. intros l g0 Hin.
    assert (Hex_idx : exists k, (k < length l)%nat /\ nth k l g0 = g0).
    { induction l as [| h tl IH]; [inversion Hin |].
      destruct Hin as [-> | Hin'].
      - exists 0%nat; split; [simpl; lia | reflexivity].
      - destruct (IH Hin') as [k [Hk Hnth]]; exists (S k); split; [simpl; lia | exact Hnth]. }
    destruct Hex_idx as [k [Hk Hnth]].
    assert (Hrem : forall idx (xs : list (nat -> R)), (idx < length xs)%nat ->
      exists rest,
        (forall f, In f (nth idx xs g0 :: rest) <-> In f xs) /\
        length (nth idx xs g0 :: rest) = length xs /\
        (forall F : (nat -> R) -> C, c_sum_l (map F (nth idx xs g0 :: rest)) = c_sum_l (map F xs))).
    { clear. intros idx. induction idx as [| idx' IH]; intros [| h tl] Hlt; simpl in Hlt; try lia.
      - exists tl; repeat split; simpl; intros; reflexivity || tauto.
      - destruct (IH tl ltac:(lia)) as [rest [Hiff [Hlen Hsum]]].
        exists (h :: rest). repeat split.
        + simpl; intros [H1 | [H2 | Hr]]; [subst; right; apply (proj1 (Hiff _)); left; reflexivity | subst; left; reflexivity | right; apply (proj1 (Hiff _)); right; exact Hr].
        + simpl; intros [H1 | Htl]; [subst; right; left; reflexivity |].
          destruct (proj2 (Hiff f) Htl) as [H2 | Hr]; [left; exact H2 | right; right; exact Hr].
        + simpl in *; lia.
        + intros F. cbn [nth map c_sum_l]. rewrite <- (Hsum F). cbn [map c_sum_l].
          destruct (F (nth idx' tl g0)), (F h), (c_sum_l (map F rest));
            unfold c_add; cbn [fst snd]; f_equal; ring. }
    destruct (Hrem k l Hk) as [rest [Hiff [Hlen Hsum]]].
    rewrite Hnth in Hiff, Hlen, Hsum.
    exists rest; split; [exact Hiff | split; [exact Hlen | exact Hsum]]. }
  destruct (Hsplit D f0 Hf0D) as [rest [Hiff [Hlen Hsum]]].
  exists f0, rest.
  split; [exact Hiff |].
  split; [exact Hlen |].
  split; [intro n; exact (Hsum _) |].
  split; [exact Htr0 |].
  intros f Hf. split.
  - exact (proj1 (proj2 HD) f (proj1 (Hiff f) (or_intror Hf))).
  - assert (HHZ : is_subgroup (Z.of_nat q_n) (U_q q_n)).
    { replace (Z.of_nat q_n) with q by (unfold q_n; lia).
      repeat split; [apply U_q_NoDup | intros x Hx; exact Hx | apply U_q_one; exact Hq2
                    | intros x y Hx Hy; apply mul_q_in_U_q; assumption
                    | intros x Hx; exact (proj1 (inv_q_spec q x Hq Hx))]. }
    pose proof (c_sum_l_inner_swap q_n (U_q q_n) D (fun _ : nat => 0) HHZ HD Hpsi0) as Htot.
    rewrite <- Hsum in Htot.
    assert (Hrw : forall f',
      c_sum_l (map (fun x => c_mul (cos (f' x), sin (f' x)) (cos ((fun _ : nat => 0) x), - sin ((fun _ : nat => 0) x))) (U_q q_n)) =
      c_sum_l (map (fun x => (cos (f' x), sin (f' x))) (U_q q_n))).
    { intros f'; f_equal; apply map_ext; intros x; rewrite cos_0, sin_0; unfold c_mul; cbn [fst snd]; f_equal; ring. }
    cbn [map c_sum_l] in Htot. rewrite Hrw in Htot.
    replace (map (fun x => c_sum_l (map (fun x0 => c_mul (cos (x x0), sin (x x0)) (cos ((fun _ : nat => 0) x0), - sin ((fun _ : nat => 0) x0))) (U_q q_n))) rest)
      with (map (fun x => c_sum_l (map (fun x0 => (cos (x x0), sin (x x0))) (U_q q_n))) rest) in Htot
      by (apply map_ext; intros x; symmetry; exact (Hrw x)).
    assert (Hf0_sum : c_sum_l (map (fun x => (cos (f0 x), sin (f0 x))) (U_q q_n)) = (INR (length (U_q q_n)), 0)).
    { transitivity (c_sum_l (map (fun _ : nat => c_one) (U_q q_n))).
      - f_equal; apply map_ext_in; intros x Hx; destruct (Htr0 x Hx) as [Hc Hs]; rewrite Hc, Hs; reflexivity.
      - apply c_sum_l_c_one. }
    rewrite Hf0_sum in Htot.
    apply (f_equal fst) in Htot.
    unfold c_add in Htot; cbn [fst] in Htot.
    assert (Hrest_0 : fst (c_sum_l (map (fun f1 => c_sum_l (map (fun x => (cos (f1 x), sin (f1 x))) (U_q q_n))) rest)) = 0) by lra.
    assert (Hterm_nn : forall l, (forall g, In g l -> is_sub_char q_n (U_q q_n) g) ->
      0 <= fst (c_sum_l (map (fun g => c_sum_l (map (fun x => (cos (g x), sin (g x))) (U_q q_n))) l)) /\
      (forall g, In g l ->
         fst (c_sum_l (map (fun x => (cos (g x), sin (g x))) (U_q q_n))) <=
         fst (c_sum_l (map (fun h => c_sum_l (map (fun x => (cos (h x), sin (h x))) (U_q q_n))) l)))).
    { clear -Hq Hq2. intros l Hl. induction l as [| g gs IH].
      - cbn [map c_sum_l]; unfold c_zero; cbn [fst]; split; [lra | intros ? H0; inversion H0].
      - destruct (IH (fun h Hh => Hl h (or_intror Hh))) as [Hgs_nn Hgs_le].
        destruct (c_sum_l_inner_0_val q g Hq (Hl g (or_introl eq_refl))) as [[Hg_len _] | [Hg_0 _]].
        + fold q_n in Hg_len. assert (Hpos_len : 0 <= INR (length (U_q q_n))) by apply pos_INR.
          cbn [map c_sum_l]; unfold c_add; cbn [fst]; rewrite Hg_len; cbn [fst].
          split; [lra |].
          intros h [-> | Hh]; [rewrite Hg_len; cbn [fst]; lra | pose proof (Hgs_le h Hh); lra].
        + fold q_n in Hg_0. cbn [map c_sum_l]; unfold c_add; cbn [fst]; rewrite Hg_0; unfold c_zero; cbn [fst].
          split; [lra |].
          intros h [-> | Hh]; [rewrite Hg_0; unfold c_zero; cbn [fst]; lra | pose proof (Hgs_le h Hh); lra]. }
    destruct (Hterm_nn rest (fun g Hg => proj1 (proj2 HD) g (proj1 (Hiff g) (or_intror Hg)))) as [Hr_nn Hr_le].
    pose proof (Hr_le f Hf) as Hf_le.
    destruct (c_sum_l_inner_0_val q f Hq (proj1 (proj2 HD) f (proj1 (Hiff f) (or_intror Hf))))
      as [[Hf_len _] | [_ Hwit]]; [| exact Hwit].
    exfalso; fold q_n in Hf_len. rewrite Hf_len, Hrest_0 in Hf_le; cbn [fst] in Hf_le.
    pose proof (U_q_one q_n Hq2) as H1u.
    destruct (U_q q_n); [inversion H1u | simpl length in Hf_le; rewrite S_INR in Hf_le; pose proof (pos_INR (length l)); lra].
Qed.

(** ========================================================================= *)
(** 3. LIFTING TO Z -> R AND MAIN FINITE CHARACTER DUAL GROUP THEOREM         *)
(** ========================================================================= *)

Definition lift_char (q : Z) (f : nat -> R) (z : Z) : R :=
  f (Z.to_nat (res_red q z)).

Lemma res_red_unit_in_U_q : forall q a,
  (1 < q)%Z -> res_unit q a -> In (Z.to_nat (res_red q a)) (U_q (Z.to_nat q)).
Proof.
  intros q a Hq Ha.
  set (q_n := Z.to_nat q) in *.
  apply U_q_iff; [unfold q_n; lia |].
  pose proof (res_unit_mod q a ltac:(lia) Ha) as Hma.
  unfold res_unit, res_red in *.
  assert (Har : (0 <= a mod q < q)%Z) by (apply Z.mod_pos_bound; lia).
  assert (Hau_Z : Z.of_nat (Z.to_nat (a mod q)) = (a mod q)%Z) by lia.
  assert (Hg : Nat.gcd (Z.to_nat (a mod q)) q_n = 1%nat).
  { apply Nat2Z.inj. rewrite <- gcd_Z_of_nat, Hau_Z. replace (Z.of_nat q_n) with q by (unfold q_n; lia); exact Hma. }
  split; [destruct (Nat.eq_dec (Z.to_nat (a mod q)) 0) as [H0 | Hnz];
          [rewrite H0, Nat.gcd_0_l in Hg; lia | unfold q_n; lia]
         | exact Hg].
Qed.

Lemma lift_char_is_phase_char : forall q f,
  (1 < q)%Z ->
  is_sub_char (Z.to_nat q) (U_q (Z.to_nat q)) f ->
  is_phase_dirichlet_char q (lift_char q f).
Proof.
  intros q f Hq [Hf1 Hfmul].
  set (q_n := Z.to_nat q) in *.
  split; [lia | split; [| split]].
  - intros n1 Hn1. unfold lift_char. rewrite (res_red_idem q n1 ltac:(lia)). split; reflexivity.
  - intros a b Ha Hb. unfold lift_char.
    rewrite !ccx_unit_re, !ccx_unit_im.
    set (au := Z.to_nat (res_red q a)).
    set (bu := Z.to_nat (res_red q b)).
    assert (Hau_in : In au (U_q q_n)) by (exact (res_red_unit_in_U_q q a Hq Ha)).
    assert (Hbu_in : In bu (U_q q_n)) by (exact (res_red_unit_in_U_q q b Hq Hb)).
    assert (Hab_eq : Z.to_nat (res_red q (a * b)) = mul_q q_n au bu).
    { unfold mul_q, au, bu, res_red. apply Nat2Z.inj.
      pose proof (Z.mod_pos_bound (a * b) q ltac:(lia)).
      pose proof (Z.mod_pos_bound a q ltac:(lia)).
      pose proof (Z.mod_pos_bound b q ltac:(lia)).
      rewrite Nat2Z.inj_mod, Nat2Z.inj_mul, !Z2Nat.id by lia.
      replace (Z.of_nat q_n) with q by (unfold q_n; lia).
      apply Z.mul_mod; lia. }
    rewrite Hab_eq. exact (Hfmul au bu Hau_in Hbu_in).
  - split; unfold lift_char, res_red; rewrite Z.mod_small by lia; change (Z.to_nat 1) with 1%nat;
      [rewrite ccx_unit_re; exact (proj1 Hf1) | rewrite ccx_unit_im; exact (proj2 Hf1)].
Qed.

Theorem finite_char_dual_group_exists :
  forall (q : Z) (phi : Z -> R),
    (1 < q)%Z -> is_primitive_phase_char q phi ->
    exists nonprinc : list (Z -> R),
      let chars := (fun _ : Z => 0) :: nonprinc in
      length chars = length (filter (fun a => Nat.eqb (Nat.gcd a (Z.to_nat q)) 1) (seq 1 (Z.to_nat q))) /\
      is_phase_dirichlet_char q (fun _ : Z => 0) /\
      (forall psi, In psi nonprinc -> is_nonprincipal_phase_char q psi) /\
      (exists psi0, In psi0 nonprinc /\
         forall n : nat, cyl_decode (phase_char_cyl q psi0 n) = cyl_decode (phase_char_cyl q phi n)) /\
      (forall n : nat,
         c_sum_l (map (fun psi => cyl_decode (phase_char_cyl q psi n)) chars) =
         if Nat.eqb (n mod Z.to_nat q) 1%nat then (INR (length chars), 0) else c_zero).
Proof.
  intros q phi Hq Hprim.
  pose proof (proj1 Hprim) as Hphi.
  pose proof (primitive_gt1_is_nonprincipal q phi Hq Hprim) as [_ [a_wit [Ha_u Ha_ne]]].
  set (q_n := Z.to_nat q) in *.
  assert (Hq2 : (2 <= q_n)%nat) by (unfold q_n; lia).
  destruct (U_q_dual_group q Hq) as [D HD].
  destruct (sub_dual_trivial_split q D Hq HD) as [f0 [rest [Hiff [HlenD [HsumD [Htr0 Hrest]]]]]].
  set (nonprinc := map (lift_char q) rest).
  exists nonprinc.
  assert (Hlen_c : length ((fun _ : Z => 0) :: nonprinc) = length (U_q q_n)).
  { simpl length. unfold nonprinc; rewrite length_map.
    change (S (length rest)) with (length (f0 :: rest)).
    rewrite HlenD. exact (proj1 HD). }
  assert (Hlen_tot : length ((fun _ : Z => 0) :: nonprinc) =
                     length (filter (fun a => Nat.eqb (Nat.gcd a q_n) 1) (seq 1 q_n))).
  { rewrite Hlen_c, U_q_eq_totient_filter. reflexivity. }
  assert (Hchi0 : is_phase_dirichlet_char q (fun _ : Z => 0)).
  { split; [lia | split; [| split]];
      [intros n1 _; rewrite !ccx_unit_re, !ccx_unit_im; split; reflexivity
      | intros a b _ _; rewrite !ccx_unit_re, !ccx_unit_im, Rplus_0_l; split; reflexivity
      | rewrite !ccx_unit_re, !ccx_unit_im, cos_0, sin_0; split; reflexivity]. }
  assert (Hnp : forall psi, In psi nonprinc -> is_nonprincipal_phase_char q psi).
  { intros psi Hpsi. unfold nonprinc in Hpsi; apply in_map_iff in Hpsi; destruct Hpsi as [g [<- Hg]].
    destruct (Hrest g Hg) as [Hg_char [x [Hx Hne]]].
    split; [apply lift_char_is_phase_char; [exact Hq | exact Hg_char] |].
    exists (Z.of_nat x). apply U_q_iff in Hx; [| exact Hq2].
    destruct Hx as [Hx_rng Hx_g].
    split.
    - unfold res_unit. replace q with (Z.of_nat q_n) by (unfold q_n; lia). rewrite gcd_Z_of_nat. unfold q_n in *; rewrite Hx_g; reflexivity.
    - unfold lift_char, res_red. rewrite Z.mod_small by (unfold q_n in Hx_rng; lia).
      rewrite Nat2Z.id, ccx_unit_re, ccx_unit_im. exact Hne. }
  assert (Hphi_sub : is_sub_char q_n (U_q q_n) (fun x => phi (Z.of_nat x))).
  { destruct Hphi as [_ [Hred [Hmul [H1r H1i]]]]. split.
    - change (Z.of_nat 1) with 1%Z. rewrite <- ccx_unit_re, <- ccx_unit_im. split; assumption.
    - intros x y Hx Hy. apply U_q_iff in Hx; [| exact Hq2]; apply U_q_iff in Hy; [| exact Hq2].
      destruct Hx as [_ Hxg], Hy as [_ Hyg].
      assert (Hxu : res_unit q (Z.of_nat x)) by (unfold res_unit; replace q with (Z.of_nat q_n) by (unfold q_n; lia); rewrite gcd_Z_of_nat; unfold q_n in *; rewrite Hxg; reflexivity).
      assert (Hyu : res_unit q (Z.of_nat y)) by (unfold res_unit; replace q with (Z.of_nat q_n) by (unfold q_n; lia); rewrite gcd_Z_of_nat; unfold q_n in *; rewrite Hyg; reflexivity).
      unfold mul_q. rewrite Nat2Z.inj_mod, Nat2Z.inj_mul.
      replace (Z.of_nat q_n) with q by (unfold q_n; lia).
      change (Z.of_nat x * Z.of_nat y mod q)%Z with (res_red q (Z.of_nat x * Z.of_nat y)%Z).
      rewrite <- !ccx_unit_re, <- !ccx_unit_im.
      destruct (Hred (Z.of_nat x * Z.of_nat y)%Z (res_unit_mul q _ _ Hxu Hyu)) as [Hr1 Hi1].
      rewrite Hr1, Hi1. exact (Hmul (Z.of_nat x) (Z.of_nat y) Hxu Hyu). }
  assert (Hex_phi : exists psi0, In psi0 nonprinc /\
    forall n : nat, cyl_decode (phase_char_cyl q psi0 n) = cyl_decode (phase_char_cyl q phi n)).
  { destruct (sub_dual_complete q D (fun x => phi (Z.of_nat x)) Hq HD Hphi_sub) as [g [HgD Hg_eq]].
    assert (Hg_np : In g rest).
    { destruct (proj2 (Hiff g) HgD) as [<- | Hgr]; [| exact Hgr].
      exfalso.
      set (au := Z.to_nat (res_red q a_wit)).
      assert (Hau_in : In au (U_q q_n)) by (exact (res_red_unit_in_U_q q a_wit Hq Ha_u)).
      destruct (Htr0 au Hau_in) as [Hc0 Hs0], (Hg_eq au Hau_in) as [Hcg Hsg].
      destruct Hphi as [_ [Hred_phi _]].
      destruct (Hred_phi a_wit Ha_u) as [Hpr Hpi].
      rewrite !ccx_unit_re in Hpr; rewrite !ccx_unit_im in Hpi.
      rewrite ccx_unit_re, ccx_unit_im in Ha_ne.
      unfold au in Hc0, Hs0, Hcg, Hsg. rewrite Z2Nat.id in Hcg, Hsg by (unfold res_red; apply Z.mod_pos_bound; lia).
      rewrite Hpr in Hcg; rewrite Hpi in Hsg. destruct Ha_ne; lra. }
    exists (lift_char q g). split; [unfold nonprinc; apply in_map; exact Hg_np |].
    intro n. rewrite !phase_char_cyl_decode.
    unfold phase_char_re, phase_char_im.
    destruct (Z.eqb_spec (Z.gcd (Z.of_nat n) q) 1%Z) as [Hn_u | Hn_nu]; [| reflexivity].
    set (nu := Z.to_nat (res_red q (Z.of_nat n))).
    assert (Hnu_in : In nu (U_q q_n)) by (exact (res_red_unit_in_U_q q (Z.of_nat n) Hq Hn_u)).
    destruct (Hg_eq nu Hnu_in) as [Hc_eq Hs_eq].
    destruct Hphi as [_ [Hred_phi _]].
    destruct (Hred_phi (Z.of_nat n) Hn_u) as [Hpr Hpi].
    rewrite !ccx_unit_re, !ccx_unit_im in *.
    unfold lift_char. fold nu.
    rewrite Hc_eq, Hs_eq.
    unfold nu. rewrite Z2Nat.id by (unfold res_red; apply Z.mod_pos_bound; lia).
    rewrite Hpr, Hpi. reflexivity. }
  assert (Hortho_n : forall n : nat,
    c_sum_l (map (fun psi => cyl_decode (phase_char_cyl q psi n)) ((fun _ : Z => 0) :: nonprinc)) =
    if Nat.eqb (n mod q_n) 1%nat then (INR (length ((fun _ : Z => 0) :: nonprinc)), 0) else c_zero).
  { intro n.
    assert (Hterm0 : cyl_decode (phase_char_cyl q (fun _ : Z => 0) n) =
                     cyl_decode (phase_char_cyl q (lift_char q f0) n)).
    { rewrite !phase_char_cyl_decode. unfold phase_char_re, phase_char_im.
      destruct (Z.eqb_spec (Z.gcd (Z.of_nat n) q) 1%Z) as [Hn_u | Hn_nu]; [| reflexivity].
      set (nu := Z.to_nat (res_red q (Z.of_nat n))).
      assert (Hnu_in : In nu (U_q q_n)) by (exact (res_red_unit_in_U_q q (Z.of_nat n) Hq Hn_u)).
      destruct (Htr0 nu Hnu_in) as [Hc0 Hs0].
      rewrite !ccx_unit_re, !ccx_unit_im, cos_0, sin_0. unfold lift_char; fold nu. rewrite Hc0, Hs0; reflexivity. }
    assert (Hcol_rw :
      c_sum_l (map (fun psi => cyl_decode (phase_char_cyl q psi n)) ((fun _ : Z => 0) :: nonprinc)) =
      c_sum_l (map (fun f => cyl_decode (phase_char_cyl q (lift_char q f) n)) (f0 :: rest))).
    { simpl map. unfold nonprinc. rewrite map_map. cbn [c_sum_l]. rewrite Hterm0; reflexivity. }
    rewrite Hcol_rw, Hlen_c.
    destruct (Z.eqb_spec (Z.gcd (Z.of_nat n) q) 1%Z) as [Hn_u | Hn_nu].
    - set (nu := Z.to_nat (res_red q (Z.of_nat n))).
      assert (Hnu_in : In nu (U_q q_n)) by (exact (res_red_unit_in_U_q q (Z.of_nat n) Hq Hn_u)).
      assert (Hmap_nu :
        c_sum_l (map (fun f => cyl_decode (phase_char_cyl q (lift_char q f) n)) (f0 :: rest)) =
        c_sum_l (map (fun f => (cos (f nu), sin (f nu))) (f0 :: rest))).
      { f_equal; apply map_ext; intros f. rewrite phase_char_cyl_decode.
        unfold phase_char_re, phase_char_im. rewrite (proj2 (Z.eqb_eq _ _) Hn_u).
        rewrite ccx_unit_re, ccx_unit_im. unfold lift_char; fold nu; reflexivity. }
      rewrite Hmap_nu, HsumD, (proj2 (proj2 HD) nu Hnu_in).
      assert (Hnu_eq_mod : nu = (n mod q_n)%nat).
      { unfold nu, res_red. apply Nat2Z.inj.
        pose proof (Z.mod_pos_bound (Z.of_nat n) q ltac:(lia)).
        rewrite Nat2Z.inj_mod, Z2Nat.id by lia. replace (Z.of_nat q_n) with q by (unfold q_n; lia); reflexivity. }
      rewrite Hnu_eq_mod. reflexivity.
    - assert (Hne1 : Nat.eqb (n mod q_n) 1%nat = false).
      { apply Nat.eqb_neq. intros Hmod1. apply Hn_nu.
        pose proof (Nat.div_mod n q_n ltac:(lia)) as Hdm.
        rewrite Hmod1 in Hdm.
        apply (bezout_implies_gcd_1 (Z.of_nat n) q 1%Z (- Z.of_nat (n / q_n))%Z).
        replace q with (Z.of_nat q_n) by (unfold q_n; lia). lia. }
      rewrite Hne1.
      assert (Hzl : forall l : list (nat -> R),
        c_sum_l (map (fun f => cyl_decode (phase_char_cyl q (lift_char q f) n)) l) = c_zero).
      { clear -Hn_nu. induction l as [| f fs IH]; [reflexivity |].
        simpl. rewrite IH. rewrite phase_char_cyl_decode.
        unfold phase_char_re, phase_char_im. rewrite (proj2 (Z.eqb_neq _ _) Hn_nu).
        unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. }
      exact (Hzl (f0 :: rest)). }
  split; [exact Hlen_tot | split; [exact Hchi0 | split; [exact Hnp | split; [exact Hex_phi | exact Hortho_n]]]].
Qed.

