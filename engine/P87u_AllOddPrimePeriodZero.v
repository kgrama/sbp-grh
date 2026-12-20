(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87u_AllOddPrimePeriodZero.v — Period-Sum Cancellation & Full `Re(s) > 0`
    Convergence of `L(s, qleg_cyl p)` for ALL Odd Primes `p` (Both `1 mod 4`
    and `3 mod 4`) via *Kuttaka* Inversion (`P87s`) (P87 composed analysis series).

    Singular file extending `P87p_MirrorTwistCancellation` to EVERY odd prime `p`:
      1. `monic_roots_bound`: a monic polynomial of degree `d` over `F_p`
         (`Z.prime p`) has at most `d` distinct roots mod `p` (Ruffini division).
      2. `exists_qleg_nonres`: applying `monic_roots_bound` to `X^((p-1)/2) - 1`
         yields `g in {1, ..., p - 1}` with `qleg p g = - 1` for EVERY odd prime `p`.
      3. `qleg_period_sum_zero_all_odd_primes`: using `P87s.kuttaka_inv p g` as
         the explicit bijection on `{1, ..., p - 1}`, `S = qleg p g * S = - S`,
         hence `Zsum_nat (fun k => qleg p (Z.of_nat (S k))) (Z.to_nat p) = 0`.
      4. `qleg_all_odd_prime_L_converges_re_pos`: for EVERY odd prime `p` and
         EVERY `s` with `0 < Re(s)`, `L(s, qleg_cyl p)` converges!

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Znumtheory List Reals Lra Lia.
From SBP Require Import N12_QuadraticLine N17_SiegelPigeonholeLine
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87n_DirichletStripCylinder
                        P87o_QuadraticDirichletCylinder
                        P87s_KuttakaModularInversion.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. MONIC POLYNOMIAL ROOT BOUND OVER `F_p` & NON-RESIDUE EXISTENCE         *)
(** ========================================================================= *)

(** Direct Horner evaluation of a monic polynomial:
    `horner_monic [c_1; c_2; ...; c_d] x = ((...((x + c_1) * x + c_2) * ... ) * x + c_d)`. *)
Fixpoint horner (acc : Z) (cs : list Z) (x : Z) : Z :=
  match cs with
  | [] => acc
  | c :: rest => horner (acc * x + c) rest x
  end.

Lemma horner_linear : forall cs a b x,
  horner (a + b) cs x = horner a cs x + b * x ^ Z.of_nat (length cs).
Proof.
  induction cs as [| c rest IH]; intros a b x; cbn [horner length].
  - change (Z.of_nat 0) with 0; rewrite Z.pow_0_r; ring.
  - replace ((a + b) * x + c) with ((a * x + c) + b * x) by ring.
    rewrite IH.
    replace (Z.of_nat (S (length rest))) with (1 + Z.of_nat (length rest)) by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia; ring.
Qed.

(** Exact 4-line Ruffini division for `horner`! *)
Fixpoint horner_div (acc : Z) (cs : list Z) (r : Z) : list Z * Z :=
  match cs with
  | [] => ([], acc)
  | c :: rest =>
      let '(q, rem) := horner_div (acc * r + c) rest r in
      (acc :: q, rem)
  end.

Lemma horner_div_spec : forall cs acc r x,
  let '(q, rem) := horner_div acc cs r in
  length q = length cs /\
  (match cs with
   | [] => acc = rem
   | _ :: _ =>
       match q with
       | [] => False
       | q0 :: qrest => q0 = acc /\ horner acc cs x = (x - r) * horner q0 qrest x + rem
       end
   end).
Proof.
  induction cs as [| c rest IH]; intros acc r x; cbn [horner_div length].
  - split; reflexivity.
  - specialize (IH (acc * r + c) r x).
    destruct (horner_div (acc * r + c) rest r) as [q rem]; destruct IH as [Hlen Hspec].
    split; [cbn [length]; lia |].
    split; [reflexivity |].
    destruct rest as [| c2 rest2]; cbn [length] in *.
    + subst rem. destruct q; [cbn [horner]; ring | discriminate].
    + destruct q as [| q0 qrest]; [contradiction |].
      destruct Hspec as [-> Hrec].
      change (horner acc (c :: c2 :: rest2) x) with (horner (acc * x + c) (c2 :: rest2) x).
      replace (acc * x + c) with ((acc * r + c) + acc * (x - r)) by ring.
      rewrite horner_linear, Hrec.
      change (horner acc ((acc * r + c) :: qrest) x) with (horner (acc * x + (acc * r + c)) qrest x).
      replace (acc * x + (acc * r + c)) with ((acc * r + c) + acc * x) by ring.
      rewrite (horner_linear qrest (acc * r + c) (acc * x) x).
      cbn [length].
      replace (Z.of_nat (S (length rest2))) with (1 + Z.of_nat (length rest2)) by lia.
      rewrite Z.pow_add_r, Z.pow_1_r by lia.
      cbn [length] in Hlen.
      replace (length qrest) with (length rest2) by lia.
      ring.
Qed.

Lemma NoDup_filter_in : forall (A : Type) (P : A -> bool) (l : list A),
  NoDup l -> NoDup (filter P l).
Proof.
  intros A P l H. induction H as [| x xs Hni Hnd IH]; simpl; [constructor |].
  destruct (P x); [constructor; [intros Hin; apply filter_In in Hin; exact (Hni (proj1 Hin)) | exact IH] | exact IH].
Qed.

(** Every monic polynomial of degree `d` over `F_p` (`Z.prime p`) has at most `d`
    roots in any list of pairwise distinct residues mod `p`. *)
Theorem horner_monic_roots_le : forall p cs roots,
  Z.prime p ->
  NoDup roots ->
  (forall x, In x roots -> 0 <= x < p) ->
  (forall x, In x roots -> horner 1 cs x mod p = 0) ->
  (length roots <= length cs)%nat.
Proof.
  intros p cs.
  remember (length cs) as d eqn:Ed.
  revert cs Ed.
  induction d as [| d' IH]; intros cs Ed roots Hp Hnd Hrng Hroot.
  - destruct cs; [| cbn [length] in Ed; lia].
    destruct roots as [| r rs]; [simpl; lia | exfalso].
    specialize (Hroot r (or_introl eq_refl)).
    cbn [horner] in Hroot. pose proof (Z.prime_ge_2 p Hp).
    rewrite Z.mod_small in Hroot by lia; discriminate.
  - destruct cs as [| c rest]; [cbn [length] in Ed; lia |].
    destruct roots as [| r rs]; [simpl; lia |].
    pose proof (horner_div_spec (c :: rest) 1 r) as Hdiv.
    destruct (horner_div 1 (c :: rest) r) as [q rem] eqn:Ediv.
    destruct (Hdiv r) as [Hlen_r Hspec_r].
    destruct q as [| q0 qrest]; [contradiction |].
    destruct Hspec_r as [Hq0 Hrem_r].
    subst q0.
    assert (Hrem0 : rem mod p = 0).
    { pose proof (Hroot r (or_introl eq_refl)) as Hr0.
      rewrite Hrem_r, Z.sub_diag, Z.mul_0_l, Z.add_0_l in Hr0; exact Hr0. }
    assert (Hlen_q : length qrest = d') by (cbn [length] in Hlen_r, Ed; lia).
    assert (Hrs_nd : NoDup rs) by (inversion Hnd; assumption).
    assert (Hrs_rng : forall x, In x rs -> 0 <= x < p) by (intros x Hx; apply Hrng; right; exact Hx).
    assert (Hrs_root : forall x, In x rs -> horner 1 qrest x mod p = 0).
    { intros x Hx.
      pose proof (Hroot x (or_intror Hx)) as Hx0.
      destruct (Hdiv x) as [_ [_ Hfac]].
      rewrite Hfac in Hx0.
      pose proof (Z.prime_ge_2 p Hp) as Hp2.
      assert (Hdivp : (p | (x - r) * horner 1 qrest x)).
      { apply Z.mod_divide; [lia |].
        rewrite Z.add_mod in Hx0 by lia.
        rewrite Hrem0, Z.add_0_r, Z.mod_mod in Hx0 by lia; exact Hx0. }
      destruct (proj1 (Z.divide_prime_mul (x - r) (horner 1 qrest x) p Hp) Hdivp) as [H1 | H2].
      - exfalso.
        assert (Hne : x <> r) by (inversion Hnd; intros ->; contradiction).
        pose proof (Hrng r (or_introl eq_refl)); pose proof (Hrs_rng x Hx).
        destruct H1 as [k Hk].
        assert (Hk3 : k <= -1 \/ k = 0 \/ 1 <= k) by lia; destruct Hk3 as [|[|]]; nia.
      - apply Z.mod_divide; [lia | exact H2]. }
    specialize (IH qrest (eq_sym Hlen_q) rs Hp Hrs_nd Hrs_rng Hrs_root).
    cbn [length] in *; lia.
Qed.

Lemma horner_zeros : forall n x,
  horner 1 (repeat 0 n) x = x ^ Z.of_nat n.
Proof.
  induction n as [| k IH]; intros x; cbn [repeat horner].
  - change (Z.of_nat 0) with 0; rewrite Z.pow_0_r; reflexivity.
  - rewrite Z.mul_1_l, Z.add_0_r.
    replace x with (0 + x) at 1 by ring.
    rewrite horner_linear.
    assert (H0 : forall m, horner 0 (repeat 0 m) x = 0).
    { induction m as [| m' IHm]; simpl; [reflexivity | exact IHm]. }
    rewrite H0, Z.add_0_l, repeat_length.
    replace (Z.of_nat (S k)) with (1 + Z.of_nat k) by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia; ring.
Qed.

Lemma horner_pow_sub_1 : forall e x,
  (1 <= e)%nat ->
  horner 1 (repeat 0 (e - 1)%nat ++ [- 1]) x = x ^ Z.of_nat e - 1.
Proof.
  intros [| e'] x He; [lia |].
  replace (S e' - 1)%nat with e' by lia.
  assert (Happ : forall l1 l2 acc, horner acc (l1 ++ l2) x = horner (horner acc l1 x) l2 x).
  { induction l1 as [| a l1' IH]; intros l2 acc; simpl; [reflexivity | apply IH]. }
  rewrite Happ, horner_zeros; cbn [horner].
  replace (Z.of_nat (S e')) with (Z.of_nat e' + 1) by lia.
  rewrite Z.pow_add_r, Z.pow_1_r by lia; ring.
Qed.

(** Every odd prime `p` has a quadratic non-residue `g in {1, ..., p - 1}` with `qleg p g = - 1`. *)
Theorem exists_qleg_nonres : forall p,
  Z.prime p -> 2 < p ->
  exists g, 1 <= g < p /\ qleg p g = - 1.
Proof.
  intros p Hp Hp2.
  set (e := Z.to_nat ((p - 1) / 2)).
  assert (He1 : (1 <= e)%nat) by (unfold e; assert (1 <= (p - 1) / 2) by (apply Z.div_le_lower_bound; lia); lia).
  assert (Helt : (e < Z.to_nat (p - 1))%nat) by
    (unfold e; pose proof (Z.div_mod (p - 1) 2 ltac:(lia));
     pose proof (Z.mod_pos_bound (p - 1) 2 ltac:(lia)); lia).
  set (all := map (fun k => Z.of_nat (S k)) (seq 0 (Z.to_nat (p - 1)))).
  assert (Hall_len : length all = Z.to_nat (p - 1)) by (unfold all; rewrite length_map, length_seq; reflexivity).
  assert (Hall_nd : NoDup all).
  { unfold all; apply NoDup_map_inj; [intros x y H; lia | apply seq_NoDup]. }
  assert (Hall_rng : forall x, In x all -> 1 <= x < p).
  { intros x Hin; unfold all in Hin; apply in_map_iff in Hin; destruct Hin as [k [<- Hk]].
    apply in_seq in Hk; lia. }
  set (cs := repeat 0 (e - 1)%nat ++ [- 1]).
  set (roots := filter (fun x => Z.eqb (horner 1 cs x mod p) 0) all).
  assert (Hroots_le : (length roots <= e)%nat).
  { replace e with (length cs)
      by (unfold cs; rewrite length_app, repeat_length; cbn [length]; lia).
    apply (horner_monic_roots_le p cs roots Hp).
    - apply NoDup_filter_in; exact Hall_nd.
    - intros x Hx; apply filter_In in Hx; pose proof (Hall_rng x (proj1 Hx)); lia.
    - intros x Hx; apply filter_In in Hx; apply Z.eqb_eq; exact (proj2 Hx). }
  assert (Hex : exists g, In g all /\ horner 1 cs g mod p <> 0).
  { assert (Hnotall : ~ (forall x, In x all -> Z.eqb (horner 1 cs x mod p) 0 = true)).
    { intros Hall_r.
      assert (Hfeq : roots = all).
      { unfold roots; clear - Hall_r; induction all as [| a l IH]; simpl; [reflexivity |].
        rewrite Hall_r by (left; reflexivity); f_equal; apply IH; intros x Hx; apply Hall_r; right; exact Hx. }
      rewrite Hfeq, Hall_len in Hroots_le; lia. }
    clear - Hnotall; revert Hnotall; induction all as [| a l IH]; intros Hnotall.
    - exfalso; apply Hnotall; intros x [].
    - destruct (Z.eq_dec (horner 1 cs a mod p) 0) as [Ha0 | Han].
      + destruct IH as [g [Hg Hgn]].
        * intros Hall_l; apply Hnotall; intros x [<- | Hx]; [apply Z.eqb_eq; exact Ha0 | apply Hall_l; exact Hx].
        * exists g; split; [right; exact Hg | exact Hgn].
      + exists a; split; [left; reflexivity | exact Han]. }
  destruct Hex as [g [Hg_in Hg_ne]].
  pose proof (Hall_rng g Hg_in) as Hg_rng.
  assert (Hg_mod : g mod p <> 0) by (rewrite Z.mod_small by lia; lia).
  exists g; split; [exact Hg_rng |].
  pose proof (euler_dichotomy p g Hp Hp2 Hg_mod) as Hdic.
  assert (Hnot1 : Zpow_mod g e p <> 1).
  { intros H1. apply Hg_ne.
    unfold cs; rewrite horner_pow_sub_1 by exact He1.
    rewrite Zpow_mod_eq_pow in H1 by lia.
    rewrite Zminus_mod, H1, (Z.mod_small 1 p), Z.sub_diag, Z.mod_0_l by lia; reflexivity. }
  fold e in Hdic.
  destruct Hdic as [H1 | Hm1]; [contradiction |].
  unfold qleg; fold e; rewrite Hm1.
  destruct (Z.eqb_spec (g mod p) 0); [contradiction |].
  destruct (Z.eqb_spec (p - 1) 1); [lia | rewrite Z.eqb_refl; reflexivity].
Qed.

(** ========================================================================= *)
(** 2. KUTTAKA PERMUTATION & ZERO PERIOD SUM FOR ALL ODD PRIMES `p`           *)
(** ========================================================================= *)

Fixpoint Zsum_list (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: rest => x + Zsum_list rest
  end.

Lemma Zsum_list_app : forall l1 l2,
  Zsum_list (l1 ++ l2) = Zsum_list l1 + Zsum_list l2.
Proof.
  induction l1 as [| a l1' IH]; intros l2; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Zsum_list_perm_eq : forall (f : Z -> Z) l1 l2,
  NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 <-> In x l2) ->
  Zsum_list (map f l1) = Zsum_list (map f l2).
Proof.
  intros f l1. induction l1 as [| a l1' IH]; intros l2 Hnd1 Hnd2 Hiff.
  - destruct l2 as [| b l2']; [reflexivity | exfalso; apply (proj2 (Hiff b) (or_introl eq_refl))].
  - assert (Ha_in : In a l2) by (apply (proj1 (Hiff a)); left; reflexivity).
    destruct (in_split a l2 Ha_in) as [l2a [l2b ->]].
    rewrite map_app, Zsum_list_app; cbn [map Zsum_list].
    assert (Hnd1' : NoDup l1') by (inversion Hnd1; assumption).
    assert (Hni : ~ In a l1') by (inversion Hnd1; assumption).
    assert (Hnd2' : NoDup (l2a ++ l2b)).
    { apply NoDup_remove_1 in Hnd2; exact Hnd2. }
    assert (Hni2 : ~ In a (l2a ++ l2b)).
    { apply NoDup_remove_2 in Hnd2; exact Hnd2. }
    assert (Hiff' : forall x, In x l1' <-> In x (l2a ++ l2b)).
    { intros x; split; intros Hx.
      - assert (Hxne : x <> a) by (intros ->; contradiction).
        pose proof (proj1 (Hiff x) (or_intror Hx)) as Hin2.
        rewrite in_app_iff in *; destruct Hin2 as [H | [<- | H]]; [left; exact H | contradiction | right; exact H].
      - assert (Hxne : x <> a) by (intros ->; contradiction).
        assert (Hin2 : In x (l2a ++ a :: l2b))
          by (rewrite in_app_iff in *; destruct Hx; [left; assumption | right; right; assumption]).
        destruct (proj2 (Hiff x) Hin2) as [-> | H]; [contradiction | exact H]. }
    rewrite (IH (l2a ++ l2b) Hnd1' Hnd2' Hiff'), map_app, Zsum_list_app; ring.
Qed.

Lemma Zsum_list_seq_eq : forall (f : Z -> Z) N,
  Zsum_list (map (fun k => f (Z.of_nat (S k))) (seq 0 N)) =
    Zsum_nat (fun k => f (Z.of_nat (S k))) N.
Proof.
  intros f N. induction N as [| k IH]; [reflexivity |].
  rewrite seq_S, map_app, Zsum_list_app; cbn [map Zsum_list Zsum_nat Nat.add].
  rewrite IH; ring.
Qed.

Theorem qleg_all_odd_prime_period_sum_zero : forall p,
  Z.prime p -> 2 < p ->
  Zsum_nat (fun k => qleg p (Z.of_nat (S k))) (Z.to_nat p) = 0.
Proof.
  intros p Hp Hp2.
  destruct (exists_qleg_nonres p Hp Hp2) as [g [Hg_rng Hg_neg]].
  assert (Hg_mod : g mod p <> 0) by (rewrite Z.mod_small by lia; lia).
  set (m := Z.to_nat (p - 1)).
  assert (Hpm : Z.to_nat p = S m) by (unfold m; lia).
  rewrite Hpm; cbn [Zsum_nat].
  assert (Hlast : qleg p (Z.of_nat (S m)) = 0).
  { replace (Z.of_nat (S m)) with p by (unfold m; lia).
    rewrite <- qleg_mod, Z.mod_same, qleg_0 by lia; reflexivity. }
  rewrite Hlast, Z.add_0_r.
  set (all := map (fun k => Z.of_nat (S k)) (seq 0 m)).
  assert (Hall_nd : NoDup all)
    by (unfold all; apply NoDup_map_inj; [intros x y H; lia | apply seq_NoDup]).
  assert (Hall_iff : forall x, In x all <-> 1 <= x < p).
  { intros x; unfold all; rewrite in_map_iff; split.
    - intros [k [<- Hk]]; apply in_seq in Hk; unfold m in *; lia.
    - intros Hx; exists (Z.to_nat (x - 1)); split; [lia | apply in_seq; unfold m; lia]. }
  set (perm := map (fun x => (g * x) mod p) all).
  assert (Hinj : forall x y, In x all -> In y all -> (g * x) mod p = (g * y) mod p -> x = y).
  { intros x y Hx Hy Heq.
    apply Hall_iff in Hx; apply Hall_iff in Hy.
    pose proof (kuttaka_inv_spec p g Hp Hg_mod) as Hinv.
    assert (H1 : ((g * kuttaka_inv p g) * x) mod p = ((g * kuttaka_inv p g) * y) mod p).
    { replace ((g * kuttaka_inv p g) * x) with (kuttaka_inv p g * (g * x)) by ring.
      replace ((g * kuttaka_inv p g) * y) with (kuttaka_inv p g * (g * y)) by ring.
      rewrite <- Z.mul_mod_idemp_r with (b := g * x), Heq, Z.mul_mod_idemp_r by lia; reflexivity. }
    rewrite <- Z.mul_mod_idemp_l, Hinv, Z.mul_1_l in H1 by lia.
    rewrite <- Z.mul_mod_idemp_l, Hinv, Z.mul_1_l in H1 by lia.
    rewrite !Z.mod_small in H1 by lia; exact H1. }
  assert (Hperm_nd : NoDup perm).
  { unfold perm. clear - Hall_nd Hinj; revert Hall_nd Hinj.
    induction all as [| a l IH]; intros Hall_nd Hinj; simpl; [constructor |].
    inversion Hall_nd as [| ? ? Hni Hnd']; subst.
    constructor.
    - intros Hin; apply in_map_iff in Hin; destruct Hin as [b [Heq Hb]].
      assert (b = a) by (apply Hinj; [right; exact Hb | left; reflexivity | exact Heq]).
      subst; contradiction.
    - apply IH; [exact Hnd' | intros u v Hu Hv; apply Hinj; right; assumption]. }
  assert (Hperm_iff : forall x, In x all <-> In x perm).
  { intros x; split; intros Hx.
    - apply Hall_iff in Hx.
      unfold perm; apply in_map_iff.
      set (y := (kuttaka_inv p g * x) mod p).
      assert (Hy_rng : 1 <= y < p).
      { pose proof (Z.mod_pos_bound (kuttaka_inv p g * x) p ltac:(lia)) as Hyb.
        fold y in Hyb.
        destruct (Z.eq_dec y 0) as [Hy0 | Hynz]; [exfalso | lia].
        assert (Hmul : (g * y) mod p = x).
        { unfold y; rewrite Z.mul_mod_idemp_r by lia.
          replace (g * (kuttaka_inv p g * x)) with ((g * kuttaka_inv p g) * x) by ring.
          rewrite <- Z.mul_mod_idemp_l, (kuttaka_inv_spec p g Hp Hg_mod), Z.mul_1_l, Z.mod_small by lia; reflexivity. }
        rewrite Hy0, Z.mul_0_r, Z.mod_0_l in Hmul by lia; lia. }
      exists y; split.
      + unfold y; rewrite Z.mul_mod_idemp_r by lia.
        replace (g * (kuttaka_inv p g * x)) with ((g * kuttaka_inv p g) * x) by ring.
        rewrite <- Z.mul_mod_idemp_l, (kuttaka_inv_spec p g Hp Hg_mod), Z.mul_1_l, Z.mod_small by lia; reflexivity.
      + apply Hall_iff; exact Hy_rng.
    - unfold perm in Hx; apply in_map_iff in Hx; destruct Hx as [y [<- Hy]].
      apply Hall_iff in Hy; apply Hall_iff.
      pose proof (Z.mod_pos_bound (g * y) p ltac:(lia)) as Hb.
      destruct (Z.eq_dec ((g * y) mod p) 0) as [H0 | Hnz]; [exfalso | lia].
      apply Z.mod_divide in H0; [| lia].
      destruct (proj1 (Z.divide_prime_mul g y p Hp) H0) as [H1 | H2].
      + apply Hg_mod; apply Z.mod_divide; [lia | exact H1].
      + assert (y mod p = 0) by (apply Z.mod_divide; [lia | exact H2]).
        rewrite Z.mod_small in H by lia; lia. }
  pose proof (Zsum_list_perm_eq (qleg p) all perm Hall_nd Hperm_nd Hperm_iff) as Hsum_eq.
  assert (Hperm_neg : Zsum_list (map (qleg p) perm) = - Zsum_list (map (qleg p) all)).
  { unfold perm; rewrite map_map.
    clear - Hp Hp2 Hg_neg.
    induction all as [| a l IH]; simpl; [ring |].
    rewrite qleg_mod by lia; rewrite (qleg_mul p g a Hp Hp2), Hg_neg, IH; ring. }
  assert (Hseq_eq : Zsum_list (map (qleg p) all) = Zsum_nat (fun k => qleg p (Z.of_nat (S k))) m).
  { unfold all; rewrite map_map; apply Zsum_list_seq_eq. }
  lia.
Qed.

Open Scope R_scope.

(** Complex cylinder period sum vanishes for EVERY odd prime `p`. *)
Theorem qleg_all_odd_prime_char_sum_zero : forall p,
  Z.prime p -> (2 < p)%Z ->
  char_sum (qleg_cyl p) (Z.to_nat p) = c_zero.
Proof.
  intros p Hp Hp2.
  assert (Hlift : forall N,
    char_sum (qleg_cyl p) N = (IZR (Zsum_nat (fun k => qleg p (Z.of_nat (S k))) N), 0)).
  { induction N as [| k IH]; [reflexivity |].
    unfold char_sum, c_sum_from1 in *; cbn [c_sum Zsum_nat].
    rewrite IH, plus_IZR.
    unfold qleg_cyl.
    rewrite (quad_val_to_cyl_decode _ (qleg_range p (Z.of_nat (S k)))).
    unfold c_add; cbn [fst snd]; f_equal; ring. }
  rewrite Hlift, (qleg_all_odd_prime_period_sum_zero p Hp Hp2); reflexivity.
Qed.

(** Full `Re(s) > 0` convergence of `L(s, qleg_cyl p)` for EVERY odd prime `p`! *)
Theorem qleg_all_odd_prime_L_converges_re_pos : forall p s,
  Z.prime p -> (2 < p)%Z ->
  0 < fst s ->
  exists L : C, c_lim (dirichlet_L_partial (qleg_cyl p) s) L.
Proof.
  intros p s Hp Hp2 Hsg.
  exact (dirichlet_L_converges_re_pos (Z.to_nat p) (qleg_cyl p) s
           (qleg_cyl_is_dirichlet p Hp Hp2)
           (qleg_all_odd_prime_char_sum_zero p Hp Hp2) Hsg).
Qed.

(** Level-1 unconditional integer balance: for every odd prime [p] and EVERY
    [X : nat], the cumulative Legendre sum [sum_{n=1}^X qleg p n] is bounded
    by [|sum| < p] (exact O(1) 50/50 residue/non-residue cancellation!). *)
Lemma Zsum_nat_add : forall (f : nat -> Z) a b,
  Zsum_nat f (a + b)%nat = (Zsum_nat f a + Zsum_nat (fun k => f (a + k)%nat) b)%Z.
Proof.
  intros f a b. induction b as [| k IH]; [cbn [Zsum_nat]; rewrite Nat.add_0_r; lia |].
  rewrite Nat.add_succ_r; cbn [Zsum_nat]; rewrite IH; lia.
Qed.

Theorem qleg_integer_balance_O1 : forall p (X : nat),
  Z.prime p -> (2 < p)%Z ->
  (Z.abs (Zsum_nat (fun k => qleg p (Z.of_nat (S k))) X) < p)%Z.
Proof.
  intros p X Hp Hp2.
  set (m := Z.to_nat p).
  assert (Hm_pos : (0 < m)%nat) by (unfold m; lia).
  assert (Hm_Z : Z.of_nat m = p) by (unfold m; lia).
  assert (Hperiod : forall a,
    Zsum_nat (fun k => qleg p (Z.of_nat (S (a + k)))) m = 0%Z).
  { intros a.
    assert (Hshift : forall N,
      Zsum_nat (fun k => qleg p (Z.of_nat (S (a + k)))) N =
      Zsum_nat (fun k => qleg p (Z.of_nat (S ((a mod m) + k)))) N).
    { intros N. induction N as [| k IH]; [reflexivity |].
      cbn [Zsum_nat]; rewrite IH; f_equal.
      rewrite <- (qleg_mod p (Z.of_nat (S (a + k))) ltac:(lia)).
      rewrite <- (qleg_mod p (Z.of_nat (S (a mod m + k))) ltac:(lia)).
      f_equal.
      rewrite <- Hm_Z, <- !Nat2Z.inj_mod. f_equal.
      replace (S (a + k))%nat with (a + S k)%nat by lia.
      replace (S (a mod m + k))%nat with (a mod m + S k)%nat by lia.
      rewrite Nat.Div0.add_mod_idemp_l; reflexivity. }
    (* Easier: split at m - (a mod m) and re-join *)
    rewrite Hshift.
    set (r := (a mod m)%nat).
    assert (Hr : (r < m)%nat) by (unfold r; apply Nat.mod_upper_bound; lia).
    replace m with ((m - r) + r)%nat at 1 by lia.
    rewrite Zsum_nat_add.
    assert (H1 : Zsum_nat (fun k => qleg p (Z.of_nat (S (r + k)))) (m - r) =
                 Zsum_nat (fun k => qleg p (Z.of_nat (S (r + k)))) (m - r)) by reflexivity.
    assert (H2 : Zsum_nat (fun k => qleg p (Z.of_nat (S (r + (m - r + k))))) r =
                 Zsum_nat (fun k => qleg p (Z.of_nat (S k))) r).
    { induction r as [| k IH]; [reflexivity |].
      (* Note: do not induct on r since r is fixed; induct on a generic N *)
      clear H1.
      assert (Hgen : forall N,
        Zsum_nat (fun j => qleg p (Z.of_nat (S (S k + (m - S k + j))))) N =
        Zsum_nat (fun j => qleg p (Z.of_nat (S j))) N).
      { intros N; induction N as [| j IHj]; [reflexivity |].
        cbn [Zsum_nat]; rewrite IHj; f_equal.
        rewrite <- (qleg_mod p (Z.of_nat (S (S k + (m - S k + j)))) ltac:(lia)).
        rewrite <- (qleg_mod p (Z.of_nat (S j)) ltac:(lia)).
        f_equal. rewrite <- Hm_Z, <- !Nat2Z.inj_mod. f_equal.
        replace (S (S k + (m - S k + j)))%nat with (S j + 1 * m)%nat by lia.
        rewrite Nat.Div0.mod_add; reflexivity. }
      apply Hgen. }
    rewrite H2.
    assert (Hfull : Zsum_nat (fun k => qleg p (Z.of_nat (S k))) m =
                    (Zsum_nat (fun k => qleg p (Z.of_nat (S k))) r +
                     Zsum_nat (fun k => qleg p (Z.of_nat (S (r + k)))) (m - r))%Z).
    { replace m with (r + (m - r))%nat at 1 by lia. apply Zsum_nat_add. }
    pose proof (qleg_all_odd_prime_period_sum_zero p Hp Hp2) as Hz.
    fold m in Hz. lia. }
  assert (Hblocks : forall q,
    Zsum_nat (fun k => qleg p (Z.of_nat (S k))) (q * m)%nat = 0%Z).
  { induction q as [| q' IH]; [reflexivity |].
    replace (S q' * m)%nat with (q' * m + m)%nat by lia.
    rewrite Zsum_nat_add, IH, Hperiod; lia. }
  assert (Hrem : forall a r,
    (Z.abs (Zsum_nat (fun k => qleg p (Z.of_nat (S (a + k)))) r) <= Z.of_nat r)%Z).
  { intros a r. induction r as [| r' IH]; [cbn [Zsum_nat Z.of_nat]; lia |].
    cbn [Zsum_nat].
    pose proof (qleg_range p (Z.of_nat (S (a + r')))) as Hrng.
    lia. }
  pose proof (Nat.div_mod X m ltac:(lia)) as Hdm.
  assert (Hmod_lt : (X mod m < m)%nat) by (apply Nat.mod_upper_bound; lia).
  rewrite Hdm, Nat.mul_comm, Zsum_nat_add, Hblocks, Z.add_0_l.
  pose proof (Hrem (Nat.div X m * m)%nat (Nat.modulo X m)) as Hrb.
  lia.
Qed.
