(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13f_KuttakaCoprimeLiftLine.v — Pure-Kuttaka Coprime Factor-Stripping,
 *   CRT Lifting, Modular Inversion, and Euclidean Step Helpers (Pure [N*] Foundation).
 *
 *  Zero [P*] imports, zero [Reals], zero prime sieve:
 *    - Constructive Kuttaka Bezout coprimality equivalence ([kuttaka_bezout_nat_gcd_1_iff])
 *    - Pure-Kuttaka factor-stripping & CRT coprime lifting
 *      ([kuttaka_strip_common], [kuttaka_coprime_part], [kuttaka_coprime_lift])
 *    - Modular inverse ([nat_mod_inv], [nat_mod_inv_spec]) via [N13a.kuttaka_mod_inv]
 *    - Modular gcd & Euclidean division step helpers ([Z_gcd_mod_l], [nat_gcd_mod_l],
 *      [nat_mod_divide], [gcd_1_add_mul_r], [nat_div_unique_local], [div_succ_mod_cases]).
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Lia.
From SBP Require Import N13a_KuttakaSolverLine.

Lemma nat_divide_iff_Zdivide : forall a b : nat,
  Nat.divide a b <-> (Z.of_nat a | Z.of_nat b)%Z.
Proof.
  intros a b. split.
  - intros [k ->]. exists (Z.of_nat k). rewrite Nat2Z.inj_mul. reflexivity.
  - intros [k Hk].
    destruct (Nat.eq_dec a 0%nat) as [-> | Ha].
    + exists 0%nat. rewrite Nat.mul_0_r.
      change (Z.of_nat 0) with 0%Z in Hk.
      rewrite Z.mul_0_r in Hk. lia.
    + destruct (Nat.eq_dec b 0%nat) as [-> | Hb].
      * exists 0%nat. reflexivity.
      * assert (Hk_nn : (0 <= k)%Z).
        { destruct (Z.le_gt_cases 0%Z k) as [Hnn | Hneg]; [exact Hnn | exfalso].
          pose proof (Z.mul_nonneg_nonneg (- k) (Z.of_nat a) ltac:(lia) ltac:(lia)) as Hmn.
          replace ((- k) * Z.of_nat a)%Z with (- (k * Z.of_nat a))%Z in Hmn by ring.
          lia. }
        exists (Z.to_nat k).
        apply Nat2Z.inj. rewrite Nat2Z.inj_mul, Z2Nat.id by exact Hk_nn. exact Hk.
Qed.

Lemma nat_gcd_eq_Z_to_nat : forall a b : nat,
  Nat.gcd a b = Z.to_nat (Z.gcd (Z.of_nat a) (Z.of_nat b)).
Proof.
  intros a b.
  pose proof (Z.gcd_nonneg (Z.of_nat a) (Z.of_nat b)) as Hgnn.
  apply Nat.divide_antisym.
  - apply (proj2 (nat_divide_iff_Zdivide _ _)).
    rewrite Z2Nat.id by exact Hgnn.
    apply Z.gcd_greatest; apply nat_divide_iff_Zdivide;
      [apply Nat.gcd_divide_l | apply Nat.gcd_divide_r].
  - apply Nat.gcd_greatest; apply nat_divide_iff_Zdivide;
      rewrite Z2Nat.id by exact Hgnn;
      [apply Z.gcd_divide_l | apply Z.gcd_divide_r].
Qed.

Lemma nat_gcd_1_iff_Z : forall a b : nat,
  Nat.gcd a b = 1%nat <-> Z.gcd (Z.of_nat a) (Z.of_nat b) = 1%Z.
Proof.
  intros a b. rewrite nat_gcd_eq_Z_to_nat.
  pose proof (Z.gcd_nonneg (Z.of_nat a) (Z.of_nat b)) as Hnn.
  split; intro H.
  - apply (f_equal Z.of_nat) in H. rewrite Z2Nat.id in H by exact Hnn. exact H.
  - rewrite H. reflexivity.
Qed.

Lemma nat_gcd_add_r : forall a b : nat,
  Nat.gcd (a + b)%nat b = Nat.gcd a b.
Proof.
  intros a b. apply Nat.divide_antisym.
  - apply Nat.gcd_greatest; [| apply Nat.gcd_divide_r].
    destruct (Nat.gcd_divide_l (a + b)%nat b) as [k1 Hk1].
    destruct (Nat.gcd_divide_r (a + b)%nat b) as [k2 Hk2].
    exists (k1 - k2)%nat. rewrite Nat.mul_sub_distr_r. lia.
  - apply Nat.gcd_greatest; [| apply Nat.gcd_divide_r].
    destruct (Nat.gcd_divide_l a b) as [k1 Hk1].
    destruct (Nat.gcd_divide_r a b) as [k2 Hk2].
    exists (k1 + k2)%nat. rewrite Nat.mul_add_distr_r. lia.
Qed.

Lemma nat_gcd_1_l : forall n : nat, Nat.gcd 1%nat n = 1%nat.
Proof.
  intro n. destruct (Nat.gcd_divide_l 1%nat n) as [k Hk].
  destruct k as [| [| k']]; cbn [Nat.mul] in Hk; lia.
Qed.

Lemma nat_gcd_1_r : forall n : nat, Nat.gcd n 1%nat = 1%nat.
Proof.
  intro n. rewrite Nat.gcd_comm. apply nat_gcd_1_l.
Qed.

Lemma Z_gcd_mod_l : forall a q : Z,
  (0 < q)%Z -> Z.gcd (a mod q)%Z q = Z.gcd a q.
Proof.
  intros a q Hq.
  assert (Hsym : (Z.gcd (a mod q)%Z q = Z.gcd a q \/ Z.gcd (a mod q)%Z q = - Z.gcd a q)%Z).
  { apply Z.divide_antisym; apply Z.gcd_greatest; try apply Z.gcd_divide_r.
    - pose proof (Z.div_mod a q ltac:(lia)) as Hdm.
      assert (Hadd : (Z.gcd (a mod q)%Z q | q * (a / q) + a mod q)%Z)
        by (apply Z.divide_add_r; [apply Z.divide_mul_l, Z.gcd_divide_r | apply Z.gcd_divide_l]).
      rewrite <- Hdm in Hadd. exact Hadd.
    - pose proof (Z.div_mod a q ltac:(lia)) as Hdm.
      assert (Hsub : (Z.gcd a q | a - q * (a / q))%Z)
        by (apply Z.divide_sub_r; [apply Z.gcd_divide_l | apply Z.divide_mul_l, Z.gcd_divide_r]).
      replace (a mod q)%Z with (a - q * (a / q))%Z by lia. exact Hsub. }
  pose proof (Z.gcd_nonneg (a mod q)%Z q) as H1.
  pose proof (Z.gcd_nonneg a q) as H2.
  lia.
Qed.

Lemma nat_gcd_mod_l : forall a f : nat,
  (1 <= f)%nat -> Nat.gcd (a mod f)%nat f = Nat.gcd a f.
Proof.
  intros a f Hf. rewrite !nat_gcd_eq_Z_to_nat, Nat2Z.inj_mod.
  rewrite Z_gcd_mod_l by lia. reflexivity.
Qed.

Lemma gcd_1_add_mul_r : forall k M : nat,
  Nat.gcd (1 + k * M)%nat M = 1%nat.
Proof.
  induction k as [| k' IH]; intro M.
  - replace (1 + 0 * M)%nat with 1%nat by lia. apply nat_gcd_1_l.
  - replace (1 + S k' * M)%nat with ((1 + k' * M) + M)%nat by lia.
    rewrite nat_gcd_add_r. exact (IH M).
Qed.

(** Pure Kuttaka Bezout equivalence for natural-number coprimality. *)
Theorem kuttaka_bezout_nat_gcd_1_iff : forall a b : nat,
  Nat.gcd a b = 1%nat <-> exists u v : Z, (u * Z.of_nat a + v * Z.of_nat b = 1)%Z.
Proof.
  intros a b. split.
  - intro Hg.
    apply nat_gcd_1_iff_Z in Hg.
    rewrite <- (kuttaka_gcd_z_eq (Z.of_nat a) (Z.of_nat b)) in Hg.
    exact (kuttaka_bezout_coprime_z (Z.of_nat a) (Z.of_nat b) Hg).
  - intros [u [v Huv]].
    apply nat_gcd_1_iff_Z.
    set (g := Z.gcd (Z.of_nat a) (Z.of_nat b)).
    assert (Hgnn : (0 <= g)%Z) by (unfold g; apply Z.gcd_nonneg).
    assert (Hg1 : (g | 1)%Z).
    { rewrite <- Huv. apply Z.divide_add_r.
      - apply Z.divide_mul_r. unfold g; apply Z.gcd_divide_l.
      - apply Z.divide_mul_r. unfold g; apply Z.gcd_divide_r. }
    apply Z.divide_1_r in Hg1. lia.
Qed.

Lemma Z_mod_eq_1_bezout : forall a q : Z,
  (0 < q)%Z ->
  (a mod q = 1 mod q)%Z ->
  exists u v : Z, (u * a + v * q = 1)%Z.
Proof.
  intros a q Hq Hm.
  pose proof (Z.div_mod a q ltac:(lia)) as Ha.
  pose proof (Z.div_mod 1 q ltac:(lia)) as H1.
  exists 1%Z, (1 / q - a / q)%Z.
  replace ((1 / q - a / q) * q)%Z with (q * (1 / q) - q * (a / q))%Z by ring.
  lia.
Qed.

Lemma nat_gcd_1_mul_iff : forall a b m : nat,
  Nat.gcd (a * b)%nat m = 1%nat <-> Nat.gcd a m = 1%nat /\ Nat.gcd b m = 1%nat.
Proof.
  intros a b m.
  rewrite !kuttaka_bezout_nat_gcd_1_iff. split.
  - intros [u [v Huv]]. split.
    + exists (u * Z.of_nat b)%Z, v.
      rewrite Nat2Z.inj_mul in Huv.
      replace (u * Z.of_nat b * Z.of_nat a)%Z with (u * (Z.of_nat a * Z.of_nat b))%Z by ring.
      exact Huv.
    + exists (u * Z.of_nat a)%Z, v.
      rewrite Nat2Z.inj_mul in Huv.
      replace (u * Z.of_nat a * Z.of_nat b)%Z with (u * (Z.of_nat a * Z.of_nat b))%Z by ring.
      exact Huv.
  - intros [[u1 [v1 H1]] [u2 [v2 H2]]].
    exists (u1 * u2)%Z, (u1 * Z.of_nat a * v2 + v1 * u2 * Z.of_nat b + v1 * v2 * Z.of_nat m)%Z.
    rewrite Nat2Z.inj_mul.
    replace (u1 * u2 * (Z.of_nat a * Z.of_nat b) +
             (u1 * Z.of_nat a * v2 + v1 * u2 * Z.of_nat b + v1 * v2 * Z.of_nat m) * Z.of_nat m)%Z
      with ((u1 * Z.of_nat a + v1 * Z.of_nat m) * (u2 * Z.of_nat b + v2 * Z.of_nat m))%Z by ring.
    rewrite H1, H2. reflexivity.
Qed.

Lemma nat_gcd_1_divide_r : forall u f M : nat,
  Nat.gcd u M = 1%nat -> Nat.divide f M -> Nat.gcd u f = 1%nat.
Proof.
  intros u f M Hu [k Hk].
  rewrite Hk, Nat.gcd_comm in Hu.
  apply (proj1 (nat_gcd_1_mul_iff k f u)) in Hu as [_ Hfu].
  rewrite Nat.gcd_comm. exact Hfu.
Qed.

(** Constructive factor-stripping via [N13a.kuttaka_gcd_z]: removes every common
    factor with [f] from [r] without any prime sieve or trial division. *)
Fixpoint kuttaka_strip_common (fuel r f : nat) : nat :=
  match fuel with
  | O => r
  | S fuel' =>
      let g := Z.to_nat (kuttaka_gcd_z (Z.of_nat r) (Z.of_nat f)) in
      if Nat.eqb g 1%nat then r
      else kuttaka_strip_common fuel' (r / g)%nat f
  end.

Definition kuttaka_coprime_part (f M : nat) : nat :=
  kuttaka_strip_common M M f.

Definition kuttaka_coprime_lift (n f M : nat) : nat :=
  let M_cop := kuttaka_coprime_part f M in
  let u := kuttaka_mod_inv (Z.of_nat M_cop) (Z.of_nat f) in
  let t := (((1 - Z.of_nat n) * u) mod Z.of_nat M_cop)%Z in
  (n + f * Z.to_nat t)%nat.

Lemma kuttaka_strip_common_spec : forall fuel r f : nat,
  (1 <= r)%nat ->
  (1 <= f)%nat ->
  (r <= S fuel)%nat ->
  let c := kuttaka_strip_common fuel r f in
  (1 <= c)%nat /\
  Nat.gcd c f = 1%nat /\
  (forall m : nat, Nat.gcd m f = 1%nat -> Nat.gcd m c = 1%nat -> Nat.gcd m r = 1%nat).
Proof.
  induction fuel as [| fuel' IH]; intros r f Hr Hf Hle; cbn [kuttaka_strip_common].
  - assert (Hr1 : r = 1%nat) by lia. subst r.
    split; [lia | split; [apply nat_gcd_1_l | intros m _ _; apply nat_gcd_1_r]].
  - set (g := Z.to_nat (kuttaka_gcd_z (Z.of_nat r) (Z.of_nat f))).
    assert (Hg_gcd : g = Nat.gcd r f).
    { unfold g. rewrite kuttaka_gcd_z_eq, <- nat_gcd_eq_Z_to_nat. reflexivity. }
    destruct (Nat.eqb_spec g 1%nat) as [Hg1 | Hgne].
    + rewrite Hg1 in Hg_gcd.
      split; [exact Hr | split; [symmetry; exact Hg_gcd | intros m _ Hm; exact Hm]].
    + assert (Hg_pos : (1 <= g)%nat).
      { destruct (Nat.eq_dec g 0%nat) as [Hg0 |]; [| lia].
        rewrite Hg0 in Hg_gcd. symmetry in Hg_gcd.
        pose proof (proj1 (Nat.gcd_eq_0 r f) Hg_gcd) as [Hr0 _]. lia. }
      assert (Hg2 : (2 <= g)%nat) by lia.
      assert (Hgr : Nat.divide g r) by (rewrite Hg_gcd; apply Nat.gcd_divide_l).
      destruct Hgr as [q Hq].
      assert (Hq_pos : (1 <= q)%nat) by (destruct q; [rewrite Nat.mul_0_l in Hq; lia | lia]).
      assert (Hdiv_eq : (r / g)%nat = q) by (rewrite Hq; apply Nat.div_mul; lia).
      assert (Hgq : r = (g * q)%nat) by (rewrite Hq, Nat.mul_comm; reflexivity).
      assert (Hq_le : (q <= S fuel')%nat).
      { destruct g as [| [| g']]; [lia | lia |]. cbn [Nat.mul] in Hgq. lia. }
      rewrite Hdiv_eq.
      destruct (IH q f Hq_pos Hf Hq_le) as [Hc1 [Hcf Hlift]].
      split; [exact Hc1 | split; [exact Hcf |]].
      intros m Hmf Hmc.
      pose proof (Hlift m Hmf Hmc) as Hmq.
      assert (Hmg : Nat.gcd m g = 1%nat).
      { apply (nat_gcd_1_divide_r m g f Hmf).
        rewrite Hg_gcd. apply Nat.gcd_divide_r. }
      rewrite Hq, Nat.gcd_comm.
      apply (proj2 (nat_gcd_1_mul_iff q g m)).
      split; rewrite Nat.gcd_comm; assumption.
Qed.

Theorem kuttaka_coprime_lift_mod : forall n f M : nat,
  (1 <= f)%nat ->
  (kuttaka_coprime_lift n f M mod f = n mod f)%nat.
Proof.
  intros n f M Hf. unfold kuttaka_coprime_lift.
  rewrite Nat.mul_comm. apply Nat.Div0.mod_add.
Qed.

Theorem kuttaka_coprime_lift_gcd : forall n f M : nat,
  (1 <= f)%nat ->
  (1 <= M)%nat ->
  Nat.gcd n f = 1%nat ->
  Nat.gcd (kuttaka_coprime_lift n f M) M = 1%nat.
Proof.
  intros n f M Hf HM Hgnf.
  destruct (kuttaka_strip_common_spec M M f HM Hf ltac:(lia)) as [HMcop1 [HMcop_f Hlift_M]].
  set (M_cop := kuttaka_strip_common M M f) in *.
  apply Hlift_M.
  - unfold kuttaka_coprime_lift, kuttaka_coprime_part; cbv zeta; fold M_cop.
    apply (proj1 (kuttaka_bezout_nat_gcd_1_iff n f)) in Hgnf as [u0 [v0 Huv0]].
    apply (proj2 (kuttaka_bezout_nat_gcd_1_iff _ f)).
    set (K := Z.to_nat (((1 - Z.of_nat n) * kuttaka_mod_inv (Z.of_nat M_cop) (Z.of_nat f)) mod Z.of_nat M_cop)%Z).
    exists u0, (v0 - u0 * Z.of_nat K)%Z.
    rewrite Nat2Z.inj_add, Nat2Z.inj_mul.
    replace (u0 * (Z.of_nat n + Z.of_nat f * Z.of_nat K) + (v0 - u0 * Z.of_nat K) * Z.of_nat f)%Z
      with (u0 * Z.of_nat n + v0 * Z.of_nat f)%Z by ring.
    exact Huv0.
  - unfold kuttaka_coprime_lift, kuttaka_coprime_part; cbv zeta; fold M_cop.
    set (u := kuttaka_mod_inv (Z.of_nat M_cop) (Z.of_nat f)).
    set (t := (((1 - Z.of_nat n) * u) mod Z.of_nat M_cop)%Z).
    assert (HMcop_Z : (0 < Z.of_nat M_cop)%Z) by lia.
    assert (Ht_nn : (0 <= t)%Z).
    { unfold t. destruct (Z.mod_pos_bound ((1 - Z.of_nat n) * u) (Z.of_nat M_cop) HMcop_Z) as [Hnn _]. exact Hnn. }
    assert (Hfu_gcd : Z.gcd (Z.of_nat f) (Z.of_nat M_cop) = 1%Z)
      by (apply (proj1 (nat_gcd_1_iff_Z f M_cop)); rewrite Nat.gcd_comm; exact HMcop_f).
    pose proof (kuttaka_mod_inv_spec (Z.of_nat M_cop) (Z.of_nat f) HMcop_Z Hfu_gcd) as Hu.
    fold u in Hu.
    pose proof (Z.div_mod (Z.of_nat f * u) (Z.of_nat M_cop) ltac:(lia)) as Hdm1.
    pose proof (Z.div_mod 1 (Z.of_nat M_cop) ltac:(lia)) as Hdm_one.
    pose proof (Z.div_mod ((1 - Z.of_nat n) * u) (Z.of_nat M_cop) ltac:(lia)) as Hdm2.
    set (k1 := (Z.of_nat f * u / Z.of_nat M_cop - 1 / Z.of_nat M_cop)%Z).
    set (q2 := (((1 - Z.of_nat n) * u) / Z.of_nat M_cop)%Z).
    assert (Hfu1 : (Z.of_nat f * u = 1 + k1 * Z.of_nat M_cop)%Z).
    { unfold k1.
      replace ((Z.of_nat f * u / Z.of_nat M_cop - 1 / Z.of_nat M_cop) * Z.of_nat M_cop)%Z
        with (Z.of_nat M_cop * (Z.of_nat f * u / Z.of_nat M_cop) -
              Z.of_nat M_cop * (1 / Z.of_nat M_cop))%Z by ring.
      lia. }
    assert (Ht_eq : (t = (1 - Z.of_nat n) * u - q2 * Z.of_nat M_cop)%Z).
    { replace (q2 * Z.of_nat M_cop)%Z with (Z.of_nat M_cop * q2)%Z by ring.
      unfold t, q2. lia. }
    assert (Hcongr1 : (Z.of_nat (n + f * Z.to_nat t)%nat mod Z.of_nat M_cop = 1 mod Z.of_nat M_cop)%Z).
    { rewrite Nat2Z.inj_add, Nat2Z.inj_mul, Z2Nat.id by exact Ht_nn.
      rewrite Ht_eq.
      replace (Z.of_nat n + Z.of_nat f * ((1 - Z.of_nat n) * u - q2 * Z.of_nat M_cop))%Z
        with (Z.of_nat n + (1 - Z.of_nat n) * (Z.of_nat f * u) - Z.of_nat f * q2 * Z.of_nat M_cop)%Z by ring.
      rewrite Hfu1.
      replace (Z.of_nat n + (1 - Z.of_nat n) * (1 + k1 * Z.of_nat M_cop) - Z.of_nat f * q2 * Z.of_nat M_cop)%Z
        with (1 + ((1 - Z.of_nat n) * k1 - Z.of_nat f * q2) * Z.of_nat M_cop)%Z by ring.
      rewrite Z.mod_add by lia. reflexivity. }
    destruct (Z_mod_eq_1_bezout _ _ HMcop_Z Hcongr1) as [a [b Hab]].
    apply (proj2 (kuttaka_bezout_nat_gcd_1_iff _ M_cop)).
    exists a, b. exact Hab.
Qed.

Definition nat_mod_inv (M v : nat) : nat :=
  Z.to_nat (kuttaka_mod_inv (Z.of_nat M) (Z.of_nat v)).

Lemma nat_mod_inv_spec : forall M v : nat,
  (1 <= M)%nat ->
  Nat.gcd v M = 1%nat ->
  ((v * nat_mod_inv M v) mod M = 1 mod M)%nat /\
  Nat.gcd (nat_mod_inv M v) M = 1%nat.
Proof.
  intros M v HM Hgv.
  assert (HM_Z : (0 < Z.of_nat M)%Z) by lia.
  pose proof (kuttaka_mod_inv_spec (Z.of_nat M) (Z.of_nat v) HM_Z
                (proj1 (nat_gcd_1_iff_Z v M) Hgv)) as Hspec.
  assert (Hinv_nn : (0 <= kuttaka_mod_inv (Z.of_nat M) (Z.of_nat v))%Z).
  { unfold kuttaka_mod_inv.
    match goal with
    | |- (0 <= ?X mod ?Q)%Z => destruct (Z.mod_pos_bound X Q HM_Z) as [Hnn _]; exact Hnn
    end. }
  assert (Hmod : ((v * nat_mod_inv M v) mod M = 1 mod M)%nat).
  { apply Nat2Z.inj.
    rewrite !Nat2Z.inj_mod, Nat2Z.inj_mul.
    unfold nat_mod_inv. rewrite Z2Nat.id by exact Hinv_nn.
    exact Hspec. }
  split; [exact Hmod |].
  destruct (Z_mod_eq_1_bezout _ _ HM_Z Hspec) as [a [b Hab]].
  apply (proj2 (kuttaka_bezout_nat_gcd_1_iff (nat_mod_inv M v) M)).
  exists (a * Z.of_nat v)%Z, b.
  unfold nat_mod_inv. rewrite Z2Nat.id by exact Hinv_nn.
  replace (a * Z.of_nat v * kuttaka_mod_inv (Z.of_nat M) (Z.of_nat v) + b * Z.of_nat M)%Z
    with (a * (Z.of_nat v * kuttaka_mod_inv (Z.of_nat M) (Z.of_nat v)) + b * Z.of_nat M)%Z by ring.
  exact Hab.
Qed.

Lemma nat_mod_divide : forall a d M : nat,
  (1 <= d)%nat -> (1 <= M)%nat -> Nat.divide d M ->
  ((a mod M) mod d = a mod d)%nat.
Proof.
  intros a d M Hd HM [k ->].
  pose proof (Nat.div_mod a (k * d)%nat ltac:(lia)) as Hdm.
  rewrite Hdm at 2.
  replace (k * d * (a / (k * d)) + a mod (k * d))%nat
    with (a mod (k * d) + (k * (a / (k * d))) * d)%nat
    by (rewrite Nat.add_comm; f_equal; rewrite <- !Nat.mul_assoc; f_equal; apply Nat.mul_comm).
  rewrite Nat.Div0.mod_add. reflexivity.
Qed.

Lemma nat_div_unique_local : forall a b q r : nat,
  (r < b)%nat -> a = (b * q + r)%nat -> (a / b = q)%nat.
Proof.
  intros a b q r Hr ->.
  rewrite Nat.add_comm, Nat.mul_comm, Nat.div_add by lia.
  rewrite Nat.div_small by exact Hr. lia.
Qed.

Lemma div_succ_mod_cases : forall p k : nat,
  (2 <= p)%nat ->
  (((S k) mod p <> 0)%nat -> ((S k) / p = k / p)%nat) /\
  (((S k) mod p = 0)%nat -> (1 <= (S k) / p)%nat /\ S k = (p * ((S k) / p))%nat /\ ((S k) / p = S (k / p))%nat).
Proof.
  intros p k Hp. split.
  - intro Hnz.
    pose proof (Nat.div_mod (S k) p ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound (S k) p ltac:(lia)) as Hub.
    symmetry. apply (nat_div_unique_local k p ((S k) / p)%nat (((S k) mod p) - 1)%nat ltac:(lia) ltac:(lia)).
  - intro Hz.
    pose proof (Nat.div_mod (S k) p ltac:(lia)) as Hdm.
    assert (Hq : S k = (p * ((S k) / p))%nat) by lia.
    assert (Hq1 : (1 <= (S k) / p)%nat)
      by (destruct ((S k) / p)%nat; [rewrite Nat.mul_0_r in Hq; lia | lia]).
    assert (Hk : k = (p * ((S k) / p - 1) + (p - 1))%nat).
    { replace (p * ((S k) / p))%nat with (p * (((S k) / p - 1) + 1))%nat in Hq by (f_equal; lia).
      rewrite Nat.mul_add_distr_l, Nat.mul_1_r in Hq. lia. }
    pose proof (nat_div_unique_local k p ((S k) / p - 1)%nat (p - 1)%nat ltac:(lia) Hk) as Hkp.
    split; [exact Hq1 | split; [exact Hq | lia]].
Qed.
