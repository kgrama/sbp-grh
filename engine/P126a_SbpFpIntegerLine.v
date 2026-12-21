(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126a_SbpFpIntegerLine.v — SBP XOR+CLZ Word Matching, Signed Integer
 *   Line Translation, Balanced Odd-Prime Field Encoding & Setoid [res_eq].
 *
 *  Uses [P96d_CFChainSelect.clz_aux] and [P85s_HeterodyneSum.xor_prefix_gap]
 *  directly for word matching (no ad-hoc matching helpers).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Setoid Morphisms Lia.
From SBP Require Import P00_NumberLine P00C_Integers
                        N01_SignMirrorLine N04_GrayLine N06_RebaseLine N07_ComplexLine
                        N13_SignedCFLine N13a_KuttakaSolverLine
                        N19_ResidueModLine
                        P85s_HeterodyneSum P96d_CFChainSelect.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. SETOID CONGRUENCE FOR [res_eq] & PRIME PARITY                          *)
(** ========================================================================= *)

#[export] Instance res_eq_equiv (p : Z) : Equivalence (res_eq p).
Proof.
  split.
  - intro x. apply res_eq_refl.
  - intros x y. apply res_eq_sym.
  - intros x y z H1 H2. unfold res_eq in *. congruence.
Qed.

#[export] Instance res_eq_add_proper (p : Z) :
  Proper (res_eq p ==> res_eq p ==> res_eq p) Z.add.
Proof.
  intros a b Hab c d Hcd; unfold res_eq, res_red in *.
  rewrite Zplus_mod, Hab, Hcd, <- Zplus_mod. reflexivity.
Qed.

#[export] Instance res_eq_sub_proper (p : Z) :
  Proper (res_eq p ==> res_eq p ==> res_eq p) Z.sub.
Proof.
  intros a b Hab c d Hcd; unfold res_eq, res_red in *.
  rewrite Zminus_mod, Hab, Hcd, <- Zminus_mod. reflexivity.
Qed.

#[export] Instance res_eq_mul_proper (p : Z) :
  Proper (res_eq p ==> res_eq p ==> res_eq p) Z.mul.
Proof.
  intros a b Hab c d Hcd; unfold res_eq, res_red in *.
  rewrite Zmult_mod, Hab, Hcd, <- Zmult_mod. reflexivity.
Qed.

#[export] Instance res_eq_opp_proper (p : Z) :
  Proper (res_eq p ==> res_eq p) Z.opp.
Proof.
  intros a b Hab.
  replace (- a) with (0 - a) by ring.
  replace (- b) with (0 - b) by ring.
  rewrite Hab. reflexivity.
Qed.

Lemma prime_odd : forall p, Z.prime p -> 2 < p -> Z.odd p = true.
Proof.
  intros p [_ Hrel] Hp2.
  destruct (Z.odd p) eqn:Ho; [reflexivity | exfalso].
  assert (Hev : Z.even p = true) by (rewrite <- Z.negb_odd, Ho; reflexivity).
  apply Z.even_spec in Hev as [q Hq].
  apply (Hrel 2 ltac:(lia)). exists q. lia.
Qed.

Lemma prime_mod_mul_zero : forall p a b,
  Z.prime p -> (a * b) mod p = 0 -> a mod p = 0 \/ b mod p = 0.
Proof.
  intros p a b Hp Hab.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  apply Z.mod_divide in Hab; [| lia].
  destruct (proj1 (Z.divide_prime_mul a b p Hp) Hab) as [Ha | Hb];
    [left | right]; apply Z.mod_divide; [lia | exact Ha | lia | exact Hb].
Qed.

Lemma prime_mod_cancel_l : forall p a x y,
  Z.prime p -> a mod p <> 0 -> res_eq p (a * x) (a * y) -> res_eq p x y.
Proof.
  intros p a x y Hp Ha Hxy. pose proof (Z.prime_ge_2 p Hp).
  apply (res_unit_cancel p a x y ltac:(lia)); [| exact Hxy].
  unfold res_unit. rewrite Z.gcd_comm.
  exact (Z.coprime_prime_l p a Hp (fun Hd => Ha (proj2 (Z.mod_divide a p ltac:(lia)) Hd))).
Qed.

Lemma res_eq_zero_iff_mod : forall p a, res_eq p a 0 <-> a mod p = 0.
Proof. intros p a. unfold res_eq, res_red. rewrite Zmod_0_l. tauto. Qed.

(** ========================================================================= *)
(** 2. SBP XOR + CLZ MATCHING BRIDGE (P85s_HeterodyneSum, P96d_CFChainSelect) *)
(** ========================================================================= *)

Lemma clz_aux_0 : forall W : nat, clz_aux W 0 = Z.of_nat W.
Proof.
  induction W as [| W' IH]; [reflexivity |].
  change (clz_aux (S W') 0) with (if Z.testbit 0 (Z.of_nat W') then 0 else 1 + clz_aux W' 0).
  rewrite Z.testbit_0_l, IH, Nat2Z.inj_succ. lia.
Qed.

Theorem sbp_xor_clz_match_iff : forall (W : nat) a b,
  0 <= a < 2 ^ Z.of_nat W -> 0 <= b < 2 ^ Z.of_nat W ->
  (clz_aux W (Z.lxor a b) = Z.of_nat W <-> a = b).
Proof.
  intros W a b Ha Hb. split.
  - intro Hclz. destruct (Z.eq_dec (Z.lxor a b) 0) as [Hz | Hnz].
    + exact (proj1 (Z.lxor_eq_0_iff a b) Hz).
    + exfalso. assert (Hxrng : 0 <= Z.lxor a b < 2 ^ Z.of_nat W) by (apply lxor_lt_pow2; lia).
      rewrite (clz_aux_spec W (Z.lxor a b) ltac:(lia)) in Hclz.
      pose proof (Z.log2_nonneg (Z.lxor a b)). lia.
  - intros ->. rewrite Z.lxor_nilpotent. apply clz_aux_0.
Qed.

Theorem sbp_xor_clz_match_bool : forall (W : nat) a b,
  0 <= a < 2 ^ Z.of_nat W -> 0 <= b < 2 ^ Z.of_nat W ->
  (clz_aux W (Z.lxor a b) =? Z.of_nat W) = (a =? b).
Proof.
  intros W a b Ha Hb.
  destruct (Z.eqb_spec (clz_aux W (Z.lxor a b)) (Z.of_nat W)), (Z.eqb_spec a b);
    try reflexivity; exfalso;
    [exact (n (proj1 (sbp_xor_clz_match_iff W a b Ha Hb) e))
    | exact (n (proj2 (sbp_xor_clz_match_iff W a b Ha Hb) e))].
Qed.

Theorem sbp_xor_clz_neg_antimatch : forall (W : nat) c,
  (3 <= W)%nat ->
  let half := 2 ^ (Z.of_nat W - 1) in
  (is_finite_neg half c \/ is_finite_pos half c) ->
  Z.lxor c (sbp_neg half c) = Z.ones (Z.of_nat W) /\
  clz_aux W (Z.lxor c (sbp_neg half c)) = 0.
Proof.
  intros W c HW half Hfin.
  assert (Hfull : full half = 2 ^ Z.of_nat W).
  { unfold full, half. replace (Z.of_nat W) with (Z.succ (Z.of_nat W - 1)) at 2 by lia.
    rewrite Z.pow_succ_r by lia. ring. }
  assert (Hrng : 0 <= c < full half) by (destruct Hfin; unfold is_finite_neg, is_finite_pos, full in *; lia).
  assert (Hns : c <> c_zero /\ c <> c_nan half)
    by (destruct Hfin; unfold is_finite_neg, is_finite_pos, c_zero, c_nan, full in *; lia).
  assert (Hxor : Z.lxor c (sbp_neg half c) = Z.ones (Z.of_nat W)).
  { rewrite (sbp_neg_is_guarded_not (Z.of_nat W) half c ltac:(lia) eq_refl Hrng (proj1 Hns) (proj2 Hns)).
    unfold sbp_not. rewrite (Z.lxor_comm _ c), <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity. }
  split; [exact Hxor | rewrite Hxor].
  destruct W as [| W']; [lia |].
  change (clz_aux (S W') (Z.ones (Z.of_nat (S W'))))
    with (if Z.testbit (Z.ones (Z.of_nat (S W'))) (Z.of_nat W') then 0 else 1 + clz_aux W' (Z.ones (Z.of_nat (S W')))).
  rewrite Z.ones_spec_low by lia. reflexivity.
Qed.

Theorem sbp_xor_clz_prefix_gap : forall (W : nat) a b k,
  0 <= a < 2 ^ Z.of_nat W -> 0 <= b < 2 ^ Z.of_nat W ->
  0 <= k <= Z.of_nat W ->
  Z.of_nat W - k <= clz_aux W (Z.lxor a b) ->
  Z.abs (a - b) < 2 ^ k.
Proof.
  intros W a b k Ha Hb Hk Hclz.
  apply (xor_prefix_gap a b k (proj1 Ha) (proj1 Hb) (proj1 Hk)).
  destruct (Z.eq_dec (Z.lxor a b) 0) as [Hz | Hnz]; [rewrite Hz; apply Z.shiftr_0_l |].
  assert (Hxrng : 0 <= Z.lxor a b < 2 ^ Z.of_nat W) by (apply lxor_lt_pow2; lia).
  rewrite (clz_aux_spec W (Z.lxor a b) ltac:(lia)) in Hclz.
  rewrite Z.shiftr_div_pow2 by lia.
  apply Z.div_small; split; [lia | apply Z.log2_lt_pow2; lia].
Qed.

(** ========================================================================= *)
(** 3. SBP SIGNED INTEGER LINE TRANSLATION                                    *)
(** ========================================================================= *)

Definition sbp_z_to_code (W : nat) (k : Z) : Z :=
  if k =? 0 then c_zero else of_signed_int (2 ^ (Z.of_nat W - 1)) k.

Definition sbp_code_to_z (W : nat) (c : Z) : Z :=
  if clz_aux W (Z.lxor c c_zero) =? Z.of_nat W then 0
  else signed_int (2 ^ (Z.of_nat W - 1)) c.

Definition sbp_z_code_valid (W : nat) (c : Z) : Prop :=
  let h := 2 ^ (Z.of_nat W - 1) in
  c = c_zero \/ is_finite_neg h c \/ is_finite_pos h c.

Lemma sbp_sent_range : forall W : nat, (3 <= W)%nat ->
  let h := 2 ^ (Z.of_nat W - 1) in
  0 <= c_zero < 2 ^ Z.of_nat W /\
  0 <= c_pos_inf h < 2 ^ Z.of_nat W /\
  0 <= c_nan h < 2 ^ Z.of_nat W.
Proof.
  intros W HW h. pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh.
  pose proof (Fb_is_full_Hb (Z.of_nat W) ltac:(lia)) as Hf. unfold Hb, Fb in Hh, Hf. fold h in Hh, Hf.
  unfold c_zero, c_pos_inf, c_nan, full in *; lia.
Qed.

Lemma sbp_z_code_range : forall W c,
  (3 <= W)%nat -> sbp_z_code_valid W c -> 0 <= c < 2 ^ Z.of_nat W.
Proof.
  intros W c HW Hv. pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh.
  pose proof (Fb_is_full_Hb (Z.of_nat W) ltac:(lia)) as Hf. unfold Hb, Fb in Hh, Hf.
  destruct Hv as [-> | [Hn | Hp]]; unfold is_finite_neg, is_finite_pos, c_zero, full in *; lia.
Qed.

Theorem sbp_z_roundtrip : forall (W : nat) k,
  (3 <= W)%nat -> Z.abs k <= 2 ^ (Z.of_nat W - 1) - 2 ->
  sbp_z_code_valid W (sbp_z_to_code W k) /\ sbp_code_to_z W (sbp_z_to_code W k) = k.
Proof.
  intros W k HW Hk.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh.
  pose proof (Fb_is_full_Hb (Z.of_nat W) ltac:(lia)) as Hf. unfold Hb, Fb in Hh, Hf. fold h in Hh, Hf.
  pose proof (sbp_sent_range W HW) as [Hz _]. fold h in Hz.
  unfold sbp_z_to_code, sbp_code_to_z, sbp_z_code_valid. fold h.
  destruct (Z.eqb_spec k 0) as [-> | Hnz].
  - rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz Hz), Z.eqb_refl. auto.
  - destruct (Z.lt_ge_cases k 0);
      [destruct (signed_int_roundtrip_neg h k ltac:(lia)) as [Hfin Hrt]
      | destruct (signed_int_roundtrip_pos h k ltac:(lia)) as [Hfin Hrt]];
      (assert (Hrng : 0 <= of_signed_int h k < 2 ^ Z.of_nat W)
         by (unfold is_finite_neg, is_finite_pos, full in *; lia);
       assert (Hcnz : of_signed_int h k <> c_zero)
         by (unfold is_finite_neg, is_finite_pos, c_zero in *; lia);
       rewrite (sbp_xor_clz_match_bool W _ c_zero Hrng Hz), (proj2 (Z.eqb_neq _ _) Hcnz);
       auto).
Qed.

Theorem sbp_z_code_roundtrip : forall (W : nat) c,
  (3 <= W)%nat -> sbp_z_code_valid W c ->
  sbp_z_to_code W (sbp_code_to_z W c) = c /\
  Z.abs (sbp_code_to_z W c) <= 2 ^ (Z.of_nat W - 1) - 2.
Proof.
  intros W c HW Hv.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh. unfold Hb in Hh. fold h in Hh.
  pose proof (sbp_sent_range W HW) as [Hz _]. fold h in Hz.
  pose proof (sbp_z_code_range W c HW Hv) as Hc.
  unfold sbp_z_to_code, sbp_code_to_z. fold h.
  rewrite (sbp_xor_clz_match_bool W c c_zero Hc Hz).
  destruct Hv as [-> | [Hn | Hp]].
  - rewrite !Z.eqb_refl. split; [reflexivity | lia].
  - pose proof (proj1 (finite_neg_signed_range h c) Hn).
    unfold is_finite_neg, of_signed_int, signed_int, c_zero, full in *.
    destruct (Z.eqb_spec c 0); [lia |].
    destruct (Z.ltb_spec c h); [| lia].
    destruct (Z.eqb_spec (c - h) 0); [lia |].
    destruct (Z.ltb_spec (c - h) 0); lia.
  - pose proof (proj1 (finite_pos_signed_range h c) Hp).
    unfold is_finite_pos, of_signed_int, signed_int, c_zero, full in *.
    destruct (Z.eqb_spec c 0); [lia |].
    destruct (Z.ltb_spec c h); [lia |].
    destruct (Z.eqb_spec (c - h + 1) 0); [lia |].
    destruct (Z.ltb_spec (c - h + 1) 0); lia.
Qed.

Theorem sbp_z_valid_no_inf_nan : forall (W : nat) c,
  (3 <= W)%nat -> sbp_z_code_valid W c ->
  let h := 2 ^ (Z.of_nat W - 1) in
  c <> c_neg_inf /\ c <> c_pos_inf h /\ c <> c_nan h.
Proof.
  intros W c HW [-> | [Hn | Hp]] h; pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh; unfold Hb in Hh;
    unfold is_finite_neg, is_finite_pos, c_zero, c_neg_inf, c_pos_inf, c_nan, full in *; lia.
Qed.

Theorem sbp_z_neg_exact : forall (W : nat) k,
  (3 <= W)%nat -> Z.abs k <= 2 ^ (Z.of_nat W - 1) - 2 ->
  sbp_neg (2 ^ (Z.of_nat W - 1)) (sbp_z_to_code W k) = sbp_z_to_code W (- k).
Proof.
  intros W k HW Hk.
  set (h := 2 ^ (Z.of_nat W - 1)). pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh. unfold Hb in Hh. fold h in Hh.
  unfold sbp_z_to_code, sbp_neg, of_signed_int, c_zero, c_nan, full. fold h.
  destruct (Z.eqb_spec k 0) as [-> | Hnz]; [reflexivity |].
  destruct (Z.eqb_spec (- k) 0); [lia |].
  destruct (Z.ltb_spec k 0), (Z.ltb_spec (- k) 0); try lia;
    [destruct (Z.eqb_spec (k + h) 0); [lia |]; destruct (Z.eqb_spec (k + h) (2 * h - 1)); lia
    | destruct (Z.eqb_spec (k + h - 1) 0); [lia |]; destruct (Z.eqb_spec (k + h - 1) (2 * h - 1)); lia].
Qed.

Theorem sbp_z_not_sign_and_gray_1bit : forall (W : nat) k,
  (3 <= W)%nat -> k <> 0 -> Z.abs k <= 2 ^ (Z.of_nat W - 1) - 2 ->
  not_sign (Z.of_nat W) (sbp_z_to_code W k) = sbp_z_to_code W (- k) /\
  gray_encode (sbp_z_to_code W (- k)) = not_msb (Z.of_nat W) (gray_encode (sbp_z_to_code W k)).
Proof.
  intros W k HW Hnz Hk.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh.
  pose proof (Fb_is_full_Hb (Z.of_nat W) ltac:(lia)) as Hf. unfold Hb, Fb in Hh, Hf. fold h in Hh, Hf.
  destruct (sbp_z_roundtrip W k HW Hk) as [Hv _].
  pose proof (sbp_z_valid_no_inf_nan W _ HW Hv) as [_ [_ Hna]]. fold h in Hna.
  assert (Hc_nz : sbp_z_to_code W k <> c_zero)
    by (unfold sbp_z_to_code, of_signed_int, c_zero; fold h;
        rewrite (proj2 (Z.eqb_neq _ _) Hnz); destruct (Z.ltb_spec k 0); lia).
  assert (Hrng : 0 <= sbp_z_to_code W k < full h) by (rewrite <- Hf; apply sbp_z_code_range; assumption).
  assert (Hnot : not_sign (Z.of_nat W) (sbp_z_to_code W k) = sbp_z_to_code W (- k)).
  { unfold not_sign.
    rewrite <- (sbp_neg_is_guarded_not (Z.of_nat W) h _ ltac:(lia) eq_refl Hrng Hc_nz Hna).
    apply sbp_z_neg_exact; assumption. }
  split; [exact Hnot | rewrite <- Hnot; apply gray_not_sign_is_msb_flip; lia].
Qed.

(** ========================================================================= *)
(** 4. BALANCED ODD-PRIME FIELD ENCODING ([srem_z], [sbp_fp_*])               *)
(** ========================================================================= *)

Lemma srem_z_odd_strict : forall p a, Z.prime p -> 2 < p -> 2 * Z.abs (srem_z a p) < p.
Proof.
  intros p a Hp Hp2.
  pose proof (srem_z_abs_half a p ltac:(lia)).
  pose proof (prime_odd p Hp Hp2) as Ho.
  apply Z.odd_spec in Ho as [m Hm]. lia.
Qed.

Lemma srem_z_res_eq : forall p a, 0 < p -> res_eq p (srem_z a p) a.
Proof. intros p a Hp. apply res_eq_iff_divide; [exact Hp | exists (- sdiv_z a p); unfold srem_z; ring]. Qed.

Lemma srem_z_small : forall p a, 0 < p -> 2 * Z.abs a < p -> srem_z a p = a.
Proof.
  intros p a Hp Ha.
  pose proof (sdiv_srem_z_eq a p). pose proof (srem_z_abs_half a p ltac:(lia)).
  assert (Hbd : Z.abs (sdiv_z a p * p) < p) by lia.
  rewrite Z.abs_mul, (Z.abs_eq p ltac:(lia)) in Hbd.
  assert (sdiv_z a p = 0) by (clear - Hp Hbd; nia). lia.
Qed.

Lemma srem_z_unique_odd : forall p a b,
  Z.prime p -> 2 < p -> res_eq p a b -> 2 * Z.abs a < p -> 2 * Z.abs b < p -> a = b.
Proof.
  intros p a b _ Hp2 Hab Ha Hb.
  apply res_eq_iff_divide in Hab as [k Hk]; [| lia].
  assert (k = 0) by (clear - Hp2 Ha Hb Hk; nia). lia.
Qed.

Lemma srem_z_eq_of_res_eq : forall p a b,
  Z.prime p -> 2 < p -> res_eq p a b -> srem_z a p = srem_z b p.
Proof.
  intros p a b Hp Hp2 Hab.
  apply (srem_z_unique_odd p _ _ Hp Hp2);
    [rewrite !srem_z_res_eq by lia; exact Hab
    | apply srem_z_odd_strict; assumption
    | apply srem_z_odd_strict; assumption].
Qed.

Lemma srem_z_opp_odd : forall p a, Z.prime p -> 2 < p -> srem_z (- a) p = - srem_z a p.
Proof.
  intros p a Hp Hp2.
  apply (srem_z_unique_odd p _ _ Hp Hp2);
    [rewrite !srem_z_res_eq by lia; reflexivity
    | apply srem_z_odd_strict; assumption
    | pose proof (srem_z_odd_strict p a Hp Hp2); lia].
Qed.

Definition sbp_fp_of_Z (W : nat) (p a : Z) : Z := sbp_z_to_code W (srem_z a p).

Definition sbp_fp_code_valid (W : nat) (p c : Z) : Prop :=
  sbp_z_code_valid W c /\ 2 * Z.abs (sbp_code_to_z W c) < p.

Lemma sbp_fp_zero_valid : forall (W : nat) p,
  (3 <= W)%nat -> 0 < p -> sbp_fp_code_valid W p c_zero /\ sbp_code_to_z W c_zero = 0.
Proof.
  intros W p HW Hp.
  pose proof (sbp_sent_range W HW) as [Hz _].
  assert (Hc0 : sbp_code_to_z W c_zero = 0)
    by (unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz Hz), Z.eqb_refl; reflexivity).
  split; [split; [left; reflexivity | rewrite Hc0; lia] | exact Hc0].
Qed.

Lemma sbp_fp_fits_half : forall (W : nat) p a,
  (3 <= W)%nat -> Z.prime p -> 2 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  Z.abs (srem_z a p) <= 2 ^ (Z.of_nat W - 1) - 2.
Proof.
  intros W p a HW Hp Hp2 Hfit.
  pose proof (srem_z_odd_strict p a Hp Hp2).
  pose proof (Fb_is_full_Hb (Z.of_nat W) ltac:(lia)) as Hf. unfold Hb, Fb, full in Hf. lia.
Qed.

Theorem sbp_fp_of_Z_valid : forall (W : nat) p a,
  (3 <= W)%nat -> Z.prime p -> 2 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p (sbp_fp_of_Z W p a) /\
  res_eq p (sbp_code_to_z W (sbp_fp_of_Z W p a)) a.
Proof.
  intros W p a HW Hp Hp2 Hfit.
  destruct (sbp_z_roundtrip W (srem_z a p) HW (sbp_fp_fits_half W p a HW Hp Hp2 Hfit)) as [Hv Hrt].
  unfold sbp_fp_of_Z, sbp_fp_code_valid.
  split; [split; [exact Hv | rewrite Hrt; apply srem_z_odd_strict; assumption]
         | rewrite Hrt; apply srem_z_res_eq; lia].
Qed.

Theorem sbp_fp_of_Z_neg : forall (W : nat) p a,
  (3 <= W)%nat -> Z.prime p -> 2 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_neg (2 ^ (Z.of_nat W - 1)) (sbp_fp_of_Z W p a) = sbp_fp_of_Z W p (- a).
Proof.
  intros W p a HW Hp Hp2 Hfit. unfold sbp_fp_of_Z.
  rewrite sbp_z_neg_exact by (assumption || apply sbp_fp_fits_half; assumption).
  rewrite <- srem_z_opp_odd by assumption. reflexivity.
Qed.

Lemma sbp_fp_of_Z_eq_of_res_eq : forall (W : nat) p a b,
  Z.prime p -> 2 < p -> res_eq p a b -> sbp_fp_of_Z W p a = sbp_fp_of_Z W p b.
Proof. intros W p a b Hp Hp2 Hab. unfold sbp_fp_of_Z. rewrite (srem_z_eq_of_res_eq p a b Hp Hp2 Hab). reflexivity. Qed.

Lemma sbp_fp_code_inj : forall (W : nat) p c1 c2,
  (3 <= W)%nat -> Z.prime p -> 2 < p ->
  sbp_fp_code_valid W p c1 -> sbp_fp_code_valid W p c2 ->
  res_eq p (sbp_code_to_z W c1) (sbp_code_to_z W c2) -> c1 = c2.
Proof.
  intros W p c1 c2 HW Hp Hp2 [Hv1 Hb1] [Hv2 Hb2] Hres.
  rewrite <- (proj1 (sbp_z_code_roundtrip W c1 HW Hv1)),
          <- (proj1 (sbp_z_code_roundtrip W c2 HW Hv2)),
          (srem_z_unique_odd p _ _ Hp Hp2 Hres Hb1 Hb2). reflexivity.
Qed.

Lemma sbp_fp_code_valid_neg : forall (W : nat) p c,
  (3 <= W)%nat -> sbp_fp_code_valid W p c ->
  sbp_fp_code_valid W p (sbp_neg (2 ^ (Z.of_nat W - 1)) c).
Proof.
  intros W p c HW [Hv Hb].
  destruct (sbp_z_code_roundtrip W c HW Hv) as [Hrt Hbd].
  rewrite <- Hrt at 1. rewrite (sbp_z_neg_exact W _ HW Hbd).
  destruct (sbp_z_roundtrip W (- sbp_code_to_z W c) HW ltac:(lia)) as [Hv' Hrt'].
  split; [exact Hv' | rewrite Hrt'; lia].
Qed.

Lemma sbp_fp_neg_z : forall (W : nat) p c,
  (3 <= W)%nat -> sbp_fp_code_valid W p c ->
  sbp_code_to_z W (sbp_neg (2 ^ (Z.of_nat W - 1)) c) = - sbp_code_to_z W c.
Proof.
  intros W p c HW [Hv _].
  destruct (sbp_z_code_roundtrip W c HW Hv) as [Hrt Hbd].
  rewrite <- Hrt at 1. rewrite (sbp_z_neg_exact W _ HW Hbd).
  exact (proj2 (sbp_z_roundtrip W (- sbp_code_to_z W c) HW ltac:(lia))).
Qed.

Lemma sbp_fp_neg_match_iff : forall (W : nat) p cy1 cy2,
  (3 <= W)%nat -> Z.prime p -> 2 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cy1 -> sbp_fp_code_valid W p cy2 ->
  (cy2 = sbp_neg (2 ^ (Z.of_nat W - 1)) cy1 <->
   (sbp_code_to_z W cy1 + sbp_code_to_z W cy2) mod p = 0).
Proof.
  intros W p cy1 cy2 HW Hp Hp2 Hfit H1 H2.
  pose proof (sbp_fp_code_valid_neg W p cy1 HW H1) as Hvn.
  pose proof (sbp_fp_neg_z W p cy1 HW H1) as Hnz.
  split.
  - intros ->. rewrite Hnz, Z.add_opp_diag_r. apply Zmod_0_l.
  - intro Hs. apply (sbp_fp_code_inj W p cy2 _ HW Hp Hp2 H2 Hvn).
    rewrite Hnz, <- res_eq_zero_iff_mod in *.
    replace (sbp_code_to_z W cy2) with ((sbp_code_to_z W cy1 + sbp_code_to_z W cy2) - sbp_code_to_z W cy1) by ring.
    rewrite Hs. replace (0 - sbp_code_to_z W cy1) with (- sbp_code_to_z W cy1) by ring. reflexivity.
Qed.
