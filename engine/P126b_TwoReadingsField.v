(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126b_TwoReadingsField.v — SBP-Native Two-Readings Prime Field Interface
 *   ([P00F_TwoReadings] + [P00G_ReadingDomains] + [N06_RebaseLine]).
 *
 *  All curve and endomorphism ops act exclusively on boundary-entered W-bit
 *  SBP words through [SbpTwoReadingFp]. Provides the pure zero-mul/zero-inv
 *  [sbp_two_readings_dlog_carrier], universal [sbp_p00g_fp_carrier],
 *  unified [P00F]/[P00G]/[N06] two-readings & rebase-encoding theorem, and
 *  Section 4 [mod g] offset-read bridge ([sbp_mod_g_offset_read_native],
 *  [sbp_ecc_three_mod_offset_reads]) tying [rd_ang_mod g] simultaneously to
 *  [rd_log], [rd_lin], [rd_fp_exp], and GLV [mod n] scalar reads.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Bool Reals Lra Setoid Morphisms Lia.
From SBP Require Import P00_NumberLine P00C_Integers
                        P00E_NumberLineOps
                        P00G_ReadingDomains P00O_UniversalDomains
                        N01_SignMirrorLine
                        N13_SignedCFLine N13a_KuttakaSolverLine
                        N19_ResidueModLine P96d_CFChainSelect
                        P126a_SbpFpIntegerLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. SBP-NATIVE TWO-READINGS PRIME FIELD INTERFACE                          *)
(** ========================================================================= *)

Record SbpTwoReadingFp (W : nat) (p : Z) : Type := mk_sbp_fp {
  fp_add : Z -> Z -> Z;
  fp_sub : Z -> Z -> Z;
  fp_mul : Z -> Z -> Z;
  fp_div : Z -> Z -> Z;
  fp_add_spec : forall ca cb,
    sbp_fp_code_valid W p ca -> sbp_fp_code_valid W p cb ->
    sbp_fp_code_valid W p (fp_add ca cb) /\
    res_eq p (sbp_code_to_z W (fp_add ca cb))
             (line_add_mod 0 p (sbp_code_to_z W ca) (sbp_code_to_z W cb));
  fp_sub_spec : forall ca cb,
    sbp_fp_code_valid W p ca -> sbp_fp_code_valid W p cb ->
    sbp_fp_code_valid W p (fp_sub ca cb) /\
    res_eq p (sbp_code_to_z W (fp_sub ca cb))
             (line_sub_mod 0 p (sbp_code_to_z W ca) (sbp_code_to_z W cb));
  fp_mul_spec : forall ca cb,
    sbp_fp_code_valid W p ca -> sbp_fp_code_valid W p cb ->
    sbp_fp_code_valid W p (fp_mul ca cb) /\
    res_eq p (sbp_code_to_z W (fp_mul ca cb))
             (sbp_code_to_z W ca * sbp_code_to_z W cb);
  fp_div_spec : forall ca cb,
    sbp_fp_code_valid W p ca -> sbp_fp_code_valid W p cb ->
    sbp_code_to_z W cb mod p <> 0 ->
    sbp_fp_code_valid W p (fp_div ca cb) /\
    res_eq p (sbp_code_to_z W (fp_div ca cb) * sbp_code_to_z W cb)
             (sbp_code_to_z W ca)
}.

Section FieldDerived.
  Context {W : nat} {p : Z} (F : SbpTwoReadingFp W p).
  Hypothesis Hp : Z.prime p.
  Hypothesis Hp2 : 2 < p.

  Lemma fp_add_z : forall ca cb,
    sbp_fp_code_valid W p ca -> sbp_fp_code_valid W p cb ->
    sbp_fp_code_valid W p (fp_add W p F ca cb) /\
    res_eq p (sbp_code_to_z W (fp_add W p F ca cb))
             (sbp_code_to_z W ca + sbp_code_to_z W cb).
  Proof.
    intros ca cb Ha Hb.
    destruct (fp_add_spec W p F ca cb Ha Hb) as [Hv Hr].
    split; [exact Hv |].
    rewrite line_add_mod_zero in Hr.
    unfold res_eq, res_red in Hr |- *. rewrite Z.mod_mod in Hr by lia. exact Hr.
  Qed.

  Lemma fp_sub_z : forall ca cb,
    sbp_fp_code_valid W p ca -> sbp_fp_code_valid W p cb ->
    sbp_fp_code_valid W p (fp_sub W p F ca cb) /\
    res_eq p (sbp_code_to_z W (fp_sub W p F ca cb))
             (sbp_code_to_z W ca - sbp_code_to_z W cb).
  Proof.
    intros ca cb Ha Hb.
    destruct (fp_sub_spec W p F ca cb Ha Hb) as [Hv Hr].
    split; [exact Hv |].
    rewrite line_sub_mod_zero in Hr.
    unfold res_eq, res_red in Hr |- *. rewrite Z.mod_mod in Hr by lia. exact Hr.
  Qed.

  Lemma fp_div_res_scale : forall ca1 cb1 ca2 cb2 s,
    sbp_fp_code_valid W p ca1 -> sbp_fp_code_valid W p cb1 ->
    sbp_fp_code_valid W p ca2 -> sbp_fp_code_valid W p cb2 ->
    sbp_code_to_z W cb1 mod p <> 0 -> sbp_code_to_z W cb2 mod p <> 0 ->
    res_eq p (sbp_code_to_z W ca2 * sbp_code_to_z W cb1)
             (s * (sbp_code_to_z W ca1 * sbp_code_to_z W cb2)) ->
    res_eq p (sbp_code_to_z W (fp_div W p F ca2 cb2))
             (s * sbp_code_to_z W (fp_div W p F ca1 cb1)).
  Proof.
    intros ca1 cb1 ca2 cb2 s Ha1 Hb1 Ha2 Hb2 Hnz1 Hnz2 Hrel.
    pose proof (proj2 (fp_div_spec W p F ca1 cb1 Ha1 Hb1 Hnz1)) as Hd1.
    pose proof (proj2 (fp_div_spec W p F ca2 cb2 Ha2 Hb2 Hnz2)) as Hd2.
    assert (Hpnz : (sbp_code_to_z W cb1 * sbp_code_to_z W cb2) mod p <> 0)
      by (intro H0; destruct (prime_mod_mul_zero p _ _ Hp H0); contradiction).
    apply (prime_mod_cancel_l p (sbp_code_to_z W cb1 * sbp_code_to_z W cb2) _ _ Hp Hpnz).
    replace (sbp_code_to_z W cb1 * sbp_code_to_z W cb2 * sbp_code_to_z W (fp_div W p F ca2 cb2))
      with ((sbp_code_to_z W (fp_div W p F ca2 cb2) * sbp_code_to_z W cb2) * sbp_code_to_z W cb1) by ring.
    rewrite Hd2, Hrel, <- Hd1.
    apply res_eq_iff_divide; [lia | exists 0; ring].
  Qed.

End FieldDerived.

(** ========================================================================= *)
(** 2. P00O CYCLIC EXPONENT READING (REUSING [cyclic_group_native_on_line])   *)
(** ========================================================================= *)

Definition sbp_fp_mul_exp (p e1 e2 : Z) : Z := line_add_mod 0 (p - 1) e1 e2.
Definition sbp_fp_div_exp (p e1 e2 : Z) : Z := line_sub_mod 0 (p - 1) e1 e2.
Definition sbp_fp_inv_exp (p e : Z) : Z := line_reflect_mod 0 (p - 1) e.
Definition sbp_fp_pow_exp (p : Z) (k : nat) (e : Z) : Z := (line_scale 0 k e) mod (p - 1).
Definition rd_fp_exp (p g e : Z) : Z := (g ^ (e mod (p - 1))) mod p.

Lemma kuttaka_mod_inv_res_eq : forall p a,
  Z.prime p -> a mod p <> 0 -> res_eq p (a * kuttaka_mod_inv p a) 1.
Proof.
  intros p a Hp Ha. pose proof (Z.prime_ge_2 p Hp).
  unfold res_eq, res_red. rewrite (kuttaka_mod_inv_prime_spec p a Hp Ha), Z.mod_small by lia. reflexivity.
Qed.

Theorem sbp_fp_two_readings_native : forall p g,
  Z.prime p -> 2 < p ->
  (g ^ (p - 1)) mod p = 1 -> g mod p <> 0 ->
  native_ops Z (gf_add p) 0 (gf_neg p) (rd_ang_mod p) /\
  native_ops Z (line_add_mod 0 (p - 1)) 0 (line_reflect_mod 0 (p - 1)) (rd_ang_mod (p - 1)) /\
  (forall e1 e2,
     res_eq p (rd_fp_exp p g (sbp_fp_mul_exp p e1 e2))
              (rd_fp_exp p g e1 * rd_fp_exp p g e2)) /\
  (forall e,
     res_eq p (rd_fp_exp p g e * rd_fp_exp p g (sbp_fp_inv_exp p e)) 1) /\
  (forall e1 e2,
     res_eq p (rd_fp_exp p g (sbp_fp_div_exp p e1 e2) * rd_fp_exp p g e2)
              (rd_fp_exp p g e1)) /\
  (forall (k : nat) e,
     res_eq p (rd_fp_exp p g (sbp_fp_pow_exp p k e))
              ((rd_fp_exp p g e) ^ Z.of_nat k)) /\
  ((g ^ ((p - 1) / 2)) mod p = p - 1 ->
   forall e,
     res_eq p (rd_fp_exp p g (sbp_fp_mul_exp p e ((p - 1) / 2)))
              (- rd_fp_exp p g e)).
Proof.
  intros p g Hp Hp2 Hgord Hgnz.
  set (op := fun a b : Z => (a * b) mod p).
  set (inv := fun a : Z => kuttaka_mod_inv p a mod p).
  set (C := fun x : Z => 0 <= x < p /\ x mod p <> 0).
  set (g0 := g mod p).
  assert (Hg0_rng : 0 <= g0 < p) by (apply Z.mod_pos_bound; lia).
  assert (Hg0_nz : g0 mod p <> 0) by (unfold g0; rewrite Z.mod_mod by lia; exact Hgnz).
  assert (Hnpow : forall k : nat, npow Z op 1 k g0 = (g ^ Z.of_nat k) mod p).
  { induction k as [| k IH]; cbn [npow];
      [rewrite Z.pow_0_r, (Z.mod_small 1 p) by lia; reflexivity |].
    rewrite IH. unfold op, g0. rewrite Zmult_mod_idemp_l, Zmult_mod_idemp_r, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    reflexivity. }
  assert (Hinv_spec : forall a, C a -> (a * inv a) mod p = 1).
  { intros a [_ Hanz]. unfold inv. rewrite Zmult_mod_idemp_r.
    exact (kuttaka_mod_inv_prime_spec p a Hp Hanz). }
  assert (Hcyc := cyclic_group_native_on_line Z C op 1 inv g0 (p - 1) ltac:(lia)).
  assert (Hnat :
    native_ops Z op 1 inv (rd_cyc Z op 1 g0 (p - 1)) /\
    (forall x y, rd_cyc Z op 1 g0 (p - 1) (line_add_mod 0 (p - 1) x y) = op (rd_cyc Z op 1 g0 (p - 1) x) (rd_cyc Z op 1 g0 (p - 1) y)) /\
    (forall x y, rd_cyc Z op 1 g0 (p - 1) (line_sub_mod 0 (p - 1) x y) = op (rd_cyc Z op 1 g0 (p - 1) x) (inv (rd_cyc Z op 1 g0 (p - 1) y))) /\
    (forall x,   rd_cyc Z op 1 g0 (p - 1) (line_reflect_mod 0 (p - 1) x) = inv (rd_cyc Z op 1 g0 (p - 1) x))).
  { apply Hcyc.
    - exact (conj Hg0_rng Hg0_nz).
    - split; [lia | rewrite (Z.mod_small 1 p) by lia; lia].
    - intros a b [_ Ha] [_ Hb]. split; [apply Z.mod_pos_bound; lia |].
      unfold op. rewrite Z.mod_mod by lia.
      intro H0; destruct (prime_mod_mul_zero p a b Hp H0); contradiction.
    - intros a Ha. split; [apply Z.mod_pos_bound; lia |].
      unfold inv. rewrite Z.mod_mod by lia. intro H0.
      pose proof (Hinv_spec a Ha) as Hi. unfold inv in Hi.
      rewrite Zmult_mod, H0, Z.mul_0_r, Zmod_0_l in Hi. lia.
    - intros a b c _ _ _. unfold op. rewrite Zmult_mod_idemp_l, Zmult_mod_idemp_r, Z.mul_assoc. reflexivity.
    - intros a [Ha _]. unfold op. rewrite Z.mul_1_l, Z.mod_small by lia. reflexivity.
    - intros a [Ha _]. unfold op. rewrite Z.mul_1_r, Z.mod_small by lia. reflexivity.
    - intros a Ha. unfold op. rewrite Z.mul_comm. exact (Hinv_spec a Ha).
    - exact Hinv_spec.
    - rewrite Hnpow, Z2Nat.id by lia. exact Hgord. }
  destruct Hnat as [Hops [Hmul_c [Hsub_c Hinv_c]]].
  assert (Hrd : forall e, rd_cyc Z op 1 g0 (p - 1) e = rd_fp_exp p g e).
  { intro e. unfold rd_cyc, rd_fp_exp. rewrite Hnpow, Z2Nat.id by (apply Z.mod_pos_bound; lia). reflexivity. }
  assert (Hrd_C : forall e, C (rd_fp_exp p g e)).
  { intro e. rewrite <- Hrd. unfold rd_cyc.
    induction (Z.to_nat (e mod (p - 1))) as [| k IH]; cbn [npow].
    - split; [lia | rewrite (Z.mod_small 1 p) by lia; lia].
    - split; [apply Z.mod_pos_bound; lia |].
      unfold op. rewrite Z.mod_mod by lia.
      intro H0; destruct (prime_mod_mul_zero p _ _ Hp H0); [exact (Hg0_nz H) | exact (proj2 IH H)]. }
  assert (Hmul : forall e1 e2,
    res_eq p (rd_fp_exp p g (sbp_fp_mul_exp p e1 e2)) (rd_fp_exp p g e1 * rd_fp_exp p g e2)).
  { intros e1 e2. unfold res_eq, res_red. rewrite <- !Hrd. unfold sbp_fp_mul_exp.
    rewrite Hmul_c. unfold op. rewrite Z.mod_mod by lia. reflexivity. }
  assert (HC : forall e, C (rd_cyc Z op 1 g0 (p - 1) e)) by (intro e; rewrite Hrd; exact (Hrd_C e)).
  refine (conj (gf_prime_additive_native p ltac:(lia))
         (conj (angular_offsets_native (p - 1) ltac:(lia))
         (conj Hmul (conj _ (conj _ (conj _ _)))))).
  - intro e. unfold res_eq, res_red. rewrite <- !Hrd. unfold sbp_fp_inv_exp.
    rewrite Hinv_c, (Hinv_spec _ (HC e)), (Z.mod_small 1 p) by lia. reflexivity.
  - intros e1 e2. rewrite <- !Hrd. unfold sbp_fp_div_exp. rewrite Hsub_c.
    set (r1 := rd_cyc Z op 1 g0 (p - 1) e1). set (r2 := rd_cyc Z op 1 g0 (p - 1) e2).
    unfold op, res_eq, res_red. rewrite Zmult_mod_idemp_l.
    replace (r1 * inv r2 * r2) with (r1 * (r2 * inv r2)) by ring.
    rewrite Zmult_mod, (Hinv_spec r2 (HC e2)), Z.mul_1_r, Z.mod_mod by lia. reflexivity.
  - intros k e. unfold sbp_fp_pow_exp.
    assert (Hpow_eq : rd_fp_exp p g (line_scale 0 k e mod (p - 1)) = rd_fp_exp p g (line_scale 0 k e))
      by (unfold rd_fp_exp; rewrite Z.mod_mod by lia; reflexivity).
    rewrite Hpow_eq, <- Hrd.
    destruct (Hops 0 e 0 k) as (_ & _ & _ & _ & Hsc).
    unfold rpos in Hsc. rewrite !Z.sub_0_r in Hsc. rewrite Hsc, Hrd.
    set (r := rd_fp_exp p g e). clear - Hp2.
    induction k as [| k IH]; cbn [npow]; [rewrite Z.pow_0_r; reflexivity |].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    change (op r (npow Z op 1 k r)) with (res_red p (r * npow Z op 1 k r)).
    eapply res_eq_trans; [apply res_red_idem; lia | rewrite IH; reflexivity].
  - intros Hhalf e. rewrite Hmul.
    assert (Heven : 2 * ((p - 1) / 2) = p - 1)
      by (pose proof (prime_odd p Hp Hp2) as Ho; apply Z.odd_spec in Ho as [m Hm];
          replace ((p - 1) / 2) with m by (apply Z.div_unique with 0; lia); lia).
    assert (Hm1 : res_eq p (rd_fp_exp p g ((p - 1) / 2)) (- 1))
      by (unfold rd_fp_exp; rewrite (Z.mod_small ((p - 1) / 2) (p - 1)) by lia; rewrite Hhalf;
          apply res_eq_iff_divide; [lia | exists 1; ring]).
    rewrite Hm1. replace (rd_fp_exp p g e * - 1) with (- rd_fp_exp p g e) by ring. reflexivity.
Qed.

(** ========================================================================= *)
(** 3. CONSTRUCTIVE CARRIERS OF [SbpTwoReadingFp W p]                         *)
(** ========================================================================= *)

Definition sbp_two_readings_dlog_carrier
  (W : nat) (p g : Z) (dlog : Z -> Z)
  (HW : (3 <= W)%nat) (Hp : Z.prime p) (Hp2 : 2 < p)
  (Hfit : p <= 2 ^ Z.of_nat W - 3)
  (Hgord : (g ^ (p - 1)) mod p = 1) (Hgnz : g mod p <> 0)
  (Hdlog : forall c, sbp_fp_code_valid W p c -> sbp_code_to_z W c <> 0 ->
             res_eq p (rd_fp_exp p g (dlog c)) (sbp_code_to_z W c))
  : SbpTwoReadingFp W p.
Proof.
  pose proof (sbp_fp_two_readings_native p g Hp Hp2 Hgord Hgnz) as [_ [_ [Hmul [_ [Hdiv _]]]]].
  pose proof (sbp_sent_range W HW) as [Hz_rng _].
  pose proof (sbp_fp_zero_valid W p HW ltac:(lia)) as [Hc0_val Hc0_z].
  refine (mk_sbp_fp W p
    (fun ca cb => sbp_fp_of_Z W p (line_add_mod 0 p (sbp_code_to_z W ca) (sbp_code_to_z W cb)))
    (fun ca cb => sbp_fp_of_Z W p (line_sub_mod 0 p (sbp_code_to_z W ca) (sbp_code_to_z W cb)))
    (fun ca cb =>
      if (clz_aux W (Z.lxor ca c_zero) =? Z.of_nat W) ||
         (clz_aux W (Z.lxor cb c_zero) =? Z.of_nat W)
      then c_zero
      else sbp_fp_of_Z W p (rd_fp_exp p g (sbp_fp_mul_exp p (dlog ca) (dlog cb))))
    (fun ca cb =>
      if clz_aux W (Z.lxor ca c_zero) =? Z.of_nat W
      then c_zero
      else sbp_fp_of_Z W p (rd_fp_exp p g (sbp_fp_div_exp p (dlog ca) (dlog cb))))
    _ _ _ _).
  - intros; apply sbp_fp_of_Z_valid; assumption.
  - intros; apply sbp_fp_of_Z_valid; assumption.
  - intros ca cb Ha Hb.
    rewrite (sbp_xor_clz_match_bool W ca c_zero (sbp_z_code_range W ca HW (proj1 Ha)) Hz_rng).
    rewrite (sbp_xor_clz_match_bool W cb c_zero (sbp_z_code_range W cb HW (proj1 Hb)) Hz_rng).
    destruct (Z.eqb_spec ca c_zero) as [-> | Hca]; destruct (Z.eqb_spec cb c_zero) as [-> | Hcb]; cbn [orb];
      try (split; [exact Hc0_val | rewrite Hc0_z, ?Z.mul_0_l, ?Z.mul_0_r; reflexivity]).
    + assert (Hza : sbp_code_to_z W ca <> 0)
        by (intro H0; apply Hca; rewrite <- (proj1 (sbp_z_code_roundtrip W ca HW (proj1 Ha))), H0; reflexivity).
      assert (Hzb : sbp_code_to_z W cb <> 0)
        by (intro H0; apply Hcb; rewrite <- (proj1 (sbp_z_code_roundtrip W cb HW (proj1 Hb))), H0; reflexivity).
      destruct (sbp_fp_of_Z_valid W p (rd_fp_exp p g (sbp_fp_mul_exp p (dlog ca) (dlog cb))) HW Hp Hp2 Hfit) as [Hv Hr].
      split; [exact Hv | rewrite Hr, Hmul, (Hdlog ca Ha Hza), (Hdlog cb Hb Hzb); reflexivity].
  - intros ca cb Ha Hb Hbnz.
    rewrite (sbp_xor_clz_match_bool W ca c_zero (sbp_z_code_range W ca HW (proj1 Ha)) Hz_rng).
    destruct (Z.eqb_spec ca c_zero) as [-> | Hca].
    + split; [exact Hc0_val | rewrite Hc0_z, Z.mul_0_l; reflexivity].
    + assert (Hza : sbp_code_to_z W ca <> 0)
        by (intro H0; apply Hca; rewrite <- (proj1 (sbp_z_code_roundtrip W ca HW (proj1 Ha))), H0; reflexivity).
      assert (Hzb : sbp_code_to_z W cb <> 0) by (intro H0; apply Hbnz; rewrite H0; apply Zmod_0_l).
      destruct (sbp_fp_of_Z_valid W p (rd_fp_exp p g (sbp_fp_div_exp p (dlog ca) (dlog cb))) HW Hp Hp2 Hfit) as [Hv Hr].
      split; [exact Hv | rewrite Hr, <- (Hdlog cb Hb Hzb), Hdiv, (Hdlog ca Ha Hza); reflexivity].
Defined.

Definition sbp_p00g_fp_carrier
  (W : nat) (p : Z)
  (HW : (3 <= W)%nat) (Hp : Z.prime p) (Hp2 : 2 < p)
  (Hfit : p <= 2 ^ Z.of_nat W - 3)
  : SbpTwoReadingFp W p.
Proof.
  refine (mk_sbp_fp W p
    (fun ca cb => sbp_fp_of_Z W p (line_add_mod 0 p (sbp_code_to_z W ca) (sbp_code_to_z W cb)))
    (fun ca cb => sbp_fp_of_Z W p (line_sub_mod 0 p (sbp_code_to_z W ca) (sbp_code_to_z W cb)))
    (fun ca cb => sbp_fp_of_Z W p (sbp_code_to_z W ca * sbp_code_to_z W cb))
    (fun ca cb => sbp_fp_of_Z W p (sbp_code_to_z W ca * kuttaka_mod_inv p (sbp_code_to_z W cb)))
    _ _ _ _).
  - intros; apply sbp_fp_of_Z_valid; assumption.
  - intros; apply sbp_fp_of_Z_valid; assumption.
  - intros; apply sbp_fp_of_Z_valid; assumption.
  - intros ca cb _ _ Hbnz.
    destruct (sbp_fp_of_Z_valid W p (sbp_code_to_z W ca * kuttaka_mod_inv p (sbp_code_to_z W cb)) HW Hp Hp2 Hfit) as [Hv Hr].
    split; [exact Hv |].
    rewrite Hr.
    replace (sbp_code_to_z W ca * kuttaka_mod_inv p (sbp_code_to_z W cb) * sbp_code_to_z W cb)
      with (sbp_code_to_z W ca * (sbp_code_to_z W cb * kuttaka_mod_inv p (sbp_code_to_z W cb))) by ring.
    rewrite (kuttaka_mod_inv_res_eq p _ Hp Hbnz), Z.mul_1_r. reflexivity.
Defined.

(** ========================================================================= *)
(** 4. [mod g] OFFSET READ & SIMULTANEOUS LOG / ECC READING BRIDGE            *)
(** ========================================================================= *)

Definition sbp_mod_g_offset_read (g d : Z) : Z :=
  rd_ang_mod g d.

Theorem sbp_mod_g_offset_read_native :
  forall (g : Z) (Q lnB : R),
    0 < g ->
    (0 < Q)%R ->
    (0 < lnB)%R ->
    native_ops Z (line_add_mod 0 g) 0 (line_reflect_mod 0 g) (sbp_mod_g_offset_read g) /\
    (forall a b : Z,
       res_eq g (sbp_mod_g_offset_read g (line_add_mod 0 g a b)) (a + b) /\
       res_eq g (sbp_mod_g_offset_read g (line_sub_mod 0 g a b)) (a - b) /\
       res_eq g (sbp_mod_g_offset_read g (line_reflect_mod 0 g a)) (- a)) /\
    (forall (x : Z) (k : nat),
       rd_log Q lnB (line_integrate x k) =
         (rd_log Q lnB x * pow (rd_log Q lnB 1) k)%R /\
       rd_lin Q lnB (line_integrate x k) =
         (rd_lin Q lnB x + INR k * rd_lin Q lnB 1)%R /\
       sbp_mod_g_offset_read g (line_integrate x k) =
         line_add_mod 0 g (sbp_mod_g_offset_read g x) (sbp_mod_g_offset_read g (Z.of_nat k))) /\
    (forall x : Z,
       sbp_mod_g_offset_read g (line_integrate x (Z.to_nat g)) = sbp_mod_g_offset_read g x).
Proof.
  intros g Q lnB Hg HQ HlnB.
  split; [exact (angular_offsets_native g Hg) |].
  split.
  - intros a b.
    unfold res_eq, res_red, sbp_mod_g_offset_read, rd_ang_mod.
    repeat split.
    + rewrite line_add_mod_zero, !Z.mod_mod by lia. reflexivity.
    + rewrite line_sub_mod_zero, !Z.mod_mod by lia. reflexivity.
    + rewrite line_reflect_mod_zero, !Z.mod_mod by lia. reflexivity.
  - split.
    + intros x k.
      exact (integral_switches_domains Q lnB g HQ Hg x k).
    + intro x.
      unfold sbp_mod_g_offset_read, rd_ang_mod, line_integrate.
      rewrite Z2Nat.id by lia.
      replace (x + g) with (x + 1 * g) by ring.
      exact (Z_mod_plus_full x 1 g).
Qed.

Theorem sbp_ecc_three_mod_offset_reads :
  forall (p n g : Z) (Q lnB : R),
    Z.prime p ->
    2 < p ->
    0 < n ->
    (0 < Q)%R ->
    (0 < lnB)%R ->
    native_ops Z (line_add_mod 0 p) 0 (line_reflect_mod 0 p) (sbp_mod_g_offset_read p) /\
    native_ops Z (line_add_mod 0 (p - 1)) 0 (line_reflect_mod 0 (p - 1)) (sbp_mod_g_offset_read (p - 1)) /\
    native_ops Z (line_add_mod 0 n) 0 (line_reflect_mod 0 n) (sbp_mod_g_offset_read n) /\
    (forall (x : Z) (k : nat),
       rd_log Q lnB (line_integrate x k) =
         (rd_log Q lnB x * pow (rd_log Q lnB 1) k)%R /\
       sbp_mod_g_offset_read p (line_integrate x k) =
         line_add_mod 0 p (sbp_mod_g_offset_read p x) (sbp_mod_g_offset_read p (Z.of_nat k)) /\
       sbp_mod_g_offset_read (p - 1) (line_integrate x k) =
         line_add_mod 0 (p - 1) (sbp_mod_g_offset_read (p - 1) x) (sbp_mod_g_offset_read (p - 1) (Z.of_nat k)) /\
       sbp_mod_g_offset_read n (line_integrate x k) =
         line_add_mod 0 n (sbp_mod_g_offset_read n x) (sbp_mod_g_offset_read n (Z.of_nat k))) /\
    (forall e : Z, rd_fp_exp p g (sbp_mod_g_offset_read (p - 1) e) = rd_fp_exp p g e) /\
    (forall k1 k2 lam k : Z,
       res_eq n (k1 + k2 * lam) k ->
       sbp_mod_g_offset_read n (k1 + k2 * lam) = sbp_mod_g_offset_read n k).
Proof.
  intros p n g Q lnB _ Hp2 Hn HQ HlnB.
  destruct (sbp_mod_g_offset_read_native p Q lnB ltac:(lia) HQ HlnB) as [Hp_nat [_ [Hp_int _]]].
  destruct (sbp_mod_g_offset_read_native (p - 1) Q lnB ltac:(lia) HQ HlnB) as [Hpm_nat [_ [Hpm_int _]]].
  destruct (sbp_mod_g_offset_read_native n Q lnB Hn HQ HlnB) as [Hn_nat [_ [Hn_int _]]].
  split; [exact Hp_nat |].
  split; [exact Hpm_nat |].
  split; [exact Hn_nat |].
  split.
  - intros x k.
    destruct (Hp_int x k) as [Hlog [_ Hp_step]].
    destruct (Hpm_int x k) as [_ [_ Hpm_step]].
    destruct (Hn_int x k) as [_ [_ Hn_step]].
    exact (conj Hlog (conj Hp_step (conj Hpm_step Hn_step))).
  - split.
    + intro e. unfold rd_fp_exp, sbp_mod_g_offset_read, rd_ang_mod.
      rewrite Z.mod_mod by lia. reflexivity.
    + intros k1 k2 lam k Hres.
      unfold sbp_mod_g_offset_read, rd_ang_mod.
      exact Hres.
Qed.
