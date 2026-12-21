(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126b_TwoReadingsField.v — SBP-Native Two-Readings Prime Field Interface
 *   ([P00F_TwoReadings] + [P00G_ReadingDomains] + [N06_RebaseLine]).
 *
 *  All curve and endomorphism operations act exclusively on boundary-entered
 *  W-bit SBP words through [SbpTwoReadingFp]. Provides:
 *    1. Abstract [SbpTwoReadingFp W p] interface + derived field laws.
 *    2. [P00G] multiplicative exponent reading ([rd_ang_mod (p - 1)]) where
 *       mul/div/inv/pow/neg are pure number-line ops (zero Z.mul, zero inv).
 *    3. Pure zero-mul/zero-inv [sbp_two_readings_dlog_carrier] and universal
 *       [sbp_p00g_fp_carrier] instances.
 *    4. Unified [P00F]/[P00G]/[N06] two-readings & rebase-encoding theorem.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Bool Reals Lra Lia.
From SBP Require Import P00_NumberLine P00A_WordStructure P00C_Integers
                        P00E_NumberLineOps P00F_TwoReadings
                        P00G_ReadingDomains P00O_UniversalDomains
                        N01_SignMirrorLine N06_RebaseLine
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

  Lemma fp_add_res : forall ca cb,
    sbp_fp_code_valid W p ca -> sbp_fp_code_valid W p cb ->
    res_eq p (sbp_code_to_z W (fp_add W p F ca cb))
             (sbp_code_to_z W ca + sbp_code_to_z W cb).
  Proof.
    intros ca cb Ha Hb.
    pose proof (proj2 (fp_add_spec W p F ca cb Ha Hb)) as Hr.
    rewrite line_add_mod_zero in Hr.
    unfold res_eq, res_red in Hr |- *.
    rewrite Z.mod_mod in Hr by lia. exact Hr.
  Qed.

  Lemma fp_sub_res : forall ca cb,
    sbp_fp_code_valid W p ca -> sbp_fp_code_valid W p cb ->
    res_eq p (sbp_code_to_z W (fp_sub W p F ca cb))
             (sbp_code_to_z W ca - sbp_code_to_z W cb).
  Proof.
    intros ca cb Ha Hb.
    pose proof (proj2 (fp_sub_spec W p F ca cb Ha Hb)) as Hr.
    rewrite line_sub_mod_zero in Hr.
    unfold res_eq, res_red in Hr |- *.
    rewrite Z.mod_mod in Hr by lia. exact Hr.
  Qed.

  Lemma fp_div_res_eq : forall ca1 cb1 ca2 cb2 a1 b1 a2 b2,
    sbp_fp_code_valid W p ca1 -> sbp_fp_code_valid W p cb1 ->
    sbp_fp_code_valid W p ca2 -> sbp_fp_code_valid W p cb2 ->
    res_eq p (sbp_code_to_z W ca1) a1 ->
    res_eq p (sbp_code_to_z W cb1) b1 ->
    res_eq p (sbp_code_to_z W ca2) a2 ->
    res_eq p (sbp_code_to_z W cb2) b2 ->
    b1 mod p <> 0 ->
    res_eq p a1 a2 -> res_eq p b1 b2 ->
    res_eq p (sbp_code_to_z W (fp_div W p F ca1 cb1))
             (sbp_code_to_z W (fp_div W p F ca2 cb2)).
  Proof.
    intros ca1 cb1 ca2 cb2 a1 b1 a2 b2 Ha1 Hb1 Ha2 Hb2 Hra1 Hrb1 Hra2 Hrb2 Hbnz Hea Heb.
    assert (Hb1_nz : sbp_code_to_z W cb1 mod p <> 0)
      by (unfold res_eq, res_red in Hrb1; congruence).
    assert (Hb2_nz : sbp_code_to_z W cb2 mod p <> 0)
      by (unfold res_eq, res_red in Hrb1, Hrb2, Heb; congruence).
    pose proof (proj2 (fp_div_spec W p F ca1 cb1 Ha1 Hb1 Hb1_nz)) as Hd1.
    pose proof (proj2 (fp_div_spec W p F ca2 cb2 Ha2 Hb2 Hb2_nz)) as Hd2.
    assert (Hb_eq : res_eq p (sbp_code_to_z W cb1) (sbp_code_to_z W cb2))
      by (eapply res_eq_trans; [exact Hrb1 | eapply res_eq_trans; [exact Heb | apply res_eq_sym; exact Hrb2]]).
    assert (Ha_eq : res_eq p (sbp_code_to_z W ca1) (sbp_code_to_z W ca2))
      by (eapply res_eq_trans; [exact Hra1 | eapply res_eq_trans; [exact Hea | apply res_eq_sym; exact Hra2]]).
    apply (prime_mod_cancel_l p (sbp_code_to_z W cb1) _ _ Hp Hb1_nz).
    eapply res_eq_trans; [replace (sbp_code_to_z W cb1 * sbp_code_to_z W (fp_div W p F ca1 cb1))
                            with (sbp_code_to_z W (fp_div W p F ca1 cb1) * sbp_code_to_z W cb1) by ring; exact Hd1 |].
    eapply res_eq_trans; [exact Ha_eq |].
    eapply res_eq_trans; [apply res_eq_sym; exact Hd2 |].
    replace (sbp_code_to_z W (fp_div W p F ca2 cb2) * sbp_code_to_z W cb2)
      with (sbp_code_to_z W cb2 * sbp_code_to_z W (fp_div W p F ca2 cb2)) by ring.
    apply res_mul_compat; [lia | apply res_eq_sym; exact Hb_eq | apply res_eq_refl].
  Qed.

  Lemma fp_div_res_scale : forall ca1 cb1 ca2 cb2 s,
    sbp_fp_code_valid W p ca1 -> sbp_fp_code_valid W p cb1 ->
    sbp_fp_code_valid W p ca2 -> sbp_fp_code_valid W p cb2 ->
    sbp_code_to_z W cb1 mod p <> 0 ->
    sbp_code_to_z W cb2 mod p <> 0 ->
    res_eq p (sbp_code_to_z W ca2 * sbp_code_to_z W cb1)
             (s * (sbp_code_to_z W ca1 * sbp_code_to_z W cb2)) ->
    res_eq p (sbp_code_to_z W (fp_div W p F ca2 cb2))
             (s * sbp_code_to_z W (fp_div W p F ca1 cb1)).
  Proof.
    intros ca1 cb1 ca2 cb2 s Ha1 Hb1 Ha2 Hb2 Hnz1 Hnz2 Hrel.
    pose proof (proj2 (fp_div_spec W p F ca1 cb1 Ha1 Hb1 Hnz1)) as Hd1.
    pose proof (proj2 (fp_div_spec W p F ca2 cb2 Ha2 Hb2 Hnz2)) as Hd2.
    assert (Hprod_nz : (sbp_code_to_z W cb1 * sbp_code_to_z W cb2) mod p <> 0)
      by (intro H0; destruct (prime_mod_mul_zero p _ _ Hp H0); contradiction).
    apply (prime_mod_cancel_l p (sbp_code_to_z W cb1 * sbp_code_to_z W cb2) _ _ Hp Hprod_nz).
    eapply res_eq_trans.
    - replace (sbp_code_to_z W cb1 * sbp_code_to_z W cb2 * sbp_code_to_z W (fp_div W p F ca2 cb2))
        with ((sbp_code_to_z W (fp_div W p F ca2 cb2) * sbp_code_to_z W cb2) * sbp_code_to_z W cb1) by ring.
      apply res_mul_compat; [lia | exact Hd2 | apply res_eq_refl].
    - eapply res_eq_trans; [exact Hrel |].
      replace (sbp_code_to_z W cb1 * sbp_code_to_z W cb2 * (s * sbp_code_to_z W (fp_div W p F ca1 cb1)))
        with (s * ((sbp_code_to_z W (fp_div W p F ca1 cb1) * sbp_code_to_z W cb1) * sbp_code_to_z W cb2)) by ring.
      apply res_mul_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | apply res_eq_sym; exact Hd1 | apply res_eq_refl]].
  Qed.

End FieldDerived.

(** ========================================================================= *)
(** 2. P00G MULTIPLICATIVE EXPONENT READING (ZERO MUL, ZERO INV)              *)
(** ========================================================================= *)

Definition sbp_fp_mul_exp (p e1 e2 : Z) : Z := line_add_mod 0 (p - 1) e1 e2.
Definition sbp_fp_div_exp (p e1 e2 : Z) : Z := line_sub_mod 0 (p - 1) e1 e2.
Definition sbp_fp_inv_exp (p e : Z) : Z := line_reflect_mod 0 (p - 1) e.
Definition sbp_fp_pow_exp (p : Z) (k : nat) (e : Z) : Z := (line_scale 0 k e) mod (p - 1).
Definition rd_fp_exp (p g e : Z) : Z := (g ^ (e mod (p - 1))) mod p.

Theorem sbp_fp_two_readings_native : forall p g,
  Z.prime p -> 2 < p ->
  (g ^ (p - 1)) mod p = 1 ->
  g mod p <> 0 ->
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
  assert (Hmul : forall e1 e2,
    res_eq p (rd_fp_exp p g (sbp_fp_mul_exp p e1 e2))
             (rd_fp_exp p g e1 * rd_fp_exp p g e2)).
  { intros e1 e2. unfold rd_fp_exp, sbp_fp_mul_exp, res_eq, res_red.
    rewrite line_add_mod_zero, Z.mod_mod by lia.
    set (r1 := e1 mod (p - 1)). set (r2 := e2 mod (p - 1)).
    pose proof (Z.mod_pos_bound e1 (p - 1) ltac:(lia)) as Hr1.
    pose proof (Z.mod_pos_bound e2 (p - 1) ltac:(lia)) as Hr2.
    fold r1 in Hr1. fold r2 in Hr2.
    rewrite Zplus_mod. fold r1 r2.
    rewrite Z.mod_mod by lia.
    rewrite <- Zmult_mod, <- Z.pow_add_r by lia.
    destruct (Z.ltb_spec (r1 + r2) (p - 1)) as [Hlt | Hge].
    - rewrite (Z.mod_small (r1 + r2) (p - 1)) by lia. reflexivity.
    - assert (Hsub : (r1 + r2) mod (p - 1) = r1 + r2 - (p - 1)).
      { replace (r1 + r2) with ((r1 + r2 - (p - 1)) + 1 * (p - 1)) at 1 by ring.
        rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
      rewrite Hsub.
      replace (r1 + r2) with ((r1 + r2 - (p - 1)) + (p - 1)) at 2 by ring.
      rewrite Z.pow_add_r by lia.
      rewrite Zmult_mod, Hgord, Z.mul_1_r, Z.mod_mod by lia. reflexivity. }
  assert (H0 : res_eq p (rd_fp_exp p g 0) 1).
  { unfold rd_fp_exp, res_eq, res_red. rewrite Zmod_0_l, Z.pow_0_r, Z.mod_mod by lia. reflexivity. }
  assert (Hmod_e : forall e, rd_fp_exp p g (e mod (p - 1)) = rd_fp_exp p g e)
    by (intro e; unfold rd_fp_exp; rewrite Z.mod_mod by lia; reflexivity).
  split; [exact (gf_prime_additive_native p ltac:(lia)) |].
  split; [exact (angular_offsets_native (p - 1) ltac:(lia)) |].
  split; [exact Hmul |].
  split.
  - intro e.
    eapply res_eq_trans; [apply res_eq_sym; apply Hmul |].
    unfold sbp_fp_mul_exp, sbp_fp_inv_exp.
    rewrite line_add_mod_zero, line_reflect_mod_zero, Zplus_mod_idemp_r.
    replace (e + - e) with 0 by ring.
    rewrite Hmod_e. exact H0.
  - split.
    + intros e1 e2.
      eapply res_eq_trans; [apply res_eq_sym; apply Hmul |].
      unfold sbp_fp_mul_exp, sbp_fp_div_exp.
      rewrite line_add_mod_zero, line_sub_mod_zero, Zplus_mod_idemp_l.
      replace (e1 - e2 + e2) with e1 by ring.
      rewrite Hmod_e. apply res_eq_refl.
    + split.
      * induction k as [| k' IH]; intro e.
        -- unfold sbp_fp_pow_exp, line_scale. cbn [Z.of_nat].
           replace (0 * e - (0 - 1) * 0) with 0 by ring.
           rewrite Z.pow_0_r. exact H0.
        -- unfold sbp_fp_pow_exp, line_scale in IH |- *.
           replace (Z.of_nat (S k') * e - (Z.of_nat (S k') - 1) * 0)
             with (e + (Z.of_nat k' * e - (Z.of_nat k' - 1) * 0)) by lia.
           assert (Hstep : rd_fp_exp p g ((e + (Z.of_nat k' * e - (Z.of_nat k' - 1) * 0)) mod (p - 1)) =
                           rd_fp_exp p g (sbp_fp_mul_exp p e ((Z.of_nat k' * e - (Z.of_nat k' - 1) * 0) mod (p - 1)))).
           { unfold rd_fp_exp, sbp_fp_mul_exp. rewrite line_add_mod_zero, Zplus_mod_idemp_r, !Z.mod_mod by lia. reflexivity. }
           rewrite Hstep.
           eapply res_eq_trans; [apply Hmul |].
           rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
           apply res_mul_compat; [lia | apply res_eq_refl | apply IH].
      * intros Hhalf e.
        eapply res_eq_trans; [apply Hmul |].
        eapply res_eq_trans with (b := rd_fp_exp p g e * (- 1)); [apply res_mul_compat; [lia | apply res_eq_refl | ] |].
        -- unfold rd_fp_exp.
           assert (Heven : 2 * ((p - 1) / 2) = p - 1).
           { assert (Hodd : Z.odd p = true).
             { destruct (Z.odd p) eqn:Ho; [reflexivity |]. exfalso.
               assert (Hev : Z.even p = true) by (rewrite <- Z.negb_odd, Ho; reflexivity).
               apply Z.even_spec in Hev as [q Hq].
               destruct Hp as [_ Hrel]. apply (Hrel 2 ltac:(lia)). exists q. lia. }
             apply Z.odd_spec in Hodd as [m Hm].
             replace ((p - 1) / 2) with m by (apply Z.div_unique with 0; lia). lia. }
           rewrite (Z.mod_small ((p - 1) / 2) (p - 1)) by lia. rewrite Hhalf.
           apply res_eq_iff_divide; [lia | exists 1; ring].
        -- replace (rd_fp_exp p g e * - 1) with (- rd_fp_exp p g e) by ring. apply res_eq_refl.
Qed.

(** ========================================================================= *)
(** 3. CONSTRUCTIVE CARRIERS OF [SbpTwoReadingFp W p]                         *)
(** ========================================================================= *)

(** 3A. Pure P00G Two-Readings Carrier (ZERO Z.mul, ZERO kuttaka_mod_inv):
        uses [line_add_mod 0 p] / [line_sub_mod 0 p] for add/sub and
        [line_add_mod 0 (p - 1)] / [line_sub_mod 0 (p - 1)] for mul/div. *)
Definition sbp_two_readings_dlog_carrier
  (W : nat) (p g : Z) (dlog : Z -> Z)
  (HW : (3 <= W)%nat) (Hp : Z.prime p) (Hp2 : 2 < p)
  (Hfit : p <= 2 ^ Z.of_nat W - 3)
  (Hgord : (g ^ (p - 1)) mod p = 1) (Hgnz : g mod p <> 0)
  (Hdlog : forall c, sbp_fp_code_valid W p c -> sbp_code_to_z W c <> 0 ->
             res_eq p (rd_fp_exp p g (dlog c)) (sbp_code_to_z W c))
  : SbpTwoReadingFp W p.
Proof.
  pose proof (sbp_fp_two_readings_native p g Hp Hp2 Hgord Hgnz)
    as [_ [_ [Hmul [_ [Hdiv _]]]]].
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
  - intros ca cb _ _. apply sbp_fp_of_Z_valid; assumption.
  - intros ca cb _ _. apply sbp_fp_of_Z_valid; assumption.
  - intros ca cb Ha Hb.
    pose proof (sbp_sent_range W HW) as [Hz_rng _].
    pose proof (sbp_z_code_range W ca HW (proj1 Ha)) as Hca_rng.
    pose proof (sbp_z_code_range W cb HW (proj1 Hb)) as Hcb_rng.
    rewrite (sbp_xor_clz_match_bool W ca c_zero Hca_rng Hz_rng).
    rewrite (sbp_xor_clz_match_bool W cb c_zero Hcb_rng Hz_rng).
    assert (Hc0_val : sbp_fp_code_valid W p c_zero)
      by (split; [left; reflexivity |
          unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz_rng Hz_rng), Z.eqb_refl; lia]).
    assert (Hc0_z : sbp_code_to_z W c_zero = 0)
      by (unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz_rng Hz_rng), Z.eqb_refl; reflexivity).
    destruct (Z.eqb_spec ca c_zero) as [-> | Hca_nz];
    destruct (Z.eqb_spec cb c_zero) as [-> | Hcb_nz]; cbn [orb].
    + split; [exact Hc0_val | rewrite Hc0_z; apply res_eq_refl].
    + split; [exact Hc0_val | rewrite Hc0_z, Z.mul_0_l; apply res_eq_refl].
    + split; [exact Hc0_val | rewrite Hc0_z, Z.mul_0_r; apply res_eq_refl].
    + assert (Hza : sbp_code_to_z W ca <> 0)
        by (intro H0; apply Hca_nz; rewrite <- (proj1 (sbp_z_code_roundtrip W ca HW (proj1 Ha))), H0; reflexivity).
      assert (Hzb : sbp_code_to_z W cb <> 0)
        by (intro H0; apply Hcb_nz; rewrite <- (proj1 (sbp_z_code_roundtrip W cb HW (proj1 Hb))), H0; reflexivity).
      destruct (sbp_fp_of_Z_valid W p (rd_fp_exp p g (sbp_fp_mul_exp p (dlog ca) (dlog cb))) HW Hp Hp2 Hfit)
        as [Hv Hr].
      split; [exact Hv |].
      eapply res_eq_trans; [exact Hr |].
      eapply res_eq_trans; [apply Hmul |].
      apply res_mul_compat; [lia | apply Hdlog; assumption | apply Hdlog; assumption].
  - intros ca cb Ha Hb Hbnz.
    pose proof (sbp_sent_range W HW) as [Hz_rng _].
    pose proof (sbp_z_code_range W ca HW (proj1 Ha)) as Hca_rng.
    rewrite (sbp_xor_clz_match_bool W ca c_zero Hca_rng Hz_rng).
    assert (Hc0_val : sbp_fp_code_valid W p c_zero)
      by (split; [left; reflexivity |
          unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz_rng Hz_rng), Z.eqb_refl; lia]).
    assert (Hc0_z : sbp_code_to_z W c_zero = 0)
      by (unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz_rng Hz_rng), Z.eqb_refl; reflexivity).
    destruct (Z.eqb_spec ca c_zero) as [-> | Hca_nz].
    + split; [exact Hc0_val | rewrite Hc0_z, Z.mul_0_l; apply res_eq_refl].
    + assert (Hza : sbp_code_to_z W ca <> 0)
        by (intro H0; apply Hca_nz; rewrite <- (proj1 (sbp_z_code_roundtrip W ca HW (proj1 Ha))), H0; reflexivity).
      assert (Hzb : sbp_code_to_z W cb <> 0)
        by (intro H0; apply Hbnz; rewrite H0; apply Zmod_0_l).
      destruct (sbp_fp_of_Z_valid W p (rd_fp_exp p g (sbp_fp_div_exp p (dlog ca) (dlog cb))) HW Hp Hp2 Hfit)
        as [Hv Hr].
      split; [exact Hv |].
      eapply res_eq_trans.
      * apply res_mul_compat; [lia | exact Hr | apply res_eq_sym; apply Hdlog; assumption].
      * eapply res_eq_trans; [apply Hdiv | apply Hdlog; assumption].
Defined.

(** 3B. Universal P00G SBP Prime-Field Carrier (works for any odd prime p
        fitting in W bits, including 32-bit BN32 and 256-bit BN254). *)
Lemma kuttaka_mod_inv_res_eq : forall p a,
  Z.prime p -> a mod p <> 0 ->
  res_eq p (a * kuttaka_mod_inv p a) 1.
Proof.
  intros p a Hp Ha.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold res_eq, res_red.
  rewrite (kuttaka_mod_inv_prime_spec p a Hp Ha).
  symmetry. apply Z.mod_small; lia.
Qed.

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
  - intros ca cb _ _. apply sbp_fp_of_Z_valid; assumption.
  - intros ca cb _ _. apply sbp_fp_of_Z_valid; assumption.
  - intros ca cb _ _. apply sbp_fp_of_Z_valid; assumption.
  - intros ca cb _ _ Hbnz.
    destruct (sbp_fp_of_Z_valid W p (sbp_code_to_z W ca * kuttaka_mod_inv p (sbp_code_to_z W cb)) HW Hp Hp2 Hfit)
      as [Hv Hr].
    split; [exact Hv |].
    eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hr | apply res_eq_refl] |].
    replace (sbp_code_to_z W ca * kuttaka_mod_inv p (sbp_code_to_z W cb) * sbp_code_to_z W cb)
      with (sbp_code_to_z W ca * (sbp_code_to_z W cb * kuttaka_mod_inv p (sbp_code_to_z W cb))) by ring.
    eapply res_eq_trans.
    + apply res_mul_compat; [lia | apply res_eq_refl | apply kuttaka_mod_inv_res_eq; assumption].
    + replace (sbp_code_to_z W ca * 1) with (sbp_code_to_z W ca) by ring; apply res_eq_refl.
Defined.

(** ========================================================================= *)
(** 4. UNIFIED P00F TWO-READINGS, P00G DOMAINS & N06 REBASE-ENCODING LAWS     *)
(** ========================================================================= *)

Theorem sbp_two_readings_rebase_laws : forall (Q lnB : R) (I L Wb : Z) (p : Z),
  (0 < Q)%R -> (0 < lnB)%R -> (3 <= Wb)%Z -> 0 < p ->
  (forall da db,
     geo Q lnB (da + db) = (geo Q lnB da * geo Q lnB db)%R /\
     off Q lnB (da + db) = (off Q lnB da + off Q lnB db)%R) /\
  (forall d,
     geo Q lnB (- d) = (/ geo Q lnB d)%R /\
     off Q lnB (- d) = (- off Q lnB d)%R) /\
  (forall a b,
     madd I L a b = (sadd (W.msb I L) a b - (W.one I L - W.msb I L))%Z) /\
  (forall c d, off Q lnB (c * d) = (c * off Q lnB d)%R) /\
  (native_ops R Rmult 1%R Rinv (rd_log Q lnB) /\
   native_ops R Rplus 0%R Ropp (rd_lin Q lnB) /\
   native_ops Z (line_add_mod 0 p) 0%Z (line_reflect_mod 0 p) (rd_ang_mod p)) /\
  (forall beta, is_rebase_code Wb beta ->
     rebase_alpha Q lnB Wb (not_rebase Wb beta) = (/ rebase_alpha Q lnB Wb beta)%R).
Proof.
  intros Q lnB I L Wb p HQ HB HWb Hp.
  split; [intros da db; exact (one_op_two_readings Q lnB HQ da db) |].
  split; [intros d; exact (one_neg_two_readings Q lnB HQ d) |].
  split; [intros a b; exact (the_two_adds_differ_by_the_mirror_gap I L a b) |].
  split; [intros c d; exact (rebase_preserves_offset_reading Q lnB HQ c d) |].
  split; [exact (number_line_domains Q lnB p HQ Hp) |].
  intros beta Hb. exact (not_rebase_is_exact_inverse Q lnB HQ Wb HWb beta Hb).
Qed.
