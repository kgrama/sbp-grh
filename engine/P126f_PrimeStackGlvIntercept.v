(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126f_PrimeStackGlvIntercept.v — Intercept of the Prime Base Stack
 *   ([P02c_PrimeStack]) with SBP-Native GLV Elliptic Curves ([P126]).
 *
 *  Composes four unconditional bridges on the same SBP word line:
 *    1. Prime Gray LSB ([P02c1]) <-> [j = 1728] GLV order-4 splitting ([P126e])
 *       and [mod 3] offset read <-> [j = 0] GLV order-3 splitting ([P126d]).
 *    2. Prime Polar Cylinder phase ([P02c2]) = [sbp_mod_g_offset_read (Ft Wt)]
 *       preserving [p mod 4] in the bottom 2 bits ([P126b]).
 *    3. Full Prime Complex Spiral ([P02c3]) + three-modulus ECC offset reads
 *       ([p], [p - 1], [n]) + GLV scalar decomposition onto [W_s]-bit SBP words.
 *    4. Concrete machine-checked intercept on [E53] ([p = 53, n = 17, lam = 13]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import P00_NumberLine P00C_Integers P00E_NumberLineOps
                        P00G_ReadingDomains P00J_PolarMirrorCylinder
                        P00K_GrayPolarCylinder
                        N01_SignMirrorLine N05_ContinuousLine N07_ComplexLine N12_QuadraticLine
                        N13_SignedCFLine N19_ResidueModLine
                        P02c_PrimeStack
                        P03d_PrimeKuttakaCF
                        P126_GlvEllipticCurve.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. PRIME GRAY LSB & [mod 3] OFFSET READ SELECT GLV ENDOMORPHISMS          *)
(** ========================================================================= *)

Lemma prime_at_Zprime :
  forall (X k : nat),
    (k < length (primes_up_to X))%nat ->
    Z.prime (Z.of_nat (prime_at X k)).
Proof.
  intros X k Hk.
  exact (is_prime_b_Zprime (prime_at X k) (proj2 (prime_at_is_prime X k Hk))).
Qed.

Theorem pgray_lsb_selects_glv_j1728 :
  forall (X k : nat),
    (k < length (primes_up_to X))%nat ->
    (2 < prime_at X k)%nat ->
    let p := prime_at X k in
    let pZ := Z.of_nat p in
    (Z.testbit (pgray_val p) 0 = true <-> pZ mod 4 = 1) /\
    (Z.testbit (pgray_val p) 0 = true -> qleg pZ (- 1) = 1) /\
    (Z.testbit (pgray_val p) 0 = true ->
       let e_ip := (pZ - 1) / 4 in
       4 * e_ip = pZ - 1 /\
       forall e : Z,
         sbp_mod_g_offset_read (pZ - 1)
           (sbp_fp_mul_exp pZ (sbp_fp_mul_exp pZ e e_ip) e_ip) =
           sbp_mod_g_offset_read (pZ - 1) (sbp_fp_mul_exp pZ e ((pZ - 1) / 2)) /\
         sbp_mod_g_offset_read (pZ - 1)
           (sbp_fp_mul_exp pZ
              (sbp_fp_mul_exp pZ
                 (sbp_fp_mul_exp pZ (sbp_fp_mul_exp pZ e e_ip) e_ip) e_ip) e_ip) =
           sbp_mod_g_offset_read (pZ - 1) e).
Proof.
  intros X k Hk Hgt2 p pZ.
  assert (HpZ2 : 2 < pZ) by (unfold pZ, p; lia).
  pose proof (prime_at_Zprime X k Hk) as HpZ.
  destruct (pgray_val_odd_prime_lsb_is_mod4 X k Hk Hgt2) as [Hbt _].
  assert (Hmod_eq : pZ mod 4 = Z.of_nat (p mod 4)).
  { unfold pZ; replace 4 with (Z.of_nat 4) at 1 by reflexivity.
    rewrite <- Nat2Z.inj_mod; reflexivity. }
  assert (Hiff : Z.testbit (pgray_val p) 0 = true <-> pZ mod 4 = 1).
  { rewrite Hmod_eq; fold p in Hbt. split; intro H.
    - rewrite (proj1 Hbt H); reflexivity.
    - apply (proj2 Hbt); lia. }
  split; [exact Hiff |].
  split.
  - intro Hbit.
    exact (sbp_glv_j1728_ip_exists_qleg pZ HpZ ltac:(lia) (proj1 Hiff Hbit)).
  - intro Hbit. cbv zeta. set (e_ip := (pZ - 1) / 4).
    pose proof (proj1 Hiff Hbit) as Hm4.
    assert (H4e : 4 * e_ip = pZ - 1).
    { pose proof (Z.div_mod pZ 4 ltac:(lia)) as Hdm; rewrite Hm4 in Hdm.
      unfold e_ip.
      replace (pZ - 1) with ((pZ / 4) * 4) by lia.
      rewrite Z.div_mul by lia. ring. }
    split; [exact H4e |].
    intro e.
    exact (sbp_glv_j1728_phi_exp_order4 pZ e_ip e ltac:(lia) (or_introl H4e)).
Qed.

Theorem offset_read_mod3_selects_glv_j0 :
  forall (X k : nat),
    (k < length (primes_up_to X))%nat ->
    (3 < prime_at X k)%nat ->
    let pZ := Z.of_nat (prime_at X k) in
    sbp_mod_g_offset_read 3 pZ = 1 ->
    let e_beta := (pZ - 1) / 3 in
    3 * e_beta = pZ - 1 /\
    forall e : Z,
      sbp_mod_g_offset_read (pZ - 1)
        (sbp_fp_mul_exp pZ
           (sbp_fp_mul_exp pZ (sbp_fp_mul_exp pZ e e_beta) e_beta) e_beta) =
      sbp_mod_g_offset_read (pZ - 1) e.
Proof.
  intros X k Hk Hgt3 pZ Hm3. cbv zeta. set (e_beta := (pZ - 1) / 3).
  assert (HpZ3 : 3 < pZ) by (unfold pZ; lia).
  unfold sbp_mod_g_offset_read, rd_ang_mod in Hm3.
  assert (H3e : 3 * e_beta = pZ - 1).
  { pose proof (Z.div_mod pZ 3 ltac:(lia)) as Hdm; rewrite Hm3 in Hdm.
    unfold e_beta.
    replace (pZ - 1) with ((pZ / 3) * 3) by lia.
    rewrite Z.div_mul by lia. ring. }
  split; [exact H3e |].
  intro e.
  exact (sbp_glv_j0_phi_exp_order3 pZ e_beta e ltac:(lia) H3e).
Qed.

(** ========================================================================= *)
(** 2. PRIME POLAR PHASE = [sbp_mod_g_offset_read (Ft Wt)]                    *)
(** ========================================================================= *)

Theorem ppolar_phase_is_mod_Ft_offset_read :
  forall (Wt : Z) (p : nat),
    2 <= Wt ->
    ppolar_phase Wt p = sbp_mod_g_offset_read (Ft Wt) (Z.of_nat p) /\
    native_ops Z (line_add_mod 0 (Ft Wt)) 0 (line_reflect_mod 0 (Ft Wt))
               (sbp_mod_g_offset_read (Ft Wt)) /\
    (ppolar_phase Wt p) mod 4 = (Z.of_nat p) mod 4.
Proof.
  intros Wt p HWt.
  assert (HFt_pos : 0 < Ft Wt) by (unfold Ft; apply Z.pow_pos_nonneg; lia).
  assert (HFt4 : Ft Wt = 4 * Qt Wt) by exact (Ft_is_4Qt Wt HWt).
  split; [reflexivity |].
  split; [exact (angular_offsets_native (Ft Wt) HFt_pos) |].
  unfold ppolar_phase.
  pose proof (Z.div_mod (Z.of_nat p) (Ft Wt) ltac:(lia)) as Hdm.
  rewrite Hdm at 2.
  rewrite HFt4 at 2.
  replace (4 * Qt Wt * (Z.of_nat p / Ft Wt) + Z.of_nat p mod Ft Wt)
    with (Z.of_nat p mod Ft Wt + (Qt Wt * (Z.of_nat p / Ft Wt)) * 4) by ring.
  symmetry; apply Z_mod_plus_full.
Qed.

(** ========================================================================= *)
(** 3. FULL PRIME STACK x GLV SCALAR & THREE-MODULUS OFFSET INTERCEPT         *)
(** ========================================================================= *)

Theorem prime_stack_glv_full_intercept :
  forall (Wr_n Wt_n W_s X k : nat) (n lam g : Z) (V : mat2) (Q lnB : R),
    let Wr := Z.of_nat Wr_n in
    let Wt := Z.of_nat Wt_n in
    3 <= Wr -> 2 <= Wt -> (3 <= W_s)%nat ->
    (k < length (primes_up_to X))%nat ->
    (2 < prime_at X k)%nat ->
    0 <= Z.of_nat k < Hr Wr - 2 ->
    glv_basis_valid n lam V ->
    Z.abs (m11 V) + Z.abs (m12 V) <= 2 * (2 ^ (Z.of_nat W_s - 1) - 2) ->
    Z.abs (m21 V) + Z.abs (m22 V) <= 2 * (2 ^ (Z.of_nat W_s - 1) - 2) ->
    (0 < Q)%R -> (0 < lnB)%R ->
    let p := prime_at X k in
    let pZ := Z.of_nat p in
    (* 1. Prime Gray 1-bit step *)
    (let d := Z.lxor (pgray_idx k) (pgray_idx (S k)) in
       d <> 0 /\ Z.land d (d - 1) = 0) /\
    (* 2. Prime Gray polar 2-bit packed reciprocal *)
    Z.lxor (2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1)) (pack_polar Wt (ppolar_gray Wr Wt k p)) =
      pack_polar Wt (cyl_gray_encode (cyl_not_recip Wr Wt (ppolar_pt Wr Wt k p))) /\
    (* 3. Prime complex spiral 1-bit MSB reciprocal & mirror placement *)
    gray_encode (cx_recip Wr Wt (pcx_word Wr Wt k p)) =
      not_msb (Wr + Wt) (gray_encode (pcx_word Wr Wt k p)) /\
    (u_sign_mirror < embed_u (Wr + Wt) (pcx_word Wr Wt k p))%R /\
    (* 4. Three-modulus ECC offset reads & rd_fp_exp invariance *)
    native_ops Z (line_add_mod 0 pZ) 0 (line_reflect_mod 0 pZ) (sbp_mod_g_offset_read pZ) /\
    native_ops Z (line_add_mod 0 (pZ - 1)) 0 (line_reflect_mod 0 (pZ - 1)) (sbp_mod_g_offset_read (pZ - 1)) /\
    native_ops Z (line_add_mod 0 n) 0 (line_reflect_mod 0 n) (sbp_mod_g_offset_read n) /\
    (forall e : Z, rd_fp_exp pZ g (sbp_mod_g_offset_read (pZ - 1) e) = rd_fp_exp pZ g e) /\
    (* 5. GLV scalar decomposition matches mod n offset read & encodes on W_s-bit line *)
    (forall s : Z,
       let (k1, k2) := glv_decompose V s in
       sbp_mod_g_offset_read n (k1 + k2 * lam) = sbp_mod_g_offset_read n s /\
       sbp_z_code_valid W_s (sbp_z_to_code W_s k1) /\
       sbp_z_code_valid W_s (sbp_z_to_code W_s k2)).
Proof.
  intros Wr_n Wt_n W_s X k n lam g V Q lnB Wr Wt
         HWr HWt HWs Hk Hgt2 Hkr Hval Hb1 Hb2 HQ HlnB p pZ.
  assert (HpZ2 : 2 < pZ) by (unfold pZ, p; lia).
  pose proof (prime_at_Zprime X k Hk) as HpZ.
  pose proof (proj1 Hval) as Hn_pos.
  pose proof (pgray_idx_step_1bit k) as Hstep.
  destruct (ppolar_gray_roundtrip_and_2bit_recip Wr_n Wt_n k p HWr HWt Hkr)
    as [_ [H2bit _]].
  destruct (pcx_gray_1bit_recip_and_roundtrip Wr_n Wt_n k p HWr HWt Hkr)
    as [_ [H1bit _]].
  destruct (pcx_embed_u_above_mirror_and_recip Wr Wt k p HWr HWt Hkr)
    as [_ [Hgt_mir _]].
  destruct (sbp_ecc_three_mod_offset_reads pZ n g Q lnB HpZ ltac:(lia) Hn_pos HQ HlnB)
    as [Hnp [Hnpm [Hnn [_ [Hexp_inv _]]]]].
  split; [exact Hstep |].
  split; [exact H2bit |].
  split; [exact H1bit |].
  split; [exact Hgt_mir |].
  split; [exact Hnp |].
  split; [exact Hnpm |].
  split; [exact Hnn |].
  split; [exact Hexp_inv |].
  intro s.
  pose proof (sbp_glv_decompose_to_integer_line W_s n lam V s HWs Hval Hb1 Hb2) as Hdec.
  destruct (glv_decompose V s) as [k1 k2].
  destruct Hdec as [Hv1 [_ [Hv2 [_ Hres]]]].
  exact (conj Hres (conj Hv1 Hv2)).
Qed.

(** ========================================================================= *)
(** 4. CONCRETE MACHINE-CHECKED INTERCEPT ON [E53] ([p=53, n=17, lam=13])     *)
(** ========================================================================= *)

Theorem e53_prime_stack_glv_intercept :
  Z.testbit (pgray_val 53%nat) 0 = true /\
  qleg 53 (- 1) = 1 /\
  ppolar_phase 4 53%nat = sbp_mod_g_offset_read 16 53 /\
  sbp_mod_g_offset_read 16 53 = 5 /\
  (forall e : Z, rd_fp_exp 53 2 (sbp_mod_g_offset_read 52 e) = rd_fp_exp 53 2 e) /\
  (forall s : Z,
     let (k1, k2) := glv_decompose e53_V s in
     sbp_mod_g_offset_read 17 (k1 + k2 * 13) = sbp_mod_g_offset_read 17 s /\
     sbp_z_code_valid 4%nat (sbp_z_to_code 4%nat k1) /\
     sbp_z_code_valid 4%nat (sbp_z_to_code 4%nat k2)).
Proof.
  pose proof Zprime_53 as Hp53.
  assert (HvalV : glv_basis_valid 17 13 e53_V)
    by (repeat split;
        [unfold glv_in_ker, e53_V; cbn; exists 1; ring
        | unfold glv_in_ker, e53_V; cbn; exists 3; ring
        | unfold mat2_det, e53_V; cbn; lia]).
  split; [exact (proj2 (proj1 (gray_lsb_of_mod4 53%nat eq_refl)) eq_refl) |].
  split; [exact (sbp_glv_j1728_ip_exists_qleg 53 Hp53 ltac:(lia) eq_refl) |].
  split; [reflexivity |].
  split; [reflexivity |].
  split.
  - intro e. unfold rd_fp_exp, sbp_mod_g_offset_read, rd_ang_mod.
    rewrite Z.mod_mod by lia; reflexivity.
  - intro s.
    pose proof (sbp_glv_decompose_to_integer_line 4%nat 17 13 e53_V s ltac:(lia) HvalV
                  ltac:(unfold e53_V; cbn; lia) ltac:(unfold e53_V; cbn; lia)) as Hdec.
    destruct (glv_decompose e53_V s) as [k1 k2].
    destruct Hdec as [Hv1 [_ [Hv2 [_ Hres]]]].
    exact (conj Hres (conj Hv1 Hv2)).
Qed.
