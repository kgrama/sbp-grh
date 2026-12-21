(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126_GlvEllipticCurve.v — SBP-Native GLV Elliptic Curves (Umbrella):
 *   2D Kernel Lattice, Kuttaka Short Basis, Babai Rounding on the SBP
 *   Integer Line, [P00O] Subgroup Native Chart, Real-Field Rebase Bridge,
 *   and Concrete 8/4, 32/16, 256/128 Verified GLV Curves (E53, BN32, BN254).
 *
 *  Re-exports [P126a_SbpFpIntegerLine], [P126b_TwoReadingsField],
 *  [P126c_SbpEllipticCurve], [P126d_GlvEndoJ0], and [P126e_GlvEndoJ1728].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Setoid Morphisms Lra Lia.
From SBP Require Export P126a_SbpFpIntegerLine P126b_TwoReadingsField
                        P126c_SbpEllipticCurve P126d_GlvEndoJ0 P126e_GlvEndoJ1728.
From SBP Require Import P00_NumberLine P00C_Integers P00E_NumberLineOps
                        P00G_ReadingDomains P00O_UniversalDomains N06_RebaseLine
                        N09a_PrimeSieveLine N12_QuadraticLine N13_SignedCFLine
                        N13a_KuttakaSolverLine N17a_LatticeCovolumeLine N19_ResidueModLine
                        N30_EllipticLine N30a_WeierstrassLatticeLine
                        P85s_HeterodyneSum P96d_CFChainSelect.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. GLV 2D KERNEL LATTICE, KUTTAKA BASIS, BABAI ROUNDING & SBP SCALARS     *)
(** ========================================================================= *)

Definition glv_in_ker (n lam : Z) (v : Z * Z) : Prop := (n | fst v + snd v * lam).

Definition glv_basis_valid (n lam : Z) (V : mat2) : Prop :=
  0 < n /\ glv_in_ker n lam (m11 V, m21 V) /\ glv_in_ker n lam (m12 V, m22 V) /\ mat2_det V <> 0.

Theorem glv_short_vector_exists : forall (m R_box : nat) (lam : Z),
  0 < Z.of_nat m -> (m < S R_box * S R_box)%nat ->
  exists x y : Z,
    (x <> 0 \/ y <> 0) /\ Z.abs x <= Z.of_nat R_box /\ Z.abs y <= Z.of_nat R_box /\
    glv_in_ker (Z.of_nat m) lam (x, y).
Proof.
  intros m R_box lam Hm Hcard.
  destruct (minkowski_mod_lattice_collision m R_box 1 lam Hm Hcard) as [x [y [Hnz [Hx [Hy Hdiv]]]]].
  exists x, y. repeat split; try assumption.
  unfold glv_in_ker; cbn [fst snd]. replace (x + y * lam) with (1 * x + lam * y) by ring. exact Hdiv.
Qed.

Definition glv_kuttaka_basis (steps : nat) (n lam : Z) : mat2 :=
  let st := kuttaka_ext_iter steps n lam in
  mk_mat2 (ke_a st) (ke_b st) (- m12 (ke_M st)) (- m22 (ke_M st)).

Theorem glv_kuttaka_basis_spec : forall (steps : nat) (n lam : Z),
  0 < n -> let V := glv_kuttaka_basis steps n lam in glv_basis_valid n lam V /\ lat_covol V = n.
Proof.
  intros steps n lam Hn V.
  destruct (kuttaka_bezout_mirror_inv steps n lam) as [Ha [Hb Hdet]].
  set (st := kuttaka_ext_iter steps n lam) in *.
  assert (Hcov : lat_covol V = n).
  { unfold lat_covol, V, glv_kuttaka_basis, mat2_det; cbn [m11 m12 m21 m22]. fold st. rewrite Ha, Hb.
    replace ((m11 (ke_M st) * n + m12 (ke_M st) * lam) * - m22 (ke_M st) -
             (m21 (ke_M st) * n + m22 (ke_M st) * lam) * - m12 (ke_M st))
      with (- mat2_det (ke_M st) * n) by (unfold mat2_det; ring).
    rewrite Hdet, Z.abs_mul, Z.abs_opp, Z_abs_neg1_pow, Z.abs_eq by lia. ring. }
  split; [| exact Hcov].
  split; [exact Hn | split; [unfold glv_in_ker, V, glv_kuttaka_basis; cbn [fst snd m11 m21]; fold st; rewrite Ha; exists (m11 (ke_M st)); ring |
          split; [unfold glv_in_ker, V, glv_kuttaka_basis; cbn [fst snd m12 m22]; fold st; rewrite Hb; exists (m21 (ke_M st)); ring |
                  unfold lat_covol in Hcov; lia]]].
Qed.

Definition glv_decompose (V : mat2) (k : Z) : Z * Z :=
  let D := mat2_det V in
  let c1 := sdiv_z (m22 V * k) D in
  let c2 := sdiv_z (- m21 V * k) D in
  (k - c1 * m11 V - c2 * m12 V, - c1 * m21 V - c2 * m22 V).

Theorem glv_decompose_spec : forall n lam V k,
  glv_basis_valid n lam V ->
  let (k1, k2) := glv_decompose V k in
  res_eq n (k1 + k2 * lam) k /\
  2 * Z.abs k1 <= Z.abs (m11 V) + Z.abs (m12 V) /\
  2 * Z.abs k2 <= Z.abs (m21 V) + Z.abs (m22 V).
Proof.
  intros n lam V k [Hn [[q1 Hq1] [[q2 Hq2] Hdet]]]. cbn [fst snd] in Hq1, Hq2.
  unfold glv_decompose. set (D := mat2_det V) in *.
  set (c1 := sdiv_z (m22 V * k) D). set (c2 := sdiv_z (- m21 V * k) D).
  set (r1 := srem_z (m22 V * k) D). set (r2 := srem_z (- m21 V * k) D).
  pose proof (srem_z_abs_half (m22 V * k) D Hdet) as Hr1.
  pose proof (srem_z_abs_half (- m21 V * k) D Hdet) as Hr2.
  pose proof (sdiv_srem_z_eq (m22 V * k) D) as He1.
  pose proof (sdiv_srem_z_eq (- m21 V * k) D) as He2.
  assert (HDpos : 0 < Z.abs D) by lia.
  assert (Hbound : forall a b x, D * x = a * r1 + b * r2 -> 2 * Z.abs x <= Z.abs a + Z.abs b).
  { intros a b x Hx.
    pose proof (Z.mul_le_mono_nonneg_l _ _ (Z.abs a) (Z.abs_nonneg a) Hr1) as H1.
    pose proof (Z.mul_le_mono_nonneg_l _ _ (Z.abs b) (Z.abs_nonneg b) Hr2) as H2.
    pose proof (Z.abs_triangle (a * r1) (b * r2)) as Htr. rewrite !Z.abs_mul in Htr.
    apply (proj2 (Z.mul_le_mono_pos_l (2 * Z.abs x) (Z.abs a + Z.abs b) (Z.abs D) HDpos)).
    replace (Z.abs D * (2 * Z.abs x)) with (2 * Z.abs (D * x)) by (rewrite Z.abs_mul; ring).
    rewrite Hx. replace (Z.abs D * (Z.abs a + Z.abs b)) with (Z.abs a * Z.abs D + Z.abs b * Z.abs D) by ring. lia. }
  repeat split.
  - apply res_eq_iff_divide; [exact Hn | exists (- c1 * q1 - c2 * q2)].
    replace (k - c1 * m11 V - c2 * m12 V + (- c1 * m21 V - c2 * m22 V) * lam - k)
      with (- c1 * (m11 V + m21 V * lam) - c2 * (m12 V + m22 V * lam)) by ring.
    rewrite Hq1, Hq2. ring.
  - apply Hbound. replace r1 with (m22 V * k - c1 * D) by (fold c1 r1 D in He1; lia).
    replace r2 with (- m21 V * k - c2 * D) by (fold c2 r2 D in He2; lia). unfold D, mat2_det; ring.
  - apply Hbound. replace r1 with (m22 V * k - c1 * D) by (fold c1 r1 D in He1; lia).
    replace r2 with (- m21 V * k - c2 * D) by (fold c2 r2 D in He2; lia). unfold D, mat2_det; ring.
Qed.

Theorem sbp_glv_decompose_to_integer_line : forall (W_s : nat) n lam V k,
  (3 <= W_s)%nat -> let half_s := 2 ^ (Z.of_nat W_s - 1) in
  glv_basis_valid n lam V ->
  Z.abs (m11 V) + Z.abs (m12 V) <= 2 * (half_s - 2) ->
  Z.abs (m21 V) + Z.abs (m22 V) <= 2 * (half_s - 2) ->
  let (k1, k2) := glv_decompose V k in
  sbp_z_code_valid W_s (sbp_z_to_code W_s k1) /\ sbp_code_to_z W_s (sbp_z_to_code W_s k1) = k1 /\
  sbp_z_code_valid W_s (sbp_z_to_code W_s k2) /\ sbp_code_to_z W_s (sbp_z_to_code W_s k2) = k2 /\
  res_eq n (k1 + k2 * lam) k.
Proof.
  intros W_s n lam V k HWs half_s Hval Hb1 Hb2.
  pose proof (glv_decompose_spec n lam V k Hval) as Hdec.
  destruct (glv_decompose V k) as [k1 k2]. destruct Hdec as [Hres [Hk1 Hk2]].
  destruct (sbp_z_roundtrip W_s k1 HWs ltac:(lia)), (sbp_z_roundtrip W_s k2 HWs ltac:(lia)).
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 2. ABSTRACT ABELIAN GROUP GLV & P00O SUBGROUP NATIVE CHART                *)
(** ========================================================================= *)

Record AbelianCurveGroup (G : Type) : Type := mk_acg {
  acg_zero : G;
  acg_add : G -> G -> G;
  acg_neg : G -> G;
  acg_assoc : forall a b c, acg_add (acg_add a b) c = acg_add a (acg_add b c);
  acg_comm : forall a b, acg_add a b = acg_add b a;
  acg_zero_l : forall a, acg_add acg_zero a = a;
  acg_neg_r : forall a, acg_add a (acg_neg a) = acg_zero
}.

Definition acg_zmul {G : Type} (grp : AbelianCurveGroup G) (k : Z) (P : G) : G :=
  if Z.ltb k 0 then acg_neg G grp (npow G (acg_add G grp) (acg_zero G grp) (Z.to_nat (- k)) P)
  else npow G (acg_add G grp) (acg_zero G grp) (Z.to_nat k) P.

Section AbelianGLV.
  Context {G : Type} (grp : AbelianCurveGroup G).
  Let zero := acg_zero G grp. Let add := acg_add G grp. Let neg := acg_neg G grp.

  Lemma acg_zero_r : forall a, add a zero = a.
  Proof. intro a. unfold add, zero. rewrite acg_comm. apply acg_zero_l. Qed.

  Lemma acg_neg_l : forall a, add (neg a) a = zero.
  Proof. intro a. unfold add, neg, zero. rewrite acg_comm. apply acg_neg_r. Qed.

  Lemma acg_neg_zero : neg zero = zero.
  Proof. rewrite <- (acg_zero_l G grp (neg zero)). apply acg_neg_r. Qed.

  Lemma acg_neg_invol : forall a, neg (neg a) = a.
  Proof.
    intro a. transitivity (add (add a (neg a)) (neg (neg a)));
      unfold add, neg, zero; [rewrite acg_neg_r, acg_zero_l | rewrite acg_assoc, acg_neg_r, acg_zero_r]; reflexivity.
  Qed.

  Lemma acg_neg_add : forall a b, neg (add a b) = add (neg a) (neg b).
  Proof.
    intros a b. symmetry.
    transitivity (add (add (neg (add a b)) (add a b)) (add (neg a) (neg b)));
      [rewrite acg_neg_l; symmetry; apply acg_zero_l |].
    unfold add, neg, zero.
    rewrite acg_assoc, (acg_comm _ _ a b), acg_assoc, <- (acg_assoc _ _ a (acg_neg G grp a) (acg_neg G grp b)),
            acg_neg_r, acg_zero_l, acg_neg_r. apply acg_zero_r.
  Qed.

  Lemma acg_nmul_zero : forall m, npow G add zero m zero = zero.
  Proof. induction m as [| m IH]; [reflexivity | cbn [npow]; rewrite IH; apply acg_zero_l]. Qed.

  Lemma acg_nmul_add : forall m n P, npow G add zero (m + n) P = add (npow G add zero m P) (npow G add zero n P).
  Proof.
    intros m n P.
    exact (npow_add G (fun _ => True) add zero P I I (fun _ _ _ _ => I)
                    (fun _ _ _ _ _ _ => acg_assoc G grp _ _ _) (fun _ _ => acg_zero_l G grp _) m n).
  Qed.

  Lemma acg_nmul_mul : forall m n P, npow G add zero (m * n) P = npow G add zero m (npow G add zero n P).
  Proof. induction m as [| m IH]; intros n P; cbn [Nat.mul npow]; [reflexivity | rewrite acg_nmul_add, IH; reflexivity]. Qed.

  Lemma acg_nmul_neg : forall k Q, neg (npow G add zero k Q) = npow G add zero k (neg Q).
  Proof.
    induction k as [| k IH]; intro Q; cbn [npow]; [apply acg_neg_zero | rewrite acg_neg_add, IH; reflexivity].
  Qed.

  Lemma acg_zmul_neg : forall k P, acg_zmul grp (- k) P = neg (acg_zmul grp k P).
  Proof.
    intros k P. unfold acg_zmul.
    destruct (Z.ltb_spec k 0), (Z.ltb_spec (- k) 0); try lia.
    - symmetry; apply acg_neg_invol.
    - rewrite Z.opp_involutive; reflexivity.
    - assert (k = 0) by lia; subst k. symmetry; apply acg_neg_zero.
  Qed.

  Lemma acg_zmul_add : forall a b P, acg_zmul grp (a + b) P = add (acg_zmul grp a P) (acg_zmul grp b P).
  Proof.
    assert (Hdiff : forall m n P, acg_zmul grp (Z.of_nat m - Z.of_nat n) P = add (npow G add zero m P) (neg (npow G add zero n P))).
    { intros m n P. unfold acg_zmul. destruct (Z.ltb_spec (Z.of_nat m - Z.of_nat n) 0).
      - replace (Z.to_nat (- (Z.of_nat m - Z.of_nat n))) with (n - m)%nat by lia.
        replace n with (m + (n - m))%nat at 2 by lia.
        rewrite acg_nmul_add, acg_neg_add. unfold add, neg, zero. rewrite <- acg_assoc, acg_neg_r, acg_zero_l. reflexivity.
      - replace (Z.to_nat (Z.of_nat m - Z.of_nat n)) with (m - n)%nat by lia.
        replace m with ((m - n) + n)%nat at 2 by lia.
        rewrite acg_nmul_add. unfold add, neg, zero. rewrite acg_assoc, acg_neg_r, acg_zero_r. reflexivity. }
    intros a b P. destruct (Z.le_gt_cases 0 a), (Z.le_gt_cases 0 b).
    - unfold acg_zmul. destruct (Z.ltb_spec (a + b) 0), (Z.ltb_spec a 0), (Z.ltb_spec b 0); try lia.
      replace (Z.to_nat (a + b)) with (Z.to_nat a + Z.to_nat b)%nat by lia. apply acg_nmul_add.
    - replace (a + b) with (Z.of_nat (Z.to_nat a) - Z.of_nat (Z.to_nat (- b))) by lia.
      rewrite Hdiff. unfold acg_zmul. destruct (Z.ltb_spec a 0), (Z.ltb_spec b 0); try lia; reflexivity.
    - rewrite Z.add_comm, (acg_comm G grp (acg_zmul grp a P)).
      replace (b + a) with (Z.of_nat (Z.to_nat b) - Z.of_nat (Z.to_nat (- a))) by lia.
      rewrite Hdiff. unfold acg_zmul. destruct (Z.ltb_spec b 0), (Z.ltb_spec a 0); try lia; reflexivity.
    - unfold acg_zmul. destruct (Z.ltb_spec (a + b) 0), (Z.ltb_spec a 0), (Z.ltb_spec b 0); try lia.
      replace (Z.to_nat (- (a + b))) with (Z.to_nat (- a) + Z.to_nat (- b))%nat by lia.
      rewrite acg_nmul_add, acg_neg_add. reflexivity.
  Qed.

  Lemma acg_zmul_mul : forall a b P, acg_zmul grp (a * b) P = acg_zmul grp a (acg_zmul grp b P).
  Proof.
    assert (Hnat : forall m n P, acg_zmul grp (Z.of_nat m * Z.of_nat n) P = acg_zmul grp (Z.of_nat m) (acg_zmul grp (Z.of_nat n) P)).
    { intros m n P. unfold acg_zmul. destruct (Z.ltb_spec (Z.of_nat m * Z.of_nat n) 0), (Z.ltb_spec (Z.of_nat m) 0), (Z.ltb_spec (Z.of_nat n) 0); try lia.
      rewrite <- Nat2Z.inj_mul, !Nat2Z.id. apply acg_nmul_mul. }
    intros a b P. destruct (Z.le_gt_cases 0 a), (Z.le_gt_cases 0 b).
    - rewrite <- (Z2Nat.id a ltac:(lia)), <- (Z2Nat.id b ltac:(lia)). apply Hnat.
    - replace (a * b) with (- (a * (- b))) by ring.
      rewrite acg_zmul_neg, <- (Z2Nat.id a ltac:(lia)), <- (Z2Nat.id (- b) ltac:(lia)), Hnat.
      replace b with (- (- b)) at 2 by ring. rewrite acg_zmul_neg.
      unfold acg_zmul. destruct (Z.ltb_spec (Z.of_nat (Z.to_nat a)) 0), (Z.ltb_spec (Z.of_nat (Z.to_nat (- b))) 0), (Z.ltb_spec (- b) 0); try lia.
      rewrite !Nat2Z.id. apply acg_nmul_neg.
    - replace (a * b) with (- ((- a) * b)) by ring.
      rewrite acg_zmul_neg, <- (Z2Nat.id (- a) ltac:(lia)), <- (Z2Nat.id b ltac:(lia)), Hnat.
      replace a with (- (- a)) at 2 by ring. rewrite acg_zmul_neg, !Z2Nat.id by lia. reflexivity.
    - replace (a * b) with ((- a) * (- b)) by ring.
      rewrite <- (Z2Nat.id (- a) ltac:(lia)), <- (Z2Nat.id (- b) ltac:(lia)), Hnat, !Z2Nat.id by lia.
      unfold acg_zmul. destruct (Z.ltb_spec (- a) 0), (Z.ltb_spec (- b) 0), (Z.ltb_spec a 0), (Z.ltb_spec b 0); try lia.
      symmetry; exact (eq_trans (f_equal neg (eq_sym (acg_nmul_neg _ _))) (acg_neg_invol _)).
  Qed.

  Lemma acg_zmul_mod : forall n a b P,
    0 < n -> acg_zmul grp n P = zero -> res_eq n a b -> acg_zmul grp a P = acg_zmul grp b P.
  Proof.
    intros n a b P Hn Hord Hres.
    apply res_eq_iff_divide in Hres as [q Hq]; [| exact Hn].
    replace a with (b + q * n) by lia.
    rewrite acg_zmul_add, acg_zmul_mul, Hord.
    unfold acg_zmul at 2. destruct (Z.ltb_spec q 0);
      [rewrite acg_nmul_zero; fold neg; rewrite acg_neg_zero | rewrite acg_nmul_zero]; apply acg_zero_r.
  Qed.

  Theorem glv_scalar_mul_eq : forall (phi : G -> G) (n lam : Z) (V : mat2) (P : G) (k : Z),
    glv_basis_valid n lam V -> acg_zmul grp n P = zero -> phi P = acg_zmul grp lam P ->
    let (k1, k2) := glv_decompose V k in
    acg_zmul grp k P = add (acg_zmul grp k1 P) (acg_zmul grp k2 (phi P)) /\
    2 * Z.abs k1 <= Z.abs (m11 V) + Z.abs (m12 V) /\
    2 * Z.abs k2 <= Z.abs (m21 V) + Z.abs (m22 V).
  Proof.
    intros phi n lam V P k Hval Hord Hphi.
    pose proof (glv_decompose_spec n lam V k Hval) as Hdec.
    destruct (glv_decompose V k) as [k1 k2]. destruct Hdec as [Hres [Hk1 Hk2]].
    repeat split; try assumption.
    rewrite Hphi, <- acg_zmul_mul, <- acg_zmul_add.
    exact (acg_zmul_mod n k (k1 + k2 * lam) P (proj1 Hval) Hord (res_eq_sym n _ _ Hres)).
  Qed.

  Theorem glv_subgroup_p00g_native : forall (n : Z) (P : G),
    0 < n -> acg_zmul grp n P = zero ->
    let rd := rd_cyc G add zero P n in
    native_ops G add zero neg rd /\
    (forall x y, rd (line_add_mod 0 n x y) = add (rd x) (rd y)) /\
    (forall x y, rd (line_sub_mod 0 n x y) = add (rd x) (neg (rd y))) /\
    (forall x,   rd (line_reflect_mod 0 n x) = neg (rd x)).
  Proof.
    intros n P Hn Hord rd.
    apply (cyclic_group_native_on_line G (fun _ => True) add zero neg P n);
      try assumption; try (intros; exact I); try (intros; apply acg_assoc);
      try (intros; apply acg_zero_l); try (intros; apply acg_zero_r);
      try (intros; apply acg_neg_l); try (intros; apply acg_neg_r).
    unfold acg_zmul in Hord. destruct (Z.ltb_spec n 0); [lia | exact Hord].
  Qed.
End AbelianGLV.

(** ========================================================================= *)
(** 3. REAL-FIELD SBP REBASE & LATTICE BRIDGE (N06, N30, N30a)                *)
(** ========================================================================= *)

Section RealGLVBridge.
  Local Open Scope R_scope.

  Definition glv_mat2_to_lattice_basis (V : mat2) (Hdet : mat2_det V <> 0%Z) : LatticeBasis 2.
  Proof.
    refine (mk_lattice_basis 2%nat (Nat.le_refl 2%nat)
      (fun i j => match i, j with 0%nat, 0%nat => IZR (m11 V) | 0%nat, 1%nat => IZR (m12 V)
                                 | 1%nat, 0%nat => IZR (m21 V) | 1%nat, 1%nat => IZR (m22 V) | _, _ => 0 end)
      (fun i j => let d := / IZR (mat2_det V) in
                  match i, j with 0%nat, 0%nat => d * IZR (m22 V) | 0%nat, 1%nat => d * (- IZR (m12 V))
                                | 1%nat, 0%nat => d * (- IZR (m21 V)) | 1%nat, 1%nat => d * IZR (m11 V) | _, _ => 0 end) _ _);
      (intros ? i Hi; assert (HD : IZR (mat2_det V) <> 0) by (apply not_0_IZR; exact Hdet);
       destruct i as [| [| i']]; [| | lia]; unfold mat_vec; cbn [rsum]; unfold mat2_det in HD |- *;
       rewrite ?minus_IZR, ?mult_IZR in HD |- *; field; exact HD).
  Defined.
End RealGLVBridge.

(** ========================================================================= *)
(** 4. CONCRETE MACHINE-CHECKED SBP GLV CURVES (8/4, 32/16, 256/128)          *)
(** ========================================================================= *)

Lemma Zprime_53 : Z.prime 53.
Proof. exact (proj1 (is_prime_natb_iff_Zprime 53%nat) eq_refl). Qed.

Definition e53_V   : mat2 := mk_mat2 4 (- 1) 1 4.
Definition e53_P   : Z * Z := sbp_ec_aff 8%nat 53 6 13.
Definition e53_cA  : Z := sbp_fp_of_Z 8%nat 53 1.
Definition e53_cip : Z := sbp_fp_of_Z 8%nat 53 23.
Definition e53_F   : SbpTwoReadingFp 8%nat 53 :=
  sbp_p00g_fp_carrier 8%nat 53 ltac:(lia) Zprime_53 ltac:(lia) ltac:(change (2 ^ Z.of_nat 8) with 256; lia).

Theorem glv_j1728_53_verified :
  Z.prime 53 /\ 53 <= 2 ^ Z.of_nat 8 - 3 /\ qleg 53 (- 1) = 1 /\
  res_eq 53 (23 * 23 + 1) 0 /\ res_eq 17 (13 * 13 + 1) 0 /\
  e53_P = (133, 140) /\ sbp_ec_on_curve 8%nat 53 e53_cA c_zero e53_P /\
  sbp_glv_j1728_phi 8%nat 53 e53_F e53_cip e53_P = (122, 109) /\
  sbp_glv_j1728_phi 8%nat 53 e53_F e53_cip (sbp_glv_j1728_phi 8%nat 53 e53_F e53_cip e53_P) = sbp_ec_neg 8%nat e53_P /\
  sbp_ec_neg 8%nat e53_P = (133, 115) /\
  (line_add_mod 0 52 18 26 = 44 /\ line_add_mod 0 52 24 39 = 11 /\
   (2 ^ 18) mod 53 = 6 /\ (2 ^ 24) mod 53 = 13 /\ (2 ^ 39) mod 53 = 23 /\
   (2 ^ 44) mod 53 = 47 /\ (2 ^ 11) mod 53 = 34) /\
  glv_basis_valid 17 13 e53_V /\ lat_covol e53_V = 17 /\
  (forall k : Z, let (k1, k2) := glv_decompose e53_V k in
     sbp_z_code_valid 4%nat (sbp_z_to_code 4%nat k1) /\ sbp_code_to_z 4%nat (sbp_z_to_code 4%nat k1) = k1 /\
     sbp_z_code_valid 4%nat (sbp_z_to_code 4%nat k2) /\ sbp_code_to_z 4%nat (sbp_z_to_code 4%nat k2) = k2 /\
     res_eq 17 (k1 + k2 * 13) k).
Proof.
  pose proof Zprime_53 as Hp53.
  assert (Hfit : 53 <= 2 ^ Z.of_nat 8 - 3) by (change (2 ^ Z.of_nat 8) with 256; lia).
  assert (HvalV : glv_basis_valid 17 13 e53_V)
    by (repeat split; [unfold glv_in_ker, e53_V; cbn; exists 1; ring | unfold glv_in_ker, e53_V; cbn; exists 3; ring | unfold mat2_det, e53_V; cbn; lia]).
  assert (Hip : res_eq 53 (23 * 23 + 1) 0) by (apply res_eq_iff_divide; [lia | exists 10; ring]).
  destruct (sbp_fp_of_Z_valid 8%nat 53 1 ltac:(lia) Hp53 ltac:(lia) Hfit) as [_ HrA].
  destruct (sbp_fp_of_Z_valid 8%nat 53 23 ltac:(lia) Hp53 ltac:(lia) Hfit) as [Hvip Hrip].
  destruct (sbp_fp_of_Z_valid 8%nat 53 6 ltac:(lia) Hp53 ltac:(lia) Hfit) as [Hvx Hrx].
  destruct (sbp_fp_of_Z_valid 8%nat 53 13 ltac:(lia) Hp53 ltac:(lia) Hfit) as [Hvy Hry].
  pose proof (proj2 (sbp_fp_zero_valid 8%nat 53 ltac:(lia) ltac:(lia))) as Hc0.
  assert (HP_on : sbp_ec_on_curve 8%nat 53 e53_cA c_zero e53_P).
  { right. unfold e53_P, sbp_ec_aff; cbn [fst snd].
    split; [exact Hvx | split; [exact Hvy |]].
    rewrite Hry, Hrx, HrA, Hc0. apply res_eq_iff_divide; [lia | exists (- 1); ring]. }
  assert (Hip_code : res_eq 53 (sbp_code_to_z 8%nat e53_cip * sbp_code_to_z 8%nat e53_cip + 1) 0)
    by (rewrite Hrip; exact Hip).
  split; [exact Hp53 | split; [exact Hfit | split; [exact (sbp_glv_j1728_ip_exists_qleg 53 Hp53 ltac:(lia) eq_refl) |
  split; [exact Hip | split; [apply res_eq_iff_divide; [lia | exists 10; ring] |
  split; [unfold e53_P, sbp_ec_aff, sbp_fp_of_Z; rewrite (srem_z_small 53 6 ltac:(lia) ltac:(lia)), (srem_z_small 53 13 ltac:(lia) ltac:(lia)); reflexivity |
  split; [exact HP_on | split; [destruct (sbp_ec_disjoint 8%nat 53 _ _ ltac:(lia) Hvx Hvy) as [Hi [Hn _]];
                                unfold sbp_glv_j1728_phi, e53_P, sbp_ec_aff; rewrite Hn, Hi; cbn [fst snd]; f_equal |
  split; [exact (proj1 (sbp_glv_j1728_phi_char_poly 8%nat 53 e53_F e53_cip e53_cA e53_P ltac:(lia) Hp53 ltac:(lia) Hfit Hvip Hip_code HP_on)) |
  split; [destruct (sbp_ec_disjoint 8%nat 53 _ _ ltac:(lia) Hvx Hvy) as [Hi [Hn _]];
          unfold sbp_ec_neg, e53_P, sbp_ec_aff; rewrite Hn, Hi; cbn [fst snd];
          unfold sbp_fp_of_Z; rewrite (srem_z_small 53 6 ltac:(lia) ltac:(lia)), (srem_z_small 53 13 ltac:(lia) ltac:(lia)); reflexivity |
  split; [repeat split; reflexivity | split; [exact HvalV |
  split; [unfold lat_covol, mat2_det, e53_V; cbn; reflexivity |
          intro k; apply (sbp_glv_decompose_to_integer_line 4%nat 17 13 e53_V k ltac:(lia) HvalV); unfold e53_V; cbn; lia]]]]]]]]]]]]].
Qed.

Definition bn32_W      : nat := 32%nat.
Definition bn32_Ws     : nat := 16%nat.
Definition bn32_half   : Z := 2 ^ (Z.of_nat bn32_W - 1).
Definition bn32_p      : Z := 1647649453.
Definition bn32_n      : Z := 1647609109.
Definition bn32_beta   : Z := 10046395.
Definition bn32_lam    : Z := 19970773.
Definition bn32_V      : mat2 := mk_mat2 (- 165) 40673 40508 165.
Definition bn32_G      : Z * Z := sbp_ec_aff bn32_W bn32_p 1 9.
Definition bn32_cbeta  : Z := sbp_fp_of_Z bn32_W bn32_p bn32_beta.
Definition bn32_cB     : Z := sbp_fp_of_Z bn32_W bn32_p 80.

Theorem bn32_glv_verified :
  0 < bn32_p /\ bn32_p <= 2 ^ Z.of_nat bn32_W - 3 /\ 3 * 549216484 = bn32_p - 1 /\
  res_eq bn32_p (bn32_beta * bn32_beta + bn32_beta + 1) 0 /\ bn32_beta mod bn32_p <> 1 /\
  res_eq bn32_n (bn32_lam * bn32_lam + bn32_lam + 1) 0 /\
  fst bn32_G = c_smallest_pos bn32_half /\ res_eq bn32_p (9 * 9) (1 * 1 * 1 + 0 * 1 + 80) /\
  glv_basis_valid bn32_n bn32_lam bn32_V /\ lat_covol bn32_V = bn32_n /\
  (forall k : Z, let (k1, k2) := glv_decompose bn32_V k in
     sbp_z_code_valid bn32_Ws (sbp_z_to_code bn32_Ws k1) /\ sbp_code_to_z bn32_Ws (sbp_z_to_code bn32_Ws k1) = k1 /\
     sbp_z_code_valid bn32_Ws (sbp_z_to_code bn32_Ws k2) /\ sbp_code_to_z bn32_Ws (sbp_z_to_code bn32_Ws k2) = k2 /\
     res_eq bn32_n (k1 + k2 * bn32_lam) k).
Proof.
  assert (HvalV : glv_basis_valid bn32_n bn32_lam bn32_V)
    by (repeat split; [unfold glv_in_ker, bn32_V, bn32_n, bn32_lam; cbn; exists 491; ring |
                       unfold glv_in_ker, bn32_V, bn32_n, bn32_lam; cbn; exists 2; ring |
                       unfold mat2_det, bn32_V; cbn; lia]).
  split; [unfold bn32_p; lia |
  split; [unfold bn32_W, bn32_p; change (2 ^ Z.of_nat 32) with 4294967296; lia |
  split; [unfold bn32_p; ring |
  split; [apply res_eq_iff_divide; [unfold bn32_p; lia | exists 61257; unfold bn32_beta, bn32_p; ring] |
  split; [unfold bn32_beta, bn32_p; rewrite Z.mod_small by lia; lia |
  split; [apply res_eq_iff_divide; [unfold bn32_n; lia | exists 242067; unfold bn32_lam, bn32_n; ring] |
  split; [unfold bn32_G, sbp_ec_aff, sbp_fp_of_Z; cbn [fst];
          rewrite (srem_z_small bn32_p 1 ltac:(unfold bn32_p; lia) ltac:(unfold bn32_p; lia));
          unfold sbp_z_to_code, of_signed_int, c_smallest_pos, bn32_half;
          change (1 =? 0) with false; change (1 <? 0) with false; ring |
  split; [unfold res_eq, res_red; reflexivity |
  split; [exact HvalV |
  split; [unfold lat_covol, mat2_det, bn32_V, bn32_n; cbn; lia |
          intro k; apply (sbp_glv_decompose_to_integer_line bn32_Ws bn32_n bn32_lam bn32_V k ltac:(unfold bn32_Ws; lia) HvalV);
            unfold bn32_Ws, bn32_V; cbn [m11 m12 m21 m22 Z.abs]; change (2 ^ (Z.of_nat 16 - 1)) with 32768; lia]]]]]]]]]].
Qed.

Definition bn254_W      : nat := 256%nat.
Definition bn254_Ws     : nat := 128%nat.
Definition bn254_half   : Z := 2 ^ (Z.of_nat bn254_W - 1).
Definition bn254_p      : Z := 21888242871839275222246405745257275088696311157297823662689037894645226208583.
Definition bn254_n      : Z := 21888242871839275222246405745257275088548364400416034343698204186575808495617.
Definition bn254_beta   : Z := 2203960485148121921418603742825762020974279258880205651966.
Definition bn254_lam    : Z := 4407920970296243842393367215006156084916469457145843978461.
Definition bn254_a1     : Z := - 9931322734385697763.
Definition bn254_b1     : Z := 147946756881789319000765030803803410728.
Definition bn254_a2     : Z := 147946756881789319010696353538189108491.
Definition bn254_b2     : Z := 9931322734385697763.
Definition bn254_V      : mat2 := mk_mat2 bn254_a1 bn254_a2 bn254_b1 bn254_b2.
Definition bn254_G      : Z * Z := sbp_ec_aff bn254_W bn254_p 1 2.
Definition bn254_cbeta  : Z := sbp_fp_of_Z bn254_W bn254_p bn254_beta.
Definition bn254_cB     : Z := sbp_fp_of_Z bn254_W bn254_p 3.

Theorem bn254_glv_verified :
  0 < bn254_p /\ bn254_p <= 2 ^ Z.of_nat bn254_W - 3 /\
  3 * 7296080957279758407415468581752425029565437052432607887563012631548408736194 = bn254_p - 1 /\
  res_eq bn254_p (bn254_beta * bn254_beta + bn254_beta + 1) 0 /\ bn254_beta mod bn254_p <> 1 /\
  res_eq bn254_n (bn254_lam * bn254_lam + bn254_lam + 1) 0 /\
  fst bn254_G = c_smallest_pos bn254_half /\ res_eq bn254_p (2 * 2) (1 * 1 * 1 + 0 * 1 + 3) /\
  glv_basis_valid bn254_n bn254_lam bn254_V /\ lat_covol bn254_V = bn254_n /\
  (forall k : Z, let (k1, k2) := glv_decompose bn254_V k in
     sbp_z_code_valid bn254_Ws (sbp_z_to_code bn254_Ws k1) /\ sbp_code_to_z bn254_Ws (sbp_z_to_code bn254_Ws k1) = k1 /\
     sbp_z_code_valid bn254_Ws (sbp_z_to_code bn254_Ws k2) /\ sbp_code_to_z bn254_Ws (sbp_z_to_code bn254_Ws k2) = k2 /\
     res_eq bn254_n (k1 + k2 * bn254_lam) k).
Proof.
  assert (HvalV : glv_basis_valid bn254_n bn254_lam bn254_V)
    by (repeat split;
        [unfold glv_in_ker, bn254_V, bn254_n, bn254_lam, bn254_a1, bn254_a2, bn254_b1, bn254_b2; cbn [fst snd m11 m21]; exists 29793968203157093285; reflexivity |
         unfold glv_in_ker, bn254_V, bn254_n, bn254_lam, bn254_a1, bn254_a2, bn254_b1, bn254_b2; cbn [fst snd m12 m22]; exists 2; reflexivity |
         unfold mat2_det, bn254_V, bn254_a1, bn254_a2, bn254_b1, bn254_b2; cbn [m11 m12 m21 m22]; lia]).
  split; [unfold bn254_p; lia |
  split; [unfold bn254_W, bn254_p; change (Z.of_nat 256) with 256; cbn [Z.pow Z.pow_pos Pos.iter]; lia |
  split; [unfold bn254_p; ring |
  split; [apply res_eq_iff_divide; [unfold bn254_p; lia | exists 221920135322683978530941514408862209381; unfold bn254_beta, bn254_p; ring] |
  split; [unfold bn254_beta, bn254_p; rewrite Z.mod_small by lia; lia |
  split; [apply res_eq_iff_divide; [unfold bn254_n; lia | exists 887680541290735913945002248416506277799; unfold bn254_lam, bn254_n; ring] |
  split; [unfold bn254_G, sbp_ec_aff, sbp_fp_of_Z; cbn [fst];
          rewrite (srem_z_small bn254_p 1 ltac:(unfold bn254_p; lia) ltac:(unfold bn254_p; lia));
          unfold sbp_z_to_code, of_signed_int, c_smallest_pos, bn254_half;
          change (1 =? 0) with false; change (1 <? 0) with false; ring |
  split; [unfold res_eq, res_red; reflexivity |
  split; [exact HvalV |
  split; [unfold lat_covol, mat2_det, bn254_V, bn254_n, bn254_a1, bn254_a2, bn254_b1, bn254_b2; cbn [m11 m12 m21 m22]; lia |
          intro k; apply (sbp_glv_decompose_to_integer_line bn254_Ws bn254_n bn254_lam bn254_V k ltac:(unfold bn254_Ws; lia) HvalV);
            unfold bn254_Ws, bn254_V, bn254_a1, bn254_a2, bn254_b1, bn254_b2;
            cbn [m11 m12 m21 m22 Z.abs]; change (Z.of_nat 128 - 1) with 127; cbn [Z.pow Z.pow_pos Pos.iter]; lia]]]]]]]]]].
Qed.
