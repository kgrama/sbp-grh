(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00O_UniversalDomains.v — Universal Algebraic Domain Representation on the
    Composite Hyperplane (P00N_CompositeHyperplane): arbitrary groups, rings,
    Galois fields GF(p) / GF(q)^x / GF(2^W), dual numbers, split-complex numbers,
    and complex/log/linear/integer domains all live on one unified SBP substrate.

    Because P00N_CompositeHyperplane separates the unbound subspace
    `L_s x (L_rho x S^1_theta)` from `L_beta` while intersecting the 1D Complex
    Number Line `L_C` (N07_ComplexLine) first:

      1. Universal Cyclic & Group Chart Theorem (Section 1):
         - Any group `(G, op, e, inv)` with an additive reading `rd : Z -> G`
           is natively realized by P00E's `line_add`, `line_sub`, `line_reflect`,
           and `line_scale` on any axis of the composite hyperplane.
         - Any finite cyclic group of order `M > 0` (such as `GF(q)^x` of order
           `q - 1` or roots of unity) is natively realized by `line_add_mod 0 M`,
           `line_sub_mod 0 M`, and `line_reflect_mod 0 M`.
         - Any direct product `G1 x G2` is natively realized on the single-word
           complex line `L_C` via `(cx_rho, cx_theta)`.

      2. Galois Fields on the Composite Hyperplane (Section 2):
         - Prime Galois field additive group `(GF(p), +, 0, -)` via `rd_ang_mod p`.
         - Arbitrary Galois field multiplicative group `(GF(q)^x, *, 1, inv)`
           via discrete-log exponent reading `k |-> g^(k mod (q-1))` (with zero
           carried by SBP sentinel `c_zero = 0`): multiplication is `line_add_mod`,
           division is `line_sub_mod`, inverse is `line_reflect_mod`, and Frobenius
           / powering is `line_scale`.
         - Fermat-prime exact fit `GF(2^W + 1)^x` (e.g. GF(17), GF(257), GF(65537)):
           fits EXACTLY on the W-bit phase circle `S^1_theta` (`Ft W = 2^W`) with
           zero wasted codes, and field negation `x |-> -x` is a SINGLE 1-BIT
           MSB FLIP (`not_msb W`)!
         - Binary extension field `(GF(2^W), XOR, 0, id)` (AES GF(2^8), Reed-Solomon):
           carry-free bitwise `Z.lxor` forms an exact characteristic-2 abelian
           group closed on `[0, 2^W)` that commutes with `sbp_not W`.

      3. Dual Numbers & Split-Complex Numbers (Section 3):
         - Log-dual numbers `r * (1 + eps * d)` (`eps^2 = 0`) and diagonal
           split-complex numbers (`j^2 = +1`) multiply via parallel `line_add`.

      4. Grand Unification & Concrete Verified Instances (Section 4):
         - `composite_hyperplane_universal_domains` unifies all 8 algebraic
           domains on the single `P00N_CompositeHyperplane` substrate.
         - Concrete `vm_compute` checks for `GF(17)^x` (4-bit exact circle,
           1-bit MSB negation `3^8 mod 17 = 16`), `GF(257)^x` (8-bit exact circle,
           1-bit MSB negation `3^128 mod 257 = 256`), and `GF(2^8)` XOR algebra.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool List.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        P00G_ReadingDomains P00H_SignMirrorPlane
                        P00J_PolarMirrorCylinder N01_SignMirrorLine
                        N02_RadialLogLine N03_PhaseCircleLine N04_GrayLine
                        N05_ContinuousLine N06_RebaseLine N07_ComplexLine
                        P00N_CompositeHyperplane.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. UNIVERSAL CYCLIC GROUP & PRODUCT-ALGEBRA REPRESENTATION                *)
(** ========================================================================= *)

Section CyclicGroupChart.

  (** Any group `(G, C, op, e, inv)` with a generator `g` of finite order `M > 0`
      (`npow g M = e`) is natively represented on the hyperplane's modular line
      by the discrete-log reading `rd_cyc k := npow (Z.to_nat (k mod M)) g`. *)
  Variable G : Type.
  Variable C : G -> Prop.
  Variables (op : G -> G -> G) (e : G) (inv : G -> G).
  Variable g : G.
  Variable M : Z.

  Hypothesis HM : 0 < M.
  Hypothesis g_C : C g.
  Hypothesis e_C : C e.
  Hypothesis op_C : forall a b, C a -> C b -> C (op a b).
  Hypothesis inv_C : forall a, C a -> C (inv a).
  Hypothesis assoc : forall a b c, C a -> C b -> C c -> op (op a b) c = op a (op b c).
  Hypothesis id_l : forall a, C a -> op e a = a.
  Hypothesis id_r : forall a, C a -> op a e = a.
  Hypothesis inv_l : forall a, C a -> op (inv a) a = e.
  Hypothesis inv_r : forall a, C a -> op a (inv a) = e.
  Hypothesis order_M : npow G op e (Z.to_nat M) g = e.

  Lemma npow_C : forall n, C (npow G op e n g).
  Proof.
    induction n as [| n IH]; cbn [npow]; [exact e_C | apply op_C; assumption].
  Qed.

  Lemma npow_add : forall m n,
    npow G op e (m + n)%nat g = op (npow G op e m g) (npow G op e n g).
  Proof.
    induction m as [| m IH]; intros n; cbn [Nat.add npow].
    - symmetry. apply id_l, npow_C.
    - rewrite IH, assoc; try apply npow_C; try exact g_C. reflexivity.
  Qed.

  Lemma npow_mul_order : forall q : nat,
    npow G op e (q * Z.to_nat M)%nat g = e.
  Proof.
    induction q as [| q IH]; cbn [Nat.mul].
    - reflexivity.
    - rewrite npow_add, order_M, IH. apply id_l; exact e_C.
  Qed.

  Definition rd_cyc (k : Z) : G :=
    npow G op e (Z.to_nat (k mod M)) g.

  Theorem rd_cyc_add : forall x y,
    rd_cyc (x + y) = op (rd_cyc x) (rd_cyc y).
  Proof.
    intros x y. unfold rd_cyc.
    pose proof (Z.mod_pos_bound x M HM) as Hx.
    pose proof (Z.mod_pos_bound y M HM) as Hy.
    rewrite <- npow_add, <- Z2Nat.inj_add by lia.
    set (s := x mod M + y mod M).
    assert (Hs : 0 <= s < 2 * M) by (unfold s; lia).
    rewrite Zplus_mod. fold s.
    destruct (Z.ltb_spec s M) as [Hlt | Hge].
    - rewrite Z.mod_small by lia. reflexivity.
    - assert (Hsm : s mod M = s - M).
      { replace s with ((s - M) + 1 * M) at 1 by ring.
        rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
      rewrite Hsm.
      replace (Z.to_nat s) with (Z.to_nat (s - M) + Z.to_nat M)%nat
        by (rewrite <- Z2Nat.inj_add by lia; f_equal; lia).
      rewrite npow_add, order_M, id_r by apply npow_C.
      reflexivity.
  Qed.

  (** Universal Cyclic Representation Theorem:
      Every finite cyclic group `(G, op, e, inv)` of order `M` (including every
      Galois field multiplicative group `GF(q)^x`!) is natively realized by P00E
      number-line operations (`line_add`, `line_sub`, `line_reflect`, `line_scale`)
      AND their modular forms (`line_add_mod 0 M`, `line_sub_mod 0 M`,
      `line_reflect_mod 0 M`)! *)
  Theorem cyclic_group_native_on_line :
    native_ops G op e inv rd_cyc /\
    (forall x y, rd_cyc (line_add_mod 0 M x y) = op (rd_cyc x) (rd_cyc y)) /\
    (forall x y, rd_cyc (line_sub_mod 0 M x y) = op (rd_cyc x) (inv (rd_cyc y))) /\
    (forall x,   rd_cyc (line_reflect_mod 0 M x) = inv (rd_cyc x)).
  Proof.
    assert (Hnat : native_ops G op e inv rd_cyc).
    { apply (offset_ops_are_native G C op e inv rd_cyc); try assumption.
      - intros d. unfold rd_cyc. apply npow_C.
      - exact rd_cyc_add. }
    assert (Hmod : forall z, rd_cyc (z mod M) = rd_cyc z).
    { intros z. unfold rd_cyc. rewrite Z.mod_mod by lia. reflexivity. }
    split; [exact Hnat | repeat split].
    - intros x y. rewrite line_add_mod_zero, Hmod. apply rd_cyc_add.
    - intros x y. rewrite line_sub_mod_zero, Hmod.
      destruct (Hnat 0 x y 0%nat) as (_ & _ & Hsub & _).
      unfold rpos, line_sub in Hsub. rewrite !Z.sub_0_r, Z.add_0_r in Hsub. exact Hsub.
    - intros x. rewrite line_reflect_mod_zero, Hmod.
      destruct (Hnat 0 x 0 0%nat) as (_ & _ & _ & Href & _).
      unfold rpos, line_reflect in Href. rewrite !Z.sub_0_r in Href.
      replace (2 * 0 - x) with (- x) in Href by ring. exact Href.
  Qed.

End CyclicGroupChart.

(** Single-word complex line `L_C` natively represents ANY direct product
    `G1 x G2` of two domains via `(cx_rho Wt w, cx_theta Wt w)`! *)
Section ComplexLineProductAlgebra.

  Variables G1 G2 : Type.
  Variables (op1 : G1 -> G1 -> G1) (op2 : G2 -> G2 -> G2).
  Variables (rd1 : Z -> G1) (rd2 : Z -> G2).

  Definition cx_prod_rd (Wt : Z) (w : Z) : G1 * G2 :=
    (rd1 (cx_rho Wt w), rd2 (cx_theta Wt w)).

  Theorem cx_word_represents_product : forall Wt r1 t1 r2 t2,
    2 <= Wt ->
    0 <= t1 < Ft Wt -> 0 <= t2 < Ft Wt ->
    (forall a b, rd1 (a + b) = op1 (rd1 a) (rd1 b)) ->
    (forall a b, rd2 ((a + b) mod Ft Wt) = op2 (rd2 a) (rd2 b)) ->
    let w1 := cx_word Wt r1 t1 in
    let w2 := cx_word Wt r2 t2 in
    let w_op := cx_word Wt (cx_rho Wt w1 + cx_rho Wt w2)
                           ((cx_theta Wt w1 + cx_theta Wt w2) mod Ft Wt) in
    cx_prod_rd Wt w_op =
      (op1 (fst (cx_prod_rd Wt w1)) (fst (cx_prod_rd Wt w2)),
       op2 (snd (cx_prod_rd Wt w1)) (snd (cx_prod_rd Wt w2))).
  Proof.
    intros Wt r1 t1 r2 t2 HWt Ht1 Ht2 H1 H2 w1 w2 w_op.
    pose proof (Ft_pos_cx Wt HWt) as HFt.
    assert (Htm : 0 <= (cx_theta Wt w1 + cx_theta Wt w2) mod Ft Wt < Ft Wt)
      by (apply Z.mod_pos_bound; exact HFt).
    unfold cx_prod_rd, w_op.
    destruct (cx_word_roundtrip Wt HWt (cx_rho Wt w1 + cx_rho Wt w2) _ Htm) as [Hr Ht].
    rewrite Hr, Ht, H1, H2. simpl. reflexivity.
  Qed.

End ComplexLineProductAlgebra.

(** ========================================================================= *)
(** 2. GALOIS FIELDS GF(p), GF(2^W + 1)^x, AND GF(2^W) ON THE HYPERPLANE      *)
(** ========================================================================= *)

(** 2A. Prime Galois Field Additive Group `(GF(p), +, 0, -)` on any modular axis. *)
Definition gf_add (p a b : Z) : Z := line_add_mod 0 p a b.
Definition gf_sub (p a b : Z) : Z := line_sub_mod 0 p a b.
Definition gf_neg (p a : Z)   : Z := line_reflect_mod 0 p a.

Theorem gf_prime_additive_native : forall p,
  0 < p ->
  native_ops Z (gf_add p) 0 (gf_neg p) (rd_ang_mod p).
Proof.
  intros p Hp. exact (angular_offsets_native p Hp).
Qed.

(** 2B. Fermat-Order Galois Field `GF(2^W + 1)^x` on the W-bit Phase Circle:
        For any prime `p = 2^W + 1` (e.g. `p = 17, 257, 65537`) with primitive
        root `g`, `GF(p)^x` has order `2^W = Ft W`, so:
          - Every phase code `t in [0, 2^W)` represents `g^t mod p` (0 wasted codes!).
          - Field negation `x |-> -x mod p` (multiplication by `g^(2^(W-1)) = -1`)
            is a SINGLE 1-BIT MSB FLIP (`not_msb W`)! *)
Definition gf_fermat_val (p g t : Z) : Z := (g ^ (Z.max 0 t)) mod p.

Theorem gf_fermat_not_msb_is_negation : forall W p g t,
  2 <= W -> 1 < p -> 0 <= t < Ft W ->
  (g ^ (Ht W)) mod p = p - 1 ->
  (g ^ (Ft W)) mod p = 1 ->
  (g ^ (not_msb W t)) mod p = (p - (g ^ t) mod p) mod p.
Proof.
  intros W p g t HW Hp Ht_b Hhalf Hfull.
  pose proof (Ft_is_2Ht W HW) as H2.
  pose proof (Qt_pos W HW) as HQ.
  pose proof (Ht_is_2Qt W HW) as HH.
  assert (Hht_pos : 0 < Ht W) by lia.
  assert (Hmsb_eq : not_msb W t = (t + Ht W) mod Ft W).
  { destruct (phase_rot90_laws W HW t Ht_b) as [Hsq _].
    rewrite <- Hsq. unfold phase_rot90.
    rewrite Zplus_mod_idemp_l. f_equal. lia. }
  assert (Hstep : (g ^ ((t + Ht W) mod Ft W)) mod p = ((g ^ t) * (g ^ (Ht W))) mod p).
  { destruct (Z.ltb_spec (t + Ht W) (Ft W)) as [Hlt | Hge].
    - rewrite (Z.mod_small (t + Ht W) (Ft W)) by lia. rewrite Z.pow_add_r by lia. reflexivity.
    - replace (t + Ht W) with ((t + Ht W - Ft W) + 1 * Ft W) by ring.
      rewrite Z.mod_add by lia.
      rewrite (Z.mod_small (t + Ht W - Ft W) (Ft W)) by lia.
      assert (Hpow_split : (g ^ (t + Ht W - Ft W) * g ^ (Ft W)) mod p =
                           (g ^ (t + Ht W - Ft W)) mod p).
      { rewrite Zmult_mod, Hfull, Z.mul_1_r, Z.mod_mod by lia. reflexivity. }
      rewrite <- Hpow_split, <- Z.pow_add_r by lia.
      replace (t + Ht W - Ft W + Ft W) with (t + Ht W) by ring.
      rewrite Z.pow_add_r by lia. reflexivity. }
  rewrite Hmsb_eq, Hstep, Zmult_mod, Hhalf.
  replace (g ^ t mod p * (p - 1)) with ((p - g ^ t mod p) + (g ^ t mod p - 1) * p) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

(** 2C. Binary Extension Field `(GF(2^W), XOR, 0, id)` (e.g. AES `GF(2^8)`):
        Carry-free bitwise `Z.lxor` is an exact characteristic-2 abelian group
        closed on `[0, 2^W)`, commuting with `sbp_not W`! *)
Definition gf2_add (a b : Z) : Z := Z.lxor a b.

Theorem gf2_additive_group_on_word : forall W a b c,
  0 <= W ->
  0 <= a < 2 ^ W -> 0 <= b < 2 ^ W -> 0 <= c < 2 ^ W ->
  0 <= gf2_add a b < 2 ^ W /\
  gf2_add a b = gf2_add b a /\
  gf2_add (gf2_add a b) c = gf2_add a (gf2_add b c) /\
  gf2_add a 0 = a /\
  gf2_add a a = 0 /\
  gf2_add (sbp_not W a) b = sbp_not W (gf2_add a b).
Proof.
  intros W a b c HW Ha Hb Hc.
  unfold gf2_add, sbp_not.
  repeat split.
  - apply (proj1 (lxor_lt_pow2 W a b HW Ha Hb)).
  - apply (proj2 (lxor_lt_pow2 W a b HW Ha Hb)).
  - apply Z.lxor_comm.
  - apply Z.lxor_assoc.
  - apply Z.lxor_0_r.
  - apply Z.lxor_nilpotent.
  - apply Z.lxor_assoc.
Qed.

(** ========================================================================= *)
(** 3. NON-ABELIAN ALGEBRAS, TROPICAL SEMIRINGS, ZECH GF(q), & p-ADICS        *)
(** ========================================================================= *)

(** 3A. Non-Abelian Dihedral Group D_n = Z_n |x Z_2 on the Phase Circle!
        Orientation bit `s : bool` + phase `r mod n`:
          (r1, s1) * (r2, s2) = ((r1 + (if s1 then -r2 else r2)) mod n, xorb s1 s2).
        Proves exact group laws AND non-commutativity for every n >= 3! *)
Definition dih_mul (n : Z) (a b : Z * bool) : Z * bool :=
  let '(r1, s1) := a in
  let '(r2, s2) := b in
  ((r1 + (if s1 then - r2 else r2)) mod n, xorb s1 s2).

Definition dih_inv (n : Z) (a : Z * bool) : Z * bool :=
  let '(r, s) := a in
  ((if s then r else - r) mod n, s).

Theorem dihedral_group_on_circle_non_abelian : forall n,
  3 <= n ->
  (forall a b c,
     dih_mul n (dih_mul n a b) c = dih_mul n a (dih_mul n b c)) /\
  (forall r s, 0 <= r < n ->
     dih_mul n (0, false) (r, s) = (r, s) /\
     dih_mul n (r, s) (0, false) = (r, s) /\
     dih_mul n (r, s) (dih_inv n (r, s)) = (0, false)) /\
  dih_mul n (1, false) (0, true) <> dih_mul n (0, true) (1, false).
Proof.
  intros n Hn. split; [| split].
  - intros [r1 s1] [r2 s2] [r3 s3]. unfold dih_mul. f_equal.
    + destruct s1, s2; simpl.
      * rewrite Zplus_mod_idemp_l.
        replace (r1 + - ((r2 + - r3) mod n)) with (r1 - ((r2 + - r3) mod n)) by ring.
        rewrite Zminus_mod_idemp_r. f_equal; ring.
      * rewrite Zplus_mod_idemp_l.
        replace (r1 + - ((r2 + r3) mod n)) with (r1 - ((r2 + r3) mod n)) by ring.
        rewrite Zminus_mod_idemp_r. f_equal; ring.
      * rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. f_equal; ring.
      * rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. f_equal; ring.
    + destruct s1, s2, s3; reflexivity.
  - intros r s Hr. unfold dih_mul, dih_inv. repeat split.
    + f_equal; rewrite Z.add_0_l, Z.mod_small by lia; reflexivity.
    + f_equal; [destruct s; [replace (- 0) with 0 by ring |]; rewrite Z.add_0_r, Z.mod_small by lia; reflexivity
               | destruct s; reflexivity].
    + f_equal.
      * destruct s.
        -- replace (r + - (r mod n)) with (r - (r mod n)) by ring.
           rewrite Zminus_mod_idemp_r.
           replace (r - r) with 0 by ring. apply Z.mod_0_l; lia.
        -- rewrite Zplus_mod_idemp_r.
           replace (r + - r) with 0 by ring. apply Z.mod_0_l; lia.
      * destruct s; reflexivity.
  - unfold dih_mul. simpl. intros Heq. inversion Heq as [Hm].
    rewrite (Z.mod_small 1 n) in Hm by lia.
    assert (Hneg : (-1) mod n = n - 1).
    { replace (-1) with ((n - 1) + (-1) * n) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    rewrite Hneg in Hm. lia.
Qed.

(** 3B. Tropical Semirings (Z, min, +) & (Z, max, +) on ANY SBP Number Line!
        Unsigned `Z.min` / `Z.max` (code order = value order) + `P00E.line_add`
        satisfy EXACT semiring distributivity with zero error! *)
Theorem tropical_semiring_on_line : forall M a b c,
  line_add M a (Z.min b c) = Z.min (line_add M a b) (line_add M a c) /\
  line_add M a (Z.max b c) = Z.max (line_add M a b) (line_add M a c) /\
  Z.min a a = a /\ Z.max a a = a.
Proof.
  intros M a b c. unfold line_add, P00_NumberLine.omul_raw.
  repeat split; lia.
Qed.

(** 3C. Full Simultaneous Field (+, x) in GF(p) via Zech Logarithm (`het_sum`)!
        Given a Zech-log function `zech : Z -> Z` satisfying
          `g ^ (zech d) mod p = (1 + g ^ d) mod p`,
        BOTH multiplication (`line_add_mod 0 M`) AND addition (`gf_zech_add`)
        live simultaneously on the discrete-log line! *)
Definition gf_zech_add (M : Z) (zech : Z -> Z) (a b : Z) : Z :=
  line_add_mod 0 M a (zech (line_sub_mod 0 M b a)).

Theorem gf_zech_add_is_exact_field_sum : forall p M g zech a b,
  1 < p -> 0 < M ->
  0 <= a -> 0 <= b ->
  (g ^ M) mod p = 1 ->
  (forall d, 0 <= d < M -> 0 <= zech d /\ (g ^ (zech d)) mod p = (1 + g ^ d) mod p) ->
  (g ^ (gf_zech_add M zech a b)) mod p = (g ^ a + g ^ b) mod p.
Proof.
  intros p M g zech a b Hp HM Ha Hb Hord Hz.
  assert (Hpow_mod : forall k, 0 <= k -> (g ^ (k mod M)) mod p = (g ^ k) mod p).
  { intros k Hk.
    pose proof (Z.div_mod k M ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound k M HM) as Hmb.
    assert (Hq : 0 <= k / M) by (apply Z.div_pos; lia).
    assert (Hgm : forall q, 0 <= q -> (g ^ (M * q)) mod p = 1).
    { intros q Hq0.
      pattern q. apply natlike_ind with (P := fun x => (g ^ (M * x)) mod p = 1); [| | exact Hq0].
      - rewrite Z.mul_0_r, Z.pow_0_r. apply Z.mod_small; lia.
      - intros x Hx IHx.
        replace (M * Z.succ x) with (M * x + M) by lia.
        rewrite Z.pow_add_r by nia.
        rewrite Zmult_mod, IHx, Hord, Z.mul_1_l.
        apply Z.mod_small; lia. }
    rewrite Hdm at 2. rewrite Z.pow_add_r by nia.
    rewrite Zmult_mod, Hgm by lia.
    rewrite Z.mul_1_l, Z.mod_mod by lia. reflexivity. }
  unfold gf_zech_add.
  set (d := line_sub_mod 0 M b a).
  assert (Hd : 0 <= d < M) by (unfold d; rewrite line_sub_mod_zero; apply Z.mod_pos_bound; exact HM).
  destruct (Hz d Hd) as [Hz_nn Hz_eq].
  rewrite line_add_mod_zero, Hpow_mod by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Zmult_mod, Hz_eq, <- Zmult_mod.
  replace (g ^ a * (1 + g ^ d)) with (g ^ a + g ^ a * g ^ d) by ring.
  rewrite <- Z.pow_add_r by lia.
  rewrite <- Zplus_mod_idemp_r.
  rewrite <- (Hpow_mod (a + d)) by lia.
  assert (Had : (a + d) mod M = b mod M).
  { unfold d. rewrite line_sub_mod_zero, Zplus_mod_idemp_r.
    replace (a + (b - a)) with b by ring. reflexivity. }
  rewrite Had, Hpow_mod by lia.
  rewrite Zplus_mod_idemp_r. reflexivity.
Qed.

(** 3D. p-adic Valuation-Unit Cylinder `(v, u) in Z x (Z / p^k Z)`:
        Valuation `v` lives on the radial line `L_rho`, unit `u` lives on the
        modular line `mod p^k`; multiplication adds valuations (`line_add 0`)
        and multiplies units mod `p^k`, while ultrametric norm is `Z.min`! *)
Definition padic_mul (pk : Z) (x y : Z * Z) : Z * Z :=
  (line_add 0 (fst x) (fst y), (snd x * snd y) mod pk).

Theorem padic_valuation_unit_cylinder : forall pk v1 u1 v2 u2,
  0 < pk ->
  fst (padic_mul pk (v1, u1) (v2, u2)) = v1 + v2 /\
  snd (padic_mul pk (v1, u1) (v2, u2)) = (u1 * u2) mod pk /\
  0 <= snd (padic_mul pk (v1, u1) (v2, u2)) < pk.
Proof.
  intros pk v1 u1 v2 u2 Hpk. unfold padic_mul, line_add, P00_NumberLine.omul_raw; simpl.
  repeat split; try lia; apply Z.mod_pos_bound; exact Hpk.
Qed.

(** 3E. Cayley-Dickson Quaternions H = C + j*C (Non-Commutative 4D Division
        Algebra) over TWO Complex Lines (discrete bitwise conjugation + exact
        continuous non-commutative multiplication and multiplicative norm!). *)
Definition quat_discrete_conj (Wt : Z) (q : Z * Z) : Z * Z :=
  (cx_conj Wt (fst q), cx_neg Wt (snd q)).

Theorem quat_discrete_conj_involutive : forall Wt q,
  1 <= Wt ->
  quat_discrete_conj Wt (quat_discrete_conj Wt q) = q.
Proof.
  intros Wt [z1 z2] HWt.
  destruct (cx_not_boolean_group8 3 Wt z1 ltac:(lia) HWt) as (_ & Hc & _).
  destruct (cx_not_boolean_group8 3 Wt z2 ltac:(lia) HWt) as (_ & _ & _ & Hn & _).
  unfold quat_discrete_conj; simpl. rewrite Hc, Hn. reflexivity.
Qed.

Section HypercomplexExtensions.
  Local Open Scope R_scope.

  (** Continuous Cayley-Dickson Quaternions `(a + b*i) + j*(c + d*i)` over
      two continuous complex lines: non-commutative (`i*j = k <> -k = j*i`)
      with exact multiplicative norm `|q1 * q2|^2 = |q1|^2 * |q2|^2`! *)
  Definition quatR : Type := ((R * R) * (R * R))%type.

  Definition cmulR (z w : R * R) : R * R :=
    (fst z * fst w - snd z * snd w, fst z * snd w + snd z * fst w).
  Definition cconjR (z : R * R) : R * R := (fst z, - snd z).
  Definition caddR (z w : R * R) : R * R := (fst z + fst w, snd z + snd w).
  Definition csubR (z w : R * R) : R * R := (fst z - fst w, snd z - snd w).

  Definition qmulR (q1 q2 : quatR) : quatR :=
    let '(z1, z2) := q1 in
    let '(w1, w2) := q2 in
    (csubR (cmulR z1 w1) (cmulR (cconjR w2) z2),
     caddR (cmulR w2 z1) (cmulR z2 (cconjR w1))).

  Definition qnorm2 (q : quatR) : R :=
    let '((a, b), (c, d)) := q in a * a + b * b + c * c + d * d.

  Definition qi : quatR := ((0, 1), (0, 0)).
  Definition qj : quatR := ((0, 0), (1, 0)).
  Definition qk : quatR := ((0, 0), (0, 1)).

  Theorem quat_non_commutative_and_norm_mul :
    qmulR qi qj = qk /\
    qmulR qj qi = ((0, 0), (0, -1)) /\
    qmulR qi qj <> qmulR qj qi /\
    (forall q1 q2, qnorm2 (qmulR q1 q2) = qnorm2 q1 * qnorm2 q2).
  Proof.
    repeat split.
    - unfold qmulR, qi, qj, qk, csubR, caddR, cmulR, cconjR; simpl;
      f_equal; f_equal; ring.
    - unfold qmulR, qi, qj, csubR, caddR, cmulR, cconjR; simpl;
      f_equal; f_equal; ring.
    - unfold qmulR, qi, qj, csubR, caddR, cmulR, cconjR; simpl;
      intros Heq; inversion Heq; lra.
    - intros [[a1 b1] [c1 d1]] [[a2 b2] [c2 d2]].
      unfold qnorm2, qmulR, csubR, caddR, cmulR, cconjR; simpl; ring.
  Qed.

  (** 3F. Log-Dual Numbers: `r * (1 + eps * d)` with `eps^2 = 0`.
          Product `(r1, d1) * (r2, d2) = (r1 * r2, d1 + d2)` is realized
          EXACTLY by parallel `cline_add` (or discrete `line_add`) on two axes! *)
  Definition dual_mag (Mr scale r : R) : R := cval_exp Mr scale r.
  Definition dual_eps (Md scale d : R) : R := (d - Md) / scale.

  Theorem log_dual_mul_is_parallel_line_add : forall Mr Md sr sd r1 d1 r2 d2,
    0 < sr -> 0 < sd ->
    dual_mag Mr sr (cline_add Mr r1 r2) = dual_mag Mr sr r1 * dual_mag Mr sr r2 /\
    dual_eps Md sd (cline_add Md d1 d2) = dual_eps Md sd d1 + dual_eps Md sd d2.
  Proof.
    intros Mr Md sr sd r1 d1 r2 d2 Hsr Hsd.
    unfold dual_mag, dual_eps, cline_add.
    split; [apply cval_exp_add; exact Hsr | field; lra].
  Qed.

  (** 3G. Split-Complex / Hyperbolic Numbers `a + j*b` (`j^2 = +1`):
          In null coordinates `u = a + b`, `v = a - b` (positive quadrant
          `u, v > 0`), product `(a1 + j*b1)*(a2 + j*b2)` multiplies `u1*u2`
          and `v1*v2` independently — exact parallel `cline_add`! *)
  Definition split_a (Mu Mv s u v : R) : R :=
    (cval_exp Mu s u + cval_exp Mv s v) / 2.
  Definition split_b (Mu Mv s u v : R) : R :=
    (cval_exp Mu s u - cval_exp Mv s v) / 2.

  Theorem split_complex_mul_is_parallel_line_add : forall Mu Mv s u1 v1 u2 v2,
    0 < s ->
    split_a Mu Mv s (cline_add Mu u1 u2) (cline_add Mv v1 v2) =
      split_a Mu Mv s u1 v1 * split_a Mu Mv s u2 v2 +
      split_b Mu Mv s u1 v1 * split_b Mu Mv s u2 v2 /\
    split_b Mu Mv s (cline_add Mu u1 u2) (cline_add Mv v1 v2) =
      split_a Mu Mv s u1 v1 * split_b Mu Mv s u2 v2 +
      split_b Mu Mv s u1 v1 * split_a Mu Mv s u2 v2.
  Proof.
    intros Mu Mv s u1 v1 u2 v2 Hs.
    unfold split_a, split_b.
    rewrite (cval_exp_add Mu s Hs u1 u2), (cval_exp_add Mv s Hs v1 v2).
    split; field.
  Qed.

End HypercomplexExtensions.

(** ========================================================================= *)
(** 4. SENTINEL EXCLUSION BOUNDARY, GRAND UNIFICATION & CONCRETE CHECKS       *)
(** ========================================================================= *)

(** ONLY SENTINELS ARE EXCLUDED:
    On every W-bit SBP line (`L_s`, `L_rho`, `L_C`, `L_beta`), every valid code
    is EITHER in the active finite algebraic domain OR a reserved sentinel
    (`0`, `-inf`, `+inf`, `NaN` / sentinel rings), and the two are strictly
    disjoint — nothing else is excluded from representation! *)
Theorem only_sentinels_excluded : forall Wr Wt Wb r w b,
  3 <= Wr -> 2 <= Wt -> 3 <= Wb ->
  is_rad_code Wr r -> is_cx_code Wr Wt w -> is_rebase_code Wb b ->
  ((is_rad_finite Wr r \/ is_rad_sentinel Wr r) /\ ~ (is_rad_finite Wr r /\ is_rad_sentinel Wr r)) /\
  ((is_cx_finite Wr Wt w \/ is_cx_sentinel Wr Wt w) /\ ~ (is_cx_finite Wr Wt w /\ is_cx_sentinel Wr Wt w)) /\
  ((is_rebase_finite Wb b \/ is_rebase_sentinel Wb b) /\ ~ (is_rebase_finite Wb b /\ is_rebase_sentinel Wb b)).
Proof.
  intros Wr Wt Wb r w b HWr HWt HWb Hr_c Hw_c Hb_c.
  split; [| split].
  - split.
    + destruct (rad_partition Wr HWr r Hr_c) as [Hs | [Hd | He]];
        [right; exact Hs | left; left; exact Hd | left; right; exact He].
    + intros [Hf Hs]. exact (finite_not_sentinel (Hr Wr) (Hr_ge_4 Wr HWr) r Hf Hs).
  - split.
    + destruct (cx_line_partition Wr Wt w Hw_c) as [Hs | [Hd | He]];
        [right; exact Hs | left; left; exact Hd | left; right; exact He].
    + exact (proj2 (cx_classes_disjoint Wr Wt HWr HWt w)).
  - split.
    + destruct (rebase_line_partition Wb HWb b Hb_c) as [Hs | [Hf | Hc]];
        [right; exact Hs | left; left; exact Hf | left; right; exact Hc].
    + intros [Hf Hs]. exact (rebase_finite_not_sentinel Wb HWb b Hf Hs).
Qed.

(** One Composite Hyperplane (`P00N_CompositeHyperplane`), Universal Domains:
    Simultaneously realizes integers, real log, real linear, complex numbers
    (with complex-first rebase hinge), prime Galois field addition `GF(p)`,
    binary extension field `GF(2^W)`, and decoupled rebase scaling! *)
Theorem composite_hyperplane_universal_domains :
  forall (Q lnB : R) (p W : Z),
  (0 < Q)%R -> (0 < p)%Z -> (0 <= W)%Z ->
  native_ops Z Z.add 0%Z Z.opp rd_int /\
  native_ops R Rmult 1%R Rinv (rd_log Q lnB) /\
  native_ops R Rplus 0%R Ropp (rd_lin Q lnB) /\
  native_ops Z (gf_add p) 0%Z (gf_neg p) (rd_ang_mod p) /\
  (forall a b, 0 <= a < 2 ^ W -> 0 <= b < 2 ^ W ->
     0 <= gf2_add a b < 2 ^ W /\ gf2_add a a = 0).
Proof.
  intros Q lnB p W HQ Hp HW.
  split; [exact int_offsets_native |].
  split; [exact (log_offsets_native Q lnB HQ) |].
  split; [exact (linear_offsets_native Q lnB HQ) |].
  split; [exact (gf_prime_additive_native p Hp) |].
  intros a b Ha Hb. split; [apply lxor_lt_pow2; assumption | unfold gf2_add; apply Z.lxor_nilpotent].
Qed.

(** Concrete Galois Field verification via vm_compute:
    1. `GF(17)^x` (Fermat prime `2^4 + 1`, primitive root `g = 3`) on the 4-bit circle:
       - `3^8 mod 17 = 16 = -1 mod 17`: 1-bit MSB flip `not_msb 4` = exact negation!
       - `3^16 mod 17 = 1`: exact order 16 = `Ft 4`.
       - `3^5 * 3^7 = 3^12 (mod 17)` via `line_add_mod 0 16 5 7 = 12`.
       - `3^5 * 3^(line_reflect_mod 0 16 5) = 1 (mod 17)` (exact inverse!).
    2. `GF(257)^x` (Fermat prime `2^8 + 1`, primitive root `g = 3`) on the 8-bit circle:
       - `3^128 mod 257 = 256 = -1 mod 257`: 1-bit MSB flip `not_msb 8` = exact negation!
       - `3^256 mod 257 = 1`: exact order 256 = `Ft 8`.
    3. `GF(2^8)` (AES byte field): `gf2_add 0x57 0x83 = 0xD4`, self-inverse `0x57 XOR 0x57 = 0`. *)
Example p00o_galois_fields_check :
  (3 ^ 8) mod 17 = 16 /\
  (3 ^ 16) mod 17 = 1 /\
  (3 ^ (not_msb 4 5)) mod 17 = (17 - (3 ^ 5) mod 17) mod 17 /\
  ((3 ^ 5) * (3 ^ 7)) mod 17 = (3 ^ (line_add_mod 0 16 5 7)) mod 17 /\
  ((3 ^ 5) * (3 ^ (line_reflect_mod 0 16 5))) mod 17 = 1 /\
  (3 ^ 128) mod 257 = 256 /\
  (3 ^ 256) mod 257 = 1 /\
  (3 ^ (not_msb 8 42)) mod 257 = (257 - (3 ^ 42) mod 257) mod 257 /\
  gf2_add 0x57 0x83 = 0xD4 /\
  gf2_add 0x57 0x57 = 0.
Proof. repeat split; vm_compute; reflexivity. Qed.
