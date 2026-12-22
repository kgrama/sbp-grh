(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02_MasterCylinderCore.v — Consolidated 15-Axis SBP Master Cylinder Core

    Core state [master_cyl], validity [mc_valid], projections/operations across
    the 15 standalone 1D number lines (N01..N15), rebase group laws, unified
    15-axis coherence ([master_cylinder_coherence]), and Euler base-line stepping
    ([mc_euler_step], [mc_euler_pow]).

    Zero continued-fraction approximations, zero Admitted, zero custom Axiom.
    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia Reals List.
From SBP Require Import N04_GrayLine N12_QuadraticLine N13_SignedCFLine
                        N14_DivisorConvLine N15_VonMangoldtLine
                        P00C_Integers P00D_GrayAdder
                        P00Q_DecayOscillationCylinder P00R_CylinderEquivalence
                        P01_BaseVariantCylinder P01a_EulerBaseStep.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONSOLIDATED MASTER CYLINDER STATE                                     *)
(** ========================================================================= *)

Record master_cyl : Type := mk_master_cyl {
  mc_bv : bvcyl;   (** N05/N06/N07/P01 base-variant cylinder `(r_rho, r_theta, lnB)` *)
  mc_W  : nat;     (** bit width of discrete word `mc_w` *)
  mc_w  : Z;       (** N01..N04/N07/N08 discrete packed complex-line word *)
  mc_n  : nat;     (** N09/N10/N12/N14/N15 natural index `n >= 1` *)
  mc_p  : Z        (** N12/N13/N14 odd prime modulus `p > 2` *)
}.

Definition mc_valid (m : master_cyl) : Prop :=
  bvcyl_valid (mc_bv m) /\
  (0 <= mc_w m < 2 ^ Z.of_nat (mc_W m))%Z /\
  (1 <= mc_n m)%nat /\
  Z.prime (mc_p m) /\ (2 < mc_p m)%Z.

(** ========================================================================= *)
(** 2. OPERATIONS & PROJECTIONS ON ALL 15 AXES (N01..N15)                     *)
(** ========================================================================= *)

(** N06 Rebase action on the master cylinder. *)
Definition mc_rebase (lnB2 : R) (m : master_cyl) : master_cyl :=
  mk_master_cyl (bvcyl_rebase lnB2 (mc_bv m)) (mc_W m) (mc_w m) (mc_n m) (mc_p m).

(** N01 Sign-mirror reflection on the master cylinder. *)
Definition mc_mirror (m : master_cyl) : master_cyl :=
  mk_master_cyl (bvcyl_mirror (mc_bv m)) (mc_W m) (mc_w m) (mc_n m) (mc_p m).

(** N07 Complex conjugation & reciprocal on the master cylinder. *)
Definition mc_conj (m : master_cyl) : master_cyl :=
  mk_master_cyl (bvcyl_conj (mc_bv m)) (mc_W m) (mc_w m) (mc_n m) (mc_p m).

Definition mc_recip (m : master_cyl) : master_cyl :=
  mk_master_cyl (bvcyl_recip (mc_bv m)) (mc_W m) (mc_w m) (mc_n m) (mc_p m).

(** N07 / P00R complex decode. *)
Definition mc_decode (m : master_cyl) : R * R := bvcyl_decode (mc_bv m).

(** N04 Gray code of the discrete complex-line word. *)
Definition mc_gray (m : master_cyl) : Z := gray_encode (mc_w m).

(** N09 / N10 / P00Q decay-oscillation Dirichlet term at `k = mc_n m - 1`. *)
Definition mc_decay (m : master_cyl) : R :=
  dcyl_radial_intercept (bv_lnB (mc_bv m)) (bvcyl_strip_sigma (mc_bv m)) (mc_n m - 1)%nat.

Definition mc_osc_point (m : master_cyl) : R * R :=
  bvcyl_term_point (mc_bv m) (mc_n m - 1)%nat.

(** N11 Gaussian projection on the invariant radial axis. *)
Definition mc_gauss_radial (m : master_cyl) : R :=
  exp (- (bvcyl_inv_rho (mc_bv m) * bvcyl_inv_rho (mc_bv m))).

(** N12 Quadratic Legendre axis. *)
Definition mc_qleg (m : master_cyl) : Z :=
  qleg (mc_p m) (Z.of_nat (mc_n m)).

(** N14 Divisor convolution axis `(1 * qleg_p)(n)`. *)
Definition mc_div_conv (m : master_cyl) : Z :=
  div_conv_qleg (mc_p m) (mc_n m).

(** N15 Von Mangoldt axis `Lambda(n)`. *)
Definition mc_von_mangoldt (m : master_cyl) : R :=
  von_mangoldt (mc_n m).

(** ========================================================================= *)
(** 3. REBASE GROUP LAWS & AXIS COHERENCE THEOREMS                            *)
(** ========================================================================= *)

Theorem mc_rebase_id : forall m,
  mc_valid m -> mc_rebase (bv_lnB (mc_bv m)) m = m.
Proof.
  intros [bv W w n p] [Hbv _]; unfold mc_rebase; cbn [mc_bv mc_W mc_w mc_n mc_p] in *.
  rewrite (bvcyl_rebase_id bv Hbv); reflexivity.
Qed.

Theorem mc_rebase_compose : forall lnB2 lnB3 m,
  lnB2 <> 0 -> lnB3 <> 0 ->
  mc_rebase lnB3 (mc_rebase lnB2 m) = mc_rebase lnB3 m.
Proof.
  intros lnB2 lnB3 [bv W w n p] H2 H3; unfold mc_rebase; cbn [mc_bv mc_W mc_w mc_n mc_p].
  rewrite (bvcyl_rebase_compose lnB2 lnB3 bv H2 H3); reflexivity.
Qed.

Theorem mc_mirror_commutes_rebase : forall lnB2 m,
  mc_mirror (mc_rebase lnB2 m) = mc_rebase lnB2 (mc_mirror m).
Proof.
  intros lnB2 [bv W w n p]; unfold mc_mirror, mc_rebase; cbn [mc_bv mc_W mc_w mc_n mc_p].
  rewrite bvcyl_mirror_commutes_rebase; reflexivity.
Qed.

Theorem mc_rebase_preserves_decode : forall lnB2 m,
  lnB2 <> 0 -> mc_decode (mc_rebase lnB2 m) = mc_decode m.
Proof.
  intros lnB2 m H2; unfold mc_decode, mc_rebase; cbn [mc_bv].
  apply bvcyl_rebase_preserves_decode; exact H2.
Qed.

Theorem mc_rebase_preserves_osc_point : forall lnB2 m,
  mc_valid m -> lnB2 <> 0 ->
  mc_osc_point (mc_rebase lnB2 m) = mc_osc_point m.
Proof.
  intros lnB2 m [Hbv _] H2; unfold mc_osc_point, mc_rebase; cbn [mc_bv mc_n].
  apply bvcyl_term_point_rebase_inv; assumption.
Qed.

Theorem mc_rebase_preserves_gauss : forall lnB2 m,
  lnB2 <> 0 -> mc_gauss_radial (mc_rebase lnB2 m) = mc_gauss_radial m.
Proof.
  intros lnB2 m H2; unfold mc_gauss_radial, mc_rebase; cbn [mc_bv].
  rewrite (proj1 (bvcyl_rebase_preserves_inv lnB2 (mc_bv m) H2)); reflexivity.
Qed.

Theorem mc_decay_mirror_product : forall m,
  mc_valid m ->
  mc_decay m * mc_decay (mc_mirror m) = / INR (mc_n m).
Proof.
  intros m [Hbv [_ [Hn _]]].
  unfold mc_decay, mc_mirror; cbn [mc_bv mc_n].
  pose proof (bvcyl_term_mirror_product (mc_bv m) (mc_n m - 1)%nat Hbv) as Hprod.
  replace (S (mc_n m - 1)) with (mc_n m) in Hprod by lia; exact Hprod.
Qed.

(** ========================================================================= *)
(** 4. MASTER CYLINDER COHERENCE (ALL 15 AXES UNIFIED)                        *)
(** ========================================================================= *)

Theorem master_cylinder_coherence : forall m lnB2,
  mc_valid m -> lnB2 <> 0 ->
  (* N07 / P00R / N08: 0-ULP decode invariance & sentinel zero separation *)
  mc_decode (mc_rebase lnB2 m) = mc_decode m /\
  mc_decode m <> (0, 0) /\
  (* N01 / N06: mirror commutes with rebase and fixes bv_rho = 0 *)
  mc_mirror (mc_rebase lnB2 m) = mc_rebase lnB2 (mc_mirror m) /\
  (bvcyl_mirror (mc_bv m) = mc_bv m <-> bv_rho (mc_bv m) = 0) /\
  (* N04: Gray round-trip on discrete word *)
  gray_decode (mc_W m) (mc_gray m) = mc_w m /\
  (* N06 / P01: strip & height-ratio invariance *)
  (bvcyl_in_strip (mc_bv (mc_rebase lnB2 m)) <-> bvcyl_in_strip (mc_bv m)) /\
  (* N09 / N10 / P00Q: decay-oscillation rebase invariance & 1/n mirror product *)
  mc_osc_point (mc_rebase lnB2 m) = mc_osc_point m /\
  mc_decay m * mc_decay (mc_mirror m) = / INR (mc_n m) /\
  (* N11: Gaussian radial invariance & positivity *)
  (mc_gauss_radial (mc_rebase lnB2 m) = mc_gauss_radial m /\ 0 < mc_gauss_radial m) /\
  (* N12: quadratic Legendre range *)
  (mc_qleg m = - 1 \/ mc_qleg m = 0 \/ mc_qleg m = 1)%Z /\
  (* N13: signed mirror-crossing determinant *)
  (forall q, mat2_det (kuttaka_mat q) = (- 1)%Z) /\
  (* N14: divisor convolution nonnegativity & square lower bound *)
  ((0 <= mc_div_conv m)%Z /\ (1 <= div_conv_qleg (mc_p m) (mc_n m * mc_n m))%Z) /\
  (* N15: von Mangoldt bounds & divisor-log domain switch *)
  (0 <= mc_von_mangoldt m /\ Rsum_l (map von_mangoldt (divisors (mc_n m))) = ln (INR (mc_n m))).
Proof.
  intros m lnB2 Hval H2.
  pose proof Hval as Hval'.
  destruct Hval as [Hbv [Hw [Hn [Hp Hp2]]]].
  split; [apply mc_rebase_preserves_decode; exact H2 |].
  split; [apply bvcyl_decode_nonzero |].
  split; [apply mc_mirror_commutes_rebase |].
  split; [apply bvcyl_mirror_fixed_iff |].
  split; [unfold mc_gray; apply gray_decode_encode; lia |].
  split; [cbn [mc_bv]; apply bvcyl_in_strip_rebase_iff; assumption |].
  split; [apply mc_rebase_preserves_osc_point; assumption |].
  split; [apply mc_decay_mirror_product; exact Hval' |].
  split; [split; [apply mc_rebase_preserves_gauss; exact H2 | unfold mc_gauss_radial; apply exp_pos] |].
  split; [unfold mc_qleg; apply qleg_range |].
  split; [apply kuttaka_mat_det |].
  split; [split; [unfold mc_div_conv; apply div_conv_qleg_nonneg; assumption |
                  apply div_conv_qleg_sq_ge_1; assumption] |].
  split; [unfold mc_von_mangoldt; apply von_mangoldt_nonneg |
          apply sum_div_von_mangoldt; exact Hn].
Qed.

(** ========================================================================= *)
(** 5. EULER BASE-LINE STEPPING ON THE MASTER CYLINDER (P01a EXTENSION)       *)
(** ========================================================================= *)

(** Advance the master cylinder by an Euler factor `q`: add `ln (INR q)` on
    the base line `bv_lnB` and multiply `mc_n` by `q`. *)
Definition mc_euler_step (q : nat) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mk_bvcyl (bv_rho (mc_bv m))
                          (bv_theta (mc_bv m))
                          (bv_lnB (mc_bv m) + ln (INR q)))
                (mc_W m) (mc_w m) (mc_n m * q)%nat (mc_p m).

(** Raise the master cylinder to Euler power `k`: scale `bv_lnB` by `INR k`
    and raise `mc_n` to `mc_n m ^ k`. *)
Definition mc_euler_pow (k : nat) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mk_bvcyl (bv_rho (mc_bv m))
                          (bv_theta (mc_bv m))
                          (INR k * bv_lnB (mc_bv m)))
                (mc_W m) (mc_w m) (mc_n m ^ k)%nat (mc_p m).

Theorem mc_euler_step_decode : forall s q m,
  mc_bv m = bvcyl_nat_base s (mc_n m) ->
  (1 <= mc_n m)%nat -> (1 <= q)%nat ->
  mc_decode (mc_euler_step q m) = c_mul (mc_decode m) (nat_cpow_neg q s) /\
  mc_decode (mc_euler_step q m) = nat_cpow_neg (mc_n m * q) s.
Proof.
  intros s q m Hbv Hn Hq.
  unfold mc_decode, mc_euler_step; cbn [mc_bv]; rewrite Hbv.
  change (bv_rho (bvcyl_nat_base s (mc_n m))) with (- fst s).
  change (bv_theta (bvcyl_nat_base s (mc_n m))) with (- snd s).
  change (bv_lnB (bvcyl_nat_base s (mc_n m))) with (ln (INR (mc_n m))).
  destruct (bvcyl_euler_base_step s (mc_n m) q Hn Hq) as [H1 H2].
  split.
  - rewrite <- H1, (bvcyl_nat_base_decode s q); reflexivity.
  - rewrite H2, bvcyl_nat_base_decode; reflexivity.
Qed.

Theorem mc_euler_pow_decode : forall s k m,
  mc_bv m = bvcyl_nat_base s (mc_n m) ->
  (1 <= mc_n m)%nat ->
  mc_decode (mc_euler_pow k m) = c_pow (mc_decode m) k /\
  mc_decode (mc_euler_pow k m) = nat_cpow_neg (mc_n m ^ k) s.
Proof.
  intros s k m Hbv Hn.
  unfold mc_decode, mc_euler_pow; cbn [mc_bv]; rewrite Hbv.
  change (bv_rho (bvcyl_nat_base s (mc_n m))) with (- fst s).
  change (bv_theta (bvcyl_nat_base s (mc_n m))) with (- snd s).
  change (bv_lnB (bvcyl_nat_base s (mc_n m))) with (ln (INR (mc_n m))).
  exact (bvcyl_euler_pow_step s (mc_n m) k Hn).
Qed.

Theorem mc_euler_step_qleg : forall q m,
  mc_valid m ->
  mc_qleg (mc_euler_step q m) = (mc_qleg m * qleg (mc_p m) (Z.of_nat q))%Z.
Proof.
  intros q m [_ [_ [_ [Hp Hp2]]]].
  unfold mc_qleg, mc_euler_step; cbn [mc_n mc_p].
  rewrite Nat2Z.inj_mul; apply qleg_mul; assumption.
Qed.

Theorem mc_euler_step_div_conv : forall q m,
  mc_valid m -> (1 <= q)%nat -> Nat.gcd (mc_n m) q = 1%nat ->
  mc_div_conv (mc_euler_step q m) = (mc_div_conv m * div_conv_qleg (mc_p m) q)%Z.
Proof.
  intros q m [_ [_ [Hn [Hp Hp2]]]] Hq Hcop.
  unfold mc_div_conv, mc_euler_step; cbn [mc_n mc_p].
  apply div_conv_qleg_mul; assumption.
Qed.
