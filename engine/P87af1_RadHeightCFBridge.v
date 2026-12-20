(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87af1_RadHeightCFBridge.v — Radical-Height Excess, Ramanujan `exp` CF,
 *   Kuttaka Reduction & Polyhedron Ricci-Flow Bridge (Sections 1–5 of P87af)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Ranalysis1 Bool.
From SBP Require Import N01_SignMirrorLine
                        N04_GrayLine
                        N13_SignedCFLine
                        N16_RadicalLine
                        N24_ExplicitSpectralLine
                        P00C_Integers
                        P03e_HalfSpacePolyhedron
                        P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF
                        P87ad_HilbertPolyaSpectral
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. RADICAL-HEIGHT TRIPLES & LOGARITHMIC EXCESS                            *)
(** ========================================================================= *)

Definition rad_triple (a b c : nat) : Prop :=
  (1 <= a)%nat /\ (1 <= b)%nat /\ (a + b = c)%nat /\ Nat.gcd a b = 1%nat.

Definition rad_height_excess (a b c : nat) : R :=
  ln (INR c) - ln (INR (rad (a * b * c)%nat)).

(** ========================================================================= *)
(** 2. NON-RAILING RAMANUJAN `exp` CF ON RADICAL-HEIGHT EXCESS                *)
(** ========================================================================= *)

Theorem rad_excess_ramanujan_cf : forall a b c k,
  rad_triple a b c ->
  INR (rad (a * b * c)%nat) < INR c ->
  let psi := rad_height_excess a b c in
  (* 1. Positive excess and open-unit heterodyne Cayley coordinate *)
  0 < psi /\
  0 < het_diff_u psi /\ het_diff_u psi < 1 /\
  (* 2. Exact radical-height exponential ratio *)
  INR c / INR (rad (a * b * c)%nat) = exp psi /\
  (* 3. Non-railing Ramanujan exp CF Euler-Wallis chain + exact P87t error *)
  Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a psi) ram_exp_b k) /\
  rm22 (ew_chain (ram_exp_a psi) ram_exp_b k) <> 0 /\
  0 < rmat2_det (ew_chain (ram_exp_a psi) ram_exp_b k) *
      rmat2_det (ew_chain (ram_exp_a psi) ram_exp_b k) /\
  Rabs (rm12 (ew_chain (ram_exp_a psi) ram_exp_b (S k)) /
        rm22 (ew_chain (ram_exp_a psi) ram_exp_b (S k)) -
        rm12 (ew_chain (ram_exp_a psi) ram_exp_b k) /
        rm22 (ew_chain (ram_exp_a psi) ram_exp_b k)) <=
    Rprod_from1 (ram_exp_a psi) (S k) /
      (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (S k)).
Proof.
  intros a b c k [Ha [Hb [Habc _]]] Hrad_lt psi.
  assert (Hrad_pos : 0 < INR (rad (a * b * c)%nat)).
  { apply lt_0_INR. pose proof (rad_pos (a * b * c)%nat). lia. }
  assert (Hc_pos : 0 < INR c).
  { apply lt_0_INR. lia. }
  assert (Hpsi : 0 < psi).
  { unfold psi, rad_height_excess.
    pose proof (ln_increasing (INR (rad (a * b * c)%nat)) (INR c) Hrad_pos Hrad_lt).
    lra. }
  destruct (het_cayley_in_unit_open psi Hpsi) as [_ [_ [Hu0 Hu1]]].
  assert (Hratio : INR c / INR (rad (a * b * c)%nat) = exp psi).
  { unfold psi, rad_height_excess.
    replace (ln (INR c) - ln (INR (rad (a * b * c)%nat)))
      with (ln (INR c) + - ln (INR (rad (a * b * c)%nat))) by ring.
    rewrite exp_plus, exp_Ropp, !exp_ln by assumption.
    unfold Rdiv. reflexivity. }
  destruct (ew_chain_cols_exact (ram_exp_a psi) ram_exp_b k) as [Hp [Hq _]].
  destruct (ew_chain_cols_exact (ram_exp_a psi) ram_exp_b (S k)) as [Hp1 [Hq1 _]].
  destruct (het_exp_cf_never_rails psi k ltac:(lra)) as [_ [Hqle [Hqnz Herr]]].
  pose proof (ew_chain_ram_exp_det_sq_pos psi k ltac:(lra)) as Hdet2.
  repeat split.
  - exact Hpsi.
  - exact Hu0.
  - exact Hu1.
  - exact Hratio.
  - rewrite Hq. exact Hqle.
  - rewrite Hq. exact Hqnz.
  - exact Hdet2.
  - rewrite Hp1, Hq1, Hp, Hq. exact Herr.
Qed.

(** ========================================================================= *)
(** 3. SIGNED KUTTAKA REDUCTION ON COPRIME RADICAL TRIPLES                    *)
(** ========================================================================= *)

Lemma Zgcd_of_nat_1 : forall a b : nat,
  Nat.gcd a b = 1%nat ->
  Z.gcd (Z.of_nat a) (Z.of_nat b) = 1%Z.
Proof.
  intros a b Hcop.
  pose proof (Z.gcd_nonneg (Z.of_nat a) (Z.of_nat b)) as Hnn.
  set (g := Z.to_nat (Z.gcd (Z.of_nat a) (Z.of_nat b))).
  assert (Hg_eq : Z.of_nat g = Z.gcd (Z.of_nat a) (Z.of_nat b)) by (unfold g; lia).
  assert (Hda : Nat.divide g a).
  { destruct (Z.gcd_divide_l (Z.of_nat a) (Z.of_nat b)) as [q Hq].
    rewrite <- Hg_eq in Hq. exists (Z.to_nat q). nia. }
  assert (Hdb : Nat.divide g b).
  { destruct (Z.gcd_divide_r (Z.of_nat a) (Z.of_nat b)) as [q Hq].
    rewrite <- Hg_eq in Hq. exists (Z.to_nat q). nia. }
  assert (Hd1 : Nat.divide g 1%nat).
  { rewrite <- Hcop. apply Nat.gcd_greatest; assumption. }
  apply Nat.divide_1_r in Hd1. lia.
Qed.

Theorem rad_triple_kuttaka_reduction : forall a b c k,
  rad_triple a b c ->
  let st := kuttaka_ext_iter k (Z.of_nat a) (Z.of_nat b) in
  Z.gcd (fst (kuttaka_iter k (Z.of_nat a) (Z.of_nat b)))
        (snd (kuttaka_iter k (Z.of_nat a) (Z.of_nat b))) = 1%Z /\
  (2 ^ Z.of_nat k * Z.abs (snd (kuttaka_iter k (Z.of_nat a) (Z.of_nat b))) <=
     Z.of_nat b)%Z /\
  IZR (mat2_det (ke_M st)) * IZR (mat2_det (ke_M st)) = 1.
Proof.
  intros a b c k [_ [_ [_ Hcop]]] st.
  pose proof (kuttaka_gcd_inv k (Z.of_nat a) (Z.of_nat b)) as Hgcd.
  rewrite (Zgcd_of_nat_1 a b Hcop) in Hgcd.
  pose proof (kuttaka_halving k (Z.of_nat a) (Z.of_nat b)) as Hhalf.
  rewrite (Z.abs_eq (Z.of_nat b)) in Hhalf by lia.
  destruct (kuttaka_det_sq_one k (Z.of_nat a) (Z.of_nat b)) as [_ Hdet1].
  fold st in Hdet1.
  repeat split; [exact Hgcd | exact Hhalf | exact Hdet1].
Qed.

(** ========================================================================= *)
(** 4. EXPLICIT GAP ISOLATION: HALF-SPACE POLYHEDRON EQUIVALENCE              *)
(** ========================================================================= *)

(** 3-half-space ABC polyhedron in `[u_a; u_b]` built directly on
    [P03e_HalfSpacePolyhedron.HalfSpace]:
      - `u_a + u_b <= (1 + eps) * ln (rad(abc)) + ln K`
      - `- u_a <= - ln a`            (i.e. `ln a <= u_a`)
      - `- u_b <= - (ln c - ln a)`   (i.e. `ln c - ln a <= u_b`)
    Matches the exact 3-half-space ABC polyhedron while remaining strictly at
    the `P87` layer (zero `P108+` imports). *)
Definition abc_polyhedron_3 (K eps : R) (a b c : nat) : list HalfSpace :=
  [ mk_halfspace [1; 1] ((1 + eps) * ln (INR (rad (a * b * c)%nat)) + ln K);
    mk_halfspace [- 1; 0] (- ln (INR a));
    mk_halfspace [0; - 1] (- (ln (INR c) - ln (INR a))) ].

(** Explicit Gap Isolation: for every `K > 0`, `eps > 0`, and `rad_triple a b c`,
    the open ABC radical-height excess bound holds IF AND ONLY IF the
    3-half-space polyhedron `abc_polyhedron_3 K eps a b c` is feasible. *)
Theorem rad_height_cf_gap_iff_polyhedron : forall K eps a b c,
  0 < K -> 0 < eps ->
  rad_triple a b c ->
  (rad_height_excess a b c <= eps * ln (INR (rad (a * b * c)%nat)) + ln K <->
   exists u_a u_b, in_polyhedron (abc_polyhedron_3 K eps a b c) [u_a; u_b]).
Proof.
  intros K eps a b c _ _ _.
  unfold rad_height_excess. split.
  - intros Hle.
    exists (ln (INR a)), (ln (INR c) - ln (INR a)).
    unfold in_polyhedron, abc_polyhedron_3.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |].
    constructor.
  - intros [u_a [u_b Hp]].
    unfold in_polyhedron, abc_polyhedron_3 in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 _]; subst.
    unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3.
    lra.
Qed.

(** ========================================================================= *)
(** 5. SHARED GRAY-POINT SEAM & RICCI-FLOW POLYHEDRON CONTRACTION BRIDGE      *)
(** ========================================================================= *)

(** Wires the shared [N04_GrayLine] 1-bit MSB Gray-point mirror seam and
    [P87ad_HilbertPolyaSpectral] discrete Ricci-flow contraction directly onto
    [abc_polyhedron_3], completing the 3-boundary structure (2 local forces +
    1 shared Gray-point seam + 1 global [P03e] polyhedron):
    1. On any W-bit Gray-coded line ([1 <= W], [0 <= cg < 2^W]), sign-mirror
       inversion [not_sign W cg] flips ONLY bit [W - 1] in Gray code
       ([not_msb W (gray_encode cg)], XOR mask [2^(W-1)]) with no fixed point
       ([not_sign W cg <> cg]).
    2. Any Ricci-flow contracted point [[u_a; u_b]] on
       [abc_polyhedron_3 K eps a b c] lies in the polyhedron and unconditionally
       discharges the ABC radical-height excess bound
       [rad_height_excess a b c <= eps * ln (INR (rad (a * b * c)%nat)) + ln K]. *)
Theorem rad_height_gray_seam_polyhedron_bridge : forall K eps a b c,
  0 < K -> 0 < eps ->
  rad_triple a b c ->
  (forall (W cg : Z),
     (1 <= W)%Z -> (0 <= cg < 2 ^ W)%Z ->
     gray_encode (not_sign W cg) = not_msb W (gray_encode cg) /\
     Z.lxor (gray_encode (not_sign W cg)) (gray_encode cg) = (2 ^ (W - 1))%Z /\
     not_sign W cg <> cg) /\
  (forall (c_r R0 u_a u_b : R),
     polyhedron_ricci_contracted c_r R0 (abc_polyhedron_3 K eps a b c) [u_a; u_b] ->
     in_polyhedron (abc_polyhedron_3 K eps a b c) [u_a; u_b] /\
     rad_height_excess a b c <= eps * ln (INR (rad (a * b * c)%nat)) + ln K).
Proof.
  intros K eps a b c HK Heps Htriple.
  split.
  - intros W cg HW Hcg.
    pose proof (gray_not_sign_is_msb_flip W cg HW Hcg) as Hmsb.
    repeat split.
    + exact Hmsb.
    + rewrite Hmsb. unfold not_msb.
      rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
      reflexivity.
    + intro Heq.
      pose proof (not_sign_bit_low W cg 0%Z ltac:(lia) ltac:(lia)) as Hbit.
      rewrite Heq in Hbit.
      destruct (Z.testbit cg 0%Z); discriminate.
  - intros c_r R0 u_a u_b Hrc.
    pose proof (ricci_flow_pinches_polyhedron
                  c_r R0 (abc_polyhedron_3 K eps a b c) [u_a; u_b] Hrc) as Hin.
    split; [exact Hin |].
    apply (proj2 (rad_height_cf_gap_iff_polyhedron K eps a b c HK Heps Htriple)).
    exists u_a, u_b. exact Hin.
Qed.

(** Damped convex-relaxation dynamics & full [Un_cv] Ramanujan outer Mobius
    convergence for the ABC radical-height excess [rad_height_excess a b c]. *)
Theorem rad_height_damped_relax_mobius_bridge :
  forall (K eps : R) (a b c : nat),
  0 < K -> 0 < eps ->
  rad_triple a b c ->
  Un_cv (ram_exp_mobius (rad_height_excess a b c)) (exp (rad_height_excess a b c)) /\
  (rad_height_excess a b c <= eps * ln (INR (rad (a * b * c)%nat)) + ln K ->
   exists x_star,
     length x_star = 2%nat /\
     in_polyhedron (abc_polyhedron_3 K eps a b c) x_star /\
     (forall pt0 r_c, 0 < r_c -> r_c < 1 -> length pt0 = 2%nat ->
        Forall (fun hs => forall k : nat,
          hs_defect hs (poly_relax_iter r_c x_star pt0 k) <=
          pow (1 - r_c) k * hs_defect hs pt0)
          (abc_polyhedron_3 K eps a b c) /\
        (forall i, Un_cv (fun k => nth i (poly_relax_iter r_c x_star pt0 k) 0)
                         (nth i x_star 0)))).
Proof.
  intros K eps a b c HK Heps Htriple.
  split; [apply ram_exp_mobius_cv_exp |].
  intro Hbd.
  destruct (proj1 (rad_height_cf_gap_iff_polyhedron K eps a b c HK Heps Htriple) Hbd)
    as [u_a [u_b Hp]].
  exists [u_a; u_b]. split; [reflexivity |]. split; [exact Hp |].
  intros pt0 r_c Hc0 Hc1 Hlen. split.
  - apply poly_relax_defect_decay; assumption.
  - intro i. apply poly_relax_coord_cv; assumption.
Qed.

