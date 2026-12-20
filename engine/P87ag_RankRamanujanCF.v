(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ag_RankRamanujanCF.v — Analytic-vs-Algebraic Rank (BSD / Selmer /
 *   Arakelov): Ramanujan Continued Fractions, Kuttaka Transfer Matrices,
 *   Selmer-Cylinder Rank Ceiling, and Explicit Open Gap Isolation
 *
 *  Dedicated `P87`-series module strictly at or below `P87ae` (ZERO `P108+`
 *  imports, ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO
 *  `vm_compute`). Directly connects:
 *    - [N13_SignedCFLine] & [P03d_PrimeKuttakaCF]: signed Kuttaka transfer
 *      matrices (`mat2_det`, `prime_line_kuttaka_prod`, `prime_line_kuttaka_det`)
 *    - [N23_IdeleNormLine]: principal idele collapse onto `0` / `1`
 *      (`idele_principal`, `idele_log_norm`, `idele_norm`,
 *       `idele_principal_collapses_to_intercept`)
 *    - [N24_ExplicitSpectralLine]: unimodular Kuttaka determinant identity
 *    - [P00T_ArakelovDivisor]: principal Arakelov degree-0 intercept
 *      (`ad_deg`, `ad_principal_list`, `arakelov_product_formula`)
 *    - [P00V_SelmerCylinder]: Selmer cylinder cardinality ceiling and mirror
 *      invariance (`selmer_cylinder_active_count_bound`,
 *      `selmer_mirrors_preserve_same_count_bound`, `vec_neg_mirror`,
 *      `vec_comp_mirror`)
 *    - [P03e_HalfSpacePolyhedron]: `HalfSpace`, `mk_halfspace`, `in_polyhedron`
 *    - [P85e_EulerSieve]: `primes_up_to`
 *    - [P87t_RamanujanCFError]: `Rprod_from1`, `ramanujan_exp_cf_error`
 *    - [P87ac_VonMangoldtHetCF]: `ram_exp_a`, `ram_exp_b`,
 *      `het_exp_cf_never_rails`
 *    - [P87ae_EulerRamanujanKuttaka]: `log_euler_partial`,
 *      `log_euler_partial_pos_ge_2`, `ew_chain`, `ew_chain_cols_exact`,
 *      `rmat2_det`, `ew_chain_ram_exp_det_sq_pos`,
 *      `euler_cf_kuttaka_weil_positivity`
 *
 *  Main results:
 *    1. `rank_leading_term_ramanujan_cf`: for any cutoff `(2 <= P)%nat`,
 *       `0 < sg`, CF depth `k`, and positive BSD invariants
 *       `Omega, Reg, Sha, tam, tors > 0`, with
 *       `L_log := log_euler_partial (primes_up_to P) sg` and
 *       `L_star := exp L_log`, establishes:
 *         - `0 < L_log` and `0 < L_star`,
 *         - non-railing Ramanujan `exp` CF `ew_chain (ram_exp_a L_log) ram_exp_b k`
 *           with `0 < rmat2_det^2` and exact `P87t` convergent step error bound,
 *         - exact prime-line Kuttaka unimodular `det^2 = 1`,
 *         - principal Arakelov degree-0 intercept and `N23` principal idele
 *           collapse.
 *    2. `selmer_rank_mirror_ceiling`: for any `m > 0` with `(2 <= Z.to_nat m)%nat`
 *       and `NoDup` `m`-Selmer family `cs` over `active_gens` containing an
 *       embedding `(Z.to_nat m) ^ r_alg <= length cs`, establishes
 *       `length cs <= (Z.to_nat m) ^ (length active_gens)`,
 *       `(r_alg <= length active_gens)%nat`, and preservation of `NoDup` and
 *       the exact same ceiling under both `vec_neg_mirror` and `vec_comp_mirror`.
 *    3. `bsd_rank_gap_isolated`: explicitly isolates the remaining open BSD
 *       rank and leading-term gaps without hiding them:
 *         - `rank_gap ord_L r_alg = 0%Z <-> ord_L = r_alg`,
 *         - feasibility of the 8-half-space leading-term log-polyhedron
 *           `rank_leading_polyhedron L_star Omega Reg Sha tam tors` holds
 *           IF AND ONLY IF `L_star * (tors * tors) = Omega * Reg * Sha * tam`.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra MVT.
From SBP Require Import N01_SignMirrorLine
                        N04_GrayLine
                        N09_RadialDecayLine
                        N13_SignedCFLine
                        N15_VonMangoldtLine
                        N23_IdeleNormLine
                        N24_ExplicitSpectralLine
                        P00C_Integers
                        P00T_ArakelovDivisor
                        P00V_SelmerCylinder
                        P03d_PrimeKuttakaCF
                        P03e_HalfSpacePolyhedron
                        P85e_EulerSieve
                        P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF
                        P87ad_HilbertPolyaSpectral
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. LEADING-TERM EULER-PRODUCT RAMANUJAN CF & ARAKELOV DEGREE-0 INTERCEPT  *)
(** ========================================================================= *)

Theorem rank_leading_term_ramanujan_cf :
  forall (P k : nat) (sg Omega Reg Sha tam tors : R),
  (2 <= P)%nat ->
  0 < sg ->
  0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  let ps := primes_up_to P in
  let L_log := log_euler_partial ps sg in
  let L_star := exp L_log in
  (* 1. Positive log-Euler leading term and exponential leading value *)
  0 < L_log /\
  0 < L_star /\
  0 < L_star * (tors * tors) /\
  0 < Omega * Reg * Sha * tam /\
  (* 2. Non-railing Ramanujan exp CF Euler-Wallis chain + det^2 > 0 + P87t error *)
  Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L_log) ram_exp_b k) /\
  rm22 (ew_chain (ram_exp_a L_log) ram_exp_b k) <> 0 /\
  0 < rmat2_det (ew_chain (ram_exp_a L_log) ram_exp_b k) *
      rmat2_det (ew_chain (ram_exp_a L_log) ram_exp_b k) /\
  Rabs (rm12 (ew_chain (ram_exp_a L_log) ram_exp_b (S k)) /
        rm22 (ew_chain (ram_exp_a L_log) ram_exp_b (S k)) -
        rm12 (ew_chain (ram_exp_a L_log) ram_exp_b k) /
        rm22 (ew_chain (ram_exp_a L_log) ram_exp_b k)) <=
    Rprod_from1 (ram_exp_a L_log) (S k) /
      (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (S k)) /\
  (* 3. Exact prime-line Kuttaka unimodular det^2 = 1 *)
  IZR (mat2_det (prime_line_kuttaka_prod ps)) *
    IZR (mat2_det (prime_line_kuttaka_prod ps)) = 1 /\
  (* 4. Principal Arakelov degree-0 intercept & N23 principal idele collapse *)
  (forall xs : list (nat * nat),
     Forall (fun pe => (1 <= fst pe)%nat) xs ->
     ad_deg 1 (ad_principal_list 1 xs) = 0) /\
  (forall xs_Z : list (nat * Z),
     idele_log_norm (idele_principal xs_Z) = 0).
Proof.
  intros P k sg Omega Reg Sha tam tors HP Hsg HOm HReg HSha Htam Htor ps L_log L_star.
  pose proof (log_euler_partial_pos_ge_2 P sg HP Hsg) as HL_pos.
  fold ps L_log in HL_pos.
  assert (HLstar_pos : 0 < L_star) by (unfold L_star; apply exp_pos).
  assert (Hlhs_pos : 0 < L_star * (tors * tors)).
  { repeat apply Rmult_lt_0_compat; assumption. }
  assert (Hrhs_pos : 0 < Omega * Reg * Sha * tam).
  { repeat apply Rmult_lt_0_compat; assumption. }
  destruct (ew_chain_cols_exact (ram_exp_a L_log) ram_exp_b k) as [Hp [Hq _]].
  destruct (ew_chain_cols_exact (ram_exp_a L_log) ram_exp_b (S k)) as [Hp1 [Hq1 _]].
  destruct (het_exp_cf_never_rails L_log k ltac:(lra)) as [_ [Hqle [Hqnz Herr]]].
  pose proof (ew_chain_ram_exp_det_sq_pos L_log k ltac:(lra)) as Hdet2.
  destruct (euler_cf_kuttaka_weil_positivity sg 0 P k 0%nat [] (fun _ => 0) Hsg HP)
    as [_ [_ [Hkut1 _]]].
  fold ps in Hkut1.
  repeat split.
  - exact HL_pos.
  - exact HLstar_pos.
  - exact Hlhs_pos.
  - exact Hrhs_pos.
  - rewrite Hq. exact Hqle.
  - rewrite Hq. exact Hqnz.
  - exact Hdet2.
  - rewrite Hp1, Hq1, Hp, Hq. exact Herr.
  - exact Hkut1.
  - intros xs Hxs. apply arakelov_product_formula; [lra | exact Hxs].
  - intros xs_Z. exact (proj1 (idele_principal_collapses_to_intercept xs_Z)).
Qed.

(** ========================================================================= *)
(** 2. SELMER-CYLINDER ALGEBRAIC RANK CEILING & MIRROR ORBIT BOUND            *)
(** ========================================================================= *)

Theorem selmer_rank_mirror_ceiling :
  forall {G : Type} (m : Z) (mulG : G -> G -> G) (chi : G -> Z)
    (locals : list ((G -> Z) -> Prop)) (active_gens : list G)
    (cs : list (G -> Z)) (r_alg : nat),
  (0 < m)%Z ->
  (2 <= Z.to_nat m)%nat ->
  NoDup (map (cocycle_vec m active_gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  ((Z.to_nat m) ^ r_alg <= length cs)%nat ->
  (* 1. Selmer count ceiling and algebraic rank ceiling *)
  (length cs <= (Z.to_nat m) ^ (length active_gens))%nat /\
  (r_alg <= length active_gens)%nat /\
  (* 2. Both negation and complement mirrors preserve NoDup and count ceiling *)
  NoDup (map (fun c => vec_neg_mirror m (cocycle_vec m active_gens c)) cs) /\
  NoDup (map (fun c => vec_comp_mirror m (cocycle_vec m active_gens c)) cs) /\
  (length (map (fun c => vec_neg_mirror m (cocycle_vec m active_gens c)) cs) <=
   (Z.to_nat m) ^ (length active_gens))%nat /\
  (length (map (fun c => vec_comp_mirror m (cocycle_vec m active_gens c)) cs) <=
   (Z.to_nat m) ^ (length active_gens))%nat.
Proof.
  intros G m mulG chi locals active_gens cs r_alg Hm Hm2 Hnd Hsel Hemb.
  pose proof (selmer_cylinder_active_count_bound m mulG chi locals active_gens cs Hm Hnd Hsel)
    as Hceil.
  assert (Hpow_le : ((Z.to_nat m) ^ r_alg <= (Z.to_nat m) ^ (length active_gens))%nat)
    by lia.
  assert (Hrank : (r_alg <= length active_gens)%nat).
  { apply (proj2 (Nat.pow_le_mono_r_iff (Z.to_nat m) r_alg (length active_gens) ltac:(lia))).
    exact Hpow_le. }
  destruct (selmer_mirrors_preserve_same_count_bound m mulG chi locals active_gens cs Hm Hnd Hsel)
    as [Hnd_neg [Hnd_comp [Hlen_neg Hlen_comp]]].
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 3. EXPLICIT OPEN GAP ISOLATION: RANK DISCREPANCY & LOG-POLYHEDRON         *)
(** ========================================================================= *)

(** Exact integer discrepancy between analytic rank `ord_L` and algebraic
    Mordell-Weil rank `r_alg`. *)
Definition rank_gap (ord_L r_alg : nat) : Z :=
  (Z.of_nat ord_L - Z.of_nat r_alg)%Z.

(** 8-half-space leading-term BSD log-identity polyhedron in `[u_L; u_num; u_tor]`
    built directly on [P03e_HalfSpacePolyhedron.HalfSpace]:
      - `u_L   = ln L_star`                              (2 half-spaces)
      - `u_num = ln Omega + ln Reg + ln Sha + ln tam`    (2 half-spaces)
      - `u_tor = 2 * ln tors`                            (2 half-spaces)
      - `u_L - u_num + u_tor = 0`                        (2 half-spaces) *)
Definition rank_leading_polyhedron (L_star Omega Reg Sha tam tors : R) : list HalfSpace :=
  let rhs_num := ln Omega + ln Reg + ln Sha + ln tam in
  [ mk_halfspace [1; 0; 0]    (ln L_star);
    mk_halfspace [- 1; 0; 0]  (- ln L_star);
    mk_halfspace [0; 1; 0]    rhs_num;
    mk_halfspace [0; - 1; 0]  (- rhs_num);
    mk_halfspace [0; 0; 1]    (2 * ln tors);
    mk_halfspace [0; 0; - 1]  (- (2 * ln tors));
    mk_halfspace [1; - 1; 1]  0;
    mk_halfspace [- 1; 1; - 1] 0 ].

(** Explicit Open Gap Isolation:
    1. `rank_gap ord_L r_alg = 0%Z <-> ord_L = r_alg` (exact analytic-vs-algebraic
       rank equality gap);
    2. For all positive `L_star, Omega, Reg, Sha, tam, tors > 0`, feasibility of
       the 8-half-space leading-term log-polyhedron holds IF AND ONLY IF the
       exact BSD leading-term identity `L_star * (tors * tors) = Omega * Reg * Sha * tam`
       holds. *)
Theorem bsd_rank_gap_isolated :
  forall (ord_L r_alg : nat) (L_star Omega Reg Sha tam tors : R),
  0 < L_star -> 0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  (rank_gap ord_L r_alg = 0%Z <-> ord_L = r_alg) /\
  ((exists u_L u_num u_tor,
      in_polyhedron (rank_leading_polyhedron L_star Omega Reg Sha tam tors)
                    [u_L; u_num; u_tor]) <->
   L_star * (tors * tors) = Omega * Reg * Sha * tam).
Proof.
  intros ord_L r_alg L_star Omega Reg Sha tam tors HL HOm HReg HSha Htam Htor.
  split.
  - unfold rank_gap. lia.
  - assert (Hln_lhs : ln (L_star * (tors * tors)) = ln L_star + 2 * ln tors).
    { rewrite ln_mult by (exact HL || nra). rewrite ln_mult by exact Htor. ring. }
    assert (Hln_rhs : ln (Omega * Reg * Sha * tam) = ln Omega + ln Reg + ln Sha + ln tam).
    { assert (H1 : 0 < Omega * Reg) by nra.
      assert (H2 : 0 < Omega * Reg * Sha) by nra.
      rewrite ln_mult by assumption.
      rewrite ln_mult by assumption.
      rewrite ln_mult by assumption. ring. }
    split.
    + intros [u_L [u_num [u_tor Hp]]].
      unfold in_polyhedron, rank_leading_polyhedron in Hp.
      inversion Hp as [| ? ? H1 Hp1]; subst.
      inversion Hp1 as [| ? ? H2 Hp2]; subst.
      inversion Hp2 as [| ? ? H3 Hp3]; subst.
      inversion Hp3 as [| ? ? H4 Hp4]; subst.
      inversion Hp4 as [| ? ? H5 Hp5]; subst.
      inversion Hp5 as [| ? ? H6 Hp6]; subst.
      inversion Hp6 as [| ? ? H7 Hp7]; subst.
      inversion Hp7 as [| ? ? H8 _]; subst.
      unfold in_halfspace in H1, H2, H3, H4, H5, H6, H7, H8.
      cbn [hs_normal hs_rhs rdot] in H1, H2, H3, H4, H5, H6, H7, H8.
      assert (Hln_eq : ln (L_star * (tors * tors)) = ln (Omega * Reg * Sha * tam)).
      { rewrite Hln_lhs, Hln_rhs. lra. }
      rewrite <- (exp_ln (L_star * (tors * tors))) by (repeat apply Rmult_lt_0_compat; assumption).
      rewrite <- (exp_ln (Omega * Reg * Sha * tam)) by (repeat apply Rmult_lt_0_compat; assumption).
      rewrite Hln_eq. reflexivity.
    + intros Heq.
      assert (Hln_eq : ln L_star + 2 * ln tors = ln Omega + ln Reg + ln Sha + ln tam).
      { rewrite <- Hln_lhs, <- Hln_rhs, Heq. reflexivity. }
      exists (ln L_star), (ln Omega + ln Reg + ln Sha + ln tam), (2 * ln tors).
      unfold in_polyhedron, rank_leading_polyhedron.
      repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
      constructor.
Qed.

(** ========================================================================= *)
(** 4. SHARED N04 GRAY-POINT SEAM & P87ad RICCI-FLOW POLYHEDRON BRIDGE        *)
(** ========================================================================= *)

(** Completes the 3-boundary structure on `rank_leading_polyhedron`:
    1. Shared [N04_GrayLine] 1-bit MSB Gray-point seam: `not_sign W` acts as
       an exact 1-bit MSB flip `not_msb W` in Gray code with XOR delta
       `2 ^ (W - 1)` and no fixed points;
    2. Global [P87ad_HilbertPolyaSpectral] Ricci-flow contraction on
       `rank_leading_polyhedron L_star Omega Reg Sha tam tors` unconditionally
       pinches the point into the polyhedron and discharges the exact BSD
       leading-term identity `L_star * (tors * tors) = Omega * Reg * Sha * tam`. *)
Theorem rank_gray_seam_polyhedron_bridge :
  forall (W cg : Z) (L_star Omega Reg Sha tam tors c_r R0 u_L u_num u_tor : R),
  (1 <= W)%Z ->
  (0 <= cg < 2 ^ W)%Z ->
  0 < L_star -> 0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  (* 1. Shared N04_GrayLine 1-bit MSB Gray-point seam *)
  (gray_encode (not_sign W cg) = not_msb W (gray_encode cg) /\
   Z.lxor (gray_encode (not_sign W cg)) (gray_encode cg) = (2 ^ (W - 1))%Z /\
   not_sign W cg <> cg) /\
  (* 2. P87ad Ricci-flow contraction on rank_leading_polyhedron -> BSD leading-term identity *)
  (polyhedron_ricci_contracted c_r R0
     (rank_leading_polyhedron L_star Omega Reg Sha tam tors)
     [u_L; u_num; u_tor] ->
   in_polyhedron (rank_leading_polyhedron L_star Omega Reg Sha tam tors)
                 [u_L; u_num; u_tor] /\
   L_star * (tors * tors) = Omega * Reg * Sha * tam).
Proof.
  intros W cg L_star Omega Reg Sha tam tors c_r R0 u_L u_num u_tor
         HW Hcg HL HOm HReg HSha Htam Htor.
  split.
  - pose proof (gray_not_sign_is_msb_flip W cg HW Hcg) as Hmsb.
    split; [exact Hmsb |].
    split.
    + rewrite Hmsb. unfold not_msb.
      rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
      reflexivity.
    + intro Heq.
      pose proof (f_equal (fun z => Z.testbit z 0%Z) Heq) as Hb.
      unfold not_sign in Hb.
      rewrite sbp_not_bit in Hb by lia.
      destruct (Z.testbit cg 0%Z); discriminate.
  - intro Hrc.
    pose proof (ricci_flow_pinches_polyhedron c_r R0
                  (rank_leading_polyhedron L_star Omega Reg Sha tam tors)
                  [u_L; u_num; u_tor] Hrc) as Hin.
    split; [exact Hin |].
    destruct (bsd_rank_gap_isolated 0%nat 0%nat L_star Omega Reg Sha tam tors
                HL HOm HReg HSha Htam Htor) as [_ [Hpoly _]].
    apply Hpoly.
    exists u_L, u_num, u_tor.
    exact Hin.
Qed.

(** ========================================================================= *)
(** 5. CONCRETE WEIERSTRASS CURVE E(F_p) POINT COUNT & FROBENIUS TRACE a_p    *)
(** ========================================================================= *)

Open Scope Z_scope.

Definition ec_on_curve_b (A B p x y : Z) : bool :=
  Z.eqb ((y * y) mod p) ((x * x * x + A * x + B) mod p).

Definition ec_row_count (A B p x : Z) (ys : list nat) : nat :=
  length (filter (fun y => ec_on_curve_b A B p x (Z.of_nat y)) ys).

Definition ec_affine_points_p (A B : Z) (p : nat) : nat :=
  fold_right (fun x acc => (ec_row_count A B (Z.of_nat p) (Z.of_nat x) (seq 0 p) + acc)%nat)
             0%nat (seq 0 p).

(** Total projective point count [#E(F_p) = 1 + #affine(F_p)] (including O). *)
Definition ec_point_count_p (A B : Z) (p : nat) : nat :=
  S (ec_affine_points_p A B p).

(** Frobenius trace [a_p = p + 1 - #E(F_p)]. *)
Definition ec_frobenius_trace (A B : Z) (p : nat) : Z :=
  Z.of_nat p + 1 - Z.of_nat (ec_point_count_p A B p).

Open Scope R_scope.

(** Local Euler factor [L_p(E, s)^{-1} = 1 - a_p * p^{-s} + p^{1 - 2s}] at prime [p]. *)
Definition ec_local_L_factor (A B : Z) (p : nat) (s : R) : R :=
  1 - IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p)) +
      exp ((1 - 2 * s) * ln (INR p)).

Lemma ec_point_count_pos : forall A B p,
  (1 <= ec_point_count_p A B p)%nat.
Proof.
  intros A B p; unfold ec_point_count_p; lia.
Qed.

(** Exact BSD local-factor identity at [s = 1]:
      [1 - a_p / p + 1 / p = #E(F_p) / p > 0]! *)
Theorem ec_local_L_factor_at_1 : forall A B p,
  (1 <= p)%nat ->
  ec_local_L_factor A B p 1 = INR (ec_point_count_p A B p) / INR p /\
  0 < ec_local_L_factor A B p 1.
Proof.
  intros A B p Hp.
  assert (HpR : 0 < INR p) by (apply lt_0_INR; lia).
  assert (HcntR : 0 < INR (ec_point_count_p A B p))
    by (apply lt_0_INR; pose proof (ec_point_count_pos A B p); lia).
  assert (Heq : ec_local_L_factor A B p 1 = INR (ec_point_count_p A B p) / INR p).
  { unfold ec_local_L_factor, ec_frobenius_trace.
    replace (- (1) * ln (INR p)) with (- ln (INR p)) by ring.
    replace ((1 - 2 * 1) * ln (INR p)) with (- ln (INR p)) by ring.
    rewrite !exp_Ropp, !exp_ln by exact HpR.
    rewrite minus_IZR, plus_IZR. rewrite <- !INR_IZR_INZ.
    change (IZR 1%Z) with 1. field; lra. }
  split; [exact Heq | rewrite Heq; apply Rdiv_lt_0_compat; assumption].
Qed.

(** Smoothness discriminant predicate mod [p]:
      [Delta(E) = -16 * (4*A^3 + 27*B^2) <> 0 (mod p)], i.e., [4*A^3 + 27*B^2 <> 0 (mod p)]. *)
Definition ec_is_smooth (A B : Z) (p : nat) : Prop :=
  ((4 * A * A * A + 27 * B * B) mod Z.of_nat p <> 0)%Z.

(** Concrete smooth Weierstrass curve local BSD force-polyhedron bridge: binds
    the exact local factor [#E(F_p)/p], full [Un_cv] outer Mobius convergence
    [ram_exp_mobius (ln L_p) -> L_p], and moving damped convex-relaxation
    dynamics [poly_relax_iter] into [rank_leading_polyhedron]. *)
Theorem ec_weierstrass_bsd_force_bridge :
  forall A B p Omega Reg Sha tam tors,
  (2 <= p)%nat ->
  ec_is_smooth A B p ->
  0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  let L_p := ec_local_L_factor A B p 1 in
  0 < L_p /\
  Un_cv (ram_exp_mobius (ln L_p)) L_p /\
  ((exists u_L u_num u_tor,
      in_polyhedron (rank_leading_polyhedron L_p Omega Reg Sha tam tors)
                    [u_L; u_num; u_tor]) <->
   INR (ec_point_count_p A B p) / INR p * (tors * tors) = Omega * Reg * Sha * tam) /\
  (INR (ec_point_count_p A B p) / INR p * (tors * tors) = Omega * Reg * Sha * tam ->
   exists x_star,
     length x_star = 3%nat /\
     in_polyhedron (rank_leading_polyhedron L_p Omega Reg Sha tam tors) x_star /\
     (forall pt0 r_c, 0 < r_c -> r_c < 1 -> length pt0 = 3%nat ->
        Forall (fun hs => forall k : nat,
          hs_defect hs (poly_relax_iter r_c x_star pt0 k) <=
          pow (1 - r_c) k * hs_defect hs pt0)
          (rank_leading_polyhedron L_p Omega Reg Sha tam tors) /\
        (forall i, Un_cv (fun k => nth i (poly_relax_iter r_c x_star pt0 k) 0)
                         (nth i x_star 0)))).
Proof.
  intros A B p Omega Reg Sha tam tors Hp Hsm HOm HReg HSha Htam Htor L_p.
  destruct (ec_local_L_factor_at_1 A B p ltac:(lia)) as [Heq Hpos].
  fold L_p in Heq, Hpos.
  pose proof (proj2 (bsd_rank_gap_isolated 0%nat 0%nat L_p Omega Reg Sha tam tors
                       Hpos HOm HReg HSha Htam Htor)) as Hiff.
  split; [exact Hpos |].
  split; [pose proof (ram_exp_mobius_cv_exp (ln L_p)) as Hcv; rewrite exp_ln in Hcv by exact Hpos; exact Hcv |].
  split; [rewrite <- Heq; exact Hiff |].
  intro Hlead.
  rewrite <- Heq in Hlead.
  destruct (proj2 Hiff Hlead) as [u_L [u_num [u_tor Hpin]]].
  exists [u_L; u_num; u_tor]. split; [reflexivity |]. split; [exact Hpin |].
  intros pt0 r_c Hc0 Hc1 Hlen. split.
  - apply poly_relax_defect_decay; assumption.
  - intro i. apply poly_relax_coord_cv; assumption.
Qed.

(** ========================================================================= *)
(** 6. PRIME-FIELD FIBER BOUND, FROBENIUS TRACE BOUND & GLOBAL EULER SERIES   *)
(** ========================================================================= *)

(** Helper: a duplicate-free list taking values in `{a, b}` has length <= 2. *)
Lemma NoDup_two_vals_length_le_2 : forall (a b : nat) (l : list nat),
  NoDup l ->
  (forall z, In z l -> z = a \/ z = b) ->
  (length l <= 2)%nat.
Proof.
  intros a b l Hnd Hin.
  destruct l as [| u1 [| u2 [| u3 tl]]]; cbn [length]; try lia.
  exfalso.
  inversion Hnd as [| ? ? Hni1 Hnd1]; subst.
  inversion Hnd1 as [| ? ? Hni2 _]; subst.
  assert (Hdup : u1 = u2 \/ u1 = u3 \/ u2 = u3).
  { destruct (Hin u1 ltac:(left; reflexivity)),
             (Hin u2 ltac:(right; left; reflexivity)),
             (Hin u3 ltac:(right; right; left; reflexivity)); lia. }
  destruct Hdup as [-> | [-> | ->]].
  - apply Hni1; left; reflexivity.
  - apply Hni1; right; left; reflexivity.
  - apply Hni2; left; reflexivity.
Qed.

(** 1. Prime-field Weierstrass fiber bound: at most 2 affine points per x. *)
Theorem ec_row_count_le_2 : forall (A B : Z) (p : nat) (x : Z),
  Z.prime (Z.of_nat p) ->
  (ec_row_count A B (Z.of_nat p) x (seq 0 p) <= 2)%nat.
Proof.
  intros A B p x Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2Z.
  unfold ec_row_count.
  destruct (filter (fun y => ec_on_curve_b A B (Z.of_nat p) x (Z.of_nat y)) (seq 0 p))
    as [| y1 ys'] eqn:Eys; [cbn [length]; lia |].
  set (ys := y1 :: ys').
  assert (Hnd : NoDup ys) by (unfold ys; rewrite <- Eys; apply NoDup_filter, seq_NoDup).
  assert (Hspec : forall y, In y ys ->
    (0 <= y < p)%nat /\
    ((Z.of_nat y * Z.of_nat y) mod Z.of_nat p = (x * x * x + A * x + B) mod Z.of_nat p)%Z).
  { intros y Hy. unfold ys in Hy. rewrite <- Eys in Hy.
    apply filter_In in Hy as [Hseq Hon].
    apply in_seq in Hseq. unfold ec_on_curve_b in Hon. apply Z.eqb_eq in Hon.
    split; [lia | exact Hon]. }
  destruct (Hspec y1 ltac:(left; reflexivity)) as [Hy1_rng Hy1_mod].
  apply (NoDup_two_vals_length_le_2 y1 (p - y1)%nat ys Hnd).
  intros y2 Hy2_in.
  destruct (Hspec y2 Hy2_in) as [Hy2_rng Hy2_mod].
  assert (Hdiv : Z.divide (Z.of_nat p)
      ((Z.of_nat y2 - Z.of_nat y1) * (Z.of_nat y2 + Z.of_nat y1))%Z).
  { replace ((Z.of_nat y2 - Z.of_nat y1) * (Z.of_nat y2 + Z.of_nat y1))%Z
      with (Z.of_nat y2 * Z.of_nat y2 - Z.of_nat y1 * Z.of_nat y1)%Z by ring.
    apply Z.mod_divide; [lia |].
    rewrite Zminus_mod, Hy2_mod, Hy1_mod, Z.sub_diag, Z.mod_0_l by lia.
    reflexivity. }
  destruct (proj1 (Z.divide_prime_mul _ _ _ Hp) Hdiv) as [[k Hk] | [k Hk]].
  - left.
    assert (Hk0 : k = 0%Z) by nia.
    lia.
  - assert (Hk01 : (k = 0 \/ k = 1)%Z) by nia.
    destruct Hk01 as [-> | ->]; [left; lia | right; lia].
Qed.

Lemma fold_right_add_bound : forall (f : nat -> nat) (l : list nat) (M : nat),
  (forall x, In x l -> (f x <= M)%nat) ->
  (fold_right (fun x acc => (f x + acc)%nat) 0%nat l <= M * length l)%nat.
Proof.
  intros f l M Hf.
  induction l as [| x xs IH]; cbn [fold_right length]; [lia |].
  assert (Hx : (f x <= M)%nat) by (apply Hf; left; reflexivity).
  assert (Hxs : (fold_right (fun y acc => (f y + acc)%nat) 0%nat xs <= M * length xs)%nat)
    by (apply IH; intros y Hy; apply Hf; right; exact Hy).
  lia.
Qed.

(** 2. Prime-field point-count bound and unconditional Frobenius trace bound. *)
Theorem ec_point_count_and_trace_bound : forall (A B : Z) (p : nat),
  Z.prime (Z.of_nat p) ->
  (1 <= ec_point_count_p A B p <= 2 * p + 1)%nat /\
  (Z.abs (ec_frobenius_trace A B p) <= Z.of_nat p)%Z.
Proof.
  intros A B p Hp.
  assert (Haff : (ec_affine_points_p A B p <= 2 * p)%nat).
  { unfold ec_affine_points_p.
    eapply Nat.le_trans.
    - apply (fold_right_add_bound
               (fun x => ec_row_count A B (Z.of_nat p) (Z.of_nat x) (seq 0 p))
               (seq 0 p) 2%nat).
      intros x _. apply ec_row_count_le_2; exact Hp.
    - rewrite length_seq. lia. }
  assert (Hcnt : (1 <= ec_point_count_p A B p <= 2 * p + 1)%nat)
    by (unfold ec_point_count_p; lia).
  split; [exact Hcnt |].
  unfold ec_frobenius_trace. lia.
Qed.

(** 3. Global Euler log-series partial sums and convergence. *)
Definition ec_global_log_L_partial (A B : Z) (s : R) (P : nat) : R :=
  Rsum_l (map (fun p => - ln (ec_local_L_factor A B p s))
              (P85e_EulerSieve.primes_up_to P)).

Definition hasse_trace_bound (A B : Z) : Prop :=
  forall p, Z.prime (Z.of_nat p) ->
    Rabs (IZR (ec_frobenius_trace A B p)) <= 2 * sqrt (INR p).

Lemma Rabs_neg_ln_bound : forall m x : R,
  0 < m -> m <= 1 -> m <= x ->
  Rabs (- ln x) <= (/ m) * Rabs (x - 1).
Proof.
  intros m x Hm0 Hm1 Hmx.
  assert (Hderiv : forall c, Rmin x 1 <= c <= Rmax x 1 -> derivable_pt_lim ln c (/ c)).
  { intros c [Hc _]. apply derivable_pt_lim_ln.
    apply Rlt_le_trans with m; [exact Hm0 |].
    unfold Rmin in Hc. destruct (Rle_dec x 1); lra. }
  destruct (Rtotal_order x 1) as [Hlt | [-> | Hgt]].
  - assert (Hln_neg : ln x < 0) by (rewrite <- ln_1; apply ln_increasing; lra).
    rewrite Rabs_pos_eq by lra.
    rewrite (Rabs_left (x - 1)) by lra.
    destruct (MVT_cor2 ln (fun t => / t) x 1 Hlt) as [c [Hmv [Hc1 Hc2]]].
    { intros c Hc. apply Hderiv. rewrite Rmin_left, Rmax_right by lra. exact Hc. }
    rewrite ln_1 in Hmv.
    assert (Hic : / c <= / m) by (apply Rinv_le_contravar; [exact Hm0 | lra]).
    assert (H1mx : 0 <= 1 - x) by lra.
    replace (- ln x) with (0 - ln x) by ring.
    rewrite Hmv.
    replace (- (x - 1)) with (1 - x) by ring.
    apply Rmult_le_compat_r; assumption.
  - rewrite ln_1, Ropp_0, Rminus_diag_eq, !Rabs_R0 by reflexivity. lra.
  - assert (Hln_pos : 0 < ln x) by (rewrite <- ln_1; apply ln_increasing; lra).
    rewrite Rabs_Ropp, (Rabs_pos_eq (ln x)) by lra.
    rewrite (Rabs_pos_eq (x - 1)) by lra.
    destruct (MVT_cor2 ln (fun t => / t) 1 x Hgt) as [c [Hmv [Hc1 Hc2]]].
    { intros c Hc. apply Hderiv. rewrite Rmin_right, Rmax_left by lra. exact Hc. }
    rewrite ln_1 in Hmv.
    assert (Hic : / c <= / m) by (apply Rinv_le_contravar; [exact Hm0 | lra]).
    assert (Hxm1 : 0 <= x - 1) by lra.
    replace (ln x) with (ln x - 0) by ring.
    rewrite Hmv.
    apply Rmult_le_compat_r; assumption.
Qed.

Lemma prime_INR_log_bounds : forall p : nat,
  Z.prime (Z.of_nat p) ->
  (2 <= p)%nat /\ 2 <= INR p /\ 0 < INR p /\ 0 < ln 2 /\ ln 2 <= ln (INR p).
Proof.
  intros p Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2Z.
  assert (Hp2N : (2 <= p)%nat) by lia.
  assert (Hp2R : 2 <= INR p)
    by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact Hp2N).
  assert (Hp_pos : 0 < INR p) by lra.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hln_le : ln 2 <= ln (INR p)).
  { destruct Hp2R as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
  repeat split; assumption.
Qed.

Lemma exp_prime_neg_pow_mono_2 : forall (p : nat) (c : R),
  (2 <= p)%nat -> c <= 0 ->
  exp (c * ln (INR p)) <= exp (c * ln 2).
Proof.
  intros p c Hp Hc.
  assert (Hp2R : 2 <= INR p)
    by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact Hp).
  assert (Hln_le : ln 2 <= ln (INR p)).
  { destruct Hp2R as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Hmul : c * ln (INR p) <= c * ln 2) by nra.
  destruct Hmul as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

Lemma ec_global_log_L_partial_eq_Rsum_nat : forall (A B : Z) (s : R) (P : nat),
  ec_global_log_L_partial A B s P =
  Rsum_nat (fun k => if P85e_EulerSieve.is_prime_natb (S k)
                     then - ln (ec_local_L_factor A B (S k) s)
                     else 0) P.
Proof.
  intros A B s P. induction P as [| P' IH]; [reflexivity |].
  unfold ec_global_log_L_partial in *.
  cbn [P85e_EulerSieve.primes_up_to Rsum_nat].
  destruct (P85e_EulerSieve.is_prime_natb (S P')).
  - cbn [map Rsum_l]. rewrite IH. ring.
  - rewrite IH. ring.
Qed.

Lemma ec_global_L_converges_of_prime_dom : forall (A B : Z) (s C sg : R),
  0 <= C -> 1 < sg ->
  (forall p, Z.prime (Z.of_nat p) ->
     0 < ec_local_L_factor A B p s /\
     Rabs (- ln (ec_local_L_factor A B p s)) <= C * radial_decay sg (p - 1)) ->
  (forall P, (2 <= P)%nat -> forall p, In p (P85e_EulerSieve.primes_up_to P) ->
     0 < ec_local_L_factor A B p s) /\
  exists L_glob : R,
    Un_cv (ec_global_log_L_partial A B s) L_glob /\
    Un_cv (ram_exp_mobius L_glob) (exp L_glob).
Proof.
  intros A B s C sg HC Hsg Hprime.
  split.
  - intros P _ p Hin.
    apply P85e_EulerSieve.In_primes_up_to in Hin as [Hp _].
    apply P85e_EulerSieve.is_prime_natb_iff_Zprime in Hp.
    exact (proj1 (Hprime p Hp)).
  - set (f := fun k => if P85e_EulerSieve.is_prime_natb (S k)
                       then - ln (ec_local_L_factor A B (S k) s)
                       else 0).
    assert (Hdom : forall k, Rabs (f k) <= C * radial_decay sg k).
    { intros k. unfold f.
      destruct (P85e_EulerSieve.is_prime_natb (S k)) eqn:Hp.
      - apply P85e_EulerSieve.is_prime_natb_iff_Zprime in Hp.
        pose proof (proj2 (Hprime (S k) Hp)) as Hk.
        replace (S k - 1)%nat with k in Hk by lia.
        exact Hk.
      - rewrite Rabs_R0.
        pose proof (radial_decay_nonneg sg k). nra. }
    destruct (Rsum_nat_converges_of_pseries_dom f C sg HC Hsg Hdom) as [L_glob HL].
    exists L_glob. split.
    + intros eps Heps.
      destruct (HL eps Heps) as [N HN].
      exists N. intros P HP.
      rewrite ec_global_log_L_partial_eq_Rsum_nat.
      exact (HN P HP).
    + apply ram_exp_mobius_cv_exp.
Qed.

Lemma ec_local_L_factor_unconditional_bound : forall (A B : Z) (p : nat) (s : R),
  Z.prime (Z.of_nat p) ->
  2 < s ->
  exp ((1 - s) * ln (INR p)) < 1 / 2 /\
  exp ((1 - 2 * s) * ln (INR p)) < 1 / 8 /\
  3 / 8 <= ec_local_L_factor A B p s /\
  0 < ec_local_L_factor A B p s /\
  Rabs (- ln (ec_local_L_factor A B p s)) <= (8 / 3) * 2 * radial_decay (s - 1) (p - 1).
Proof.
  intros A B p s Hp Hs.
  destruct (prime_INR_log_bounds p Hp) as [Hp2N [Hp2R [Hp_pos [Hln2 Hln_le]]]].
  set (r1 := exp ((1 - s) * ln (INR p))).
  set (r2 := exp ((1 - 2 * s) * ln (INR p))).
  assert (Hr1_pos : 0 < r1) by (unfold r1; apply exp_pos).
  assert (Hr2_pos : 0 < r2) by (unfold r2; apply exp_pos).
  assert (Hhalf : exp (- ln 2) = 1 / 2)
    by (rewrite exp_Ropp, exp_ln by lra; lra).
  assert (Heighth : exp (- 3 * ln 2) = 1 / 8).
  { replace (- 3 * ln 2) with (- ln 2 + (- ln 2 + - ln 2)) by ring.
    rewrite !exp_plus, Hhalf. lra. }
  assert (Hr1_lt : r1 < 1 / 2).
  { apply Rle_lt_trans with (exp ((1 - s) * ln 2));
      [apply exp_prime_neg_pow_mono_2; [exact Hp2N | lra] |].
    rewrite <- Hhalf. apply exp_increasing. nra. }
  assert (Hr2_lt : r2 < 1 / 8).
  { apply Rle_lt_trans with (exp ((1 - 2 * s) * ln 2));
      [apply exp_prime_neg_pow_mono_2; [exact Hp2N | lra] |].
    rewrite <- Heighth. apply exp_increasing. nra. }
  assert (Hr2_le_r1 : r2 <= r1).
  { unfold r1, r2.
    assert (Hexp_le : (1 - 2 * s) * ln (INR p) <= (1 - s) * ln (INR p)) by nra.
    destruct Hexp_le as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Hr1_rad : r1 = radial_decay (s - 1) (p - 1)).
  { unfold r1, radial_decay. replace (S (p - 1)) with p by lia.
    f_equal. ring. }
  assert (Hp_r1 : INR p * exp (- s * ln (INR p)) = r1).
  { unfold r1. rewrite <- (exp_ln (INR p)) at 1 by exact Hp_pos.
    rewrite <- exp_plus. f_equal. ring. }
  destruct (ec_point_count_and_trace_bound A B p Hp) as [_ Htr].
  assert (Hap_le : Rabs (IZR (ec_frobenius_trace A B p)) <= INR p).
  { rewrite <- abs_IZR, INR_IZR_INZ. apply IZR_le; exact Htr. }
  assert (Hap_term : Rabs (IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p))) <= r1).
  { rewrite Rabs_mult, (Rabs_pos_eq (exp _)) by (left; apply exp_pos).
    rewrite <- Hp_r1. apply Rmult_le_compat_r; [left; apply exp_pos | exact Hap_le]. }
  assert (Hap_signed : IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p)) <= r1)
    by (eapply Rle_trans; [apply Rle_abs | exact Hap_term]).
  assert (HL_ge : 3 / 8 <= ec_local_L_factor A B p s).
  { unfold ec_local_L_factor. fold r2. lra. }
  assert (HL_pos : 0 < ec_local_L_factor A B p s) by lra.
  assert (Hdiff_le : Rabs (ec_local_L_factor A B p s - 1) <= 2 * radial_decay (s - 1) (p - 1)).
  { unfold ec_local_L_factor. fold r2.
    replace (1 - IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p)) + r2 - 1)
      with (- (IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p))) + r2) by ring.
    apply Rle_trans with
      (Rabs (- (IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p)))) + Rabs r2);
      [apply Rabs_triang |].
    rewrite Rabs_Ropp, (Rabs_pos_eq r2) by lra.
    rewrite <- Hr1_rad. lra. }
  assert (Hln_bd : Rabs (- ln (ec_local_L_factor A B p s)) <= (8 / 3) * 2 * radial_decay (s - 1) (p - 1)).
  { apply Rle_trans with (/ (3 / 8) * Rabs (ec_local_L_factor A B p s - 1));
      [apply Rabs_neg_ln_bound; lra |].
    replace (/ (3 / 8)) with (8 / 3) by lra. lra. }
  repeat split; assumption.
Qed.

Theorem ec_global_L_unconditional_converges_gt_2 :
  forall (A B : Z) (s : R),
  2 < s ->
  (forall P, (2 <= P)%nat -> forall p, In p (P85e_EulerSieve.primes_up_to P) ->
     0 < ec_local_L_factor A B p s) /\
  exists L_glob : R,
    Un_cv (ec_global_log_L_partial A B s) L_glob /\
    Un_cv (ram_exp_mobius L_glob) (exp L_glob).
Proof.
  intros A B s Hs.
  apply (ec_global_L_converges_of_prime_dom A B s ((8 / 3) * 2) (s - 1)); [lra | lra |].
  intros p Hp.
  destruct (ec_local_L_factor_unconditional_bound A B p s Hp Hs) as [_ [_ [_ [Hpos Hbd]]]].
  split; assumption.
Qed.

Lemma ec_local_L_factor_hasse_bound : forall (A B : Z) (p : nat) (s : R),
  hasse_trace_bound A B ->
  Z.prime (Z.of_nat p) ->
  3 / 2 < s ->
  2 * sqrt (INR p) * exp (- s * ln (INR p)) = 2 * exp ((1 / 2 - s) * ln (INR p)) /\
  (1 - exp ((1 / 2 - s) * ln (INR p))) ^ 2 <= ec_local_L_factor A B p s /\
  1 / 4 <= ec_local_L_factor A B p s /\
  0 < ec_local_L_factor A B p s /\
  Rabs (- ln (ec_local_L_factor A B p s)) <= 12 * radial_decay (s - 1 / 2) (p - 1).
Proof.
  intros A B p s Hhasse Hp Hs.
  destruct (prime_INR_log_bounds p Hp) as [Hp2N [Hp2R [Hp_pos [Hln2 Hln_le]]]].
  set (r := exp ((1 / 2 - s) * ln (INR p))).
  assert (Hr_pos : 0 < r) by (unfold r; apply exp_pos).
  assert (Hsqrt : sqrt (INR p) = exp ((1 / 2) * ln (INR p))).
  { assert (Hs1 : sqrt (INR p) * sqrt (INR p) = INR p) by (apply sqrt_sqrt; lra).
    assert (Hs2 : 0 <= sqrt (INR p)) by apply sqrt_pos.
    assert (He1 : exp ((1 / 2) * ln (INR p)) * exp ((1 / 2) * ln (INR p)) = INR p).
    { rewrite <- exp_plus.
      replace ((1 / 2) * ln (INR p) + (1 / 2) * ln (INR p)) with (ln (INR p)) by field.
      apply exp_ln; exact Hp_pos. }
    assert (He2 : 0 < exp ((1 / 2) * ln (INR p))) by apply exp_pos.
    nra. }
  assert (Hscale : 2 * sqrt (INR p) * exp (- s * ln (INR p)) = 2 * r).
  { rewrite Hsqrt. unfold r.
    replace (2 * exp ((1 / 2) * ln (INR p)) * exp (- s * ln (INR p)))
      with (2 * (exp ((1 / 2) * ln (INR p)) * exp (- s * ln (INR p)))) by ring.
    rewrite <- exp_plus. f_equal. f_equal. field. }
  assert (Hr_sq : exp ((1 - 2 * s) * ln (INR p)) = r * r).
  { unfold r. rewrite <- exp_plus. f_equal. field. }
  assert (Hhalf : exp (- ln 2) = 1 / 2)
    by (rewrite exp_Ropp, exp_ln by lra; lra).
  assert (Hr_lt : r < 1 / 2).
  { apply Rle_lt_trans with (exp ((1 / 2 - s) * ln 2));
      [apply exp_prime_neg_pow_mono_2; [exact Hp2N | lra] |].
    rewrite <- Hhalf. apply exp_increasing. nra. }
  assert (Hr_rad : r = radial_decay (s - 1 / 2) (p - 1)).
  { unfold r, radial_decay. replace (S (p - 1)) with p by lia.
    f_equal. field. }
  pose proof (Hhasse p Hp) as Hap_le.
  assert (Hap_term : Rabs (IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p))) <= 2 * r).
  { rewrite Rabs_mult, (Rabs_pos_eq (exp _)) by (left; apply exp_pos).
    rewrite <- Hscale. apply Rmult_le_compat_r; [left; apply exp_pos | exact Hap_le]. }
  assert (Hap_signed : IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p)) <= 2 * r)
    by (eapply Rle_trans; [apply Rle_abs | exact Hap_term]).
  assert (HL_sq : (1 - r) ^ 2 <= ec_local_L_factor A B p s).
  { unfold ec_local_L_factor. rewrite Hr_sq.
    replace ((1 - r) ^ 2) with (1 - 2 * r + r * r) by ring.
    lra. }
  assert (HL_ge : 1 / 4 <= ec_local_L_factor A B p s) by nra.
  assert (HL_pos : 0 < ec_local_L_factor A B p s) by lra.
  assert (Hdiff_le : Rabs (ec_local_L_factor A B p s - 1) <= 3 * radial_decay (s - 1 / 2) (p - 1)).
  { unfold ec_local_L_factor. rewrite Hr_sq.
    replace (1 - IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p)) + r * r - 1)
      with (- (IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p))) + r * r) by ring.
    apply Rle_trans with
      (Rabs (- (IZR (ec_frobenius_trace A B p) * exp (- s * ln (INR p)))) + Rabs (r * r));
      [apply Rabs_triang |].
    rewrite Rabs_Ropp, (Rabs_pos_eq (r * r)) by nra.
    rewrite <- Hr_rad. nra. }
  assert (Hln_bd : Rabs (- ln (ec_local_L_factor A B p s)) <= 12 * radial_decay (s - 1 / 2) (p - 1)).
  { apply Rle_trans with (/ (1 / 4) * Rabs (ec_local_L_factor A B p s - 1));
      [apply Rabs_neg_ln_bound; lra |].
    replace (/ (1 / 4)) with 4 by lra. lra. }
  repeat split; assumption.
Qed.

Theorem ec_global_L_hasse_converges_gt_3_2 :
  forall (A B : Z) (s : R),
  hasse_trace_bound A B ->
  3 / 2 < s ->
  (forall P, (2 <= P)%nat -> forall p, In p (P85e_EulerSieve.primes_up_to P) ->
     0 < ec_local_L_factor A B p s) /\
  exists L_glob : R,
    Un_cv (ec_global_log_L_partial A B s) L_glob /\
    Un_cv (ram_exp_mobius L_glob) (exp L_glob).
Proof.
  intros A B s Hhasse Hs.
  apply (ec_global_L_converges_of_prime_dom A B s 12 (s - 1 / 2)); [lra | lra |].
  intros p Hp.
  destruct (ec_local_L_factor_hasse_bound A B p s Hhasse Hp Hs) as [_ [_ [_ [Hpos Hbd]]]].
  split; assumption.
Qed.
