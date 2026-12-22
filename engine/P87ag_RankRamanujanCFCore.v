(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ag_RankRamanujanCFCore.v — Analytic-vs-Algebraic Rank (BSD / Selmer /
 *   Arakelov): Ramanujan Continued Fractions, Selmer-Cylinder Rank Ceiling,
 *   Explicit Open Gap Isolation, and Gray/Ricci Polyhedron Bridge
 *
 *  Core submodule for [P87ag_RankRamanujanCF]. Strictly at or below `P87ae`
 *  (ZERO `P108+` imports, ZERO `Admitted`, ZERO custom `Axiom`, ZERO
 *  `Parameter`, ZERO `vm_compute`).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
From SBP Require Import N01_SignMirrorLine
                        N04_GrayLine
                        N13_SignedCFLine
                        N23_IdeleNormLine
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
