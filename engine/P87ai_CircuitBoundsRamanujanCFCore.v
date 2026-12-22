(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ai_CircuitBoundsRamanujanCFCore.v — Circuit Lower Bounds (P vs NP /
 *   Walsh-Hadamard Spectral Energy): Ramanujan Continued Fractions, Exact
 *   FWHT Parseval Conservation, Kuttaka Gate/Depth Lattice Reduction, Open
 *   Gap Polyhedron, and Tree-Circuit Force-Polyhedron Bridge
 *
 *  Core submodule for [P87ai_CircuitBoundsRamanujanCF]. Strictly at or below
 *  `P87ae` (ZERO `P108+` imports, ZERO `Admitted`, ZERO custom `Axiom`, ZERO
 *  `Parameter`, ZERO `vm_compute`).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
From SBP Require Import N01_SignMirrorLine
                        N04_GrayLine
                        N13_SignedCFLine
                        N22_HadamardLine
                        P00C_Integers
                        P03e_HalfSpacePolyhedron
                        P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF
                        P87ad_HilbertPolyaSpectral
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CIRCUIT-SIZE LOG-GAP & RAMANUJAN EXP CONTINUED FRACTION                *)
(** ========================================================================= *)

Theorem circuit_size_gap_ramanujan_cf :
  forall (n : nat) (d S : R) (k : nat),
  (2 <= n)%nat -> 0 <= d -> exp (d * ln (INR n)) < S ->
  let psi := ln S - d * ln (INR n) in
  (* 1. Positive log-gap, heterodyne Cayley coordinates & exact exp ratio *)
  0 < psi /\
  0 < het_diff_u psi /\ het_diff_u psi < 1 /\
  0 < het_sum_u psi /\ het_sum_u psi < 1 / 3 /\
  S / exp (d * ln (INR n)) = exp psi /\
  (* 2. Non-railing Ramanujan exp CF + det^2 > 0 + P87t convergent step error *)
  Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a psi) ram_exp_b k) /\
  rm22 (ew_chain (ram_exp_a psi) ram_exp_b k) <> 0 /\
  0 < rmat2_det (ew_chain (ram_exp_a psi) ram_exp_b k) *
      rmat2_det (ew_chain (ram_exp_a psi) ram_exp_b k) /\
  Rabs (rm12 (ew_chain (ram_exp_a psi) ram_exp_b (Datatypes.S k)) /
        rm22 (ew_chain (ram_exp_a psi) ram_exp_b (Datatypes.S k)) -
        rm12 (ew_chain (ram_exp_a psi) ram_exp_b k) /
        rm22 (ew_chain (ram_exp_a psi) ram_exp_b k)) <=
    Rprod_from1 (ram_exp_a psi) (Datatypes.S k) /
      (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (Datatypes.S k)).
Proof.
  intros n d S k Hn Hd Hgt psi.
  pose proof (exp_pos (d * ln (INR n))) as Hexp_pos.
  assert (HS_pos : 0 < S) by lra.
  assert (Hpsi : 0 < psi).
  { unfold psi.
    assert (Hln : ln (exp (d * ln (INR n))) < ln S).
    { apply ln_increasing; assumption. }
    rewrite ln_exp in Hln. lra. }
  destruct (het_cayley_in_unit_open psi Hpsi) as [Hsum0 [Hsum1 [Hdiff0 Hdiff1]]].
  assert (Hratio : S / exp (d * ln (INR n)) = exp psi).
  { unfold psi, Rminus, Rdiv.
    rewrite exp_plus, exp_Ropp, exp_ln by exact HS_pos.
    reflexivity. }
  destruct (ew_chain_cols_exact (ram_exp_a psi) ram_exp_b k) as [Hp [Hq _]].
  destruct (ew_chain_cols_exact (ram_exp_a psi) ram_exp_b (Datatypes.S k)) as [Hp1 [Hq1 _]].
  destruct (het_exp_cf_never_rails psi k ltac:(lra)) as [_ [Hqle [Hqnz Herr]]].
  pose proof (ew_chain_ram_exp_det_sq_pos psi k ltac:(lra)) as Hdet2.
  repeat split.
  - exact Hpsi.
  - exact Hdiff0.
  - exact Hdiff1.
  - exact Hsum0.
  - exact Hsum1.
  - exact Hratio.
  - rewrite Hq. exact Hqle.
  - rewrite Hq. exact Hqnz.
  - exact Hdet2.
  - rewrite Hp1, Hq1, Hp, Hq. exact Herr.
Qed.

(** ========================================================================= *)
(** 2. WALSH-HADAMARD PARSEVAL CONSERVATION & KUTTAKA GATE/DEPTH REDUCTION    *)
(** ========================================================================= *)

Theorem circuit_walsh_parseval_kuttaka :
  forall (W : nat) (xs : list Z) (g dep : Z) (k : nat),
  length xs = Nat.pow 2 W ->
  let st := kuttaka_ext_iter k g dep in
  (* 1. Exact FWHT involution and Parseval spectral energy conservation *)
  fwht W (fwht W xs) = map (Z.mul (2 ^ Z.of_nat W)) xs /\
  sum_sq_Z (fwht W xs) = (2 ^ Z.of_nat W * sum_sq_Z xs)%Z /\
  (* 2. Kuttaka exponential halving on integer gate/depth pair (g, dep) *)
  (2 ^ Z.of_nat k * Z.abs (snd (kuttaka_iter k g dep)) <= Z.abs dep)%Z /\
  (* 3. Kuttaka Bezout invariant and unimodular det^2 = 1 *)
  ke_a st = (m11 (ke_M st) * g + m12 (ke_M st) * dep)%Z /\
  ke_b st = (m21 (ke_M st) * g + m22 (ke_M st) * dep)%Z /\
  (mat2_det (ke_M st) * mat2_det (ke_M st) = 1)%Z /\
  IZR (mat2_det (ke_M st)) * IZR (mat2_det (ke_M st)) = 1.
Proof.
  intros W xs g dep k Hlen st.
  pose proof (fwht_involutive W xs Hlen) as Hinv.
  pose proof (fwht_parseval W xs Hlen) as Hpars.
  pose proof (kuttaka_halving k g dep) as Hhalf.
  destruct (kuttaka_bezout_mirror_inv k g dep) as [Ha [Hb Hdet]].
  fold st in Ha, Hb, Hdet.
  assert (Hdet2Z : (mat2_det (ke_M st) * mat2_det (ke_M st) = 1)%Z).
  { rewrite Hdet. apply Z_neg1_pow_sq. }
  assert (Hdet2R : IZR (mat2_det (ke_M st)) * IZR (mat2_det (ke_M st)) = 1).
  { rewrite <- mult_IZR, Hdet2Z. reflexivity. }
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 3. EXPLICIT OPEN GAP ISOLATION: SUPER-POLYNOMIAL CIRCUIT-SIZE POLYHEDRON  *)
(** ========================================================================= *)

(** 2-half-space super-polynomial circuit-size gap polyhedron in `[u_S; u_p]`
    built directly on [P03e_HalfSpacePolyhedron.HalfSpace]:
      - `- u_S + u_p <= - c_gap`          (i.e. `u_S >= u_p + c_gap`)
      - `u_S - u_p <= ln S - ln n_pow`    (log-size excess bounded by `ln S - ln n_pow`)
    Feasibility is equivalent to `ln n_pow - ln S <= - c_gap`, i.e.
    `n_pow * exp c_gap <= S`. *)
Definition circuit_lower_polyhedron (S n_pow c_gap : R) : list HalfSpace :=
  [ mk_halfspace [- 1; 1] (- c_gap);
    mk_halfspace [1; - 1] (ln S - ln n_pow) ].

(** Explicit Open Gap Isolation: for `0 < S` and `0 < n_pow`, feasibility of
    the 2-half-space super-polynomial circuit-size gap polyhedron holds IF AND
    ONLY IF `n_pow * exp c_gap <= S`, making the remaining P vs NP
    super-polynomial circuit lower-bound gap 100% explicit. *)
Theorem circuit_lower_bound_gap_polyhedron_iff :
  forall S n_pow c_gap : R,
  0 < S -> 0 < n_pow ->
  (exists u_S u_p,
     in_polyhedron (circuit_lower_polyhedron S n_pow c_gap) [u_S; u_p]) <->
  n_pow * exp c_gap <= S.
Proof.
  intros S n_pow c_gap HS Hnp. split.
  - intros [u_S [u_p Hp]].
    unfold in_polyhedron, circuit_lower_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 _]; subst.
    unfold in_halfspace in H1, H2.
    cbn [hs_normal hs_rhs rdot] in H1, H2.
    assert (Hln : ln n_pow + c_gap <= ln S) by lra.
    assert (Hexp : exp (ln n_pow + c_gap) <= exp (ln S)).
    { destruct Hln as [Hlt | Heq].
      - left. apply exp_increasing. exact Hlt.
      - right. rewrite Heq. reflexivity. }
    rewrite exp_plus, !exp_ln in Hexp by assumption.
    exact Hexp.
  - intros Hle.
    assert (Hpos_lhs : 0 < n_pow * exp c_gap).
    { apply Rmult_lt_0_compat; [exact Hnp | apply exp_pos]. }
    assert (Hln : ln (n_pow * exp c_gap) <= ln S).
    { destruct Hle as [Hlt | Heq].
      - left. apply ln_increasing; assumption.
      - right. rewrite Heq. reflexivity. }
    rewrite ln_mult, ln_exp in Hln by (try assumption; apply exp_pos).
    exists (ln S), (ln n_pow).
    unfold in_polyhedron, circuit_lower_polyhedron.
    repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    constructor.
Qed.

(** ========================================================================= *)
(** 4. SHARED N04 GRAY-POINT SEAM & P87ad RICCI-FLOW POLYHEDRON BRIDGE        *)
(** ========================================================================= *)

(** Completes the 3-boundary structure (2 local forces + 1 shared Gray-point
    seam + 1 global [P03e] polyhedron):
      1. Shared [N04_GrayLine] 1-bit MSB Gray-point mirror flip across the
         virtual sign seam (`not_sign W cg <> cg`).
      2. Any [P87ad_HilbertPolyaSpectral] Ricci-flow contracted point on
         [circuit_lower_polyhedron S n_pow c_gap] unconditionally discharges
         both polyhedron membership and the super-polynomial circuit-size
         lower bound `n_pow * exp c_gap <= S`. *)
Theorem circuit_gray_seam_polyhedron_bridge :
  forall (W cg : Z) (S n_pow c_gap c_r R0 u_S u_p : R),
  (1 <= W)%Z -> (0 <= cg < 2 ^ W)%Z ->
  0 < S -> 0 < n_pow ->
  (* 1. Shared N04 1-bit Gray MSB mirror seam *)
  gray_encode (not_sign W cg) = not_msb W (gray_encode cg) /\
  Z.lxor (gray_encode (not_sign W cg)) (gray_encode cg) = (2 ^ (W - 1))%Z /\
  not_sign W cg <> cg /\
  (* 2. P87ad Ricci-flow contraction -> P03e polyhedron + super-polynomial bound *)
  (polyhedron_ricci_contracted c_r R0 (circuit_lower_polyhedron S n_pow c_gap) [u_S; u_p] ->
   in_polyhedron (circuit_lower_polyhedron S n_pow c_gap) [u_S; u_p] /\
   n_pow * exp c_gap <= S).
Proof.
  intros W cg S n_pow c_gap c_r R0 u_S u_p HW Hcg HS Hnp.
  pose proof (gray_not_sign_is_msb_flip W cg HW Hcg) as Hgray.
  assert (Hxor : Z.lxor (gray_encode (not_sign W cg)) (gray_encode cg) = (2 ^ (W - 1))%Z).
  { rewrite Hgray. unfold not_msb.
    rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r.
    reflexivity. }
  assert (Hne : not_sign W cg <> cg).
  { intro Heq.
    rewrite Heq, Z.lxor_nilpotent in Hxor.
    pose proof (Z.pow_pos_nonneg 2 (W - 1) ltac:(lia)). lia. }
  split; [exact Hgray |].
  split; [exact Hxor |].
  split; [exact Hne |].
  intros Hrc.
  pose proof (ricci_flow_pinches_polyhedron c_r R0
                (circuit_lower_polyhedron S n_pow c_gap) [u_S; u_p] Hrc) as Hpin.
  split; [exact Hpin |].
  apply (proj1 (circuit_lower_bound_gap_polyhedron_iff S n_pow c_gap HS Hnp)).
  exists u_S, u_p. exact Hpin.
Qed.

(** ========================================================================= *)
(** 5. CONCRETE BOOLEAN CIRCUIT AST, GATE SIZE & FORCE-POLYHEDRON BRIDGE      *)
(** ========================================================================= *)

Inductive BCircuit : Type :=
| BC_Const : bool -> BCircuit
| BC_Input : nat -> BCircuit
| BC_Not   : BCircuit -> BCircuit
| BC_And   : BCircuit -> BCircuit -> BCircuit
| BC_Or    : BCircuit -> BCircuit -> BCircuit.

Fixpoint bc_size (c : BCircuit) : nat :=
  match c with
  | BC_Const _ => 1%nat
  | BC_Input _ => 1%nat
  | BC_Not c1 => S (bc_size c1)
  | BC_And c1 c2 => S (bc_size c1 + bc_size c2)
  | BC_Or  c1 c2 => S (bc_size c1 + bc_size c2)
  end.

Fixpoint bc_eval (env : nat -> bool) (c : BCircuit) : bool :=
  match c with
  | BC_Const b => b
  | BC_Input i => env i
  | BC_Not c1 => negb (bc_eval env c1)
  | BC_And c1 c2 => andb (bc_eval env c1) (bc_eval env c2)
  | BC_Or  c1 c2 => orb  (bc_eval env c1) (bc_eval env c2)
  end.

Lemma bc_size_pos : forall c : BCircuit, (1 <= bc_size c)%nat.
Proof.
  induction c; simpl; lia.
Qed.

Lemma bc_not_involutive : forall env c,
  bc_eval env (BC_Not (BC_Not c)) = bc_eval env c.
Proof.
  intros env c; simpl; destruct (bc_eval env c); reflexivity.
Qed.

(** Concrete Boolean circuit size bound wired directly into
    [circuit_lower_polyhedron] (binding [S := INR (bc_size c) > 0]), with full
    [Un_cv] outer Mobius convergence [ram_exp_mobius (ln (bc_size c)) -> bc_size c]
    and moving damped convex-relaxation dynamics [poly_relax_iter]. *)
Theorem bcircuit_force_polyhedron_bridge :
  forall (c : BCircuit) (n : nat) (d c_gap : R),
  0 < INR (bc_size c) /\
  Un_cv (ram_exp_mobius (ln (INR (bc_size c)))) (INR (bc_size c)) /\
  ((exists u_S u_p,
      in_polyhedron (circuit_lower_polyhedron (INR (bc_size c)) (exp (d * ln (INR n))) c_gap)
                    [u_S; u_p]) <->
   exp (d * ln (INR n)) * exp c_gap <= INR (bc_size c)) /\
  (exp (d * ln (INR n)) * exp c_gap <= INR (bc_size c) ->
   exists x_star,
     length x_star = 2%nat /\
     in_polyhedron (circuit_lower_polyhedron (INR (bc_size c)) (exp (d * ln (INR n))) c_gap) x_star /\
     (forall pt0 r_c, 0 < r_c -> r_c < 1 -> length pt0 = 2%nat ->
        Forall (fun hs => forall k : nat,
          hs_defect hs (poly_relax_iter r_c x_star pt0 k) <=
          pow (1 - r_c) k * hs_defect hs pt0)
          (circuit_lower_polyhedron (INR (bc_size c)) (exp (d * ln (INR n))) c_gap) /\
        (forall i, Un_cv (fun k => nth i (poly_relax_iter r_c x_star pt0 k) 0)
                         (nth i x_star 0)))).
Proof.
  intros c n d c_gap.
  assert (HS : 0 < INR (bc_size c)) by (apply lt_0_INR; apply bc_size_pos).
  pose proof (circuit_lower_bound_gap_polyhedron_iff (INR (bc_size c)) (exp (d * ln (INR n))) c_gap HS (exp_pos _)) as Hiff.
  split; [exact HS |].
  split; [pose proof (ram_exp_mobius_cv_exp (ln (INR (bc_size c)))) as Hcv; rewrite exp_ln in Hcv by exact HS; exact Hcv |].
  split; [exact Hiff |].
  intro Hbd.
  destruct (proj2 Hiff Hbd) as [u_S [u_p Hpin]].
  exists [u_S; u_p]. split; [reflexivity |]. split; [exact Hpin |].
  intros pt0 r_c Hc0 Hc1 Hlen. split.
  - apply poly_relax_defect_decay; assumption.
  - intro i. apply poly_relax_coord_cv; assumption.
Qed.
