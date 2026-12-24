(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125f_OppositePrimeFreePolyhedron.v — Opposite (Prime-Free) Gray Spiral,
 *   Composite Half-Space Polyhedron, Conservation Subtraction, and Farkas-Dual
 *   Forbidden-Excess Polyhedron.
 *
 *  Engine module integrating the existing SBP carrier ([P02b], [P02c1], [P03e],
 *  [P125d9], [P125d10], [P125d12]):
 *
 *    1. Unconditional Opposite (Prime-Free) Gray Spiral & Composite Polyhedron
 *       - [composites_up_to M]: exact complement of [primes_up_to M] in [2..M].
 *       - [opposite_composite_polyhedron n]: 6 half-space inequalities in 4D
 *         [(a, b, ln a, ln b)] enforcing [a >= 2, b >= 2, ln a + ln b = ln n].
 *       - [opposite_composite_polyhedron_zero_primes]: effective zero-primes
 *         soundness, completeness on [composites_up_to M], and zero primes inside
 *         the polyhedron.
 *       - [even_gt2_gray_lane_prime_free]: all even Gray lanes [n mod 4 in {0,2}]
 *         with [n > 2] are provably prime-free and lie in [composites_up_to M].
 *       - [opposite_gray_spiral_cf_cancel_and_polyhedron]: alternating Gray-spiral
 *         Euler CF cancellation [O(c_m^{-1/2})] and 4D force polyhedron on the
 *         prime-free composite spiral.
 *       - [conservation_subtraction_polyhedron] &
 *         [conservation_farkas_prime_upper_bound]: exact Farkas combination via
 *         [halfspace_nonneg_comb] yielding [P_mass <= T_tot - C_lo].
 *
 *    2. Farkas-Dual Forbidden-Excess Polyhedron & ERH Boundary
 *       - [opposite_excess_sep_polyhedron]: 3 half-spaces in 2D [(rem_scaled, Y_U)]
 *         proved empty via two explicit applications of [halfspace_nonneg_comb]
 *         when [0 <= alpha] and [L_hi < L_lo].
 *       - [opposite_excess_point_polyhedron]: 3 half-spaces in 2D [(r, d)] encoding
 *         [B - diag + delta <= m * |rem|], constructively dual to
 *         [grh_force_polyhedron_2sided].
 *       - [OppositeExcessPolyhedronEmpty] & [opposite_excess_empty_iff_clash_and_erh]:
 *         exact [<->] duality with [PrimeStackShtukaGrayClash] and [pp_wedge_hyp],
 *         unconditional emptiness at [beta = 1], conditional Farkas-separation
 *         closure to [PrimeStackErhConsequences], and honest anti-cheat converse
 *         [~ riemann_hypothesis -> ~ OppositeExcessPolyhedronEmpty ... (1/2)].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import N13b_RamanujanCFLine
                        N15_VonMangoldtLine
                        N15_VonMangoldtLineCore
                        N26_ComplexPrimitiveLine
                        P02b_PrimePositionCylinder
                        P02c1_PrimeGrayLine
                        P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder
                        P03e_HalfSpacePolyhedron
                        P85f1_ComplexSeriesCore
                        P85n1_PrimeAbelCancel
                        P87k_DirichletCylinderL
                        P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P125d6_PeterssonSqrtWedge
                        P125d9_GraySpiralPrimeCF
                        P125d10_PrimeStackErh
                        P125d12_PrimeStackShtukaGrayClash.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. OPPOSITE (PRIME-FREE) GRAY SPIRAL & COMPOSITE POLYHEDRON               *)
(** ========================================================================= *)

Lemma has_divisor_from_true_spec :
  forall fuel d n,
    (2 <= d)%nat ->
    has_divisor_from d fuel n = true ->
    exists k : nat, (d <= k)%nat /\ (k * k <= n)%nat /\ (n mod k = 0)%nat.
Proof.
  induction fuel as [| f IH]; intros d n Hd Htrue.
  - cbn [has_divisor_from] in Htrue; discriminate.
  - cbn [has_divisor_from] in Htrue.
    destruct (Nat.ltb_spec n (d * d)) as [Hlt | Hge]; [discriminate |].
    destruct (Nat.eqb_spec (n mod d) 0) as [Heq | Hne].
    + exists d; repeat split; lia.
    + destruct (IH (S d) n ltac:(lia) Htrue) as [k [Hdk [Hkk Hmod]]].
      exists k; repeat split; lia.
Qed.

Lemma is_prime_b_false_composite :
  forall n,
    (2 <= n)%nat ->
    is_prime_b n = false ->
    exists a b : nat, (2 <= a)%nat /\ (2 <= b)%nat /\ n = (a * b)%nat.
Proof.
  intros n Hn2 Hfalse.
  unfold is_prime_b in Hfalse.
  destruct (Nat.ltb_spec n 2) as [Hlt | _]; [lia |].
  apply negb_false_iff in Hfalse.
  destruct (has_divisor_from_true_spec n 2 n ltac:(lia) Hfalse)
    as [k [Hk2 [Hkk Hmod]]].
  exists k, (n / k)%nat.
  assert (Hdm : n = (k * (n / k) + n mod k)%nat) by (apply Nat.div_mod; lia).
  rewrite Hmod, Nat.add_0_r in Hdm.
  split; [exact Hk2 |].
  split; [nia | exact Hdm].
Qed.

Lemma composite_not_Zprime :
  forall a b n : nat,
    (2 <= a)%nat ->
    (2 <= b)%nat ->
    n = (a * b)%nat ->
    ~ Z.prime (Z.of_nat n).
Proof.
  intros a b n Ha Hb Hn Hp.
  pose proof (proj1 (prime_alt (Z.of_nat n)) Hp) as Hp'.
  destruct Hp' as [_ Hrel].
  pose proof (Hrel (Z.of_nat a) ltac:(nia)) as Hgcd.
  assert (Hdiv_n : (Z.of_nat a | Z.of_nat n)%Z) by (exists (Z.of_nat b); nia).
  assert (Hdiv_a : (Z.of_nat a | Z.of_nat a)%Z) by (exists 1%Z; ring).
  assert (Hdiv_1 : (Z.of_nat a | 1)%Z)
    by (destruct Hgcd as [_ _ Hgl]; exact (Hgl (Z.of_nat a) Hdiv_a Hdiv_n)).
  pose proof (Z.divide_pos_le (Z.of_nat a) 1%Z ltac:(lia) Hdiv_1) as Hle; lia.
Qed.

(** Exact complement of [primes_up_to M] on the integer line [2..M]. *)
Definition composites_up_to (M : nat) : list nat :=
  filter (fun n => negb (is_prime_b n)) (seq 2 (M - 1)).

Lemma composites_up_to_zero_primes :
  forall M n,
    In n (composites_up_to M) ->
    (4 <= n)%nat /\
    (n <= M)%nat /\
    ~ Z.prime (Z.of_nat n) /\
    exists a b : nat, (2 <= a)%nat /\ (2 <= b)%nat /\ n = (a * b)%nat.
Proof.
  intros M n Hin.
  unfold composites_up_to in Hin.
  apply filter_In in Hin as [Hseq Hnb].
  apply in_seq in Hseq.
  apply negb_true_iff in Hnb.
  destruct (is_prime_b_false_composite n ltac:(lia) Hnb) as [a [b [Ha [Hb Heq]]]].
  split; [nia |].
  split; [lia |].
  split; [exact (composite_not_Zprime a b n Ha Hb Heq) |].
  exists a, b; exact (conj Ha (conj Hb Heq)).
Qed.

Lemma list_strict_inc_cons_lb :
  forall x y ys,
    list_strict_inc (x :: ys) = true ->
    In y ys ->
    (x < y)%nat.
Proof.
  intros x y ys; revert x.
  induction ys as [| z zs IH]; intros x Hinc Hin; [contradiction |].
  cbn [list_strict_inc] in Hinc.
  apply andb_prop in Hinc as [Hxz Hrest].
  apply Nat.ltb_lt in Hxz.
  destruct Hin as [<- | Hin']; [exact Hxz |].
  pose proof (IH z Hrest Hin') as Hzy; lia.
Qed.

Lemma list_strict_inc_tail :
  forall x ys,
    list_strict_inc (x :: ys) = true ->
    list_strict_inc ys = true.
Proof.
  intros x [| z zs] Hinc; [reflexivity |].
  cbn [list_strict_inc] in Hinc.
  apply andb_prop in Hinc as [_ Hrest]; exact Hrest.
Qed.

Lemma filter_strict_inc_preserve :
  forall (f : nat -> bool) (l : list nat),
    list_strict_inc l = true ->
    list_strict_inc (filter f l) = true.
Proof.
  intros f l.
  induction l as [| x xs IH]; intros Hinc; [reflexivity |].
  assert (Hxs : list_strict_inc xs = true) by exact (list_strict_inc_tail x xs Hinc).
  cbn [filter].
  destruct (f x) eqn:Hfx; [| exact (IH Hxs)].
  remember (filter f xs) as ys eqn:Hys.
  destruct ys as [| y ys']; [reflexivity |].
  cbn [list_strict_inc].
  apply andb_true_intro; split.
  - apply Nat.ltb_lt.
    assert (Hin_y : In y xs).
    { assert (Hin_f : In y (filter f xs)) by (rewrite <- Hys; left; reflexivity).
      apply filter_In in Hin_f as [Hin_f _]; exact Hin_f. }
    exact (list_strict_inc_cons_lb x y xs Hinc Hin_y).
  - apply (IH Hxs).
Qed.

Lemma seq_strict_inc :
  forall len start,
    list_strict_inc (seq start len) = true.
Proof.
  induction len as [| len' IH]; intros start; [reflexivity |].
  cbn [seq].
  destruct len' as [| len'']; [reflexivity |].
  cbn [seq list_strict_inc].
  apply andb_true_intro; split.
  - apply Nat.ltb_lt; lia.
  - exact (IH (S start)).
Qed.

Theorem composites_up_to_strict_inc :
  forall M, list_strict_inc (composites_up_to M) = true.
Proof.
  intro M; unfold composites_up_to.
  apply filter_strict_inc_preserve.
  exact (seq_strict_inc (M - 1) 2).
Qed.

Lemma Rsum_l_filter_partition :
  forall (f : nat -> bool) (w : nat -> R) (l : list nat),
    Rsum_l (map w (filter f l)) + Rsum_l (map w (filter (fun n => negb (f n)) l)) =
      Rsum_l (map w l).
Proof.
  intros f w l.
  induction l as [| x xs IH]; cbn [filter map Rsum_l]; [ring |].
  destruct (f x); cbn [negb map Rsum_l]; lra.
Qed.

Lemma length_filter_partition :
  forall (f : nat -> bool) (l : list nat),
    (length (filter f l) + length (filter (fun n => negb (f n)) l) = length l)%nat.
Proof.
  intros f l.
  induction l as [| x xs IH]; cbn [filter length]; [lia |].
  destruct (f x); cbn [negb length]; lia.
Qed.

Theorem primes_composites_partition_sum :
  forall (w : nat -> R) (M : nat),
    Rsum_l (map w (primes_up_to M)) + Rsum_l (map w (composites_up_to M)) =
      Rsum_l (map w (seq 2 (M - 1))) /\
    (length (primes_up_to M) + length (composites_up_to M) = (M - 1)%nat)%nat.
Proof.
  intros w M.
  unfold primes_up_to, composites_up_to.
  split.
  - exact (Rsum_l_filter_partition is_prime_b w (seq 2 (M - 1))).
  - rewrite (length_filter_partition is_prime_b (seq 2 (M - 1))).
    apply length_seq.
Qed.

(** Every even Gray-LSB lane (n mod 4 in {0, 2}) with n > 2 is provably prime-free. *)
Theorem even_gt2_gray_lane_prime_free :
  forall (M n : nat),
    (2 < n)%nat ->
    (n mod 4 = 0 \/ n mod 4 = 2)%nat ->
    ~ Z.prime (Z.of_nat n) /\
    ((n <= M)%nat -> In n (composites_up_to M)).
Proof.
  intros M n Hgt2 Hmod4.
  assert (Heven : (n mod 2 = 0)%nat).
  { assert (Hdm : (n = 4 * (n / 4) + n mod 4)%nat) by (apply Nat.div_mod; lia).
    destruct Hmod4 as [H0 | H2]; rewrite H0 in Hdm || rewrite H2 in Hdm.
    - replace (4 * (n / 4) + 0)%nat with (2 * (2 * (n / 4)))%nat in Hdm by lia.
      rewrite Hdm, Nat.mul_comm, Nat.Div0.mod_mul; reflexivity.
    - replace (4 * (n / 4) + 2)%nat with (2 * (2 * (n / 4) + 1))%nat in Hdm by lia.
      rewrite Hdm, Nat.mul_comm, Nat.Div0.mod_mul; reflexivity. }
  assert (Hfact : n = (2 * (n / 2))%nat).
  { assert (Hdm : n = (2 * (n / 2) + n mod 2)%nat) by (apply Nat.div_mod; lia).
    rewrite Heven, Nat.add_0_r in Hdm; exact Hdm. }
  split.
  - exact (composite_not_Zprime 2 (n / 2) n ltac:(lia) ltac:(nia) Hfact).
  - intro Hle.
    unfold composites_up_to.
    apply filter_In; split.
    + apply in_seq; lia.
    + apply negb_true_iff.
      destruct (is_prime_b n) eqn:Hp; [| reflexivity].
      exfalso.
      destruct (is_prime_b_sound n Hp) as [_ Hndiv].
      exact (Hndiv 2%nat ltac:(lia) ltac:(nia) Heven).
Qed.

(** Opposite Composite Polyhedron: 6 half-space inequalities in [a_r; b_r; ln_a; ln_b]. *)
Definition opposite_composite_polyhedron (n : nat) : list HalfSpace :=
  [ mk_halfspace [-1; 0; 0; 0] (-2);
    mk_halfspace [0; -1; 0; 0] (-2);
    mk_halfspace [0; 0; 1; 1] (ln (INR n));
    mk_halfspace [0; 0; -1; -1] (- ln (INR n));
    mk_halfspace [0; 0; -1; 0] (- ln 2);
    mk_halfspace [0; 0; 0; -1] (- ln 2) ].

Definition in_opposite_composite_lattice (n a b : nat) : Prop :=
  in_polyhedron (opposite_composite_polyhedron n)
    [INR a; INR b; ln (INR a); ln (INR b)].

Theorem opposite_composite_polyhedron_zero_primes :
  (forall n a b : nat,
     (2 <= n)%nat ->
     in_opposite_composite_lattice n a b ->
     (2 <= a)%nat /\ (2 <= b)%nat /\ n = (a * b)%nat /\ ~ Z.prime (Z.of_nat n)) /\
  (forall M n : nat,
     In n (composites_up_to M) ->
     exists a b : nat, in_opposite_composite_lattice n a b) /\
  (forall p : nat,
     Z.prime (Z.of_nat p) ->
     ~ exists a b : nat, in_opposite_composite_lattice p a b).
Proof.
  assert (Hsound : forall n a b : nat,
    (2 <= n)%nat ->
    in_opposite_composite_lattice n a b ->
    (2 <= a)%nat /\ (2 <= b)%nat /\ n = (a * b)%nat /\ ~ Z.prime (Z.of_nat n)).
  { intros n a b Hn Hp.
    unfold in_opposite_composite_lattice, in_polyhedron, opposite_composite_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 Hp3]; subst.
    inversion Hp3 as [| ? ? H4 _]; subst.
    unfold in_halfspace in H1, H2, H3, H4;
      cbn [hs_normal hs_rhs rdot] in H1, H2, H3, H4.
    assert (Ha2_R : INR 2 <= INR a) by (cbn [INR]; lra).
    assert (Hb2_R : INR 2 <= INR b) by (cbn [INR]; lra).
    assert (Ha2 : (2 <= a)%nat) by exact (INR_le 2 a Ha2_R).
    assert (Hb2 : (2 <= b)%nat) by exact (INR_le 2 b Hb2_R).
    assert (Hln_eq : ln (INR a) + ln (INR b) = ln (INR n)) by lra.
    assert (Ha_pos : 0 < INR a) by (apply lt_0_INR; lia).
    assert (Hb_pos : 0 < INR b) by (apply lt_0_INR; lia).
    assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
    rewrite <- ln_mult, <- mult_INR in Hln_eq by assumption.
    apply (f_equal exp) in Hln_eq.
    rewrite !exp_ln in Hln_eq by (first [exact Hn_pos | apply lt_0_INR; nia]).
    assert (Heq_nat : n = (a * b)%nat) by (symmetry; exact (INR_eq (a * b) n Hln_eq)).
    exact (conj Ha2 (conj Hb2 (conj Heq_nat (composite_not_Zprime a b n Ha2 Hb2 Heq_nat)))). }
  split; [exact Hsound |].
  split.
  - intros M n Hin.
    destruct (composites_up_to_zero_primes M n Hin) as [Hn4 [_ [_ [a [b [Ha [Hb Heq]]]]]]].
    exists a, b.
    assert (Ha_R : 2 <= INR a) by (change 2 with (INR 2); apply le_INR; exact Ha).
    assert (Hb_R : 2 <= INR b) by (change 2 with (INR 2); apply le_INR; exact Hb).
    assert (Ha_pos : 0 < INR a) by lra.
    assert (Hb_pos : 0 < INR b) by lra.
    assert (Hln_a : ln 2 <= ln (INR a))
      by (destruct (Rle_lt_or_eq_dec 2 (INR a) Ha_R) as [Hlt | ->];
          [left; apply ln_increasing; lra | right; reflexivity]).
    assert (Hln_b : ln 2 <= ln (INR b))
      by (destruct (Rle_lt_or_eq_dec 2 (INR b) Hb_R) as [Hlt | ->];
          [left; apply ln_increasing; lra | right; reflexivity]).
    assert (Hln_sum : ln (INR a) + ln (INR b) = ln (INR n))
      by (rewrite Heq, mult_INR, ln_mult; [reflexivity | exact Ha_pos | exact Hb_pos]).
    unfold in_opposite_composite_lattice, in_polyhedron, opposite_composite_polyhedron.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]); apply Forall_nil.
  - intros p Hp [a [b Hin]].
    pose proof (Z.prime_ge_2 _ Hp) as Hp2.
    destruct (Hsound p a b ltac:(lia) Hin) as [_ [_ [_ Hnp]]].
    exact (Hnp Hp).
Qed.

(** Opposite Gray-Spiral Euler CF Cancellation & 4D Force Polyhedron. *)
Theorem opposite_gray_spiral_cf_cancel_and_polyhedron :
  forall (M m n : nat) (diag : R),
    0 < diag ->
    let cs := composites_up_to M in
    (m < n <= length cs)%nat ->
    let v_opp := fun j : nat => gray_spiral_sign (j - 1) * pet_floor_term cs j in
    let S_opp := fun k : nat => gcf_p (euler_cf_a v_opp) (euler_cf_b v_opp) k /
                                gcf_q (euler_cf_a v_opp) (euler_cf_b v_opp) k in
    let c_m := nth m cs 2%nat in
    Forall (fun c => ~ Z.prime (Z.of_nat c)) cs /\
    Rabs (S_opp n - S_opp m) <= / (4 * sqrt (INR c_m)) /\
    exists x_opp : list R,
      length x_opp = 4%nat /\
      in_polyhedron
        (grh_force_polyhedron_2sided (1 / 4 + diag) (sqrt (INR c_m)) diag
           (S_opp n - S_opp m))
        x_opp.
Proof.
  intros M m n diag Hdiag cs [Hmn HnN] v_opp S_opp c_m.
  assert (Hnp_all : Forall (fun c => ~ Z.prime (Z.of_nat c)) cs).
  { rewrite Forall_forall; intros c Hc.
    exact (proj1 (proj2 (proj2 (composites_up_to_zero_primes M c Hc)))). }
  assert (Hinc : list_strict_inc cs = true) by exact (composites_up_to_strict_inc M).
  assert (Hpos : forall j : nat, (1 <= j <= length cs)%nat -> 0 < pet_floor_term cs j).
  { intros j [Hj1 HjN]; unfold pet_floor_term.
    assert (Hin : In (nth (j - 1) cs 2%nat) cs) by (apply nth_In; lia).
    destruct (composites_up_to_zero_primes M (nth (j - 1) cs 2%nat) Hin) as [Hc4 _].
    apply Rinv_0_lt_compat.
    pose proof (sqrt_lt_R0 (INR (nth (j - 1) cs 2%nat))
                  (lt_0_INR (nth (j - 1) cs 2%nat) ltac:(lia))); lra. }
  assert (Hdec : forall j : nat, (1 <= j < length cs)%nat ->
    pet_floor_term cs (S j) <= pet_floor_term cs j).
  { intros j [Hj1 HjN]; unfold pet_floor_term.
    replace (S j - 1)%nat with j by lia.
    set (i := (j - 1)%nat).
    change (j - 1)%nat with i.
    assert (Hji : j = S i) by (unfold i; lia).
    assert (Hlt : (nth i cs 2%nat < nth (S i) cs 2%nat)%nat)
      by (apply list_strict_inc_nth_step; [exact Hinc | lia]).
    assert (Hin : In (nth i cs 2%nat) cs) by (apply nth_In; lia).
    destruct (composites_up_to_zero_primes M (nth i cs 2%nat) Hin) as [Hc4 _].
    rewrite Hji.
    apply Rinv_le_contravar.
    - pose proof (sqrt_lt_R0 (INR (nth i cs 2%nat))
                    (lt_0_INR (nth i cs 2%nat) ltac:(lia))); lra.
    - assert (Hsqrt_le : sqrt (INR (nth i cs 2%nat)) <= sqrt (INR (nth (S i) cs 2%nat)))
        by (apply sqrt_le_1_alt, le_INR; lia).
      lra. }
  destruct (gray_spiral_alt_cf_cancel (pet_floor_term cs) (length cs) Hpos Hdec)
    as [_ [_ Hcancel]].
  assert (Hbd : Rabs (S_opp n - S_opp m) <= / (4 * sqrt (INR c_m))).
  { pose proof (Hcancel m n (conj Hmn HnN)) as Hc.
    unfold pet_floor_term in Hc.
    replace (S m - 1)%nat with m in Hc by lia.
    exact Hc. }
  assert (Hcm_in : In c_m cs) by (unfold c_m; apply nth_In; lia).
  destruct (composites_up_to_zero_primes M c_m Hcm_in) as [Hcm4 _].
  assert (Hscm_pos : 0 < sqrt (INR c_m))
    by (apply sqrt_lt_R0, (lt_0_INR c_m); lia).
  assert (Hfeas : sqrt (INR c_m) * Rabs (S_opp n - S_opp m) + diag <= 1 / 4 + diag).
  { apply Rplus_le_compat_r.
    apply Rmult_le_compat_l with (r := sqrt (INR c_m)) in Hbd; [| lra].
    replace (sqrt (INR c_m) * / (4 * sqrt (INR c_m))) with (1 / 4) in Hbd
      by (field; lra).
    exact Hbd. }
  destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff
                     (1 / 4 + diag) (sqrt (INR c_m)) diag (S_opp n - S_opp m) Hscm_pos) Hfeas)
    as [hm [Vn [el [eh Hin]]]].
  split; [exact Hnp_all |].
  split; [exact Hbd |].
  exists [hm; Vn; el; eh]; exact (conj eq_refl Hin).
Qed.

(** Integer-Line Conservation Subtraction Polyhedron in [p_var; c_var]. *)
Definition conservation_subtraction_polyhedron (T_tot C_lo : R) : list HalfSpace :=
  [ mk_halfspace [1; 1] T_tot;
    mk_halfspace [-1; -1] (- T_tot);
    mk_halfspace [0; -1] (- C_lo);
    mk_halfspace [-1; 0] 0 ].

Theorem conservation_farkas_prime_upper_bound :
  (forall (T_tot C_lo P_mass C_mass : R),
     in_polyhedron (conservation_subtraction_polyhedron T_tot C_lo) [P_mass; C_mass] ->
     P_mass <= T_tot - C_lo) /\
  (forall (w : nat -> R) (M : nat) (C_lo : R),
     (forall k : nat, 0 <= w k) ->
     C_lo <= Rsum_l (map w (composites_up_to M)) ->
     let P_mass := Rsum_l (map w (primes_up_to M)) in
     let C_mass := Rsum_l (map w (composites_up_to M)) in
     let T_tot  := Rsum_l (map w (seq 2 (M - 1))) in
     in_polyhedron (conservation_subtraction_polyhedron T_tot C_lo) [P_mass; C_mass] /\
     P_mass <= T_tot - C_lo) /\
  (forall (T_tot C_lo P_mass C_mass : R),
     T_tot - C_lo < P_mass ->
     ~ in_polyhedron (conservation_subtraction_polyhedron T_tot C_lo) [P_mass; C_mass]).
Proof.
  assert (Hfarkas : forall (T_tot C_lo P_mass C_mass : R),
    in_polyhedron (conservation_subtraction_polyhedron T_tot C_lo) [P_mass; C_mass] ->
    P_mass <= T_tot - C_lo).
  { intros T_tot C_lo P_mass C_mass Hp.
    unfold in_polyhedron, conservation_subtraction_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? _ Hp2]; subst.
    inversion Hp2 as [| ? ? H3 _]; subst.
    pose proof (halfspace_nonneg_comb
                  (mk_halfspace [1; 1] T_tot)
                  (mk_halfspace [0; -1] (- C_lo))
                  1 1 [P_mass; C_mass]
                  ltac:(lra) ltac:(lra) eq_refl H1 H3) as Hcomb.
    unfold in_halfspace in Hcomb;
      cbn [hs_normal hs_rhs rvec_add rvec_scale rdot] in Hcomb.
    lra. }
  assert (Hsum_nn : forall (w : nat -> R) (l : list nat),
    (forall k, 0 <= w k) -> 0 <= Rsum_l (map w l)).
  { intros w l Hw; induction l as [| x xs IH]; cbn [map Rsum_l]; [lra |].
    pose proof (Hw x); lra. }
  split; [exact Hfarkas |].
  split.
  - intros w M C_lo Hw HClo P_mass C_mass T_tot.
    pose proof (proj1 (primes_composites_partition_sum w M)) as Hpart.
    pose proof (Hsum_nn w (primes_up_to M) Hw) as HP_nn.
    assert (Hin : in_polyhedron (conservation_subtraction_polyhedron T_tot C_lo) [P_mass; C_mass]).
    { unfold in_polyhedron, conservation_subtraction_polyhedron.
      repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; unfold P_mass, C_mass, T_tot; lra |]); apply Forall_nil. }
    exact (conj Hin (Hfarkas T_tot C_lo P_mass C_mass Hin)).
  - intros T_tot C_lo P_mass C_mass Hgt Hin.
    pose proof (Hfarkas T_tot C_lo P_mass C_mass Hin); lra.
Qed.

(** ========================================================================= *)
(** 2. FARKAS-DUAL FORBIDDEN-EXCESS POLYHEDRON & ERH BOUNDARY                 *)
(** ========================================================================= *)

(** 3-half-space Excess-Price Separation Polyhedron in 2D [rem_scaled; Y_U]:
      H1:  [ - rem_scaled <= - (B_eff + delta) ]
      H2:  [ - Y_U <= - (Y_star + L_lo) ]
      H3:  [ alpha * rem_scaled + Y_U <= alpha * (B_eff + delta) + (Y_star + L_hi) ] *)
Definition opposite_excess_sep_polyhedron
    (B_eff delta Y_star L_lo L_hi alpha : R) : list HalfSpace :=
  [ mk_halfspace [-1; 0] (- (B_eff + delta));
    mk_halfspace [0; -1] (- (Y_star + L_lo));
    mk_halfspace [alpha; 1] (alpha * (B_eff + delta) + (Y_star + L_hi)) ].

Theorem opposite_excess_sep_farkas_empty :
  forall (B_eff delta Y_star L_lo L_hi alpha : R),
    0 <= alpha ->
    L_hi < L_lo ->
    ~ exists x : list R,
        length x = 2%nat /\
        in_polyhedron
          (opposite_excess_sep_polyhedron B_eff delta Y_star L_lo L_hi alpha) x.
Proof.
  intros B_eff delta Y_star L_lo L_hi alpha Halpha Hlt [x [Hlen Hp]].
  destruct x as [| r [| y [| ? ?]]]; cbn [length] in Hlen; try discriminate.
  unfold in_polyhedron, opposite_excess_sep_polyhedron in Hp.
  inversion Hp as [| ? ? H1 Hp1]; subst.
  inversion Hp1 as [| ? ? H2 Hp2]; subst.
  inversion Hp2 as [| ? ? H3 _]; subst.
  set (H12 := mk_halfspace
                (rvec_add (rvec_scale alpha [-1; 0]) (rvec_scale 1 [0; -1]))
                (alpha * (- (B_eff + delta)) + 1 * (- (Y_star + L_lo)))).
  pose proof (halfspace_nonneg_comb
                (mk_halfspace [-1; 0] (- (B_eff + delta)))
                (mk_halfspace [0; -1] (- (Y_star + L_lo)))
                alpha 1 [r; y]
                Halpha ltac:(lra) eq_refl H1 H2) as HC12.
  pose proof (halfspace_nonneg_comb
                H12
                (mk_halfspace [alpha; 1] (alpha * (B_eff + delta) + (Y_star + L_hi)))
                1 1 [r; y]
                ltac:(lra) ltac:(lra) eq_refl HC12 H3) as HC123.
  unfold in_halfspace, H12 in HC123;
    cbn [hs_normal hs_rhs rvec_add rvec_scale rdot] in HC123.
  lra.
Qed.

Theorem opposite_excess_sep_feasible_iff :
  forall (B_eff delta Y_star L_lo L_hi alpha : R),
    0 <= alpha ->
    (exists r y : R,
       in_polyhedron
         (opposite_excess_sep_polyhedron B_eff delta Y_star L_lo L_hi alpha) [r; y]) <->
    L_lo <= L_hi.
Proof.
  intros B_eff delta Y_star L_lo L_hi alpha Halpha.
  split.
  - intros [r [y Hp]].
    destruct (Rle_or_lt L_lo L_hi) as [Hle | Hlt]; [exact Hle |].
    exfalso.
    exact (opposite_excess_sep_farkas_empty B_eff delta Y_star L_lo L_hi alpha
             Halpha Hlt (ex_intro _ [r; y] (conj eq_refl Hp))).
  - intros Hle.
    exists (B_eff + delta), (Y_star + L_lo).
    unfold in_polyhedron, opposite_excess_sep_polyhedron.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]); apply Forall_nil.
Qed.

(** Concrete Forbidden-Excess Point Polyhedron in 2D [r; d]:
      H1:  [ r <= m * |rem| ]
      H2:  [ - r + d <= - (B - diag) ]
      H3:  [ - d <= - delta ] *)
Definition opposite_excess_point_polyhedron (B m diag rem delta : R) : list HalfSpace :=
  [ mk_halfspace [1; 0] (m * Rabs rem);
    mk_halfspace [-1; 1] (- (B - diag));
    mk_halfspace [0; -1] (- delta) ].

Theorem opposite_excess_point_feasible_iff :
  forall (B m diag rem delta : R),
    (exists r d : R,
       in_polyhedron (opposite_excess_point_polyhedron B m diag rem delta) [r; d]) <->
    B - diag + delta <= m * Rabs rem.
Proof.
  intros B m diag rem delta.
  split.
  - intros [r [d Hp]].
    unfold in_polyhedron, opposite_excess_point_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 _]; subst.
    set (H12 := mk_halfspace
                  (rvec_add (rvec_scale 1 [1; 0]) (rvec_scale 1 [-1; 1]))
                  (1 * (m * Rabs rem) + 1 * (- (B - diag)))).
    pose proof (halfspace_nonneg_comb
                  (mk_halfspace [1; 0] (m * Rabs rem))
                  (mk_halfspace [-1; 1] (- (B - diag)))
                  1 1 [r; d]
                  ltac:(lra) ltac:(lra) eq_refl H1 H2) as HC12.
    pose proof (halfspace_nonneg_comb
                  H12
                  (mk_halfspace [0; -1] (- delta))
                  1 1 [r; d]
                  ltac:(lra) ltac:(lra) eq_refl HC12 H3) as HC123.
    unfold in_halfspace, H12 in HC123;
      cbn [hs_normal hs_rhs rvec_add rvec_scale rdot] in HC123.
    lra.
  - intros Hfeas.
    exists (m * Rabs rem), delta.
    unfold in_polyhedron, opposite_excess_point_polyhedron.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]); apply Forall_nil.
Qed.

Theorem opposite_excess_empty_iff_force_polyhedron_feasible :
  forall (B m diag rem : R),
    0 < m ->
    (~ exists delta : R,
         0 < delta /\
         exists x : list R,
           length x = 2%nat /\
           in_polyhedron (opposite_excess_point_polyhedron B m diag rem delta) x) <->
    (exists x_star : list R,
       length x_star = 4%nat /\
       in_polyhedron (grh_force_polyhedron_2sided B m diag rem) x_star).
Proof.
  intros B m diag rem Hm.
  split.
  - intro Hempty.
    assert (Hle : m * Rabs rem + diag <= B).
    { destruct (Rle_or_lt (m * Rabs rem + diag) B) as [Hok | Hgt]; [exact Hok |].
      exfalso; apply Hempty.
      set (delta := m * Rabs rem + diag - B).
      exists delta; split; [unfold delta; lra |].
      destruct (proj2 (opposite_excess_point_feasible_iff B m diag rem delta)
                  ltac:(unfold delta; lra)) as [r [d Hin]].
      exists [r; d]; exact (conj eq_refl Hin). }
    destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff B m diag rem Hm) Hle)
      as [hm [Vn [el [eh Hin]]]].
    exists [hm; Vn; el; eh]; exact (conj eq_refl Hin).
  - intros [x_star [Hlen Hin]] [delta [Hdel [x [Hxlen Hxp]]]].
    destruct x_star as [| hm [| Vn [| el [| eh [| ? ?]]]]];
      cbn [length] in Hlen; try discriminate.
    destruct x as [| r [| d [| ? ?]]];
      cbn [length] in Hxlen; try discriminate.
    pose proof (proj1 (grh_force_polyhedron_2sided_feasible_iff B m diag rem Hm)
                  (ex_intro _ hm (ex_intro _ Vn (ex_intro _ el (ex_intro _ eh Hin)))))
      as Hfeas.
    pose proof (proj1 (opposite_excess_point_feasible_iff B m diag rem delta)
                  (ex_intro _ r (ex_intro _ d Hxp)))
      as Hexcess.
    lra.
Qed.

(** Global multi-prime emptiness contract for the forbidden-excess polyhedron. *)
Definition OppositeExcessPolyhedronEmpty
    (q_n : nat) (phi_q c_q beta : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        exists diag : R,
          0 < diag /\
          ~ exists delta : R,
              0 < delta /\
              exists x : list R,
                length x = 2%nat /\
                in_polyhedron
                  (opposite_excess_point_polyhedron
                     (C0 * exp (eps * ln (INR X)) + diag)
                     (exp ((1 - beta) * ln (INR X)))
                     diag
                     (prime_remainder 1%Z q_n X phi_q c_q)
                     delta)
                  x.

Theorem opposite_excess_empty_iff_clash_and_erh :
  forall (q : Z) (phi : Z -> R) (c_q beta C_G : R) (G : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    0 <= C_G ->
    (forall X : nat, (1 <= X)%nat ->
       Rabs (G X) <= C_G * exp ((beta - 1) * ln (INR X))) ->
    let q_n   := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    (* 1. Exact duality with PrimeStackShtukaGrayClash & pp_wedge_hyp *)
    (OppositeExcessPolyhedronEmpty q_n phi_q c_q beta <->
     PrimeStackShtukaGrayClash q_n phi_q c_q beta) /\
    (OppositeExcessPolyhedronEmpty q_n phi_q c_q beta <->
     pp_wedge_hyp q_n phi_q c_q beta) /\
    (* 2. Unconditional emptiness at beta = 1 *)
    OppositeExcessPolyhedronEmpty q_n phi_q c_q 1 /\
    (* 3. Conditional Farkas-separation closure -> ERH consequences *)
    ((forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exists (diag Y_star L_lo L_hi alpha : R),
              0 < diag /\
              0 <= alpha /\
              L_hi < L_lo /\
              (forall delta : R, 0 < delta ->
                 forall x : list R,
                   length x = 2%nat ->
                   in_polyhedron
                     (opposite_excess_point_polyhedron
                        (C0 * exp (eps * ln (INR X)) + diag)
                        (exp ((1 - beta) * ln (INR X)))
                        diag
                        (prime_remainder 1%Z q_n X phi_q c_q)
                        delta)
                     x ->
                   exists z : list R,
                     length z = 2%nat /\
                     in_polyhedron
                       (opposite_excess_sep_polyhedron
                          (C0 * exp (eps * ln (INR X)))
                          delta Y_star L_lo L_hi alpha)
                       z)) ->
     OppositeExcessPolyhedronEmpty q_n phi_q c_q beta /\
     PrimeStackErhConsequences q phi beta) /\
    (* 4. Honest anti-cheat converse at beta = 1/2 *)
    (beta = 1 / 2 -> ~ riemann_hypothesis ->
       ~ OppositeExcessPolyhedronEmpty q_n phi_q c_q (1 / 2)).
Proof.
  intros q phi c_q beta C_G G Hq Hprim Hbeta HCG HG q_n phi_q.
  assert (Hdual : forall b : R,
    OppositeExcessPolyhedronEmpty q_n phi_q c_q b <->
    PrimeStackShtukaGrayClash q_n phi_q c_q b).
  { intro b; split; intros H eps Heps; destruct (H eps Heps) as [C0 [HC0 Hx]];
      exists C0; split; try exact HC0; intros X HX.
    - destruct (Hx X HX) as [diag [Hdiag Hempty]].
      destruct (proj1 (opposite_excess_empty_iff_force_polyhedron_feasible
                         (C0 * exp (eps * ln (INR X)) + diag)
                         (exp ((1 - b) * ln (INR X)))
                         diag
                         (prime_remainder 1%Z q_n X phi_q c_q)
                         (exp_pos _)) Hempty)
        as [x_star [Hlen Hin]].
      exists diag, x_star; exact (conj Hdiag (conj Hlen Hin)).
    - destruct (Hx X HX) as [diag [x_star [Hdiag [Hlen Hin]]]].
      exists diag; split; [exact Hdiag |].
      exact (proj2 (opposite_excess_empty_iff_force_polyhedron_feasible
                      (C0 * exp (eps * ln (INR X)) + diag)
                      (exp ((1 - b) * ln (INR X)))
                      diag
                      (prime_remainder 1%Z q_n X phi_q c_q)
                      (exp_pos _))
               (ex_intro _ x_star (conj Hlen Hin))). }
  destruct (psgc_clash_erh_closure_and_anti_cheat q phi c_q beta C_G G Hq Hprim Hbeta HCG HG)
    as [Hclash1 [_ [Hcw [Hfwd Hanti]]]].
  assert (Hsep_imp :
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists (diag Y_star L_lo L_hi alpha : R),
             0 < diag /\
             0 <= alpha /\
             L_hi < L_lo /\
             (forall delta : R, 0 < delta ->
                forall x : list R,
                  length x = 2%nat ->
                  in_polyhedron
                    (opposite_excess_point_polyhedron
                       (C0 * exp (eps * ln (INR X)) + diag)
                       (exp ((1 - beta) * ln (INR X)))
                       diag
                       (prime_remainder 1%Z q_n X phi_q c_q)
                       delta)
                    x ->
                  exists z : list R,
                    length z = 2%nat /\
                    in_polyhedron
                      (opposite_excess_sep_polyhedron
                         (C0 * exp (eps * ln (INR X)))
                         delta Y_star L_lo L_hi alpha)
                      z)) ->
    OppositeExcessPolyhedronEmpty q_n phi_q c_q beta).
  { intros Hsep eps Heps; destruct (Hsep eps Heps) as [C0 [HC0 Hx]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hx X HX) as [diag [Y_star [L_lo [L_hi [alpha [Hdiag [Halpha [Hlt Hlift]]]]]]]].
    exists diag; split; [exact Hdiag |].
    intros [delta [Hdel [x [Hxlen Hxp]]]].
    exact (opposite_excess_sep_farkas_empty
             (C0 * exp (eps * ln (INR X))) delta Y_star L_lo L_hi alpha
             Halpha Hlt (Hlift delta Hdel x Hxlen Hxp)). }
  split; [exact (Hdual beta) |].
  split; [exact (iff_trans (Hdual beta) Hcw) |].
  split; [exact (proj2 (Hdual 1) Hclash1) |].
  split.
  - intro Hsep.
    pose proof (Hsep_imp Hsep) as Hempty.
    exact (conj Hempty (Hfwd (proj1 (Hdual beta) Hempty))).
  - intros Hb_half Hnrh Hempty12.
    exact (Hanti Hb_half Hnrh (proj1 (Hdual (1 / 2)) Hempty12)).
Qed.
