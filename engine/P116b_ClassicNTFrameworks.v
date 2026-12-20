(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116b_ClassicNTFrameworks.v — SBP Polyhedron & Single-Point Pinpoints for
 *   Classic Number-Theory Frameworks:
 *     1. Twin Prime & Hardy-Littlewood k-Tuples
 *     2. Goldbach Conjecture + small cases (4, 6, 8, 10)
 *     3. Elliott-Halberstam Conjecture -> Bombieri-Vinogradov slice (theta=1/2)
 *     4. Lehmer's Mahler-Measure Conjecture
 *     5. Schanuel's Conjecture
 *     6. Collatz (3n + 1) + small cases (1..8)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Rpower Rseries SeqProp Lra Lia.
From SBP Require Import N13_SignedCFLine
                        P00R_CylinderEquivalence
                        P03d_PrimeKuttakaCF P03e_HalfSpacePolyhedron
                        P85e_EulerSieve P85f_ComplexDirichlet
                        P87ad_HilbertPolyaSpectral
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. TWIN PRIME & HARDY-LITTLEWOOD k-TUPLE CONJECTURES                      *)
(** ========================================================================= *)

(** Twin Prime Conjecture pinpoint: infinitely many primes [p] with [p + 2] prime. *)
Definition twin_prime_pinpoint : Prop :=
  forall N : Z, exists p : Z, (N <= p)%Z /\ Z.prime p /\ Z.prime (p + 2)%Z.

(** A finite shift tuple [H : list Z] is admissible when for every prime [q],
    there is a residue class [r mod q] avoiding [r + h = 0 (mod q)] for all [h] in [H]. *)
Definition admissible_tuple (H : list Z) : Prop :=
  forall q : Z, Z.prime q ->
    exists r : Z, (0 <= r < q)%Z /\ Forall (fun h => ((r + h) mod q <> 0)%Z) H.

(** Hardy-Littlewood k-tuple Conjecture pinpoint. *)
Definition hl_ktuple_pinpoint : Prop :=
  forall H : list Z, admissible_tuple H ->
    forall N : Z, exists n : Z, (N <= n)%Z /\ Forall (fun h => Z.prime (n + h)%Z) H.

Lemma twin_tuple_admissible : admissible_tuple [0%Z; 2%Z].
Proof.
  intros q Hq.
  pose proof (Z.prime_ge_2 q Hq) as Hq2.
  destruct (Z.eq_dec q 2%Z) as [-> | Hne2].
  - exists 1%Z. split; [lia |].
    repeat constructor; intro H; discriminate H.
  - destruct (Z.eq_dec q 3%Z) as [-> | Hne3].
    + exists 2%Z. split; [lia |].
      repeat constructor; intro H; discriminate H.
    + exists 1%Z. split; [lia |].
      constructor; [rewrite Z.add_0_r, Z.mod_small by lia; lia |].
      constructor; [| constructor].
      replace (1 + 2)%Z with 3%Z by ring.
      rewrite Z.mod_small by lia. lia.
Qed.

(** Unconditional specialization: Hardy-Littlewood k-tuples at [H = [0; 2]]
    immediately yields the Twin Prime Conjecture. *)
Theorem hl_ktuple_implies_twin_prime :
  hl_ktuple_pinpoint -> twin_prime_pinpoint.
Proof.
  intros Hhl N.
  destruct (Hhl [0%Z; 2%Z] twin_tuple_admissible N) as [p [HpN Hprimes]].
  inversion Hprimes as [| ? ? Hp0 Hrest]; subst.
  inversion Hrest as [| ? ? Hp2 _]; subst.
  rewrite Z.add_0_r in Hp0.
  exists p. split; [exact HpN | split; assumption].
Qed.

(** ========================================================================= *)
(** 2. GOLDBACH CONJECTURE & SMALL-CASE VERIFICATION                          *)
(** ========================================================================= *)

Definition goldbach_at (n : Z) : Prop :=
  exists p q : Z, Z.prime p /\ Z.prime q /\ (p + q = n)%Z.

(** Goldbach Conjecture pinpoint: every even integer [n >= 4] is a sum of two primes. *)
Definition goldbach_pinpoint : Prop :=
  forall n : Z, (4 <= n)%Z -> Z.Even n -> goldbach_at n.

(** Unconditional verification of Goldbach's conjecture for [4, 6, 8, 10]
    via [P03d_PrimeKuttakaCF.is_prime_b_Zprime] (zero [vm_compute]). *)
Theorem goldbach_small_cases :
  goldbach_at 4%Z /\ goldbach_at 6%Z /\ goldbach_at 8%Z /\ goldbach_at 10%Z.
Proof.
  pose proof (is_prime_b_Zprime 2%nat eq_refl) as Hp2.
  pose proof (is_prime_b_Zprime 3%nat eq_refl) as Hp3.
  pose proof (is_prime_b_Zprime 5%nat eq_refl) as Hp5.
  repeat split.
  - exists 2%Z, 2%Z. exact (conj Hp2 (conj Hp2 eq_refl)).
  - exists 3%Z, 3%Z. exact (conj Hp3 (conj Hp3 eq_refl)).
  - exists 3%Z, 5%Z. exact (conj Hp3 (conj Hp5 eq_refl)).
  - exists 5%Z, 5%Z. exact (conj Hp5 (conj Hp5 eq_refl)).
Qed.

(** ========================================================================= *)
(** 3. ELLIOTT-HALBERSTAM CONJECTURE & BOMBIERI-VINOGRADOV SLICE              *)
(** ========================================================================= *)

(** Exact 4-half-space P03e polyhedron in [[u_err; u_X; u_lX]] encoding the
    Elliott-Halberstam level-of-distribution bound in log space:
      [u_err - u_X + A * u_lX <= ln C0],
      [ln err_sum <= u_err], [u_X <= ln X], [ln (ln X) <= u_lX],
    feasible IF AND ONLY IF [ln err_sum <= ln C0 + ln X - A * ln (ln X)]. *)
Definition elliott_halberstam_polyhedron (err_sum X C0 A : R) : list HalfSpace :=
  [ mk_halfspace [1; - 1; A] (ln C0);
    mk_halfspace [- 1; 0; 0] (- ln err_sum);
    mk_halfspace [0; 1; 0] (ln X);
    mk_halfspace [0; 0; - 1] (- ln (ln X)) ].

Theorem elliott_halberstam_polyhedron_feasible_iff :
  forall err_sum X C0 A : R,
  0 <= A ->
  (exists u_err u_X u_lX,
     in_polyhedron (elliott_halberstam_polyhedron err_sum X C0 A)
                   [u_err; u_X; u_lX]) <->
  ln err_sum <= ln C0 + ln X - A * ln (ln X).
Proof.
  intros err_sum X C0 A HA. split.
  - intros [u_err [u_X [u_lX Hp]]].
    unfold in_polyhedron, elliott_halberstam_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 Hp3]; subst.
    inversion Hp3 as [| ? ? H4 _]; subst.
    unfold in_halfspace in H1, H2, H3, H4;
      cbn [hs_normal hs_rhs rdot] in H1, H2, H3, H4.
    nra.
  - intros Hle.
    exists (ln err_sum), (ln X), (ln (ln X)).
    unfold in_polyhedron, elliott_halberstam_polyhedron.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]);
    apply Forall_nil.
Qed.

(** Single pinpoint for Elliott-Halberstam: for every [0 < theta < 1] and [A > 0],
    there exists [C0 > 0] making the polyhedron feasible for all [X >= 2]. *)
Definition elliott_halberstam_pinpoint (err_of : R -> R -> R) : Prop :=
  forall theta A : R, 0 < theta -> theta < 1 -> 0 < A ->
    exists C0 : R, 0 < C0 /\
      forall X : R, 2 <= X -> 0 < err_of theta X ->
        exists u_err u_X u_lX,
          in_polyhedron (elliott_halberstam_polyhedron (err_of theta X) X C0 A)
                        [u_err; u_X; u_lX].

Theorem elliott_halberstam_pinpoint_iff_bound :
  forall err_of : R -> R -> R,
  elliott_halberstam_pinpoint err_of <->
  (forall theta A : R, 0 < theta -> theta < 1 -> 0 < A ->
     exists C0 : R, 0 < C0 /\
       forall X : R, 2 <= X -> 0 < err_of theta X ->
         err_of theta X <= C0 * X / Rpower (ln X) A).
Proof.
  intros err_of. split.
  - intros Hpin theta A Ht0 Ht1 HA.
    destruct (Hpin theta A Ht0 Ht1 HA) as [C0 [HC Hpoly]].
    exists C0. split; [exact HC |].
    intros X HX Herr.
    pose proof (proj1 (elliott_halberstam_polyhedron_feasible_iff
                         (err_of theta X) X C0 A ltac:(lra))
                      (Hpoly X HX Herr)) as Hln.
    assert (HlX : 0 < ln X) by (rewrite <- ln_1; apply ln_increasing; lra).
    rewrite <- (exp_ln (err_of theta X) Herr).
    replace (C0 * X / Rpower (ln X) A)
      with (exp (ln C0 + ln X - A * ln (ln X))).
    + destruct Hln as [Hlt | Heq];
        [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
    + unfold Rminus. rewrite !exp_plus, exp_Ropp, !exp_ln by lra.
      unfold Rpower, Rdiv. ring.
  - intros Hbnd theta A Ht0 Ht1 HA.
    destruct (Hbnd theta A Ht0 Ht1 HA) as [C0 [HC Hle]].
    exists C0. split; [exact HC |].
    intros X HX Herr.
    apply (proj2 (elliott_halberstam_polyhedron_feasible_iff
                    (err_of theta X) X C0 A ltac:(lra))).
    assert (HlX : 0 < ln X) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hrp : 0 < Rpower (ln X) A) by (unfold Rpower; apply exp_pos).
    pose proof (Hle X HX Herr) as Hk.
    assert (Hln : ln (err_of theta X) <= ln (C0 * X / Rpower (ln X) A)).
    { destruct Hk as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]. }
    unfold Rdiv in Hln.
    rewrite ln_mult in Hln by (try (apply Rmult_lt_0_compat; lra); apply Rinv_0_lt_compat; exact Hrp).
    rewrite ln_mult in Hln by lra.
    rewrite (ln_Rinv (Rpower (ln X) A) Hrp) in Hln.
    unfold Rpower in Hln. rewrite ln_exp in Hln. lra.
Qed.

(** Bombieri-Vinogradov level-of-distribution slice ([theta = 1 / 2]). *)
Definition bombieri_vinogradov_slice (err_of : R -> R -> R) : Prop :=
  forall A : R, 0 < A ->
    exists C0 : R, 0 < C0 /\
      forall X : R, 2 <= X -> 0 < err_of (1 / 2) X ->
        err_of (1 / 2) X <= C0 * X / Rpower (ln X) A.

(** Unconditional specialization: [elliott_halberstam_pinpoint] immediately
    discharges the Bombieri-Vinogradov slice at [theta = 1 / 2]. *)
Theorem elliott_halberstam_implies_bv_slice :
  forall err_of : R -> R -> R,
  elliott_halberstam_pinpoint err_of ->
  bombieri_vinogradov_slice err_of.
Proof.
  intros err_of Heh A HA.
  exact (proj1 (elliott_halberstam_pinpoint_iff_bound err_of) Heh (1 / 2) A
               ltac:(lra) ltac:(lra) HA).
Qed.

(** ========================================================================= *)
(** 4-5. LEHMER MAHLER-MEASURE & SCHANUEL CONJECTURES (1D P03e POLYHEDRON)    *)
(** ========================================================================= *)

(** Shared 1D interval polyhedron [[lo, hi]] in variable [u]: [u <= hi /\ lo <= u]. *)
Definition interval_polyhedron_1d (lo hi : R) : list HalfSpace :=
  [ mk_halfspace [1] hi; mk_halfspace [- 1] (- lo) ].

Lemma interval_polyhedron_1d_feasible_iff : forall lo hi : R,
  (exists u, in_polyhedron (interval_polyhedron_1d lo hi) [u]) <-> lo <= hi.
Proof.
  intros lo hi. split.
  - intros [u Hp].
    unfold in_polyhedron, interval_polyhedron_1d in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 _]; subst.
    unfold in_halfspace in H1, H2; cbn [hs_normal hs_rhs rdot] in H1, H2. lra.
  - intros Hle. exists hi.
    unfold in_polyhedron, interval_polyhedron_1d.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]);
    apply Forall_nil.
Qed.

(** Lehmer polyhedron encoding [ln M_0 <= ln M(P)]. *)
Definition lehmer_polyhedron (M_P M_0 : R) : list HalfSpace :=
  interval_polyhedron_1d (ln M_0) (ln M_P).

Theorem lehmer_polyhedron_feasible_iff : forall M_P M_0 : R,
  (exists u_M, in_polyhedron (lehmer_polyhedron M_P M_0) [u_M]) <->
  ln M_0 <= ln M_P.
Proof. intros M_P M_0. apply interval_polyhedron_1d_feasible_iff. Qed.

Definition lehmer_pinpoint (is_non_cyclo : nat -> Prop) (mahler : nat -> R) : Prop :=
  exists M_0 : R, 1 < M_0 /\
    forall P : nat, is_non_cyclo P -> 0 < mahler P ->
      exists u_M, in_polyhedron (lehmer_polyhedron (mahler P) M_0) [u_M].

Theorem lehmer_pinpoint_iff_bound :
  forall (is_non_cyclo : nat -> Prop) (mahler : nat -> R),
  lehmer_pinpoint is_non_cyclo mahler <->
  (exists M_0 : R, 1 < M_0 /\
     forall P : nat, is_non_cyclo P -> 0 < mahler P -> M_0 <= mahler P).
Proof.
  intros is_non_cyclo mahler. split.
  - intros [M_0 [HM0 Hpoly]].
    exists M_0. split; [exact HM0 |].
    intros P Hnc Hpos.
    pose proof (proj1 (lehmer_polyhedron_feasible_iff (mahler P) M_0) (Hpoly P Hnc Hpos)) as Hln.
    rewrite <- (exp_ln M_0 ltac:(lra)), <- (exp_ln (mahler P) Hpos).
    destruct Hln as [Hlt | Heq];
      [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
  - intros [M_0 [HM0 Hle]].
    exists M_0. split; [exact HM0 |].
    intros P Hnc Hpos.
    apply (proj2 (lehmer_polyhedron_feasible_iff (mahler P) M_0)).
    destruct (Hle P Hnc Hpos) as [Hlt | ->];
      [left; apply ln_increasing; lra | right; reflexivity].
Qed.

(** Schanuel polyhedron encoding [INR n <= INR tr_deg]. *)
Definition schanuel_polyhedron (n tr_deg : nat) : list HalfSpace :=
  interval_polyhedron_1d (INR n) (INR tr_deg).

Theorem schanuel_polyhedron_feasible_iff : forall n tr_deg : nat,
  (exists u_td, in_polyhedron (schanuel_polyhedron n tr_deg) [u_td]) <->
  INR n <= INR tr_deg.
Proof. intros n tr_deg. apply interval_polyhedron_1d_feasible_iff. Qed.

Definition schanuel_pinpoint
  (Tuple : Type) (dim_q_lin_indep : Tuple -> nat -> Prop) (tr_deg_of : Tuple -> nat) : Prop :=
  forall (zs : Tuple) (n : nat),
    dim_q_lin_indep zs n ->
    exists u_td, in_polyhedron (schanuel_polyhedron n (tr_deg_of zs)) [u_td].

Theorem schanuel_pinpoint_iff_bound :
  forall (Tuple : Type) (dim_q_lin_indep : Tuple -> nat -> Prop) (tr_deg_of : Tuple -> nat),
  schanuel_pinpoint Tuple dim_q_lin_indep tr_deg_of <->
  (forall (zs : Tuple) (n : nat),
     dim_q_lin_indep zs n -> (n <= tr_deg_of zs)%nat).
Proof.
  intros Tuple dim_q_lin_indep tr_deg_of. split.
  - intros Hpin zs n Hind.
    apply INR_le.
    exact (proj1 (schanuel_polyhedron_feasible_iff n (tr_deg_of zs)) (Hpin zs n Hind)).
  - intros Hle zs n Hind.
    apply (proj2 (schanuel_polyhedron_feasible_iff n (tr_deg_of zs))).
    apply le_INR. exact (Hle zs n Hind).
Qed.

(** ========================================================================= *)
(** 6. COLLATZ (3n + 1) CONJECTURE & SMALL-CASE VERIFICATION                  *)
(** ========================================================================= *)

Definition collatz_step (n : nat) : nat :=
  if Nat.even n then Nat.div2 n else (3 * n + 1)%nat.

Fixpoint collatz_iter (k n : nat) : nat :=
  match k with
  | O => n
  | S k' => collatz_iter k' (collatz_step n)
  end.

Definition collatz_reaches_1 (n : nat) : Prop :=
  exists k : nat, collatz_iter k n = 1%nat.

(** Collatz Conjecture pinpoint: every positive integer [n >= 1] reaches [1]. *)
Definition collatz_pinpoint : Prop :=
  forall n : nat, (1 <= n)%nat -> collatz_reaches_1 n.

(** Unconditional verification that [n = 1, 2, 3, 4, 5, 6, 7, 8] all reach [1]. *)
Theorem collatz_small_cases :
  collatz_reaches_1 1 /\ collatz_reaches_1 2 /\
  collatz_reaches_1 3 /\ collatz_reaches_1 4 /\
  collatz_reaches_1 5 /\ collatz_reaches_1 6 /\
  collatz_reaches_1 7 /\ collatz_reaches_1 8.
Proof.
  repeat split;
    [exists 0%nat | exists 1%nat | exists 7%nat | exists 2%nat |
     exists 5%nat | exists 8%nat | exists 16%nat | exists 3%nat];
    reflexivity.
Qed.

(** ========================================================================= *)
(** 7. POINCARE RICCI-FLOW SUBSTITUTION FOR ELLIOTT-HALBERSTAM, LEHMER,       *)
(**    AND SCHANUEL                                                           *)
(** ========================================================================= *)

Theorem eh_poincare_sub_discharges_bound :
  forall err_sum X C0 A c R0 u_e u_x u_l : R,
  0 <= A ->
  polyhedron_ricci_contracted c R0
    (elliott_halberstam_polyhedron err_sum X C0 A) [u_e; u_x; u_l] ->
  ln err_sum <= ln C0 + ln X - A * ln (ln X).
Proof.
  intros err_sum X C0 A c R0 u_e u_x u_l HA Hrc.
  apply (proj1 (elliott_halberstam_polyhedron_feasible_iff err_sum X C0 A HA)).
  exists u_e, u_x, u_l. exact (ricci_flow_pinches_polyhedron c R0 _ [u_e; u_x; u_l] Hrc).
Qed.

Theorem lehmer_poincare_sub_discharges_bound :
  forall M_P M_0 c R0 u_m : R,
  0 < M_P -> 0 < M_0 ->
  polyhedron_ricci_contracted c R0 (lehmer_polyhedron M_P M_0) [u_m] ->
  M_0 <= M_P.
Proof.
  intros M_P M_0 c R0 u_m HMP HM0 Hrc.
  assert (Hln : ln M_0 <= ln M_P).
  { apply (proj1 (lehmer_polyhedron_feasible_iff M_P M_0)).
    exists u_m. exact (ricci_flow_pinches_polyhedron c R0 _ [u_m] Hrc). }
  rewrite <- (exp_ln M_0 HM0), <- (exp_ln M_P HMP).
  destruct Hln as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

Theorem schanuel_poincare_sub_discharges_bound :
  forall (n tr_deg : nat) (c R0 u_td : R),
  polyhedron_ricci_contracted c R0 (schanuel_polyhedron n tr_deg) [u_td] ->
  (n <= tr_deg)%nat.
Proof.
  intros n tr_deg c R0 u_td Hrc.
  apply INR_le.
  apply (proj1 (schanuel_polyhedron_feasible_iff n tr_deg)).
  exists u_td. exact (ricci_flow_pinches_polyhedron c R0 _ [u_td] Hrc).
Qed.

(** Direct wiring of [P87ae_EulerRamanujanKuttaka] into P116b Classic NT:
    links the prime list [primes_up_to P] to the Ramanujan Cayley-log Euler
    product convergence to [zeta(sg)] AND the signed Kuttaka 2x2 prime-line
    transfer product ([ew_step_mat 1 (- IZR p) = kuttaka_mat_to_R (kuttaka_mat p)]). *)
Theorem classic_nt_prime_euler_ramanujan_kuttaka :
  forall sg Zv,
  1 < sg ->
  c_lim (zeta_partial (sg, 0)) Zv ->
  Un_cv (fun P => exp (log_euler_partial (primes_up_to P) sg)) (fst Zv) /\
  (forall p : Z, ew_step_mat 1 (- IZR p) = kuttaka_mat_to_R (kuttaka_mat p)) /\
  (forall P z,
    mat2_det (prime_line_kuttaka_prod (primes_up_to P)) =
      ((- 1) ^ Z.of_nat (length (primes_up_to P)))%Z /\
    mat2_euler_poly (prime_line_kuttaka_prod (primes_up_to P)) z =
      (1 - mat2_trace (prime_line_kuttaka_prod (primes_up_to P)) * z +
       (- 1) ^ Z.of_nat (length (primes_up_to P)) * z * z)%Z).
Proof.
  intros sg Zv Hsg HZ.
  destruct (euler_product_ramanujan_kuttaka_bridge sg Zv Hsg HZ) as [Hcv [_ Hkut]].
  split; [exact Hcv | split; [exact ew_step_mat_is_kuttaka | exact Hkut]].
Qed.

(** ========================================================================= *)
(** 8. MOVING DAMPED RELAXATION & BLIND FEJER PROJECTION FOR CLASSIC NT       *)
(** ========================================================================= *)

Theorem classic_nt_eh_relax_bridge :
  forall err_sum X C0 A : R,
  0 <= A ->
  ln err_sum <= ln C0 + ln X - A * ln (ln X) ->
  let H := elliott_halberstam_polyhedron err_sum X C0 A in
  exists x_star : list R,
    length x_star = 3%nat /\
    in_polyhedron H x_star /\
    (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 3%nat ->
       Forall (fun hs => forall k : nat,
         hs_defect hs (poly_relax_iter c x_star pt0 k) <=
         pow (1 - c) k * hs_defect hs pt0) H /\
       (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0)
                        (nth i x_star 0))) /\
    (forall hs x, In hs H -> length x = 3%nat ->
       in_halfspace hs (proj_halfspace hs x) /\
       rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
         rvec_norm2 (rvec_sub x x_star) -
         (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs)).
Proof.
  intros err_sum X C0 A HA Hle H.
  destruct (proj2 (elliott_halberstam_polyhedron_feasible_iff err_sum X C0 A HA) Hle)
    as [u_e [u_x [u_l Hp]]].
  exists [u_e; u_x; u_l].
  destruct (polyhedron_relax_and_fejer_universal H [u_e; u_x; u_l] Hp) as [Hrel Hfej].
  split; [reflexivity | split; [exact Hp | split; [exact Hrel |]]].
  intros hs x Hin Hlx.
  assert (Hnrm : length (hs_normal hs) = 3%nat /\ 0 < rdot (hs_normal hs) (hs_normal hs)).
  { unfold H, elliott_halberstam_polyhedron in Hin.
    destruct Hin as [<- | [<- | [<- | [<- | []]]]];
      cbn [hs_normal length rdot]; split; try reflexivity; nra. }
  destruct Hnrm as [Hla Haa].
  apply Hfej; [exact Hin | lia | simpl; lia | exact Haa].
Qed.
