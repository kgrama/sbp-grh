(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87al_Lorenz96PolyhedronPerturbationCore.v — Lorenz-96 (L96) Dynamics,
 *   Half-Space Perturbation, and Single-Step Chebyshev-Mertens Recovery
 *
 *  Proves (zero Admitted, zero custom Axiom, zero Parameter):
 *    1. General N-dimensional cyclic Lorenz-96 dynamics (N >= 4):
 *         dx_i/dt = (x_{i+1} - x_{i-2}) * x_{i-1} - x_i + F
 *       with exact skew-symmetric quadratic advection:
 *         sum_{i=0}^{N-1} x_i * (x_{i+1} - x_{i-2}) * x_{i-1} = 0.
 *    2. Exact L96 energy-dissipation identity and absorbing-ball theorem:
 *         <x, f_L96(F, x)> = -||x||_2^2 + F * sum_i x_i <= -(1/2)||x||_2^2 + (N/2) F^2,
 *       so whenever ||x||_2^2 > N * F^2, energy strictly dissipates (<x, f_L96> < 0),
 *       and x_eq = (F, ..., F) is an exact equilibrium.
 *    3. L96 perturbation of half-space polyhedra (P03e):
 *       - exact half-space margin shift under y |-> y + eps * f_L96(F, x),
 *       - interior stability criterion (preserved feasibility when margins dominate),
 *       - explicit breach witness into the non-convex exterior (P87ak) under chaotic
 *         L96 forcing (e.g. F = 8) + immediate blind orthogonal Fejer recovery
 *         via [proj_halfspace] (P87ad) requiring no prior x_star.
 *    4. Two-sided Chebyshev Theta(X) + Mertens polyhedron (N15) perturbed by 4D L96.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Lia Reals Lra Rseries SeqProp List.
Import ListNotations.
From SBP Require Import
  N15_VonMangoldtLine
  P03e_HalfSpacePolyhedron
  P87ad_HilbertPolyaSpectral
  P87ak_PolyhedronCurvatureOscillation.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERAL N-DIMENSIONAL CYCLIC LORENZ-96 DYNAMICS (N >= 4)               *)
(** ========================================================================= *)

Definition l96_get (N : nat) (x : list R) (i : nat) : R :=
  nth (i mod N) x 0.

Definition l96_adv_coord (N : nat) (x : list R) (i : nat) : R :=
  (l96_get N x (i + 1) - l96_get N x (i + N - 2)) * l96_get N x (i + N - 1).

Definition l96_rhs_coord (N : nat) (F : R) (x : list R) (i : nat) : R :=
  l96_adv_coord N x i - l96_get N x i + F.

Definition l96_adv (N : nat) (x : list R) : list R :=
  map (l96_adv_coord N x) (seq 0 N).

Definition l96_rhs (N : nat) (F : R) (x : list R) : list R :=
  map (l96_rhs_coord N F x) (seq 0 N).

Definition l96_energy2 (N : nat) (x : list R) : R :=
  Rsum_l (map (fun i => l96_get N x i * l96_get N x i) (seq 0 N)).

Definition l96_sum (N : nat) (x : list R) : R :=
  Rsum_l (map (l96_get N x) (seq 0 N)).

Lemma rdot_map_seq : forall (f g : nat -> R) (start len : nat),
  rdot (map f (seq start len)) (map g (seq start len)) =
  Rsum_l (map (fun i => f i * g i) (seq start len)).
Proof.
  intros f g start len. revert start.
  induction len as [| k IH]; intros start; simpl; [reflexivity |].
  rewrite IH; ring.
Qed.

Lemma Rsum_l_cyclic_shift_1 : forall (N : nat) (h : nat -> R),
  (1 <= N)%nat ->
  (forall i, h (i mod N) = h i) ->
  Rsum_l (map (fun i => h (i + 1)%nat) (seq 0 N)) = Rsum_l (map h (seq 0 N)).
Proof.
  intros N h HN Hper.
  destruct N as [| N']; [lia |].
  replace (seq 0 (S N')) with (0%nat :: seq 1 N') at 2 by reflexivity.
  rewrite seq_S_end. cbn [Nat.add].
  rewrite !map_app, !Rsum_l_app; cbn [map Rsum_l].
  assert (Hshift : forall k s,
    Rsum_l (map (fun i => h (i + 1)%nat) (seq s k)) = Rsum_l (map h (seq (S s) k))).
  { clear. induction k as [| k' IH]; intros s; simpl; [reflexivity |].
    replace (s + 1)%nat with (S s) by lia.
    rewrite IH; reflexivity. }
  rewrite Hshift.
  assert (Hwrap : h (N' + 1)%nat = h 0%nat).
  { rewrite <- (Hper (N' + 1)%nat), <- (Hper 0%nat).
    replace (N' + 1)%nat with (S N') by lia.
    rewrite Nat.Div0.mod_same, Nat.Div0.mod_0_l; reflexivity. }
  rewrite Hwrap; ring.
Qed.

(** EXACT SKEW-SYMMETRY OF LORENZ-96 QUADRATIC ADVECTION FOR ALL N >= 4:
    [<x, A_L96(x)> = sum_{i=0}^{N-1} x_i * (x_{i+1} - x_{i-2}) * x_{i-1} = 0]. *)
Theorem l96_advection_energy_conserved : forall (N : nat) (x : list R),
  (4 <= N)%nat ->
  Rsum_l (map (fun i => l96_get N x i * l96_adv_coord N x i) (seq 0 N)) = 0.
Proof.
  intros N x HN.
  set (h := fun i => l96_get N x (i + N - 1) * l96_get N x i * l96_get N x (i + 1)).
  assert (Hper : forall i, h (i mod N) = h i).
  { intro i. unfold h, l96_get.
    assert (H1 : ((i mod N + N - 1) mod N = (i + N - 1) mod N)%nat).
    { replace (i mod N + N - 1)%nat with (i mod N + (N - 1))%nat by lia.
      replace (i + N - 1)%nat with (i + (N - 1))%nat by lia.
      rewrite Nat.Div0.add_mod, Nat.Div0.mod_mod, <- Nat.Div0.add_mod; reflexivity. }
    assert (H2 : ((i mod N) mod N = i mod N)%nat) by apply Nat.Div0.mod_mod.
    assert (H3 : ((i mod N + 1) mod N = (i + 1) mod N)%nat)
      by (rewrite Nat.Div0.add_mod, Nat.Div0.mod_mod, <- Nat.Div0.add_mod; reflexivity).
    rewrite H1, H2, H3; reflexivity. }
  assert (Hterm : forall i,
    l96_get N x i * l96_adv_coord N x i = h i - h (i + N - 1)%nat).
  { intro i. unfold l96_adv_coord, h, l96_get.
    assert (Ha : ((i + N - 1 + N - 1) mod N = (i + N - 2) mod N)%nat).
    { replace (i + N - 1 + N - 1)%nat with ((i + N - 2) + 1 * N)%nat by lia.
      rewrite Nat.Div0.mod_add; reflexivity. }
    assert (Hb : ((i + N - 1 + 1) mod N = i mod N)%nat).
    { replace (i + N - 1 + 1)%nat with (i + 1 * N)%nat by lia.
      rewrite Nat.Div0.mod_add; reflexivity. }
    rewrite Ha, Hb; ring. }
  rewrite (Rsum_l_map_ext _ _ (fun i => h i - h (i + N - 1)%nat) _ (fun i _ => Hterm i)).
  rewrite Rsum_l_map_sub.
  assert (Hsh : Rsum_l (map (fun i => h (i + N - 1)%nat) (seq 0 N)) = Rsum_l (map h (seq 0 N))).
  { rewrite <- (Rsum_l_cyclic_shift_1 N (fun i => h (i + N - 1)%nat) ltac:(lia)).
    - apply Rsum_l_map_ext. intros i _.
      rewrite <- (Hper (i + 1 + N - 1)%nat), <- (Hper i).
      replace (i + 1 + N - 1)%nat with (i + 1 * N)%nat by lia.
      rewrite Nat.Div0.mod_add; reflexivity.
    - intro i. rewrite <- (Hper (i mod N + N - 1)%nat), <- (Hper (i + N - 1)%nat).
      replace (i mod N + N - 1)%nat with (i mod N + (N - 1))%nat by lia.
      replace (i + N - 1)%nat with (i + (N - 1))%nat by lia.
      rewrite Nat.Div0.add_mod, Nat.Div0.mod_mod, <- Nat.Div0.add_mod; reflexivity. }
  rewrite Hsh; ring.
Qed.

(** EXACT LORENZ-96 ENERGY-DISSIPATION IDENTITY:
      [<x, f_L96(F, x)> = -||x||_2^2 + F * sum_i x_i]. *)
Theorem l96_energy_rate_identity : forall (N : nat) (F : R) (x : list R),
  (4 <= N)%nat ->
  Rsum_l (map (fun i => l96_get N x i * l96_rhs_coord N F x i) (seq 0 N)) =
  - l96_energy2 N x + F * l96_sum N x.
Proof.
  intros N F x HN.
  assert (Hsplit :
    Rsum_l (map (fun i => l96_get N x i * l96_rhs_coord N F x i) (seq 0 N)) =
    Rsum_l (map (fun i => l96_get N x i * l96_adv_coord N x i) (seq 0 N)) -
    Rsum_l (map (fun i => l96_get N x i * l96_get N x i) (seq 0 N)) +
    Rsum_l (map (fun i => F * l96_get N x i) (seq 0 N))).
  { rewrite <- Rsum_l_map_sub, <- Rsum_l_map_add.
    apply Rsum_l_map_ext. intros i _; unfold l96_rhs_coord; ring. }
  rewrite Hsplit, (l96_advection_energy_conserved N x HN).
  assert (Hsc : Rsum_l (map (fun i => F * l96_get N x i) (seq 0 N)) = F * l96_sum N x).
  { unfold l96_sum. clear. induction (seq 0 N) as [| a rest IH]; simpl; [ring | rewrite IH; ring]. }
  rewrite Hsc. unfold l96_energy2; ring.
Qed.

(** LORENZ-96 ABSORBING-BALL DISSIPATION THEOREM:
    1. [<x, f_L96(F, x)> <= -(1/2) ||x||_2^2 + (N/2) F^2] for ALL [x], [F].
    2. Outside the absorbing ball [||x||_2^2 > N * F^2], energy strictly decreases:
         [<x, f_L96(F, x)> < 0].
    3. The laminar state [x_eq = repeat F N] is an exact equilibrium:
         [l96_rhs N F (repeat F N) = repeat 0 N]. *)
Theorem l96_absorbing_ball_dissipation : forall (N : nat) (F : R) (x : list R),
  (4 <= N)%nat ->
  Rsum_l (map (fun i => l96_get N x i * l96_rhs_coord N F x i) (seq 0 N)) <=
    - (/ 2) * l96_energy2 N x + (/ 2) * INR N * (F * F) /\
  (INR N * (F * F) < l96_energy2 N x ->
   Rsum_l (map (fun i => l96_get N x i * l96_rhs_coord N F x i) (seq 0 N)) < 0).
Proof.
  intros N F x HN.
  rewrite (l96_energy_rate_identity N F x HN).
  assert (Hyoung : F * l96_sum N x <= (/ 2) * l96_energy2 N x + (/ 2) * INR N * (F * F)).
  { unfold l96_sum, l96_energy2.
    assert (Hsc1 : F * Rsum_l (map (l96_get N x) (seq 0 N)) =
                   Rsum_l (map (fun i => F * l96_get N x i) (seq 0 N))).
    { clear; induction (seq 0 N) as [| a r IH]; simpl; [ring | rewrite Rmult_plus_distr_l, IH; ring]. }
    assert (Hsc2 : (/ 2) * Rsum_l (map (fun i => l96_get N x i * l96_get N x i) (seq 0 N)) +
                   (/ 2) * INR N * (F * F) =
                   Rsum_l (map (fun i => (/ 2) * (l96_get N x i * l96_get N x i) + (/ 2) * (F * F)) (seq 0 N))).
    { rewrite Rsum_l_map_add.
      assert (Ha : Rsum_l (map (fun i => / 2 * (l96_get N x i * l96_get N x i)) (seq 0 N)) =
                   / 2 * Rsum_l (map (fun i => l96_get N x i * l96_get N x i) (seq 0 N))).
      { clear; induction (seq 0 N) as [| a r IH]; simpl; [ring | rewrite Rmult_plus_distr_l, IH; ring]. }
      assert (Hb : Rsum_l (map (fun _ : nat => / 2 * (F * F)) (seq 0 N)) = / 2 * INR N * (F * F)).
      { assert (Hlen : forall l c, Rsum_l (map (fun _ : nat => c) l) = INR (length l) * c).
        { intros l c; induction l as [| a r IHr]; simpl; [ring | rewrite IHr; destruct (length r); simpl; ring]. }
        rewrite Hlen, length_seq; ring. }
      rewrite Ha, Hb; ring. }
    rewrite Hsc1, Hsc2. apply Rsum_l_map_le. intros i _.
    pose proof (Rle_0_sqr (l96_get N x i - F)) as Hsq. unfold Rsqr in Hsq. lra. }
  split; [lra | intro Hout; lra].
Qed.

Theorem l96_laminar_equilibrium : forall (N : nat) (F : R) (i : nat),
  (4 <= N)%nat ->
  l96_rhs_coord N F (repeat F N) i = 0.
Proof.
  intros N F i HN.
  unfold l96_rhs_coord, l96_adv_coord, l96_get.
  assert (Hrep : forall k, (k < N)%nat -> nth k (repeat F N) 0 = F).
  { clear. intros k Hk. revert k Hk. induction N as [| n IH]; intros k Hk; [lia |].
    destruct k as [| k']; simpl; [reflexivity | apply IH; lia]. }
  rewrite !Hrep by (apply Nat.mod_upper_bound; lia). ring.
Qed.

(** ========================================================================= *)
(** 2. L96 PERTURBATION OF HALF-SPACE POLYHEDRA & BLIND FEJER RECOVERY        *)
(** ========================================================================= *)

Definition l96_perturb_vec (N : nat) (F eps : R) (y x_l96 : list R) : list R :=
  rvec_add y (rvec_scale eps (l96_rhs N F x_l96)).

Lemma rdot_vec_add_r : forall a u v,
  length a = length u -> length u = length v ->
  rdot a (rvec_add u v) = rdot a u + rdot a v.
Proof.
  induction a as [| ha ta IH]; intros [| hu tu] [| hv tv] H1 H2;
    simpl in *; try lia; [ring |].
  rewrite IH by lia; ring.
Qed.

Lemma length_l96_rhs : forall N F x,
  length (l96_rhs N F x) = N.
Proof.
  intros N F x. unfold l96_rhs. rewrite length_map, length_seq; reflexivity.
Qed.

(** Exact half-space margin shift under an L96 perturbation [y -> y + eps * f_L96(F, x)]. *)
Theorem l96_halfspace_margin_shift : forall (N : nat) (F eps : R) (H : HalfSpace) (y x_l96 : list R),
  length (hs_normal H) = N ->
  length y = N ->
  rdot (hs_normal H) (l96_perturb_vec N F eps y x_l96) - hs_rhs H =
  (rdot (hs_normal H) y - hs_rhs H) + eps * rdot (hs_normal H) (l96_rhs N F x_l96).
Proof.
  intros N F eps H y x_l96 Ha Hy.
  unfold l96_perturb_vec.
  rewrite rdot_vec_add_r by (try (rewrite rvec_scale_length, length_l96_rhs); lia).
  rewrite rdot_scale_r. ring.
Qed.

(** Controlled interior stability: if [y] satisfies every half-space [H in Hs]
    with slack margin [hs_rhs H - <a, y> >= eps * <a, f_L96(F, x)>], then the
    L96-perturbed state [y + eps * f_L96(F, x)] remains inside [in_polyhedron Hs]. *)
Theorem l96_perturbed_polyhedron_interior_stable :
  forall (N : nat) (F eps : R) (Hs : list HalfSpace) (y x_l96 : list R),
  length y = N ->
  (forall H, In H Hs ->
     length (hs_normal H) = N /\
     eps * rdot (hs_normal H) (l96_rhs N F x_l96) <= hs_rhs H - rdot (hs_normal H) y) ->
  in_polyhedron Hs (l96_perturb_vec N F eps y x_l96).
Proof.
  intros N F eps Hs y x_l96 Hy Hsl.
  unfold in_polyhedron. apply Forall_forall. intros H Hin.
  destruct (Hsl H Hin) as [Hlen Hmarg].
  unfold in_halfspace.
  pose proof (l96_halfspace_margin_shift N F eps H y x_l96 Hlen Hy) as Hsh. lra.
Qed.

(** Chaotic L96 breach + immediate blind orthogonal Fejer recovery:
    whenever an L96 perturbation pushes [y_pert = y + eps * f_L96(F, x)] strictly
    across a half-space face [H in Hs] (into the non-convex exterior of [Hs]),
    applying the blind orthogonal projection [y_rec = proj_halfspace H y_pert]
    (which needs NO prior feasible point [x_star]):
      (1) restores feasibility on [H] ([in_halfspace H y_rec]), AND
      (2) strictly contracts Euclidean distance to EVERY feasible point [x_star]
          of [H] ([rvec_norm2 (rvec_sub y_rec x_star) < rvec_norm2 (rvec_sub y_pert x_star)]). *)
Theorem l96_perturbation_breach_and_fejer_recovery :
  forall (N : nat) (F eps : R) (H : HalfSpace) (y x_l96 : list R),
  length (hs_normal H) = N ->
  length y = N ->
  0 < rdot (hs_normal H) (hs_normal H) ->
  hs_rhs H - rdot (hs_normal H) y < eps * rdot (hs_normal H) (l96_rhs N F x_l96) ->
  let y_pert := l96_perturb_vec N F eps y x_l96 in
  let y_rec  := proj_halfspace H y_pert in
  ~ in_halfspace H y_pert /\
  in_halfspace H y_rec /\
  (forall x_star,
     length x_star = N ->
     in_halfspace H x_star ->
     rvec_norm2 (rvec_sub y_rec x_star) < rvec_norm2 (rvec_sub y_pert x_star)).
Proof.
  intros N F eps H y x_l96 Hlen Hy Hnrm Hbreach y_pert y_rec.
  assert (Hlen_pert : length y_pert = N).
  { unfold y_pert, l96_perturb_vec.
    assert (Hl : forall u v, length u = length v -> length (rvec_add u v) = length u).
    { clear; induction u; intros [| hv tv] H1; simpl in *; try lia; f_equal; apply IHu; lia. }
    rewrite Hl; [exact Hy | rewrite rvec_scale_length, length_l96_rhs; lia]. }
  pose proof (l96_halfspace_margin_shift N F eps H y x_l96 Hlen Hy) as Hsh.
  assert (Hviol : hs_rhs H < rdot (hs_normal H) y_pert) by (fold y_pert in Hsh; lra).
  split; [unfold in_halfspace; lra |].
  split; [apply proj_halfspace_feasible; [lia | exact Hnrm] |].
  intros x_star Hxlen Hxfeas.
  pose proof (proj_halfspace_fejer_monotone H y_pert x_star ltac:(lia) ltac:(lia) Hnrm Hxfeas) as Hfej.
  assert (Hdef_pos : 0 < hs_defect H y_pert).
  { unfold hs_defect, Rmax; destruct Rle_dec; lra. }
  assert (Hdrop : 0 < (hs_defect H y_pert * hs_defect H y_pert) / rdot (hs_normal H) (hs_normal H)).
  { apply Rdiv_lt_0_compat; nra. }
  unfold y_rec; lra.
Qed.

(** ========================================================================= *)
(** 3. TWO-SIDED CHEBYSHEV Theta(X) + MERTENS POLYHEDRON PERTURBED BY 4D L96  *)
(** ========================================================================= *)

(** Two-sided 4D Chebyshev-Mertens polyhedron on [X >= 2]:
      coord 0 : psi(X)   in [(ln 2 / 3) * X,  (2 * ln 2) * X]
      coord 1 : M(X)     in [ln X - 1,        ln X + 2 * ln 2]
      coord 2 : slack_1  in [-(2 * ln 2) * X, (2 * ln 2) * X]
      coord 3 : slack_2  in [-2 * ln 2,       2 * ln 2]
    All 4 coordinates are bounded above AND below (compact 4D box polyhedron). *)
Definition chebyshev_mertens_polyhedron (X : nat) : list HalfSpace :=
  [ mk_halfspace [1; 0; 0; 0]   ((2 * ln 2) * INR X);
    mk_halfspace [-1; 0; 0; 0]  (- ((ln 2 / 3) * INR X));
    mk_halfspace [0; 1; 0; 0]   (ln (INR X) + 2 * ln 2);
    mk_halfspace [0; -1; 0; 0]  (- (ln (INR X) - 1));
    mk_halfspace [0; 0; 1; 0]   ((2 * ln 2) * INR X);
    mk_halfspace [0; 0; -1; 0]  ((2 * ln 2) * INR X);
    mk_halfspace [0; 0; 0; 1]   (2 * ln 2);
    mk_halfspace [0; 0; 0; -1]  (2 * ln 2) ].

Definition chebyshev_mertens_state (X : nat) : list R :=
  [ chebyshev_psi X; mertens_sum X; 0; 0 ].

Theorem chebyshev_mertens_state_in_polyhedron : forall X : nat,
  (2 <= X)%nat ->
  in_polyhedron (chebyshev_mertens_polyhedron X) (chebyshev_mertens_state X).
Proof.
  intros X HX.
  destruct (chebyshev_psi_theta_sandwich X HX) as [Hpsi_lo Hpsi_hi].
  destruct (mertens_first_theorem X ltac:(lia)) as [Hm_lo Hm_hi].
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (HX0 : 0 <= INR X) by apply pos_INR.
  unfold in_polyhedron, chebyshev_mertens_polyhedron, chebyshev_mertens_state, in_halfspace.
  repeat (apply Forall_cons; [simpl; nra |]); apply Forall_nil.
Qed.

(** Explicit chaotic-forcing (F = 8) L96 perturbation of the 4D Chebyshev-Mertens
    polyhedron from a zero-initialized L96 anomaly [x_l96 = [0; 0; 0; 0]]:
      - [l96_rhs 4 8 [0; 0; 0; 0] = [8; 8; 8; 8]] (uniform positive push on all 4 axes),
      - For any step size [eps > (2 * ln 2) * X / 8], the L96 kick breaches the
        coord-2 upper face [H4 := x_2 <= (2 * ln 2) * X] into the non-convex exterior,
      - Blind orthogonal projection [proj_halfspace H4] immediately restores feasibility
        and strictly contracts squared distance to EVERY feasible state [x_star],
        including the true Chebyshev-Mertens state [chebyshev_mertens_state X]! *)
Theorem l96_chaotic_kick_chebyshev_mertens_polyhedron : forall (X : nat) (eps : R),
  (2 <= X)%nat ->
  ((2 * ln 2) * INR X) / 8 < eps ->
  let H_face := mk_halfspace [0; 0; 1; 0] ((2 * ln 2) * INR X) in
  let y0     := chebyshev_mertens_state X in
  let x_l96  := [0; 0; 0; 0] in
  let y_pert := l96_perturb_vec 4 8 eps y0 x_l96 in
  let y_rec  := proj_halfspace H_face y_pert in
  (* 1. True Chebyshev-Mertens state sits inside the compact two-sided Theta(X) polyhedron *)
  in_polyhedron (chebyshev_mertens_polyhedron X) y0 /\
  (* 2. Exact L96 advection energy conservation & absorbing-ball dissipation for all 4D states *)
  (forall x, Rsum_l (map (fun i => l96_get 4 x i * l96_adv_coord 4 x i) (seq 0 4)) = 0) /\
  (forall x, INR 4 * (8 * 8) < l96_energy2 4 x ->
             Rsum_l (map (fun i => l96_get 4 x i * l96_rhs_coord 4 8 x i) (seq 0 4)) < 0) /\
  (* 3. Chaotic F=8 L96 kick breaches H_face into the non-convex exterior *)
  ~ in_halfspace H_face y_pert /\
  (* 4. Blind Fejer projection restores H_face and strictly contracts to true Chebyshev-Mertens state *)
  in_halfspace H_face y_rec /\
  rvec_norm2 (rvec_sub y_rec y0) < rvec_norm2 (rvec_sub y_pert y0).
Proof.
  intros X eps HX Heps H_face y0 x_l96 y_pert y_rec.
  pose proof (chebyshev_mertens_state_in_polyhedron X HX) as Hy0.
  assert (Hlen_a : length (hs_normal H_face) = 4%nat) by reflexivity.
  assert (Hlen_y : length y0 = 4%nat) by reflexivity.
  assert (Hnrm : 0 < rdot (hs_normal H_face) (hs_normal H_face)) by (unfold H_face; simpl; lra).
  assert (Hdot_l96 : rdot (hs_normal H_face) (l96_rhs 4 8 x_l96) = 8).
  { unfold H_face, x_l96, l96_rhs, l96_rhs_coord, l96_adv_coord, l96_get; simpl; ring. }
  assert (Hdot_y0 : rdot (hs_normal H_face) y0 = 0).
  { unfold H_face, y0, chebyshev_mertens_state; simpl; ring. }
  assert (Hbr : hs_rhs H_face - rdot (hs_normal H_face) y0 <
                eps * rdot (hs_normal H_face) (l96_rhs 4 8 x_l96)).
  { rewrite Hdot_y0, Hdot_l96. unfold H_face; simpl; lra. }
  destruct (l96_perturbation_breach_and_fejer_recovery 4 8 eps H_face y0 x_l96
              Hlen_a Hlen_y Hnrm Hbr) as [Hout [Hrec Hfej]].
  assert (Hy0_face : in_halfspace H_face y0).
  { unfold H_face, y0, chebyshev_mertens_state, in_halfspace; simpl.
    assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (HX0 : 0 <= INR X) by apply pos_INR. nra. }
  split; [exact Hy0 |].
  split; [intro x; apply l96_advection_energy_conserved; lia |].
  split; [intros x Hx; apply (proj2 (l96_absorbing_ball_dissipation 4 8 x ltac:(lia))); exact Hx |].
  split; [exact Hout |].
  split; [exact Hrec |].
  apply Hfej; [exact Hlen_y | exact Hy0_face].
Qed.
