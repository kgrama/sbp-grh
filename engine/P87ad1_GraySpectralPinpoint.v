(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ad1_GraySpectralPinpoint.v — Poincare S^3 Shell, Discrete Ricci-Flow
 *   Contraction, Self-Adjoint Hilbert-Polya Real-Eigenvalue Theorem, and
 *   N04 Gray-Line Spectral Pinpoint (Sections 1–3, 5a, 6a of P87ad)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith List Reals Lra Lia.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05_ContinuousLine
                        N23_IdeleNormLine N24_ExplicitSpectralLine
                        P00C_Integers P00D_GrayAdder P00R_CylinderEquivalence
                        P00W_HeterodyneSeesaw P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder P03e_HalfSpacePolyhedron
                        P03f_ClosedSurfaceConsolidation
                        P85n1_PrimeAbelCancel P87z1_FiniteWeilSeesaw.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. POINCARE 3-SPHERE S^3 (SU(2) UNIT QUATERNION SHELL)                    *)
(** ========================================================================= *)

Record Quat : Type := mk_quat {
  q0 : R; q1 : R; q2 : R; q3 : R
}.

Definition quat_norm2 (q : Quat) : R :=
  q0 q * q0 q + q1 q * q1 q + q2 q * q2 q + q3 q * q3 q.

Definition on_S3 (q : Quat) : Prop :=
  quat_norm2 q = 1.

Definition quat_conj (q : Quat) : Quat :=
  mk_quat (q0 q) (- q1 q) (- q2 q) (- q3 q).

Definition quat_mul (p q : Quat) : Quat :=
  mk_quat
    (q0 p * q0 q - q1 p * q1 q - q2 p * q2 q - q3 p * q3 q)
    (q0 p * q1 q + q1 p * q0 q + q2 p * q3 q - q3 p * q2 q)
    (q0 p * q2 q - q1 p * q3 q + q2 p * q0 q + q3 p * q1 q)
    (q0 p * q3 q + q1 p * q2 q - q2 p * q1 q + q3 p * q0 q).

(** Euler 4-square norm multiplicativity on [S^3]. *)
Theorem quat_norm2_mul : forall p q : Quat,
  quat_norm2 (quat_mul p q) = quat_norm2 p * quat_norm2 q.
Proof.
  intros [a0 a1 a2 a3] [b0 b1 b2 b3].
  unfold quat_norm2, quat_mul; cbn [q0 q1 q2 q3]; ring.
Qed.

Theorem S3_mul_closed : forall p q : Quat,
  on_S3 p -> on_S3 q -> on_S3 (quat_mul p q).
Proof.
  intros p q Hp Hq. unfold on_S3 in *.
  rewrite quat_norm2_mul, Hp, Hq; ring.
Qed.

Theorem S3_conj_closed : forall q : Quat,
  on_S3 q -> on_S3 (quat_conj q).
Proof.
  intros [a0 a1 a2 a3] Hq. unfold on_S3, quat_norm2, quat_conj in *; cbn [q0 q1 q2 q3] in *.
  lra.
Qed.

Theorem S3_nonzero : forall q : Quat,
  on_S3 q -> 0 < quat_norm2 q.
Proof.
  intros q Hq. unfold on_S3 in Hq; lra.
Qed.

(** ========================================================================= *)
(** 2. DISCRETE RICCI-FLOW RADIAL-SHELL CONTRACTION                           *)
(** ========================================================================= *)

Definition ricci_flow_iter (c R0 : R) (k : nat) : R :=
  pow (1 - c) k * R0.

Theorem ricci_flow_contracts : forall c R0 k,
  0 < c -> c < 1 -> 0 <= R0 ->
  0 <= ricci_flow_iter c R0 (S k) /\
  ricci_flow_iter c R0 (S k) <= ricci_flow_iter c R0 k /\
  ricci_flow_iter c R0 k <= R0.
Proof.
  intros c R0 k Hc0 Hc1 HR0.
  assert (Hpow_range : forall n, 0 <= pow (1 - c) n /\ pow (1 - c) n <= 1).
  { induction n as [| m [Hp0 Hp1]]; cbn [pow]; [lra | split; nra]. }
  destruct (Hpow_range k) as [Hk0 Hk1].
  unfold ricci_flow_iter; cbn [pow].
  assert (Hp : 0 <= pow (1 - c) k * R0) by nra.
  repeat split; nra.
Qed.

Theorem ricci_flow_exp_decay : forall c R0 k,
  0 < c -> c < 1 -> 0 <= R0 ->
  ricci_flow_iter c R0 k <= exp (- c * INR k) * R0.
Proof.
  intros c R0 k Hc0 Hc1 HR0. unfold ricci_flow_iter.
  apply Rmult_le_compat_r; [exact HR0 |].
  induction k as [| m IH].
  - cbn [pow INR]. rewrite Rmult_0_r, exp_0; lra.
  - cbn [pow]. rewrite S_INR.
    replace (- c * (INR m + 1)) with (- c + - c * INR m) by ring.
    rewrite exp_plus.
    pose proof (exp_ineq1_le (- c)) as He1.
    assert (Hm0 : 0 <= pow (1 - c) m).
    { clear - Hc0 Hc1. induction m as [| j IHj]; cbn [pow]; [lra | nra]. }
    apply Rmult_le_compat; [lra | exact Hm0 | lra | exact IH].
Qed.

(** ========================================================================= *)
(** 3. SELF-ADJOINT HILBERT-POLYA REAL-EIGENVALUE THEOREM ON P00W             *)
(** ========================================================================= *)

Definition c_inner_sum {A : Type} (xs : list A) (f g : A -> C) : C :=
  (inner_sum xs (fun x => fst (f x)) (fun x => fst (g x)) +
   inner_sum xs (fun x => snd (f x)) (fun x => snd (g x)),
   inner_sum xs (fun x => snd (f x)) (fun x => fst (g x)) -
   inner_sum xs (fun x => fst (f x)) (fun x => snd (g x))).

Definition is_hermitian {A : Type} (xs : list A) (H : (A -> C) -> (A -> C)) : Prop :=
  forall f g : A -> C, c_inner_sum xs (H f) g = c_inner_sum xs f (H g).

Theorem c_inner_self_real : forall {A : Type} (xs : list A) (f : A -> C),
  0 <= fst (c_inner_sum xs f f) /\ snd (c_inner_sum xs f f) = 0.
Proof.
  intros A xs f. unfold c_inner_sum; cbn [fst snd]. split.
  - pose proof (inner_sum_self_nonneg xs (fun x => fst (f x))).
    pose proof (inner_sum_self_nonneg xs (fun x => snd (f x))). lra.
  - rewrite (inner_sum_sym xs (fun x => snd (f x)) (fun x => fst (f x))). ring.
Qed.

Lemma c_inner_scale_l : forall {A : Type} (xs : list A) (lam : C) (f g : A -> C),
  c_inner_sum xs (fun x => c_mul lam (f x)) g = c_mul lam (c_inner_sum xs f g).
Proof.
  intros A xs [lr li] f g. unfold c_inner_sum, c_mul; cbn [fst snd].
  apply injective_projections; cbn [fst snd].
  - induction xs as [| x rest IH]; simpl; [ring |].
    destruct (f x) as [fr fi], (g x) as [gr gi]; cbn [fst snd] in *; lra.
  - induction xs as [| x rest IH]; simpl; [ring |].
    destruct (f x) as [fr fi], (g x) as [gr gi]; cbn [fst snd] in *; lra.
Qed.

Lemma c_inner_scale_r : forall {A : Type} (xs : list A) (lam : C) (f g : A -> C),
  c_inner_sum xs f (fun x => c_mul lam (g x)) = c_mul (fst lam, - snd lam) (c_inner_sum xs f g).
Proof.
  intros A xs [lr li] f g. unfold c_inner_sum, c_mul; cbn [fst snd].
  apply injective_projections; cbn [fst snd].
  - induction xs as [| x rest IH]; simpl; [ring |].
    destruct (f x) as [fr fi], (g x) as [gr gi]; cbn [fst snd] in *; lra.
  - induction xs as [| x rest IH]; simpl; [ring |].
    destruct (f x) as [fr fi], (g x) as [gr gi]; cbn [fst snd] in *; lra.
Qed.

(** Hilbert-Polya Spectral Theorem: every eigenvalue [lam] of a Hermitian
    operator [H] on a nonzero eigenstate [f] has [snd lam = 0] (purely real!),
    placing the corresponding spectral zero [s = (u_sign_mirror, fst lam)]
    identically on the SBP critical-line mirror [1/2]. *)
Theorem hilbert_polya_self_adj_eigenvalue_real :
  forall {A : Type} (xs : list A) (H : (A -> C) -> (A -> C)) (f : A -> C) (lam : C),
  is_hermitian xs H ->
  (forall x, H f x = c_mul lam (f x)) ->
  0 < fst (c_inner_sum xs f f) ->
  snd lam = 0 /\
  fst (u_sign_mirror, fst lam) = u_sign_mirror /\
  u_not_sign (fst (u_sign_mirror, fst lam)) = fst (u_sign_mirror, fst lam).
Proof.
  intros A xs H f lam Hherm Heig Hnorm.
  assert (Hext_l : c_inner_sum xs (H f) f = c_inner_sum xs (fun x => c_mul lam (f x)) f).
  { unfold c_inner_sum.
    assert (H1 : forall u v, (forall x, u x = v x) -> forall w, inner_sum xs u w = inner_sum xs v w).
    { intros u v Huv w. clear - Huv. induction xs as [| x rest IH]; simpl; [reflexivity | rewrite Huv, IH; reflexivity]. }
    rewrite !(H1 (fun x => fst (H f x)) (fun x => fst (c_mul lam (f x))) (fun x => f_equal fst (Heig x))).
    rewrite !(H1 (fun x => snd (H f x)) (fun x => snd (c_mul lam (f x))) (fun x => f_equal snd (Heig x))).
    reflexivity. }
  assert (Hext_r : c_inner_sum xs f (H f) = c_inner_sum xs f (fun x => c_mul lam (f x))).
  { unfold c_inner_sum.
    assert (H1 : forall u v, (forall x, u x = v x) -> forall w, inner_sum xs w u = inner_sum xs w v).
    { intros u v Huv w. clear - Huv. induction xs as [| x rest IH]; simpl; [reflexivity | rewrite Huv, IH; reflexivity]. }
    rewrite !(H1 (fun x => fst (H f x)) (fun x => fst (c_mul lam (f x))) (fun x => f_equal fst (Heig x))).
    rewrite !(H1 (fun x => snd (H f x)) (fun x => snd (c_mul lam (f x))) (fun x => f_equal snd (Heig x))).
    reflexivity. }
  pose proof (Hherm f f) as Heq.
  rewrite Hext_l, Hext_r, c_inner_scale_l, c_inner_scale_r in Heq.
  destruct (c_inner_self_real xs f) as [_ Hsnd0].
  assert (Him : snd (c_mul lam (c_inner_sum xs f f)) =
                snd (c_mul (fst lam, - snd lam) (c_inner_sum xs f f)))
    by (rewrite Heq; reflexivity).
  unfold c_mul in Him; cbn [fst snd] in Him.
  rewrite Hsnd0 in Him.
  split; [nra | split; [reflexivity | cbn [fst]; unfold u_not_sign, u_sign_mirror; lra]].
Qed.


(** ========================================================================= *)
(** 5. N04 GRAY-LINE SPECTRAL MIRROR & SINGLE-POINT GRH PINPOINT              *)
(** ========================================================================= *)

(** The 1-bit MSB flip [not_msb W] from [N04_GrayLine] acts as an exact
    involution on the Gray-coded number line, realizing [not_sign W] via
    [gray_not_sign_is_msb_flip]. *)
Definition gray_mirror_op (W : Z) (f : Z -> C) (g : Z) : C :=
  f (not_msb W g).

Lemma not_msb_involutive : forall W g,
  not_msb W (not_msb W g) = g.
Proof.
  intros W g. unfold not_msb.
  rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
Qed.

Theorem gray_mirror_op_involutive : forall W f g,
  gray_mirror_op W (gray_mirror_op W f) g = f g.
Proof.
  intros W f g. unfold gray_mirror_op.
  rewrite not_msb_involutive. reflexivity.
Qed.

Theorem gray_mirror_is_sign_mirror : forall W f x,
  (1 <= W)%Z -> (0 <= x < 2 ^ W)%Z ->
  gray_mirror_op W f (gray_encode x) = f (gray_encode (not_sign W x)).
Proof.
  intros W f x HW Hx. unfold gray_mirror_op.
  rewrite (gray_not_sign_is_msb_flip W x HW Hx). reflexivity.
Qed.

(** Mirror-paired Gray grid: [gs] concatenated with its 1-bit MSB mirror image. *)
Definition gray_mirror_grid (W : Z) (gs : list Z) : list Z :=
  gs ++ map (not_msb W) gs.

Lemma inner_sum_app : forall {A : Type} (xs ys : list A) (u v : A -> R),
  inner_sum (xs ++ ys) u v = inner_sum xs u v + inner_sum ys u v.
Proof.
  intros A xs ys u v. induction xs as [| x rest IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma inner_sum_map : forall {A B : Type} (h : A -> B) (xs : list A) (u v : B -> R),
  inner_sum (map h xs) u v = inner_sum xs (fun x => u (h x)) (fun x => v (h x)).
Proof.
  intros A B h xs u v. induction xs as [| x rest IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma inner_sum_gray_mirror_swap : forall W gs (u v : Z -> R),
  inner_sum (gray_mirror_grid W gs) (fun g => u (not_msb W g)) v =
  inner_sum (gray_mirror_grid W gs) u (fun g => v (not_msb W g)).
Proof.
  intros W gs u v. unfold gray_mirror_grid.
  rewrite !inner_sum_app, !inner_sum_map.
  assert (Hext1 : inner_sum gs (fun x => u (not_msb W (not_msb W x))) (fun x => v (not_msb W x)) =
                  inner_sum gs u (fun x => v (not_msb W x))).
  { induction gs as [| g rest IH]; simpl; [reflexivity | rewrite not_msb_involutive, IH; reflexivity]. }
  assert (Hext2 : inner_sum gs (fun x => u (not_msb W x)) (fun x => v (not_msb W (not_msb W x))) =
                  inner_sum gs (fun x => u (not_msb W x)) v).
  { clear Hext1. induction gs as [| g rest IH]; simpl; [reflexivity | rewrite not_msb_involutive, IH; reflexivity]. }
  rewrite Hext1, Hext2. ring.
Qed.

(** Unconditional: the [N04_GrayLine] 1-bit MSB mirror operator is Hermitian
    (self-adjoint) on every mirror-paired Gray grid. *)
Theorem gray_mirror_op_hermitian : forall W gs,
  is_hermitian (gray_mirror_grid W gs) (gray_mirror_op W).
Proof.
  intros W gs f g.
  unfold c_inner_sum, gray_mirror_op.
  f_equal.
  - rewrite (inner_sum_gray_mirror_swap W gs (fun x => fst (f x)) (fun x => fst (g x))).
    rewrite (inner_sum_gray_mirror_swap W gs (fun x => snd (f x)) (fun x => snd (g x))).
    reflexivity.
  - rewrite (inner_sum_gray_mirror_swap W gs (fun x => snd (f x)) (fun x => fst (g x))).
    rewrite (inner_sum_gray_mirror_swap W gs (fun x => fst (f x)) (fun x => snd (g x))).
    reflexivity.
Qed.

(** Spectral mode envelope for eigenvalues [lam_k]: the spectral zero
    [rho_k = 1/2 + i * lam_k] has real part [u_sign_mirror - snd lam_k],
    contributing [|w_k| * X^(Re(rho_k) - 1)]. *)
Fixpoint spectral_mode_envelope (X : nat) (modes : list ((Z -> C) * C * R)) : R :=
  match modes with
  | [] => 0
  | (_, lam, w) :: rest =>
      Rabs w * exp ((u_sign_mirror - snd lam - 1) * ln (INR X)) +
      spectral_mode_envelope X rest
  end.

Fixpoint spectral_weight_sum (modes : list ((Z -> C) * C * R)) : R :=
  match modes with
  | [] => 0
  | (_, _, w) :: rest => Rabs w + spectral_weight_sum rest
  end.

Lemma spectral_weight_sum_nonneg : forall modes,
  0 <= spectral_weight_sum modes.
Proof.
  induction modes as [| [[f lam] w] rest IH]; simpl; [lra |].
  pose proof (Rabs_pos w). lra.
Qed.

(** Unconditional: if [H] is Hermitian on [xs] and every mode in [modes] is a
    nonzero eigenmode of [H], then every [snd lam = 0] and the spectral mode
    envelope collapses identically to [spectral_weight_sum modes * X^(-1/2)]. *)
Theorem hermitian_modes_collapse_to_half_decay :
  forall (xs : list Z) (H : (Z -> C) -> (Z -> C))
         (modes : list ((Z -> C) * C * R)) (X : nat),
  is_hermitian xs H ->
  Forall (fun m => let '(f, lam, _) := m in
    (forall g, H f g = c_mul lam (f g)) /\
    0 < fst (c_inner_sum xs f f)) modes ->
  spectral_mode_envelope X modes =
    spectral_weight_sum modes * exp ((- 1 / 2) * ln (INR X)).
Proof.
  intros xs H modes X Hherm Hall.
  induction modes as [| [[f lam] w] rest IH]; simpl; [ring |].
  inversion Hall as [| ? ? Hhd Hrest]; subst.
  destruct Hhd as [Heig Hnorm].
  destruct (hilbert_polya_self_adj_eigenvalue_real xs H f lam Hherm Heig Hnorm) as [Hre _].
  rewrite Hre, (IH Hrest).
  unfold u_sign_mirror.
  replace (1 / 2 - 0 - 1) with (- 1 / 2) by field.
  ring.
Qed.

(** THE SINGLE UNPROVEN SURFACE POINT FOR GRH:
    a Hermitian operator [H] on a mirror-paired [N04_GrayLine] grid whose
    eigenmodes carry the explicit-formula envelope of [prime_remainder]. *)
Definition grh_gray_spectral_pinpoint (d : Z) (q : nat) (phi_q c_q : R) : Prop :=
  exists (W : Z) (gs : list Z) (H : (Z -> C) -> (Z -> C))
         (modes : list ((Z -> C) * C * R)),
    (1 <= W)%Z /\
    is_hermitian (gray_mirror_grid W gs) H /\
    Forall (fun m => let '(f, lam, _) := m in
      (forall g, H f g = c_mul lam (f g)) /\
      0 < fst (c_inner_sum (gray_mirror_grid W gs) f f)) modes /\
    (forall X, (1 <= X)%nat ->
      prime_remainder d q X phi_q c_q <= spectral_mode_envelope X modes).


(** ========================================================================= *)
(** 6. POINCARE S^3 RICCI-FLOW PINPOINT (PUTTING POINCARE ON THE POINT)       *)
(** ========================================================================= *)

(** Unconditional Archimedean pinch: any real defect [d] bounded by every
    iterate of discrete Ricci-flow contraction [ricci_flow_iter c R0 k]
    (with [0 < c < 1] and [0 <= R0]) is forced to be IDENTICALLY ZERO. *)
Theorem ricci_flow_pinches_defect_to_zero :
  forall c R0 d : R,
  0 < c -> c < 1 -> 0 <= R0 ->
  (forall k : nat, Rabs d <= ricci_flow_iter c R0 k) ->
  d = 0.
Proof.
  intros c R0 d Hc0 Hc1 HR0 Hbound.
  destruct (Req_dec d 0) as [-> | Hnz]; [reflexivity |].
  exfalso.
  set (ad := Rabs d).
  assert (Had : 0 < ad) by (unfold ad; apply Rabs_pos_lt; exact Hnz).
  destruct HR0 as [HR0_pos | <-].
  - set (M := R0 / (c * ad)).
    set (k := Z.to_nat (Z.max 1 (up M))).
    assert (Hk : M < INR k).
    { unfold k. rewrite INR_IZR_INZ, Z2Nat.id by lia.
      pose proof (archimed M) as [Hup _].
      apply Rlt_le_trans with (IZR (up M)); [exact Hup | apply IZR_le; lia]. }
    pose proof (Hbound k) as Hle.
    pose proof (ricci_flow_exp_decay c R0 k ltac:(lra) ltac:(lra) ltac:(lra)) as Hdec.
    assert (Hexp_bound : ad <= exp (- c * INR k) * R0) by (unfold ad; lra).
    assert (Hpos_arg : 0 < c * INR k).
    { assert (Hk1 : 1 <= INR k).
      { unfold k. replace 1 with (INR 1) by reflexivity. apply le_INR. lia. }
      nra. }
    pose proof (exp_ineq1 (c * INR k) ltac:(lra)) as Hineq.
    assert (Hgt : R0 / ad < exp (c * INR k)).
    { assert (HM : R0 / ad = c * M) by (unfold M; field; lra).
      nra. }
    assert (Hmul : ad * exp (c * INR k) <= R0).
    { pose proof (Rmult_le_compat_r (exp (c * INR k)) ad (exp (- c * INR k) * R0)
                    ltac:(left; apply exp_pos) Hexp_bound) as Hm.
      replace (exp (- c * INR k) * R0 * exp (c * INR k))
        with ((exp (- c * INR k) * exp (c * INR k)) * R0) in Hm by ring.
      rewrite <- exp_plus in Hm.
      replace (- c * INR k + c * INR k) with 0 in Hm by ring.
      rewrite exp_0, Rmult_1_l in Hm. exact Hm. }
    assert (Hlt : R0 < ad * exp (c * INR k)).
    { pose proof (Rmult_lt_compat_l ad (R0 / ad) (exp (c * INR k)) Had Hgt) as Hm.
      replace (ad * (R0 / ad)) with R0 in Hm by (field; lra). exact Hm. }
    lra.
  - pose proof (Hbound 0%nat) as H0.
    unfold ricci_flow_iter in H0; simpl in H0.
    unfold ad in Had. lra.
Qed.

(** Poincare S^3 + Ricci-flow pinpoint: every spectral mode carries a unit
    quaternion [q \in S^3] (norm-preserving gauge phase) and its off-line
    defect [snd lam] is contracted by discrete Ricci flow [ricci_flow_iter c R0 k]
    for all [k], while the mode envelope bounds [prime_remainder]. *)
Definition grh_poincare_gray_pinpoint (d : Z) (q : nat) (phi_q c_q : R) : Prop :=
  exists (c R0 : R) (modes : list ((Z -> C) * C * R * Quat)),
    0 < c /\ c < 1 /\ 0 <= R0 /\
    Forall (fun m => let '(_, lam, _, qk) := m in
      on_S3 qk /\
      (forall k : nat, Rabs (snd lam) <= ricci_flow_iter c R0 k)) modes /\
    (forall X, (1 <= X)%nat ->
      prime_remainder d q X phi_q c_q <=
      spectral_mode_envelope X (map (fun m => let '(f, lam, w, _) := m in (f, lam, w)) modes)).


(** Unconditional subsumption: the static Hermitian Gray-line pinpoint is the
    [R0 = 0], [q_k = (1, 0, 0, 0) \in S^3] fixed point of the Poincare S^3
    Ricci-flow pinpoint. *)
Theorem gray_hermitian_implies_poincare_pinpoint :
  forall d q phi_q c_q,
  grh_gray_spectral_pinpoint d q phi_q c_q ->
  grh_poincare_gray_pinpoint d q phi_q c_q.
Proof.
  intros d q phi_q c_q [W [gs [H [modes [HW [Hherm [Hall Henv]]]]]]].
  set (q1 := mk_quat 1 0 0 0).
  exists (1 / 2), 0, (map (fun m => (m, q1)) modes).
  repeat split; try lra.
  - clear Henv. induction modes as [| [[f lam] w] rest IH]; simpl; [constructor |].
    inversion Hall as [| ? ? Hhd Hrest]; subst.
    destruct Hhd as [Heig Hnorm].
    constructor.
    + split.
      * unfold on_S3, quat_norm2, q1; simpl; ring.
      * intro k.
        destruct (hilbert_polya_self_adj_eigenvalue_real
                    (gray_mirror_grid W gs) H f lam Hherm Heig Hnorm) as [Hs0 _].
        rewrite Hs0, Rabs_R0. unfold ricci_flow_iter. lra.
    + exact (IH Hrest).
  - intros X HX.
    replace (map (fun m : (Z -> C) * C * R * Quat => let '(f, lam, w, _) := m in (f, lam, w))
                 (map (fun m : (Z -> C) * C * R => (m, q1)) modes))
      with modes.
    + exact (Henv X HX).
    + clear. induction modes as [| [[f lam] w] rest IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

