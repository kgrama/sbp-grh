(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N28a_AtanhPadeRemainder.v — Pade remainder integrals for artanh(u)/u.
 *
 *  Imports [N09b_RiemannCalculusLine] (FTC, [RiemannInt_ftc]), [N27_RebaseIntegralLine]
 *  ([RiemannInt_congr_le], [derivable_pt_lim_ext_eq], [derivable_pt_lim_affine]) and
 *  [N28_HyperbolicLine] ([sbp_artanh]).
 *
 *  Defines f_k(s) = (1-s^2)^k/(1-us)^(k+1) and J_k = integral of f_k over [-1,1], then proves:
 *    1. J_0 = 2 artanh(u)/u and (u^2/2) J_1 = J_0 - 2          ([pade_J0], [pade_J1_rel]);
 *    2. the three-term integral recurrence for k >= 1          ([pade_J_rec]);
 *    3. 0 <= J_k <= 2 (2^k / (1-u))                            ([pade_J_bounds]).
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith Reals Lra Lia Rseries SeqProp RiemannInt Rderiv.
From SBP Require Import N09b_RiemannCalculusLine N27_RebaseIntegralLine N28_HyperbolicLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. DEFINITIONS AND PRIMITIVE DERIVATIVES                                  *)
(** ========================================================================= *)

(** Integrand f_k(s) = (1-s^2)^k / (1-us)^(k+1). *)
Definition pade_f (u : R) (k : nat) (s : R) : R :=
  (1 - s * s) ^ k / (1 - u * s) ^ (S k).

(** Polynomial factor of the antiderivative. *)
Definition pade_P (u s : R) : R := u / 2 - s + u / 2 * (s * s).

(** Antiderivative F_k(s) = P(s) f_k(s); F_k(+-1) = 0 for k >= 1. *)
Definition pade_F (u : R) (k : nat) (s : R) : R := pade_P u s * pade_f u k s.

(** F_(m+1)' = ((m+2)/2) u^2 f_(m+2) - (2m+3) f_(m+1) + 2(m+1) f_m. *)
Definition pade_rhs (u : R) (m : nat) (s : R) : R :=
  (INR m + 2) / 2 * (u * u) * pade_f u (S (S m)) s
  + (- (2 * INR m + 3)) * pade_f u (S m) s
  + 2 * (INR m + 1) * pade_f u m s.

(** Integrand of the k = 0 certificate: (u^2/2) f_1 - f_0 + 1. *)
Definition pade_psi (u : R) (s : R) : R :=
  (u * u / 2) * pade_f u 1 s + (-1) * pade_f u 0 s + 1 * 1.

Lemma deriv_val_eq : forall (f : R -> R) (x l1 l2 : R),
  derivable_pt_lim f x l1 -> l1 = l2 -> derivable_pt_lim f x l2.
Proof. intros f x l1 l2 H <-. exact H. Qed.

Lemma sq_deriv : forall x, derivable_pt_lim (fun y => 1 - y * y) x (0 - (1 * x + x * 1)).
Proof.
  intro x.
  pose proof (derivable_pt_lim_mult (fun y => y) (fun y => y) x 1 1
                (derivable_pt_lim_id x) (derivable_pt_lim_id x)) as Hsq.
  exact (derivable_pt_lim_minus (fun _ => 1) (fun y => y * y) x 0 (1 * x + x * 1)
           (derivable_pt_lim_const 1 x) Hsq).
Qed.

Lemma lin_deriv : forall u x, derivable_pt_lim (fun y => 1 - u * y) x (- u).
Proof.
  intros u x.
  apply (derivable_pt_lim_ext_eq (fun y => - u * y + 1) (fun y => 1 - u * y)).
  - intro y; simpl; ring.
  - exact (derivable_pt_lim_affine (- u) 1 x).
Qed.

Lemma pow_deriv_S : forall (g : R -> R) (x dg : R) (m : nat),
  derivable_pt_lim g x dg ->
  derivable_pt_lim (fun y => g y ^ S m) x (INR (S m) * g x ^ m * dg).
Proof.
  intros g x dg m Hg. induction m as [| m IH].
  - apply deriv_val_eq with (l1 := dg).
    + apply derivable_pt_lim_ext_eq with (f := g).
      * intro y. cbn [pow]. ring.
      * exact Hg.
    + cbn [pow INR]. ring.
  - apply deriv_val_eq with (l1 := INR (S m) * g x ^ m * dg * g x + g x ^ S m * dg).
    + apply derivable_pt_lim_ext_eq with (f := fun y => g y ^ S m * g y).
      * intro y. change (g y ^ S m * g y = g y ^ S (S m)). cbn [pow]. ring.
      * exact (derivable_pt_lim_mult _ _ x _ _ IH Hg).
    + rewrite (S_INR (S m)). cbn [pow]. ring.
Qed.

Lemma pow_derivable : forall (g : R -> R) (x dg : R) (k : nat),
  derivable_pt_lim g x dg -> derivable_pt (fun y => g y ^ k) x.
Proof.
  intros g x dg [| m] Hg.
  - exists 0. apply derivable_pt_lim_ext_eq with (f := fct_cte 1);
      [intro y; reflexivity | apply derivable_pt_lim_const].
  - exists (INR (S m) * g x ^ m * dg). exact (pow_deriv_S g x dg m Hg).
Qed.

Lemma pade_f_derivable : forall u k x, 0 <= u -> u < 1 -> -1 <= x <= 1 ->
  derivable_pt (pade_f u k) x.
Proof.
  intros u k x Hu0 Hu1 Hx.
  assert (Hwp : 0 < 1 - u * x) by (destruct Hx; nra).
  assert (Hwne : 1 - u * x <> 0) by (intro H; lra).
  destruct (pow_derivable (fun y => 1 - y * y) x _ k (sq_deriv x)) as [l1 H1].
  destruct (pow_derivable (fun y => 1 - u * y) x (- u) (S k) (lin_deriv u x)) as [l2 H2].
  eexists. exact (derivable_pt_lim_div _ _ x l1 l2 H1 H2 (pow_nonzero _ _ Hwne)).
Qed.

Lemma pade_f_cont : forall u k x, 0 <= u -> u < 1 -> -1 <= x <= 1 ->
  continuity_pt (pade_f u k) x.
Proof.
  intros u k x Hu0 Hu1 Hx. apply derivable_continuous_pt.
  apply pade_f_derivable; assumption.
Qed.

Lemma pade_P_deriv : forall u x,
  derivable_pt_lim (fun y => pade_P u y) x (0 - 1 + u / 2 * (1 * x + x * 1)).
Proof.
  intros u x.
  pose proof (derivable_pt_lim_minus (fun _ => u / 2) (fun y => y) x 0 1
                (derivable_pt_lim_const (u / 2) x) (derivable_pt_lim_id x)) as H1.
  pose proof (derivable_pt_lim_scal (fun y => y * y) (u / 2) x (1 * x + x * 1)
                (derivable_pt_lim_mult (fun y => y) (fun y => y) x 1 1
                   (derivable_pt_lim_id x) (derivable_pt_lim_id x))) as H2.
  exact (derivable_pt_lim_plus (fun y => u / 2 - y) (fun y => u / 2 * (y * y)) x
           (0 - 1) (u / 2 * (1 * x + x * 1)) H1 H2).
Qed.

(** ========================================================================= *)
(** 2. ANTIDERIVATIVE CERTIFICATES                                            *)
(** ========================================================================= *)

Lemma pade_F_deriv_S : forall u m x, 0 <= u -> u < 1 -> -1 <= x <= 1 ->
  derivable_pt_lim (pade_F u (S m)) x (pade_rhs u m x).
Proof.
  intros u m x Hu0 Hu1 Hx.
  assert (Hwp : 0 < 1 - u * x) by (destruct Hx; nra).
  assert (Hwne : 1 - u * x <> 0) by (intro H; lra).
  assert (Hwm : (1 - u * x) ^ m <> 0) by (apply pow_nonzero; exact Hwne).
  pose proof (pow_deriv_S (fun y => 1 - y * y) x _ m (sq_deriv x)) as Hn.
  pose proof (pow_deriv_S (fun y => 1 - u * y) x (- u) (S m) (lin_deriv u x)) as Hd.
  pose proof (derivable_pt_lim_div (fun y => (1 - y * y) ^ S m)
                (fun y => (1 - u * y) ^ S (S m)) x _ _ Hn Hd
                (pow_nonzero _ _ Hwne)) as Hf.
  pose proof (derivable_pt_lim_mult (fun y => pade_P u y) (pade_f u (S m)) x _ _
                (pade_P_deriv u x) Hf) as Hm.
  refine (deriv_val_eq _ _ _ _ Hm _).
  unfold pade_rhs, pade_f, pade_P. cbn [pow]. rewrite ?S_INR. unfold Rsqr.
  field.
  split; assumption.
Qed.

Lemma pade_F_deriv_0 : forall u x, 0 <= u -> u < 1 -> -1 <= x <= 1 ->
  derivable_pt_lim (pade_F u 0) x ((u * u / 2) * pade_f u 1 x + (-1) * pade_f u 0 x).
Proof.
  intros u x Hu0 Hu1 Hx.
  assert (Hwp : 0 < 1 - u * x) by (destruct Hx; nra).
  assert (Hwne : 1 - u * x <> 0) by (intro H; lra).
  pose proof (pow_deriv_S (fun y => 1 - u * y) x (- u) 0 (lin_deriv u x)) as Hd.
  pose proof (derivable_pt_lim_div (fun _ => 1) (fun y => (1 - u * y) ^ S 0) x _ _
                (derivable_pt_lim_const 1 x) Hd (pow_nonzero _ _ Hwne)) as Hf0.
  pose proof (derivable_pt_lim_mult (fun y => pade_P u y) (pade_f u 0) x _ _
                (pade_P_deriv u x) Hf0) as Hm.
  refine (deriv_val_eq _ _ _ _ Hm _).
  unfold pade_f, pade_P. cbn [pow]. unfold Rsqr. rewrite INR_1.
  field.
  all: try ring.
  all: try (split; assumption).
  all: try assumption.
Qed.

Lemma pade_F_at_one : forall u m, pade_F u (S m) 1 = 0.
Proof.
  intros u m. unfold pade_F, pade_f.
  replace (1 - 1 * 1) with 0 by ring. cbn [pow]. unfold Rdiv. ring.
Qed.

Lemma pade_F_at_neg_one : forall u m, pade_F u (S m) (-1) = 0.
Proof.
  intros u m. unfold pade_F, pade_f.
  replace (1 - (-1) * (-1)) with 0 by ring. cbn [pow]. unfold Rdiv. ring.
Qed.

Lemma pade_F0_at_one : forall u, 0 <= u -> u < 1 -> pade_F u 0 1 = -1.
Proof.
  intros u Hu0 Hu1. unfold pade_F, pade_f, pade_P.
  assert (H : 1 - u <> 0) by (intro; lra).
  replace (1 - u * 1) with (1 - u) by ring.
  simpl. field.
  all: try ring.
  all: try assumption.
Qed.

Lemma pade_F0_at_neg_one : forall u, 0 <= u -> u < 1 -> pade_F u 0 (-1) = 1.
Proof.
  intros u Hu0 Hu1. unfold pade_F, pade_f, pade_P.
  assert (H : 1 + u <> 0) by (intro; lra).
  replace (1 - u * (-1)) with (1 + u) by ring.
  simpl. field.
  all: try ring.
  all: try assumption.
Qed.

(** ========================================================================= *)
(** 3. INTEGRALS J_k AS RIEMANN INTEGRALS ON [-1,1]                           *)
(** ========================================================================= *)

Definition ri_cont_pr (f : R -> R) (H : forall x, -1 <= x <= 1 -> continuity_pt f x) :
  Riemann_integrable f (-1) 1 :=
  @continuity_implies_RiemannInt f (-1) 1 (ltac:(lra)) H.

Definition pade_pr (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1) (k : nat) :
  Riemann_integrable (pade_f u k) (-1) 1 :=
  ri_cont_pr (pade_f u k) (fun x Hx => pade_f_cont u k x Hu0 Hu1 Hx).

Definition pade_J (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1) (k : nat) : R :=
  RiemannInt (pade_pr u Hu0 Hu1 k).

Lemma const_cont : forall c x, continuity_pt (fun _ => c) x.
Proof.
  intros c x. apply derivable_continuous_pt. exists 0. exact (derivable_pt_lim_const c x).
Qed.

Definition ri_const (c : R) : Riemann_integrable (fun _ => c) (-1) 1 :=
  ri_cont_pr (fun _ => c) (fun x _ => const_cont c x).

Lemma ri_const_val : forall c, RiemannInt (ri_const c) = 2 * c.
Proof.
  intro c. etransitivity; [exact (@RiemannInt_P15 (-1) 1 c (ri_const c)) | ring].
Qed.

Lemma ri_scal_c : forall (f : R -> R) (c : R)
  (pf : Riemann_integrable f (-1) 1) (pcf : Riemann_integrable (fun y => c * f y) (-1) 1),
  RiemannInt pcf = c * RiemannInt pf.
Proof.
  intros f c pf pcf.
  pose proof (@RiemannInt_P13 (fun _ => 0) f (-1) 1 c (ri_const 0) pf
                (@RiemannInt_P10 (fun _ => 0) f (-1) 1 c (ri_const 0) pf)) as E.
  assert (E0 : RiemannInt (ri_const 0) = 0) by (rewrite ri_const_val; ring).
  rewrite (RiemannInt_congr_le (fun y => c * f y)
             (fun x => (fun _ => 0) x + c * f x) (-1) (-1) 1 1 pcf
             (@RiemannInt_P10 (fun _ => 0) f (-1) 1 c (ri_const 0) pf)
             ltac:(lra) eq_refl eq_refl (fun x _ => ltac:(simpl; ring))).
  rewrite E, E0. ring.
Qed.

(** Linear combination of three integrals; the integrand is given pointwise. *)
Lemma ri_lin3 : forall (G f2 f1 f0 : R -> R) (c2 c1 c0 : R)
  (H2 : forall x, -1 <= x <= 1 -> continuity_pt f2 x)
  (H1 : forall x, -1 <= x <= 1 -> continuity_pt f1 x)
  (H0 : forall x, -1 <= x <= 1 -> continuity_pt f0 x)
  (p2 : Riemann_integrable f2 (-1) 1) (p1 : Riemann_integrable f1 (-1) 1)
  (p0 : Riemann_integrable f0 (-1) 1)
  (HG : forall s, G s = c2 * f2 s + c1 * f1 s + c0 * f0 s)
  (pr : Riemann_integrable G (-1) 1),
  RiemannInt pr = c2 * RiemannInt p2 + c1 * RiemannInt p1 + c0 * RiemannInt p0.
Proof.
  intros G f2 f1 f0 c2 c1 c0 H2 H1 H0 p2 p1 p0 HG pr.
  assert (HA : forall x, -1 <= x <= 1 -> continuity_pt (fun s => c2 * f2 s + c1 * f1 s) x).
  { intros x Hx.
    exact (continuity_pt_plus _ _ x (continuity_pt_scal _ c2 x (H2 x Hx))
             (continuity_pt_scal _ c1 x (H1 x Hx))). }
  assert (H2c : forall x, -1 <= x <= 1 -> continuity_pt (fun s => c2 * f2 s) x).
  { intros x Hx. exact (continuity_pt_scal _ c2 x (H2 x Hx)). }
  assert (HG3 : forall x, -1 <= x <= 1 ->
            continuity_pt (fun s => c2 * f2 s + c1 * f1 s + c0 * f0 s) x).
  { intros x Hx.
    exact (continuity_pt_plus _ _ x (HA x Hx) (continuity_pt_scal _ c0 x (H0 x Hx))). }
  pose proof (ri_scal_c f2 c2 p2 (ri_cont_pr _ H2c)) as E2.
  pose proof (@RiemannInt_P13 (fun s => c2 * f2 s) f1 (-1) 1 c1
                (ri_cont_pr _ H2c) p1 (ri_cont_pr _ HA)) as E1.
  pose proof (@RiemannInt_P13 (fun s => c2 * f2 s + c1 * f1 s) f0 (-1) 1 c0
                (ri_cont_pr _ HA) p0 (ri_cont_pr _ HG3)) as E0.
  assert (Econg : RiemannInt pr = RiemannInt (ri_cont_pr _ HG3)).
  { apply (RiemannInt_congr_le G (fun s => c2 * f2 s + c1 * f1 s + c0 * f0 s)
             (-1) (-1) 1 1 pr (ri_cont_pr _ HG3) ltac:(lra) eq_refl eq_refl).
    intros x _. exact (HG x). }
  rewrite Econg, E0, E1, E2. ring.
Qed.

Lemma pade_psi_cont : forall u x, 0 <= u -> u < 1 -> -1 <= x <= 1 ->
  continuity_pt (pade_psi u) x.
Proof.
  intros u x Hu0 Hu1 Hx. unfold pade_psi.
  exact (continuity_pt_plus _ _ x
           (continuity_pt_plus _ _ x
              (continuity_pt_scal _ _ x (pade_f_cont u 1 x Hu0 Hu1 Hx))
              (continuity_pt_scal _ _ x (pade_f_cont u 0 x Hu0 Hu1 Hx)))
           (const_cont (1 * 1) x)).
Qed.

(** ========================================================================= *)
(** 4. J_0, J_1 CLOSED FORMS                                                  *)
(** ========================================================================= *)

Lemma pade_J0 : forall u (Hu0 : 0 <= u) (Hu1 : u < 1), 0 < u ->
  pade_J u Hu0 Hu1 0 = 2 * sbp_artanh u / u.
Proof.
  intros u Hu0 Hu1 Hup. unfold pade_J.
  assert (Hu : u <> 0) by (intro; lra).
  assert (Hc : forall x, -1 <= x <= 1 -> continuity_pt (pade_f u 0) x)
    by (intros x Hx; exact (pade_f_cont u 0 x Hu0 Hu1 Hx)).
  assert (HF : forall x, -1 <= x <= 1 ->
            derivable_pt_lim (fun s => - (1 / u) * ln (1 - u * s)) x (pade_f u 0 x)).
  { intros x Hx.
    assert (Hwp : 0 < 1 - u * x) by (destruct Hx; nra).
    assert (Hwne : 1 - u * x <> 0) by (intro H; lra).
    pose proof (derivable_pt_lim_comp (fun y => 1 - u * y) ln x (- u) (/ (1 - u * x))
                  (lin_deriv u x) (derivable_pt_lim_ln (1 - u * x) Hwp)) as Hl.
    pose proof (derivable_pt_lim_scal (fun y => ln (1 - u * y)) (- (1 / u)) x _ Hl) as Hs.
    refine (deriv_val_eq _ _ _ _ Hs _).
    unfold pade_f. simpl. field.
    all: try ring.
    all: try (split; assumption).
    all: try assumption. }
  rewrite (RiemannInt_ftc (pade_f u 0) (fun s => - (1 / u) * ln (1 - u * s)) (-1) 1
             (pade_pr u Hu0 Hu1 0) (ltac:(lra)) Hc HF).
  replace (1 - u * 1) with (1 - u) by ring.
  replace (1 - u * (-1)) with (1 + u) by ring.
  unfold sbp_artanh.
  assert (Hp1 : 0 < 1 - u) by lra.
  assert (Hp2 : 0 < 1 + u) by lra.
  unfold Rdiv. rewrite ln_mult by (try apply Rinv_0_lt_compat; lra).
  rewrite ln_Rinv by exact Hp1.
  field.
  all: try ring.
  all: try (split; assumption).
  all: try assumption.
Qed.

Lemma pade_J1_rel : forall u (Hu0 : 0 <= u) (Hu1 : u < 1),
  (u * u / 2) * pade_J u Hu0 Hu1 1 + (-1) * pade_J u Hu0 Hu1 0 + 2 = 0.
Proof.
  intros u Hu0 Hu1.
  assert (Hk : forall x, -1 <= x <= 1 -> continuity_pt (fun _ => 1) x)
    by (intros x _; exact (const_cont 1 x)).
  assert (HF : forall x, -1 <= x <= 1 ->
     derivable_pt_lim (fun s => pade_F u 0 s + s) x (pade_psi u x)).
  { intros x Hx.
    pose proof (derivable_pt_lim_plus (pade_F u 0) (fun s => s) x _ 1
                  (pade_F_deriv_0 u x Hu0 Hu1 Hx) (derivable_pt_lim_id x)) as H.
    refine (deriv_val_eq _ _ _ _ H _). unfold pade_psi. ring. }
  pose proof (RiemannInt_ftc (pade_psi u) (fun s => pade_F u 0 s + s) (-1) 1
                (ri_cont_pr (pade_psi u) (fun x Hx => pade_psi_cont u x Hu0 Hu1 Hx))
                (ltac:(lra)) (fun x Hx => pade_psi_cont u x Hu0 Hu1 Hx) HF) as Hftc.
  pose proof (ri_lin3 (pade_psi u) (pade_f u 1) (pade_f u 0) (fun _ => 1)
                (u * u / 2) (-1) 1
                (fun x Hx => pade_f_cont u 1 x Hu0 Hu1 Hx)
                (fun x Hx => pade_f_cont u 0 x Hu0 Hu1 Hx) Hk
                (pade_pr u Hu0 Hu1 1) (pade_pr u Hu0 Hu1 0) (ri_const 1)
                (fun s => eq_refl)
                (ri_cont_pr (pade_psi u) (fun x Hx => pade_psi_cont u x Hu0 Hu1 Hx))) as L.
  rewrite ri_const_val in L.
  rewrite Hftc in L.
  cbn beta in L.
  rewrite (pade_F0_at_one u Hu0 Hu1), (pade_F0_at_neg_one u Hu0 Hu1) in L.
  unfold pade_J. nra.
Qed.

(** ========================================================================= *)
(** 5. THREE-TERM RECURRENCE FOR J_k (k >= 1)                                 *)
(** ========================================================================= *)

Lemma pade_J_rec : forall (u : R) (m : nat) (Hu0 : 0 <= u) (Hu1 : u < 1),
  (INR m + 2) / 2 * (u * u) * pade_J u Hu0 Hu1 (S (S m))
  + (- (2 * INR m + 3)) * pade_J u Hu0 Hu1 (S m)
  + 2 * (INR m + 1) * pade_J u Hu0 Hu1 m = 0.
Proof.
  intros u m Hu0 Hu1.
  assert (HC : forall x, -1 <= x <= 1 -> continuity_pt (pade_rhs u m) x).
  { intros x Hx. unfold pade_rhs.
    exact (continuity_pt_plus _ _ x
             (continuity_pt_plus _ _ x
                (continuity_pt_scal _ _ x (pade_f_cont u (S (S m)) x Hu0 Hu1 Hx))
                (continuity_pt_scal _ _ x (pade_f_cont u (S m) x Hu0 Hu1 Hx)))
             (continuity_pt_scal _ _ x (pade_f_cont u m x Hu0 Hu1 Hx))). }
  assert (HF : forall x, -1 <= x <= 1 ->
     derivable_pt_lim (pade_F u (S m)) x (pade_rhs u m x))
    by (intros x Hx; exact (pade_F_deriv_S u m x Hu0 Hu1 Hx)).
  pose proof (RiemannInt_ftc (pade_rhs u m) (pade_F u (S m)) (-1) 1
                (ri_cont_pr (pade_rhs u m) HC) (ltac:(lra)) HC HF) as Hftc.
  pose proof (ri_lin3 (pade_rhs u m) (pade_f u (S (S m))) (pade_f u (S m)) (pade_f u m)
                ((INR m + 2) / 2 * (u * u)) (- (2 * INR m + 3)) (2 * (INR m + 1))
                (fun x Hx => pade_f_cont u (S (S m)) x Hu0 Hu1 Hx)
                (fun x Hx => pade_f_cont u (S m) x Hu0 Hu1 Hx)
                (fun x Hx => pade_f_cont u m x Hu0 Hu1 Hx)
                (pade_pr u Hu0 Hu1 (S (S m))) (pade_pr u Hu0 Hu1 (S m))
                (pade_pr u Hu0 Hu1 m)
                (fun s => eq_refl)
                (ri_cont_pr (pade_rhs u m) HC)) as L.
  rewrite Hftc, (pade_F_at_one u m), (pade_F_at_neg_one u m) in L.
  unfold pade_J. rewrite <- L. ring.
Qed.

(** ========================================================================= *)
(** 6. BOUNDS: 0 <= J_k <= 2 * (2^k / (1-u))                                  *)
(** ========================================================================= *)

Lemma pow_mul_R : forall a b n, (a * b) ^ n = a ^ n * b ^ n.
Proof.
  intros a b n. induction n as [| n IH]; cbn [pow]; [ring |].
  rewrite IH. ring.
Qed.

Lemma pade_f_nonneg_bound : forall u k s, 0 <= u -> u < 1 -> -1 <= s <= 1 ->
  0 <= pade_f u k s /\ pade_f u k s * (1 - u * s) <= pow 2 k.
Proof.
  intros u k s Hu0 Hu1 Hs.
  assert (Hw : 0 < 1 - u * s) by (destruct Hs; nra).
  assert (Hwne : 1 - u * s <> 0) by (intro H; lra).
  assert (Hg0 : 0 <= 1 - s * s) by (destruct Hs; nra).
  assert (Hg2 : 1 - s * s <= 2 * (1 - u * s)).
  { pose proof (Rle_0_sqr (s - u)) as H. unfold Rsqr in H. nra. }
  assert (Hwk : 0 < (1 - u * s) ^ k) by (apply pow_lt; exact Hw).
  assert (Hwkne : (1 - u * s) ^ k <> 0) by (intro H; lra).
  assert (Hnum : (1 - s * s) ^ k <= pow 2 k * (1 - u * s) ^ k).
  { rewrite <- pow_mul_R. apply pow_incr. split; [exact Hg0 | exact Hg2]. }
  assert (E : pade_f u k s * (1 - u * s) = (1 - s * s) ^ k / (1 - u * s) ^ k).
  { unfold pade_f. cbn [pow]. field.
    all: try ring.
    all: try (split; assumption).
    all: try assumption. }
  assert (Hpos : 0 <= pade_f u k s).
  { unfold pade_f. unfold Rdiv. apply Rmult_le_pos.
    - apply pow_le; exact Hg0.
    - left. apply Rinv_0_lt_compat. apply pow_lt. exact Hw. }
  split; [exact Hpos |].
  rewrite E.
  assert (E2 : (1 - s * s) ^ k / (1 - u * s) ^ k * (1 - u * s) ^ k = (1 - s * s) ^ k)
    by (field; exact Hwkne).
  set (X := (1 - s * s) ^ k / (1 - u * s) ^ k) in *.
  nra.
Qed.

Lemma pade_f_bounds : forall u k s, 0 <= u -> u < 1 -> -1 <= s <= 1 ->
  0 <= pade_f u k s /\ pade_f u k s <= pow 2 k * / (1 - u).
Proof.
  intros u k s Hu0 Hu1 Hs.
  destruct (pade_f_nonneg_bound u k s Hu0 Hu1 Hs) as [Hpos Hkey].
  assert (Hwu : 1 - u <= 1 - u * s) by (destruct Hs; nra).
  assert (Hu' : 1 - u <> 0) by (intro; lra).
  split; [exact Hpos |].
  replace (pade_f u k s) with (pade_f u k s * (1 - u) * / (1 - u))
    by (field; exact Hu').
  apply Rmult_le_compat_r.
  - left. apply Rinv_0_lt_compat. lra.
  - nra.
Qed.

Lemma pade_J_bounds : forall (u : R) (Hu0 : 0 <= u) (Hu1 : u < 1) (k : nat),
  0 <= pade_J u Hu0 Hu1 k /\ pade_J u Hu0 Hu1 k <= 2 * (pow 2 k * / (1 - u)).
Proof.
  intros u Hu0 Hu1 k. unfold pade_J.
  assert (Hin : forall x, -1 < x < 1 -> -1 <= x <= 1)
    by (intros x Hx; split; lra).
  split.
  - pose proof (@RiemannInt_P19 (fun _ => 0) (pade_f u k) (-1) 1
                  (ri_const 0) (pade_pr u Hu0 Hu1 k) (ltac:(lra))
                  (fun x Hx => proj1 (pade_f_bounds u k x Hu0 Hu1 (Hin x Hx)))) as H.
    rewrite ri_const_val in H. lra.
  - pose proof (@RiemannInt_P19 (pade_f u k) (fun _ => pow 2 k * / (1 - u)) (-1) 1
                  (pade_pr u Hu0 Hu1 k) (ri_const (pow 2 k * / (1 - u))) (ltac:(lra))
                  (fun x Hx => proj2 (pade_f_bounds u k x Hu0 Hu1 (Hin x Hx)))) as H.
    rewrite ri_const_val in H. nra.
Qed.
