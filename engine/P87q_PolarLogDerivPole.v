(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87q_PolarLogDerivPole.v — Polar Cylinder Log-Derivative `z'/z = (rho', theta')`
    and Pole-at-Zero Criterion on `P00R_CylinderEquivalence`
    (P87 composed analysis series).

    Singular cylinder-native proof of the log-derivative / pole-at-zero bridge
    (zero complex branch cuts, pure `sin`/`cos` on `P00R.cyl_finite`):
      1. `polar_cyl_deriv`: along any differentiable polar cylinder path
         `z u := cyl_decode (cyl_finite (rho u) (theta u))`,
           `z'(u) = c_mul (rho' u, theta' u) (z u)`.
      2. `polar_log_deriv_exact`: since `z u <> c_zero` (`P00R.cyl_zero_neq_finite`),
           `c_mul (z' u) (c_inv (z u)) = (rho' u, theta' u)`.
      3. `polar_bounded_log_deriv_no_zero`: if `0 <= M` and `rho'(u) <= M` on
         `(a, b]`, then `0 < exp (rho b - M * (b - a)) <= c_abs (z u)` for all
         `u in (a, b]` (uniformly bounded away from the `.zero` sentinel!).
      4. `polar_zero_forces_log_deriv_pole`: contrapositive — approaching
         `cyl_zero` as `u -> a+` forces `rho' = Re(z'/z)` to be unbounded above
         on `(a, b]`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet.

Open Scope R_scope.

(** 1. Exact derivative of a polar cylinder path `z u = (exp (rho u) * cos (theta u), exp (rho u) * sin (theta u))`. *)
Theorem polar_cyl_deriv : forall (rho theta : R -> R) x dr dt,
  derivable_pt_lim rho x dr ->
  derivable_pt_lim theta x dt ->
  let z := fun u => cyl_decode (cyl_finite (rho u) (theta u)) in
  derivable_pt_lim (fun u => fst (z u)) x (fst (c_mul (dr, dt) (z x))) /\
  derivable_pt_lim (fun u => snd (z u)) x (snd (c_mul (dr, dt) (z x))).
Proof.
  intros rho theta x dr dt Hrho Hth z.
  assert (Hre_eq : forall u, fst (z u) = exp (rho u) * cos (theta u)).
  { intros u; unfold z, cyl_decode; cbn [fst]; exact (proj1 (ccx_0_1_eval (rho u) (theta u))). }
  assert (Him_eq : forall u, snd (z u) = exp (rho u) * sin (theta u)).
  { intros u; unfold z, cyl_decode; cbn [snd]; exact (proj2 (ccx_0_1_eval (rho u) (theta u))). }
  assert (Hexp : derivable_pt_lim (fun u => exp (rho u)) x (exp (rho x) * dr))
    by (apply (derivable_pt_lim_comp rho exp x dr (exp (rho x))); [exact Hrho | apply derivable_pt_lim_exp]).
  assert (Hcos : derivable_pt_lim (fun u => cos (theta u)) x (- sin (theta x) * dt))
    by (apply (derivable_pt_lim_comp theta cos x dt (- sin (theta x))); [exact Hth | apply derivable_pt_lim_cos]).
  assert (Hsin : derivable_pt_lim (fun u => sin (theta u)) x (cos (theta x) * dt))
    by (apply (derivable_pt_lim_comp theta sin x dt (cos (theta x))); [exact Hth | apply derivable_pt_lim_sin]).
  split.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hcos).
    intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    rewrite !Hre_eq.
    replace (fst (c_mul (dr, dt) (z x)))
      with (exp (rho x) * dr * cos (theta x) + exp (rho x) * (- sin (theta x) * dt))
      by (unfold c_mul; cbn [fst snd]; rewrite Hre_eq, Him_eq; ring).
    apply Hdel; assumption.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hsin).
    intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    rewrite !Him_eq.
    replace (snd (c_mul (dr, dt) (z x)))
      with (exp (rho x) * dr * sin (theta x) + exp (rho x) * (cos (theta x) * dt))
      by (unfold c_mul; cbn [fst snd]; rewrite Hre_eq, Him_eq; ring).
    apply Hdel; assumption.
Qed.

(** 2. Exact polar log-derivative: `z'(x) / z(x) = (rho'(x), theta'(x))` (no branch cuts!). *)
Theorem polar_log_deriv_exact : forall r t dr dt,
  let z := cyl_decode (cyl_finite r t) in
  c_mul (c_mul (dr, dt) z) (c_inv z) = (dr, dt).
Proof.
  intros r t dr dt z.
  assert (Hnz : z <> c_zero).
  { intros H0; exact (cyl_zero_neq_finite r t (eq_sym H0)). }
  assert (Hassoc : c_mul (c_mul (dr, dt) z) (c_inv z) = c_mul (dr, dt) (c_mul z (c_inv z))).
  { destruct z as [a b], (c_inv (a, b)) as [c d]; unfold c_mul; simpl; f_equal; ring. }
  rewrite Hassoc, c_mul_inv_r by exact Hnz.
  unfold c_mul, c_one; simpl; f_equal; ring.
Qed.

(** 3. Bounded real log-derivative `rho' <= M` (`0 <= M`) prevents approaching `cyl_zero`. *)
Theorem polar_bounded_log_deriv_no_zero : forall (rho theta drho : R -> R) a b M,
  a < b -> 0 <= M ->
  (forall u, a < u <= b -> derivable_pt_lim rho u (drho u)) ->
  (forall u, a < u <= b -> drho u <= M) ->
  forall u, a < u <= b ->
    0 < exp (rho b - M * (b - a)) /\
    exp (rho b - M * (b - a)) <= c_abs (cyl_decode (cyl_finite (rho u) (theta u))).
Proof.
  intros rho theta drho a b M Hab HM Hderiv Hbd u [Hu1 Hu2].
  split; [apply exp_pos |].
  change (cyl_decode (cyl_finite (rho u) (theta u))) with (c_exp_cyl (rho u) (theta u)).
  rewrite c_exp_cyl_abs.
  assert (Hrho_ge : rho b - M * (b - a) <= rho u).
  { destruct Hu2 as [Hult | ->].
    - destruct (MVT_cor2 rho drho u b Hult (fun c Hc => Hderiv c ltac:(lra))) as [c [Hdiff [Hc1 Hc2]]].
      pose proof (Hbd c ltac:(lra)). nra.
    - nra. }
  destruct Hrho_ge as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
Qed.

(** 4. Pole-at-zero criterion: approaching `cyl_zero` as `u -> a+` forces
       `rho' = Re(z'/z)` to be unbounded above on `(a, b]`. *)
Theorem polar_zero_forces_log_deriv_pole : forall (rho theta drho : R -> R) a b,
  a < b ->
  (forall u, a < u <= b -> derivable_pt_lim rho u (drho u)) ->
  (forall eps, 0 < eps -> exists u, a < u <= b /\ c_abs (cyl_decode (cyl_finite (rho u) (theta u))) < eps) ->
  forall M, ~ (forall u, a < u <= b -> drho u <= M).
Proof.
  intros rho theta drho a b Hab Hderiv Hto0 M Hbd.
  set (M' := Rmax 0 M).
  assert (HM'0 : 0 <= M') by (unfold M'; apply Rmax_l).
  assert (HM'bd : forall u, a < u <= b -> drho u <= M').
  { intros u Hu; unfold M'; eapply Rle_trans; [apply Hbd; exact Hu | apply Rmax_r]. }
  destruct (Hto0 (exp (rho b - M' * (b - a))) (exp_pos _)) as [u [Hu Hlt]].
  pose proof (proj2 (polar_bounded_log_deriv_no_zero rho theta drho a b M' Hab HM'0 Hderiv HM'bd u Hu)) as Hge.
  lra.
Qed.
