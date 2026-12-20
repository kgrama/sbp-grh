(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao1b_PrimitiveGaussSums.v — Primitive Dirichlet Gauss Sums (`N13a`/`N19`/`N26`)
    (P87 composed analysis series, strictly below P108/P117).

    Re-exports [P87ao1a_FiniteComplexSums] and proves the three core
    primitive Gauss-sum theorems:
      1. [gauss_sum_separates]: [gauss_sum q phi k = conj(chi k) * tau(chi)].
      2. [tau_chi_norm2_eq_q]: [|tau(chi)|^2 = q /\ tau(chi) <> 0].
      3. [tau_chi_conj_mul]: [tau(chi) * tau(conj chi) = chi(-1) * q].

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P87d_EtaZeroMirror.
From SBP Require Export P87ao1a_FiniteComplexSums.
Import ListNotations.

Open Scope R_scope.

Theorem gauss_sum_separates : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  forall k : Z, gauss_sum q phi k = c_mul (c_conj (phase_char_c q phi k)) (tau_chi q phi).
Proof.
  intros q phi Hq [Hc Hprim] k.
  destruct (Z.eqb_spec (Z.gcd k q) 1%Z) as [Hk_unit | Hk_nu].
  - set (u := kuttaka_unit_inv q k).
    pose proof (kuttaka_unit_inv_spec q k ltac:(lia) Hk_unit) as Hku.
    assert (Hu_unit : res_unit q u).
    { unfold res_unit.
      apply Z.divide_antisym_nonneg; [apply Z.gcd_nonneg | lia | | apply Z.divide_1_l].
      assert (Hq_ex : (k * u + (- (k * u / q)) * q = 1)%Z).
      { unfold res_eq, res_red in Hku.
        pose proof (Z.div_mod (k * u) q ltac:(lia)) as Hdm.
        rewrite (Z.mod_small 1 q) in Hku by lia.
        unfold u in *; rewrite Hku in Hdm; rewrite Hdm at 1; ring. }
      rewrite <- Hq_ex. apply Z.divide_add_r;
        [apply Z.divide_mul_r, Z.gcd_divide_l | apply Z.divide_mul_r, Z.gcd_divide_r]. }
    destruct (res_box_mul_unit_spec q u ltac:(lia) Hu_unit) as [Hnd Hiff].
    assert (Hu_conj : phase_char_c q phi u = c_conj (phase_char_c q phi k)).
    { assert (Hku_c : c_mul (phase_char_c q phi k) (phase_char_c q phi u) = c_one).
      { rewrite <- (phase_char_c_mul q phi Hc k u Hk_unit), <- (phase_char_c_red q phi Hc (k * u)%Z).
        unfold res_eq, res_red in Hku. rewrite (Z.mod_small 1 q) in Hku by lia.
        replace (res_red q (k * u)) with 1%Z by (unfold res_red, u; symmetry; exact Hku).
        exact (phase_char_c_one q phi Hc). }
      pose proof (phase_char_c_norm2_unit q phi k Hk_unit) as Hn.
      destruct (phase_char_c q phi k) as [kx ky], (phase_char_c q phi u) as [ux uy].
      unfold c_mul, c_conj, c_one, c_norm2 in *; cbn [fst snd] in *.
      inversion Hku_c as [[Hr Hi]].
      f_equal.
      - replace ux with (ux * (kx * kx + ky * ky)) by (rewrite Hn; ring).
        replace (ux * (kx * kx + ky * ky)) with (kx * (kx * ux - ky * uy) + ky * (kx * uy + ky * ux)) by ring.
        rewrite Hr, Hi; ring.
      - replace uy with (uy * (kx * kx + ky * ky)) by (rewrite Hn; ring).
        replace (uy * (kx * kx + ky * ky)) with (kx * (kx * uy + ky * ux) - ky * (kx * ux - ky * uy)) by ring.
        rewrite Hr, Hi; ring. }
    unfold tau_chi, gauss_sum.
    assert (Hperm : c_sum_l (map (fun a => c_mul (phase_char_c q phi a) (e_q q (k * a))) (res_box q)) =
                    c_sum_l (map (fun a => c_mul (phase_char_c q phi a) (e_q q (k * a)))
                                 (map (fun r => res_red q (u * r)%Z) (res_box q)))).
    { apply c_sum_l_perm_eq; [apply res_box_NoDup | exact Hnd | intro r; symmetry; apply Hiff]. }
    rewrite Hperm, map_map, c_sum_l_scale_mul, map_map. f_equal; apply map_ext; intros r.
    rewrite (phase_char_c_red q phi Hc (u * r)%Z), (phase_char_c_mul q phi Hc u r Hu_unit), Hu_conj.
    assert (Hek : e_q q (k * res_red q (u * r)%Z) = e_q q (1 * r)%Z).
    { rewrite <- e_q_mod by lia. symmetry. rewrite <- e_q_mod by lia.
      f_equal. unfold u, res_eq, res_red in *.
      rewrite Z.mul_mod_idemp_r by lia.
      replace (k * (kuttaka_unit_inv q k * r))%Z with ((k * kuttaka_unit_inv q k) * r)%Z by ring.
      rewrite (Z.mul_mod (k * kuttaka_unit_inv q k) r q), Hku, <- (Z.mul_mod 1 r q) by lia. reflexivity. }
    rewrite Hek.
    destruct (c_conj (phase_char_c q phi k)), (phase_char_c q phi r), (e_q q (1 * r));
      unfold c_mul; simpl; f_equal; ring.
  - rewrite (phase_char_c_nonunit_zero q phi k Hk_nu).
    replace (c_mul (c_conj c_zero) (tau_chi q phi)) with c_zero
      by (destruct (tau_chi q phi); unfold c_conj, c_mul, c_zero; simpl; f_equal; ring).
    set (g := Z.gcd k q).
    assert (Hg_nn : (0 <= g)%Z) by (unfold g; apply Z.gcd_nonneg).
    assert (Hg_nz : g <> 0%Z) by (unfold g; intros H0; apply Z.gcd_eq_0_r in H0; lia).
    assert (Hg_pos : (1 < g)%Z) by (unfold g in *; lia).
    assert (Hg_div_q : (g | q)%Z) by (unfold g; apply Z.gcd_divide_r).
    assert (Hg_div_k : (g | k)%Z) by (unfold g; apply Z.gcd_divide_l).
    destruct Hg_div_q as [d Hd_eq].
    assert (Hd_div : (d | q)%Z) by (exists g; rewrite Hd_eq; ring).
    assert (Hd_bounds : (0 < d < q)%Z) by nia.
    destruct (Hprim d (proj1 Hd_bounds) (proj2 Hd_bounds) Hd_div) as [u [Hu [Hud Hne]]].
    destruct (res_box_mul_unit_spec q u ltac:(lia) Hu) as [Hnd Hiff].
    assert (Hfix : gauss_sum q phi k = c_mul (phase_char_c q phi u) (gauss_sum q phi k)).
    { unfold gauss_sum at 1.
      assert (Hperm : c_sum_l (map (fun a => c_mul (phase_char_c q phi a) (e_q q (k * a))) (res_box q)) =
                      c_sum_l (map (fun a => c_mul (phase_char_c q phi a) (e_q q (k * a)))
                                   (map (fun r => res_red q (u * r)%Z) (res_box q)))).
      { apply c_sum_l_perm_eq; [apply res_box_NoDup | exact Hnd | intro r; symmetry; apply Hiff]. }
      rewrite Hperm, map_map. unfold gauss_sum. rewrite c_sum_l_scale_mul, map_map.
      f_equal; apply map_ext; intros r.
      rewrite (phase_char_c_red q phi Hc (u * r)%Z), (phase_char_c_mul q phi Hc u r Hu).
      assert (Hek : e_q q (k * res_red q (u * r)%Z) = e_q q (k * r)%Z).
      { rewrite <- e_q_mod by lia. symmetry. rewrite <- e_q_mod by lia.
        f_equal. unfold res_red. rewrite Z.mul_mod_idemp_r by lia.
        destruct Hg_div_k as [k' Hk'].
        assert (Hu1 : (d | u - 1)%Z).
        { apply Z.mod_divide; [lia |].
          unfold res_eq, res_red in Hud.
          rewrite Zminus_mod, Hud, Z.sub_diag, Z.mod_0_l by lia; reflexivity. }
        destruct Hu1 as [m Hm].
        assert (Hdiff : (k * (u * r) = k * r + (k' * m * r) * q)%Z).
        { rewrite Hk', Hd_eq. replace u with (u - 1 + 1)%Z by ring. rewrite Hm. ring. }
        rewrite Hdiff. symmetry; apply Z.mod_add; lia. }
      rewrite Hek.
      destruct (phase_char_c q phi u), (phase_char_c q phi r), (e_q q (k * r));
        unfold c_mul; simpl; f_equal; ring. }
    assert (Hmul0 : c_mul (c_sub (phase_char_c q phi u) c_one) (gauss_sum q phi k) = c_zero).
    { replace (c_mul (c_sub (phase_char_c q phi u) c_one) (gauss_sum q phi k))
        with (c_sub (c_mul (phase_char_c q phi u) (gauss_sum q phi k)) (gauss_sum q phi k))
        by (destruct (phase_char_c q phi u), (gauss_sum q phi k); unfold c_mul, c_sub, c_one; simpl; f_equal; ring).
      rewrite <- Hfix. destruct (gauss_sum q phi k); unfold c_sub, c_zero; simpl; f_equal; ring. }
    apply c_mul_zero_iff in Hmul0. destruct Hmul0 as [Hsub0 | Hg0]; [| exact Hg0].
    exfalso.
    unfold phase_char_c, phase_char_re, phase_char_im, res_unit in Hsub0, Hu, Hne.
    rewrite (proj2 (Z.eqb_eq _ _) Hu) in Hsub0.
    unfold c_sub, c_one, c_zero in Hsub0; cbn [fst snd] in Hsub0.
    injection Hsub0 as Hr0 Hi0; destruct Hne; lra.
Qed.

Theorem tau_chi_norm2_eq_q : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  c_norm2 (tau_chi q phi) = IZR q /\ tau_chi q phi <> c_zero.
Proof.
  intros q phi Hq Hprim.
  assert (Hsum1 :
    c_sum_l (map (fun k => (c_norm2 (gauss_sum q phi k), 0)) (res_box q)) =
    (INR (euler_totient q) * c_norm2 (tau_chi q phi), 0)).
  { transitivity (c_sum_l (map (fun k => (if Z.eqb (Z.gcd k q) 1%Z
                                          then c_norm2 (tau_chi q phi) else 0, 0))
                               (res_box q))).
    - f_equal; apply map_ext; intros k.
      rewrite (gauss_sum_separates q phi Hq Hprim k), c_norm2_mul.
      destruct (Z.eqb_spec (Z.gcd k q) 1%Z) as [Hk | Hkn].
      + assert (Hc : c_norm2 (c_conj (phase_char_c q phi k)) = 1).
        { pose proof (phase_char_c_norm2_unit q phi k Hk) as Hn.
          destruct (phase_char_c q phi k); unfold c_conj, c_norm2 in *; simpl in *; lra. }
        rewrite Hc, Rmult_1_l; reflexivity.
      + rewrite (phase_char_c_nonunit_zero q phi k Hkn).
        replace (c_norm2 (c_conj c_zero)) with 0
          by (unfold c_conj, c_norm2, c_zero; simpl; ring).
        rewrite Rmult_0_l; reflexivity.
    - clear. unfold euler_totient.
      induction (res_box q) as [| k rest IH]; simpl.
      + unfold c_zero; f_equal; ring.
      + destruct (Z.eqb (Z.gcd k q) 1%Z);
          [cbn [map filter length c_sum_l]; rewrite IH; unfold c_add; cbn [fst snd]; rewrite ?S_INR; f_equal; ring
          | cbn [map filter length c_sum_l]; rewrite IH; unfold c_add; cbn [fst snd]; f_equal; ring]. }
  assert (Hsum2 :
    c_sum_l (map (fun k => (c_norm2 (gauss_sum q phi k), 0)) (res_box q)) =
    (IZR q * INR (euler_totient q), 0)).
  { assert (Hexpand : forall k,
      (c_norm2 (gauss_sum q phi k), 0) =
      c_sum_l (map (fun a =>
        c_sum_l (map (fun b =>
          c_mul (c_mul (phase_char_c q phi a) (c_conj (phase_char_c q phi b)))
                (e_q q (k * (a - b)))) (res_box q))) (res_box q))).
    { intros k.
      transitivity (c_mul (gauss_sum q phi k) (c_conj (gauss_sum q phi k))).
      { destruct (gauss_sum q phi k); unfold c_norm2, c_mul, c_conj; simpl; f_equal; ring. }
      unfold gauss_sum at 1.
      assert (Hmul_l : forall w l,
        c_mul (c_sum_l l) w = c_sum_l (map (fun z => c_mul z w) l)).
      { intros w. induction l as [| z zs IHz]; simpl.
        - destruct w; unfold c_mul, c_zero; simpl; f_equal; ring.
        - rewrite <- IHz. destruct z, (c_sum_l zs), w; unfold c_add, c_mul; simpl; f_equal; ring. }
      rewrite Hmul_l, map_map. f_equal; apply map_ext; intros a.
      assert (Hconj_sum : forall l,
        c_conj (c_sum_l l) = c_sum_l (map c_conj l)).
      { clear; induction l as [| [x y] xs IH]; simpl.
        - unfold c_conj, c_zero; simpl; f_equal; ring.
        - rewrite <- IH; unfold c_conj, c_add; simpl; f_equal; ring. }
      unfold gauss_sum. rewrite Hconj_sum, map_map, c_sum_l_scale_mul, map_map.
      f_equal; apply map_ext; intros b.
      assert (Hcm : c_conj (c_mul (phase_char_c q phi b) (e_q q (k * b))) =
                    c_mul (c_conj (phase_char_c q phi b)) (e_q q (- (k * b)))).
      { rewrite e_q_neg. destruct (phase_char_c q phi b), (e_q q (k * b));
          unfold c_conj, c_mul; simpl; f_equal; ring. }
      rewrite Hcm.
      replace (e_q q (k * (a - b))) with (c_mul (e_q q (k * a)) (e_q q (- (k * b))))
        by (rewrite <- e_q_add by lia; f_equal; ring).
      destruct (phase_char_c q phi a), (e_q q (k * a)),
               (c_conj (phase_char_c q phi b)), (e_q q (- (k * b)));
        unfold c_mul; simpl; f_equal; ring. }
    assert (Hswap : forall {A B : Type} (F : A -> B -> C) lA lB,
      c_sum_l (map (fun x => c_sum_l (map (F x) lB)) lA) =
      c_sum_l (map (fun y => c_sum_l (map (fun x => F x y) lA)) lB)).
    { intros A B F lA. induction lA as [| x xs IH]; intros lB; simpl.
      - clear. induction lB as [| y ys IHy]; simpl; [reflexivity |].
        rewrite <- IHy. unfold c_add, c_zero; simpl; f_equal; ring.
      - rewrite IH. clear IH. induction lB as [| y ys IHy]; simpl.
        + unfold c_add, c_zero; simpl; f_equal; ring.
        + assert (Hass : forall a b c d : C,
            c_add (c_add a b) (c_add c d) = c_add (c_add a c) (c_add b d))
            by (intros [a1 a2] [b1 b2] [c1 c2] [d1 d2]; unfold c_add; simpl; f_equal; ring).
          rewrite Hass, IHy. reflexivity. }
    transitivity (c_sum_l (map (fun k =>
      c_sum_l (map (fun a => c_sum_l (map (fun b =>
        c_mul (c_mul (phase_char_c q phi a) (c_conj (phase_char_c q phi b)))
              (e_q q (k * (a - b)))) (res_box q))) (res_box q))) (res_box q))).
    { f_equal; apply map_ext; exact Hexpand. }
    rewrite Hswap.
    transitivity (c_sum_l (map (fun a =>
      c_sum_l (map (fun b =>
        c_mul (c_mul (phase_char_c q phi a) (c_conj (phase_char_c q phi b)))
              (c_sum_l (map (fun k => e_q q (k * (a - b))) (res_box q)))) (res_box q))) (res_box q))).
    { f_equal; apply map_ext; intros a. rewrite Hswap.
      f_equal; apply map_ext; intros b.
      rewrite c_sum_l_scale_mul, map_map. reflexivity. }
    assert (Hcol : forall a, In a (res_box q) ->
      c_sum_l (map (fun b =>
        c_mul (c_mul (phase_char_c q phi a) (c_conj (phase_char_c q phi b)))
              (c_sum_l (map (fun k => e_q q (k * (a - b))) (res_box q)))) (res_box q)) =
      (if Z.eqb (Z.gcd a q) 1%Z then IZR q else 0, 0)).
    { intros a Ha.
      assert (Hsum_b : forall l, NoDup l ->
        (forall b, In b l -> (0 <= b < q)%Z) ->
        c_sum_l (map (fun b =>
          c_mul (c_mul (phase_char_c q phi a) (c_conj (phase_char_c q phi b)))
                (c_sum_l (map (fun k => e_q q (k * (a - b))) (res_box q)))) l) =
        if in_dec Z.eq_dec a l
        then (IZR q * c_norm2 (phase_char_c q phi a), 0)
        else c_zero).
      { intros l Hnd Hl. induction Hnd as [| b bs Hnot Hnd_bs IH].
        - reflexivity.
        - simpl.
          assert (Hb_rng : (0 <= b < q)%Z) by (apply Hl; left; reflexivity).
          assert (Ha_rng : (0 <= a < q)%Z).
          { unfold res_box in Ha; apply in_map_iff in Ha; destruct Ha as [na [<- Hna]]; apply in_seq in Hna; lia. }
          assert (IH' : c_sum_l (map (fun b0 =>
            c_mul (c_mul (phase_char_c q phi a) (c_conj (phase_char_c q phi b0)))
                  (c_sum_l (map (fun k => e_q q (k * (a - b0))) (res_box q)))) bs) =
            if in_dec Z.eq_dec a bs
            then (IZR q * c_norm2 (phase_char_c q phi a), 0) else c_zero)
            by (apply IH; intros z Hz; apply Hl; right; exact Hz).
          rewrite IH'.
          assert (Hkeq : c_sum_l (map (fun k => e_q q (k * (a - b))) (res_box q)) =
                         c_sum_l (map (fun k => e_q q ((a - b) * k)) (res_box q))).
          { f_equal; apply map_ext; intros k; f_equal; ring. }
          rewrite Hkeq, e_q_box_sum by lia.
          destruct (Z.eq_dec b a) as [<- | Hba].
          + rewrite Z.sub_diag, Z.mod_0_l, Z.eqb_refl by lia.
            destruct (in_dec Z.eq_dec b bs); [contradiction |].
            simpl; destruct (Z.eq_dec b b); [| contradiction].
            destruct (phase_char_c q phi b); unfold c_mul, c_conj, c_add, c_norm2, c_zero; simpl; f_equal; ring.
          + assert (Hmod_nz : ((a - b) mod q <> 0)%Z).
            { intros H0. apply Z.mod_divide in H0; [| lia]. destruct H0 as [m Hm].
              assert (m = 0%Z) by nia. lia. }
            rewrite (proj2 (Z.eqb_neq _ _) Hmod_nz).
            destruct (in_dec Z.eq_dec a bs); simpl;
              destruct (Z.eq_dec b a); try contradiction;
              destruct (in_dec Z.eq_dec a bs); try contradiction;
              destruct (c_mul (phase_char_c q phi a) (c_conj (phase_char_c q phi b)));
              unfold c_mul, c_add, c_zero; simpl; f_equal; ring. }
      rewrite (Hsum_b (res_box q) (res_box_NoDup q)).
      - destruct (in_dec Z.eq_dec a (res_box q)); [| contradiction].
        destruct (Z.eqb_spec (Z.gcd a q) 1%Z) as [Hu | Hnu].
        + rewrite (phase_char_c_norm2_unit q phi a Hu), Rmult_1_r; reflexivity.
        + rewrite (phase_char_c_nonunit_zero q phi a Hnu).
          replace (c_norm2 c_zero) with 0 by (unfold c_norm2, c_zero; simpl; ring).
          rewrite Rmult_0_r; reflexivity.
      - intros b Hb; unfold res_box in Hb; apply in_map_iff in Hb; destruct Hb as [nb [<- Hnb]]; apply in_seq in Hnb; lia. }
    assert (Heq_out :
      c_sum_l (map (fun a => c_sum_l (map (fun b =>
        c_mul (c_mul (phase_char_c q phi a) (c_conj (phase_char_c q phi b)))
              (c_sum_l (map (fun k => e_q q (k * (a - b))) (res_box q)))) (res_box q))) (res_box q)) =
      c_sum_l (map (fun a => (if Z.eqb (Z.gcd a q) 1%Z then IZR q else 0, 0)) (res_box q))).
    { f_equal. apply map_ext_in. exact Hcol. }
    rewrite Heq_out.
    unfold euler_totient; clear; induction (res_box q) as [| a rest IH]; simpl.
    - unfold c_zero; f_equal; ring.
    - destruct (Z.eqb (Z.gcd a q) 1%Z);
        [cbn [map filter length c_sum_l]; rewrite IH; unfold c_add; cbn [fst snd]; rewrite ?S_INR; f_equal; ring
        | cbn [map filter length c_sum_l]; rewrite IH; unfold c_add; cbn [fst snd]; f_equal; ring]. }
  rewrite Hsum1 in Hsum2.
  injection Hsum2 as Heq.
  pose proof (euler_totient_pos q Hq) as Hphi_pos.
  assert (HphiR : 1 <= INR (euler_totient q))
    by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hphi_pos).
  assert (Hn2 : c_norm2 (tau_chi q phi) = IZR q) by nra.
  split; [exact Hn2 |].
  intros H0. rewrite H0 in Hn2.
  unfold c_norm2, c_zero in Hn2; cbn [fst snd] in Hn2.
  pose proof (IZR_lt 1 q Hq). lra.
Qed.

Theorem tau_chi_conj_mul : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  c_mul (tau_chi q phi) (tau_chi q (fun n => - phi n)) = (phase_char_re q phi (- 1)%Z * IZR q, 0).
Proof.
  intros q phi Hq Hprim.
  pose proof (gauss_sum_separates q phi Hq Hprim (- 1)%Z) as Hg.
  destruct (primitive_char_neg1_dichotomy q phi Hq Hprim) as [Him _].
  assert (Hconj : c_conj (tau_chi q (fun n => - phi n)) = gauss_sum q phi (- 1)%Z).
  { unfold tau_chi, gauss_sum.
    assert (Hconj_sum : forall l, c_conj (c_sum_l l) = c_sum_l (map c_conj l)).
    { clear; induction l as [| [x y] xs IH]; simpl; [unfold c_conj, c_zero; simpl; f_equal; ring |].
      rewrite <- IH; unfold c_conj, c_add; simpl; f_equal; ring. }
    rewrite Hconj_sum, map_map. f_equal; apply map_ext; intros a.
    rewrite phase_char_c_conj.
    replace (- 1 * a)%Z with (- (1 * a))%Z by ring.
    rewrite e_q_neg.
    destruct (phase_char_c q phi a), (e_q q (1 * a));
      unfold c_conj, c_mul; simpl; f_equal; ring. }
  assert (Hsc : gauss_sum q phi (- 1)%Z = c_scale (phase_char_re q phi (- 1)%Z) (tau_chi q phi)).
  { rewrite Hg. unfold phase_char_c; rewrite Him.
    destruct (tau_chi q phi); unfold c_conj, c_mul, c_scale; simpl; f_equal; ring. }
  rewrite Hsc in Hconj.
  assert (Htc : tau_chi q (fun n => - phi n) = c_scale (phase_char_re q phi (- 1)%Z) (c_conj (tau_chi q phi))).
  { destruct (tau_chi q (fun n => - phi n)), (tau_chi q phi);
      unfold c_conj, c_scale in *; simpl in *; inversion Hconj; f_equal; lra. }
  rewrite Htc.
  destruct (tau_chi_norm2_eq_q q phi Hq Hprim) as [Hn _].
  destruct (tau_chi q phi) as [tx ty]; unfold c_mul, c_scale, c_conj, c_norm2 in *; simpl in *.
  f_equal; nra.
Qed.
