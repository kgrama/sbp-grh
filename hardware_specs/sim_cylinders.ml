
type comparison =
| Eq
| Lt
| Gt

module Pos =
 struct
  (** val succ : int -> int **)

  let rec succ x =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> (fun p->2*p) (succ p))
      (fun p -> (fun p->1+2*p) p)
      (fun _ -> (fun p->2*p) 1)
      x

  (** val add : int -> int -> int **)

  let rec add x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->2*p) (add_carry p q))
        (fun q -> (fun p->1+2*p) (add p q))
        (fun _ -> (fun p->2*p) (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->1+2*p) (add p q))
        (fun q -> (fun p->2*p) (add p q))
        (fun _ -> (fun p->1+2*p) p)
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->2*p) (succ q))
        (fun q -> (fun p->1+2*p) q)
        (fun _ -> (fun p->2*p) 1)
        y)
      x

  (** val add_carry : int -> int -> int **)

  and add_carry x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->1+2*p) (add_carry p q))
        (fun q -> (fun p->2*p) (add_carry p q))
        (fun _ -> (fun p->1+2*p) (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->2*p) (add_carry p q))
        (fun q -> (fun p->1+2*p) (add p q))
        (fun _ -> (fun p->2*p) (succ p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->1+2*p) (succ q))
        (fun q -> (fun p->2*p) (succ q))
        (fun _ -> (fun p->1+2*p) 1)
        y)
      x

  (** val pred_double : int -> int **)

  let rec pred_double x =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> (fun p->1+2*p) ((fun p->2*p) p))
      (fun p -> (fun p->1+2*p) (pred_double p))
      (fun _ -> 1)
      x

  (** val mul : int -> int -> int **)

  let rec mul x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> add y ((fun p->2*p) (mul p y)))
      (fun p -> (fun p->2*p) (mul p y))
      (fun _ -> y)
      x

  (** val compare_cont : comparison -> int -> int -> comparison **)

  let rec compare_cont r x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> compare_cont r p q)
        (fun q -> compare_cont Gt p q)
        (fun _ -> Gt)
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> compare_cont Lt p q)
        (fun q -> compare_cont r p q)
        (fun _ -> Gt)
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> Lt)
        (fun _ -> Lt)
        (fun _ -> r)
        y)
      x

  (** val compare : int -> int -> comparison **)

  let compare =
    compare_cont Eq
 end

module Z =
 struct
  (** val double : int -> int **)

  let double x =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 0)
      (fun p -> ((fun p->2*p) p))
      (fun p -> (~-) ((fun p->2*p) p))
      x

  (** val succ_double : int -> int **)

  let succ_double x =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 1)
      (fun p -> ((fun p->1+2*p) p))
      (fun p -> (~-) (Pos.pred_double p))
      x

  (** val pred_double : int -> int **)

  let pred_double x =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> (~-) 1)
      (fun p -> (Pos.pred_double p))
      (fun p -> (~-) ((fun p->1+2*p) p))
      x

  (** val pos_sub : int -> int -> int **)

  let rec pos_sub x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> double (pos_sub p q))
        (fun q -> succ_double (pos_sub p q))
        (fun _ -> ((fun p->2*p) p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> pred_double (pos_sub p q))
        (fun q -> double (pos_sub p q))
        (fun _ -> (Pos.pred_double p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (~-) ((fun p->2*p) q))
        (fun q -> (~-) (Pos.pred_double q))
        (fun _ -> 0)
        y)
      x

  (** val add : int -> int -> int **)

  let add = (+)

  (** val opp : int -> int **)

  let opp = (~-)

  (** val sub : int -> int -> int **)

  let sub = (-)

  (** val mul : int -> int -> int **)

  let mul = ( * )

  (** val compare : int -> int -> comparison **)

  let compare = fun x y -> if x=y then Eq else if x<y then Lt else Gt

  (** val leb : int -> int -> bool **)

  let leb x y =
    match compare x y with
    | Gt -> false
    | _ -> true

  (** val ltb : int -> int -> bool **)

  let ltb x y =
    match compare x y with
    | Lt -> true
    | _ -> false

  (** val pos_div_eucl : int -> int -> int * int **)

  let rec pos_div_eucl a b =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' = add (mul ((fun p->2*p) 1) r) 1 in
      if ltb r' b
      then ((mul ((fun p->2*p) 1) q), r')
      else ((add (mul ((fun p->2*p) 1) q) 1), (sub r' b)))
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' = mul ((fun p->2*p) 1) r in
      if ltb r' b
      then ((mul ((fun p->2*p) 1) q), r')
      else ((add (mul ((fun p->2*p) 1) q) 1), (sub r' b)))
      (fun _ -> if leb ((fun p->2*p) 1) b then (0, 1) else (1, 0))
      a

  (** val div_eucl : int -> int -> int * int **)

  let div_eucl a b =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> (0, 0))
      (fun a' ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> (0, a))
        (fun _ -> pos_div_eucl a' b)
        (fun b' ->
        let (q, r) = pos_div_eucl a' b' in
        ((fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
           (fun _ -> ((opp q), 0))
           (fun _ -> ((opp (add q 1)), (add b r)))
           (fun _ -> ((opp (add q 1)), (add b r)))
           r))
        b)
      (fun a' ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> (0, a))
        (fun _ ->
        let (q, r) = pos_div_eucl a' b in
        ((fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
           (fun _ -> ((opp q), 0))
           (fun _ -> ((opp (add q 1)), (sub b r)))
           (fun _ -> ((opp (add q 1)), (sub b r)))
           r))
        (fun b' -> let (q, r) = pos_div_eucl a' b' in (q, (opp r)))
        b)
      a

  (** val modulo : int -> int -> int **)

  let modulo a b =
    let (_, r) = div_eucl a b in r
 end

(** val omul_raw : int -> int -> int -> int **)

let omul_raw half a b =
  Z.sub (Z.add a b) half

(** val line_add : int -> int -> int -> int **)

let line_add =
  omul_raw

(** val line_sub : int -> int -> int -> int **)

let line_sub m p q =
  Z.add (Z.sub p q) m

(** val line_add_mod : int -> int -> int -> int -> int **)

let line_add_mod m n p q =
  Z.modulo (line_add m p q) n

type alphaFoldLineCyl = { afl_dist : int; afl_beta : int; afl_phi : int;
                          afl_psi : int; afl_omega : int }

(** val af_line_cyl_rotate :
    int -> int -> int -> int -> alphaFoldLineCyl -> alphaFoldLineCyl **)

let af_line_cyl_rotate n dphi dpsi domega c =
  { afl_dist = c.afl_dist; afl_beta = c.afl_beta; afl_phi =
    (line_add_mod 0 n c.afl_phi dphi); afl_psi =
    (line_add_mod 0 n c.afl_psi dpsi); afl_omega =
    (line_add_mod 0 n c.afl_omega domega) }

(** val af_line_cyl_rebase :
    int -> int -> alphaFoldLineCyl -> alphaFoldLineCyl **)

let af_line_cyl_rebase m b c =
  { afl_dist = (line_add m c.afl_dist (Z.add m b)); afl_beta =
    (Z.sub c.afl_beta b); afl_phi = c.afl_phi; afl_psi = c.afl_psi;
    afl_omega = c.afl_omega }

(** val ang_turn : int -> int -> int -> int **)

let ang_turn n dtheta theta =
  line_add_mod 0 n theta dtheta

(** val nl_rebase_word : int -> int -> int -> int -> int * int **)

let nl_rebase_word m b p beta =
  ((line_add m p (Z.add m b)), (Z.sub beta b))

type protostarCyl = { pm_rho : int; pm_temp : int; pm_b_rho : int;
                      pm_b_th : int; pm_v_th : int; pm_beta : int }

(** val pm_cyl_step :
    int -> int -> int -> int -> int -> int -> protostarCyl -> protostarCyl **)

let pm_cyl_step m n drho dtemp db_th dv_th c =
  { pm_rho = (line_add m c.pm_rho drho); pm_temp =
    (line_add m c.pm_temp dtemp); pm_b_rho = c.pm_b_rho; pm_b_th =
    (ang_turn n db_th c.pm_b_th); pm_v_th = (ang_turn n dv_th c.pm_v_th);
    pm_beta = c.pm_beta }

type fusionCyl = { fl_r : int; fl_z : int; fl_b_rho : int; fl_b_th : 
                   int; fl_iota : int; fl_beta : int }

(** val fl_cyl_step :
    int -> int -> int -> int -> int -> fusionCyl -> fusionCyl **)

let fl_cyl_step m n dr dz dtheta c =
  { fl_r = (line_add m c.fl_r dr); fl_z = (line_add m c.fl_z dz); fl_b_rho =
    c.fl_b_rho; fl_b_th = (ang_turn n dtheta c.fl_b_th); fl_iota =
    (ang_turn n dtheta c.fl_iota); fl_beta = c.fl_beta }

type kineticsCyl = { kn_a : int; kn_b : int; kn_c : int; kn_beta : int }

(** val kn_cyl_step :
    int -> int -> int -> int -> kineticsCyl -> kineticsCyl **)

let kn_cyl_step m r1 r2 r3 c =
  { kn_a = (line_add m c.kn_a (line_sub m r3 r1)); kn_b =
    (line_add m c.kn_b (line_sub m (line_sub m r1 r2) r3)); kn_c =
    (line_add m c.kn_c r2); kn_beta = c.kn_beta }

type grayScottCyl = { gs_u : int; gs_v : int; gs_beta : int }

(** val gs_cyl_step : int -> int -> int -> grayScottCyl -> grayScottCyl **)

let gs_cyl_step m du dv c =
  { gs_u = (line_add m c.gs_u du); gs_v = (line_add m c.gs_v dv); gs_beta =
    c.gs_beta }

type quantumCyl = { qm_rho : int; qm_th : int; qm_pot : int }

(** val qm_cyl_phase_step : int -> int -> quantumCyl -> quantumCyl **)

let qm_cyl_phase_step n dphase c =
  { qm_rho = c.qm_rho; qm_th = (ang_turn n dphase c.qm_th); qm_pot =
    c.qm_pot }

type mDAtomCyl = { md_x : int; md_y : int; md_z : int; md_vr : int;
                   md_vth : int; md_vz : int; md_pe : int; md_beta : 
                   int }

(** val md_cyl_step :
    int -> int -> int -> int -> int -> int -> int -> int -> mDAtomCyl ->
    mDAtomCyl **)

let md_cyl_step m n dx dy dz dtheta dvz dpe c =
  { md_x = (line_add m c.md_x dx); md_y = (line_add m c.md_y dy); md_z =
    (line_add m c.md_z dz); md_vr = c.md_vr; md_vth =
    (ang_turn n dtheta c.md_vth); md_vz = (line_add m c.md_vz dvz); md_pe =
    (line_add m c.md_pe dpe); md_beta = c.md_beta }

type eqCyl = { eq_ph : int; eq_ka : int; eq_v : int; eq_beta : int }

(** val eq_cyl_mm_step : int -> int -> int -> int -> eqCyl -> eqCyl **)

let eq_cyl_mm_step m vmax s den c =
  { eq_ph = c.eq_ph; eq_ka = c.eq_ka; eq_v =
    (line_sub m (line_add m vmax s) den); eq_beta = c.eq_beta }

type fluidCyl = { ff_vr : int; ff_vth : int; ff_p : int; ff_d : int;
                  ff_beta : int }

(** val ff_cyl_step :
    int -> int -> int -> int -> int -> fluidCyl -> fluidCyl **)

let ff_cyl_step m n swirl dp dd c =
  { ff_vr = c.ff_vr; ff_vth = (ang_turn n swirl c.ff_vth); ff_p =
    (line_add m c.ff_p dp); ff_d = (line_add m c.ff_d dd); ff_beta =
    c.ff_beta }

type kerrCyl = { kb_r : int; kb_z : int; kb_orb_r : int; kb_orb_th : 
                 int; kb_spin : int; kb_beta : int }

(** val kb_cyl_step :
    int -> int -> int -> int -> int -> int -> kerrCyl -> kerrCyl **)

let kb_cyl_step m n dr dz dtheta frame_drag c =
  { kb_r = (line_add m c.kb_r dr); kb_z = (line_add m c.kb_z dz); kb_orb_r =
    c.kb_orb_r; kb_orb_th =
    (ang_turn n (Z.add dtheta frame_drag) c.kb_orb_th); kb_spin = c.kb_spin;
    kb_beta = c.kb_beta }
