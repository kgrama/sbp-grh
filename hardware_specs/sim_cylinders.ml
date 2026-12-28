
(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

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

  (** val pred_N : int -> int **)

  let pred_N x =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> ((fun p->2*p) p))
      (fun p -> (pred_double p))
      (fun _ -> 0)
      x

  (** val mul : int -> int -> int **)

  let rec mul x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> add y ((fun p->2*p) (mul p y)))
      (fun p -> (fun p->2*p) (mul p y))
      (fun _ -> y)
      x

  (** val iter : ('a1 -> 'a1) -> 'a1 -> int -> 'a1 **)

  let rec iter f x n0 =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun n' -> f (iter f (iter f x n') n'))
      (fun n' -> iter f (iter f x n') n')
      (fun _ -> f x)
      n0

  (** val div2 : int -> int **)

  let div2 p =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 -> p0)
      (fun p0 -> p0)
      (fun _ -> 1)
      p

  (** val div2_up : int -> int **)

  let div2_up p =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 -> succ p0)
      (fun p0 -> p0)
      (fun _ -> 1)
      p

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

  (** val coq_Nsucc_double : int -> int **)

  let coq_Nsucc_double x =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> 1)
      (fun p -> ((fun p->1+2*p) p))
      x

  (** val coq_Ndouble : int -> int **)

  let coq_Ndouble n0 =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> 0)
      (fun p -> ((fun p->2*p) p))
      n0

  (** val coq_lxor : int -> int -> int **)

  let rec coq_lxor p q =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> coq_Ndouble (coq_lxor p0 q0))
        (fun q0 -> coq_Nsucc_double (coq_lxor p0 q0))
        (fun _ -> ((fun p->2*p) p0))
        q)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> coq_Nsucc_double (coq_lxor p0 q0))
        (fun q0 -> coq_Ndouble (coq_lxor p0 q0))
        (fun _ -> ((fun p->1+2*p) p0))
        q)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> ((fun p->2*p) q0))
        (fun q0 -> ((fun p->1+2*p) q0))
        (fun _ -> 0)
        q)
      p
 end

module N =
 struct
  (** val succ_pos : int -> int **)

  let succ_pos n0 =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> 1)
      (fun p -> Pos.succ p)
      n0

  (** val coq_lxor : int -> int -> int **)

  let coq_lxor n0 m =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> m)
      (fun p ->
      (fun f0 fp n -> if n=0 then f0 () else fp n)
        (fun _ -> n0)
        (fun q -> Pos.coq_lxor p q)
        m)
      n0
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

  (** val pow_pos : int -> int -> int **)

  let pow_pos z0 =
    Pos.iter (mul z0) 1

  (** val pow : int -> int -> int **)

  let pow x y =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 1)
      (fun p -> pow_pos x p)
      (fun _ -> 0)
      y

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

  (** val of_N : int -> int **)

  let of_N = fun p -> p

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

  (** val div2 : int -> int **)

  let div2 z0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 0)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> (Pos.div2 p))
        (fun _ -> (Pos.div2 p))
        (fun _ -> 0)
        p)
      (fun p -> (~-) (Pos.div2_up p))
      z0

  (** val shiftl : int -> int -> int **)

  let shiftl a n0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> a)
      (fun p -> Pos.iter (mul ((fun p->2*p) 1)) a p)
      (fun p -> Pos.iter div2 a p)
      n0

  (** val coq_lxor : int -> int -> int **)

  let coq_lxor a b =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> b)
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> a)
        (fun b0 -> of_N (Pos.coq_lxor a0 b0))
        (fun b0 -> (~-) (N.succ_pos (N.coq_lxor a0 (Pos.pred_N b0))))
        b)
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> a)
        (fun b0 -> (~-)
        (N.succ_pos (N.coq_lxor (Pos.pred_N a0) b0)))
        (fun b0 -> of_N (N.coq_lxor (Pos.pred_N a0) (Pos.pred_N b0)))
        b)
      a

  (** val pred : int -> int **)

  let pred = Stdlib.Int.pred

  (** val ones : int -> int **)

  let ones n0 =
    pred (shiftl 1 n0)
 end

(** val omul_raw : int -> int -> int -> int **)

let omul_raw half0 a b =
  Z.sub (Z.add a b) half0

module W =
 struct
  (** val rdx : int -> int **)

  let rdx l =
    Z.pow ((fun p->2*p) 1) l

  (** val half : int -> int **)

  let half i =
    Z.pow ((fun p->2*p) 1) (Z.sub i 1)

  (** val quarter : int -> int **)

  let quarter i =
    Z.pow ((fun p->2*p) 1) (Z.sub i ((fun p->2*p) 1))

  (** val msb : int -> int -> int **)

  let msb i l =
    Z.mul (half i) (rdx l)

  (** val word : int -> int -> int -> int **)

  let word l i l0 =
    Z.add (Z.mul i (rdx l)) l0

  (** val idx_one : int -> int **)

  let idx_one i =
    Z.add (half i) (quarter i)

  (** val one : int -> int -> int **)

  let one i l =
    word l (idx_one i) 0
 end

(** val line_add : int -> int -> int -> int **)

let line_add =
  omul_raw

(** val line_sub : int -> int -> int -> int **)

let line_sub m p q =
  Z.add (Z.sub p q) m

(** val line_reflect : int -> int -> int **)

let line_reflect m p =
  Z.sub (Z.mul ((fun p->2*p) 1) m) p

(** val sadd : int -> int -> int -> int **)

let sadd =
  line_add

(** val ssub : int -> int -> int -> int **)

let ssub =
  line_sub

(** val madd : int -> int -> int -> int -> int **)

let madd i l a b =
  line_add (W.one i l) a b

(** val msub : int -> int -> int -> int -> int **)

let msub i l a b =
  line_sub (W.one i l) a b

(** val mp_pos : int -> int -> int **)

let mp_pos =
  W.msb

(** val vadd : int -> int -> int -> int -> int -> int **)

let vadd i l a b_eff cin =
  Z.add (Z.sub (Z.add a b_eff) (mp_pos i l)) cin

(** val sbp_not : int -> int -> int **)

let sbp_not w c =
  Z.coq_lxor (Z.ones w) c

(** val not_sign : int -> int -> int **)

let not_sign =
  sbp_not

(** val not_msb : int -> int -> int **)

let not_msb w c =
  Z.coq_lxor (Z.pow ((fun p->2*p) 1) (Z.sub w 1)) c

type pt = int * int

(** val ft : int -> int **)

let ft wt =
  Z.pow ((fun p->2*p) 1) wt

(** val cyl_not_rad : int -> pt -> pt **)

let cyl_not_rad wr p =
  ((not_sign wr (fst p)), (snd p))

(** val cyl_not_conj : int -> pt -> pt **)

let cyl_not_conj wt p =
  ((fst p), (not_sign wt (snd p)))

(** val cyl_not_neg : int -> pt -> pt **)

let cyl_not_neg wt p =
  ((fst p), (not_msb wt (snd p)))

(** val sbp_lin_add : int -> int -> int -> int -> int **)

let sbp_lin_add i l a b =
  sadd (W.msb i l) a b

(** val sbp_lin_sub : int -> int -> int -> int -> int **)

let sbp_lin_sub i l a b =
  ssub (W.msb i l) a b

(** val sbp_lin_neg : int -> int -> int -> int **)

let sbp_lin_neg i l a =
  line_reflect (W.msb i l) a

(** val sbp_geo_mul : int -> int -> int -> int -> int **)

let sbp_geo_mul =
  madd

(** val sbp_geo_div : int -> int -> int -> int -> int **)

let sbp_geo_div =
  msub

(** val sbp_geo_rec : int -> int -> int -> int **)

let sbp_geo_rec i l a =
  line_reflect (W.one i l) a

(** val sbp_vadd : int -> int -> int -> int -> int -> int **)

let sbp_vadd =
  vadd

(** val polar_turn : int -> int -> pt -> pt **)

let polar_turn wt dtheta p =
  ((fst p), (Z.modulo (Z.add (snd p) dtheta) (ft wt)))

(** val polar_conj : int -> pt -> pt **)

let polar_conj =
  cyl_not_conj

(** val polar_neg : int -> pt -> pt **)

let polar_neg =
  cyl_not_neg

(** val polar_rad : int -> pt -> pt **)

let polar_rad =
  cyl_not_rad

type protostarCyl = { pm_rho : int; pm_temp : int; pm_b : pt; pm_v : 
                      pt; pm_beta : int }

(** val pm_cyl_step :
    int -> int -> int -> int -> int -> int -> int -> protostarCyl ->
    protostarCyl **)

let pm_cyl_step i l wt drho dtemp db_th dv_th c =
  { pm_rho = (sbp_lin_add i l c.pm_rho drho); pm_temp =
    (sbp_lin_add i l c.pm_temp dtemp); pm_b = (polar_turn wt db_th c.pm_b);
    pm_v = (polar_turn wt dv_th c.pm_v); pm_beta = c.pm_beta }

type fusionCyl = { fl_r : int; fl_z : int; fl_b : pt; fl_iota : pt;
                   fl_beta : int }

(** val fl_cyl_step :
    int -> int -> int -> int -> int -> int -> fusionCyl -> fusionCyl **)

let fl_cyl_step i l wt dr dz dtheta c =
  { fl_r = (sbp_lin_add i l c.fl_r dr); fl_z = (sbp_lin_add i l c.fl_z dz);
    fl_b = (polar_turn wt dtheta c.fl_b); fl_iota =
    (polar_turn wt dtheta c.fl_iota); fl_beta = c.fl_beta }

type kineticsCyl = { kn_a : int; kn_b : int; kn_c : int; kn_beta : int }

(** val kn_cyl_step :
    int -> int -> int -> int -> int -> kineticsCyl -> kineticsCyl **)

let kn_cyl_step i l r1 r2 r3 c =
  { kn_a = (sbp_lin_add i l c.kn_a (sbp_lin_sub i l r3 r1)); kn_b =
    (sbp_lin_add i l c.kn_b (sbp_lin_sub i l (sbp_lin_sub i l r1 r2) r3));
    kn_c = (sbp_lin_add i l c.kn_c r2); kn_beta = c.kn_beta }

type grayScottCyl = { gs_u : int; gs_v : int; gs_beta : int }

(** val gs_cyl_step :
    int -> int -> int -> int -> grayScottCyl -> grayScottCyl **)

let gs_cyl_step i l du dv c =
  { gs_u = (sbp_lin_add i l c.gs_u du); gs_v = (sbp_lin_add i l c.gs_v dv);
    gs_beta = c.gs_beta }

(** val gs_cyl_react_uvv : int -> int -> grayScottCyl -> int **)

let gs_cyl_react_uvv i l c =
  sbp_geo_mul i l c.gs_u (sbp_geo_mul i l c.gs_v c.gs_v)

type quantumCyl = { qm_psi : pt; qm_pot : int }

(** val qm_cyl_phase_step : int -> int -> quantumCyl -> quantumCyl **)

let qm_cyl_phase_step wt dphase c =
  { qm_psi = (polar_turn wt dphase c.qm_psi); qm_pot = c.qm_pot }

type mDAtomCyl = { md_x : int; md_y : int; md_z : int; md_vxy : pt;
                   md_vz : int; md_pe : int; md_beta : int }

(** val md_cyl_step :
    int -> int -> int -> int -> int -> int -> int -> int -> int -> mDAtomCyl
    -> mDAtomCyl **)

let md_cyl_step i l wt dx dy dz dtheta dvz dpe c =
  { md_x = (sbp_lin_add i l c.md_x dx); md_y = (sbp_lin_add i l c.md_y dy);
    md_z = (sbp_lin_add i l c.md_z dz); md_vxy =
    (polar_turn wt dtheta c.md_vxy); md_vz = (sbp_lin_add i l c.md_vz dvz);
    md_pe = (sbp_lin_add i l c.md_pe dpe); md_beta = c.md_beta }

type eqCyl = { eq_ph : int; eq_ka : int; eq_v : int; eq_beta : int }

(** val eq_cyl_mm_step : int -> int -> int -> int -> int -> eqCyl -> eqCyl **)

let eq_cyl_mm_step i l vmax s km c =
  let den = sbp_lin_add i l km s in
  let num = sbp_geo_mul i l vmax s in
  { eq_ph = c.eq_ph; eq_ka = c.eq_ka; eq_v = (sbp_geo_div i l num den);
  eq_beta = c.eq_beta }

type alphaFoldCyl2 = { af2_dist : int; af2_beta : int; af2_phi : pt;
                       af2_psi : pt; af2_omega : pt }

(** val af2_cyl_rotate :
    int -> int -> int -> int -> alphaFoldCyl2 -> alphaFoldCyl2 **)

let af2_cyl_rotate wt dphi dpsi dom c =
  { af2_dist = c.af2_dist; af2_beta = c.af2_beta; af2_phi =
    (polar_turn wt dphi c.af2_phi); af2_psi = (polar_turn wt dpsi c.af2_psi);
    af2_omega = (polar_turn wt dom c.af2_omega) }

type fluidCyl = { ff_vel : pt; ff_p : int; ff_d : int; ff_beta : int }

(** val ff_cyl_step :
    int -> int -> int -> int -> int -> int -> fluidCyl -> fluidCyl **)

let ff_cyl_step i l wt swirl dp dd c =
  { ff_vel = (polar_turn wt swirl c.ff_vel); ff_p =
    (sbp_lin_add i l c.ff_p dp); ff_d = (sbp_lin_add i l c.ff_d dd); ff_beta =
    c.ff_beta }

type kerrCyl = { kb_r : int; kb_z : int; kb_orb : pt; kb_spin : pt;
                 kb_beta : int }

(** val kb_cyl_step :
    int -> int -> int -> int -> int -> int -> int -> kerrCyl -> kerrCyl **)

let kb_cyl_step i l wt dr dz dtheta frame_drag c =
  { kb_r = (sbp_lin_add i l c.kb_r dr); kb_z = (sbp_lin_add i l c.kb_z dz);
    kb_orb = (polar_turn wt (Z.add dtheta frame_drag) c.kb_orb); kb_spin =
    c.kb_spin; kb_beta = c.kb_beta }
