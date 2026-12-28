
type nat =
| O
| S of nat

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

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

  (** val div : int -> int -> int **)

  let div a b =
    let (q, _) = div_eucl a b in q

  (** val modulo : int -> int -> int **)

  let modulo a b =
    let (_, r) = div_eucl a b in r
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val omul_raw : int -> int -> int -> int **)

let omul_raw half a b =
  Z.sub (Z.add a b) half

(** val line_add : int -> int -> int -> int **)

let line_add =
  omul_raw

(** val line_sub : int -> int -> int -> int **)

let line_sub m p q =
  Z.add (Z.sub p q) m

(** val line_reflect : int -> int -> int **)

let line_reflect m p =
  Z.sub (Z.mul ((fun p->2*p) 1) m) p

(** val sbp16_msb : int **)

let sbp16_msb =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    1)))))))))))))))

(** val sbp16_one : int **)

let sbp16_one =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p)
    1)))))))))))))))

(** val sbp16_q : int **)

let sbp16_q =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) 1))))))))))))

(** val sbp16_mask : int **)

let sbp16_mask =
  ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))))))))))

(** val p16_r_mid : int **)

let p16_r_mid =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) 1)))))))

(** val p16_r_max : int **)

let p16_r_max =
  ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))

(** val p16_r_half : int **)

let p16_r_half =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) 1)))))))

(** val p16_t_mod : int **)

let p16_t_mod =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))))))

(** val rebase_up_fuel :
    int -> int -> int -> int -> int -> nat -> int * int **)

let rec rebase_up_fuel fuel raw max_w stride beta = function
| O -> (raw, beta)
| S k ->
  if Z.ltb max_w raw
  then rebase_up_fuel fuel (Z.sub raw stride) max_w stride (Z.add beta 1) k
  else (raw, beta)

(** val rebase_dn_fuel :
    int -> int -> int -> int -> int -> nat -> int * int **)

let rec rebase_dn_fuel fuel raw min_w stride beta = function
| O -> (raw, beta)
| S k ->
  if Z.ltb raw min_w
  then rebase_dn_fuel fuel (Z.add raw stride) min_w stride (Z.sub beta 1) k
  else (raw, beta)

(** val af_rebase_pair : int -> int -> int -> int -> int * int **)

let af_rebase_pair raw min_w max_w stride =
  let (r1, b1) =
    rebase_up_fuel 0 raw max_w stride 0 (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S O))))))))))))))))
  in
  rebase_dn_fuel 0 r1 min_w stride b1 (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S O))))))))))))))))

(** val af_sbp16_mul : int -> int -> int * int **)

let af_sbp16_mul a b =
  af_rebase_pair (line_add sbp16_one a b) sbp16_msb sbp16_mask sbp16_q

(** val af_sbp16_div : int -> int -> int * int **)

let af_sbp16_div a b =
  af_rebase_pair (line_sub sbp16_one a b) sbp16_msb sbp16_mask sbp16_q

(** val af_sbp16_recip : int -> int * int **)

let af_sbp16_recip a =
  af_rebase_pair (line_reflect sbp16_one a) sbp16_msb sbp16_mask sbp16_q

(** val af_sbp16_sqrt : int -> int **)

let af_sbp16_sqrt a =
  Z.add sbp16_one (Z.div (Z.sub a sbp16_one) ((fun p->2*p) 1))

(** val af_sbp16_neg : int -> int **)

let af_sbp16_neg a =
  Z.modulo (Z.sub (Z.sub (Z.mul ((fun p->2*p) 1) sbp16_msb) 1) a)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) 1))))))))))))))))

(** val af_sbp16_add : int -> int -> int * int **)

let af_sbp16_add a b =
  let da =
    if Z.leb sbp16_msb a
    then Z.sub a sbp16_msb
    else Z.opp (Z.sub (Z.sub sbp16_msb 1) a)
  in
  let db =
    if Z.leb sbp16_msb b
    then Z.sub b sbp16_msb
    else Z.opp (Z.sub (Z.sub sbp16_msb 1) b)
  in
  let s = Z.add da db in
  let raw =
    if Z.leb 0 s then Z.add sbp16_msb s else Z.add (Z.sub sbp16_msb 1) s
  in
  af_rebase_pair raw 0 sbp16_mask sbp16_msb

(** val af_sbp16_sub : int -> int -> int * int **)

let af_sbp16_sub a b =
  af_sbp16_add a (af_sbp16_neg b)

(** val af_word_hist_shift : int -> int list -> int list **)

let af_word_hist_shift m scores =
  map (fun s -> fst (af_sbp16_sub s m)) scores

(** val af_word_hist_sum : int list -> int **)

let rec af_word_hist_sum = function
| [] -> sbp16_msb
| s :: rest -> fst (af_sbp16_add s (af_word_hist_sum rest))

(** val af_p16_pack : int -> int -> int **)

let af_p16_pack rho theta =
  Z.add
    (Z.mul
      (Z.modulo rho ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
        ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))))))))
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))))))))
    (Z.modulo theta ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))))))))

(** val af_p16_rho : int -> int **)

let af_p16_rho w =
  Z.modulo
    (Z.div w ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))))))))
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))))))

(** val af_p16_theta : int -> int **)

let af_p16_theta w =
  Z.modulo w ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))))))

(** val af_p16_mul : int -> int -> int * int **)

let af_p16_mul a b =
  let (rr, bb) =
    af_rebase_pair (Z.sub (Z.add (af_p16_rho a) (af_p16_rho b)) p16_r_mid) 0
      p16_r_max p16_r_half
  in
  let tt = Z.modulo (Z.add (af_p16_theta a) (af_p16_theta b)) p16_t_mod in
  ((af_p16_pack rr tt), bb)

(** val af_p16_div : int -> int -> int * int **)

let af_p16_div a b =
  let (rr, bb) =
    af_rebase_pair (Z.add (Z.sub (af_p16_rho a) (af_p16_rho b)) p16_r_mid) 0
      p16_r_max p16_r_half
  in
  let tt = Z.modulo (Z.sub (af_p16_theta a) (af_p16_theta b)) p16_t_mod in
  ((af_p16_pack rr tt), bb)

(** val af_p16_conj : int -> int **)

let af_p16_conj w =
  af_p16_pack (af_p16_rho w) (Z.modulo (Z.opp (af_p16_theta w)) p16_t_mod)

(** val af_p16_rot90 : int -> int **)

let af_p16_rot90 w =
  af_p16_pack (af_p16_rho w)
    (Z.modulo
      (Z.add (af_p16_theta w) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
        ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))))))
      p16_t_mod)

(** val af_p16_sqrt : int -> int **)

let af_p16_sqrt w =
  af_p16_pack
    (Z.add p16_r_mid
      (Z.div (Z.sub (af_p16_rho w) p16_r_mid) ((fun p->2*p) 1)))
    (Z.div (af_p16_theta w) ((fun p->2*p) 1))

type alphaFoldWordCyl = { afw_dist_sbp16 : int; afw_beta : int;
                          afw_phi_p16 : int; afw_psi_p16 : int;
                          afw_omega_p16 : int; afw_hist_sbp16 : int list }

(** val af_word_cyl_intercept :
    int -> int -> int -> int -> int -> int list -> alphaFoldWordCyl **)

let af_word_cyl_intercept dist_w beta phi_p16 psi_p16 omega_p16 hist =
  { afw_dist_sbp16 =
    (Z.modulo dist_w ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) 1)))))))))))))))));
    afw_beta = beta; afw_phi_p16 =
    (Z.modulo phi_p16 ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) 1)))))))))))))))));
    afw_psi_p16 =
    (Z.modulo psi_p16 ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) 1)))))))))))))))));
    afw_omega_p16 =
    (Z.modulo omega_p16 ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))))))))))))))));
    afw_hist_sbp16 = hist }

(** val af_word_cyl_rotate :
    int -> int -> int -> alphaFoldWordCyl -> alphaFoldWordCyl **)

let af_word_cyl_rotate dphi dpsi domega c =
  let rphi = fst (af_p16_mul c.afw_phi_p16 (af_p16_pack p16_r_mid dphi)) in
  let rpsi = fst (af_p16_mul c.afw_psi_p16 (af_p16_pack p16_r_mid dpsi)) in
  let rom = fst (af_p16_mul c.afw_omega_p16 (af_p16_pack p16_r_mid domega)) in
  { afw_dist_sbp16 = c.afw_dist_sbp16; afw_beta = c.afw_beta; afw_phi_p16 =
  rphi; afw_psi_p16 = rpsi; afw_omega_p16 = rom; afw_hist_sbp16 =
  c.afw_hist_sbp16 }

(** val af_word_cyl_rebase :
    int -> int -> alphaFoldWordCyl -> alphaFoldWordCyl **)

let af_word_cyl_rebase scale_sbp16 m_sbp16 c =
  let (dw, db) = af_sbp16_mul c.afw_dist_sbp16 scale_sbp16 in
  { afw_dist_sbp16 = dw; afw_beta = (Z.add c.afw_beta db); afw_phi_p16 =
  c.afw_phi_p16; afw_psi_p16 = c.afw_psi_p16; afw_omega_p16 = c.afw_omega_p16;
  afw_hist_sbp16 = (af_word_hist_shift m_sbp16 c.afw_hist_sbp16) }
