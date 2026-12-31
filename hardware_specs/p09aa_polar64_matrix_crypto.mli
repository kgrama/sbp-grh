
val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

val sub : int -> int -> int

module Pos :
 sig
  val succ : int -> int

  val add : int -> int -> int

  val add_carry : int -> int -> int

  val pred_double : int -> int

  val pred_N : int -> int

  val mul : int -> int -> int

  val iter : ('a1 -> 'a1) -> 'a1 -> int -> 'a1

  val div2 : int -> int

  val div2_up : int -> int

  val compare_cont : comparison -> int -> int -> comparison

  val compare : int -> int -> comparison

  val eqb : int -> int -> bool

  val coq_Nsucc_double : int -> int

  val coq_Ndouble : int -> int

  val coq_lxor : int -> int -> int
 end

module Coq_Pos :
 sig
  val eq_dec : int -> int -> bool
 end

module N :
 sig
  val succ_pos : int -> int

  val coq_lxor : int -> int -> int
 end

module Z :
 sig
  val double : int -> int

  val succ_double : int -> int

  val pred_double : int -> int

  val pos_sub : int -> int -> int

  val add : int -> int -> int

  val opp : int -> int

  val sub : int -> int -> int

  val mul : int -> int -> int

  val pow_pos : int -> int -> int

  val pow : int -> int -> int

  val compare : int -> int -> comparison

  val leb : int -> int -> bool

  val ltb : int -> int -> bool

  val eqb : int -> int -> bool

  val of_N : int -> int

  val pos_div_eucl : int -> int -> int * int

  val div_eucl : int -> int -> int * int

  val div : int -> int -> int

  val modulo : int -> int -> int

  val div2 : int -> int

  val shiftl : int -> int -> int

  val coq_lxor : int -> int -> int

  val pred : int -> int

  val eq_dec : int -> int -> bool

  val ones : int -> int
 end

val z_le_dec : int -> int -> bool

val z_le_gt_dec : int -> int -> bool

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val nth : int -> 'a1 list -> 'a1 -> 'a1

val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

val sbp_not : int -> int -> int

val not_sign : int -> int -> int

type pt = int * int

val ft : int -> int

val pack_polar : int -> pt -> int

val cyl_not_conj : int -> pt -> pt

val cyl_not_recip : int -> int -> pt -> pt

type sbp_kfmt = { kf_msb : int; kf_one : int; kf_q : int; kf_mask : int;
                  kf_top : int; kf_phase_mod : int; kf_signed : bool }

val kEM_Q : int

val kEM_Q_HALF : int

val kem_mod : int -> int

val kem_encode_bit : int -> int

val kem_decode_bit : int -> int

val p64_WR : int

val p64_WT : int

type polar64_word = int * int

type p64_vec = polar64_word list

type p64_mat = p64_vec list

val p64_zero : polar64_word

val p64_rho : polar64_word -> int

val p64_theta : polar64_word -> int

val p64_pack : polar64_word -> int

val p64_mul_word : polar64_word -> polar64_word -> polar64_word

val p64_conj_word : polar64_word -> polar64_word

val kfmt_mlkem512 : sbp_kfmt

val fALCON512_Q : int

val fALCON512_BETA_SQ : int

val vec_norm_sq : int list -> int

val p64_unpack : int -> polar64_word

val p64_rot90_word : polar64_word -> polar64_word

val p64_recip_word : polar64_word -> polar64_word

val p64_vec_add : p64_vec -> p64_vec -> p64_vec

val p64_dot : p64_vec -> p64_vec -> polar64_word

val p64_mat_vec : p64_mat -> p64_vec -> p64_vec

val p64_transpose_rows : int -> p64_mat -> p64_mat

val p64_vec_eq : p64_vec -> p64_vec -> bool

val p64_kem_encode_bit : int -> polar64_word

val p64_kem_decode_bit : polar64_word -> int

val p64_kem_keygen_mat : p64_mat -> p64_vec -> p64_vec -> p64_vec * p64_vec

val p64_kem_encaps_mat :
  p64_mat -> p64_vec -> p64_vec -> p64_vec -> polar64_word -> int ->
  p64_vec * polar64_word

val p64_kem_decaps_mat : p64_vec -> p64_vec -> polar64_word -> int

val p64_kem_fo_select_vec : bool -> p64_vec -> p64_vec -> p64_vec

val p64_fal_norm_sq : p64_vec -> int

val p64_fal_sign_mat : p64_mat -> p64_vec -> p64_vec -> p64_vec * p64_vec

val p64_fal_verify_mat : p64_mat -> p64_vec -> p64_vec -> p64_vec -> bool
