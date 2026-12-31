
val negb : bool -> bool

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

val add : int -> int -> int

val mul : int -> int -> int

val sub : int -> int -> int

module Nat :
 sig
  val sub : int -> int -> int

  val divmod : int -> int -> int -> int -> int * int

  val div : int -> int -> int

  val modulo : int -> int -> int
 end

module Pos :
 sig
  val succ : Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add_carry : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_N : Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val iter : ('a1 -> 'a1) -> 'a1 -> Big_int_Z.big_int -> 'a1

  val div2 : Big_int_Z.big_int -> Big_int_Z.big_int

  val div2_up : Big_int_Z.big_int -> Big_int_Z.big_int

  val compare_cont :
    comparison -> Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val coq_Nsucc_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_Ndouble : Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_land : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val ldiff : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lxor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val iter_op : ('a1 -> 'a1 -> 'a1) -> Big_int_Z.big_int -> 'a1 -> 'a1

  val to_nat : Big_int_Z.big_int -> int

  val of_succ_nat : int -> Big_int_Z.big_int
 end

module Coq_Pos :
 sig
  val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_N : Big_int_Z.big_int -> Big_int_Z.big_int

  val testbit : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

module N :
 sig
  val succ_pos : Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_land : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val ldiff : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lxor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int
 end

module Coq_N :
 sig
  val testbit : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

module Z :
 sig
  val double : Big_int_Z.big_int -> Big_int_Z.big_int

  val succ_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val pred_double : Big_int_Z.big_int -> Big_int_Z.big_int

  val pos_sub : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val opp : Big_int_Z.big_int -> Big_int_Z.big_int

  val sub : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val compare : Big_int_Z.big_int -> Big_int_Z.big_int -> comparison

  val leb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val ltb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val eqb : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

  val to_nat : Big_int_Z.big_int -> int

  val of_nat : int -> Big_int_Z.big_int

  val of_N : Big_int_Z.big_int -> Big_int_Z.big_int

  val pos_div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div_eucl :
    Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int * Big_int_Z.big_int

  val div : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val modulo : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val div2 : Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftl : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val shiftr : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_land : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val coq_lxor : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val abs : Big_int_Z.big_int -> Big_int_Z.big_int

  val odd : Big_int_Z.big_int -> bool

  val testbit : Big_int_Z.big_int -> Big_int_Z.big_int -> bool
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : int -> int -> int list

val repeat : 'a1 -> int -> 'a1 list

val nth : int -> 'a1 list -> 'a1 -> 'a1

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

val w64 : Big_int_Z.big_int

val m64 : Big_int_Z.big_int

val u64 : Big_int_Z.big_int -> Big_int_Z.big_int

val rotl64 : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val nist_rc_64 : Big_int_Z.big_int list

val nist_rotc_64 : Big_int_Z.big_int list

val nist_pi_src : int -> int

val lane64 : Big_int_Z.big_int list -> int -> Big_int_Z.big_int

val k_col_parity : Big_int_Z.big_int list -> int -> Big_int_Z.big_int

val k_theta_d : Big_int_Z.big_int list -> int -> Big_int_Z.big_int

val keccak_theta : Big_int_Z.big_int list -> Big_int_Z.big_int list

val keccak_rho : Big_int_Z.big_int list -> Big_int_Z.big_int list

val keccak_pi : Big_int_Z.big_int list -> Big_int_Z.big_int list

val keccak_chi_lane : Big_int_Z.big_int list -> int -> Big_int_Z.big_int

val keccak_chi : Big_int_Z.big_int list -> Big_int_Z.big_int list

val keccak_iota :
  Big_int_Z.big_int list -> Big_int_Z.big_int -> Big_int_Z.big_int list

val keccak_round :
  Big_int_Z.big_int list -> Big_int_Z.big_int -> Big_int_Z.big_int list

val keccak_rollout :
  Big_int_Z.big_int list -> Big_int_Z.big_int list -> Big_int_Z.big_int list

val keccak_f1600 : Big_int_Z.big_int list -> Big_int_Z.big_int list

val set_lane :
  Big_int_Z.big_int list -> int -> Big_int_Z.big_int -> Big_int_Z.big_int list

val xor_byte_at :
  Big_int_Z.big_int list -> int -> int -> Big_int_Z.big_int list

val squeeze_bytes : Big_int_Z.big_int list -> int -> Big_int_Z.big_int list

val sponge_absorb_bytes :
  int -> Big_int_Z.big_int list -> int -> int list -> Big_int_Z.big_int
  list * int

val sponge_finalize : int -> int -> int list -> Big_int_Z.big_int list

val squeeze_loop :
  int -> Big_int_Z.big_int list -> int -> int -> Big_int_Z.big_int list

val sponge_squeeze_multi :
  int -> Big_int_Z.big_int list -> int -> Big_int_Z.big_int list

val sha3_256 : int list -> Big_int_Z.big_int list

val shake128 : int list -> int -> Big_int_Z.big_int list

val shake256 : int list -> int -> Big_int_Z.big_int list

val fALCON_H2P_Q : Big_int_Z.big_int

val fALCON_H2P_K : Big_int_Z.big_int

val falcon_h2p_loop :
  Big_int_Z.big_int list -> Big_int_Z.big_int list -> int -> int ->
  Big_int_Z.big_int list

val falcon_hash_to_point_n :
  int list -> int list -> int -> Big_int_Z.big_int list

val falcon_hash_to_point_512 : int list -> int list -> Big_int_Z.big_int list

val ntru_v1 :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int

val ntru_v2 :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int

val ntru_s1 :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val ntru_s2 :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int

val ntru_norm_sq : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val dg_log_w : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val fALCON512_Q : Big_int_Z.big_int

val fALCON512_BETA_SQ : Big_int_Z.big_int

val vec_norm_sq : Big_int_Z.big_int list -> Big_int_Z.big_int

val fQ : Big_int_Z.big_int

val fALCON_PSI_512 : Big_int_Z.big_int

val fALCON_PSI_INV_512 : Big_int_Z.big_int

val fALCON_INV_512 : Big_int_Z.big_int

val fq_norm : Big_int_Z.big_int -> Big_int_Z.big_int

val fq_add : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val fq_sub : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val fq_mul : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val fq_pow_pos : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val fq_pow : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val fq_inv : Big_int_Z.big_int -> Big_int_Z.big_int

val ntt_eval_point :
  Big_int_Z.big_int list -> Big_int_Z.big_int -> Big_int_Z.big_int

val ntt_eval_all :
  int -> Big_int_Z.big_int -> Big_int_Z.big_int list -> Big_int_Z.big_int list

val ntt_inv_all :
  int -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int list ->
  Big_int_Z.big_int list

val ntru_compute_pk_ntt :
  int -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int list -> Big_int_Z.big_int list -> Big_int_Z.big_int list
  option

val list_eq_z : Big_int_Z.big_int list -> Big_int_Z.big_int list -> bool

val ntru_check_pk_rel :
  int -> Big_int_Z.big_int -> Big_int_Z.big_int list -> Big_int_Z.big_int list
  -> Big_int_Z.big_int list -> bool

val ntru_check_basis_ntt :
  int -> Big_int_Z.big_int -> Big_int_Z.big_int list -> Big_int_Z.big_int list
  -> Big_int_Z.big_int list -> Big_int_Z.big_int list -> bool

val psi_4 : Big_int_Z.big_int

val psi_inv_4 : Big_int_Z.big_int

val inv_4 : Big_int_Z.big_int

val fALCON512_PK_HDR : Big_int_Z.big_int

val pack4_14 :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int list

val unpack4_14 : Big_int_Z.big_int list -> Big_int_Z.big_int list

val pack_14_list : Big_int_Z.big_int list -> Big_int_Z.big_int list

val unpack_14_list : Big_int_Z.big_int list -> Big_int_Z.big_int list

val falcon_pk_encode : Big_int_Z.big_int list -> Big_int_Z.big_int list

val falcon_pk_decode : Big_int_Z.big_int list -> Big_int_Z.big_int list option

val fALCON512_SIG_HDR : Big_int_Z.big_int

val low7_bits : Big_int_Z.big_int -> int -> bool list

val gr_encode_coeff : Big_int_Z.big_int -> bool list

val bits_to_z : bool list -> Big_int_Z.big_int -> Big_int_Z.big_int

val read_unary_zeros : bool list -> int -> (int * bool list) option

val gr_decode_coeff : bool list -> (Big_int_Z.big_int * bool list) option

val bits_to_bytes : bool list -> Big_int_Z.big_int list

val gr_encode_vec : Big_int_Z.big_int list -> bool list

val falcon_sig_encode_raw :
  Big_int_Z.big_int list -> Big_int_Z.big_int list -> Big_int_Z.big_int list

val center_sample_1d :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val dg_accept_int :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> bool

val sampler_z_from_bytes :
  Big_int_Z.big_int list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> (Big_int_Z.big_int * Big_int_Z.big_int list) option

val round_div_int :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val falcon_trapdoor_step :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int * Big_int_Z.big_int

val falcon_sig_norm_ok :
  Big_int_Z.big_int list -> Big_int_Z.big_int list -> bool

val falcon_sign_retry :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int list -> int ->
  (Big_int_Z.big_int * Big_int_Z.big_int) option

val falcon_sign_with_shake256 :
  int list -> int list -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int ->
  (Big_int_Z.big_int * Big_int_Z.big_int) option

val poly_split :
  Big_int_Z.big_int list -> Big_int_Z.big_int list * Big_int_Z.big_int list

val poly_merge :
  Big_int_Z.big_int list -> Big_int_Z.big_int list -> Big_int_Z.big_int list

val fF_SCALE : Big_int_Z.big_int

type ldl_tree =
| LDL_Leaf of Big_int_Z.big_int
| LDL_Node of Big_int_Z.big_int list * ldl_tree * ldl_tree

val ff_update_target :
  Big_int_Z.big_int list -> Big_int_Z.big_int list -> Big_int_Z.big_int list
  -> Big_int_Z.big_int list -> Big_int_Z.big_int list

val ff_sample :
  Big_int_Z.big_int -> Big_int_Z.big_int list -> Big_int_Z.big_int list ->
  ldl_tree -> (Big_int_Z.big_int list * Big_int_Z.big_int list) option

val sample_tree_n4 : ldl_tree
