let popcount x =
  let rec go v c = if v = 0 then c else go (v lsr 1) (c + (v land 1)) in
  go x 0

let () =
  let wr = 4 and wt = 4 in
  let w = cx_word wt 6 11 in
  let r_inv = cx_recip wr wt w in
  let c_z = cx_conj wt w in
  let rad_z = cx_rad wr wt w in
  let comb = cx_rad wr wt c_z in
  Printf.printf "E02 L_C (4+4 bits): w=%d (rho=%d,theta=%d) recip=%d rad(conj)=%d\n"
    w (cx_rho wt w) (cx_theta wt w) r_inv comb;
  _assert "cx_rad o cx_conj = cx_recip" (r_inv = comb);
  _assert "cx_recip involutive" (cx_recip wr wt r_inv = w);
  _assert "cx_neg involutive" (cx_neg wt (cx_neg wt w) = w);
  let hc = 1 lsl 7 in
  let g_prev = gray_encode (hc - 1) and g_next = gray_encode hc in
  let dist = popcount (g_prev lxor g_next) in
  Printf.printf "Unit-circle Gray crossing %d -> %d: Hamming distance = %d bit(s)\n" g_prev g_next dist;
  _assert "1-bit Gray unit-circle crossing" (dist = 1 && gray_decode 8 g_next = hc);
  Printf.printf "PASS: E02 1D complex number line (Z2)^3 symmetries & 1-bit Gray spiral verified.\n"
