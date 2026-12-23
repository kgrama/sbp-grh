let () =
  let ln2 = Float.log 2.0 in
  let ps = primes_up_to 50 in
  Printf.printf "E05 Primes <= 50 (%d primes): [%s]\n" (List.length ps)
    (String.concat "; " (List.map string_of_int ps));
  _assert "15 primes <= 50" (List.length ps = 15);
  let r1 = pp_rho ln2 1 and r6 = pp_rho ln2 6 and r2 = pp_rho ln2 2 and r3 = pp_rho ln2 3 in
  Printf.printf "pp_rho(1)=%.6f pp_rho(2)+pp_rho(3)=%.6f pp_rho(6)=%.6f\n" r1 (r2 +. r3) r6;
  _assert "unit at mirror" (_close r1 0.0);
  _assert "pp_mul_is_add" (_close r6 (r2 +. r3));
  let ((sx, sy), sz) = pp_to_S2 ln2 7 in
  let norm2 = sx *. sx +. sy *. sy +. sz *. sz in
  Printf.printf "S^2 stereographic coord of p=7: (%.4f, %.4f, %.4f), |s|^2=%.12f\n" sx sy sz norm2;
  _assert "pp_to_S2 on unit sphere" (_close norm2 1.0);
  Printf.printf "PASS: E05 prime sieve, additive prime coordinates & S^2 lift verified.\n"
