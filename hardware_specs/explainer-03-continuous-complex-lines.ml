let () =
  let y = 1.75 in
  let u = r_to_u y in
  let y' = u_to_R u in
  Printf.printf "E03 RP^1 homeomorphism: y=%.4f -> u=%.6f in (0,1) -> y'=%.6f\n" y u y';
  _assert "u_to_R (R_to_u y) = y" (_close ~tol:1e-9 y y' && u > 0.0 && u < 1.0);
  let r1 = 0.5 and t1 = 0.8 and r2 = -0.3 and t2 = 1.1 in
  let z1r = ccx_re 0.0 1.0 r1 t1 and z1i = ccx_im 0.0 1.0 r1 t1 in
  let z2r = ccx_re 0.0 1.0 r2 t2 and z2i = ccx_im 0.0 1.0 r2 t2 in
  let pr = ccx_re 0.0 1.0 (r1 +. r2) (t1 +. t2) and pi = ccx_im 0.0 1.0 (r1 +. r2) (t1 +. t2) in
  _assert "ccx_mul exact" (_close pr (z1r *. z2r -. z1i *. z2i) && _close pi (z1r *. z2i +. z1i *. z2r));
  let x = 1.25 in
  let ch = sbp_cosh x and sh = sbp_sinh x in
  Printf.printf "Hyperbolic identity at x=%.2f: cosh^2 - sinh^2 = %.12f\n" x (ch *. ch -. sh *. sh);
  _assert "sbp_hyperbola_id" (_close (ch *. ch -. sh *. sh) 1.0);
  Printf.printf "PASS: E03 continuous lines, RP^1 circle, L_C arithmetic & hyperbola verified.\n"
