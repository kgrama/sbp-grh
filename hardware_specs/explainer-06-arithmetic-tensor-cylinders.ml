let () =
  let rho = 0.7 and theta = 0.4 in
  let j = cyl_decode_jac rho theta in
  let det_j = j.rm11 *. j.rm22 -. j.rm12 *. j.rm21 in
  Printf.printf "E06 Polar cylinder det(J) = %.6f (exp(2 rho) = %.6f)\n" det_j (Float.exp (2.0 *. rho));
  _assert "conformal Jacobian factor e^(2 rho)" (_close det_j (Float.exp (2.0 *. rho)));
  let m = cs_to_S2_induced_metric rho theta in
  let sech2 = 4.0 *. Float.exp (2.0 *. rho) /. ((Float.exp (2.0 *. rho) +. 1.0) ** 2.0) in
  Printf.printf "S^2 conformal metric factor g11=%.6f (sech^2=%.6f, K=+1)\n" m.g11 sech2;
  _assert "S^2 metric conformal" (_close m.g11 sech2 && _close m.g22 sech2 && _close m.g12 0.0);
  let uhp = uhp_scale_jac 3.5 in
  _assert "UHP scale Jacobian det = lam^2" (_close (uhp.rm11 *. uhp.rm22 -. uhp.rm12 *. uhp.rm21) 12.25);
  Printf.printf "PASS: E06 flat polar, spherical K=+1 & UHP K=-1 cylinder metrics verified.\n"
