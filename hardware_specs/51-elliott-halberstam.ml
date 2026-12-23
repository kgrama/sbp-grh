let () =
  let x = 1000.0 and c0 = 2.0 and a = 1.0 in
  let err = c0 *. x /. (Float.log x) *. 0.9 in
  let poly = elliott_halberstam_polyhedron err x c0 a in
  let pt = [Float.log err; Float.log x; Float.log (Float.log x)] in
  _assert "EH polyhedron feasible" (_poly_ok poly pt);
  Printf.printf "Card #51 EH polyhedron verified feasible at X=1000, err=%.2f <= bound.\nPASS\n" err
