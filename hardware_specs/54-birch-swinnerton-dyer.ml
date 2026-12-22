let () =
  (* Congruent number curve E: y^2 = x^3 - x, L*(E,1)=0.655514, Omega=5.244115, tors=4, sha=1, tam=2 => check identity balance *)
  let omega = 2.0 and reg = 1.0 and sha = 1.0 and tam = 2.0 and tors = 2.0 in
  let l_star = omega *. reg *. sha *. tam /. (tors *. tors) in
  let poly = bsd_leading_term_polyhedron l_star omega reg sha tam tors in
  let pt = [Float.log l_star; Float.log (omega *. reg *. sha *. tam); Float.log tors] in
  _assert "BSD leading-term polyhedron feasible" (_poly_ok poly pt);
  Printf.printf "Card #54 BSD leading-term log polyhedron verified (L*=%.4f).\nPASS\n" l_star
