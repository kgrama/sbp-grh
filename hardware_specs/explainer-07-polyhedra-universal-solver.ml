let () =
  let hs = { hs_normal = [1.0; 1.0]; hs_rhs = 2.0 } in
  let x_star = [0.5; 0.5] in
  let x0 = [3.0; 2.0] in
  let x1 = proj_halfspace hs x0 in
  let d0 = hs_defect hs x0 and d1 = hs_defect hs x1 in
  let n0 = rvec_norm2 (rvec_sub x0 x_star) and n1 = rvec_norm2 (rvec_sub x1 x_star) in
  Printf.printf "E07 Blind Fejer projection: defect %.4f -> %.4f; dist2 %.4f -> %.4f\n" d0 d1 n0 n1;
  _assert "projected point feasible" (d1 <= 1e-12);
  _assert "Fejer monotone decrease" (n1 < n0);
  let poly = grh_polyhedron_4 2.0 3.0 1.0 0.5 in
  Printf.printf "GRH 3-halfspace polyhedron checked (%d halfspaces)\n" (List.length poly);
  _assert "GRH 3 halfspaces" (List.length poly = 3);
  Printf.printf "PASS: E07 P03e halfspace polyhedra & P03e1 Fejer contraction verified.\n"
