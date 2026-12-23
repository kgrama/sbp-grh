let () =
  let g = { g11 = 2.0; g12 = 0.0; g22 = 1.0 } in
  let a = (1.0, 1.0) and b = 1.0 and x = (2.0, 1.0) in
  let p = m2_proj_halfspace g a b x in
  let d0 = m2_hs_defect a b x and d1 = m2_hs_defect a b p in
  Printf.printf "Card #42 Metric Fejer proj: (%.2f,%.2f)->(%.3f,%.3f), defect %.3f->%.2e\n"
    (fst x) (snd x) (fst p) (snd p) d0 d1;
  _assert "Metric projection feasible" (d1 <= 1e-12 && d0 > 0.0);
  Printf.printf "PASS: Card #42 Riemannian tensor geometry projection verified.\n"
