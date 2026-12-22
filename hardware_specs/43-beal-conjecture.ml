let () =
  (* Near-miss Tijdeman-Zagier / Beal quality check: 2^7 + 17^3 = 71^2 -> hC=ln 5041, hr=ln(2*17*71) *)
  let hc = Float.log 5041.0 and hr = Float.log 2414.0 in
  let poly = beal_quality_polyhedron hc hr 1.5 in
  _assert "Beal quality in [12/11, 1.5] polyhedron" (_poly_ok poly [hc; hr]);
  Printf.printf "Card #43 Beal near-miss 2^7 + 17^3 = 71^2: quality ln(C)/ln(r)=%.4f in [12/11, 1.5]\nPASS: Beal quality polyhedron verified.\n" (hc /. hr)
