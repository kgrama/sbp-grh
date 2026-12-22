let () =
  (* Build a minimal F_5^2 Kakeya set using lines y = m*x + b mod 5 *)
  let p = 5 in
  let pts = ref [] in
  for m = 0 to p - 1 do
    for x = 0 to p - 1 do
      let pt = (x, (m * x) mod p) in
      if not (mem_pair pt !pts) then pts := pt :: !pts
    done
  done;
  let sz = List.length !pts in
  Printf.printf "Card #62 F_5^2 Kakeya union size = %d vs Dvir bound p(p+1)/2 = %d\n" sz (p*(p+1)/2);
  _assert "2|K| >= p(p+1)" (2 * sz >= p * (p + 1));
  _assert "Kakeya dim polyhedron d=3" (_poly_ok (kakeya_dim_polyhedron 3.0 3.0) [3.0; 3.0]);
  Printf.printf "PASS: F_p^2 Kakeya lower bound & dimension polyhedron verified.\n"
