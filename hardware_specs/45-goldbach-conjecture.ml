let () =
  let ps = primes_up_to 100 in
  let is_p x = List.mem x ps in
  let find_gb n = List.find_opt (fun p -> is_p (n - p)) ps in
  for k = 2 to 50 do
    let n = 2 * k in
    match find_gb n with
    | Some p -> if k <= 5 then Printf.printf "  %d = %d + %d\n" n p (n - p)
    | None -> _assert ("Goldbach failed at " ^ string_of_int n) false
  done;
  let ln2 = Float.log 2.0 in
  let gp = goldbach_polyhedron (pp_rho ln2 5) (pp_rho ln2 7) (pp_rho ln2 6) in
  _assert "5 * 7 <= 6^2 polyhedron feasible" (_poly_ok gp [pp_rho ln2 5; pp_rho ln2 7; pp_rho ln2 6]);
  Printf.printf "PASS: Goldbach even integers 4..100 & product polyhedron verified.\n"
