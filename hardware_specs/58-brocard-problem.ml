let rec fact n = if n <= 1 then 1 else n * fact (n - 1)
let () =
  let pairs = [(4, 5); (5, 11); (7, 71)] in
  List.iter (fun (n, m) ->
    let fn = fact n in
    Printf.printf "  %d! + 1 = %d = %d^2\n" n (fn + 1) m;
    _assert "Brown number identity" (fn + 1 = m * m)
  ) pairs;
  for n = 0 to 7 do
    let v = fact n + 1 in
    let r = int_of_float (Float.sqrt (float_of_int v)) in
    if r * r = v then _assert "Only Brown numbers < 8" (n = 4 || n = 5 || n = 7)
  done;
  Printf.printf "PASS: Brocard Brown numbers (4,5), (5,11), (7,71) & n<8 exhaustion verified.\n"
