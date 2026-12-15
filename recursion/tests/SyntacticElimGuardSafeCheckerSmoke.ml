(* The argument occupies the erased definedness proof position. A timeout is
   an incomplete run. Only a returned None is a rejection. *)
let check run label expected fixture =
  let input =
    match fixture with
    | Datatypes.Some input -> input
    | Datatypes.None -> failwith ("Unable to build fixture: " ^ label)
  in
  let computation = run input in
  let accepted =
    match computation.Partial.value (Obj.repr ()) with
    | Datatypes.Some _ -> true
    | Datatypes.None -> false
  in
  if accepted <> expected then
    failwith (Printf.sprintf "%s: expected acceptance %b, got %b" label expected accepted);
  Printf.printf "PASS %s\n%!" label

let () =
  let open SyntacticElimGuardSafeCheckerTests in
  let check_without_guard label = check syntactic_unguarded_run label true in
  let check = check syntactic_elim_guard_run in
  check "generated natural-number eliminator" true generated_nat;
  check "generated parameterized eliminator" true generated_list;
  check "generated indexed eliminator" true generated_vector;
  check "generated mutual eliminator" true generated_forest;
  check "generated polymorphic eliminator" true generated_polymorphic;
  check "ordinary recursive addition" false ordinary_recursion;
  check "altered method application" false altered_method;
  check "cofixpoint" false cofixpoint;
  check "nested inductive" false nested_inductive;
  check_without_guard "ordinary recursive addition with permissive guard" ordinary_recursion;
  check_without_guard "altered method with permissive guard" altered_method
