(* Name rendering depends only on the exact sequence of string and number
   components. Generated references often rebuild the same name, so physical
   identity alone would retain long chains of equal keys. *)
module Names = Hashtbl.Make (struct
  type t = LeanQuotient.lean_name
  let equal a b = a == b || LeanQuotient.name_eqb a b
  (* A bounded structural hash loses the distinguishing suffixes of
     long names. Mix the bytes of every component, including the last. *)
  let hash name =
    let h = ref 5381 in
    let mix x = h := (!h * 65599) lxor x in
    Stdlib.List.iter (function
      | LeanQuotient.NStr s ->
          mix 1; Byte_string.iter (fun c -> mix (Char.code c)) s
      | LeanQuotient.NNum n -> mix 2; mix (Hashtbl.hash n)) name;
    !h land max_int
end)

let current : Kernames.kername Names.t option ref = ref None

let share name compute =
  match !current with
  | None -> Lean_name_key_cache.share name compute
  | Some cache ->
      match Names.find_opt cache name with
      | Some key -> key
      | None ->
          let key = compute () in
          if Names.length cache >= 524288 then Names.clear cache;
          Names.add cache name key;
          key

let with_scope run =
  let previous = !current in
  current := Some (Names.create 4096);
  Fun.protect ~finally:(fun () -> current := previous) run
