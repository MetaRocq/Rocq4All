(* Distributed under the terms of the MIT license. *)
(* Sharing only: the caller supplies the computation of the exact reference
   key, with its equality proof checked in Rocq before extraction. Names and
   their bytestring components are immutable. No environment-dependent data
   are stored here. *)
module Key = struct
  type t = LeanQuotient.lean_name
  let equal a b = a == b
  let hash name =
    let h = ref 5381 in
    let mix x = h := (!h * 65599) lxor x in
    Stdlib.List.iter (function
      | LeanQuotient.NStr s ->
          mix 1; Byte_string.iter (fun c -> mix (Char.code c)) s
      | LeanQuotient.NNum n -> mix 2; mix (Hashtbl.hash n)) name;
    !h land max_int
end
module Table = Ephemeron.K1.Make (Key)
module Recent = Ephemeron.K1.Make (struct
  type t = Key.t
  let equal = Key.equal
  let hash _ = 0
end)
let capacity = 8192
let values : Kernames.kername Table.t = Table.create capacity
let recent : Kernames.kername Recent.t = Recent.create 1
let share_weak name compute =
  match Recent.find_opt recent name with
  | Some value -> value
  | None ->
      let value = match Table.find_opt values name with
        | Some value -> value
        | None ->
            let value = compute () in
            if Table.length values >= capacity then Table.clear values;
            Table.replace values name value;
            value in
      Recent.clear recent;
      Recent.replace recent name value;
      value

(* Keep equal reconstructed names together only for one translation.
   The hash examines all components, including the final one. A collision
   still needs the exact comparison justified by reuse_name_key. *)
module Names = Hashtbl.Make (struct
  include Key
  let equal a b = a == b || LeanQuotient.name_eqb a b
end)

let mode = Sys.getenv_opt "ROCQ4ALL_LEAN_NAMES"
let active : Kernames.kername Names.t option ref = ref None

let with_scope run =
  if mode <> Some "1" && mode <> Some "check" then run () else
  let saved = !active in
  active := Some (Names.create 4096);
  Fun.protect ~finally:(fun () -> active := saved) run

let share name compute =
  match !active with
  | None -> share_weak name compute
  | Some cache ->
      match Names.find_opt cache name with
      | Some key ->
          if mode = Some "check" && not (Kernames.Kername.eqb key (compute ())) then
            failwith "Lean name rendering mismatch";
          key
      | None ->
          let key = compute () in
          if Names.length cache >= 524_288 then Names.clear cache;
          Names.add cache name key;
          key
