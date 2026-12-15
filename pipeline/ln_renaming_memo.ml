(* Distributed under the terms of the MIT license. *)

(* A cache belongs to one traversal with a fixed renaming function.
   A binder changes the cutoff, even when both branches share the input. *)
module Key = struct
  type t = Datatypes.nat * Ast.term
  let equal (i, t) (j, u) = t == u && (i == j || i = j)
  let hash (_, t) = Syntax_sharing.hash t
end
module Table = Hashtbl.Make (Key)

(* The extracted module aliases expose the Rocq unit token. Keep the
   traversal's table dynamically scoped in the single-threaded checker.
   Nested traversals and exceptions restore the exact previous table. *)
let current : Ast.term Table.t option ref = ref None

let with_renaming run =
  let previous = !current in
  current := Some (Table.create 16);
  Fun.protect ~finally:(fun () -> current := previous) run

let share () depth raw compute =
  match !current with
  | None -> compute ()
  | Some cache ->
      let key = depth, raw in
      match Table.find_opt cache key with
      | Some result ->
          if !Whnf_memo.check && compute () <> result then
            failwith "LN renaming replay mismatch";
          result
      | None ->
          let result = compute () in
          if Table.length cache < 65_536 then Table.replace cache key result;
          result

(* Keep LN names unary. The separately extracted outer_lookup only uses a
   machine index for the length of an actual suffix of the context. *)
let index_mode = Sys.getenv_opt "ROCQ4ALL_NATIVE_INDICES"
let zero = function Datatypes.O -> true | Datatypes.S _ -> false
let pred = function Datatypes.O -> Datatypes.O | Datatypes.S i -> i

let lookup encoded name =
  let reference () =
    let size = Datatypes.length encoded in
    if PeanoNat.Nat.ltb Datatypes.O name && PeanoNat.Nat.leb name size then
      List.nth_error encoded (Nat.sub size name)
    else None in
  if index_mode = Some "0" then reference () else
  let answer = Ln_replay_policy.outer_lookup zero pred encoded name in
  if index_mode = Some "check" then begin
    match answer, reference () with
    | None, None -> ()
    | Some a, Some b when a == b -> ()
    | _ -> failwith "native LN lookup mismatch"
  end;
  answer
