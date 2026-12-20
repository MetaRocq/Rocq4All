(* Distributed under the terms of the MIT license. *)

(* A table fixes the renaming function. The cutoff is still part of the
   key because a shared subtree may occur beneath different binders. *)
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

let with_table table run =
  let previous = !current in
  current := Some table;
  Fun.protect ~finally:(fun () -> current := previous) run

let with_renaming run = with_table (Table.create 16) run

(* Only indexed_action is determined by this triple. Physical identity is
   used for syntax, never for comparing the numeric operation parameters.
   Arbitrary map_free functions continue to get a private traversal. *)
module Operations = Hashtbl.Make (struct
  type t = bool * Datatypes.nat * Datatypes.nat
  let equal (close, size, count) (close', size', count') =
    close = close' && size = size' && count = count'
  let hash = Hashtbl.hash
end)
type entry = { table : Ast.term Table.t; mutable accounted : int }
let indexed : entry Operations.t = Operations.create 16
let retained = ref 0
let clear_indexed () =
  if Operations.length indexed <> 0 then Operations.reset indexed;
  retained := 0
let () = Whnf_memo.on_scope_end clear_indexed
let enabled = Sys.getenv_opt "ROCQ4ALL_LN_INDEXED_RENAMING" <> Some "0"

let with_indexed_renaming closing size count run =
  if not enabled || !Whnf_memo.active = None then with_renaming run else
  let op = closing, size, count in
  (* Check the aggregate budget between traversals. The active traversal
     has its own hard limit and keeps its table even if a nested call
     evicts it. Only tables still in the pool count towards retention. *)
  if !retained >= 524_288 then clear_indexed ();
  let entry = match Operations.find_opt indexed op with
    | Some entry -> entry
    | None ->
        if Operations.length indexed >= 64 then clear_indexed ();
        let entry = { table = Table.create 16; accounted = 0 } in
        Operations.replace indexed op entry;
        entry in
  Fun.protect ~finally:(fun () ->
    match Operations.find_opt indexed op with
    | Some active when active == entry ->
        let count = Table.length entry.table in
        retained := !retained + count - entry.accounted;
        entry.accounted <- count
    | _ -> ())
    (fun () -> with_table entry.table run)

let share () depth raw compute =
  match !current with
  | None -> compute ()
  | Some cache ->
      let key = depth, raw in
      let store result () =
          (* The remaining subtrees can share large terms even after the
             first part of the traversal filled the table. Dropping old
             entries only causes recomputation under the same renaming. *)
          if Table.length cache >= 262_144 then Table.clear cache;
          Table.replace cache key result in
      let verify known actual () =
        if known <> actual then failwith "LN renaming replay mismatch" in
      Ln_replay_policy.replay (Table.find_opt cache key) !Whnf_memo.check compute
        store (fun () -> ()) verify (fun result () -> result) ()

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
