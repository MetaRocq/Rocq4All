(* Distributed under the terms of the MIT license. *)
module Nodes = Ephemeron.K1.Make(struct
  type t = Ast.term
  let equal first second = first == second
  (* Native term nodes start with their cached hash. Limit traversal so keys
     never force a walk through an exponentially shared syntax DAG. *)
  let hash node = Hashtbl.hash_param 2 3 node
end)
let canonical_nodes = Nodes.create 1024
let canonical node compute =
  match Nodes.find_opt canonical_nodes node with
  | Some result -> result
  | None ->
      let result = compute () in
      Nodes.replace canonical_nodes node result;
      result
let clear_canonical_cache () = Nodes.clear canonical_nodes

module Identity = struct
  type t = Obj.t
  let equal first second = first == second
  let hash node = Hashtbl.hash_param 2 3 node
end
module Equal_pairs = Ephemeron.K2.Make(Identity)(Identity)
let closure_pairs = Equal_pairs.create 1024

(* Every use supplies exact equality of immutable data. Remembering positive
   results is context independent. Weak keys retain neither operand. Caching
   recursive pairs prevents independent, isomorphic DAGs expanding as trees. *)
let memo_equal table first second compute =
  if first == second then true else
  let keys = Obj.repr first, Obj.repr second in
  match Equal_pairs.find_opt table keys with
  | Some () -> true
  | None ->
      let result = compute () in
      if result then Equal_pairs.replace table keys ();
      result

let share_equality first second compute =
  if first == second then true else
  let node = Obj.repr first in
  (* Captured environments are branching blocks (tag 1, two fields). Cache
     these nodes; copying a leaf/code wrapper rarely creates reusable pairs.
     This is only a cache policy: every other pair executes the same exact
     equality computation, and every hit requires the original physical keys. *)
  if Obj.is_block node && Obj.tag node = 1 && Obj.size node = 2
  then memo_equal closure_pairs first second compute
  else compute ()

let term_equal (first:Ast.term) (second:Ast.term) compute =
  if first == second then true else compute ()

let identical first second = first == second
