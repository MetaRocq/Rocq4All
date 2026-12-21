(* Distributed under the terms of the MIT license. *)
(* Sharing only: [compute] must return one let-unfolding step
   [subst [lift0 1 body] k (lift 1 (S k) t)] of this exact body, index and
   term; the equality is a proof argument at the Rocq call site
   ([LeanTranslate.unfold_step_shared]). A hit requires the physically same
   body and term, which are immutable, and an equal index, so it returns a
   value computed for the same arguments of a pure function. *)
module Key = struct
  type t = Ast.term * Datatypes.nat * Ast.term
  let equal (b, k, t) (b', k', t') = b == b' && t == t' && k = k'
  let hash (b, _, t) = Hashtbl.hash (Syntax_sharing.hash b, Syntax_sharing.hash t)
end
module Table = Hashtbl.Make (Key)

let capacity = 16384
let table : Ast.term Table.t = Table.create 256

let share (body : Ast.term) (k : Datatypes.nat) (t : Ast.term) (compute : unit -> Ast.term) : Ast.term =
  let key = (body, k, t) in
  match Table.find_opt table key with
  | Some value -> value
  | None ->
      let value = compute () in
      if Table.length table >= capacity then Table.reset table;
      Table.add table key value;
      value
