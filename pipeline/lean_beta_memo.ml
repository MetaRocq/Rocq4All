(* Distributed under the terms of the MIT license. *)
(* Sharing only: [compute] must return the contractum
   [LeanQuotient.subst0 [x] b] of this exact argument and body; the equality
   is a proof argument at the Rocq call site ([LeanTranslate.beta_subst_shared]).
   A hit requires the physically same argument and the physically same body,
   which are immutable, so it returns a value computed for the same arguments
   of a pure function. *)
module Key = struct
  type t = Ast.term * Ast.term
  let equal (x, b) (x', b') = x == x' && b == b'
  let hash (x, b) = Hashtbl.hash (Syntax_sharing.hash x, Syntax_sharing.hash b)
end
module Table = Hashtbl.Make (Key)

let capacity = 4096
let table : Ast.term Table.t = Table.create 256

let share (x : Ast.term) (b : Ast.term) (compute : unit -> Ast.term) : Ast.term =
  let key = (x, b) in
  match Table.find_opt table key with
  | Some value -> value
  | None ->
      let value = compute () in
      if Table.length table >= capacity then Table.reset table;
      Table.add table key value;
      value
