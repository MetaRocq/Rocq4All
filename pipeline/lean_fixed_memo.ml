(* Distributed under the terms of the MIT license. *)
(* Sharing only: [compute] returns [annotation_fixed t] for this exact term
   (its Rocq type {b | b = annotation_fixed t} at the call site
   [LeanTranslate.annotation_fixed_shared] states it). A hit requires the
   physically same term, which is immutable, so it returns a value computed
   for the same argument of a pure function. *)
module Key = struct
  type t = Ast.term
  let equal = ( == )
  let hash t = Syntax_sharing.hash t
end
module Table = Hashtbl.Make (Key)

let capacity = 65536
let table : bool Table.t = Table.create 1024

let share (t : Ast.term) (compute : unit -> bool) : bool =
  match Table.find_opt table t with
  | Some value -> value
  | None ->
      let value = compute () in
      if Table.length table >= capacity then Table.reset table;
      Table.add table t value;
      value
