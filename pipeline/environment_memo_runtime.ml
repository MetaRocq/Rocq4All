(* Distributed under the terms of the MIT license. *)
module Types = TemplateEnvironmentMemoTypes.TemplateEnvironmentMemoTypes
module C = TemplateEnvironmentClosure.TemplateEnvironmentClosure
module M = TemplateEnvironmentMachine.TemplateEnvironmentMachine
module Buckets = Map.Make(Stdlib.Int)
type t = Types.entry list Buckets.t
let empty = Buckets.empty
(* Only representation shape enters the bucket hash: reflected primitive
   equality and erased proof fields need not coincide with OCaml's payload
   hashing. Collisions always use exact certified configuration equality. *)
let bounded_length limit values =
 let rec loop count = function
 | [] -> count
 | _::_ when count=limit -> count
 | _::tail -> loop (count+1) tail in loop 0 values
let term_tag = function
 | Ast.Rocq_tRel _ -> 0 | Ast.Rocq_tVar _ -> 1 | Ast.Rocq_tEvar _ -> 2
 | Ast.Rocq_tSort _ -> 3 | Ast.Rocq_tCast _ -> 4 | Ast.Rocq_tProd _ -> 5
 | Ast.Rocq_tLambda _ -> 6 | Ast.Rocq_tLetIn _ -> 7 | Ast.Rocq_tApp _ -> 8
 | Ast.Rocq_tConst _ -> 9 | Ast.Rocq_tInd _ -> 10 | Ast.Rocq_tConstruct _ -> 11
 | Ast.Rocq_tCase _ -> 12 | Ast.Rocq_tProj _ -> 13 | Ast.Rocq_tFix _ -> 14
 | Ast.Rocq_tCoFix _ -> 15 | Ast.Rocq_tInt _ -> 16 | Ast.Rocq_tFloat _ -> 17
 | Ast.Rocq_tString _ -> 18 | Ast.Rocq_tArray _ -> 19 | Ast.Rocq_tNat _ -> 20
let environment_tag = function
 | C.Rocq_identity _ -> 0 | C.Rocq_captured _ -> 1 | C.Rocq_shifted _ -> 2
let closure_tag = function
 | C.Rocq_code(body,environment) -> (term_tag body lsl 2) lor environment_tag environment
 | C.Rocq_variable _ -> 100 | C.Rocq_relocated _ -> 101
let hash = function
 | M.Rocq_seeking(focus,frames) -> (closure_tag focus lsl 8) lor bounded_length 15 frames
 | M.Rocq_ready(focus,prefix,frames) -> (closure_tag focus lsl 8) lor
   (bounded_length 15 prefix lsl 4) lor bounded_length 15 frames lor (1 lsl 16)
let add entry memo =
 let key = hash entry.Types.key in
 let bucket = match Buckets.find_opt key memo with Some entries -> entries | None -> [] in
 Buckets.add key (entry::bucket) memo
let lookup configuration memo =
 match Buckets.find_opt (hash configuration) memo with
 | None -> None
 | Some entries -> Stdlib.List.find_opt (fun entry -> Types.equal_configuration configuration entry.Types.key) entries
