(* Inspect the final translated declarations before checking the open
   equations in guard_tests.py. A successful replay by itself could also
   mean that the importer kept the old recursive helper. *)
open Ast
open TemplateBasicAst

let import path =
  match Template_first.import (Unix.gettimeofday ()) (Some ImportUnified.DLean) path with
  | Ok (_, raw) -> raw.Env.declarations
  | Error _ -> failwith ("cannot import " ^ path)

let recursor decls family suffix mask =
  let name = Printf.sprintf "[\"%s\",\"%s\"]@%d" family suffix mask in
  let key = LeanQuotient.kn_rec
      (Stdlib.List.map (fun s -> LeanQuotient.NStr (Byte_string.of_string s))
         [family; suffix])
      (if mask = 0 then BinNums.N0 else BinNums.Npos BinNums.Rocq_xH) in
  match Stdlib.List.find_opt (fun (k, _) -> Kernames.Kername.eqb k key) decls with
  | Some (_, Env.ConstantDecl { Env.cst_body = Some body; _ }) -> body
  | _ -> failwith ("missing recursor " ^ name)

let rec strip = function
  | Rocq_tLambda (_, _, _, _, body) -> strip body
  | t -> t

let rec no_fix = function
  | Rocq_tFix _ | Rocq_tCoFix _ -> failwith "unexpected local fixpoint"
  | Rocq_tApp (_, _, f, xs) -> no_fix f; Stdlib.List.iter no_fix xs
  | Rocq_tLambda (_, _, _, a, b) | Rocq_tProd (_, _, _, a, b)
  | Rocq_tCast (_, _, a, _, b) -> no_fix a; no_fix b
  | Rocq_tLetIn (_, _, _, a, b, c) -> no_fix a; no_fix b; no_fix c
  | Rocq_tCase (_, _, _, p, x, bs) ->
    Stdlib.List.iter no_fix p.pparams;
    Stdlib.Option.iter (Stdlib.List.iter no_fix) p.pinvert;
    no_fix p.preturn; no_fix x;
    Stdlib.List.iter (fun b -> no_fix b.bbody) bs
  | Rocq_tProj (_, _, _, x) -> no_fix x
  | Rocq_tRel _ | Rocq_tSort _ | Rocq_tConst _ | Rocq_tInd _ | Rocq_tConstruct _ -> ()
  | _ -> failwith "unexpected term in recursor fixture"

let check_main t =
  match t with
  | Rocq_tFix (_, _, defs, _) ->
    Stdlib.List.iter (fun d -> no_fix d.dbody) defs
  | _ -> failwith "expected the main fixpoint"

let check_list t =
  no_fix t;
  match strip t with
  | Rocq_tApp (_, _, Rocq_tConst (_, _, k, _), [_; _; _; _; _])
    when Kernames.Kername.eqb k
        (LeanQuotient.kn_rec LeanTranslate.list_rec_name BinNums.N0) -> ()
  | _ -> failwith "expected List.rec applied to five arguments"

let () =
  let mutual = import Sys.argv.(1) in
  check_main (recursor mutual "NestedTree" "rec" 0);
  check_main (recursor mutual "NestedForest" "rec" 0);
  no_fix (recursor mutual "NestedTree" "rec_1" 0);
  check_list (recursor mutual "NestedTree" "rec_2" 0);
  check_list (recursor mutual "NestedTree" "rec_3" 0);
  let rose = import Sys.argv.(2) in
  Stdlib.List.iter (fun mask ->
    check_main (recursor rose "Rose" "rec" mask);
    no_fix (recursor rose "Rose" "rec_1" mask)) [0; 1];
  print_endline "List recursor shape tests passed"
