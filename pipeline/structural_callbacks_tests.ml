(* Distributed under the terms of the MIT license. *)
(* Check the actual translated declarations. A recursor can contain more
   than one fixpoint, so record the decisions separately for each owner. *)
module B = TemplateBasicAst
module M = PCUICStructuralCallbacks.StructuralCallbacks
open Ast

let rec int_of_nat = function Datatypes.O -> 0 | Datatypes.S n -> 1 + int_of_nat n
let rec nat n = if n = 0 then Datatypes.O else Datatypes.S (nat (n - 1))

(* Under the callback binders, index [depth] refers to the singleton
   recursive block. Replace its decreasing argument with the original
   major, leaving all other arguments and the telescope untouched. *)
let same_major d =
  let position = int_of_nat d.B.rarg in
  let changes = ref 0 in
  let rec walk depth = function
    | Rocq_tLambda (_, _, na, ty, body) ->
        cached_Rocq_tLambda na ty (walk (depth + 1) body)
    | Rocq_tCase (_, _, ci, p, x, bs) ->
        let branch b =
          { b with bbody = walk (depth + Stdlib.List.length b.bcontext) b.bbody } in
        cached_Rocq_tCase ci p x (Stdlib.List.map branch bs)
    | Rocq_tApp (_, _, (Rocq_tRel (_, _, n) as f), args)
        when int_of_nat n = depth && depth > position ->
        let replace i arg =
          if i <> position then arg
          else (incr changes; cached_Rocq_tRel (nat (depth - position - 1))) in
        cached_Rocq_tApp f (Stdlib.List.mapi replace args)
    | Rocq_tApp (_, _, f, args) ->
        cached_Rocq_tApp (walk depth f) (Stdlib.List.map (walk depth) args)
    | t -> t
  in
  let d' = B.map_def Fun.id (walk 0) d in
  if !changes <> 1 then failwith "expected one recursive application in Expr.rec";
  d'

let targets = [
  "[\"Cslib\",\"Mech\",\"Expr\",\"rec\"]";
  "[\"Cslib\",\"Languages\",\"Mech\",\"Expr\",\"rec\"]";
  "[\"Cslib\",\"Mech\",\"FunCallEval\",\"EvalExpr\",\"rec\"]";
  "[\"Cslib\",\"StatefulProcesses\",\"Process\",\"rec\"]" ]

let run ~audit raw =
  let owner = ref "" and hits = Hashtbl.create 4 in
  let calls = ref 0 and added = ref 0 and mutations = ref 0 in
  let registrations = Oracle_registration_memo.create () in
  let completed = Option.map (fun state -> state.Driver.batch_checked) in
  let missed = ref 0 and recovered = ref 0 in
  let observe name prefix run =
    let run = Oracle_registration_memo.observe registrations completed name prefix run in
    { run with Partial.value = (fun proof ->
        owner := Byte_string.to_string (Kernames.string_of_kername name);
        run.Partial.value proof) } in
  let guard u decl retro ds co gamma defs =
    incr calls;
    let check g block = g u decl retro ds co gamma block in
    let before = check M.Base.template defs in
    let after = check M.template defs in
    if before && not after then failwith ("lost existing acceptance: " ^ !owner);
    if not after then begin
      incr missed;
      let view = check M.template (TemplateLeanGuard.LeanGuard.block defs) in
      if view then incr recovered;
      Printf.eprintf "Rejected %s (accepted after preprocessing: %b)\n%!" !owner view
    end;
    if after && not before then begin
      incr added;
      Stdlib.List.iter (fun k ->
        if String.starts_with ~prefix:("LeanDirect.Rec." ^ k ^ "@") !owner then begin
          Hashtbl.replace hits k ();
          if k = Stdlib.List.hd targets then
            match defs with
            | [d] ->
                if check M.template [same_major d] then failwith "accepted original major";
                incr mutations
            | _ -> failwith "expected a singleton Expr.rec block"
        end) targets
    end;
    (* Only the optional audit continues past failures using the production guard. *)
    if audit then check TemplateLeanGuard.lean_template_guard defs else after in
  let checked = Template_first.execute
      (Driver.template_first_check_with_guard guard true raw true observe) in
  (match checked with None -> failwith "rejected export" | Some _ -> ());
  Stdlib.List.iter (fun k -> if not (Hashtbl.mem hits k) then failwith ("missing " ^ k)) targets;
  if !mutations = 0 then failwith "missing negative control";
  if audit then
    Printf.printf "Production accepted. Callback guard missed %d calls, preprocessing recovered %d.\n%!"
      !missed !recovered;
  Printf.printf "Checked %d declarations, %d guard calls, %d additional successes, %d unchanged-major mutations rejected.\n%!"
    (Stdlib.List.length raw.Env.declarations) !calls !added !mutations

let () =
  let audit, path = match Sys.argv with
    | [|_; path|] -> false, path
    | [|_; "--audit"; path|] -> true, path
    | _ -> failwith "usage: structural_callbacks_tests.exe [--audit] export.ndjson"
  in
  match Template_first.import_with_dialect (Unix.gettimeofday ()) (Some ImportUnified.DLean) path with
  | Ok (_, _, raw) -> run ~audit raw
  | Error _ -> failwith "Lean import failed"
