(* Diagnostic reader for an already checked raw environment. Successful
   inventory reading does not establish source-file equality or validity. *)
let force p = p.Partial.value (Obj.repr ())
let name (_,s) = Byte_string.to_string s
let () =
 if Array.length Sys.argv <> 2 then (prerr_endline "usage: mutual_readback.exe checked.ndjson"; exit 2);
 let blocks = ref 0 and recursors = ref 0 and failures = ref 0 in
 let report key ok = if not ok then (incr failures; Printf.eprintf "cannot read %s\n%!" (name key)) in
 match force (LeanStream.import_env_stream (Byte_string.read_snapshot Sys.argv.(1))) with
 | LeanTranslate.ImportOk raw ->
  let g = LeanBack.benv_of raw in
  Stdlib.List.iter (fun (key,d) -> match d with
   | Ast.Env.InductiveDecl mb when Stdlib.List.length mb.Ast.Env.ind_bodies > 1 ->
     incr blocks;
     report key (match LeanMutualBack.mutual_back_environment g key true with
      | None -> false | Some be -> LeanMutualBack.mutual_back_block g be key mb <> None)
   | Ast.Env.ConstantDecl c ->
     (match c.Ast.Env.cst_body with
      | Some (Ast.Rocq_tFix (defs,_)) when Stdlib.List.length defs > 1 ->
       incr recursors;
       report key (match LeanMutualBack.mutual_back_environment g key false with
        | None -> false | Some be -> LeanMutualBack.mutual_back_rec g be key c <> None)
      | _ -> ())
   | _ -> ()) raw.Ast.Env.declarations;
  Printf.printf "blocks=%d recursors=%d unreadable=%d\n%!" !blocks !recursors !failures;
  if !failures > 0 then exit 1
 | _ -> prerr_endline "cannot import checked raw environment"; exit 2
