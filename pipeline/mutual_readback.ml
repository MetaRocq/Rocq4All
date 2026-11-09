(* Diagnostic reader for an already checked raw environment. Successful
   inventory reading does not establish source-file equality or validity. *)
let force p = p.Partial.value (Obj.repr ())
let name (_,s) = Byte_string.to_string s
let () =
 if Array.length Sys.argv < 2 || Array.length Sys.argv > 3 then (prerr_endline "usage: mutual_readback.exe checked.ndjson [source.ndjson]"; exit 2);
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
  if Array.length Sys.argv = 3 then (
    let compared = ref 0 in
    match LeanFormat.parse_lean (Byte_string.read_snapshot Sys.argv.(2)) with
    | None -> incr failures; prerr_endline "cannot parse source for comparison"
    | Some source ->
      (match LeanMutualTranslate.mutual_resolve_lines LeanTranslate.rs_init [] source.LeanAst.lf_lines with
      | LeanQuotient.IOk (resolved,groups) ->
        let declarations = Stdlib.List.rev resolved.LeanTranslate.rs_decls in
        let heads = LeanNorm.heads_of declarations in
        Stdlib.List.iter (function
        | LeanTranslate.XDInd i when LeanMutualTranslate.mutual_group_for groups i.LeanTranslate.xi_name <> None ->
          Stdlib.List.iter (fun r ->
            let key = LeanQuotient.kn_rec r.LeanTranslate.xrec_name BinNums.N0 in
            let expected = LeanNorm.canon_rec_at heads
              (Stdlib.List.map (fun c -> LeanNorm.canon_name c.LeanTranslate.xk_name) i.LeanTranslate.xi_ctors)
              BinNums.N0 r in
            let actual = match LeanBack.lookup g key, LeanMutualBack.mutual_back_environment g key false with
            | Some (Ast.Env.ConstantDecl c),Some be -> LeanMutualBack.mutual_back_rec g be key c
            | _ -> None in
            incr compared;
            (match expected,actual with
            | Some e,Some (_,a) when LeanNorm.xrec_eqb e a -> ()
            | _ -> incr failures; Printf.eprintf "canonical source recursor mismatch: %s\n%!" (name key))
          ) i.LeanTranslate.xi_recs
        | _ -> ()) declarations;
        if !compared = 0 && !blocks > 0 then (incr failures; prerr_endline "source supplies no native mutual recursors to compare");
        Printf.printf "canonical_source_recursors=%d\n%!" !compared
      | _ -> incr failures; prerr_endline "cannot resolve source for comparison"));
  Printf.printf "blocks=%d recursors=%d unreadable=%d\n%!" !blocks !recursors !failures;
  if !failures > 0 then exit 1
 | _ -> prerr_endline "cannot import checked raw environment"; exit 2
