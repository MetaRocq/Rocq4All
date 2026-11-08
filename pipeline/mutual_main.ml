(* Experimental translation, followed by the unchanged public kernel checker.
   Obj.repr () supplies only erased execution evidence, not a Rocq definedness
   certificate. The shell is trusted extraction plumbing. *)
let force computation = computation.Partial.value (Obj.repr ())
let fail code label message = Printf.eprintf "%s: %s\n%!" label message; exit code
let () =
  if Array.length Sys.argv <> 3 then fail 2 "USAGE" "mutual_checker.exe input.ndjson output.ndjson";
  try
    let input = Byte_string.read_snapshot Sys.argv.(1) in
    match force (TemplateMutualImport.run_mutual_import
        TemplateDirectUnguardedGuard.direct_unguarded_template_guard true input) with
    | TemplateMutualImport.MutualAccepted checked ->
        let output = ExportJsonEnv.print_env checked in
        let ch = open_out_bin Sys.argv.(2) in
        (try Byte_string.output ch output; close_out ch with exn -> close_out_noerr ch; raise exn);
        print_endline "ACCEPT (experimental mutual import; no Lean round-trip claim)"
    | TemplateMutualImport.MutualRejected -> fail 1 "REJECT" "kernel declaration checking failed"
    | TemplateMutualImport.MutualImportFailure (LeanTranslate.ImportDeclined message) ->
        fail 2 "DECLINED" (Byte_string.to_string message)
    | TemplateMutualImport.MutualImportFailure (LeanTranslate.ImportRejected message) ->
        fail 1 "IMPORT REJECTED" (Byte_string.to_string message)
    | TemplateMutualImport.MutualImportFailure LeanTranslate.ImportParseError -> fail 2 "PARSE ERROR" "invalid Lean export"
    | TemplateMutualImport.MutualImportFailure (LeanTranslate.ImportOk _) -> fail 3 "ERROR" "unexpected successful failure result"
  with exn -> fail 3 "ERROR" (Printexc.to_string exn)
