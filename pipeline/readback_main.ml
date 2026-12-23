(* Distributed under the terms of the MIT license. *)
(* The Nested policy applies to both input dialects. Only a completed
   computation has a verdict. The dummy argument forces its erased value. *)
open TemplateExportPipeline

let usage () =
  prerr_endline "usage: readback_checker.exe [--sprop | --prop] [--lean | --rocq] INPUT [OUTPUT]";
  exit 3

let verdict label code = print_endline label; exit code
let decline msg = prerr_endline msg; verdict "DECLINED" 2

let rec parse flags dialect files = function
  | "--sprop" :: rest when flags = None -> parse (Some true) dialect files rest
  | "--prop" :: rest when flags = None -> parse (Some false) dialect files rest
  | "--lean" :: rest when dialect = None -> parse flags (Some ImportUnified.DLean) files rest
  | "--rocq" :: rest when dialect = None -> parse flags (Some ImportUnified.DRocq) files rest
  | arg :: _ when Stdlib.String.starts_with ~prefix:"-" arg -> usage ()
  | path :: rest -> parse flags dialect (path :: files) rest
  | [] ->
      match files with
      | [input] -> flags <> Some false, dialect, input, None
      | [output; input] -> flags <> Some false, dialect, input, Some output
      | _ -> usage ()

let () =
  let sprop, dialect, input, output =
    parse None None [] (Stdlib.List.tl (Array.to_list Sys.argv)) in
  try
    let s = Byte_string.read_snapshot input in
    (match dialect, ImportUnified.detect_dialect s with
     | Some expected, Some actual when expected <> actual -> decline "unexpected input dialect"
     | _ -> ());
    let result = ReadbackPipeline.ReadbackPipeline.check sprop s in
    match result.Partial.value (Obj.repr ()) with
    | CheckAccepted out ->
        Stdlib.Option.iter (fun path ->
          Out_channel.with_open_bin path (fun oc -> Byte_string.output oc out)) output;
        verdict "ACCEPT" 0
    | CheckRejected -> verdict "REJECT" 1
    | CheckImportRejected msg -> prerr_endline (Byte_string.to_string msg); verdict "REJECT" 1
    | CheckDeclined msg -> decline (Byte_string.to_string msg)
    | CheckParseError -> verdict "PARSE ERROR" 2
  with
  | Stack_overflow -> decline "recursion stack exhausted"
  | Out_of_memory -> decline "out of memory"
  | Sys_error msg -> decline msg
  | Unix.Unix_error (error, call, path) ->
      decline (call ^ " " ^ path ^ ": " ^ Unix.error_message error)
