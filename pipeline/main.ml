(* The trusted shell around the extracted pipeline:
     checker.exe INPUT OUTPUT
   reads INPUT, runs [Driver.run_checker] and, on acceptance, writes the
   printed environment to OUTPUT.  [checker_main_bounded_sound] specifies
   [run_checker]; what is trusted besides is this file, [shell.ml] and what
   [Driver.v] lists.  Exit codes: 0 accept, 1 reject, 2 parse error,
   3 usage. *)
open TemplateExportPipeline

let () =
  match Sys.argv with
  | [| _; input; output |] ->
    let text = In_channel.with_open_bin input In_channel.input_all in
    (match Driver.run_checker (Shell.to_bytestring text) with
     | CheckAccepted out ->
       Out_channel.with_open_bin output (fun oc ->
           Out_channel.output_string oc (Shell.of_bytestring out));
       print_endline "ACCEPT"; exit 0
     | CheckRejected -> print_endline "REJECT"; exit 1
     | CheckParseError -> print_endline "PARSE ERROR"; exit 2)
  | _ -> prerr_endline "usage: checker.exe INPUT OUTPUT"; exit 3
