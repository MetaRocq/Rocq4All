(* The trusted shell around the extracted pipeline:
     checker.exe [--sprop | --prop] INPUT OUTPUT
   reads INPUT, an environment file of the rocq4all dialect of the
   lean4export NDJSON format (export/FORMAT.md), runs
   [Driver.run_checker_sprop] (with --sprop, the default: checker flags
   [sprop_checker_flags], SProp and no Prop) or
   [Driver.run_checker_prop] (with --prop: [prop_checker_flags], Prop and no
   SProp) and, on acceptance, writes the printed environment to OUTPUT, in
   the same dialect.
   [checker_main_bounded_sound] specifies both; what is trusted besides is
   this file, [shell.ml] and what [Driver.v] lists.  Exit codes: 0 accept,
   1 reject, 2 parse error, 3 usage. *)
open TemplateExportPipeline

let usage () =
  prerr_endline "usage: checker.exe [--sprop | --prop] INPUT OUTPUT\n\
    \  INPUT and OUTPUT are rocq4all NDJSON files (export/FORMAT.md)\n\
    \  --sprop  check with sprop_checker_flags (SProp, no Prop; the default)\n\
    \  --prop   check with prop_checker_flags (Prop, no SProp)";
  exit 3

let () =
  let run, input, output =
    match Sys.argv with
    | [| _; input; output |] | [| _; "--sprop"; input; output |] ->
      Driver.run_checker_sprop, input, output
    | [| _; "--prop"; input; output |] -> Driver.run_checker_prop, input, output
    | _ -> usage ()
  in
  let text = In_channel.with_open_bin input In_channel.input_all in
  match run (Shell.to_bytestring text) with
  | CheckAccepted out ->
    Out_channel.with_open_bin output (fun oc ->
        Out_channel.output_string oc (Shell.of_bytestring out));
    print_endline "ACCEPT"; exit 0
  | CheckRejected -> print_endline "REJECT"; exit 1
  | CheckParseError -> print_endline "PARSE ERROR"; exit 2
