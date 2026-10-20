(* export_tests.exe DIR: write [Inputs.export_tests], the quoted test
   environments printed by the extracted [print_env], to DIR/NAME.r4a. *)
let () =
  let dir = if Array.length Sys.argv > 1 then Sys.argv.(1) else "." in
  Stdlib.List.iter (fun (name, text) ->
      let path = Filename.concat dir (Shell.of_bytestring name ^ ".r4a") in
      Out_channel.with_open_bin path (fun oc ->
          Out_channel.output_string oc (Shell.of_bytestring text));
      print_endline path)
    Inputs.export_tests
