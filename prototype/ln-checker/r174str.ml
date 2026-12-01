(* r174 MEASUREMENT ONLY, untrusted: side table for primitive string literals owned by the fast checker *)
let on = Sys.getenv_opt "R174STR" = Some "1"
type parts = { str_ty : Ast.term; of_list : Ast.term; list_ind : Kernames.inductive; list_u : Universes.Instance.t;
               char_ty : Ast.term; char_of_nat : Ast.term; nat_ind : Kernames.inductive }
let parts : parts option ref = ref None
let n_lit = ref 0 and n_bytes = ref 0
let () = at_exit (fun () -> if on then Printf.eprintf "R174 STR literals=%d bytes=%d parts=%b\n%!" !n_lit !n_bytes (!parts <> None))
