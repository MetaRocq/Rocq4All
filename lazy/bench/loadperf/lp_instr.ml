(* RESULTS-load instrumentation (measurement only, not part of any build of
   record).  Shadows PartialLazy.computational_pfix_fast in the engine entry
   points (ValueTreeEngine / ValueTreeEntries) to time the Cload run (load)
   and the Cdr run (run) of every conversion call; shadows
   LazyFront.closure_step and VGTree.mk_lazy_prog_of to split the load.
   Totals on stderr at exit; one line per call to $LP_LOG if set. *)
let now () = Unix.gettimeofday ()
let rec nat_to_int (n : Datatypes.nat) acc = match n with Datatypes.O -> acc | Datatypes.S m -> nat_to_int m (acc + 1)
let n_load = ref 0 and n_run = ref 0 and n_load_none = ref 0 and n_run_none = ref 0
let t_load = ref 0. and t_run = ref 0. and t_closure = ref 0. and t_mk = ref 0.
let n_closure_steps = ref 0
let n_entry_cmp = ref 0 and n_entry_ty = ref 0 and n_entry_hd = ref 0
let sum_ng = ref 0 and sum_env = ref 0
let log = match Sys.getenv_opt "LP_LOG" with Some f -> Some (open_out f) | None -> None
let cur = ref ""          (* pending line of the current load *)
let t_start = now ()
let flush_line s = match log with Some oc -> output_string oc s; output_char oc '\n' | None -> ()
let timed_closure f = let t0 = now () in let r = f () in t_closure := !t_closure +. (now () -. t0); incr n_closure_steps; r
let timed_mk f = let t0 = now () in let r = f () in t_mk := !t_mk +. (now () -. t0); r
let wrap f sel fast a =
  let r = PartialLazy.computational_pfix_fast f sel fast a in
  match (Obj.magic a : ValueCall.ecall) with
  | ValueCall.Cload (_, decls, ctx, ts) ->
    { r with Partial.value = fun x ->
        let c0 = !t_closure and m0 = !t_mk and s0 = !n_closure_steps in
        let t0 = now () in let v = r.Partial.value x in let dt = now () -. t0 in
        incr n_load; t_load := !t_load +. dt;
        let ne = Stdlib.List.length decls in sum_env := !sum_env + ne;
        let ng = match (Obj.magic v : (ValueCall.pprog * Obj.t) option) with
          | Some (p, _) -> nat_to_int p.ValueCall.pp_P.LazyFront.lp_ng 0 | None -> incr n_load_none; -1 in
        if ng > 0 then sum_ng := !sum_ng + ng;
        if !cur <> "" then flush_line (!cur ^ "\t-\t-");
        cur := Printf.sprintf "%d\t%d\t%d\t%.6f\t%.6f\t%.6f\t%d" ne (Stdlib.List.length ctx) ng (dt *. 1e3)
                 ((!t_closure -. c0) *. 1e3) ((!t_mk -. m0) *. 1e3) (!n_closure_steps - s0);
        if ng < 0 then (flush_line (!cur ^ "\t-\t-"); cur := "");
        v }
  | ValueCall.Cdr _ ->
    { r with Partial.value = fun x ->
        let t0 = now () in let v = r.Partial.value x in let dt = now () -. t0 in
        incr n_run; t_run := !t_run +. dt;
        let none = Obj.is_int (Obj.repr v) in
        if none then incr n_run_none;
        flush_line (!cur ^ Printf.sprintf "\t%.6f\t%s" (dt *. 1e3) (if none then "none" else "some")); cur := "";
        v }
  | _ -> r
let () = at_exit (fun () ->
  if !cur <> "" then flush_line (!cur ^ "\t-\t-");
  (match log with Some oc -> close_out oc | None -> ());
  Printf.eprintf "LP entries compare %d types %d head %d\n" !n_entry_cmp !n_entry_ty !n_entry_hd;
  Printf.eprintf "LP total_s %.4f loads %d (none %d) load_ms %.3f [closure %.3f (%d steps) mk_prog %.3f] runs %d (none %d) run_ms %.3f sum_env %d sum_ng %d\n%!"
    (now () -. t_start) !n_load !n_load_none (!t_load *. 1e3) (!t_closure *. 1e3) !n_closure_steps (!t_mk *. 1e3)
    !n_run !n_run_none (!t_run *. 1e3) !sum_env !sum_ng)
