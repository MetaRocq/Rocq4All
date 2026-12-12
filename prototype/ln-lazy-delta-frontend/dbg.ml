let hot = Prof.hot
let envi n d = try int_of_string (Sys.getenv n) with _ -> d
let maxd = envi "DBG_DEPTH" 5
let nfull = envi "DBG_N" 300
let rec n2i (n : Datatypes.nat) = match n with Datatypes.O -> 0 | Datatypes.S m -> 1 + n2i m
let bs x = Byte_string.to_string x
let rec pr md b d (t : Ast.term) =
  let a = Buffer.add_string b in
  if Buffer.length b > 6000 then () else
  if d > md then a ".." else
  match t with
  | Ast.Rocq_tRel (_, _, n) -> a (Printf.sprintf "#%d" (n2i n))
  | Ast.Rocq_tVar (_, _, id) -> a ("$" ^ bs id)
  | Ast.Rocq_tSort _ -> a "Sort"
  | Ast.Rocq_tProd (_, _, _, x, y) -> a "(Pi "; pr md b (d+1) x; a ". "; pr md b (d+1) y; a ")"
  | Ast.Rocq_tLambda (_, _, _, x, y) -> a "(fun "; pr md b (d+1) x; a ". "; pr md b (d+1) y; a ")"
  | Ast.Rocq_tLetIn (_, _, _, v, _, body) -> a "(let "; pr md b (d+1) v; a " in "; pr md b (d+1) body; a ")"
  | Ast.Rocq_tApp (_, _, f, l) -> a "("; pr md b d f; Stdlib.List.iter (fun x -> a " "; pr md b (d+1) x) l; a ")"
  | Ast.Rocq_tConst (_, _, kn, _) -> a (bs (snd kn))
  | Ast.Rocq_tInd (_, _, ind, _) -> a ("I:" ^ bs (snd ind.Kernames.inductive_mind))
  | Ast.Rocq_tConstruct (_, _, ind, n, _) -> a ("C" ^ string_of_int (n2i n) ^ ":" ^ bs (snd ind.Kernames.inductive_mind))
  | Ast.Rocq_tProj (_, _, p, x) -> a (Printf.sprintf "proj[%s.%d](" (bs (snd p.Kernames.proj_ind.Kernames.inductive_mind)) (n2i p.Kernames.proj_arg)); pr md b (d+1) x; a ")"
  | Ast.Rocq_tCase (_, _, _, _, x, brs) -> a (Printf.sprintf "case%d(" (Stdlib.List.length brs)); pr md b (d+1) x; a ")"
  | Ast.Rocq_tFix _ -> a "FIX"
  | Ast.Rocq_tNat (_, _, _, z) -> a ("lit:" ^ Z.to_string (Obj.magic z))
  | Ast.Rocq_tStr _ -> a "STR"
  | _ -> a "?"
let show ?(md=maxd) (t : Ast.term) = let b = Buffer.create 200 in pr md b 0 t; Buffer.contents b
let h (t : Ast.term) = Ast.cached_hash t
(* node count with cap *)
let size (t : Ast.term) =
  let n = ref 0 in
  let exception Stop in
  let rec go t = incr n; if !n > 2000000 then raise Stop;
    match t with
    | Ast.Rocq_tProd (_, _, _, x, y) | Ast.Rocq_tLambda (_, _, _, x, y) -> go x; go y
    | Ast.Rocq_tLetIn (_, _, _, v, ty, body) -> go v; go ty; go body
    | Ast.Rocq_tApp (_, _, f, l) -> go f; Stdlib.List.iter go l
    | Ast.Rocq_tProj (_, _, _, x) -> go x
    | Ast.Rocq_tCase (_, _, _, p, x, brs) -> go p.Ast.preturn; Stdlib.List.iter go p.Ast.pparams; go x; Stdlib.List.iter (fun br -> go br.Ast.bbody) brs
    | Ast.Rocq_tFix (_, _, defs, _) -> Stdlib.List.iter (fun d -> go d.TemplateBasicAst.dtype; go d.TemplateBasicAst.dbody) defs
    | _ -> () in
  (try go t with Stop -> ()); !n
let pow2 n = n land (n - 1) = 0
(* ---- head steps ---- *)
let chain = ref 0 and step = ref 0 and total_steps = ref 0
let last_next : Obj.t ref = ref (Obj.repr 0)
let chain_start = ref ""
let step_hist : (int, int) Hashtbl.t = Hashtbl.create 16
let chain_keys : (int, int) Hashtbl.t = Hashtbl.create 1024
let step_keys : (int, int) Hashtbl.t = Hashtbl.create 1024
let bump tbl k = Hashtbl.replace tbl k (1 + try Hashtbl.find tbl k with Not_found -> 0)
let head_in (subject : Obj.t) =
  if !hot then begin
    let t : Ast.term = Obj.obj subject in
    incr total_steps;
    if subject == !last_next then incr step
    else begin
      if !chain > 0 && (!chain <= nfull || pow2 !chain || !step > 1000) then Printf.eprintf "HCHAIN-END %d steps=%d\n" !chain !step;
      incr chain; step := 0; bump chain_keys (h t);
      if !chain <= nfull || pow2 !chain then
        Printf.eprintf "HCHAIN %d total=%d h=%x size=%d  %s\n%!" !chain !total_steps (h t) (size t) (show t)
    end;
    bump step_keys (h t);
    if (!chain <= 40 && !step <= 60 && !step > 0) || (!step >= 64 && pow2 !step) then
      Printf.eprintf "HSTEP %d.%d total=%d h=%x size=%d  %s\n%!" !chain !step !total_steps (h t) (size t) (show t)
  end
let head_out (next : Obj.t) = last_next := next
(* ---- requests ---- *)
let nreq = ref 0
let req_keys : (string * int * int * int, int) Hashtbl.t = Hashtbl.create 1024
let req (kind : string) (ctx : int) (l : Obj.t) (r : Obj.t option) =
  if !hot then begin
    incr nreq;
    let l : Ast.term = Obj.obj l in
    let r : Ast.term option = match r with None -> None | Some r -> Some (Obj.obj r) in
    let hr = match r with None -> 0 | Some r -> h r in
    bump req_keys (kind, ctx, h l, hr);
    if !nreq <= nfull || pow2 !nreq then begin
      Printf.eprintf "REQ %d %s ctx=%d hL=%x hR=%x chain=%d steps=%d\n  L %s\n" !nreq kind ctx (h l) hr !chain !total_steps (show l);
      (match r with Some r -> Printf.eprintf "  R %s\n" (show r) | None -> ()); flush stderr end
  end
let nexp = ref 0
let exposed (s : Obj.t) (r : Obj.t) =
  if !hot then begin incr nexp;
    if !nexp <= nfull || pow2 !nexp then
      Printf.eprintf "EXPOSED %d hS=%x -> hR=%x  %s\n%!" !nexp (h (Obj.obj s)) (h (Obj.obj r)) (show (Obj.obj r)) end
let ntop = ref 0
let wrap (tag : string) (ctx : int) (l : Obj.t) (r : Obj.t option) (p : 'a Partial.partial) : 'a Partial.partial =
  { p with Partial.value = (fun ready ->
      if not !hot then p.Partial.value ready else begin
      incr ntop; let n = !ntop in
      let lt : Ast.term = Obj.obj l in
      let pr_ = n <= nfull || pow2 n in
      if pr_ then begin
        Printf.eprintf "TOP-IN %d %s ctx=%d hL=%x req=%d steps=%d\n  L %s\n" n tag ctx (h lt) !nreq !total_steps (show lt);
        (match r with Some r -> Printf.eprintf "  R %s\n" (show (Obj.obj r)) | None -> ()); flush stderr end;
      let t0 = Unix.gettimeofday () in
      let v = p.Partial.value ready in
      let dt = Unix.gettimeofday () -. t0 in
      if pr_ || dt > 0.5 then Printf.eprintf "TOP-OUT %d %s t=%.3f req=%d steps=%d\n%!" n tag dt !nreq !total_steps;
      v end) }
let distinct tbl = Hashtbl.length tbl
let summary () =
  let top tbl pk = let l = Hashtbl.fold (fun k v acc -> (v, k) :: acc) tbl [] in
    let l = Stdlib.List.sort (fun a b -> compare (fst b) (fst a)) l in
    Stdlib.List.iteri (fun i (v, k) -> if i < 12 then Printf.eprintf "   %d x %s\n" v (pk k)) l in
  Printf.eprintf "SUMMARY top=%d req=%d distinct_req=%d exposed=%d chains=%d distinct_chain_starts=%d head_steps=%d distinct_step_subjects=%d cur_chain_step=%d\n"
    !ntop !nreq (distinct req_keys) !nexp !chain (distinct chain_keys) !total_steps (distinct step_keys) !step;
  Printf.eprintf "  top requests:\n"; top req_keys (fun (k, c, a, b) -> Printf.sprintf "%s ctx=%d %x %x" k c a b);
  Printf.eprintf "  top chain starts:\n"; top chain_keys (Printf.sprintf "%x");
  Printf.eprintf "  top step subjects:\n"; top step_keys (Printf.sprintf "%x");
  flush stderr
let () =
  Sys.set_signal Sys.sigterm (Sys.Signal_handle (fun _ -> summary (); exit 143));
  at_exit (fun () -> if !ntop + !nreq + !total_steps > 0 then summary ())
let nplan = ref 0 and nplan_some = ref 0 and nans = ref 0 and nans_true = ref 0 and nnone = ref 0
let plan (some : bool) (l : Obj.t) (r : Obj.t) =
  if !hot then begin incr nplan; if some then incr nplan_some;
    if !nplan <= nfull || pow2 !nplan then
      Printf.eprintf "PLAN %d %s hL=%x hR=%x\n%!" !nplan (if some then "nominated" else "none") (h (Obj.obj l)) (h (Obj.obj r)) end
let ans (l : Obj.t) (r : Obj.t) (f : unit -> bool) : bool =
  if not !hot then f () else begin
    let t0 = Unix.gettimeofday () in let b = f () in
    incr nans; if b then incr nans_true;
    if !nans <= nfull || pow2 !nans then
      Printf.eprintf "ANSWER %d %b t=%.4f\n  L %s\n  R %s\n%!" !nans b (Unix.gettimeofday () -. t0) (show ~md:3 (Obj.obj l)) (show ~md:3 (Obj.obj r));
    b end
let note s = if !hot then begin incr nnone; if !nnone <= 20 then Printf.eprintf "NOTE %s\n%!" s end
let () = at_exit (fun () -> Printf.eprintf "SUMMARY2 plan=%d nominated=%d answers=%d answers_true=%d notes=%d\n%!" !nplan !nplan_some !nans !nans_true !nnone)
let memo_mode = try int_of_string (Sys.getenv "DBG_MEMO") with _ -> 0
let memo : (int * int * int * int, Obj.t * Obj.t * Obj.t * Obj.t) Hashtbl.t = Hashtbl.create 4096
let memo_hits = ref 0 and memo_adds = ref 0
let memo_reset () = Hashtbl.reset memo
let () = at_exit (fun () -> Printf.eprintf "MEMO mode=%d hits=%d adds=%d\n%!" memo_mode !memo_hits !memo_adds)
let lazy_ok = ref 0 and lazy_fail = ref 0
let () = at_exit (fun () -> Printf.eprintf "LAZY ok=%d fail=%d\n%!" !lazy_ok !lazy_fail)
(* r188/fo: fast-checker order experiment. DBG_FO bits: 1 skip abbreviation heads, 2 negative cache, 4 stuck (whnf_core) check, 8 plain. *)
let fo_mode = try int_of_string (Sys.getenv "DBG_FO") with _ -> 0
let fo_att = ref 0 and fo_ok = ref 0 and fo_fail = ref 0 and fo_abbrev = ref 0 and fo_neghit = ref 0 and fo_unstuck = ref 0 and fo_trivial = ref 0
let fo_late = ref 0 and fo_late_ok = ref 0 and fo_late_fail = ref 0
let fo_neg : (int * int * int, Obj.t * Obj.t * Obj.t) Hashtbl.t = Hashtbl.create 4096
let cur_decl = ref ""
let fo_log = try Sys.getenv "DBG_FOLOG" with _ -> ""
let fo_logn = envi "DBG_FON" 30
let fo_logged = ref 0
let fo_contains s sub = let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i+1)) in m > 0 && go 0
let fo_logging () = fo_log <> "" && !fo_logged < fo_logn && fo_contains !cur_decl fo_log
(* per head constant: attempts, ok, fail, skipped, inclusive seconds of ok, inclusive seconds of failed *)
let fo_heads : (string, int array * float array * bool) Hashtbl.t = Hashtbl.create 256
let fo_head name abbrev = match Hashtbl.find_opt fo_heads name with Some (a, f, _) -> (a, f)
  | None -> let a = Array.make 4 0 and f = Array.make 2 0. in Hashtbl.add fo_heads name (a, f, abbrev); (a, f)
let fo_decl_reset () = Hashtbl.reset fo_neg
let () = at_exit (fun () -> if fo_mode <> 0 then begin
  Printf.eprintf "FO mode=%d attempts=%d ok=%d fail=%d skipped_abbrev=%d neg_hits=%d skipped_unstuck=%d late_abbrev_cong=%d late_ok=%d late_fail=%d\n" fo_mode !fo_att !fo_ok !fo_fail !fo_abbrev !fo_neghit !fo_unstuck !fo_late !fo_late_ok !fo_late_fail;
  let l = Hashtbl.fold (fun k (a, f, ab) acc -> (k, a, f, ab) :: acc) fo_heads [] in
  let l = Stdlib.List.sort (fun (_, _, f1, _) (_, _, f2, _) -> compare (f2.(0) +. f2.(1)) (f1.(0) +. f1.(1))) l in
  Stdlib.List.iteri (fun i (k, a, f, ab) -> if i < 25 then
    Printf.eprintf "FOHEAD %s abbrev=%b att=%d ok=%d fail=%d skip=%d t_ok=%.2f t_fail=%.2f\n" k ab a.(0) a.(1) a.(2) a.(3) f.(0) f.(1)) l;
  flush stderr end)
let fo_skip = try Sys.getenv "DBG_FOSKIP" with _ -> ""
(* r188/ld: lazy-delta front end. DBG_LD bits: 1 enable, 2 no abbreviation exception (arguments first for every same-constant pair),
   4 no height rule (always unfold both), 8 stuck pair issued as a sub-request before falling back, 16 no negative cache. *)
let ld_mode = envi "DBG_LD" 0
let ld_bud = envi "DBG_LDBUD" 300
let ld_work = envi "DBG_LDWORK" 20000
let ld_slow = float_of_int (envi "DBG_LDSLOW" 0) /. 1000.
let ld_att = ref 0 and ld_true = ref 0 and ld_unf = ref 0 and ld_core = ref 0 and ld_argreq = ref 0 and ld_argok = ref 0 and ld_argfail = ref 0
let ld_poshit = ref 0 and ld_neghit = ref 0 and ld_irr = ref 0 and ld_abbrev_phys = ref 0 and ld_abbrev_unf = ref 0 and ld_same_args_true = ref 0
let ld_expose = ref 0 and ld_true_nounf = ref 0 and ld_stuckreq = ref 0 and ld_stuckreq_ok = ref 0
let ld_fb : (string, int * float) Hashtbl.t = Hashtbl.create 16
let ld_t_true = ref 0.
let ld_fallback reason dt = let (n, t) = try Hashtbl.find ld_fb reason with Not_found -> (0, 0.) in Hashtbl.replace ld_fb reason (n + 1, t +. dt)
let ld_pos : (int * int * int, Obj.t * Obj.t * Obj.t) Hashtbl.t = Hashtbl.create 4096
let ld_neg : (int * int * int, Obj.t * Obj.t * Obj.t) Hashtbl.t = Hashtbl.create 4096
let ld_whnf : (int, Obj.t * Obj.t * Obj.t) Hashtbl.t = Hashtbl.create 4096
let ld_depth = ref 0 and ld_exphit = ref 0 and ld_closedeval = ref 0 and ld_nateval = ref 0 and ld_natstuck = ref 0 and ld_restr = ref 0 and ld_expose_n = ref 0
let ld_expmax = envi "DBG_LDEXP" max_int
let ld_sub : (string, int * float * float) Hashtbl.t = Hashtbl.create 16
let ld_sub_add reason outer dt = let (n, a, b) = try Hashtbl.find ld_sub reason with Not_found -> (0, 0., 0.) in Hashtbl.replace ld_sub reason (n + 1, (if outer then a +. dt else a), b +. dt)
let () = at_exit (fun () -> if ld_mode <> 0 then begin
  Printf.eprintf "LD2 exposure_cache_hits=%d closed_eval=%d nat_pair_deferred=%d nat_kept_neutral=%d restricted_skips=%d\n" !ld_exphit !ld_closedeval !ld_nateval !ld_natstuck !ld_restr;
  Hashtbl.iter (fun k (n, a, b) -> Printf.eprintf "LDSUB %s n=%d t_outermost=%.2f t_incl=%.2f\n" k n a b) ld_sub; flush stderr end)
let ld3_reset : (unit -> unit) ref = ref (fun () -> ())
let ld_decl_reset () = !ld3_reset (); Hashtbl.reset ld_pos; Hashtbl.reset ld_neg; Hashtbl.reset ld_whnf
let () = at_exit (fun () -> if ld_mode <> 0 then begin
  Printf.eprintf "LD mode=%d budget=%d work=%d attempts=%d true=%d (true_without_unfold=%d t_true=%.2f) unfold_steps=%d core_steps=%d exposures=%d arg_requests=%d arg_ok=%d arg_fail=%d same_args_true=%d abbrev_phys_true=%d abbrev_unfold_both=%d pos_hits=%d neg_hits=%d irrelevant_skips=%d stuck_subreq=%d stuck_subreq_ok=%d\n"
    ld_mode ld_bud ld_work !ld_att !ld_true !ld_true_nounf !ld_t_true !ld_unf !ld_core !ld_expose !ld_argreq !ld_argok !ld_argfail !ld_same_args_true !ld_abbrev_phys !ld_abbrev_unf !ld_poshit !ld_neghit !ld_irr !ld_stuckreq !ld_stuckreq_ok;
  Hashtbl.iter (fun k (n, t) -> Printf.eprintf "LDFB %s n=%d t_incl=%.2f\n" k n t) ld_fb; flush stderr end)
