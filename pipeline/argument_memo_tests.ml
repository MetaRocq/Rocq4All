(* Sharing tests for argument_memo.ml; mock comparisons assert no kernel typing. *)
let check b = if not b then failwith "argument comparison sharing"
let raw n = Ast.cached_Rocq_tRel n
let zero = raw Datatypes.O
let one = raw (Datatypes.S Datatypes.O)
let name = {BasicAst.binder_name=BasicAst.Rocq_nAnon; binder_relevance=BasicAst.Relevant}
let declaration = {TemplateBasicAst.decl_name=name; decl_body=None; decl_type=zero}
let environment = ref 0 and universes = ref 0 and backend = ref 0
let calls = ref 0
let partial run = { (Partial.p_ret None) with Partial.value = (fun _ -> run ()) }
let force p = p.Partial.value (Obj.repr ())
(* A comparison that counts its runs. *)
let reference answer () = partial (fun () -> incr calls; answer)
let ask ?(level=0) ?(env=environment) ?(uni=universes) ?(back=backend) context left right answer =
  Argument_memo.share level env uni back context left right (reference answer)
let get ?level ?env ?uni ?back context left right answer =
  force (ask ?level ?env ?uni ?back context left right answer)
let yes = Some true and no = Some false
(* The levels of [UntypedOpaqueConversion.argument_level]. The match must be
   exhaustive (an error here, although the tests are compiled without
   warnings): a fourth level has to be listed, and checked below. *)
let listed (level : UntypedOpaqueConversion.argument_level) = match level with
  | UntypedOpaqueConversion.Rocq_frontend_level
  | UntypedOpaqueConversion.Rocq_structural_level
  | UntypedOpaqueConversion.Rocq_nested_level -> true
[@@ocaml.warning "+8"] [@@ocaml.warnerror "+8"]
let () =
  (* Outside a declaration scope the hook is the reference. *)
  calls := 0;
  check (get [] zero one yes = yes); check (get [] zero one no = no); check (!calls = 2);
  check (let r, h, s, _ = Argument_memo.stats () in r = 0 && h = 0 && s = 0);
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    (* Nothing runs before the value is forced, and a value never forced
       stores nothing. *)
    let pending = ask [declaration] zero one yes in
    check (!calls = 0);
    (* A decline is not stored: a second call computes again. *)
    check (get [declaration] zero one no = no); check (!calls = 1);
    check (get [declaration] zero one no = no); check (!calls = 2);
    check (get [declaration] zero one None = None); check (!calls = 3);
    check (get [declaration] zero one None = None); check (!calls = 4);
    check (let _, h, s, _ = Argument_memo.stats () in h = 0 && s = 0);
    (* A positive answer is stored when its run returns, and shared. *)
    check (force pending = yes); check (!calls = 5);
    check (let _, h, s, _ = Argument_memo.stats () in h = 0 && s = 1);
    check (get [declaration] zero one no = yes);
    check (get [declaration] zero one None = yes); check (!calls = 5);
    check (get [] zero one yes = yes); check (get [] zero one no = yes);
    check (!calls = 6);
    (* A decline followed by a success: the success is the one kept. *)
    check (get [] one one None = None); check (get [] one one no = no);
    check (get [] one one yes = yes); check (get [] one one no = yes);
    check (!calls = 9);
    (* A value forced twice runs once. *)
    let twice = ask [] one zero yes in
    check (force twice = yes); check (force twice = yes); check (!calls = 10);
    (* Every component of the key matters. *)
    calls := 0;
    let fields = [
      {declaration with TemplateBasicAst.decl_type=one};
      {declaration with TemplateBasicAst.decl_body=Some zero};
      {declaration with TemplateBasicAst.decl_body=Some one};
      {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_relevance=BasicAst.Irrelevant}};
      {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_name=BasicAst.Rocq_nNamed (Byte_string.of_string "x")}}] in
    Stdlib.List.iter (fun d -> ignore (get [d] zero one yes)) fields;
    check (!calls = 5);
    ignore (get [declaration; declaration] zero one yes); check (!calls = 6);
    ignore (get [declaration; Stdlib.List.hd fields] zero one yes); check (!calls = 7);
    ignore (get ~env:(ref 0) [declaration] zero one yes); check (!calls = 8);
    ignore (get ~uni:(ref 0) [declaration] zero one yes); check (!calls = 9);
    ignore (get ~back:(ref 0) [declaration] zero one yes); check (!calls = 10);
    ignore (get ~level:1 [declaration] zero one yes); check (!calls = 11);
    ignore (get ~level:2 [declaration] zero one yes); check (!calls = 12);
    (* The two terms, in order: the comparison is not assumed symmetric. *)
    ignore (get [declaration] one zero yes); check (!calls = 13);
    ignore (get [declaration] zero zero yes); check (!calls = 14);
    let app = Ast.cached_Rocq_tApp zero [one] in
    let clone : Ast.term = Obj.obj (Obj.dup (Obj.repr app)) in
    ignore (get [] app one yes); ignore (get [] clone one yes); check (!calls = 16);
    ignore (get [] one app yes); ignore (get [] one clone yes); check (!calls = 18);
    (* Each of them was stored under its own key. *)
    check (get ~level:1 [declaration] zero one no = yes);
    check (get [] one clone no = yes); check (!calls = 18);
    (* Equal names in two native representations, and rebuilt contexts, match. *)
    let named n = {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_name=BasicAst.Rocq_nNamed n}} in
    let x = Byte_string.of_string "x" and y = Byte_string.Cons ('x', Byte_string.of_string "") in
    calls := 0;
    ignore (get [named x; declaration] zero one yes);
    check (get [named y; {declaration with TemplateBasicAst.decl_type=zero}] zero one no = yes);
    check (!calls = 1));
  (* A new scope starts empty; a value forced after its scope ended, in
     another scope or in none, stores nothing. *)
  calls := 0;
  let late = Whnf_memo.with_scope (fun () ->
    ignore (get [declaration] zero one yes); ask [] zero one yes) in
  check (force late = yes); check (!calls = 2);
  Whnf_memo.with_scope (fun () ->
    check (get [declaration] zero one no = no); check (!calls = 3);
    check (get [] zero one no = no); check (!calls = 4));
  (* A comparison that outlives its scope: started in one, finished after
     another began. *)
  calls := 0;
  let straddle = Whnf_memo.with_scope (fun () ->
    Argument_memo.share 0 environment universes backend [] zero one
      (fun () -> partial (fun () -> incr calls; yes))) in
  Whnf_memo.with_scope (fun () ->
    check (get [] zero one yes = yes); check (!calls = 1);
    check (force straddle = yes); check (!calls = 1));
  (* Finished in a scope that holds nothing for its key, it runs, and its
     answer goes to the table of that scope. *)
  let straddle = Whnf_memo.with_scope (fun () ->
    Argument_memo.share 0 environment universes backend [] zero one
      (fun () -> partial (fun () -> incr calls; yes))) in
  Whnf_memo.with_scope (fun () ->
    check (force straddle = yes); check (!calls = 2);
    check (get [] zero one no = yes); check (!calls = 2));
  (* Bounded: reaching the capacity clears the table. *)
  Argument_memo.capacity := 2;
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    let a = Ast.cached_Rocq_tApp zero [zero] and b = Ast.cached_Rocq_tApp one [zero]
    and c = Ast.cached_Rocq_tApp one [one] in
    Stdlib.List.iter (fun t -> ignore (get [] t zero yes)) [a; b; c];
    check (!calls = 3);
    check (get [] c zero no = yes); check (!calls = 3);
    check (get [] a zero no = no); check (!calls = 4));
  Argument_memo.capacity := Argument_memo.default_capacity;
  (* The staging tag in force when a comparison starts is part of its key:
     entries of two extents, or of an extent and of none, stay apart. *)
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    let first = ref 0 and second = ref 0 in
    let staged s answer = Whnf_memo.with_graph s (fun () -> get [] zero one answer) in
    check (get [] zero one yes = yes); check (!calls = 1);
    check (staged first no = no); check (!calls = 2);
    check (staged first yes = yes); check (staged first no = yes);
    check (!calls = 3);
    check (staged second None = None); check (!calls = 4);
    check (staged second yes = yes); check (staged second None = yes);
    check (get [] zero one no = yes); check (!calls = 5);
    (* A staged body reaches a comparer through its backend: two backends
       never share, with or without the tag. *)
    check (get ~back:first [] zero one no = no);
    check (get ~back:first [] zero one yes = yes);
    check (get ~back:second [] zero one None = None);
    check (get ~back:first [] zero one no = yes); check (!calls = 8));
  (* A nested scope is the enclosing one: it sees and extends the same table,
     and its end, also by an exception, does not end the enclosing scope. *)
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    ignore (get [] zero one yes);
    Whnf_memo.with_scope (fun () ->
      check (get [] zero one no = yes);
      ignore (get [] one zero yes));
    check (get [] one zero no = yes); check (!calls = 2);
    (try Whnf_memo.with_scope (fun () -> raise Exit) with Exit -> ());
    check (get [] zero one no = yes); check (get [] one zero no = yes);
    check (!calls = 2));
  (* An exception ends the scope: no sharing outside, and the next scope is
     empty. *)
  calls := 0;
  (try Whnf_memo.with_scope (fun () -> ignore (get [] zero one yes); raise Exit)
   with Exit -> ());
  check (get [] zero one no = no); check (!calls = 2);
  Whnf_memo.with_scope (fun () ->
    check (get [] zero one no = no); check (!calls = 3));
  (* A comparison that ends by an exception stores nothing. *)
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    let failing = Argument_memo.share 0 environment universes backend [] zero one
      (fun () -> partial (fun () -> incr calls; raise Exit)) in
    (try ignore (force failing) with Exit -> ());
    check (!calls = 1);
    check (get [] zero one no = no); check (!calls = 2);
    (try ignore (force failing) with Exit -> ());
    check (!calls = 3);
    check (get [] zero one yes = yes); check (!calls = 4);
    (* Once a positive answer is stored, the failing comparison is not run. *)
    check (force failing = yes); check (!calls = 4));
  (* Check mode: a hit runs the comparison again, returns the new answer
     and reports it unless it is positive. A decline is no entry, so it is
     never a hit. *)
  let mismatches = ref 0 in
  let report = !Argument_memo.mismatch in
  Whnf_memo.check := true; Argument_memo.mismatch := (fun () -> incr mismatches);
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    let stores_before = let _, _, s, _ = Argument_memo.stats () in s in
    check (get [] zero one yes = yes);
    check (get [] zero one yes = yes); check (!calls = 2); check (!mismatches = 0);
    check (get [] zero one no = no); check (!mismatches = 1);
    check (get [] zero one None = None); check (!mismatches = 2);
    ignore (get [] one zero None); ignore (get [] one zero None); check (!mismatches = 2);
    ignore (get [] one zero no); check (!mismatches = 2); check (!calls = 7);
    check (let _, _, s, _ = Argument_memo.stats () in s = stores_before + 1);
    ignore (get [] one zero yes); ignore (get [] one zero no); check (!mismatches = 3);
    (* A value never forced reports nothing. *)
    ignore (ask [] zero one no); check (!mismatches = 3));
  Whnf_memo.check := false; Argument_memo.mismatch := report;
  (* Guards, with the extracted guard. A comparer starts its own guarded
     run; the guard around its caller is not one of its inputs. The caller's
     body forces the comparison at request 0 and then asks request 1. *)
  let module Guard = TemplateConversionRequestGuard.RequestGuard in
  let rec plain body tree = match tree with
    | PFix.Rocq_o_ret v -> v
    | PFix.Rocq_o_grd (_, k) -> plain body (k (Obj.repr ()))
    | PFix.Rocq_o_rec (q, k) -> plain body (k (plain body (body q))) in
  let rec probe body allowed tree = match tree with
    | PFix.Rocq_o_ret v -> v
    | PFix.Rocq_o_grd (_, k) -> probe body allowed (k (Obj.repr ()))
    | PFix.Rocq_o_rec (q, k) -> probe body allowed (k (probe body allowed (Guard.step body allowed q))) in
  let inner_runs = ref 0 in
  (* The comparer: a guarded run of its own body, which asks request 7. Its
     own guard allows it. *)
  let inner q = if q = 0 then PFix.Rocq_o_rec (7, fun v -> PFix.Rocq_o_ret v) else PFix.Rocq_o_ret yes in
  let comparer () = Argument_memo.share 2 environment universes backend [] zero one
    (fun () -> partial (fun () -> incr inner_runs;
      match probe inner (fun _ -> true) (Guard.step inner (fun _ -> true) 0) with
      | Some (Some true) -> yes | _ -> no)) in
  let outer q =
    if q = 0 then PFix.Rocq_o_grd (Obj.magic (), fun _ ->
      let answer = force (comparer ()) in
      PFix.Rocq_o_rec (1, fun _ -> PFix.Rocq_o_ret answer))
    else PFix.Rocq_o_ret no in
  (* The caller's guard forbids 1 and 7. The caller declines at 1; the
     comparison below it was not guarded by the caller, completed, and its
     answer is the one an unguarded caller gets. *)
  let forbidding q = q <> 1 && q <> 7 in
  Whnf_memo.with_scope (fun () ->
    check (probe outer forbidding (Guard.step outer forbidding 0) = None);
    check (!inner_runs = 1);
    check (plain outer (outer 0) = yes); check (!inner_runs = 1));
  Whnf_memo.with_scope (fun () ->
    check (plain outer (outer 0) = yes); check (!inner_runs = 2);
    check (probe outer forbidding (Guard.step outer forbidding 0) = None);
    check (!inner_runs = 2));
  (* The documented difference with the Rocq function. The comparer's own
     guard forbids request 1, which the weak-head request 0 asks. Its first
     run declines. Once an unguarded run has stored the weak-head answer, a
     second run of the comparer succeeds (whnf_memo.ml, "Guarded probes").
     The decline was not stored, so the second run takes place and its
     positive answer is the one shared from then on: the table never turns
     a comparison that would succeed into a replayed decline. *)
  let a = Ast.cached_Rocq_tApp zero [zero] in
  let body q =
    if q = 0 then Whnf_memo.share environment universes [] a
      (fun () -> PFix.Rocq_o_rec (1, fun answer -> PFix.Rocq_o_ret answer))
    else PFix.Rocq_o_ret (Some zero) in
  let allowed q = q <> 1 in
  let runs = ref 0 in
  let guarded level = force (Argument_memo.share level environment universes backend [] zero one
    (fun () -> partial (fun () -> incr runs;
      match probe body allowed (Guard.step body allowed 0) with
      | Some (Some _) -> yes | _ -> no))) in
  Whnf_memo.with_scope (fun () ->
    check (guarded 0 = no); check (!runs = 1);
    check (guarded 0 = no); check (!runs = 2);
    check (plain body (body 0) = Some zero);
    check (guarded 0 = yes); check (!runs = 3);
    check (guarded 0 = yes); check (!runs = 3);
    (* Switched to check mode inside the scope, the weak-head table does not
       replay, the guarded run declines again, and the stored positive
       answer is reported: this is the state dependence, seen here only
       because the mode changes between the two runs. *)
    let seen = ref 0 in
    Whnf_memo.check := true; Argument_memo.mismatch := (fun () -> incr seen);
    check (guarded 0 = no); check (!runs = 4); check (!seen = 1);
    Whnf_memo.check := false; Argument_memo.mismatch := report);
  (* The level given to the table by the extraction of [argument_share]
     ([Obj.magic level : int] in SyntaxSharingExtract.v) is a constant
     constructor: the three levels are three different immediate integers. *)
  let levels = Stdlib.List.map Obj.repr UntypedOpaqueConversion.[
    Rocq_frontend_level; Rocq_structural_level; Rocq_nested_level] in
  check (Stdlib.List.for_all Obj.is_int levels);
  check (Stdlib.List.map (fun level : int -> Obj.obj level) levels = [0; 1; 2]);
  check (Stdlib.List.for_all listed UntypedOpaqueConversion.[
    Rocq_frontend_level; Rocq_structural_level; Rocq_nested_level]);
  check (let r, h, s, _ = Argument_memo.stats () in r > 0 && h > 0 && s > 0 && h + s <= r);
  print_endline "argument memo tests: ok"

let () =
  let calls = ref 0 in
  let context = [declaration] in
  let ask cache fuel ctx subject answer =
    let compute () = incr calls; answer in
    check (Ln_argument_memo.share_evaluation cache fuel ctx subject compute = answer)
  in
  let open Datatypes in
  let fuel = S O in
  Ln_argument_memo.with_evaluations (fun cache ->
    ask cache fuel context one (Some zero);
    ask cache fuel context one (Some zero);
    ask cache O context one None;
    ask cache O context one None;
    ask cache fuel [] one None;
    ask cache fuel context zero (Some one));
  Ln_argument_memo.with_evaluations (fun cache ->
    ask cache fuel context one None);
  check (!calls = if !Whnf_memo.check then 7 else 5)

(* Exercise reuse at unequal budgets, including a failed child whose
   result is discarded, and the depth contributed by a nested hit. *)
let check_guarded_depth initial verify =
  Whnf_memo.check := verify;
  let open Datatypes in
  let rec nat n = if n = 0 then O else S (nat (n - 1)) in
  let calls = ref 0 in
  let context = [declaration] in
  Ln_argument_memo.with_evaluations (fun cache ->
    let rec visit fuel term =
      Ln_argument_memo.share_evaluation cache fuel context term (fun () ->
        incr calls;
        match fuel with
        | O -> None
        | S n -> if term == one then visit n zero else Some zero)
    in
    check (visit (nat initial) zero = Some zero);
    check (visit (nat 10) one = Some zero);
    check (visit (nat 2) one = Some zero);
    check (!calls = if !Whnf_memo.check then 5 else 2);
    check (visit (S O) one = None);
    check (visit (nat 3) one = Some zero);
    check (visit O zero = None);
    let alternative fuel =
      Ln_argument_memo.share_evaluation cache fuel [] one (fun () ->
        match fuel with O -> None | S n ->
          if visit n one = None then Some one else Some zero)
    in
    check (alternative (S O) = Some one);
    check (alternative (nat 4) = Some zero);
    check (alternative (nat 2) = Some one);
    let exception Aborted in
    (try ignore (Ln_argument_memo.share_evaluation cache (nat 4) [] zero
                   (fun () -> raise Aborted)); assert false
     with Aborted -> ());
    check (visit (nat 3) one = Some zero))

let () =
  Stdlib.List.iter (fun initial ->
    check_guarded_depth initial false;
    check_guarded_depth initial true) [1024; 4096; 16384];
  Whnf_memo.check := false;
  print_endline "guarded depth tests: ok"

(* In exact mode the same subterm can occur at many remaining budgets.
   Each child is reached again at top level. Also exercise an exception
   and a nested budget unrelated to the predecessor. *)
let check_exact_hash verify =
  Whnf_memo.check := verify;
  let open Datatypes in
  let budgets = Array.make 1024 O in
  for i = 1 to 1023 do budgets.(i) <- S budgets.(i - 1) done;
  let calls = ref 0 in
  let context = [declaration] in
  Ln_argument_memo.with_evaluations (fun cache ->
    let rec visit i =
      Ln_argument_memo.share_evaluation cache budgets.(i) context zero (fun () ->
        incr calls;
        if i = 0 then None else begin
          ignore (visit (i - 1));
          if i mod 2 = 0 then Some zero else Some one
        end)
    in
    let aborted () =
      ignore (visit 7);
      raise Exit in
    (try ignore (Ln_argument_memo.share_evaluation cache budgets.(99) [] one aborted);
         check false with Exit -> ());
    let limit = if verify then 15 else 1023 in
    check (visit limit = Some one);
    for i = 0 to limit do
      check (visit i = (if i = 0 then None else if i mod 2 = 0 then Some zero else Some one))
    done;
    check (!calls = if verify then 8 + 16 + 136 else 1024);
    match cache.Ln_argument_memo.selected with
    | Some (Ln_argument_memo.Exact c) ->
        check (c.parent = None);
        let stats = Ln_argument_memo.Evaluations.stats c.exact in
        check (stats.max_bucket_length <= 2)
    | _ -> check false)

let () =
  check_exact_hash false;
  check_exact_hash true;
  Whnf_memo.check := false;
  print_endline "guarded exact budget tests: ok"

(* Separate closures for one reduction policy may share completed roots,
   including a decline. A recursive traversal must account for its own
   depth even when that child was previously evaluated at the top level. *)
let () =
  let module M = Ln_argument_memo in
  let open Datatypes in
  let rec fuel n = if n = 0 then O else S (fuel (n-1)) in
  let budget = fuel 8 and tally = ref 0 in
  let keep = ref 0 and rule = ref 0 in
  let evaluate ?(ds=environment) ?(us=universes) ?(k=keep) ?(r=rule)
      ?(depth=budget) ?(ctx=[]) ?(t=zero) run =
    M.with_guarded_evaluations ds us k r (fun cache ->
      M.share_evaluation cache depth ctx t run)
  in
  let count () = incr tally; Some one in
  let miss () = check false; None in
  Whnf_memo.check := false;
  check (evaluate count = Some one && evaluate count = Some one && !tally = 2);
  Whnf_memo.with_scope (fun () ->
    check (evaluate count = Some one);
    check (evaluate ~depth:(fuel 8) miss = Some one);
    check (Whnf_memo.with_scope (fun () -> evaluate miss) = Some one);
    check (evaluate ~ds:(ref 0) count = Some one);
    check (evaluate ~us:(ref 0) count = Some one);
    check (evaluate ~k:(ref 0) count = Some one);
    check (evaluate ~r:(ref 0) count = Some one);
    check (evaluate ~depth:(fuel 7) count = Some one);
    check (evaluate ~ctx:[declaration] count = Some one);
    check (evaluate ~t:one count = Some one);
    check (!tally = 10);
    let g = ref 0 in
    Whnf_memo.with_graph g (fun () -> check (evaluate (fun () -> None) = None));
    Whnf_memo.with_graph g (fun () -> check (evaluate miss = None));
    Whnf_memo.with_graph (ref 0) (fun () -> check (evaluate count = Some one));
    check (evaluate count = Some one);
    check (!tally = 12);
    Whnf_memo.check := true;
    check (evaluate count = Some one && !tally = 13);
    Whnf_memo.check := false;
    M.with_guarded_evaluations environment universes keep rule (fun cache ->
      check (M.share_evaluation cache (S budget) [] one
        (fun () -> M.share_evaluation cache budget [] zero count) = Some one));
    check (!tally = 14));
  (try Whnf_memo.with_scope (fun () ->
       ignore (evaluate (fun () -> raise Exit))); check false with Exit -> ());
  check (Array.length !M.roots = 0);
  Whnf_memo.with_scope (fun () ->
    (try ignore (evaluate (fun () -> raise Exit)); check false with Exit -> ());
    check (evaluate count = Some one && !tally = 15));
  check (Array.length !M.roots = 0);
  print_endline "guarded declaration replay: ok"

let () =
  let module M = Ln_argument_memo in
  let open Datatypes in
  let rec fuel n = if n = 0 then O else S (fuel (n-1)) in
  let child = fuel 1024 in
  let policy run = M.with_guarded_evaluations environment universes backend backend run in
  let leaf t answer = policy (fun cache -> M.share_evaluation cache child [] t answer) in
  let unexpected () = failwith "unexpected guarded reduction" in
  Whnf_memo.with_scope (fun () ->
    check (leaf zero (fun () -> Some one) = Some one);
    policy (fun cache ->
      let visited = ref false in
      let root () = M.share_evaluation cache child [] zero
          (fun () -> visited := true; Some one) in
      check (M.share_evaluation cache (S child) [] one root = Some one);
      check !visited);
    (* A mismatch in recomputation mode must be visible. *)
    check (leaf zero (fun () -> Some one) = Some one);
    Whnf_memo.check := true;
    (match leaf zero (fun () -> None) with
    | exception Failure message -> check (message = "LN guarded root replay mismatch")
    | _ -> check false);
    Whnf_memo.check := false;
    (* Force a hash collision and check both replacement and eviction. *)
    let slot t = Syntax_sharing.hash t land (Array.length !M.roots - 1) in
    let seen = Array.make (Array.length !M.roots) None in
    let rec collision n =
      let t = raw n in
      let i = slot t in
      match seen.(i) with
      | Some first -> first, t
      | None -> seen.(i) <- Some t; collision (S n)
    in
    let first, other = collision (S O) in
    check (leaf first (fun () -> Some one) = Some one);
    check (leaf other (fun () -> None) = None);
    check (leaf other unexpected = None);
    check (leaf first (fun () -> Some one) = Some one);
    check (leaf first unexpected = Some one));
  print_endline "guarded root accounting and eviction: ok"

(* A term at a fixed depth may occur in many local contexts.
   An equivalent rebuilt context can reuse the result. A different
   local definition must never be treated as the same input. *)
let () =
  let module M = Ln_argument_memo in
  let open Ast in
  let open TemplateBasicAst in
  let term = raw Datatypes.O in
  let annotation = { BasicAst.binder_name = BasicAst.Rocq_nAnon;
                     binder_relevance = BasicAst.Relevant } in
  let context x = [{ decl_name = annotation; decl_body = Some x; decl_type = term }] in
  let calls = ref 0 in
  let check_cache cache =
    let request value =
      let ctx = context value in
      let answer = M.share_evaluation cache (Datatypes.S Datatypes.O) ctx term
        (fun () -> incr calls; Some value) in
      assert (answer = Some value)
    in
    let rec run i n =
      if i < 512 then (
        request (raw n);
        run (i+1) (Datatypes.S n))
    in
    run 0 Datatypes.O;
    run 0 Datatypes.O;
    assert (!calls = 512)
  in
  M.with_evaluations check_cache;
  print_endline "guarded context reuse: ok"
