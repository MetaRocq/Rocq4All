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
    check (get [declaration] zero one no = no); check (!calls = 1);
    (* A completed answer is shared, whatever it is. *)
    check (force pending = no); check (!calls = 1);
    check (get [declaration] zero one yes = no); check (!calls = 1);
    check (get [] zero one yes = yes); check (get [] zero one no = yes);
    check (get [] one one None = None); check (get [] one one yes = None);
    check (!calls = 3);
    (* A value forced twice runs once. *)
    let twice = ask [] one zero yes in
    check (force twice = yes); check (force twice = yes); check (!calls = 4);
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
    check (get [] zero one no = no);
    check (force straddle = no); check (!calls = 1));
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
    check (staged second None = None); check (!calls = 3);
    check (staged first yes = no); check (staged second yes = None);
    check (get [] zero one no = yes); check (!calls = 3);
    (* A staged body reaches a comparer through its backend: two backends
       never share, with or without the tag. *)
    check (get ~back:first [] zero one no = no);
    check (get ~back:second [] zero one None = None);
    check (get ~back:first [] zero one yes = no); check (!calls = 5));
  (* A nested scope is the enclosing one: it sees and extends the same table,
     and its end, also by an exception, does not end the enclosing scope. *)
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    ignore (get [] zero one yes);
    Whnf_memo.with_scope (fun () ->
      check (get [] zero one no = yes);
      ignore (get [] one zero no));
    check (get [] one zero yes = no); check (!calls = 2);
    (try Whnf_memo.with_scope (fun () -> raise Exit) with Exit -> ());
    check (get [] zero one no = yes); check (get [] one zero yes = no);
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
    (* Once stored, the failing comparison is not run. *)
    check (force failing = no); check (!calls = 2));
  (* Check mode: a hit runs the comparison again and compares. *)
  let mismatches = ref 0 in
  let report = !Argument_memo.mismatch in
  Whnf_memo.check := true; Argument_memo.mismatch := (fun () -> incr mismatches);
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    check (get [] zero one yes = yes);
    check (get [] zero one yes = yes); check (!calls = 2); check (!mismatches = 0);
    check (get [] zero one no = no); check (!mismatches = 1);
    check (get [] zero one None = None); check (!mismatches = 2);
    ignore (get [] one zero None); ignore (get [] one zero None); check (!mismatches = 2);
    ignore (get [] one zero no); check (!mismatches = 3);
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
     second run of the comparer would succeed (whnf_memo.ml, "Guarded
     probes"); the shared answer is the first decline. Both are admissible
     answers of a positive proposal: the caller keeps its own comparison. *)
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
    check (plain body (body 0) = Some zero);
    (* Another level has no entry: its run now succeeds. *)
    check (guarded 1 = yes); check (!runs = 2);
    (* The first level replays its decline. *)
    check (guarded 0 = no); check (!runs = 2);
    (* In check mode the weak-head table does not replay, the guarded run
       declines again, and the recomputation agrees with the stored decline. *)
    let seen = ref 0 in
    Whnf_memo.check := true; Argument_memo.mismatch := (fun () -> incr seen);
    check (guarded 0 = no); check (!runs = 3); check (!seen = 0);
    Whnf_memo.check := false; Argument_memo.mismatch := report);
  check (let r, h, s, _ = Argument_memo.stats () in r > 0 && h > 0 && s > 0 && h + s <= r);
  print_endline "argument memo tests: ok"
