(* Replay tests for whnf_memo.ml; mock reference trees assert no kernel typing. *)
let check b = if not b then failwith "WHNF answer replay"
let raw n = Ast.cached_Rocq_tRel n
let zero = raw Datatypes.O
let one = raw (Datatypes.S Datatypes.O)
let name = {BasicAst.binder_name=BasicAst.Rocq_nAnon; binder_relevance=BasicAst.Relevant}
let declaration = {TemplateBasicAst.decl_name=name; decl_body=None; decl_type=zero}
let environment = ref 0 and universes = ref 0
let calls = ref 0
(* A reference tree that asks one nested request before returning. *)
let reference answer () = incr calls; PFix.Rocq_o_rec ((), fun () -> PFix.Rocq_o_ret answer)
let rec finish = function
  | PFix.Rocq_o_ret v -> v
  | PFix.Rocq_o_grd (_, k) -> finish (k (Obj.repr ()))
  | PFix.Rocq_o_rec (q, k) -> finish (k q)
let ask ?(env=environment) ?(uni=universes) context term answer =
  Whnf_memo.share env uni context term (reference answer)
let returned = function PFix.Rocq_o_ret _ -> true | _ -> false
(* Full and Nat-only registration can see the same environment and names. *)
let check_registration_producers () =
  let flags shortcut validators expected =
    let registration =
      Oracle_memo.registration shortcut validators environment universes "Nat" "Bool"
        (Partial.p_ret expected) in
    registration.Partial.value (Obj.repr ()) in
  let sort = Obj.repr (ref 0) and instance = Obj.repr (ref 0) in
  let validators = sort, instance in
  Stdlib.List.iter (fun shortcut ->
    ignore (flags (not shortcut) validators true);
    check (not (flags shortcut validators false));
    check (flags shortcut (Obj.repr (ref 0), instance) true);
    check (not (flags shortcut validators false));
    check (flags shortcut (sort, Obj.repr (ref 0)) true);
    check (not (flags shortcut validators false));
    Whnf_memo.with_graph (ref 0) (fun () -> check (flags shortcut validators true));
    check (not (flags shortcut validators false));
    check (flags (not shortcut) validators true)) [true; false]

(* Mock registrations. Each request gets fresh validators, so a call can
   only be skipped through the prefix cache. *)
let check_registration_prefix () =
  let open Ast.Env in
  let open TemplateNatOracleRegistry in
  let module Memo = Oracle_registration_memo in
  let key s = Kernames.MPfile [], Byte_string.of_string s in
  let ind s = { Kernames.inductive_mind = key s; inductive_ind = Datatypes.O } in
  let nat = ind "Nat" and bool = ind "Bool" in
  let mono = Universes.Monomorphic_ctx in
  let empty = Universes.Polymorphic_ctx ([], Universes.UnivConstraintSet.empty) in
  let poly = Universes.Polymorphic_ctx ([BasicAst.Rocq_nAnon], Universes.UnivConstraintSet.empty) in
  let extend kn u ds =
    (kn, ConstantDecl { cst_type = zero; cst_body = None; cst_universes = u;
        cst_relevance = BasicAst.Relevant; cst_quot = None; cst_height = Datatypes.O;
        cst_abbrev = false; cst_opaque = false }) :: ds in
  let full = { flag_add = true; flag_mul = true; flag_pow = true; flag_shl = true;
    flag_sub = true; flag_beq = true; flag_ble = true; flag_div = true;
    flag_mod = true; flag_shr = true } in
  let execute p = p.Partial.value (Obj.repr ()) in
  let request ?(shortcut=true) ?(n=nat) ?(b=bool) ?(flags=full) ds hit =
    let fresh = ref false in
    let p = { (Partial.p_ret flags) with Partial.value = (fun _ -> fresh := true; flags) } in
    let validators = Obj.repr (ref 0), Obj.repr (ref 0) in
    let answer = execute (Memo.registration shortcut validators ds (ref 0) n b p) in
    check (answer = flags);
    check (!fresh = (not hit || not Memo.enabled || Memo.audit || !Whnf_memo.check)) in
  let step cache ds run =
    let kn = key "next" in
    let p = { (Partial.p_ret None) with Partial.value = (fun _ -> run kn) } in
    execute (Memo.observe cache Fun.id kn ds p) in
  let accept cache ds u run =
    Option.get (step cache ds (fun kn -> run (); Some (extend kn u ds))) in
  let cache = Memo.create () in
  let ds = accept cache [] mono (fun () -> request [] false) in
  let next = accept cache ds poly (fun () ->
    request ds true;
    request ~shortcut:false ds false;
    request ~n:(ind "other") ds false;
    request ~b:(ind "other") ds false;
    request (extend (key "temporary") mono ds) false;
    Whnf_memo.with_graph (ref 0) (fun () -> request ds false)) in
  request next false;
  ignore (accept (Memo.create ()) next mono (fun () -> request next false));
  ignore (step cache next (fun _ ->
    request next true;
    request ~shortcut:false next false;
    None));
  ignore (accept cache next mono (fun () -> request next false));
  ignore (accept cache ds mono (fun () -> request ds false));
  let misses u run =
    let cache = Memo.create () in
    let ds = accept cache [] u run in
    ignore (accept cache ds mono (fun () -> request ds false)) in
  let from_empty = Memo.create () in
  let ds = accept from_empty [] empty (fun () -> request ~shortcut:false [] false) in
  ignore (accept from_empty ds poly (fun () -> request ~shortcut:false ds true));
  misses poly (fun () -> request [] false);
  let u = LeanQuotient.type1_universe in
  let c = Universes.UnivConstraint.make u UnivConstraintType.ConstraintType.Le u in
  let constrained = Universes.Polymorphic_ctx ([], Universes.UnivConstraintSet.singleton c) in
  misses constrained (fun () -> request [] false);
  misses mono (fun () -> request ~flags:{full with flag_beq = false} [] false);
  (* Reuse a partial registry only until the first missing head arrives. *)
  let missing = {full with flag_shr = false; flag_shl = false} in
  let publish_when introduced =
    let cache = Memo.create () in
    let before = accept cache [] mono (fun () -> request ~flags:missing [] false) in
    let ds = accept cache before poly (fun () -> request ~flags:missing before true) in
    let kn = introduced nat in
    let next = extend kn mono ds in
    ignore (execute (Memo.observe cache Fun.id kn ds (Partial.p_ret (Some next))));
    let after = accept cache next mono (fun () -> request ~flags:missing next false) in
    ignore (accept cache after mono (fun () -> request after false));
    let cache = Memo.create () in
    let p = { (Partial.p_ret None) with Partial.value = (fun _ ->
      request ~flags:missing [] false; Some (extend kn mono [])) } in
    let first = Option.get (execute (Memo.observe cache Fun.id kn [] p)) in
    ignore (accept cache first mono (fun () -> request first false)) in
  Stdlib.List.iter publish_when [oracle_shl; oracle_shr];
  misses mono (fun () -> Whnf_memo.with_graph (ref 0) (fun () -> request [] false));
  misses mono (fun () -> request (extend (key "temporary") mono []) false);
  let cache = Memo.create () in
  let next = Option.get (step cache [] (fun kn ->
    request [] false; Some (extend kn mono ds))) in
  ignore (accept cache next mono (fun () -> request next false));
  let mismatch = Option.get (step cache [] (fun _ ->
    request [] false; Some (extend (key "different") mono []))) in
  ignore (accept cache mismatch mono (fun () -> request mismatch false));
  (try ignore (step cache [] (fun _ -> request [] false; raise Exit)) with Exit -> ());
  check (!Memo.active = None);
  ignore (accept cache [] mono (fun () -> request [] false))

let check_head_replay () =
  let module Memo = Ln_head_memo in
  let module H = TemplateLNKernelSubstitution.TemplateLNKernelSubstitution in
  let open BasicAst in
  let open TemplateBasicAst in
  let enabled = Memo.mode <> Some "0" in
  let audit = Memo.mode = Some "check" || !Whnf_memo.check in
  let unfolds _ = true in
  let binding = { declaration with decl_body = Some zero } in
  let hidden = { binding with decl_name = { name with binder_relevance = Irrelevant } } in
  let changed = { binding with decl_body = Some one } in
  let request ?(ds=environment) ?(us=universes) ?(policy=unfolds)
      ?(rel=Relevant) ?(subject=one) ctx hit run expected =
    let fresh = ref false in
    let reference = { (Partial.p_ret expected) with
      Partial.value = (fun _ -> fresh := true; run ()) } in
    let p = Memo.share ds us policy ctx rel subject reference in
    check (p.Partial.value (Obj.repr ()) == expected);
    check (!fresh = (not hit || not enabled || audit)) in
  let local ctx hit expected =
    request ctx hit (fun () ->
      Stdlib.Option.value ~default:one (H.contract_local ctx Relevant one)) expected in
  local [] false one;
  Whnf_memo.with_scope (fun () ->
    local [] false one;
    local [binding] false zero;
    (* The oldest binder keeps name 1. Its type and unused newer binders
       play no role in this reduction. *)
    local [changed; {binding with decl_type=one}] true zero;
    local [hidden] false one;
    local [declaration] true one;
    local [binding] false zero;
    let read () = ignore (Memo.lookup [binding] (Datatypes.S Datatypes.O)); zero in
    request ~ds:(ref 0) [binding] false read zero;
    request ~us:(ref 0) [binding] false read zero;
    request ~policy:(fun _ -> false) [binding] false read zero;
    request ~rel:Irrelevant [binding] false (fun () -> one) one;
    Whnf_memo.with_graph (ref 0) (fun () -> local [binding] false zero);
    local [binding] true zero;
    let sized ctx hit result =
      request ~subject:zero ctx hit (fun () ->
        ignore (Memo.size (Stdlib.List.length ctx)); result) result in
    sized [] false zero;
    sized [binding] false one;
    sized [hidden] true one;
    (try
       request ~subject:zero [] false (fun () -> raise Exit) zero;
       check false
     with Exit -> ());
    check (!Memo.recording = None);
    sized [] false zero);
  check (Memo.Keys.length Memo.entries = 0);
  Whnf_memo.with_scope (fun () ->
    let many () =
      for _ = 1 to 65 do ignore (Memo.lookup [] Datatypes.O) done;
      one in
    request [] false many one;
    local [] false one;
    let nested () = local [] false one; zero in
    request ~subject:zero [] false nested zero;
    request ~subject:zero [] false nested zero)

let check_native_indices () =
  let module K = TemplateLNKernelReadback.TemplateLNKernelReadback in
  let module M = Ln_inner_memo in
  let rec nat n = if n = 0 then Datatypes.O else Datatypes.S (nat (n - 1)) in
  Stdlib.List.iter (fun size ->
    let ctx = Stdlib.List.init size (fun i ->
      {declaration with decl_body = Some (raw (nat (i mod 8)))}) in
    (* A repeated body must not hide an off-by-one error. Check the
       identity of the entire declaration returned for each name. *)
    for i = 0 to size + 2 do
      match K.lookup ctx (nat i) with
      | None -> check (i = 0 || i > size)
      | Some d -> check (i > 0 && i <= size && d == Stdlib.List.nth ctx (size-i))
    done) [0; 1; 2; 31; 1024; 1025];
  let policy = Obj.repr environment in
  let a = M.Key.{ guard=policy; environment=0; fuel=Datatypes.O;
    unfolds=policy; valid_sort=policy; valid_instance=policy; kind=M.Exposure;
    context_key=1; context=[declaration]; left=one; right=one } in
  let b = {a with context=[{declaration with decl_body=Some one}]} in
  check (M.Key.hash a = M.Key.hash b);
  check (not (M.Key.equal a b));
  check (not (M.Key.equal a {a with context_key=2}));
  check (M.Key.equal a {a with context=[{declaration with decl_type=zero}]})

let () =
  check_native_indices ();
  check_head_replay ();
  check_registration_producers ();
  check_registration_prefix ();
  (* Outside a declaration scope the hook is the reference. *)
  calls := 0;
  check (finish (ask [] one (Some zero)) = Some zero);
  check (finish (ask [] one (Some zero)) = Some zero); check (!calls = 2);
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    (* A completed answer is replayed, an unfinished tree is not. *)
    let pending = ask [declaration] one (Some zero) in
    check (not (returned pending)); check (!calls = 1);
    let again = ask [declaration] one (Some zero) in
    check (not (returned again)); check (!calls = 2);
    check (finish pending = Some zero);
    let replay = ask [declaration] one (Some one) in
    check (returned replay); check (finish replay = Some zero); check (!calls = 2);
    (* Failed completed answers are answers of the graph as well. *)
    check (finish (ask [] one None) = None);
    check (returned (ask [] one (Some zero))); check (!calls = 3);
    (* Every component of the key matters. *)
    calls := 0;
    let fields = [
      {declaration with TemplateBasicAst.decl_type=one};
      {declaration with TemplateBasicAst.decl_body=Some zero};
      {declaration with TemplateBasicAst.decl_body=Some one};
      {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_relevance=BasicAst.Irrelevant}};
      {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_name=BasicAst.Rocq_nNamed (Byte_string.of_string "x")}}] in
    Stdlib.List.iter (fun d -> ignore (finish (ask [d] one (Some zero)))) fields;
    check (!calls = 5);
    ignore (finish (ask [declaration; declaration] one (Some zero))); check (!calls = 6);
    ignore (finish (ask [declaration; Stdlib.List.hd fields] one (Some zero))); check (!calls = 7);
    ignore (finish (ask ~env:(ref 0) [declaration] one (Some zero))); check (!calls = 8);
    ignore (finish (ask ~uni:(ref 0) [declaration] one (Some zero))); check (!calls = 9);
    let app = Ast.cached_Rocq_tApp zero [one] in
    let clone : Ast.term = Obj.obj (Obj.dup (Obj.repr app)) in
    check (app != clone);
    check (finish (ask [] app (Some zero)) = Some zero);
    let cached = ask [] clone (Some one) in
    if Syntax_sharing.canonical_ids then begin
      check (returned cached); check (finish cached = Some zero); check (!calls = 10)
    end else begin
      check (not (returned cached)); check (finish cached = Some one); check (!calls = 11)
    end;
    let different = Ast.cached_Rocq_tApp zero [zero] in
    check (not (returned (ask [] different (Some one))));
    check (!calls = (if Syntax_sharing.canonical_ids then 11 else 12));
    (* Equal names in two native representations, and rebuilt contexts, match. *)
    let named n = {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_name=BasicAst.Rocq_nNamed n}} in
    let x = Byte_string.of_string "x" and y = Byte_string.Cons ('x', Byte_string.of_string "") in
    calls := 0;
    ignore (finish (ask [named x; declaration] one (Some zero)));
    check (returned (ask [named y; {declaration with TemplateBasicAst.decl_type=zero}] one (Some zero)));
    check (!calls = 1));
  (* A new scope starts empty; a continuation resumed after its scope stores nothing. *)
  calls := 0;
  let late = Whnf_memo.with_scope (fun () ->
    check (not (returned (ask [declaration] one (Some zero)))); ask [] one (Some zero)) in
  Whnf_memo.with_scope (fun () ->
    ignore (finish late);
    check (not (returned (ask [] one (Some zero)))); check (!calls = 3));
  (* Bounded: reaching the capacity clears the table. *)
  Whnf_memo.capacity := 2;
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    let a = Ast.cached_Rocq_tApp zero [zero] and b = Ast.cached_Rocq_tApp one [zero]
    and c = Ast.cached_Rocq_tApp one [one] in
    Stdlib.List.iter (fun t -> ignore (finish (ask [] t (Some zero)))) [a; b; c];
    check (!calls = 3);
    check (returned (ask [] c (Some zero)));
    check (not (returned (ask [] a (Some zero)))); check (!calls = 4));
  Whnf_memo.capacity := Whnf_memo.default_capacity;
  (* A staged request body has its own answers: one staging never replays the
     answers of another staging or of the reference body, nor the converse. *)
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    let first = ref 0 and second = ref 0 in
    let staged s answer = finish (Whnf_memo.with_graph s (fun () -> ask [] one answer)) in
    check (finish (ask [] one (Some zero)) = Some zero); check (!calls = 1);
    check (staged first (Some one) = Some one); check (!calls = 2);
    check (staged second None = None); check (!calls = 3);
    check (staged first (Some zero) = Some one);
    check (staged second (Some zero) = None);
    check (finish (ask [] one (Some one)) = Some zero); check (!calls = 3);
    (* The staging ends with its step, also by an exception. *)
    (try Whnf_memo.with_graph first (fun () -> failwith "step") with Failure _ -> ());
    check (finish (ask [] one (Some one)) = Some zero); check (!calls = 3);
    (* Nested stagings restore the enclosing one. *)
    Whnf_memo.with_graph first (fun () ->
      Whnf_memo.with_graph second (fun () -> ());
      check (finish (ask [] one (Some zero)) = Some one)); check (!calls = 3));
  (* A nested scope is the enclosing one: it sees and extends the same table,
     and its end, also by an exception, does not end the enclosing scope. *)
  let a = Ast.cached_Rocq_tApp zero [zero] and b = Ast.cached_Rocq_tApp one [zero] in
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    ignore (finish (ask [] a (Some zero)));
    Whnf_memo.with_scope (fun () ->
      check (returned (ask [] a (Some one)));
      ignore (finish (ask [] b (Some one))));
    check (finish (ask [] b (Some zero)) = Some one); check (!calls = 2);
    (try Whnf_memo.with_scope (fun () -> raise Exit) with Exit -> ());
    check (returned (ask [] a (Some one))); check (returned (ask [] b (Some zero)));
    check (!calls = 2));
  (* An exception ends the scope: no hook outside, and the next scope is empty. *)
  calls := 0;
  (try Whnf_memo.with_scope (fun () -> ignore (finish (ask [] a (Some zero))); raise Exit)
   with Exit -> ());
  check (not (returned (ask [] a (Some zero)))); check (!calls = 2);
  ignore (finish (ask [] a (Some zero)));
  Whnf_memo.with_scope (fun () ->
    check (not (returned (ask [] a (Some zero)))); check (!calls = 4));
  (* An interpreter that drops a continuation, as a guard does when it
     declines, leaves no entry: the next request runs its own reference. *)
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    (match ask [] a (Some zero) with
     | PFix.Rocq_o_rec ((), _) -> ()
     | _ -> check false);
    let next = ask [] a (Some one) in
    check (not (returned next)); check (finish next = Some one); check (!calls = 2);
    check (finish (ask [] a (Some zero)) = Some one); check (!calls = 2));
  (* Check mode: a hit runs the reference tree again and compares. *)
  let mismatches = ref 0 in
  let report = !Whnf_memo.mismatch in
  Whnf_memo.check := true; Whnf_memo.mismatch := (fun () -> incr mismatches);
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    ignore (finish (ask [] a (Some (Ast.cached_Rocq_tApp zero [one]))));
    let same = ask [] a (Some (Ast.cached_Rocq_tApp zero [one])) in
    check (not (returned same)); check (!calls = 2);
    check (finish same = Some (Ast.cached_Rocq_tApp zero [one])); check (!mismatches = 0);
    check (finish (ask [] a (Some one)) = Some one); check (!mismatches = 1);
    check (finish (ask [] a None) = None); check (!mismatches = 2);
    ignore (finish (ask [] b None)); ignore (finish (ask [] b None)); check (!mismatches = 2);
    (* A dropped check continuation reports nothing. *)
    ignore (ask [] a (Some one)); check (!mismatches = 2));
  Whnf_memo.check := false; Whnf_memo.mismatch := report;
  (* The extracted guard, and the documented difference with the Rocq
     function. The body asks the forbidden request 1 inside the weak-head
     request 0. A guarded step of 0 exposes that request and declines at it,
     and stores nothing. Once an unguarded run has stored the answer of 0,
     the same guarded step no longer sees request 1 and succeeds, with the
     reference answer; the Rocq guarded run declines in both cases. *)
  let module Guard = TemplateConversionRequestGuard.RequestGuard in
  Whnf_memo.with_scope (fun () ->
    let body q =
      if q = 0 then Whnf_memo.share environment universes [] a
        (fun () -> PFix.Rocq_o_rec (1, fun answer -> PFix.Rocq_o_ret answer))
      else PFix.Rocq_o_ret (Some zero) in
    let rec plain tree = match tree with
      | PFix.Rocq_o_ret v -> v
      | PFix.Rocq_o_grd (_, k) -> plain (k (Obj.repr ()))
      | PFix.Rocq_o_rec (q, k) -> plain (k (plain (body q))) in
    let allowed q = q <> 1 in
    let rec probe tree = match tree with
      | PFix.Rocq_o_ret v -> v
      | PFix.Rocq_o_grd (_, k) -> probe (k (Obj.repr ()))
      | PFix.Rocq_o_rec (q, k) -> probe (k (probe (Guard.step body allowed q))) in
    check (probe (Guard.step body allowed 0) = None);
    check (not (returned (body 0)));
    check (plain (body 0) = Some zero);
    check (returned (body 0));
    check (probe (Guard.step body allowed 0) = Some (Some zero));
    (* In check mode the reference tree runs again, and the guard declines. *)
    Whnf_memo.check := true;
    check (probe (Guard.step body allowed 0) = None);
    Whnf_memo.check := false);
  print_endline "whnf memo tests: ok"
