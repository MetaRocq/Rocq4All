(* Distributed under the terms of the MIT license. *)

(* The scope is a single partially applied argument comparator. Declarations,
   universes, evaluator closures and both mode flags are captured by that
   comparator. Never move a table across comparators. A hit reuses the
   completed Boolean computation at exactly the same remaining fuel, context
   and ordered pair, including failed probes. *)
module Key = struct
  type t = Datatypes.nat * Ast.Env.context * Ast.term * Ast.term
  let equal (n, ctx, t, u) (m, other, x, y) =
    n == m && t == x && u == y && Context_evidence.Context.equal ctx other
  let hash (_, _, t, u) = Syntax_sharing.hash t * 31 + Syntax_sharing.hash u
end
module Table = Hashtbl.Make (Key)
type cache = bool Table.t

let argument_capacity = 262_144

let with_arguments run = run (Table.create 32)

let share cache fuel ctx left right run =
  let key = fuel, ctx, left, right in
  match Table.find_opt cache key with
  | Some answer ->
      if !Whnf_memo.check && run () <> answer then
        failwith "LN argument comparison replay mismatch";
      answer
  | None ->
      let answer = run () in
      (* Long comparisons move between independent subterms. Keep caching
         new work even after the initial part filled the table. *)
      if Table.length cache >= argument_capacity then Table.clear cache;
      Table.replace cache key answer;
      answer

(* Each table belongs to one guarded evaluator closure. The closure fixes
   the rule, the folded constants, the environment and universe comparison.
   Physical identity of every input suffices even for a failed probe. *)
let rec depth_of n = function
  | Datatypes.O -> n
  | Datatypes.S k -> depth_of (n + 1) k

(* The evaluator can visit one term at many budgets. Mix the remaining
   depth into the bucket index. The original physical key still decides
   every hit. For a recursive predecessor obtain the depth in constant
   time, and count from scratch for unrelated calls. *)
(* Guarded evaluation may visit the same term and depth under many
   different contexts. Include the context in bucket selection. The
   comparator must still check all three inputs. *)
module Evaluations = Hashtbl.Make (struct
  type t = int * Datatypes.nat * Ast.Env.context * Ast.term
  let equal (_, n, ctx, t) (_, m, other, u) =
    n == m && t == u && Context_evidence.Context.equal ctx other
  let hash (mixed, _, _, t) = Syntax_sharing.hash t lxor (mixed * 65599)
end)

type exact_cache = {
  exact : Ast.term option Evaluations.t;
    mutable recent_context : Ast.Env.context;
    mutable recent_hash : int;
  mutable parent : (Datatypes.nat * int) option;
}

let share_exact cache fuel ctx term run =
  let parent = cache.parent in
  let depth = match parent with
    | Some (Datatypes.S child, n) when child == fuel -> n - 1
    | _ -> depth_of 0 fuel
  in
  if cache.recent_context != ctx then begin
    cache.recent_context <- ctx;
    cache.recent_hash <- Context_evidence.Context.hash ctx
  end;
  let key = depth + cache.recent_hash * 65599, fuel, ctx, term in
  let compute () =
    cache.parent <- Some (fuel, depth);
    match run () with
    | answer -> cache.parent <- parent; answer
    | exception exn -> cache.parent <- parent; raise exn
  in
  match Evaluations.find_opt cache.exact key with
  | Some answer ->
      if !Whnf_memo.check && not (Whnf_memo.same_answer (compute ()) answer) then
        failwith "LN guarded evaluation replay mismatch";
      answer
  | None ->
      let answer = compute () in
      if Evaluations.length cache.exact < 65_536 then Evaluations.replace cache.exact key answer;
      answer

(* In guarded_rule_cached the only observation of the depth parameter
   is the test for zero. Every recursive call uses its predecessor and
   passes through the same hook. The rule, including its own literal
   depth, is fixed by the closure. A completed traversal which never
   observed zero therefore has exactly the same execution at any budget
   covering its deepest call. Count every child, including failed
   alternatives and cache hits. Never reuse a traversal that saw zero.

   Use this only for the deep evaluator. The small evaluator retains
   exact keys, including its negative answers at zero. *)
module Traversals = Hashtbl.Make (struct
  type t = Ast.Env.context * Ast.term
  let equal (ctx, t) (other, u) = ctx == other && t == u
  let hash (_, t) = Syntax_sharing.hash t
end)

type traversal_cache = {
  entries : (int * Ast.term option) Traversals.t;
  mutable frame : (Datatypes.nat * int) option;
  mutable needed : int;
}

type evaluator = Exact of exact_cache | Deep of traversal_cache

(* The local table and its fuel accounting belong to one evaluator.
   Only completed root evaluations cross that boundary. In particular a
   declaration hit never bypasses accounting in an active traversal. *)
type policy = { declarations : Obj.t; universes : Obj.t; keep : Obj.t; rule : Obj.t }
type evaluation_cache = { policy : policy option; mutable selected : evaluator option }

let with_evaluations run = run { policy = None; selected = None }

(* Set ROCQ4ALL_LN_GUARDED_MEMO=0 for the original per-evaluator cache,
   or =check to recompute hits. The counters cover root requests only. *)
let mode = Sys.getenv_opt "ROCQ4ALL_LN_GUARDED_MEMO"
let stats = Sys.getenv_opt "ROCQ4ALL_LN_GUARDED_STATS" = Some "1"
let lookups = ref 0 and hits = ref 0
let report () = Printf.eprintf "GUARDED requests=%d hits=%d\n%!" !lookups !hits
let () = if stats then at_exit report

let with_guarded_evaluations declarations universes keep rule run =
  if mode = Some "0" then with_evaluations run else
  let policy = { declarations = Obj.repr declarations; universes = Obj.repr universes;
                 keep = Obj.repr keep; rule = Obj.repr rule } in
  run { policy = Some policy; selected = None }

(* GuardedReplay.replay_exact covers the replay decision for the last
   completed entry in a slot. The native implementation is responsible
   for matching immutable inputs, clearing the declaration scope and
   publishing an entry only after a normal return.

   One candidate per slot. Never scan a chain of occurrences of the same
   term in different contexts. A collision can only evict a prior answer.
   The scope and staging match by identity, as do the immutable inputs
   and policy closures. Fuel equality is exact, even for failed probes. *)
type entry = {
  policy_key : policy; stage : Obj.t option; budget : Datatypes.nat;
  context : Ast.Env.context; subject : Ast.term; result : Ast.term option
}
let roots : entry option array ref = ref [||]
let () = Whnf_memo.on_scope_end (fun () -> roots := [||])

let share_root p scope fuel ctx term run =
  if stats then incr lookups;
  if Array.length !roots = 0 then roots := Array.make 1024 None;
  let index = Syntax_sharing.hash term land (Array.length !roots - 1) in
  let stage = !Whnf_memo.staging in
  let known = match !roots.(index) with
    | Some e when e.subject == term && e.context == ctx &&
        e.policy_key.keep == p.keep && e.policy_key.rule == p.rule &&
        e.policy_key.declarations == p.declarations && e.policy_key.universes == p.universes &&
        Whnf_memo.same_staging e.stage stage && (e.budget == fuel || e.budget = fuel) ->
        Some e.result
    | _ -> None
  in
  let store result () =
    match !Whnf_memo.active with
    | Some current when current == scope ->
        !roots.(index) <- Some { policy_key = p; stage; budget = fuel; context = ctx;
                                  subject = term; result }
    | _ -> ()
  in
  let check cached fresh () =
    if not (Whnf_memo.same_answer cached fresh) then
      failwith "LN guarded root replay mismatch"
  in
  Ln_replay_policy.replay known (!Whnf_memo.check || mode = Some "check")
    run store (fun () -> if stats then incr hits) check (fun answer () -> answer) ()

let share_traversal cache fuel ctx term run =
  let parent = cache.frame and previous = cache.needed in
  let available = match parent with
    | None -> depth_of 0 fuel
    | Some (Datatypes.S child, n) when child == fuel -> n - 1
    | Some _ -> invalid_arg "guarded evaluator did not descend by one"
  in
  let key = ctx, term in
  let observe used =
    cache.frame <- parent;
    cache.needed <- match parent with
      | None -> 0
      | Some _ -> max previous (used + 1)
  in
  let compute () =
    cache.frame <- Some (fuel, available);
    cache.needed <- 1;
    match run () with
    | answer ->
        let used = cache.needed in
        observe used;
        if used <= available then begin
          if Traversals.length cache.entries >= 524_288 then
            Traversals.clear cache.entries;
          Traversals.replace cache.entries key (used, answer)
        end;
        answer
    | exception exn ->
        cache.frame <- parent;
        cache.needed <- previous;
        raise exn
  in
  match Traversals.find_opt cache.entries key with
  | Some (used, answer) when used <= available ->
      if !Whnf_memo.check then begin
        if not (Whnf_memo.same_answer (compute ()) answer) then
          failwith "LN guarded traversal replay mismatch"
      end else observe used;
      answer
  | _ -> compute ()

let local_evaluation cache fuel ctx term run =
  let selected = match cache.selected with
    | Some selected -> selected
    | None ->
        let selected =
          (* Both arithmetic evaluator depths revisit shared subterms at
             different remaining depths. Smaller probes retain exact keys. *)
          if depth_of 0 fuel < 1024 then Exact { exact = Evaluations.create 32; recent_context = []; recent_hash = 1; parent = None }
          else Deep { entries = Traversals.create 32; frame = None; needed = 0 }
        in
        cache.selected <- Some selected;
        selected
  in
  match selected with
  | Exact exact -> share_exact exact fuel ctx term run
  | Deep deep -> share_traversal deep fuel ctx term run

let share_evaluation cache fuel ctx term run =
  match cache.policy, cache.selected, !Whnf_memo.active with
  | Some p, (None | Some (Exact { parent = None; _ }) | Some (Deep { frame = None; _ })), Some scope ->
      share_root p scope fuel ctx term (fun () -> local_evaluation cache fuel ctx term run)
  | _ -> local_evaluation cache fuel ctx term run

(* In folded_compare each recursive call uses the predecessor of the
   caller's fuel. The only other observation of fuel is whether it is
   zero. If no call saw zero, the same computation can be replayed at
   any depth covering all the calls it made. Include unsuccessful
   branches and hits in the demand. A computation that reached zero
   still has an exact entry, but must never contribute to a replay at
   a different depth. *)
module Pairs = Hashtbl.Make (struct
  type t = Ast.Env.context * Ast.term * Ast.term
  let equal (ctx, t, u) (other, x, y) =
    t == x && u == y && Context_evidence.Context.equal ctx other
  let hash (_, t, u) = Syntax_sharing.hash t * 31 + Syntax_sharing.hash u
end)

type folded_cache = {
  complete : (int * bool) Pairs.t;
  bounded : bool Table.t;
  mutable caller : (Datatypes.nat * int) option;
  mutable required : int;
  mutable remaining : int;
  mutable failures_left : int;
}

let with_folded_limits remaining failures_left run =
  run { complete = Pairs.create 32; bounded = Table.create 8;
        caller = None; required = 0; remaining; failures_left }

let with_folded_budget remaining run = with_folded_limits remaining max_int run
let with_folded run = with_folded_budget max_int run

(* Count new comparisons, including failed alternatives. If the budget
   runs out, discard the entire table. Never record a partial answer.
   Each individual attempt owns its table. *)
exception Folded_limit

let attempt_with_limits limit failures run =
  try with_folded_limits limit failures run with Folded_limit -> false

let attempt_with_budget limit run = attempt_with_limits limit max_int run

(* Applied instance comparisons may traverse many independent fields.
   Even an extended attempt is bounded by the table capacity. *)
let attempt_folded extended run =
  (* The fast checker remembers unequal pairs. Here a negative result
     can depend on depth, so repeated failed alternatives may dominate a
     speculative comparison. Offset each new failure by one new success and
     retain the full visit limit for large successful record traversals.
     Cancellation declines the entire shortcut, as required by
     Folded.attempt_folded. Ordinary conversion remains responsible. *)
  attempt_with_limits (if extended then argument_capacity else 65_536) 4096 run

let share_folded cache fuel ctx t u run =
  let parent = cache.caller and previous = cache.required in
  let depth = match parent with
    | None -> depth_of 0 fuel
    | Some (Datatypes.S n, d) when n == fuel -> d - 1
    | Some _ -> invalid_arg "folded comparison did not descend by one"
  in
  let key = ctx, t, u in
  let observe need =
    cache.caller <- parent;
    cache.required <- match parent with
      | None -> 0
      | Some _ -> max previous (need + 1)
  in
  let compute () =
    if cache.remaining <= 0 then raise Folded_limit;
    cache.remaining <- cache.remaining - 1;
    cache.caller <- Some (fuel, depth);
    cache.required <- 1;
    match run () with
    | answer ->
        let need = cache.required in
        if answer then (if cache.failures_left < max_int then cache.failures_left <- cache.failures_left + 1) else begin
          cache.failures_left <- cache.failures_left - 1;
          if cache.failures_left <= 0 then raise Folded_limit
        end;
        observe need;
        if need <= depth then begin
          if Pairs.length cache.complete >= argument_capacity then
            Pairs.clear cache.complete;
          Pairs.replace cache.complete key (need, answer)
        end else begin
          if Table.length cache.bounded >= argument_capacity then
            Table.clear cache.bounded;
          Table.replace cache.bounded (fuel, ctx, t, u) answer
        end;
        answer
    | exception e ->
        cache.caller <- parent;
        cache.required <- previous;
        raise e
  in
  let replay need answer =
    if !Whnf_memo.check then begin
      if compute () <> answer then failwith "LN folded comparison replay mismatch"
    end else observe need;
    answer
  in
  match Pairs.find_opt cache.complete key with
  | Some (need, answer) when need <= depth -> replay need answer
  | _ ->
      match Table.find_opt cache.bounded (fuel, ctx, t, u) with
      | Some answer -> replay (depth + 1) answer
      | None -> compute ()

(* As in fast_constant.deq, remember completed comparisons within one
   declaration. Use ordered keys for both answers because the shortcut
   has directional heuristics. The residual work of a binder_tree never
   escapes this call. No subrequest or continuation is memoized here. *)
module Binder_leaf = struct
  module Answers = Hashtbl.Make (struct
    type t = Obj.t * Obj.t * Obj.t option * bool * bool * Ast.Env.context * Ast.term * Ast.term
    let hash (_,_,_,_,_,_,x,y) = Syntax_sharing.hash x * 65599 + Syntax_sharing.hash y
    let equal (d,v,s,b,h,g,x,y) (e,w,z,c,i,f,t,u) =
      b = c && h = i && d == e && v == w && Whnf_memo.same_staging s z &&
      Context_evidence.Context.same_term x t && Context_evidence.Context.same_term y u &&
      Context_evidence.Context.equal g f
  end)
  let answers : bool Answers.t = Answers.create 16
  let enabled = Sys.getenv_opt "ROCQ4ALL_BINDER_MEMO" <> Some "0"
  let audit = Sys.getenv_opt "ROCQ4ALL_BINDER_AUDIT" = Some "1"
  (* A weak-head hit can shorten a metered traversal. When the weak-head
     table is cleared, discard results that may have depended on its hits. *)
  (* Exhaustion is a scheduling hint only. Allow a retry, since a
     subsequent attempt can benefit from newly cached reductions. *)
  let exhausted : int Answers.t = Answers.create 16
  let reset () = Answers.reset answers; Answers.reset exhausted
  let generation = ref 0
  let () = Whnf_memo.on_scope_end reset
  let share d v limited under ctx x y run =
    match !Whnf_memo.active with
    | None -> run ()
    | Some _ when not enabled -> run ()
    | Some scope ->
      let epoch = !Whnf_memo.clears in
      if !generation <> epoch then (reset (); generation := epoch);
      let key = Obj.repr d, Obj.repr v, !Whnf_memo.staging, limited, under, ctx, x, y in
      match Answers.find_opt answers key with
      | Some result ->
          if (audit || !Whnf_memo.check) && run () <> Some (Some result) then
            failwith "binder comparison replay mismatch";
          Some (Some result)
      | None when Answers.find_opt exhausted key = Some 2 ->
          (* Decline this speculative path. Never assert inequality. *)
          None
      | None ->
          let result = run () in
          (* None means the work or depth limit was reached. Some None
             is also inconclusive. Neither can stand for completed false. *)
          (match result, !Whnf_memo.active with
           | Some (Some answer), Some current
               when current == scope && epoch = !Whnf_memo.clears ->
               if Answers.length answers >= 65536 then Answers.reset answers;
               Answers.remove exhausted key;
               Answers.replace answers key answer
           | None, Some current when current == scope && epoch = !Whnf_memo.clears ->
               if Answers.length exhausted >= 65536 then Answers.reset exhausted;
               Answers.replace exhausted key (if Answers.mem exhausted key then 2 else 1)
           | _ -> ());
          result
end

(* Every client of try_conversion uses the same projection ordering.
   A scope holds at most one environment and universe comparator at a
   time. A change of either, or of staging, discards the old tables.
   Scoped roots share a work allowance for each declaration. When it runs
   out, the caller continues with the ordinary comparison rules. *)
let direct_conversion, fast_conversion =
  match Sys.getenv_opt "ROCQ4ALL_FAST_CONVERSION" with
  | None | Some "direct" -> true, true
  | Some "1" -> false, true
  | Some _ -> false, false
let fast_capacity = 16_384
let fast_remaining = ref fast_capacity

module Fast = struct
  module Heads = Hashtbl.Make (struct
    type t = Ast.Env.context * Ast.term
    let equal (g,t) (h,u) = t == u && Context_evidence.Context.equal g h
    let hash (_,t) = Syntax_sharing.hash t
  end)

  (* FastConversion.entry/head_entry: a key [((ds,us),(Γ,t,u))] or
     [((ds,us),(Γ,t,w))] with its (erased) proof. Entries are produced only
     by the Rocq [certify] callbacks and are returned unchanged. The Rocq
     caller compares the whole key, scope included, with the request before
     using an entry, so these tables decide nothing: an entry is only a
     candidate, and a table or scope bug can only cost a recomputation.
     The polymorphic types below (no Obj on results) make every non-entry
     result a result of [run]. The scope check of [tables] (physical
     identity, through Obj.repr) only selects which candidates to keep. *)
  type entry =
    (Ast.Env.global_declarations * TemplateConversion.template_universe_comparison)
    * ((Ast.Env.context * Ast.term) * Ast.term)

  type tables = {
    comparisons : entry option Table.t;
    proved : (int * entry) Pairs.t;
    core : entry Heads.t;
    delta : entry Heads.t;
  }
  let create () =
    { comparisons = Table.create 32; proved = Pairs.create 32; core = Heads.create 16; delta = Heads.create 16 }

  let current = ref None
  let () =
    if fast_conversion then Whnf_memo.on_scope_end (fun () ->
      current := None; fast_remaining := fast_capacity)

  let tables ds us =
    let d = Obj.repr ds and v = Obj.repr us and s = !Whnf_memo.staging in
    match !current with
    | Some (e,w,z,t) when d == e && v == w && Whnf_memo.same_staging s z -> t
    | _ ->
        let t = create () in
        current := Some (d,v,s,t);
        t

  (* FastConversion.native_head: the two fixed, total reduction functions.
     The output can be unchanged. Never reuse core for a delta step. *)
  let head : 'a 'ds 'us. 'ds -> 'us -> bool -> Ast.Env.context -> Ast.term ->
      ('a -> entry) -> (unit -> 'a) -> ('a, entry) Datatypes.sum =
    fun ds us unfold ctx t certify run ->
    match !Whnf_memo.active with
    | None -> Datatypes.Rocq_inl (run ())
    | Some _ when not fast_conversion -> Datatypes.Rocq_inl (run ())
    | Some _ ->
        let tables = tables ds us in
        let tab = if unfold then tables.delta else tables.core in
        let key = ctx,t in
        match Heads.find_opt tab key with
        | None ->
            let fresh = run () in
            if Heads.length tab >= 2 * fast_capacity then Heads.clear tab;
            Heads.replace tab key (certify fresh);
            Datatypes.Rocq_inl fresh
        | Some old when !Whnf_memo.check ->
            let fresh = run () in
            if not (Context_evidence.Context.same_term (snd (snd old)) (snd (snd (certify fresh)))) then
              failwith "LN conversion head replay mismatch";
            Datatypes.Rocq_inl fresh
        | Some old -> Datatypes.Rocq_inr old

  type cache = {
    answers : entry option Table.t;
    positive : (int * entry) Pairs.t;
    mutable caller : (Datatypes.nat * int) option;
    mutable required : int;
    mutable remaining : int;
    mutable failures_left : int;
  }
  let direct_capacity = 65_536
  let failure_limit = 128
  let start tables remaining =
    { answers = tables.comparisons; positive = tables.proved;
      caller = None; required = 0; remaining; failures_left = failure_limit }

  (* Exact fuel, ordered pair and context. A completed false only
     replays a declined probe. Exceptions and cutoffs publish no answer. *)
  let exact c fuel ctx t u certify run =
    let key = fuel,ctx,t,u in
    let compute () =
      if c.remaining <= 0 then raise Folded_limit;
      c.remaining <- c.remaining - 1;
      let fresh = run () in
      let e = certify fresh in
      c.failures_left <- c.failures_left + (if Stdlib.Option.is_some e then 1 else -1);
      if c.failures_left <= 0 then raise Folded_limit;
      fresh, e
    in
    match Table.find_opt c.answers key with
    | None ->
        let fresh, e = compute () in
        Table.replace c.answers key e;
        Datatypes.Rocq_inl fresh
    | Some old when !Whnf_memo.check ->
        let fresh, e = compute () in
        if Stdlib.Option.is_some old <> Stdlib.Option.is_some e then
          failwith "LN conversion replay mismatch";
        Datatypes.Rocq_inl fresh
    | Some old -> Datatypes.Rocq_inr old

  (* FastConversion.native_memo. Direct comparisons only observe whether
     fuel is zero. Every recursive request gets the predecessor. Record one
     plus the largest child requirement, including failed alternatives.
     A zero-fuel visit or an exact hit without a known requirement makes
     all its ancestors exact. Only successful comparisons with enough depth
     enter the second table. Depth bookkeeping only affects which answers
     are replayed, never soundness. *)
  let remember : 'a 'ds 'us. 'ds -> 'us -> cache -> Datatypes.nat ->
      Ast.Env.context -> Ast.term -> Ast.term ->
      ('a -> entry option) -> (unit -> 'a) -> ('a, entry option) Datatypes.sum =
    fun _ _ c fuel ctx t u certify run ->
    if not direct_conversion then exact c fuel ctx t u certify run else
    let parent = c.caller and previous = c.required in
    let depth = match parent with
      | None -> depth_of 0 fuel
      | Some (Datatypes.S n, d) when n == fuel -> d - 1
      | Some _ -> invalid_arg "direct comparison did not descend by one"
    in
    let key = ctx,t,u in
    let observe need =
      c.caller <- parent;
      c.required <- match parent with
        | None -> 0
        | Some _ -> max previous (need + 1)
    in
    let compute () =
      if c.remaining <= 0 then raise Folded_limit;
      c.remaining <- c.remaining - 1;
      c.caller <- Some (fuel,depth);
      c.required <- 1;
      match run () with
      | fresh ->
          let e = certify fresh in
          let need = c.required in
          observe need;
          c.failures_left <- if Stdlib.Option.is_some e then min failure_limit (c.failures_left + 1)
                             else c.failures_left - 1;
          if c.failures_left <= 0 then raise Folded_limit;
          (match e with
           | Some proved when need <= depth -> Pairs.replace c.positive key (need, proved)
           | _ -> Table.replace c.answers (fuel,ctx,t,u) e);
          fresh, e
      | exception e ->
          c.caller <- parent;
          c.required <- previous;
          raise e
    in
    let hit need stored =
      if !Whnf_memo.check then begin
        let fresh, e = compute () in
        if Stdlib.Option.is_some e <> Stdlib.Option.is_some stored then
          failwith "direct comparison replay mismatch";
        observe need;
        Datatypes.Rocq_inl fresh
      end else begin
        observe need;
        Datatypes.Rocq_inr stored
      end
    in
    match Pairs.find_opt c.positive key with
    | Some (need, proved) when need <= depth -> hit need (Some proved)
    | _ ->
        match Table.find_opt c.answers (fuel,ctx,t,u) with
        | Some stored -> hit (depth + 1) stored
        | None -> Datatypes.Rocq_inl (fst (compute ()))

  (* FastConversion.native_attempt: returns [default] or a result of [run]. *)
  let attempt : 'a 'ds 'us. 'ds -> 'us -> 'a -> (cache -> 'a) -> 'a =
    fun ds us default run ->
    if not fast_conversion then default else
    let scoped = Stdlib.Option.is_some !Whnf_memo.active in
    (* Charge all speculative conversion roots to the same declaration.
       Exhaustion only declines the shortcut. Outside a declaration the
       standalone entry point still has its own bounded allowance. *)
    let left = if scoped then !fast_remaining
               else if direct_conversion then direct_capacity else fast_capacity in
    if left <= 0 then default else
    let tab = if scoped then tables ds us else create () in
    if direct_conversion &&
       Table.length tab.comparisons + Pairs.length tab.proved >= direct_capacity then begin
      Table.clear tab.comparisons;
      Pairs.clear tab.proved
    end;
    let c = start tab left in
    let result = try run c with Folded_limit -> default in
    if scoped then fast_remaining := c.remaining;
    result
end
