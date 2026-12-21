(* Distributed under the terms of the MIT license. *)

(* The Rocq hooks call the reference thunk. An exact hit replays a completed result
   for the same request. Keys retain all inputs, including the complete local
   context, and use physical equality for terms and executable policies.
   Whnf_memo assigns exact identities to contexts and includes the active
   staged environment in the global identity. The two arithmetic runners
   share a table: their closing hint is valid and does not change the result
   (run_short_sorted_cumul_hinted_exact). LNReplayPolicy proves the extracted
   key, table and replay rules.
   LNReplayInstances relates completed answers to these reference operations.
   Physical identities and the pre-existing scoped context identifiers are
   interpreted by the native runtime. *)

let enabled = Sys.getenv_opt "ROCQ4ALL_LN_DECL_MEMO" <> Some "0"
let stats = match Sys.getenv_opt "ROCQ4ALL_LN_DECL_MEMO_STATS" with
  | None | Some "" | Some "0" -> false
  | Some _ -> true

module Key = struct
  type t = (Whnf_memo.scope, int, Obj.t, Datatypes.nat, Ast.term) Ln_replay_policy.request
  let equal : t -> t -> bool = Ln_replay_policy.matches ( == ) ( = ) ( == ) ( = ) ( == )

  let hash (key : t) =
    let other_hash = match key.other with
      | None -> 0
      | Some term -> Syntax_sharing.hash term
    in
    Syntax_sharing.hash key.subject lxor (other_hash * 31) lxor
    (key.context * 7919) lxor (key.environment * 104729)
end

module Make (Result : sig
  type t
  val name : string
  val capacity : int
  val keep : t -> bool
  val equal : t -> t -> bool
end) = struct
  module Answers = Hashtbl.Make (Key)
  let capacity = Result.capacity
  let answers : Result.t Answers.t = Answers.create 256
  let requests = ref 0 and hits = ref 0 and stores = ref 0 and verified = ref 0
  let () =
    Whnf_memo.on_scope_end (fun () ->
      if Answers.length answers <> 0 then Answers.reset answers);
    if stats then at_exit (fun () ->
      Printf.eprintf "LN DECL MEMO %s requests=%d hits=%d stores=%d verified=%d\n"
        Result.name !requests !hits !stores !verified)

  let share ?opening declarations universes locals options subject other reference =
    { Partial.defined = Util.hTrue;
      value = fun proof ->
        let run () = (reference ()).Partial.value proof in
        match !Whnf_memo.active with
        | None -> run ()
        | Some scope ->
            if stats then incr requests;
            let key = {
              Ln_replay_policy.owner = scope;
              environment = Whnf_memo.environment scope
                (Obj.repr declarations) (Obj.repr universes);
              context = Whnf_memo.context scope locals;
              options; subject; other;
              opening = (match opening with
                | None -> None
                | Some (size, depth, closed) ->
                    Some ((size, depth), Stdlib.Option.map (Whnf_memo.context scope) closed))
            } in
            let owner_matches () = match !Whnf_memo.active with
              | Some current -> current == scope | None -> false in
            let store = Ln_replay_policy.retain owner_matches
              (fun () -> Ln_replay_policy.at_capacity capacity (Answers.length answers)) Result.keep
              (fun () -> Answers.clear answers)
              (fun actual () -> Answers.replace answers key actual; if stats then incr stores) in
            let check known actual () =
              if not (Result.equal known actual) then begin
                Printf.eprintf "LN DECL MEMO MISMATCH: %s\n" Result.name;
                exit 4
              end;
              if stats then incr verified in
            Ln_replay_policy.replay (Answers.find_opt answers key) !Whnf_memo.check
              run store (fun () -> if stats then incr hits) check (fun answer () -> answer) () }
end

module Exposure = Make (struct
  type t = Ast.term
  let capacity = 65_536
  let name = "exposure"
  let keep _ = true
  let equal a b = Whnf_memo.same_answer (Some a) (Some b)
end)

module Cumul = Make (struct
  type t = bool option
  let capacity = 65_536
  let name = "cumulativity"
  let keep answer = answer = Some true
  let equal = ( = )
end)

module Inference = Make (struct
  type t = Ast.term option
  let capacity = 65_536
  let name = "inference"
  let keep = function Some _ -> true | None -> false
  let equal = Whnf_memo.same_answer
end)

let exposure declarations universes unfolds locals relevance subject reference =
  if enabled && (Whnf_memo.reducible subject ||
    match subject with Ast.Rocq_tVar _ -> true | _ -> false)
  then Exposure.share declarations universes locals
    [Obj.repr unfolds; Obj.repr relevance] subject None reference
  else reference ()

let cumulative guard fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs reference =
  if enabled && lhs != rhs then
    Cumul.share declarations universes locals
      [Obj.repr guard; Obj.repr fuel; Obj.repr unfolds; Obj.repr valid_sort; Obj.repr valid_instance]
      lhs (Some rhs) reference
  else reference ()

let exact_inference declarations universes policy valid_sort valid_instance guard
    (size : Datatypes.nat) (depth : Datatypes.nat) raw carried locals
    (closed : Ast.Env.context option) reference =
  if enabled && (match raw with
    | Ast.Rocq_tRel _ | Ast.Rocq_tSort _ | Ast.Rocq_tNat _ -> false
    | _ -> true)
  then
    Inference.share ~opening:(size, depth, closed) declarations universes locals
      [Obj.repr policy; Obj.repr valid_sort; Obj.repr valid_instance; Obj.repr guard]
      raw carried reference
  else reference ()

(* Opening each remaining binder body merely to look for a prefix hit
   traverses a long telescope repeatedly. Leave unopened binders to exact
   inference, which opens domains as needed and batches pending binders.
   Reuse a carried opening when the caller already has one. *)
let probe_prefix raw carried =
  match raw, carried with
  | Ast.Rocq_tApp _, _ -> true
  | (Ast.Rocq_tLambda _ | Ast.Rocq_tProd _ | Ast.Rocq_tLetIn _), Some _ -> true
  | _ -> false

(* In contrast to exact replay, this lookup reuses a positive typing
   witness. See completed_inference_evidence, cons_inference_evidence and
   prefix_inference_sound in TemplateLNKernelTyping. Starting at size zero
   and checking scope lets us identify the opened subject. Walk only actual
   context tails, so no support summary is needed for soundness. A summary
   merely stops the search early. On a miss, infer in the ORIGINAL context.
   The absence of opening information distinguishes these keys from exact
   inference. As for exact replay, the runtime implements the table and
   must respect physical identities and the scope of completed answers. *)
let inference declarations universes policy valid_sort valid_instance guard
    size depth raw carried locals closed reference =
  let retry = exact_inference declarations universes policy valid_sort
    valid_instance guard size depth raw carried locals closed reference in
  if enabled && size = Datatypes.O && not !Whnf_memo.check && probe_prefix raw carried then
    { Partial.defined = Util.hTrue;
      value = fun proof ->
        if Datatypes.length locals <> depth || not (Ast.closedn depth raw)
        then retry.Partial.value proof else
        let opened = match carried with
          | Some t -> t
          | None -> TemplateLNKernelReadback.TemplateLNKernelReadback.open_binders
              size depth raw in
        let stop = Ln_comparison_memo.covered locals opened opened in
        let options = [Obj.repr policy; Obj.repr valid_sort;
                       Obj.repr valid_instance; Obj.repr guard] in
        let share context =
          Inference.share declarations universes context options opened None in
        let exception Miss in
        let rec probe context =
          share context (fun () -> match context with
            | _ :: tail when context != stop -> probe tail
            | _ -> raise Miss) in
        let current = share locals (fun () -> match locals with
          | _ :: tail when locals != stop ->
              { Partial.defined = Util.hTrue;
                value = fun proof ->
                  try (probe tail).Partial.value proof
                  with Miss -> retry.Partial.value proof }
          | _ -> retry) in
        current.Partial.value proof }
  else retry

(* replay_string_list requires the empty list and each singleton to
   have exactly the same inferred type. All observations are local to
   this invocation. Store successful scalars only, with exact keys. *)
let string_list payload uniform run =
  match payload with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ when enabled && uniform () ->
      { Partial.defined = Util.hTrue;
        value = fun proof ->
          let reference () = (run payload).Partial.value proof in
          match (run []).Partial.value proof with
          | None -> reference ()
          | Some ty as answer ->
              let seen = Hashtbl.create 128 in
              let check c =
                if Hashtbl.mem seen c then true else
                match (run [c]).Partial.value proof with
                | Some t when TemplateSyntaxEquality.eqb_template_term ty t ->
                    Hashtbl.add seen c (); true
                | _ -> false in
              if Stdlib.List.for_all check payload then answer else reference () }
  | _ -> run payload

(* The probe has a fixed depth and budget. A negative answer is useful
   only for this exact probe, never as evidence of non-convertibility. *)
module Type_arguments = Hashtbl.Make(struct
  type t = Key.t
  let equal : t -> t -> bool =
    Ln_replay_policy.matches ( == ) ( = ) ( == ) ( = )
      TemplateSyntaxEquality.eqb_template_term
  let hash = Key.hash
end)
let probes : bool Type_arguments.t = Type_arguments.create 128
let () = Whnf_memo.on_scope_end (fun () ->
  if Type_arguments.length probes > 0 then Type_arguments.reset probes)

let type_arguments declarations universes targeted limited deep depth locals t u run =
  match !Whnf_memo.active with
  | Some scope when enabled ->
    let key : Key.t = {
      Ln_replay_policy.owner = scope;
      environment = Whnf_memo.environment scope (Obj.repr declarations) (Obj.repr universes);
      context = Whnf_memo.context scope locals;
      options = [Obj.repr targeted; Obj.repr limited; Obj.repr deep];
      opening = Some ((depth, Datatypes.O), None);
      subject = t; other = Some u } in
    let store answer () = match !Whnf_memo.active with
      | Some current when current == scope ->
          if Type_arguments.length probes >= 16384 then Type_arguments.clear probes;
          Type_arguments.replace probes key answer
      | _ -> () in
    let check known actual () =
      if known <> actual then failwith "type argument replay mismatch" in
    Ln_replay_policy.replay (Type_arguments.find_opt probes key)
      !Whnf_memo.check run store (fun () -> ()) check (fun result () -> result) ()
  | _ -> run ()


(* Try a strictly shorter prefix only if closing and reopening preserves
   the subject. The target is a real suffix of both contexts. A negative
   answer is never evidence for the original request. *)
let prefix_inference infer declarations universes policy valid_sort valid_instance guard
    size depth raw carried locals closed reference =
  let fallback () = inference declarations universes policy valid_sort valid_instance
    guard size depth raw carried locals closed reference in
  match size,raw,carried,closed with
  | Datatypes.O, (Ast.Rocq_tApp _ | Ast.Rocq_tLambda _ | Ast.Rocq_tProd _ | Ast.Rocq_tLetIn _),
    Some opened, Some ctx when enabled && not !Whnf_memo.check ->
    { Partial.defined = Util.hTrue;
      value = fun proof ->
        let module K = TemplateLNKernelReadback.TemplateLNKernelReadback in
        let target = Ln_comparison_memo.covered locals opened opened in
        if target == locals || Datatypes.length locals <> depth || not (Ast.closedn depth raw)
        then (fallback ()).Partial.value proof else
        let options = [Obj.repr policy; Obj.repr valid_sort;
                       Obj.repr valid_instance; Obj.repr guard] in
        let compute () =
          let len = Datatypes.length target in
          let small = K.close len opened in
          let rec suffix ls cs =
            if ls == target then Some cs else
            match ls, cs with
            | _ :: ls, _ :: cs -> suffix ls cs
            | _ -> None in
          match suffix locals ctx with
          | Some inner when Ast.closedn len small &&
             TemplateSyntaxEquality.eqb_template_term opened
               (K.syntax (K.open_binders Datatypes.O len small)) ->
              infer declarations universes policy valid_sort valid_instance guard
                Datatypes.O len small (Some opened) target (Some inner)
          | _ -> Partial.p_ret None in
        let trial = Inference.share declarations universes target options opened None compute in
        match trial.Partial.value proof with
        | Some _ as ok -> ok
        | None -> (fallback ()).Partial.value proof }
  | _ -> fallback ()
