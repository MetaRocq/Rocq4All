(* Distributed under the terms of the MIT license. *)
(* Sharing of completed argument comparisons, at the
   [UntypedOpaqueConversion.argument_share] hook of the three argument
   comparers [opaque_frontend_probe], [opaque_structural_probe] and
   [opaque_argument_probe].

   This table holds CONVERSION ANSWERS (a [bool option]: [Some true] is
   "convertible", anything else is a decline). It is the one exception to
   the rule of numeral_candidate_cache.ml that no typing or conversion
   decision is cached, made on the user's ruling of 2026-11-25, with an
   independent review to follow. Without it one comparison is redone at
   every level of a nest of probes (docs/argument-comparison-sharing.md).

   Source justification (UntypedOpaqueReplay.v). A comparer is a partial
   value of its inputs alone, so it has at most one answer
   ([opaque_frontend_answer_unique] and the two others), and a value that
   returns this answer has exactly the answers of the comparer
   ([opaque_frontend_answer_replay] and the two others). Hence, for the
   Rocq function, replaying a completed answer is running the comparer
   again. These lemmas speak of the Rocq function. What makes an entry of
   this table one of its answers is trusted, and stated below.

   The key, and why it is complete. In Rocq a comparer is
     opaque_X_probe declarations universes backend context left right
   and has no other argument, no section variable and no fuel: the hook
   receives every argument of its caller, and the reference closure it is
   given captures nothing else. The key has one component for each:
   - the level (which of the three comparers calls): an integer. The
     comparers are three different functions, so they never read each
     other's answers;
   - the declarations and the universe comparison: by physical identity
     ([Whnf_memo.environment]);
   - the backend ([template_split_driver]: its two flags, its selection
     function, its conversion probe, its request body and its executor,
     which carry every proposal, guard, validity test and staged
     declaration list the comparison can consult): the record, by
     physical identity. Equal records in memory have equal fields, so
     none of these closures needs an entry of its own. A backend rebuilt
     for the same arguments is another record: its comparisons are done
     again, never shared wrongly;
   - the local context: field by field ([Whnf_memo.context]: binder name
     and relevance by value, type and body by physical identity). The
     comparers take one context; the two-context requests they send are
     built below them from these inputs;
   - the two terms: by physical identity, in order (the comparison is not
     assumed symmetric).
   Trusted, as for whnf_memo.ml: a key match implies Rocq equality of
   these seven inputs. The term hashes only select a bucket.

   Staging. A staged request body ([TemplateStaged.staged_split_step])
   answers the signatures of pending inductives itself. It reaches a
   comparer only as the [template_split_body] field of its backend
   ([staged_split_backend]), so the backend component already separates
   one staging from another and from the reference body. In addition the
   key holds the staging tag of [Whnf_memo.with_graph] in force when the
   comparison starts (it is part of [Whnf_memo.environment]). Under the
   invariant (b) of whnf_memo.ml no run is forced inside the extent of
   that tag, so it is always absent here; were the invariant broken, the
   entries of two extents would stay apart instead of being mixed.

   Guards. A comparer is not a request tree: it is a partial value, and
   its guarded runs ([RequestGuard.run] in [opaque_positive_probe]) are
   runs it starts itself, each with the guard
   [opaque_request_allowed declarations], a function of the declarations
   alone. A guard in force around the caller acts on the caller's
   requests and is not an input of the comparer: it cannot forbid a
   request made inside the comparison. So there is no guard state to put
   in the key, and an answer computed while the caller is guarded is the
   answer computed while it is not (argument_memo_tests.ml runs the
   extracted guard on both sides).

   Which answers are stored: every completed one, [Some true], [Some
   false] and [None]. For the Rocq function this is covered by the
   uniqueness lemmas. The extracted comparer is not exactly the Rocq
   function, and the difference is the one whnf_memo.ml documents under
   "Guarded probes": a weak-head answer replayed below a guarded run
   hides the requests of its tree from the guard, so a probe that
   declines in Rocq may succeed in the extracted checker, depending on
   what the weak-head table holds when it runs. A comparer run twice in
   one declaration may therefore answer [Some false] the first time and
   [Some true] the second, and this table then replays the first answer.
   Verdicts do not depend on which of the two is returned, for a reason
   that does not go through the uniqueness lemmas:
   - an answer [Some true] is written only when a run returned it, and a
     run that returns [Some true] is sound whatever the tables held
     ([opaque_frontend_lazy_sound], [opaque_structural_lazy_sound],
     [opaque_argument_lazy_sound], with [RequestGuard.run_replays] for
     the guarded runs). Convertibility of two terms in a context does not
     depend on when it is asked, so replaying [Some true] is sound;
   - any other answer is a decline, never a refusal: the machines that
     consume a comparer ([UntypedRecursivePolicy.step_with],
     [native_recursive_conversion]) keep their own comparison for it, and
     their correctness is proved for ANY argument oracle that is sound on
     [Some true] and defined ([untyped_complete_with],
     [untyped_types_complete_with], [recursive_request_sound_with],
     [recursive_defined_with]). Replaying a decline where a second run
     would have succeeded sends the caller to its retained comparison,
     which decides.
   So this table can change which route reaches a verdict and how long it
   takes, not the verdict. An answer is stored when the forced value
   returns; a comparison that ends by an exception stores nothing.

   The same remark covers the other tables consulted below a comparer
   (oracle_memo.ml, whose evaluator answers as at another fuel): they can
   move an answer between a decline and [Some true], both of which are
   covered above.

   Execution. The hook wraps the [value] field of the partial value the
   reference builds; nothing is computed or looked up until that field is
   forced, and it is forced by the extracted code only: the guard
   continuation of [UntypedRecursivePolicy.step_with] (through
   [TemplateLazyHead.run] and [arguments_only]), the structural walk of
   [TemplateStructuralArguments.compare], and
   [native_recursive_conversion]. There is no continuation to resume and
   no interpreter between the lookup and the store: an entry is the value
   that the reference returned in this very call. A value never forced
   stores nothing.

   Scope. The table belongs to the declaration scope of
   [Whnf_memo.with_scope]: it is dropped when that scope ends, also by an
   exception, it is empty in the next one, and nothing is shared outside
   a scope. It is bounded: reaching [capacity] entries clears it.

   Check mode. With ROCQ4ALL_WHNF_MEMO_CHECK set ([Whnf_memo.check]), a
   hit is not replayed: the reference runs again and its answer is
   compared with the stored one. A difference is reported on stderr and
   ends the process with exit code 4. In check mode the weak-head table
   does not replay either, so guarded runs see every request and the
   state dependence described above is absent: check mode validates the
   key (two runs with one key give one answer), not that dependence.

   With ROCQ4ALL_ARGUMENT_MEMO_STATS set (same convention), the counters
   are printed on stderr when the process ends; run_tests.sh uses them to
   check that its inputs do reach this table. *)

let default_capacity = 1_048_576
let capacity = ref default_capacity
let requests = ref 0 and hits = ref 0 and stores = ref 0 and clears = ref 0
let checked = ref 0
let stats () = !requests, !hits, !stores, !clears

let mismatch = ref (fun () ->
  prerr_endline "ARGUMENT MEMO MISMATCH: a shared argument comparison differs from its recomputation";
  exit 4)

let () =
  match Sys.getenv_opt "ROCQ4ALL_ARGUMENT_MEMO_STATS" with
  | None | Some "" | Some "0" -> ()
  | Some _ -> at_exit (fun () -> Printf.eprintf
      "ARGUMENT MEMO requests=%d hits=%d checked=%d stores=%d clears=%d\n"
      !requests !hits !checked !stores !clears)

module Key = struct
  (* level, environment, backend, context, left, right *)
  type t = int * int * Obj.t * int * Ast.term * Ast.term
  let equal (l, e, b, c, t, u) (l', e', b', c', t', u') =
    t == t' && u == u' && c = c' && b == b' && e = e' && l = l'
  let hash (l, e, _, c, t, u) =
    Syntax_sharing.hash t lxor (Syntax_sharing.hash u * 31) lxor (c * 7919)
    lxor (e * 104729) lxor (l * 1299709)
end
module Answers = Hashtbl.Make (Key)

(* The table of one declaration scope, named by the scope record. *)
type table = { owner : Whnf_memo.scope; answers : bool option Answers.t }
let current : table option ref = ref None
let () = Whnf_memo.scope_end := (fun () -> current := None)

let table scope = match !current with
  | Some known when known.owner == scope -> known
  | _ ->
      let fresh = { owner = scope; answers = Answers.create 1024 } in
      current := Some fresh; fresh

let remember known key answer =
  if Answers.length known.answers >= !capacity then begin
    Answers.reset known.answers; incr clears
  end;
  Answers.replace known.answers key answer; incr stores

let share (level : int) declarations universes backend (gamma : Ast.Env.context)
    (left : Ast.term) (right : Ast.term)
    (reference : unit -> bool option Partial.partial) : bool option Partial.partial =
  let comparison = reference () in
  { comparison with Partial.value = (fun ready ->
      match !Whnf_memo.active with
      | None -> comparison.Partial.value ready
      | Some scope ->
          incr requests;
          let known = table scope in
          let key = (level,
                     Whnf_memo.environment scope (Obj.repr declarations) (Obj.repr universes),
                     Obj.repr backend, Whnf_memo.context scope gamma, left, right) in
          match Answers.find_opt known.answers key with
          | Some answer when !Whnf_memo.check ->
              incr hits; incr checked;
              let fresh = comparison.Partial.value ready in
              if fresh <> answer then !mismatch ();
              fresh
          | Some answer -> incr hits; answer
          | None ->
              let answer = comparison.Partial.value ready in
              (* The scope may have ended, or another one begun, inside the
                 comparison. *)
              (match !Whnf_memo.active, !current with
               | Some now, Some held when now == scope && held == known ->
                   remember known key answer
               | _ -> ());
              answer) }
