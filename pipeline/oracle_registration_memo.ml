(* Distributed under the terms of the MIT license. *)

(* One cache per Driver.template_first_check, whose global universes,
   retroknowledge and checker configuration are fixed. The observer sees
   the actual checked list before and after each step. Only a successful
   cons onto that list can carry evidence to the next step.

   Trusted extraction boundary: the two registration producers use the
   current declaration's validated comparison and validity tests. For a
   constant, sealing preserves cst_universes. Publish only after acceptance
   with no local universe parameters or constraints. The two lemmas
   [oracle_ops_registered_prefix] and [oracle_ops_registered_empty_prefix]
   transport the positive evidence to every later well-formed prefix
   and local universe declaration. Both comparison flags must be set, excluding the Nat-only producer.
   A disabled arithmetic operation can be retained only while its head
   is absent. The accepted cons that introduces it drops the entry,
   even when registration ran during that very declaration. Only
   positive flags supply evidence to oracle_ops. Literal, context
   and operand checks remain at the original call sites. *)

open Ast.Env
open TemplateNatOracleRegistry

type entry = Kernames.inductive * Kernames.inductive * oracle_flags * Kernames.kername list
type slots = { mutable shortcut : entry option; mutable proposal : entry option }
let empty () = { shortcut = None; proposal = None }

type cache = { mutable expected : global_declarations; mutable saved : slots }
let create () = { expected = []; saved = empty () }

type step = { prefix : global_declarations; saved : slots; pending : slots }
let active : step option ref = ref None

let enabled = Sys.getenv_opt "ROCQ4ALL_ORACLE_PREFIX_MEMO" <> Some "0"
let audit = Sys.getenv_opt "ROCQ4ALL_ORACLE_PREFIX_CHECK" = Some "1"
let hits = ref 0 and checked = ref 0 and published = ref 0
let () =
  match Sys.getenv_opt "ROCQ4ALL_ORACLE_MEMO_STATS" with
  | None | Some "" | Some "0" -> ()
  | Some _ -> at_exit (fun () ->
      Printf.eprintf "ORACLE PREFIX published=%d hits=%d checked=%d registration_seconds=%.6f\n"
        !published !hits !checked !Oracle_memo.registration_seconds)

let publish saved pending =
  Option.iter (fun entry -> incr published; saved.shortcut <- Some entry) pending.shortcut;
  Option.iter (fun entry -> incr published; saved.proposal <- Some entry) pending.proposal

let empty_universes = function
  | Universes.Monomorphic_ctx -> true
  | Universes.Polymorphic_ctx ([], cs) -> cs = Universes.UnivConstraintSet.empty
  | Universes.Polymorphic_ctx _ -> false

let invalidate name saved =
  let keep = function
    | Some (_, _, _, absent)
        when not (OraclePrefix.keep_heads name absent) -> None
    | entry -> entry in
  saved.shortcut <- keep saved.shortcut;
  saved.proposal <- keep saved.proposal

let observe cache completed name prefix run =
  if not enabled then run else
  { run with Partial.value = (fun proof ->
      let outer = !active in
      let saved = if prefix == cache.expected then cache.saved else empty () in
      (* Invalidate even on an exception or a rejected step. *)
      cache.saved <- empty ();
      let pending = empty () in
      active := Some { prefix; saved; pending };
      let answer = Fun.protect ~finally:(fun () -> active := outer)
          (fun () -> run.Partial.value proof) in
      (match completed answer with
       | Some (((kn, decl) :: tail) as next) when tail == prefix && kn == name ->
           (match decl with
            | ConstantDecl c when empty_universes c.cst_universes ->
                publish saved pending
            | _ -> ());
           invalidate kn saved;
           cache.expected <- next;
           cache.saved <- saved
       | _ -> ());
      answer) }

(* The fast checker reuses positive registrations while the prefix
   grows. Track absent heads explicitly so a failed validation of an
   existing declaration never becomes a cached negative answer. *)
let reusable = OraclePrefix.reusable_heads

let registration shortcut validators declarations universes ind boolean p =
  let exact = Oracle_memo.registration shortcut validators declarations universes ind boolean p in
  { p with Partial.value = (fun ready ->
      match !active, !Whnf_memo.staging with
      | Some step, None when declarations == step.prefix ->
          (match (if shortcut then step.saved.shortcut else step.saved.proposal) with
           | Some (nat, bool, flags, _) when ind = nat && boolean = bool ->
               incr hits;
               if audit || (!Whnf_memo.check && !checked < Oracle_memo.registration_checks) then begin
                 incr checked;
                 if p.Partial.value ready <> flags then
                   Oracle_memo.mismatch "prefix registration differs from fresh flags"
               end;
               flags
           | _ ->
               let flags = exact.Partial.value ready in
               (match reusable declarations ind flags with
                | None -> ()
                | Some missing ->
                 let entry = Some (ind, boolean, flags, missing) in
                 if shortcut then step.pending.shortcut <- entry
                 else step.pending.proposal <- entry);
               flags)
      | _ -> exact.Partial.value ready) }
