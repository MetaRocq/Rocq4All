(* Distributed under the terms of the MIT license. *)

(* Ordinary head reduction only. Singleton guards and their continuations
   still run under the caller's full context. LNHeadReplay.replay proves
   that matching the local observations of each step, including the last
   failed contraction, preserves the result. The trusted part here is
   collecting a complete trace and matching the remaining inputs exactly.
   K.lookup uses names relative to the outside of the context. Repeating
   a lookup in the destination therefore handles changes of length too. *)
module K = TemplateLNKernelReadback.TemplateLNKernelReadback

module Keys = Hashtbl.Make (struct
  type t = int * (Kernames.kername -> bool) * Ast.term
  let equal (e,u,x) (f,w,y) = e = f && u == w && x == y
  let hash (e,_,v) = e lxor Syntax_sharing.hash v
end)

type observation = Datatypes.nat * Ast.term option
type trace = {
  mutable reads : observation list;
  mutable remaining : int;
  mutable needs_size : bool;
}
type entry = {
  bindings : observation list;
  length : int option;
  answer : Ast.term;
}

let mode = Sys.getenv_opt "ROCQ4ALL_LN_HEAD_MEMO"
let stats = Sys.getenv_opt "ROCQ4ALL_LN_HEAD_MEMO_STATS" = Some "1"
let requests = ref 0 and hits = ref 0 and verified = ref 0 and blocked = ref 0
let () = if stats then at_exit (fun () ->
  Printf.eprintf "LN HEAD MEMO requests=%d hits=%d verified=%d blocked=%d\n"
    !requests !hits !verified !blocked)

let entries : entry Keys.t = Keys.create 1024
let () = Whnf_memo.on_scope_end (fun () -> Keys.clear entries)
let recording : trace option ref = ref None

(* Exactly the information consumed by contract_local. An absent binding,
   an irrelevant binding and an assumption all decline local unfolding. *)
let body = function
  | Some d when d.TemplateBasicAst.decl_name.BasicAst.binder_relevance = BasicAst.Relevant ->
      d.TemplateBasicAst.decl_body
  | _ -> None

let lookup locals name =
  let result = K.lookup locals name in
  (match !recording with
   | Some trace when trace.remaining >= 0 ->
       trace.remaining <- trace.remaining - 1;
       if trace.remaining >= 0 then trace.reads <- (name, body result) :: trace.reads
   | _ -> ());
  result

let size n =
  (match !recording with Some trace -> trace.needs_size <- true | None -> ());
  n

let matches locals entry =
  (match entry.length with None -> true | Some n -> Stdlib.List.length locals = n) &&
  Stdlib.List.for_all (fun (name, old) ->
    match old, body (K.lookup locals name) with
    | None, None -> true
    | Some a, Some b -> a == b
    | _ -> false) entry.bindings

let compute scope key locals run =
  let trace = { reads = []; remaining = 64; needs_size = false } in
  recording := Some trace;
  let answer = Fun.protect run ~finally:(fun () -> recording := None) in
  (match !Whnf_memo.active with
   | Some owner when owner == scope && trace.remaining >= 0 ->
       let length = if trace.needs_size then Some (Stdlib.List.length locals) else None in
       if Keys.length entries >= 65_536 then Keys.clear entries;
       Keys.replace entries key { bindings = trace.reads; length; answer }
   | _ -> ());
  answer

let share declarations universes unfolds locals relevance subject reference =
  if mode = Some "0" || relevance <> BasicAst.Relevant then reference else
  { reference with Partial.value = (fun proof ->
    let run () = reference.Partial.value proof in
    match !recording, !Whnf_memo.active with
    | Some parent, _ ->
        (* A nested call could read another context. Never publish a partial
           account of the outer computation. *)
        parent.remaining <- -1;
        run ()
    | None, None -> run ()
    | None, Some scope ->
        if stats then incr requests;
        let key = Whnf_memo.environment scope (Obj.repr declarations)
          (Obj.repr universes), unfolds, subject in
        match Keys.find_opt entries key with
        | Some entry when matches locals entry ->
            if stats then incr hits;
            if mode = Some "check" || !Whnf_memo.check then begin
              let fresh = run () in
              if not (Whnf_memo.same_answer (Some entry.answer) (Some fresh)) then
                failwith "LN head memo: replay mismatch";
              if stats then incr verified;
              fresh
            end else entry.answer
        | old ->
            if stats && Stdlib.Option.is_some old then incr blocked;
            compute scope key locals run) }
