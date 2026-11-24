(* Distributed under the terms of the MIT license. *)
(* Replay of completed reference answers to weak-head requests, at the
   [TemplatePartial.whnf_share] hook of [TemplatePartial.step].

   Source justification (TemplateConversionWhnfReplay.v): the answer of the
   reference graph to a weak-head request is unique, and a step that returns
   an answer of the graph has the same executions as the step itself.

   Trusted here, as for the other exact reference-result tables:
   - a key match implies Rocq equality of the four inputs: the declarations
     and the universe comparison by physical identity, the local context
     field by field (binder name and relevance by value, type and body by
     physical identity), the term by physical identity;
   - the request body in force is the reference one for these inputs, or the
     staged one of [TemplateStaged.staged_split_step], which answers the
     signatures of pending inductives itself: that body announces its staged
     declarations through [with_graph], and their physical identity is part
     of the key, so answers never cross from one staging to another or to the
     reference body. Bodies with certified proposals have the reference graph
     by [CertifiedShortcut.shortcut_run_reference], under the soundness and
     totality of their proposals;
   - an answer is stored only when the reference tree of the same request has
     run to its return in the enclosing interpreter, so every stored answer
     is one the reference graph gives for its key.
   The term hash only selects a bucket. No answer is assumed for an open
   request, nothing is replayed outside a declaration scope, and the table
   dies with its scope. *)

let default_capacity = 1_048_576
let capacity = ref default_capacity
let requests = ref 0 and hits = ref 0 and stores = ref 0 and clears = ref 0
let stats () = !requests, !hits, !stores, !clears

module Declaration = struct
  type t = int * Ast.term TemplateBasicAst.context_decl
  let names a b = a.BasicAst.binder_relevance = b.BasicAst.binder_relevance &&
    match a.BasicAst.binder_name, b.BasicAst.binder_name with
    | BasicAst.Rocq_nAnon, BasicAst.Rocq_nAnon -> true
    | BasicAst.Rocq_nNamed x, BasicAst.Rocq_nNamed y -> Byte_string.eqb x y
    | _ -> false
  let equal (i, x) (j, y) = i = j && (x == y ||
    (x.TemplateBasicAst.decl_type == y.TemplateBasicAst.decl_type &&
     (match x.TemplateBasicAst.decl_body, y.TemplateBasicAst.decl_body with
      | None, None -> true | Some t, Some u -> t == u | _ -> false) &&
     names x.TemplateBasicAst.decl_name y.TemplateBasicAst.decl_name))
  let hash (i, x) =
    (i * 1000003) lxor (Syntax_sharing.hash x.TemplateBasicAst.decl_type * 31) lxor
    (match x.TemplateBasicAst.decl_body with None -> 17 | Some t -> Syntax_sharing.hash t)
end
module Declarations = Hashtbl.Make (Declaration)

module Request = struct
  type t = int * int * Ast.term
  let equal (e, c, t) (e', c', t') = t == t' && c = c' && e = e'
  let hash (e, c, t) = Syntax_sharing.hash t lxor (c * 7919) lxor (e * 104729)
end
module Requests = Hashtbl.Make (Request)

type scope = {
  mutable environments : (Obj.t * Obj.t * Obj.t option * int) list;
  contexts : int Declarations.t;
  mutable next_context : int;
  front : (Ast.Env.context * int) array;
  mutable front_position : int;
  answers : Ast.term option Requests.t;
}

let active : scope option ref = ref None
let front_size = 64
let new_scope () = {
  environments = []; contexts = Declarations.create 1024; next_context = 0;
  front = Array.make front_size ([], 0); front_position = 0;
  answers = Requests.create 4096 }

(* One table per checked declaration. A nested scope is the enclosing one. *)
let with_scope run = match !active with
  | Some _ -> run ()
  | None ->
      active := Some (new_scope ());
      Fun.protect ~finally:(fun () -> active := None) run

(* The staged declarations of the request body in force, if it is a staged
   one. The step of a request is computed synchronously inside [with_graph],
   and [share] reads the staging while it builds its key. *)
let staging : Obj.t option ref = ref None
let with_graph staged run =
  let outer = !staging in
  staging := Some (Obj.repr staged);
  Fun.protect ~finally:(fun () -> staging := outer) run

let same_staging a b = match a, b with
  | None, None -> true | Some x, Some y -> x == y | _ -> false

let environment scope declarations universes =
  let staged = !staging in
  let rec find = function
    | (d, u, s, id) :: _ when d == declarations && u == universes && same_staging s staged -> id
    | _ :: rest -> find rest
    | [] ->
        let id = Stdlib.List.length scope.environments in
        scope.environments <- (declarations, universes, staged, id) :: scope.environments; id in
  find scope.environments

(* The identifier of a context determines every field of every declaration:
   equal identifiers come from equal tails and [Declaration.equal] heads. *)
let rec context scope (gamma : Ast.Env.context) = match gamma with
  | [] -> 0
  | head :: tail ->
      let found = ref (-1) and i = ref 0 in
      while !found < 0 && !i < front_size do
        let (known, id) = Array.unsafe_get scope.front !i in
        if known == gamma then found := id; incr i
      done;
      if !found >= 0 then !found else begin
        let key = (context scope tail, head) in
        let id = match Declarations.find_opt scope.contexts key with
          | Some id -> id
          | None ->
              scope.next_context <- scope.next_context + 1;
              Declarations.add scope.contexts key scope.next_context;
              scope.next_context in
        scope.front.(scope.front_position) <- (gamma, id);
        scope.front_position <- (scope.front_position + 1) mod front_size;
        id
      end

(* Requests whose reference step returns at once are not worth an entry. *)
let reducible = function
  | Ast.Rocq_tRel _ | Ast.Rocq_tCast _ | Ast.Rocq_tLetIn _ | Ast.Rocq_tApp _
  | Ast.Rocq_tConst _ | Ast.Rocq_tCase _ | Ast.Rocq_tProj _ -> true
  | _ -> false

let remember scope key answer =
  if Requests.length scope.answers >= !capacity then begin
    Requests.reset scope.answers; incr clears
  end;
  Requests.replace scope.answers key answer; incr stores

let share declarations universes (gamma : Ast.Env.context) (term : Ast.term)
    (reference : unit -> ('a, 'b, Ast.term option) PFix.orec) :
    ('a, 'b, Ast.term option) PFix.orec =
  match !active with
  | None -> reference ()
  | Some scope ->
      if not (reducible term) then reference () else begin
        incr requests;
        let key = (environment scope (Obj.repr declarations) (Obj.repr universes),
                   context scope gamma, term) in
        match Requests.find_opt scope.answers key with
        | Some answer -> incr hits; PFix.Rocq_o_ret answer
        | None ->
            PFix.orec_bind (reference ()) (fun answer ->
              (* The scope may have ended, or another one begun, before the
                 enclosing interpreter resumes this continuation. *)
              (match !active with
               | Some current when current == scope -> remember scope key answer
               | _ -> ());
              PFix.Rocq_o_ret answer)
      end
