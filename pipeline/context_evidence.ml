(* Distributed under the terms of the MIT license. *)
(* Successful context-validation evidence only. The source hook requires its
   argument to equal the fixed reference computation for these exact inputs.
   The cache neither constructs evidence on a miss nor retains failures.
   Base, staged and LN shortcut validation use independent namespaces. *)
(* The ephemerons can lose a freshly rebuilt context between two
   comparisons in one declaration. Keep the most recent successful keys
   alive until the scope ends. This array is never queried for evidence. *)
let recent : Ast.Env.context array = Array.make 1024 []
let cursor = ref 0
let retain context =
  if context <> [] && Stdlib.Option.is_some !Whnf_memo.active then begin
    recent.(!cursor mod Array.length recent) <- context;
    incr cursor
  end
let () = Whnf_memo.on_scope_end (fun () ->
  Array.fill recent 0 (min !cursor (Array.length recent)) [];
  cursor := 0)

module Context = struct
  type t = Ast.Env.context
  let names a b = a.BasicAst.binder_relevance = b.BasicAst.binder_relevance &&
    match a.binder_name, b.binder_name with
    | BasicAst.Rocq_nAnon, BasicAst.Rocq_nAnon -> true
    | BasicAst.Rocq_nNamed x, BasicAst.Rocq_nNamed y -> Byte_string.eqb x y
    | _ -> false
  (* Hash equality only selects candidates. The extracted comparison
     reflects term equality by TemplateSyntaxEquality.eqb_template_term_spec. *)
  let same_term x y = x == y ||
    (Syntax_sharing.hash x = Syntax_sharing.hash y &&
     TemplateSyntaxEquality.eqb_template_term x y)
  let rec equal left right = left == right || match left, right with
    | x :: xs, y :: ys ->
        names x.TemplateBasicAst.decl_name y.TemplateBasicAst.decl_name &&
        same_term x.decl_type y.decl_type &&
        (match x.decl_body, y.decl_body with
         | None, None -> true | Some t, Some u -> same_term t u | _ -> false) && equal xs ys
    | _ -> false
  let hash context = Stdlib.List.fold_left (fun h d ->
    (h * 65599) lxor Syntax_sharing.hash d.TemplateBasicAst.decl_type lxor
      (match d.decl_body with None -> 0 | Some t -> Syntax_sharing.hash t)) 1 context
end
module Contexts = Ephemeron.K1.Make (Context)
module Environments = Ephemeron.K1.Make (struct
  type t = Obj.t
  let equal a b = a == b
  let hash x = Hashtbl.hash_param 1 1 x
end)
module Make () = struct
  type namespace = {
    universes : Obj.t; valid_sort : Obj.t; valid_instance : Obj.t;
    contexts : unit Contexts.t;
  }
  let environments : namespace list Environments.t = Environments.create 8
  let hits = ref 0 and misses = ref 0 and clears = ref 0
  let bucket declarations universes valid_sort valid_instance =
    let environment = Obj.repr declarations in
    let known = match Environments.find_opt environments environment with
      | Some ns -> ns | None -> [] in
    let universes, valid_sort, valid_instance =
      Obj.repr universes, Obj.repr valid_sort, Obj.repr valid_instance in
    match Stdlib.List.find_opt (fun ns -> ns.universes == universes &&
      ns.valid_sort == valid_sort && ns.valid_instance == valid_instance) known with
    | Some ns -> ns.contexts
    | None ->
        if Environments.length environments >= 8 then Environments.clean environments;
        if Environments.length environments >= 8 then begin
          Environments.clear environments; incr clears
        end;
        let ns = { universes; valid_sort; valid_instance; contexts=Contexts.create 32 } in
        let prior = if Stdlib.List.length known < 4 then known else [] in
        Environments.replace environments environment (ns :: prior); ns.contexts
  let share declarations universes valid_sort valid_instance context reference =
    { Partial.defined = reference.Partial.defined;
      Partial.value = (fun ready ->
        let cache = bucket declarations universes valid_sort valid_instance in
        match Contexts.find_opt cache context with
        | Some () -> incr hits; Some ()
        | None ->
            incr misses;
            let result = reference.Partial.value ready in
            (match result with
             | None -> ()
             | Some () ->
                 if Contexts.length cache >= 512 then Contexts.clean cache;
                 if Contexts.length cache >= 512 then begin Contexts.clear cache; incr clears end;
                 retain context;
                 Contexts.replace cache context ());
            result) }
  let clear () = Environments.clear environments
end
module Reference = Make ()
module Staged = Make ()
module Shortcut = Make ()
let share = Reference.share
let share_stage = Staged.share
let share_shortcut = Shortcut.share
