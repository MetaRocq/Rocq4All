(* Distributed under the terms of the MIT license. *)
open Datatypes
open Ast
let checks=ref 0
let check name condition=incr checks;if not condition then failwith name
let rec nat n=if n=0 then O else S(nat(n-1))
let eq=TemplateSyntaxEquality.eqb_template_term
let na={BasicAst.binder_name=BasicAst.Rocq_nAnon;binder_relevance=BasicAst.Relevant}
let sort=Ast.cached_Rocq_tSort Universes.Sort.type1
let rel n=Ast.cached_Rocq_tRel(nat n)
let ()=
 let enabled = Sys.getenv_opt "ROCQ4ALL_NATIVE_INDICES" <> Some "0" in
 Stdlib.List.iter (fun i ->
   let xs = Stdlib.List.init i Fun.id in
   let size = Datatypes.length xs in
   check "shared length preserves unary value" (size = nat i);
   if enabled && i <= 1024 then
     check "shared length across element types" (size == Datatypes.length (Stdlib.List.map string_of_int xs));
   match rel i with
   | Rocq_tRel (_, _, j) as term ->
       check "relative index preserved" (j = nat i);
       if enabled && i < 1024 then check "relative node reused" (term == rel i)
   | _ -> check "expected relative index" false)
   [0; 1; 2; 511; 1022; 1023; 1024; 1025; 2048];
 check "saturated bound is outside direct slots" (not (Ln_replay_policy.small_index 1024 max_int));
 let deep = rel 1024 and next = rel 1025 in
 check "deep binder indices use distinct buckets" (cached_hash deep <> cached_hash next);
 check "deep binder hash is stable" (cached_hash deep = cached_hash (rel 1024));
 check "deep binder equality" (eq deep (rel 1024) && not (eq deep next));
 let a=rel 0 and b=rel 1 in
 let p=Ast.cached_Rocq_tProd na sort a in
 check "read inline field"(Syntax_sharing.hash p=Ast.cached_hash p);
 (* Different logical terms with deliberately colliding cache metadata must
    never share a transformation result or become syntactically equal. *)
 let a=Ast.Rocq_tProd(0,Ast.cached_summary (Ast.cached_Rocq_tProd na sort a),na,sort,a)and b=Ast.Rocq_tProd(0,Ast.cached_summary (Ast.cached_Rocq_tProd na sort b),na,sort,b)in
 check "hash collision is not equality"(not(eq a b));
 Syntax_sharing.with_scope(fun()->Syntax_sharing.with_state(fun state->
  for i=0 to 1000 do
   let n=nat(i mod 5)and k=nat(i mod 3)in
   let x=Syntax_sharing.lift state n k a(fun()->Ast.lift n k a)in
   let y=Syntax_sharing.lift state n k b(fun()->Ast.lift n k b)in
   check "exact first lift key"(eq x(Ast.lift n k a));
   check "exact second lift key"(eq y(Ast.lift n k b));
   let args=[rel(i mod 3)]in
   let x=Syntax_sharing.subst state args k a(fun()->Ast.subst args k a)in
   let y=Syntax_sharing.subst state args k b(fun()->Ast.subst args k b)in
   check "exact first substitution key"(eq x(Ast.subst args k a));
   check "exact second substitution key"(eq y(Ast.subst args k b))
  done));
 (* Hashes are representation metadata, not part of reference syntax. *)
 check "metadata ignored"(eq a(Ast.Rocq_tProd(max_int,Ast.cached_summary a,na,sort,rel 0)));
 let root=ref sort in
 for _=1 to 100000 do root:=Ast.cached_Rocq_tApp !root [!root;!root]done;
 let h=Ast.cached_hash !root in
 for _=1 to 100000 do check "constant-time deep DAG hash"(Ast.cached_hash !root=h)done;
 let weak=Weak.create 1 in
 (let t=Ast.cached_Rocq_tLambda na sort(rel 0)in Weak.set weak 0(Some t);ignore(Ast.cached_hash t));
 Gc.full_major();Gc.full_major();
 check "hash metadata retains no nodes"(not(Weak.check weak 0));
 let name label = Kernames.MPfile [], Byte_string.of_string label in
 let ind label = Kernames.{ inductive_mind = name label; inductive_ind = Datatypes.O } in
 let names = StringLit.{
   sn_string = ind "String"; sn_char = ind "Char"; sn_list = ind "List";
   sn_nat = name "Nat"; sn_list_univ = [];
   sn_of_list = name "String.ofList"; sn_of_nat = name "Char.ofNat";
 } in
 let payload = [Z.of_int 65; Z.of_int 0x20ac] in
 let deferred = Ast.cached_deferred_string_literal names payload in
 check "canonical string is stored without its expansion"
   (match deferred with Ast.Rocq_tStr (_, _, _, _, None) -> true | _ -> false);
 check "canonical string is closed" (Ast.closedn Datatypes.O deferred);
 check "lifting preserves the deferred node" (Ast.lift (nat 1) Datatypes.O deferred == deferred);
 check "substitution preserves the deferred node" (Ast.subst [sort] Datatypes.O deferred == deferred);
 check "unchanged universe instances preserve the deferred node"
   (Ast.subst_instance_constr [] deferred == deferred);
 let explicit = Ast.cached_Rocq_tStr names payload (rel 0) in
 check "universe substitution does not discard an explicit expansion"
   (eq (Ast.subst_instance_constr [] explicit) explicit);
 let cast_free node =
   Syntax_sharing.with_cast_nodes (fun nodes ->
     Syntax_sharing.cast_node nodes node (fun () -> false)) in
 check "canonical deferred strings need no cast traversal" (cast_free deferred);
 check "explicit expansions still require cast traversal" (not (cast_free explicit));
 let repeated = Stdlib.List.init 24 (fun i -> Z.of_int (65 + i mod 2)) in
 let replay uniform bad =
   let singles = ref 0 and full = ref 0 in
   let run xs = Partial.p_ret (match xs with
     | [] -> Some sort
     | [c] -> incr singles; if Z.equal c (Z.of_int 66) then bad else Some sort
     | _ -> incr full; None) in
   let result = Template_first.execute
     (Ln_declaration_memo.string_list repeated (fun () -> uniform) run) in
   result, !singles, !full in
 if Ln_declaration_memo.enabled then (
   check "one singleton observation per distinct scalar"
     (replay true (Some sort) = (Some sort, 2, 0));
   check "rejected singleton defers to the supplied list"
     (replay true None = (None, 2, 1));
   check "different singleton type prevents replay"
     (replay true (Some (rel 0)) = (None, 2, 1));
   check "nonuniform constructor prevents replay"
     (replay false (Some sort) = (None, 0, 1)));
 let expansion = Ast.cached_force_string_expansion names payload None in
 check "repeated expansion reuses the canonical node"
   (Ast.cached_force_string_expansion names payload None == expansion);
 check "explicit canonical expansion uses the same cache"
   (Ast.string_expansion names payload == expansion);
 check "deferred and explicit canonical strings compare equally"
   (eq deferred (Ast.cached_Rocq_tStr names payload expansion));
 check "explicit expansion can contain an open relative index"
   (not (Ast.closedn Datatypes.O (Ast.cached_Rocq_tStr names payload (rel 0))));
 Printf.printf "PASS inline term hashes (%d collision, exact-operation, DAG, GC and string checks)\n%!" !checks
