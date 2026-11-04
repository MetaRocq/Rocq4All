(* Distributed under the terms of the MIT license. *)
(** Termination of recursive field inspection, separated from finite metadata
    traversal and normalization of original constructor sources. The descent
    relation uses syntax and raw abstraction witnesses, not worker graphs.
    Argument edges retain the worker's absence and active-head guards, so
    returning immediately does not create a normalization obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateIndCheck TemplateDirectPositivity TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityRawSoundness TemplateNestedPositivityAbstraction TemplateNestedPositivityProperties TemplateNestedPositivityFresh PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.

Definition nested_inspection_request q : Prop :=
 match q with nt_argument _ _ _ _ _ | nt_constructor _ _ _ _ _ _ _ _ => True | _=>False end.

Inductive nested_inspection_descent declarations kn :
 nested_template_request -> nested_template_request -> Prop :=
| nid_argument_product heads bound rec depth na A B :
 nested_template_absent kn depth (Ast.tProd na A B)=false ->
 nested_template_absent kn depth A=true ->
 nested_inspection_descent declarations kn (nt_argument heads bound (nested_template_recursive declarations A :: rec) (S depth) B)
   (nt_argument heads bound rec depth (Ast.tProd na A B))
| nid_argument_let heads bound rec depth na b A B :
 nested_template_absent kn depth (Ast.tLetIn na b A B)=false ->
 nested_inspection_descent declarations kn (nt_argument heads bound rec depth (Ast.subst0 [b] B))
   (nt_argument heads bound rec depth (Ast.tLetIn na b A B))
| nid_argument_reduction heads bound rec depth t next :
 nested_inspection_reduct declarations kn heads t=Some next ->
 nested_template_absent kn depth t=false ->
 nested_inspection_descent declarations kn (nt_argument heads bound rec depth next) (nt_argument heads bound rec depth t)
| nid_constructor_domain heads bound rec depth head u reduce na A B :
 nested_inspection_descent declarations kn (nt_argument heads bound rec depth A)
   (nt_constructor heads bound rec depth head u reduce (Ast.tProd na A B))
| nid_constructor_body heads bound rec depth head u reduce na A B :
 nested_inspection_descent declarations kn (nt_constructor heads bound (nested_template_recursive declarations A :: rec) (S depth) head u reduce B)
   (nt_constructor heads bound rec depth head u reduce (Ast.tProd na A B))
| nid_constructor_let heads bound rec depth head u reduce na b A B :
 nested_inspection_descent declarations kn
   (nt_constructor heads bound rec depth head u reduce (Ast.subst0 [b] B))
   (nt_constructor heads bound rec depth head u reduce (Ast.tLetIn na b A B))
| nid_constructor_reduction heads bound rec depth head u t next :
 nested_inspection_reduct declarations kn heads t=Some next ->
 nested_inspection_descent declarations kn (nt_constructor heads bound rec depth head u true next)
   (nt_constructor heads bound rec depth head u true t)
| nid_nested heads bound rec depth t ind u args md body marker nrec source abstracted :
 nested_template_absent kn depth t=false ->
 AstUtils.decompose_app t=(Ast.tInd ind u,args) ->
 existsb(fun h=>eqb h (ind,u)) heads=false ->
 template_inductive declarations ind=Some(md,body) ->
 nested_raw_open_valid kn depth ind u args md body ->
 nested_bound_admits bound (nested_boundary declarations ind u args) ->
 nested_template_capture_free rec 0 (Ast.mkApps (Ast.tInd ind u) args) ->
 nested_template_freshb declarations kn marker heads args
   (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 In nrec (seq (nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))
   (S (nested_template_uniform_bound md)-nested_template_prefix kn (firstn md.(Ast.Env.ind_npars) args))) ->
 In source (map(nested_template_source ind md) body.(Ast.Env.ind_ctors)) ->
 nested_raw_abstraction declarations ind (mkInd marker 0) (nested_template_instance md) nrec
   (firstn nrec (map Ast.tRel (List.rev(seq 0 md.(Ast.Env.ind_npars))))) source abstracted ->
 nested_inspection_descent declarations kn
   (nt_constructor ((mkInd marker 0,u)::heads) (Some (nested_boundary declarations ind u args)) rec depth (mkInd marker 0) u true
     (Ast.subst0 (List.rev(firstn md.(Ast.Env.ind_npars) args)) (subst_instance u abstracted)))
   (nt_argument heads bound rec depth t).

