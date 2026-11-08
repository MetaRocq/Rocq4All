(* Distributed under the terms of the MIT license. *)
(** Syntactic regression fixtures for mutual source references. The runtime
    mutual tests separately check complete, well-typed source environments. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanMutualTranslate LeanMutualTranslateRun LeanMutualClosure LeanMutualNativeFix LeanMutualAnnotation LeanTranslateRun LeanMutualNamespace.
Import ListNotations.
Local Open Scope bs_scope.

Definition ms_first_name := [NStr "First"].
Definition ms_second_name := [NStr "Second"].
Definition ms_ctor_name := [NStr "Second"; NStr "mk"].
Definition ms_constructor : xctor :=
 {| xk_name := ms_ctor_name; xk_type := XConst ms_second_name []; xk_nfields := 0 |}.
Definition ms_member n cs : xind :=
 {| xi_name := n; xi_univs := []; xi_type := XSort LvZero;
    xi_nparams := 0; xi_nindices := 0; xi_recursive := true;
    xi_ctors := cs; xi_recs := [] |}.
Definition ms_first := ms_member ms_first_name [].
Definition ms_second := ms_member ms_second_name [ms_constructor].
Definition ms_members := [ms_first;ms_second].
Definition ms_symbols := symbol_table [XDInd ms_first;XDInd ms_second].

Example mutual_source_second_family :
 mutual_source_reference ms_symbols [ms_members] [] ms_second_name [] =
 IOk (tInd (mkInd (kn ms_first_name 0) 1) []).
Proof. reflexivity. Qed.

Example mutual_source_second_constructor :
 mutual_source_reference ms_symbols [ms_members] [] ms_ctor_name [] =
 IOk (tConstruct (mkInd (kn ms_first_name 0) 1) 0 []).
Proof. reflexivity. Qed.

Example mutual_source_ordinary_reference :
 mutual_source_reference ms_symbols [] [] ms_second_name [] =
 IOk (tInd (mkInd (kn ms_second_name 0) 0) []).
Proof. reflexivity. Qed.

Example mutual_source_binder_and_application :
 mutual_source_term ms_symbols [ms_members] []
   (XLam [] (XSort LvZero) (XApp (XConst ms_ctor_name []) (XBVar 0))) =
 IOk (tLambda (binder []) (tSort Sort.sSProp)
   (app (tConstruct (mkInd (kn ms_first_name 0) 1) 0 []) [tRel 0])).
Proof. reflexivity. Qed.

(** Construction-only fixture: these skeletons are not typing claims. The
    Lean fixture MutualRecursorEquations checks actual recursor equations. *)
Definition mc_a : kername := (MPfile [], "closure_a").
Definition mc_b : kername := (MPfile [], "closure_b").
Definition mc_c : kername := (MPfile [], "closure_c").
Definition mc_def (key : kername) : def term :=
 {| dname := {| binder_name := nAnon; binder_relevance := Relevant |};
    dtype := tSort Sort.sSProp; dbody := tConst key []; rarg := 0 |}.
Definition mc_group := [(mc_a,mc_def mc_b); (mc_b,mc_def mc_c); (mc_c,mc_def mc_b)].
Example ordered_closure_preserves_earlier_reference :
 close_mutual_rec 4 mc_group (mc_c,mc_def mc_b) = IOk (tConst mc_b []).
Proof. reflexivity. Qed.
Example ordered_closure_exceeds_minimum_bound :
 close_mutual_rec 40 mc_group (mc_c,mc_def mc_b) = IOk (tConst mc_b []).
Proof. reflexivity. Qed.
Example ordered_closure_group_total : exists closed,
 imap (close_mutual_rec 4 mc_group) mc_group = IOk closed.
Proof. destruct (close_mutual_group_total mc_group) as [closed [complete _]]. now exists closed. Qed.

(** Actual native-block unfolding checks the reverse de Bruijn ordering. *)
Example native_mutual_b_calls_c :
 native_mutual_unfold (mutual_fix_defs mc_group) 1 =
 Some (0, tFix (mutual_fix_defs mc_group) 2).
Proof. reflexivity. Qed.
Example native_mutual_c_calls_b :
 native_mutual_unfold (mutual_fix_defs mc_group) 2 =
 Some (0, tFix (mutual_fix_defs mc_group) 1).
Proof. reflexivity. Qed.

Definition mn_binder_def : def term :=
 {| dname := dname (mc_def mc_a); dtype := dtype (mc_def mc_a);
    dbody := tLambda (dname (mc_def mc_a)) (tSort Sort.sSProp)
      (tApp (tConst mc_c []) [tRel 0]); rarg := 0 |}.
Definition mn_binder_group := [(mc_a,mn_binder_def);(mc_b,mc_def mc_c);(mc_c,mc_def mc_b)].
Example native_mutual_call_beneath_binder :
 native_mutual_unfold (mutual_fix_defs mn_binder_group) 0 =
 Some (0, tLambda (dname (mc_def mc_a)) (tSort Sort.sSProp)
   (mkApps (lift0 1 (tFix (mutual_fix_defs mn_binder_group) 2)) [tRel 0])).
Proof. reflexivity. Qed.

(** Relevance-only annotation changes must survive unfolding, including a
    recursive value substituted beneath a binder. This remains a syntax test. *)
Definition mn_annotated_binder : def term :=
 {| dname := dname mn_binder_def; dtype := dtype mn_binder_def;
    dbody := tLambda {| binder_name := nAnon; binder_relevance := Irrelevant |}
      (tSort Sort.sSProp) (tApp (tRel 1) [tRel 0]); rarg := 0 |}.
Definition mn_annotated_definitions :=
 mn_annotated_binder :: List.tl (mutual_fix_defs mn_binder_group).

Example native_annotation_preserves_binder_unfolding : exists body,
 native_mutual_unfold mn_annotated_definitions 0 = Some (0,body) /\
 erd body = erd (tLambda (dname (mc_def mc_a)) (tSort Sort.sSProp)
   (mkApps (lift0 1 (tFix (mutual_fix_defs mn_binder_group) 2)) [tRel 0])).
Proof.
 destruct (mutual_annotated_unfold (mutual_fix_defs mn_binder_group)
   mn_annotated_definitions 0 0
   (tLambda (dname (mc_def mc_a)) (tSort Sort.sSProp)
    (mkApps (lift0 1 (tFix (mutual_fix_defs mn_binder_group) 2)) [tRel 0])))
   as [body [unfolded erased]].
 - reflexivity.
 - rewrite mutual_unfold_definitions_native. apply native_mutual_call_beneath_binder.
 - exists body. split; [|exact erased]. now rewrite <- mutual_unfold_definitions_native.
Qed.

(** Namespace controls concern source naming, independently of type checking. *)
Example mutual_namespace_source_members_valid :
 mutual_namespace_sourcesb [XDInd ms_first; XDInd ms_second] [ms_members] = true.
Proof. reflexivity. Qed.

Example mutual_namespace_reserved_source_name :
 mutual_namespace_sourcesb [XDInd (ms_member quot_name [])] [] = false.
Proof. reflexivity. Qed.

Example mutual_namespace_reserved_registry_name :
 mutual_namespace_sourcesb [] [[ms_member quot_name []]] = false.
Proof. reflexivity. Qed.

Example mutual_namespace_quotient_primitive q :
 mutual_namespace_sourcesb [XDQuot q] [] = true.
Proof. reflexivity. Qed.
