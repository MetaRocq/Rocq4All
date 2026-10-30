(* Distributed under the terms of the MIT license. *)
(** * PROTOTYPE (lazy port, WP-B2): Rocq4All's benchmark families on Template

    The five families of [safechecker/benchmarks/ConversionBenchmarks.v]
    (their generators copied below), transported to Template syntax by
    [PCUICToTemplate.trans], [trans_local] and [trans_global_decls].  The
    PCUIC benchmark measures [isconv_term_view]; these rows run the direct
    Template driver on the same inputs.  Not part of any proof. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICComponentRefutationTests.
From MetaRocq.LazyBench Require Import BenchProblems.
Import ListNotations.

(** The environment of [beta_chain] (WP-U5): [safechecker/theories/
    PCUICNormalizationTests.v] lines 12-53 as of e3203a494, verbatim; that
    file was removed with the fuelled normalizer on unified-roundtrip-port
    (5951bccd4). *)
Local Open Scope bs_scope.
Definition norm_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition norm_bool : inductive := {| inductive_mind := (MPfile [], "NormBool"); inductive_ind := 0 |}.
Definition norm_pair : inductive := {| inductive_mind := (MPfile [], "NormPair"); inductive_ind := 0 |}.
Definition norm_stream : inductive := {| inductive_mind := (MPfile [], "NormStream"); inductive_ind := 0 |}.
Definition norm_B := tInd norm_bool [] [].
Definition norm_P := tInd norm_pair [] [].
Definition norm_S := tInd norm_stream [] [].
Definition norm_false := tConstruct norm_bool 0 [] [].
Definition norm_true := tConstruct norm_bool 1 [] [].

Definition norm_bool_constructor name : constructor_body :=
  {| cstr_name := name; cstr_args := []; cstr_indices := []; cstr_type := norm_B; cstr_arity := 0 |}.
Definition norm_pair_constructor : constructor_body :=
  {| cstr_name := "pair"; cstr_args := [vass norm_name Sort.type0 norm_B];
     cstr_indices := []; cstr_type := tProd norm_name Sort.type0 Sort.type0 norm_B norm_P; cstr_arity := 1 |}.
Definition norm_stream_constructor : constructor_body :=
  {| cstr_name := "next"; cstr_args := [vass norm_name Sort.type0 norm_S];
     cstr_indices := []; cstr_type := tProd norm_name Sort.type0 Sort.type0 norm_S norm_S; cstr_arity := 1 |}.
Definition norm_projection_body : projection_body :=
  {| proj_name := "field"; proj_relevance := Relevant; proj_type := norm_B; proj_sort := Sort.type0 |}.
Definition norm_ind_body name ctors projections : one_inductive_body :=
  {| ind_name := name; ind_indices := []; ind_sort := Sort.type0; ind_type := tSort Sort.type0;
     ind_type_sort := Sort.type1; ind_kelim := Some IntoAny; ind_ctors := ctors;
     ind_projs := projections; ind_relevance := Relevant |}.
Definition norm_block finite body : mutual_inductive_body :=
  {| ind_finite := finite; ind_npars := 0; ind_params := []; ind_bodies := [body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition norm_environment : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations :=
       [(norm_pair.(inductive_mind), InductiveDecl (norm_block BiFinite
          (norm_ind_body "NormPair" [norm_pair_constructor] [norm_projection_body])));
        (norm_bool.(inductive_mind), InductiveDecl (norm_block Finite
          (norm_ind_body "NormBool" [norm_bool_constructor "false"; norm_bool_constructor "true"] [])));
        (norm_stream.(inductive_mind), InductiveDecl (norm_block CoFinite
          (norm_ind_body "NormStream" [norm_stream_constructor] [])))];
     retroknowledge := Retroknowledge.empty |}.
Definition norm_projection : projection :=
  {| proj_ind := norm_pair; proj_npars := 0; proj_arg := 0 |}.
Definition norm_identity_type := tProd norm_name Sort.type0 Sort.type0 norm_B norm_B.
Definition norm_identity := tLambda norm_name Sort.type0 Sort.type0 norm_B norm_B (tRel 0).
Definition norm_identity_app := tApp norm_name Sort.type0 Sort.type0 norm_B norm_B norm_identity norm_true.

(** The generators, verbatim from ConversionBenchmarks.v. *)
Definition benchmark_other_name : aname := {| binder_name := nNamed "argument"; binder_relevance := Relevant |}.
Fixpoint benchmark_function_type n := match n with
| 0 => component_B
| S n => tProd component_name Sort.type0 Sort.type0 component_B (benchmark_function_type n)
end.
Fixpoint benchmark_applications n na f := match n with
| 0 => f
| S n => benchmark_applications n na
    (tApp na Sort.type0 Sort.type0 component_B (benchmark_function_type n) f component_false)
end.
Fixpoint benchmark_products n leaf := match n with
| 0 => leaf
| S n => tProd component_name Sort.type0 Sort.type0 component_B (benchmark_products n leaf)
end.
Fixpoint benchmark_guarded_fix n := match n with
| 0 => component_singleton_case component_B component_true
| S n => component_fix_apply (component_fix_block component_true) (benchmark_guarded_fix n)
end.
Fixpoint benchmark_tail n t := match n with
| 0 => t
| S n => tProj (mkProjection component_observed 0 1) [] [] Sort.type0 (benchmark_tail n t)
end.
Fixpoint benchmark_beta n := match n with
| 0 => norm_true
| S n => tApp norm_name Sort.type0 Sort.type0 norm_B norm_B norm_identity (benchmark_beta n)
end.

Definition decls (Σ : global_env_ext) : E.global_declarations :=
  match trans_global_decls (declarations Σ.1) with Some d => d | None => [] end.

Definition family_problem Σ Γ A s t u expect : problem :=
  {| pb_env := decls Σ; pb_ctx := trans_local Γ; pb_type := trans A; pb_sort := s;
     pb_left := trans t; pb_right := trans u; pb_expect := Some expect; pb_fuel := None |}.

Definition applications n := family_problem component_env
  [vass component_name Sort.type0 (benchmark_function_type n)] component_B Sort.type0
  (benchmark_applications n component_name (tRel 0)) (benchmark_applications n benchmark_other_name (tRel 0)) true.
Definition product_refutation n := family_problem component_env [] (tSort Sort.type0) (Sort.super Sort.type0)
  (benchmark_products n component_B) (benchmark_products n component_function_type) false.
Definition guarded_fix n := family_problem component_singleton_env component_singleton_context
  component_B Sort.type0 (benchmark_guarded_fix n) component_true true.
Definition cofix_observations n := family_problem component_observed_env [] component_B Sort.type0
  (component_observe (benchmark_tail n (tCoFix (component_observed_cofix component_true) 0))) component_true true.
Definition beta_chain n := family_problem norm_environment [] norm_B Sort.type0
  (benchmark_beta n) norm_true true.

(** WP-urp-u8fix (D5′ dropped): the singleton step under a LET-BEARING case frame.  [BenchLetBox]
    has one constructor [mk (x : B) (y := x)]; the goal (in [h : SUnit]) is
    [match (match h with unit => mk true end) with mk x y => y end ≡ true]: the inner match is the
    field-less singleton on the SProp variable [h], its frame the outer case on [BenchLetBox], whose
    branch context carries the let [y := x].  The kernel inverts the inner case keeping the stack
    ([knr]/[FCaseInvert]) and answers true; the engines declined before the drop of the
    [vframe_lets_ok] test ([none]). *)
Definition letbox : inductive := {| inductive_mind := (MPfile [], "BenchLetBox"); inductive_ind := 0 |}.
Definition letbox_T := tInd letbox [] [].
Definition letbox_args : context :=
  [vdef component_name Sort.type0 (tRel 0) component_B; vass component_name Sort.type0 component_B].
Definition letbox_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := (letbox.(inductive_mind), InductiveDecl (component_block
         {| ind_name := "BenchLetBox"; ind_indices := []; ind_sort := Sort.type0;
            ind_type := tSort Sort.type0; ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
            ind_ctors := [{| cstr_name := "mk"; cstr_args := letbox_args; cstr_indices := []; cstr_arity := 1;
              cstr_type := tProd component_name Sort.type0 Sort.type0 component_B
                (tLetIn component_name Sort.type0 (tRel 0) component_B letbox_T (tSort Sort.type0)) |}];
            ind_projs := []; ind_relevance := Relevant |})) :: component_singleton_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.
Definition letbox_case scr :=
  tCase {| ci_ind := letbox; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_name Sort.type0 letbox_T]; preturn := component_B |}
    scr [{| bcontext := letbox_args; bbody := tRel 0 |}].
Definition singleton_letframe := family_problem letbox_env component_singleton_context component_B Sort.type0
  (letbox_case (component_singleton_case letbox_T (tConstruct letbox 0 [] [component_true]))) component_true true.

Definition family_rows : list (String.t * problem) := [
  ("applications_8"%bs, applications 8); ("applications_16"%bs, applications 16);
  ("applications_32"%bs, applications 32); ("applications_64"%bs, applications 64);
  ("product_refutation_16"%bs, product_refutation 16); ("product_refutation_32"%bs, product_refutation 32);
  ("product_refutation_64"%bs, product_refutation 64);
  ("guarded_fix_8"%bs, guarded_fix 8); ("guarded_fix_16"%bs, guarded_fix 16); ("guarded_fix_32"%bs, guarded_fix 32);
  ("cofix_observations_8"%bs, cofix_observations 8); ("cofix_observations_16"%bs, cofix_observations 16);
  ("cofix_observations_32"%bs, cofix_observations 32);
  ("beta_8"%bs, beta_chain 8); ("beta_16"%bs, beta_chain 16); ("beta_32"%bs, beta_chain 32);
  ("beta_64"%bs, beta_chain 64); ("singleton_letframe"%bs, singleton_letframe)].
