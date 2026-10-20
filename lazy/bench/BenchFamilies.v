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
From MetaRocq.SafeChecker Require Import PCUICComponentRefutationTests PCUICNormalizationTests.
From MetaRocq.LazyBench Require Import BenchProblems.
Import ListNotations.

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

Definition family_rows : list (String.t * problem) := [
  ("applications_8"%bs, applications 8); ("applications_16"%bs, applications 16);
  ("applications_32"%bs, applications 32); ("applications_64"%bs, applications 64);
  ("product_refutation_16"%bs, product_refutation 16); ("product_refutation_32"%bs, product_refutation 32);
  ("product_refutation_64"%bs, product_refutation 64);
  ("guarded_fix_8"%bs, guarded_fix 8); ("guarded_fix_16"%bs, guarded_fix 16); ("guarded_fix_32"%bs, guarded_fix 32);
  ("cofix_observations_8"%bs, cofix_observations 8); ("cofix_observations_16"%bs, cofix_observations 16);
  ("cofix_observations_32"%bs, cofix_observations 32);
  ("beta_8"%bs, beta_chain 8); ("beta_16"%bs, beta_chain 16); ("beta_32"%bs, beta_chain 32);
  ("beta_64"%bs, beta_chain 64)].
