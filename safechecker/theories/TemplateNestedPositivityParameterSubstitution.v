(* Distributed under the terms of the MIT license. *)
(** Substitution rules for parameter candidates on annotated PCUIC sources.
    The environment predicate can include typing and computability of actual
    parameters. The codomain candidate may depend on the complete substituted
    environment, including the newly supplied argument. These rules establish
    the variable, lambda and application cases of a substitution argument;
    they do not establish the fundamental theorem for all PCUIC typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
 TemplateNestedPositivityParameterComputability TemplateNestedPositivity
 TemplateNestedPositivityTypedInspectionTotal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition nested_parameter_environment := list term -> Prop.
Definition nested_parameter_interpretation := list term -> nested_parameter_candidate.

Definition nested_computable_substitution (environment:nested_parameter_environment)
 (candidate:nested_parameter_interpretation)(source:term) : Prop :=
 forall values,environment values ->
 nested_parameter_holds(candidate values)(trans(subst values 0 source)).

Definition nested_extend_parameter_environment (environment:nested_parameter_environment)
 (domain:list term->term->Prop) : nested_parameter_environment :=
 fun values=>match values with
 | []=>False
 | arg::tail=>environment tail /\ domain tail arg
 end.

Definition nested_substituted_function_candidate (domain:list term->term->Prop)
 (codomain:nested_parameter_interpretation) : nested_parameter_interpretation :=
 fun values=>nested_indexed_function_candidate trans (domain values)
   (fun arg=>codomain(arg::values)).

Lemma nested_computable_substitution_variable environment candidate n
 (lookup:forall values,environment values -> exists arg,
   nth_error values n=Some arg /\ nested_parameter_holds(candidate values)(trans arg)):
 nested_computable_substitution environment candidate(tRel n).
Proof.
 intros values valid. destruct(lookup values valid)as[arg[found computable]].
 cbn[subst]. rw Nat.sub_0_r found lift0_id. exact computable.
Qed.

(** Unlike a fresh-variable rank lemma, this substitutes an arbitrary actual
    argument together with all previously supplied constructor parameters. *)
Lemma nested_computable_substitution_lambda environment domain codomain na sa sb A B body
 (computed:nested_computable_substitution
   (nested_extend_parameter_environment environment domain)codomain body):
 nested_computable_substitution environment
   (nested_substituted_function_candidate domain codomain)(tLambda na sa sb A B body).
Proof.
 intros values valid. cbn[subst trans].
 apply nested_computable_indexed_lambda. intros arg admissible.
 pose proof(computed(arg::values)(conj valid admissible))as result.
 change(nested_parameter_holds(codomain(arg::values))
   (trans(subst([arg]++values)0 body)))in result.
 rw subst_app_simpl in result.
 rw trans_subst in result. cbn[map]in result. exact result.
Qed.

Lemma nested_computable_substitution_application environment domain codomain
 na sa sb A B f arg
 (function:nested_computable_substitution environment
   (nested_substituted_function_candidate domain codomain)f)
 (argument:forall values,environment values -> domain values(subst values 0 arg)):
 nested_computable_substitution environment
   (fun values=>codomain(subst values 0 arg::values))(tApp na sa sb A B f arg).
Proof.
 intros values valid. cbn[subst trans].
 exact(function values valid (subst values 0 arg)(argument values valid)).
Qed.

(** Proof parameters need only satisfy the chosen environment predicate.
    Their source syntax is not reduced or inspected. *)
Lemma nested_computable_substitution_opaque environment source :
 nested_computable_substitution environment(fun _=>nested_opaque_candidate)source.
Proof. intros values valid. exact I. Qed.

(** Specialization to the same constructor requests used after a container
    opening. The body-computability premise remains explicit; the theorem
    handles the beta redex with all constructor parameters substituted. *)
Corollary nested_instantiated_lambda_constructor_accessible environment domain
 declarations constraints kn heads depth head u
 na sa sb A B body arg values
 (computed:nested_computable_substitution
   (nested_extend_parameter_environment environment domain)
   (fun _=>nested_constructor_candidate declarations constraints kn heads depth head u)body)
 (valid:environment values)(admissible:domain values(subst values 0 arg)):
 Acc(nested_typed_inspection_descent declarations constraints kn)
   (nt_constructor heads depth head u true
     (trans(subst values 0(tApp na sa sb A B(tLambda na sa sb A B body)arg)))).
Proof.
 pose proof(nested_computable_substitution_lambda environment domain _ na sa sb A B body computed)as function.
 exact(function values valid (subst values 0 arg)admissible).
Qed.
