(* Distributed under the terms of the MIT license. *)
(** Transfer source normalization to the erased abstraction worker. The source
    premise is explicit: the existing deep-normalization contract does not
    yet supply it. No normalization premise is added to the public checker. *)
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.SafeChecker Require Import PartialFixpointGraph.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction
 PCUICTelescopeWf PCUICAnnotatedSpine PCUICNestedPositivity PCUICAstUtils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivity TemplateNestedPositivityAbstractionReflection TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateDirectPositivityReflection PCUICPositivityTypedReduction PCUICNestedPositivitySourceTyping TemplateNestedPositivityInstantiation TemplateNestedPositivityDeclared PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityAbstractionTotal.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.
Local Open Scope type_scope.

Inductive nested_source_descent {cf:checker_flags} (Σ:global_env_ext) :
 (context * term) -> (context * term) -> Prop :=
| nsd_product_domain Γ na sa sb A B :
 nested_source_descent Σ (Γ,A) (Γ,tProd na sa sb A B)
| nsd_product_body Γ na sa sb A B :
 nested_source_descent Σ (vass na sa A::Γ,B) (Γ,tProd na sa sb A B)
| nsd_lambda_domain Γ na sa sb A B b :
 nested_source_descent Σ (Γ,A) (Γ,tLambda na sa sb A B b)
| nsd_lambda_body Γ na sa sb A B b :
 nested_source_descent Σ (vass na sa A::Γ,b) (Γ,tLambda na sa sb A B b)
| nsd_argument Γ ind u args a : In a args ->
 nested_source_descent Σ (Γ,a) (Γ,tInd ind u args)
| nsd_reduction Γ t next : positivity_step Σ Γ t next ->
 nested_source_descent Σ (Γ,next) (Γ,t).

Section Reflection.
Context {cf:checker_flags} {gc:GuardChecker}
 {gcc:PCUICGuardSpecification.GuardCheckerCorrect} {Σ:global_env_ext}
 (wfΣ:wf Σ) (hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (view:template_environment_view Σ declarations).

Lemma nested_abstraction_descent_reflect source raw
 (step:nested_abstraction_descent declarations raw source) :
 forall Γ t T, typing Σ Γ t T -> trans t=source ->
 ∥ ∑ Δ child U, nested_source_descent Σ (Δ,child) (Γ,t) *
   typing Σ Δ child U * (trans child=raw) ∥.
Proof.
 destruct step; intros Γ original T typed erased.
 - destruct(template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [domain [body [[-> left] right]]]]].
   apply sq. exists Γ,domain,(tSort sa). split; [split|].
   + constructor.
   + exact(unlift_TypUniv(annotated_prod_decl typed)).
   + exact left.
 - destruct(template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [domain [body [[-> left] right]]]]].
   apply sq. exists (vass na sa domain::Γ),body,(tSort sb). split; [split|].
   + constructor.
   + exact(inversion_Prod_codom typed).
   + exact right.
 - destruct(nested_trans_lambda_inv _ _ _ _ erased)
     as [sa [sb [domain [cache [body [[-> left] right]]]]]].
   destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply sq. exists Γ,domain,(tSort sa). split; [split|].
   + constructor.
   + exact(unlift_TypUniv domain_typed).
   + exact left.
 - destruct(nested_trans_lambda_inv _ _ _ _ erased)
     as [sa [sb [domain [cache [body [[-> left] right]]]]]].
   destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply sq. exists (vass na sa domain::Γ),body,cache. split; [split|].
   + constructor.
   + exact body_typed.
   + exact right.
 - rw -erased in H.
   destruct(template_trans_inductive_inv wfΣ hInj typed H) as [actual [-> arguments]].
   rw -arguments in H0. apply in_map_iff in H0.
   destruct H0 as [child_arg [same member]].
   destruct(All_In _ _ _ member (nested_inductive_arguments typed)) as [[U arg_typed]].
   apply sq. exists Γ,child_arg,U. split; [split|].
   + now constructor.
   + exact arg_typed.
   + exact same.
 - rw -erased in H.
   destruct(direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed H)
     as [[next_term [reduced next_erased]]].
   apply sq. exists Γ,next_term,T. split; [split|].
   + now constructor.
   + exact(positivity_step_typing wfΣ hInj hHeads _ _ _ reduced _ typed).1.
   + exact next_erased.
Qed.

Theorem nested_source_accessibility_trans Γ t
 (accessible:Acc(nested_source_descent Σ) (Γ,t)) :
 forall T, typing Σ Γ t T -> Acc(nested_abstraction_descent declarations) (trans t).
Proof.
 remember (Γ,t) as state eqn:state_eq in accessible.
 revert Γ t state_eq.
 induction accessible as [state children ih]. intros Γ t state_eq T typed. subst state.
 constructor. intros raw step.
 destruct(nested_abstraction_descent_reflect _ _ step Γ t T typed eq_refl)
   as [[Δ [child [U [[smaller child_typed] child_erased]]]]].
 rw -child_erased. exact(ih (Δ,child) smaller Δ child eq_refl U child_typed).
Qed.

(** Uniformity only needs head-reduction accessibility, without the stronger
    descent through computational children required by abstraction. *)
Lemma nested_reduction_accessibility_trans Γ t
 (accessible:Acc (fun next source => ∥ positivity_step Σ Γ source next ∥) t) :
 forall T, typing Σ Γ t T ->
 Acc (fun next source => direct_positivity_reduct declarations source=Some next) (trans t).
Proof.
 induction accessible as [t children ih]. intros T typed.
 constructor. intros raw step.
 destruct(direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed step)
   as [[next [reduced erased]]].
 rw -erased. apply (ih next (sq reduced) T).
 exact(positivity_step_typing wfΣ hInj hHeads _ _ _ reduced _ typed).1.
Qed.

End Reflection.

