(* Distributed under the terms of the MIT license. *)
(** Reflect successful raw constructor abstraction to PCUIC. Original
    constructor types and parameter arguments must be typed in the source
    environment; the abstracted marker need not be declared there. *)
From MetaRocq.PCUIC Require Import PCUICGlobalEnv PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity PartialFixpointGraph.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity
 PCUICTelescopeWf PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateDirectPositivityReflection TemplateDirectPositivityReduction PCUICPositivityTypedReduction TemplateNestedPositivityAbstraction TemplateNestedPositivity.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require Export TemplateDirectPositivityReduction.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment.

Lemma nested_trans_lambda_inv t na A body : trans t = Ast.tLambda na A body ->
 ∑ sa sb C D b, (t = tLambda na sa sb C D b) * (trans C = A) * (trans b = body).
Proof.
 destruct t; cbn [trans]; try discriminate.
 - intros [= names domains bodies]. exists sA, sB, t1, t2, t3.
   repeat split; try assumption. now rewrite names.
 - cbn [Ast.mkApps]. destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma nested_all_uncons {A} {P : A -> Type} {a args} :
 All P (a :: args) -> P a * All P args.
Proof. intro checked. inversion checked; subst; split; assumption. Qed.

Section TypedInputs.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Lemma nested_ctx_inst_terms Γ args Δ : ctx_inst (typing Σ) Γ args Δ ->
 All (fun t => ∑ T, typing Σ Γ t T) args.
Proof.
 intro checked. induction checked.
 - constructor.
 - constructor; [eexists; eassumption|assumption].
 - assumption.
Qed.
End TypedInputs.
Section TypedInputInversions.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Lemma nested_inductive_arguments {Γ ind u args T} : typing Σ Γ (tInd ind u args) T ->
 All (fun t => ∑ T, typing Σ Γ t T) args.
Proof. intro checked. depind checked; eauto using nested_ctx_inst_terms. Qed.
Lemma nested_lambda_inputs {Γ na sa sb A B b T} :
 typing Σ Γ (tLambda na sa sb A B b) T ->
 lift_typing typing Σ Γ (j_vass_s na A sa) * typing Σ (vass na sa A :: Γ) b B.
Proof. intro checked. depind checked; eauto. Qed.
End TypedInputInversions.

Lemma nested_raw_lift_variables variables :
 map (Ast.lift 1 0) (map Ast.tRel variables) = map Ast.tRel (map S variables).
Proof. induction variables; cbn; congruence. Qed.
Lemma nested_lift_variables variables :
 map (lift 1 0) (map tRel variables) = map tRel (map S variables).
Proof. induction variables; cbn; congruence. Qed.

