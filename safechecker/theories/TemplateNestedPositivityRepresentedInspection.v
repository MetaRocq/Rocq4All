From MetaRocq.PCUIC Require Import PCUICNormalComparisonInduction.
(* Distributed under the terms of the MIT license. *)
(** Every raw inspection edge preserves a typed computational representative in
    staged arities and a symbolic head signature over the completed prefix.
    Openings recover original declared sources and extend the signature with
    the actual fresh marker. Under existing Prop-mode resources, all reachable
    local computation is accessible. Full inspection accessibility is therefore
    equivalent to opening-frontier accessibility; no decreasing opening measure
    or universal termination theorem is asserted here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityRepresentedComputation
 TemplateNestedPositivity TemplateDirectPositivity
 TemplateNestedPositivityRepresentativeInvariant TemplateNestedPositivityOpeningReflection
 TemplateNestedPositivityFieldReadback TemplateNestedPositivityAbstractionReflection
 TemplateNestedPositivityInstantiation TemplateNestedPositivityDeclared
 TemplateNestedPositivityRawSoundness TemplateNestedPositivityAbstraction
 TemplateNestedPositivitySymbolicComputation TemplateNestedPositivityOpeningTermination
 TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel
 PCUICNestedPositivitySymbolicSignature PCUICNestedPositivitySaturationAbstraction
 PCUICNestedPositivitySourceTyping PCUICNestedPositivitySaturation
 PCUICNestedPositivityTypeNormalization PCUICNestedPositivityConstructorNormalization PCUICNestedPositivityConstructorShape
 TemplateDirectKernelCore TemplateNestedPositivityTotal
 PCUICNestedPositivityInitialSignature TemplateNestedPositivityFreshReflection.
From Stdlib Require Import ssreflect ssrbool Lia Relations Operators_Properties.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Opening.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)
 (full:global_env_ext)(wfFull:wf full)(extension:extends Σ.1 full.1)
 (assumptions:direct_kernel_assumptions).
Lemma nested_opening_abstraction_extension owner marker u nrec parameters Γ source output
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output):
 abstract_nested_constructor full owner marker u nrec parameters Γ source output.
Proof.
 eapply abstract_nested_constructor_red_impl;[|exact abstraction].
 intros Δ t next reduced. destruct Σ as[small v],full as[large w].
 eapply nested_positivity_reduction_universes.
 eapply weakening_env_positivity_reduction;eassumption.
Qed.
End Opening.
Definition nested_inspection_heads q :=
 match q with nt_argument heads bound _ _ _|nt_constructor heads bound _ _ _ _ _ _=>heads|_=>[]end.
Definition nested_represented_inspection {cf:checker_flags}{gc:GuardChecker}
 (Σ:global_env_ext)kn md q:Prop:=
 ∥∑ signature,nested_symbolic_signature Σ kn md(nested_inspection_heads q)signature *
 nested_represented_request(arities_env Σ kn md)signature q∥.
Section Staged.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)(wfAr:wf(arities_env Σ kn md))
 (assumptions:direct_kernel_assumptions).
Lemma nested_represented_arities_extension:extends Σ.1(arities_env Σ kn md).1.
Proof.
 apply strictly_extends_decls_extends_subrel. split;cbn;try reflexivity.
 exists[(kn,InductiveDecl(arities_decl md))]. reflexivity.
Qed.
Lemma nested_selected_marker_arities_missing marker heads args sources
 (fresh:nested_template_freshb declarations kn marker heads args sources):
 lookup_env(arities_env Σ kn md)marker=None.
Proof.
 unfold nested_template_freshb in fresh.
 apply andb_and in fresh as[fresh _]. apply andb_and in fresh as[fresh _].
 apply andb_and in fresh as[fresh _]. apply andb_and in fresh as[missing different].
 apply ReflectEq.neqb in different.
 assert(raw_missing:template_lookup declarations marker=None).
 { destruct(template_lookup declarations marker);[discriminate|reflexivity]. }
 pose proof(nested_translated_fresh _ _ _ translated raw_missing)as absent.
 change((if eqb marker kn then Some(InductiveDecl(arities_decl md)) else lookup_env Σ marker)=None).
 destruct(eqb_spec marker kn);[contradiction|exact absent].
Qed.
Theorem nested_typed_constructor_inspection_local Γ source T q ind
 (fresh:lookup_env Σ kn=None)
 (shape:nested_constructor_telescope ind source)
 (typed:typing(arities_env Σ kn md)Γ source T)
 (depth:#|Γ|=nested_inspection_depth q)(erased:trans source=nested_inspection_term q):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 pose proof(nested_arities_symbolic_signature wfΣ kn md wfAr fresh)as signature.
 destruct(kernel_injectivity assumptions(arities_env Σ kn md)wfAr)as[injectivity].
 destruct(kernel_comparison assumptions(arities_env Σ kn md)wfAr)as[comparison].
 destruct(kernel_normalization assumptions(arities_env Σ kn md)wfAr)as[normalization].
 eapply nested_symbolic_type_computation_accessible;
 [exact wfΣ|exact translated|exact(nested_symbolic_models signature)| |exact depth|exact erased|].
 - eapply nested_type_accessibility_prefix;[exact wfAr|exact nested_represented_arities_extension|].
   exact(nested_constructor_type_accessible wfAr injectivity (comparison_neutral_injectivity comparison) normalization ind Γ source T shape typed).
 - exact(nested_typed_head_saturated wfAr typed).
Qed.
Context(prop_mode:use_sprop=false).
Theorem nested_represented_inspection_local q
 (represented:nested_represented_inspection Σ kn md q):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 destruct represented as[[signature[valid represented]]].
 eapply nested_represented_computation_accessible;
 [exact wfΣ|exact translated|exact(nested_symbolic_models valid)|exact wfAr|
  exact nested_represented_arities_extension|exact assumptions|exact prop_mode|exact represented].
Qed.
Lemma nested_typed_initial_inspection Γ source T q
 (fresh:lookup_env Σ kn=None)(heads:nested_inspection_heads q=[])
 (typed:typing(arities_env Σ kn md)Γ source T)
 (depth:#|Γ|=nested_inspection_depth q)(erased:trans source=nested_inspection_term q):
 nested_represented_inspection Σ kn md q.
Proof.
 apply sq. exists(nested_declared_signature(arities_env Σ kn md).1). split.
 - rw heads. exact(nested_arities_symbolic_signature wfΣ kn md wfAr fresh).
 - eapply nested_typed_request_represented;[exact typed|exact depth|exact erased|].
   exact(nested_typed_head_saturated wfAr typed).
Qed.
End Staged.
