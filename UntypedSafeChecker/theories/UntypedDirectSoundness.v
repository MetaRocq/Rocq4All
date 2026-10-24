(* Distributed under the terms of the MIT license. *)
(** Semantic induction for the direct mutual evaluator. Recursive-call
    assumptions describe answers, independently of the old evaluator's graph. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 PartialFixpoint PartialFixpointGraph.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
 UntypedConversionSoundness UntypedConversionStepSoundness UntypedNeutralSoundness
 UntypedCaseAssembly UntypedDirectConversion.
From Equations Require Import Equations.
From Partial Require Import Util Partial PFix.
Set Default Goal Selector "!".

Section Induction.
Context (P : forall q, direct_response q -> Prop).
Inductive direct_under {X} : orec direct_request direct_response X -> X -> Prop :=
| direct_under_ret x : direct_under (o_ret x) x
| direct_under_guard (Q : hProp) (k : Q -> orec direct_request direct_response X) h r :
    direct_under (k h) r -> direct_under (o_grd Q k) r
| direct_under_call q (k : direct_response q -> orec direct_request direct_response X) v r :
    P q v -> direct_under (k v) r -> direct_under (o_rec q k) r.
Derive Signature for direct_under.

Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Local Abbreviation body := (direct_step declarations universes).
Context (step_sound : forall q r, direct_under (body q) r -> P q r).
Lemma direct_graph_under q (tree : orec direct_request direct_response (direct_response q)) r :
 orec_graph body tree r -> direct_under tree r.
Proof.
 intro run. induction run; econstructor; eauto.
Qed.
Theorem direct_graph_ind q r : graph body q r -> P q r.
Proof. intro run. apply step_sound. exact (direct_graph_under q _ _ run). Qed.
End Induction.

Section Semantics.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
Definition direct_sound_request q : direct_response q -> Prop :=
 match q return direct_response q -> Prop with
 | direct_conv Γ t u | direct_local (request_compare Γ _ _ t u) => comparison_sound (Σ := Σ) Γ t u
 | direct_neutral Γ t u | direct_local (request_neutral Γ t u) => neutral_sound (Σ := Σ) Γ t u
 | direct_local (request_whnf Γ t) => whnf_sound (Σ := Σ) Γ t
 | direct_local (request_infer Γ t) => infer_sound (Σ := Σ) Γ t
 | direct_local (request_sort Γ t) => sort_sound (Σ := Σ) Γ t
 end.

Lemma direct_retarget_semantics {X} (tree : orec untyped_request untyped_response X) r :
 direct_under direct_sound_request (direct_retarget tree) r ->
 returns_under (sound_request (Σ := Σ)) tree r.
Proof.
 induction tree as [x|Q k ih|q k ih]; cbn; intro run.
 - depelim run. constructor.
 - depelim run. econstructor. apply ih. exact run.
 - destruct q as [q|q|Γ t u|Γ t u].
   + destruct q; cbn [direct_rec direct_target direct_target_response] in run;
     depelim run; (econstructor; [|eapply ih; eassumption]);
     cbn [sound_request direct_sound_request] in *;
     first [exact I|split; [exact I|eassumption]].
   + depelim run. contradiction.
   + depelim run. econstructor; [eassumption|eapply ih; eassumption].
   + depelim run. econstructor; [eassumption|eapply ih; eassumption].
Qed.
End Semantics.

Section Comparison.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Theorem direct_comparison_step_sound Γ t u r :
 direct_under (direct_sound_request (Σ := Σ))
   (direct_step declarations universes (direct_conv Γ t u)) r ->
 comparison_sound (Σ := Σ) Γ t u r.
Proof.
 intro run. apply (conv_step_sound wfΣ hInj hNorm translated Γ t u r).
 exact (direct_retarget_semantics _ _ run).
Qed.

Theorem direct_neutral_step_sound Γ t u r :
 direct_under (direct_sound_request (Σ := Σ))
   (direct_step declarations universes (direct_neutral Γ t u)) r ->
 neutral_sound (Σ := Σ) Γ t u r.
Proof.
 intro run. apply (neutral_step_sound wfΣ hInj hNorm
   (untyped_case_sound wfΣ hInj translated) Γ t u r).
 exact (direct_retarget_semantics _ _ run).
Qed.
End Comparison.
