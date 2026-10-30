(* Distributed under the terms of the MIT license. *)
(** * ValueTreeEager.v — the fuel-free eager engine: sound verdicts (WP-U7e)

    As [ValueTreeLazy.v], for [ValueTreeEngine.value_compare_p_eager]
    ([Cload true]): the tree read at fuel [N] is the block over
    [ValueEager.EagerValueOperations] ([BE]) literally (U7c: every eager op
    equality is literal, [unfold1] included), so the verdict machinery is
    [ValueEager.EagerValueM]'s, unchanged.  The op table agrees through
    [ValueTree.to_vg] (an eager program is a [VGInstance] program at δ on;
    the eager ops are the [VG] ops there, by computation). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICClosedTyp
  PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedProjection PCUICWeakeningEnvTyp PCUICAnnotatedTypingUnique
  PCUICLiftSubst PCUICConversionBoundary.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICComputationalNormalSound PCUICDeepNormalDeterminism
  PCUICNormalSound PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations PCUICConversionCongruence TemplateConversionAgreements
  TemplateConversionVerdicts TemplateFixpointCompleteness PCUICSafeConversionComplete.
From MetaRocq.LazyLegacy Require TemplateConversionFuel TemplateConversionFoundationsFuel
  TemplateConversionSimulationsFuel TemplateConversionAgreementsFuel TemplateConversionVerdictsFuel.
Import TemplateConversion TemplateConversionFuel
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionComparison
  TemplateConversionFoundationsFuel.TemplateConversionComparison
  TemplateConversionSimulations.TemplateConversionSimulation
  TemplateConversionSimulationsFuel.TemplateConversionSimulation PCUICConversionCongruence
  TemplateConversionAgreements.TemplateConversionPositive
  TemplateConversionAgreementsFuel.TemplateConversionPositive
  TemplateConversionVerdicts.TemplateConversionWorkerPositive
  TemplateConversionVerdictsFuel.TemplateConversionWorkerPositive
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionSimulationsFuel.TemplateConversionSyntactic
  TemplateConversionSimulations.TemplateConversionSpine
  TemplateConversionSimulationsFuel.TemplateConversionSpine TemplateFixpointCompleteness
  PCUICSafeConversionComplete.
From MetaRocq.Lazy Require Import EngineSpec ValueSpec ValueDriverSound ValueDriverSoundA
  ValueDriverSoundB ValueDriverSoundC ValueDriverSoundD ValueDriverSoundE ValueDriverSoundF.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require PartialLazy PartialLazyFuel ValueCall VGTree ValueDriverTree ValueDriverTreeEq
  ValueTreeEngine ValueTreeOps ValueTree ValueEager ValueDriverNos ValueTreeLazy TemplateSyntacticShortcut VGInstance ValueInstance ValueDirectModel.
From Partial Require Import Partial.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ValueCall ValueTreeEngine ValueTreeOps.

Module TE := ValueDriverTreeEq.TE.

Lemma eager_ops_agree N (P' : ValueInstance.vprog) : 3 <= N -> ValueInstance.vp_fuel P' = N ->
  TE.ops_agree ebody otree strip_eager N P'.
Proof.
  intros HN HF.
  assert (Htop : forall F mr G c env, PartialLazyFuel.f_top ebody ebot N N (Cev F mr (Eeval G c env [])) =
                   ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (VGInstance.vp_fuel (ValueTree.to_vg P')) G c env [])
    by (intros; cbn [ValueTree.to_vg VGInstance.vp_fuel]; rw HF; apply top_eval).
  assert (Htop_dc : forall h, PartialLazyFuel.f_top ebody ebot N N (Cdc (VGInstance.vp_decls (ValueTree.to_vg P'))
      (VGInstance.vp_P (ValueTree.to_vg P')) (VGInstance.vF (ValueTree.to_vg P'))
      (LazyFront.lp_mr (VGInstance.vp_P (ValueTree.to_vg P'))) (VGInstance.vp_G (ValueTree.to_vg P')) (DQentry h)) =
    ValueDeclCache.mk_entry (VGInstance.vp_decls (ValueTree.to_vg P')) (VGInstance.vp_P (ValueTree.to_vg P'))
      (VGDecl.dsusp (ValueTree.to_vg P')) h)
    by (intros; rw (top_dc_entry _ _ _ _ _ _ _ HN); subst N; reflexivity).
  constructor.
  - intros r d env t. exact (interp_pinject (ValueTree.to_vg P') _ r Htop d env t).
  - intros r rf j d env. exact (interp_pdinject (ValueTree.to_vg P') _ r Htop Htop_dc rf j d env).
  - intros r w. exact (interp_pview (ValueTree.to_vg P') _ r Htop w).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros w. exact (pdecl_of_eq (ValueTree.to_vg P') w).
  - intros rf. exact (ptele_eq (ValueTree.to_vg P') rf).
  - reflexivity.
  - intros n v. exact (ValueTree.whnf_fuel_eager ebody (fun _ _ => eq_refl) N n P' v HF).
  - intros n v vs. exact (ValueTree.apply_fuel_eager ILLazyTree.ev_body ebody (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
      ebody_apply N n P' v vs).
  - intros n v. exact (ValueTree.unfold1_fuel_eager ILLazyTree.ev_body ebody (fun _ _ => eq_refl) N n P' v).
  - intros n K h. exact (ValueTree.plug_fuel_eager ILLazyTree.ev_body ebody (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
      ebody_eval ebody_apply N n P' K h).
Qed.

Lemma eager_load_some N decls Γ ts r : 3 <= N ->
  PartialLazyFuel.f_fuel ebody ebot N N (Cload true decls Γ ts) = Some r ->
  option_map (fun p => (strip_eager (fst p), snd p)) (ValueEager.EagerValueOperations.load N decls Γ ts) = Some r.
Proof.
  exact (ValueTree.load_some_eager ebody (fun _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl)
    ebody_eval ebody_geval N decls Γ ts r).
Qed.

Lemma eager_load_prog N decls Γ ts P' vs : 3 <= N ->
  ValueEager.EagerValueOperations.load N decls Γ ts = Some (P', vs) -> TE.ops_agree ebody otree strip_eager N P'.
Proof.
  intros HN E. destruct (ValueInstance.vload_inv N decls Γ ts P' vs E) as (P0 & _ & -> & _).
  apply eager_ops_agree; [exact HN|reflexivity].
Qed.

Module NE := ValueDriverNos.ValueDriverNos ValueEager.EagerValueM.

Lemma nos_eager_eq : NE.value_compare_nos = TE.value_compare_nos.
Proof. reflexivity. Qed.

Section Verdict.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).

Theorem template_direct_verdict_pw_eager oracle {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare_pw true oracle declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some answer) :
 template_verdict Σ Γ A t u answer.
Proof.
 unfold value_compare_pw in computed.
 destruct (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s (trans t) (trans u)) eqn:Es.
 { apply ValueTreeLazy.hasdef_ret_inv in computed. injection computed as <-. split; [intros _|reflexivity].
   destruct (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.syntax_equal_s_fuel _ _ Es) as [n0 Hn0].
   exact (template_syntactic_sound wfΣ hInj hNorm n0 Γ t u (Hn0 n0 (le_n _)) A A left right). }
 destruct (Sort.is_sprop s) eqn:irrelevant.
 { apply ValueTreeLazy.hasdef_ret_inv in computed. injection computed as <-. split; [intros _|reflexivity].
   sq. apply cumul_PI; [exact left|exact right|].
   exists s. split; [exact sorted|]. destruct s; try discriminate irrelevant; reflexivity. }
 set (goals := ValueDriverTree.value_goals (trans_local Γ) (trans A) (trans t) (trans u)) in computed.
 destruct (PartialLazyFuel.pfix_fast_bind_fuel ebody ebot ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast (Cload true declarations (trans_local Γ) goals) _
   (fun N r => match r with
      | Some (P, vA :: vt :: vu :: hyps) =>
          PartialLazyFuel.f_fuel ebody ebot N N (Cdr universes oracle true P (Dcompare hyps vA s vt vu))
      | _ => None end) _ computed) as [N0 HN0].
 { intros v Hv. destruct v as [[P vs]|]; [destruct vs as [|vA [|vt [|vu hyps]]]|];
     try (apply ValueTreeLazy.hasdef_ret_inv in Hv; discriminate Hv).
   destruct (PartialLazyFuel.pfix_fast_fuel_exact ebody ebot ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast _ _ Hv) as [N1 HN1].
   exists N1. intros N HN. apply HN1; assumption. }
 set (N := Nat.max N0 3).
 specialize (HN0 N (Nat.le_max_l _ _)).
 assert (Etf : ValueDriverTree.value_compare_tnos ebody true N declarations universes oracle (trans_local Γ) (trans A) s
                 (trans t) (trans u) = Some answer).
 { unfold ValueDriverTree.value_compare_tnos. rw irrelevant. exact HN0. }
 pose proof (TE.value_compare_tnos_some ebody otree strip_eager N true declarations universes oracle (trans_local Γ) (trans A) s
   (trans t) (trans u) (fun _ _ _ _ _ => eq_refl)
   (fun r => eager_load_some N declarations (trans_local Γ) _ r (Nat.le_max_r _ _))
   (fun P' vs => eager_load_prog N declarations (trans_local Γ) _ P' vs (Nat.le_max_r _ _)) answer Etf) as Enos.
 rewrite <- nos_eager_eq in Enos.
 exact (NE.template_direct_verdict_nos wfΣ hInj hNorm hComparison translated oracle N sorted left right Enos).
Qed.

Theorem template_direct_verdict_p_eager {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare_p_eager declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some answer) :
 template_verdict Σ Γ A t u answer.
Proof. exact (template_direct_verdict_pw_eager ValueDirectModel.kernel_oracle sorted left right computed). Qed.
End Verdict.

Theorem eager_partial_sound {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (declarations : Ast.Env.global_declarations)
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations) :
  forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  forall result, value_compare_p_eager declarations (template_universes Σ) (trans_local Γ) (trans A) s (trans t) (trans u) ↦ result ->
  forall answer, result = Some answer -> template_verdict Σ Γ A t u answer.
Proof.
  intros Γ A s t u sorted left right result computed answer ->.
  exact (template_direct_verdict_p_eager wfΣ hInj hNorm hComparison translated sorted left right computed).
Qed.
