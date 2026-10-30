(* Distributed under the terms of the MIT license. *)
(** * ValueTreeLazy.v — the fuel-free lazy engine: sound verdicts (WP-U7e)

    [LAZY_URP_NOFUEL.md] §1.3, §3 WP-U7e, §5.  [ValueTreeEngine.value_compare_p_lazy]
    (no fuel) answers [Some answer] only with the verdict:
    [template_direct_verdict_p_lazy] (and [_pw_lazy] for every oracle), with
    the Section context of [ValueDriverLazy.template_direct_verdict_block_lazy];
    [lazy_partial_sound]: the sound half of U3's [partial_engine_verdict]
    shape ([forall result, compare … ↦ result -> forall answer, result = Some
    answer -> template_verdict …]).

    The transfer:
    1. the structural syntactic test ([template_syntax_equal_s]) accepts only
       syntactically equal terms ([syntax_equal_s_fuel] +
       [template_syntactic_sound]); [Sort.is_sprop]: [cumul_PI];
    2. otherwise the answer is [p_bind (computational_pfix ebody (Cload …)) …],
       which is, at every large fuel [N] ([PartialLazyFuel.pfix_bind_fuel],
       (T3) of U7a: the fuel run at [(N, N)] equals the graph value), the
       fuel interpretation [value_compare_tnos ebody false N …];
    3. that is the driver path of the block over
       [ValueDriverTreeEq.LazyValueOperationsD] (the lazy ops with U7c's
       [unfold1 := vunfold1_d]) at fuel [N]: [TLD.value_compare_tnos_some]
       (U7d's literal equalities [driver_sim]), with the op table agreeing
       ([lazy_ops_agree]: [ValueTreeOps] for the fragments, U7b/U7c for the
       op calls) and the load agreeing on the tree's defined answer
       ([VGTree.load_some_lazy], [3 <= N]);
    4. the verdict of that path ([ValueDriverNos], at the [VALUE_ENGINE]
       [ValueLazyD.LazyValueMD], whose [unfold1] is [vunfold1_d] with its
       four clauses proved in [VGUnfold1D]): [NL.template_direct_verdict_nos].
    No hypothesis beyond the fuelled verdicts' Section context. *)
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
  ValueTreeEngine ValueTreeOps ValueLazyD ValueDriverNos TemplateSyntacticShortcut VGInstance ValueDirectModel.
From Partial Require Import Partial.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import ValueCall ValueTreeEngine ValueTreeOps.

Lemma hasdef_ret_inv {X} (a b : X) : p_ret a ↦ b -> a = b.
Proof. intros [hd hv]. exact (hv hd). Qed.

(** ** The op table agrees with the lazy ops ([TLD] = the block over [LazyValueOperationsD]) *)

Module TLD := ValueDriverTreeEq.TLD.

Lemma lazy_ops_agree N (P' : VGInstance.vprog) : 3 <= N -> VGInstance.vp_fuel P' = N -> VGInstance.vp_delta P' = false ->
  TLD.ops_agree ebody otree strip_lazy N P'.
Proof.
  intros HN HF HD.
  assert (Htop : forall F mr G c env, PartialLazyFuel.f_top ebody ebot N N (Cev F mr (Eeval G c env [])) =
                   ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (VGInstance.vp_fuel P') G c env [])
    by (intros; rw HF; apply top_eval).
  assert (Htop_dc : forall h, PartialLazyFuel.f_top ebody ebot N N (Cdc (VGInstance.vp_decls P') (VGInstance.vp_P P')
      (VGInstance.vF P') (LazyFront.lp_mr (VGInstance.vp_P P')) (VGInstance.vp_G P') (DQentry h)) =
    ValueDeclCache.mk_entry (VGInstance.vp_decls P') (VGInstance.vp_P P') (VGDecl.dsusp P') h)
    by (intros; rw (top_dc_entry _ _ _ _ _ _ _ HN); subst N; reflexivity).
  constructor.
  - intros r d env t. exact (interp_pinject P' _ r Htop d env t).
  - intros r rf j d env. exact (interp_pdinject P' _ r Htop Htop_dc rf j d env).
  - intros r w. exact (interp_pview P' _ r Htop w).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros w. exact (pdecl_of_eq P' w).
  - intros rf. exact (ptele_eq P' rf).
  - reflexivity.
  - intros n v. exact (VGTree.whnf_fuel_lazy ebody (fun _ _ => eq_refl) N n P' v HF).
  - intros n v vs. exact (VGTree.apply_fuel_lazy ILLazyTree.ev_body ebody (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
      ebody_apply N n P' v vs).
  - intros n v. exact (VGTree.unfold1_fuel_lazy ILLazyTree.ev_body ebody (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ => eq_refl) (fun _ _ => eq_refl) ebody_eval ebody_apply N n P' v HD HF).
  - intros n K h. exact (VGTree.plug_fuel_lazy ILLazyTree.ev_body ebody (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
      ebody_eval ebody_apply N n P' K h).
Qed.

(** The [dinject] field alone, at either instance (WP-urp-u7f4: no [vp_delta] premise). *)
Lemma dinject_agree N (P' : VGInstance.vprog) : 3 <= N -> VGInstance.vp_fuel P' = N ->
  forall r rf j d env, PartialLazyFuel.interp (PartialLazyFuel.f_top ebody ebot N N) r (pdinject_t (strip_lazy P') rf j d env) =
    VGDecl.vdinject P' rf j d env.
Proof.
  intros HN HF.
  assert (Htop : forall F mr G c env, PartialLazyFuel.f_top ebody ebot N N (Cev F mr (Eeval G c env [])) =
                   ILLazyMachine.eval F mr ILLazyMachine.gr_none ILLazyMachine.hk_none (VGInstance.vp_fuel P') G c env [])
    by (intros; rw HF; apply top_eval).
  assert (Htop_dc : forall h, PartialLazyFuel.f_top ebody ebot N N (Cdc (VGInstance.vp_decls P') (VGInstance.vp_P P')
      (VGInstance.vF P') (LazyFront.lp_mr (VGInstance.vp_P P')) (VGInstance.vp_G P') (DQentry h)) =
    ValueDeclCache.mk_entry (VGInstance.vp_decls P') (VGInstance.vp_P P') (VGDecl.dsusp P') h)
    by (intros; rw (top_dc_entry _ _ _ _ _ _ _ HN); subst N; reflexivity).
  intros r rf j d env. exact (interp_pdinject P' _ r Htop Htop_dc rf j d env).
Qed.

Lemma lazy_load_some N decls Γ ts r : 3 <= N ->
  PartialLazyFuel.f_fuel ebody ebot N N (Cload false decls Γ ts) = Some r ->
  option_map (fun p => (strip_lazy (fst p), snd p)) (ValueDriverTreeEq.LazyValueOperationsD.load N decls Γ ts) = Some r.
Proof.
  exact (VGTree.load_some_lazy ebody (fun _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl)
    ebody_eval ebody_geval N false decls Γ ts r).
Qed.

(** The load at either instance (WP-urp-u7f4). *)
Lemma load_some_any N delta decls Γ ts r : 3 <= N ->
  PartialLazyFuel.f_fuel ebody ebot N N (Cload delta decls Γ ts) = Some r ->
  option_map (fun p => (strip_lazy (fst p), snd p)) (VGInstance.vload delta N decls Γ ts) = Some r.
Proof.
  exact (VGTree.load_some_lazy ebody (fun _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ => eq_refl)
    ebody_eval ebody_geval N delta decls Γ ts r).
Qed.

Lemma lazy_load_prog N decls Γ ts P' vs : 3 <= N ->
  ValueDriverTreeEq.LazyValueOperationsD.load N decls Γ ts = Some (P', vs) -> TLD.ops_agree ebody otree strip_lazy N P'.
Proof.
  intros HN E. destruct (VGInstance.vload_inv false N decls Γ ts P' vs E) as (P0 & _ & -> & _).
  apply lazy_ops_agree; [exact HN|reflexivity|reflexivity].
Qed.

(** ** The verdict machinery at [LazyValueMD] *)

Module NL := ValueDriverNos.ValueDriverNos ValueLazyD.LazyValueMD.

Lemma nos_lazy_eq : NL.value_compare_nos = TLD.value_compare_nos.
Proof. reflexivity. Qed.

(** ** The transfer and the verdict *)

Section Verdict.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations).
Local Abbreviation universes := (template_universes Σ).

Theorem template_direct_verdict_pw_lazy oracle {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare_pw false oracle declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some answer) :
 template_verdict Σ Γ A t u answer.
Proof.
 unfold value_compare_pw in computed.
 destruct (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.template_syntax_equal_s (trans t) (trans u)) eqn:Es.
 { apply hasdef_ret_inv in computed. injection computed as <-. split; [intros _|reflexivity].
   destruct (TemplateSyntacticShortcut.TemplateSyntacticComparisonS.syntax_equal_s_fuel _ _ Es) as [n0 Hn0].
   exact (template_syntactic_sound wfΣ hInj hNorm n0 Γ t u (Hn0 n0 (le_n _)) A A left right). }
 destruct (Sort.is_sprop s) eqn:irrelevant.
 { apply hasdef_ret_inv in computed. injection computed as <-. split; [intros _|reflexivity].
   sq. apply cumul_PI; [exact left|exact right|].
   exists s. split; [exact sorted|]. destruct s; try discriminate irrelevant; reflexivity. }
 set (goals := ValueDriverTree.value_goals (trans_local Γ) (trans A) (trans t) (trans u)) in computed.
 destruct (PartialLazyFuel.pfix_fast_bind_fuel ebody ebot ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast (Cload false declarations (trans_local Γ) goals) _
   (fun N r => match r with
      | Some (P, vA :: vt :: vu :: hyps) =>
          PartialLazyFuel.f_fuel ebody ebot N N (Cdr universes oracle true P (Dcompare hyps vA s vt vu))
      | _ => None end) _ computed) as [N0 HN0].
 { intros v Hv. destruct v as [[P vs]|]; [destruct vs as [|vA [|vt [|vu hyps]]]|];
     try (apply hasdef_ret_inv in Hv; discriminate Hv).
   destruct (PartialLazyFuel.pfix_fast_fuel_exact ebody ebot ValueTreeEngine.ev_sel ValueTreeEngine.ev_fast _ _ Hv) as [N1 HN1].
   exists N1. intros N HN. apply HN1; assumption. }
 set (N := Nat.max N0 3).
 specialize (HN0 N (Nat.le_max_l _ _)).
 assert (Etf : ValueDriverTree.value_compare_tnos ebody false N declarations universes oracle (trans_local Γ) (trans A) s
                 (trans t) (trans u) = Some answer).
 { unfold ValueDriverTree.value_compare_tnos. rw irrelevant. exact HN0. }
 pose proof (TLD.value_compare_tnos_some ebody otree strip_lazy N false declarations universes oracle (trans_local Γ) (trans A) s
   (trans t) (trans u) (fun _ _ _ _ _ => eq_refl)
   (fun r => lazy_load_some N declarations (trans_local Γ) _ r (Nat.le_max_r _ _))
   (fun P' vs => lazy_load_prog N declarations (trans_local Γ) _ P' vs (Nat.le_max_r _ _)) answer Etf) as Enos.
 rewrite <- nos_lazy_eq in Enos.
 exact (NL.template_direct_verdict_nos wfΣ hInj hNorm hComparison translated oracle N sorted left right Enos).
Qed.

(** The fuel-free lazy engine at [kernel_oracle]: U3's [partial_comparator]. *)
Theorem template_direct_verdict_p_lazy {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : value_compare_p_lazy declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some answer) :
 template_verdict Σ Γ A t u answer.
Proof. exact (template_direct_verdict_pw_lazy ValueDirectModel.kernel_oracle sorted left right computed). Qed.
End Verdict.

(** The sound half of U3's [partial_engine_verdicts] (quantifiers and
    hypotheses as there; definedness is WP-U7f's). *)
Theorem lazy_partial_sound {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect}
  (Σ : global_env_ext) (wfΣ : wf Σ) (hInj : Property1 Σ) {hH : LazyHeads Σ} (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (declarations : Ast.Env.global_declarations)
  (translated : StagedAgree.env_agree Σ.1.(PCUICEnvironment.declarations) declarations) :
  forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
  forall result, value_compare_p_lazy declarations (template_universes Σ) (trans_local Γ) (trans A) s (trans t) (trans u) ↦ result ->
  forall answer, result = Some answer -> template_verdict Σ Γ A t u answer.
Proof.
  intros Γ A s t u sorted left right result computed answer ->.
  exact (template_direct_verdict_p_lazy wfΣ hInj hNorm hComparison translated sorted left right computed).
Qed.
