From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.SetModel Require Import SetTheory SetLogic.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import FreshNameInvariance.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv SupportedNestedSpec NestedMutualSyntax.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpNonUniform.
From MetaRocq.SetModel Require Import NestedMvpNpCapSyn NestedMvpNpCapSynIx NestedMvpShare NestedMvpShareIx NestedMvpBorn.
From MetaRocq.SetModel Require Import NestedMvpCompileIx NestedMvpIContainerIx NestedMvpOrigIxChecks NestedMvpBornTwinsIx NestedMvpBornNoInner.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelGenericBlockRealization ModelNestedFieldOkG ModelNestedNewInd ModelNestedIndexedRealization.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr NestedMvpXOracle ModelNestedTauNp.
From MetaRocq.SetModel Require Import ModelNestedBornBlock.
From MetaRocq.SetModel Require Import ModelNestedBornNp ModelNestedBornKbx ModelNestedBornKbxNp ModelNestedBornKbxTau ModelNestedKKBornFoldIx NestedMvpNormGenUpA NestedMvpBornBeta2 NestedMvpBornInstIx NestedMvpBornChecks NestedMvpBornIxK NestedMvpNormGen.
From MetaRocq.SetModel Require Import ModelNestedEnvCons NestedMvpNorm NestedMvpNormPass ModelNestedNormBlock NestedMvpNormPassOn NestedMvpZeta NestedMvpZetaTyping ModelNestedZetaBlock ModelNestedEnv.
From MetaRocq.SetModel Require Import ModelNestedBornOrc ModelNestedBornCaps ModelNestedBornArgs ModelNestedBetaInst ModelNestedBornCert.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenD15 ModelNestedBornWf.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.

(** * Run 144 (T4, first layer): the dependent-argument safety test of the
    gate (the widened arm of [mvp_dsafe_cvb]) is semantically sound: an
    argument accepted by it is universe closed and free of the target name
    ([tau_dsafe]), as required by [tau_dargs].  See design/R144-kargs.md. *)

Module ModelNestedBornKargs (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornWf.ModelNestedBornWf Z C.
Import FX.BX.BF.KE.KM.E. Import FX.BX.BF.KE.KM.E.TauCorr.

Section DSafe.
Context {orc : NestedMvpInfer.mvp_orc} {cf : checker_flags}.
#[local] Instance born_kargs_pst : PositivityStable := PCUICWeakeningEnvTyp.comparison_positivity_stable.

Lemma tau_dsafe_of_cvb
  (univs : ContextSet.t) (retro : Retroknowledge.t) (rest : global_declarations) (tg : kername)
  (md : mutual_inductive_body) (g0 : genv)
  {hup : NestedMvpInfer.mvp_up_sound univs.2}
  (wfr : wf (mk_global_env univs rest retro))
  (modeled0 : realized_env_model (mk_global_env univs rest retro) g0)
  (ftg : fresh_global tg rest)
  ue (hue : NestedMvpInfer.mvp_ue_ok ue (global_levels univs)) (k : NestedMvpCompile.mvp_key) a p :
  NestedMvpTarget.mvp_dsafe_argb ue rest k.1.2 a p = false ->
  mvp_dsafe_cvb ue rest k.1.2 a p = true ->
  closedu 0 a = true /\ tau_free tg 0 a = true.
Proof.
  intros h0 h.
  have hue' : NestedMvpInfer.mvp_ue_ok ue (global_ext_levels (mk_global_env univs rest retro, md.(ind_universes))).
  { destruct ue as [L|]; [|exact I]. intros l hl. apply LevelSet.union_spec. right. exact (hue l hl). }
  destruct (mvp_dsafe_cvb_typed (mk_global_env univs rest retro) md (hup := hup) wfr ue hue' k a p h0 h)
    as [hcu [_ [_ [s [_ ht]]]]].
  split; [exact hcu|].
  exact (FX.BX.BF.KE.KM.E.TauSource.tau_free_of_typing_mt univs retro rest tg g0 wfr modeled0 ftg _ _ _ ht).
Qed.
End DSafe.

End ModelNestedBornKargs.
