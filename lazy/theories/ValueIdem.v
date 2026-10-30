(* Distributed under the terms of the MIT license. *)
(** * ValueIdem.v — [whnf_idem] for the eager instance without [spec_env]

    [ValueWhnf.whnfc_idem] takes [spec_env] (through [whnfc_holds]).  Here
    the forced value being a well-formed non-thunk is read off the
    well-formedness alone ([twf], part of [vholds];
    [ILLazySound.force_val_sound]).  (The cofixpoint step's scoping,
    sections 1-4 of the earlier file, went with the step, W-PLAN §14.) *)


From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontOk LazyReflect LazyReadback LazyReadbackFacts LazyReadbackTrans
  LazyFrontFacts LazyFrontEnv LazyFrontTotal LazyEngineProofs LazyEngine ValueDepth.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueRep ValueOrigin
  Red1aMeta ValueInstance ValueOps.
From MetaRocq.Lazy Require ValueView.

Set Default Goal Selector "!".
Local Open Scope type_scope.
From MetaRocq.Lazy Require Import ValueWhnf.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Import ListNotations.
Open Scope bool_scope.

(** ** [whnf_idem] without [spec_env] *)

Theorem whnfc_idem_nohs {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations} :
  forall P Γ t n v v', vholds Σ declarations P Γ v t -> vwhnfc n P v = Some v' -> vwhnfc n P v' = Some v'.
Proof.
  intros P Γ t n v v' Hh E. destruct Hh as (Hc & Hw & _). apply (ILLazyInv.ktwf_rel _ _ _ _ _ _ (ILRed.ired_nb_ired _ _ _) _) in Hw.
  unfold vwhnfc, vwhnf', vwhnf in E.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection E as <-.
  destruct (ILLazySound.force_val_sound _ _ _ _ _ v Hw (ILLazySound.is_bot_false _ Eb)) as (Hw' & Hnt1 & _).
  pose proof (LazyEngineProofs.not_thunk _ Hnt1) as Hnt. clear Hnt1.
  revert Hw' Hnt. generalize (ILLazyMachine.force_val v) as v'. intros v' Hw' Hnt.
  assert (Ef : vwhnf' n P v' = Some v').
  { unfold vwhnf', vwhnf. destruct v'; cbn in Hnt |- *; try discriminate; try reflexivity.
    exfalso. exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw'). }
  unfold vwhnfc. exact Ef.
Qed.

(** ARCH-S: the answer is [whnf]'s answer on itself at EVERY fuel (the
    instance's [is_whnf]): [vwhnf'] reads no fuel. *)
Theorem whnfc_is_whnf_nohs {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations} :
  forall P Γ t n v v', vholds Σ declarations P Γ v t -> vwhnfc n P v = Some v' -> forall n', vwhnfc n' P v' = Some v'.
Proof.
  intros P Γ t n v v' Hh E. destruct Hh as (Hc & Hw & _). apply (ILLazyInv.ktwf_rel _ _ _ _ _ _ (ILRed.ired_nb_ired _ _ _) _) in Hw.
  unfold vwhnfc, vwhnf', vwhnf in E.
  destruct (ILLazyMachine.is_bot (ILLazyMachine.force_val v)) eqn:Eb; [discriminate|]. injection E as <-.
  destruct (ILLazySound.force_val_sound _ _ _ _ _ v Hw (ILLazySound.is_bot_false _ Eb)) as (Hw' & Hnt1 & _).
  pose proof (LazyEngineProofs.not_thunk _ Hnt1) as Hnt. clear Hnt1.
  revert Hw' Hnt. generalize (ILLazyMachine.force_val v) as v'. intros v' Hw' Hnt.
  intros n'. assert (Ef : vwhnf' n' P v' = Some v').
  { unfold vwhnf', vwhnf. destruct v'; cbn in Hnt |- *; try discriminate; try reflexivity.
    exfalso. exact (ILLazyInv.twf_not_bot _ _ _ _ _ Hw'). }
  unfold vwhnfc. exact Ef.
Qed.
