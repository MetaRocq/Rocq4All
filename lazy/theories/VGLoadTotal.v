(* Distributed under the terms of the MIT license. *)
(** * VGLoadTotal.v — flag-generic copy of ValueLoadTotal.v: [load_total] for the instance's [whnf] ([VGWhnf.vwhnfc], at either δ)

    With the cofixpoints out of the value engines (W-PLAN §14) the
    instance's [whnf] is [vwhnf'] itself (no cofix-under-projection loop),
    so this is [VGSteps.load_total] read at [vwhnfc].  The chain argument
    (well-founded induction on [SN] over the loop's cofixpoint steps) went
    with the loop. *)

From Stdlib Require Import List Arith Lia Relations Transitive_Closure.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp PCUICGlobalEnv.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCaseComplete.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv ILLazySound ILLazyMono
  ILLazyTerm ILLazyTermInst.
From IL2 Require Thunk.
From MetaRocq.Lazy Require EngineSpec LazyFront LazyFrontOk LazyReflect LazyReadback LazyReadbackFacts LazyReadbackTrans
  LazyFrontFacts LazyFrontEnv LazyFrontTotal LazyEngineProofs LazyEngine LazyEngineTyped ValueDepth.
From MetaRocq.Lazy Require Import TemplateRed OriginSyntactic OriginReady OriginTyped Normalization ValueRep ValueOrigin
  Red1aMeta VGInstance VGOps.
From MetaRocq.Lazy Require VGView.
From MetaRocq.Lazy Require Import VGWhnf VGSteps.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section LoadTotal.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.

(** **VL3 for [vwhnfc].** *)
Theorem load_total_c : spec_env (Σ := Σ) (declarations := declarations) -> EngineSpec.SN Σ -> forall delta Γ ts As,
  wf_local Σ Γ -> All2 (fun t A => typing Σ Γ t A) ts As ->
  EngineSpec.request_cofree declarations (trans_local Γ) (map trans ts) ->
  exists n0, forall n, n0 <= n ->
    exists P vs, vload delta n declarations (trans_local Γ) (map trans ts) = Some (P, vs) /\
      Forall (fun v => exists v', vwhnfc n P v = Some v') vs.
Proof.
  intros HS sn delta Γ ts As wfΓ HT Hcf. exact (VGSteps.load_total HS sn delta Γ ts As wfΓ HT Hcf).
Qed.

End LoadTotal.
