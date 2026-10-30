(* Distributed under the terms of the MIT license. *)
(** * LazyEngineImpl.v — the front end's environment facts (WP-D4)

    What remains of milestone M2's assembly: [front_env] (the translated
    context is front-ready) and [EnvRawWf.env_raw_of] (WP-D2's [env_raw]
    from [wf Σ]), used by the Value*/VG* instances.  W3a-0 deleted the M2
    functor [LazyEngineImpl] / [LazyEngineM] (with [reduce_origin_proof],
    over the untyped origin chain [LazyEngineTyped.reds_origin], and
    [reduce_total_proof]) and its only user [EngineDriverM]: both were off
    the final-theorem path. *)

From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILDecode ILLazyInv.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.Lazy Require Import TemplateRed Normalization.
From MetaRocq.Lazy Require LazyFront LazyEngine LazyReflect LazyReadback LazyReadbackTrans LazyReadbackWhnf
  LazyFrontFacts LazyFrontOk LazyFrontRaw LazyFrontWf LazyEngineProofs LazyEngineFrag LazyEngineTyped.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Impl.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  {decls : Ast.Env.global_declarations}
  (translated : StagedAgree.env_agree Σ.1.(declarations) decls).

(** WP-D2's standing hypothesis (D2 run 3: from [wf Σ]). *)
Hypothesis Henv : LazyFrontRaw.env_raw decls.

Lemma front_env Γ : wf_local Σ Γ -> LazyFrontOk.env_front decls (trans_local Γ).
Proof.
  intros wfΓ. apply LazyFrontRaw.env_raw_front; [exact Henv|].
  exact (LazyFrontWf.ctx_raw_trans (LazyEngineTyped.pfrag_typed wfΣ translated) Γ wfΓ).
Qed.

End Impl.

(** ** WP-D2's environment fact, sealed. *)

Module Type ENV_RAW.
Axiom env_raw_of : forall {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {decls : Ast.Env.global_declarations},
  wf Σ -> StagedAgree.env_agree Σ.1.(declarations) decls -> LazyFrontRaw.env_raw decls.
End ENV_RAW.

(** ** The hypothesis discharged: WP-D2's [env_raw_trans] with R1
    ([pfrag_typed]) and its constructor-field half ([pfrag_cargs]). *)
Module EnvRawWf : ENV_RAW.
Definition env_raw_of {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {decls : Ast.Env.global_declarations}
  (wfΣ : wf Σ) (translated : StagedAgree.env_agree Σ.1.(declarations) decls) : LazyFrontRaw.env_raw decls :=
  let wf0 := StagedAgree.agree_prefix_wf (Σ := Σ) wfΣ translated in
  let translated0 := StagedAgree.agree_prefix_translated (Σ := Σ) translated in
  let Σ0 : global_env_ext := (StagedAgree.agree_prefix_global translated, Σ.2) in
  LazyFrontWf.env_raw_trans (Σ := Σ0) wf0 translated0
    (LazyEngineTyped.pfrag_typed (Σ := Σ0) wf0 (StagedAgree.agree_trans translated0))
    (LazyEngineTyped.pfrag_cargs (Σ := Σ0) wf0 (StagedAgree.agree_trans translated0)).
End EnvRawWf.
