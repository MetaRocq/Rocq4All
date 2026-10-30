(* Distributed under the terms of the MIT license. *)
(** * ValueHeadFixed.v — the view's head is a fixed point of [vwhnfc] *)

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

From MetaRocq.Lazy Require Import ValueWhnf ValueSteps.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Import IL ILLazyMachine.

(** ** 1. The fixpoint of a decoded blocked fixpoint *)

Lemma dsubst_fix_rel es mfix i d : nth_error mfix i = Some d -> ILRed.fd_rel_ok d = true ->
  exists mfix' d', ILDecode.dsubst es 0 (Ifix mfix i) = Ifix mfix' i /\ nth_error mfix' i = Some d' /\
    fd_rarg d' = fd_rarg d /\ ILRed.fix_rel_ok mfix' i = true.
Proof.
  intros E H. destruct d as [[[na ty] ra] b]. unfold ILDecode.dsubst. cbn [strip isubst]. do 2 eexists. split; [reflexivity|].
  rewrite !nth_error_map, E. cbn. split; [reflexivity|]. split; [reflexivity|].
  unfold ILRed.fix_rel_ok. rewrite !nth_error_map, E. cbn. eapply ILRed.fd_rel_ok_dsubst. exact H.
Qed.



(** ** 2. The head is a fixed point (C0: [vwhnfc] is the forcing, no
    cofixpoint loop; [vhead_whnf]) *)

Section Head.
Variable P : vprog.
Local Abbreviation P0 := (vp_P P).
Local Abbreviation T := (LazyFront.lp_tb P0).
Local Abbreviation ng := (LazyFront.lp_ngi P0).
Local Abbreviation twf := (ILLazyInv.twf (LazyFront.lp_F P0) (ILRed.f_delta (LazyFront.lp_F P0)) (LazyFront.lp_F P0) (LazyFront.lp_mr P0) (LazyFront.lp_glob P0)).

(** The head of a forced, well-formed fixed point of [vwhnfc] is one. *)
Lemma vhead_fixed_c_wf (EF : ILRed.f_fix (LazyFront.lp_F P0) = true) n v :
  twf v -> ILLazyInv.is_thunk v = false -> vwhnfc n P v = Some v -> vwhnfc n P (vhead_val P v) = Some (vhead_val P v).
Proof.
  intros Hw Hnt E. unfold vwhnfc in E |- *. destruct (vwhnf' n P v) as [w|]; [|discriminate].
  exact (vhead_whnf P EF n v Hw Hnt).
Qed.

End Head.

(** ** 3. The spec's [view_holds], second half, on held values *)

Section Held.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).

Theorem vhead_fixed_c n P Γ t v :
  vholds Σ declarations P Γ v t -> vwhnfc n P v = Some v -> vwhnfc n P (vhead_val P v) = Some (vhead_val P v).
Proof.
  intros Hh E.
  pose proof (ValueView.whnf_fixed_not_thunk (vwhnfc_fixed HS n P Γ t v Hh E)) as Hnt.
  pose proof (held_twf P Γ v t Hh) as Hw.
  destruct Hh as [[_ [Er _]] _].
  pose proof (F_fix P (LazyFrontFacts.fo_F _ _ _ _ (LazyEngineProofs.reduce_front_facts _ _ _ _ _ Er))) as EF.
  exact (vhead_fixed_c_wf P EF n v Hw Hnt E).
Qed.

End Held.
