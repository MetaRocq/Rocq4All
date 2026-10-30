(* Distributed under the terms of the MIT license. *)
(** * ValueTreeWit.v — the witness instance of [ValueTreeTotal] (WP-U7f3c phase 2)
    [wit := VGReduct.rwit P].  The closure children (Π codomain, case
    predicate and branches, block bodies; plan §2.6 addendum 4, correction to
    addendum 2 item 3): [CL_wit] is [VGClosHolds.CL_enter] with
    [VGReduct.rwit_ired] in place of [holds_of_ired] — the application of an
    exact λ-nest closure to fresh levels has a witness that is a [red1a]-reduct
    of the BODY's witness (not merely of the β-redex). *)
From Stdlib Require Import List Arith Lia Relations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalInjectivity.
From MetaRocq.Template Require Ast TemplateBasicAst AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILDecode ILLazyMachine ILLazyDecode ILLazyInv.
From MetaRocq.Lazy Require EngineSpec LazyFront.
From MetaRocq.Lazy Require Import ValueSpec ValueOrigin ValueRep VGInstance VGOps VGView VGSteps VGInject VGClosHolds VGReduct.
From MetaRocq.Lazy Require ValueTyped ValueTypedSubst LazyReadback.
From MetaRocq.Lazy Require Red1aOrd Red1aOrdK ValueTreeMeasure ValueTreeTotal.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Import ILLazyMachine.

Section Wit.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.
Hypothesis HS : spec_env (Σ := Σ) (declarations := declarations).
Local Abbreviation lvl := (LazyFront.front_level declarations).
Local Abbreviation ts P d k t := (LazyFront.trans_at declarations (vtbd P d) lvl LazyFront.strict_policy k t).
Local Abbreviation twfnb P := (ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P))).

(** [wit] of [ValueTreeTotal]: typed. *)
Lemma rwit_typed_c P Γ v r : rwit (Σ := Σ) (declarations := declarations) P Γ v r -> Red1aOrdK.ctyped (Σ := Σ) (Γ, r).
Proof. intros h. exact (rwit_typed h). Qed.

(** The closure child (W3b-3 port to [CL_gen]): the closure is [twf_nb] (the machine is sound at
    [ired_nb], [apply_clos_sound]); the result's typed witness comes from [CL_enter] (a [vorigin],
    whose [holds] carries the [vty]); the reduct relation from [apply_clos_sound]'s run and
    [rwit_ired]. *)
Theorem CL_wit P Γ Δ Δ0 t rho Ξ s s' t0 A0 es' es b_r B_r :
  vctx_ok declarations P Γ -> assumptions Δ -> typing Σ (Γ ,,, Δ) b_r B_r ->
  Forall (vL P #|Γ|) (LazyFront.leaves_at lvl declarations #|Δ| (trans b_r)) ->
  twfnb P (Tclos t rho) -> tnest_arity t = #|Δ| -> #|Δ| <> 0 ->
  ValueTyped.vtys Σ (vp_decls P) (vtbd P) (vL P) Γ rho s Ξ -> ValueTypedSubst.csub (Σ := Σ) Γ s s' Ξ ->
  ValueTyped.code_at (vp_decls P) (vtbd P) (vL P) Γ (#|Δ0| + #|Ξ|) (tnest_body t) t0 ->
  typing Σ (Γ ,,, Ξ ,,, Δ0) t0 A0 ->
  Δ = subst_context s' 0 Δ0 -> b_r = subst s' #|Δ0| t0 ->
  LazyReadback.trbws rho = Some es' -> ILDecode.dsubst es' #|Δ| (tnest_body t) = ts P #|Γ| #|Δ| (trans b_r) ->
  ILLazyDecode.tdecs rho es -> ILDecode.dsubst es #|Δ| (tnest_body t) = ts P #|Γ| #|Δ| (trans b_r) ->
  forall n v', vapply n P (Tclos t rho) (vfresh_args P #|Γ| Δ) = Some v' ->
  exists r', rwit (Σ := Σ) (declarations := declarations) P (Γ ,,, Δ) v' r' /\ rred (Σ := Σ) (Γ ,,, Δ) b_r r'.
Proof.
  intros Hc HΔ hr HL Hw Ha Hk hs hcs hcode ht0 EΔ Eb Ees' Erb Hes Ecode n v' Hv.
  pose proof HS as (wfΣ & hInj & translated). pose proof Hc as (Ed & Er & _).
  assert (Hne : vfresh_args P #|Γ| Δ <> []).
  { intros E. apply Hk. rewrite <- (vfresh_args_length P #|Γ| Δ), E. reflexivity. }
  destruct (CL_enter HS P Γ Δ Δ0 b_r t rho Ξ s s' t0 A0 es' Hc HΔ (typing_wf_local hr) Hw Ha Hk hs hcs hcode ht0
    EΔ Eb Ees' Erb HL n B_r v' hr Hv) as [(u & hu & _)].
  destruct (holds_vwit hu) as [(r0 & B0 & h0 & _)].
  destruct (apply_clos_sound_nb n P t rho _ v' _ es Er Hw (fresh_twfnb P Γ Δ Hc)
    ltac:(rewrite vfresh_args_length; exact Ha) Hne (fresh_tdecs P Γ Δ Hc) Hes Hv) as [Hw' (U & HU & HR)].
  rewrite (fresh_code HS P Γ Δ es _ b_r Hc (ILLazyDecode.tdecs_closed _ _ Hes) Ecode) in HR.
  exact (rwit_ired_nb HS (vctx_ok_app P Γ Δ Hc HΔ) hr (fresh_leaves HS P Γ Δ b_r Hc HL) Hw'
    (sq (r0; (B0; h0))) HU HR).
Qed.

End Wit.
