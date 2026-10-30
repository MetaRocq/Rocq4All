(* Distributed under the terms of the MIT license. *)
(** * VGTypedUnfold.v — the typed unfold at the instance (W3u-b, W3-UNFOLD-PLAN §2)

    [VGUnfold1.vunf] is [ValueUnfold.unf] at the program's δ-on flags
    [lp_F], with the δ-on link table [vp_Gon] as body table and run table.
    This file proves what [VGUnfold1]'s clauses need of it:
    - [vty_Gon_at]: [vp_Gon] is typed at a context the program knows
      (the twin of [VGInstance.vty_G_at], through [vp_Gon_eq]; its
      non-block well-formedness is [VGInstance.f_gon]);
    - [unf_vty]: from a closure-typed well-formed value, [unf]'s answer
      is well formed ([ValueUnfold.unf_sound_nb] at the δ-on flags, the
      invariant moved there and back by [ktwf_flags] along [vF_nd]) and
      closure-typed at a convertible witness
      ([ValueTypedUnfold.loaded_vt_unf] at [F = Ft = lp_F],
      [dA = f_delta (vF P)]).
    Independent of [vholds]: stated on [vtwf] and [ValueTyped.vty]. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From IL2 Require IL ILRed ILMachine ILLazyMachine ILLazyDecode ILLazyInv ILLazySound.
From MetaRocq.Lazy Require LazyFront LazyFrontFacts LazyEngine StagedAgree ValueUnfold.
From MetaRocq.Lazy Require Import LazyGuard ValueOrigin VGInstance.
From MetaRocq.Lazy Require ValueTyped ValueTypedMain ValueTypedInst ValueTypedUnfold.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TypedUnfold.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.

Local Abbreviation ctx_ok := (vctx_ok declarations).

(** The δ-on link table at a context the program knows is typed
    ([ValueTypedInst.loaded_vt_tlink] at [lp_F]; [vctx_ok]'s [Δ] has no
    bodies). *)
Lemma vty_Gon_at : spec_env (Σ := Σ) (declarations := declarations) -> forall P Γ, ctx_ok P Γ -> wf_local Σ Γ ->
  ∥ ValueTypedMain.gtyped_at (Σ := Σ) (vp_decls P) (vtbd P) (vL P) Γ (vp_Gon P) ∥.
Proof.
  intros (wfΣ & hInj & translated) P Γ (Ed & Er & Γ0 & Δ & EΓ & Ec & HΔ) wfΓ.
  rewrite Ed in Er.
  pose proof (f_FF P Er) as FF.
  constructor. subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0. rewrite (vp_Gon_eq P).
  revert FF. rewrite <- Ed.
  destruct P as [P0 d c fu g dl Gon HGon G HG dc Hdc]; cbn [vF vp_decls vp_ctx vp_P vp_fuel vp_goal vp_G vp_delta] in *. subst d c.
  intros FF. unfold vlink.
  apply (ValueTypedInst.loaded_vt_tlink wfΣ hInj translated fu Γ0 g P0 Er wfΓ0
    (LazyFront.lp_F P0) (ILRed.f_delta (LazyFront.lp_F P0)) (LazyFront.lp_F P0) (LazyFront.lp_glob P0)
    (fun g0 h => h) (fun g0 h => h) (fun t u h => h) (fun g0 h => h) Δ (LazyFront.lp_ng P0) fu
    (proj1 (ValueTypedInst.assumptions_Forall_nobody Δ) HΔ)).
  intros g0 _ Hd0. exact (LazyFrontFacts.fo_gcode_ok _ _ _ _ FF g0 Hd0).
Qed.

(** The typed unfold: [VGUnfold1.vunf] (unfolded) on a closure-typed
    well-formed value answers a well-formed value, closure-typed at a
    witness convertible to the old one. *)
(** NF-PERF D: what the typed unfold needs of its deep step (the lazy
    instance's δ loop, [VGUnfold1.vul_vty]): well-formedness and the type
    kept, at a convertible witness. *)
Definition dp_vty (P : vprog) (Γ : context) (dp : ILLazyMachine.tvalue -> ILLazyMachine.tvalue) : Prop :=
  forall y r B, vtwf P y -> ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ y r B -> dp y <> ILLazyMachine.Tbot ->
    vtwf P (dp y) /\
    ∥ ∑ r', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ (dp y) r' B × cumulSpec0 typing Σ Γ Conv r r' B ∥.

Lemma unf_vty : spec_env (Σ := Σ) (declarations := declarations) -> forall dp n P Γ v r B w,
  ctx_ok P Γ -> wf_local Σ Γ -> dp_vty P Γ dp ->
  (forall y Y, ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) y ->
    ILLazyDecode.tdec y Y -> dp y <> ILLazyMachine.Tbot ->
    ILLazyInv.twf_nb (vF P) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) (dp y) /\
    exists U, ILLazyDecode.tdec (dp y) U /\ ILRed.ired_nb (LazyFront.lp_rd (vp_P P)) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) Y U) ->
  vtwf P v -> ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ v r B ->
  ValueUnfold.unf (LazyFront.lp_F (vp_P P)) (LazyFront.lp_F (vp_P P)) (LazyFront.lp_mr (vp_P P)) (vp_Gon P) dp
    n (vp_Gon P) v = Some w -> w <> ILLazyMachine.Tbot ->
  vtwf P w /\
  ∥ ∑ r', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ w r' B × cumulSpec0 typing Σ Γ Conv r r' B ∥.
Proof.
  intros HS dp n P Γ v r B w Hc wfΓ Hdpt Hdp Hw h E Hne.
  destruct (vty_Gon_at HS P Γ Hc wfΓ) as [hGt].
  pose proof HS as (wfΣ & hInj & translated).
  pose proof Hc as (Ed & Er & Γ0 & Δ & EΓ & Ec & _).
  pose proof (f_gon P Er) as HG.
  assert (Hw' : ILLazyInv.twf_nb (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
                  (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) v).
  { exact (ktwf_flags _ _ _ _ _ _ _ (vF_nd P) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) v Hw). }
  assert (Hdp' : forall y Y, ILLazyInv.twf_nb (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
                  (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) y -> ILLazyDecode.tdec y Y -> dp y <> ILLazyMachine.Tbot ->
    ILLazyInv.twf_nb (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
                  (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) (dp y) /\
    exists U, ILLazyDecode.tdec (dp y) U /\ ILRed.ired_nb (ILMachine.mr_rd (LazyFront.lp_mr (vp_P P))) (LazyFront.lp_glob (vp_P P)) (LazyFront.lp_F (vp_P P)) Y U).
  { intros y Y Hy HY Hny.
    destruct (Hdp y Y (ktwf_flags _ _ _ _ _ _ _ (eq_sym (vF_nd P)) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) y Hy) HY Hny) as (Hy2 & HU).
    rewrite <- (f_mr P Er) in HU.
    split; [|exact HU]. exact (ktwf_flags _ _ _ _ _ _ _ (vF_nd P) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) _ Hy2). }
  assert (Hdpt' : forall y t A, ILLazyInv.twf_nb (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
                  (LazyFront.lp_mr (vp_P P)) (LazyFront.lp_glob (vp_P P)) y ->
      ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ y t A -> dp y <> ILLazyMachine.Tbot ->
      ∥ ∑ t', ValueTyped.vty Σ (vp_decls P) (vtbd P) (vL P) Γ (dp y) t' A × cumulSpec0 typing Σ Γ Conv t t' A ∥).
  { intros y t A Hy hy Hny.
    exact (proj2 (Hdpt y t A (ktwf_flags _ _ _ _ _ _ _ (eq_sym (vF_nd P)) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) y Hy) hy Hny)). }
  split.
  - destruct (ValueUnfold.unf_sound_nb (ILMachine.mr_rd (LazyFront.lp_mr (vp_P P))) (LazyFront.lp_glob (vp_P P))
      (LazyFront.lp_F (vp_P P)) (LazyFront.lp_F (vp_P P)) (ILRed.f_delta (vF P)) (LazyFront.lp_F (vp_P P))
      (LazyFront.lp_mr (vp_P P)) (vp_Gon P) eq_refl (fun t u h => h) dp
      (ValueUnfold.gtab_bt_ok_nb _ _ _ _ _ _ _ HG) Hdp' n (vp_Gon P) v _ w HG Hw'
      (ValueTyped.vty_tdec wfΣ h) E Hne) as (Hw1 & _).
    exact (ktwf_flags _ _ _ _ _ _ _ (eq_sym (vF_nd P)) (fun g h => h) (fun g h => h) _ _ (fun t u h => h) w Hw1).
  - rewrite Ed in Er. subst Γ. pose proof (wf_local_app_l _ _ _ wfΓ) as wfΓ0.
    revert Hw' h E Hne hGt HG Hdp' Hdpt'.
    destruct P as [P0 d c fu g dl Gon HGon G HG0 dc Hdc]; cbn [vF vp_decls vp_ctx vp_P vp_fuel vp_goal vp_G vp_Gon vp_delta] in *.
    subst d c. intros Hw' h E Hne hGt HG Hdp' Hdpt'.
    exact (ValueTypedUnfold.loaded_vt_unf wfΣ hInj translated fu Γ0 g P0 Er wfΓ0
      (LazyFront.lp_F P0) _ (LazyFront.lp_F P0) (LazyFront.lp_glob P0) (fun g0 h => h) (fun t u h => h)
      (Γ0 ,,, Δ) dp n Gon v r B w Hdpt' Hdp' HG hGt Hw' h E Hne).
Qed.

End TypedUnfold.
