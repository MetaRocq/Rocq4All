(* Distributed under the terms of the MIT license. *)
(** * Red1aCtx.v — M-c: the context of the invariant's reduction

    [red1a] does not transport along context conversion: a δ step of a
    let-bound variable produces the let body of THE context, and two
    convertible contexts (the loaded context [Γ0] and another [Γ0'] with
    the same erasure, as two [ctx_ok] contexts of one program may be)
    have different annotated bodies.  So the instance's invariant carries
    the context of its witness reduction existentially ([Γr], with
    [conv_ctx Σ Γ Γr]; [ValueInstance.rep_c]), and what consumers read at
    [Γ] is moved there by [context_conversion_typing] /
    [context_conversion_cumulSpec0] (`PCUICContextConversionTyp.v`).

    This file: the context facts that needs.
    - [conv_ctx_length]; [conv_ctx_app_same]: an extension of both sides
      by one context (the [Conv] analogue of
      [context_cumulativity_wf_local]); [conv_ctx_trans'] / [conv_ctx_sym]
      are Rocq4All's.
    - [whnf_s_conv_ctx]: [whnf_s] reads its context only through which
      declarations have bodies, which conversion keeps. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Lazy Require EngineSpec.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICGuardSpecification.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Ctx.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma conv_ctx_length {Γ Γ'} : conv_ctx Σ Γ Γ' -> #|Γ| = #|Γ'|.
Proof. intros h. exact (All2_fold_length h). Qed.

(** The same declarations pushed on two convertible contexts. *)
Lemma conv_ctx_app_r {Γ Γ' Ξ} :
  conv_ctx Σ Γ' Γ -> wf_local Σ Γ' -> wf_local Σ (Γ ,,, Ξ) ->
  wf_local Σ (Γ' ,,, Ξ) × conv_ctx Σ (Γ' ,,, Ξ) (Γ ,,, Ξ).
Proof using gcc wfΣ.
  intros h w wΞ.
  eapply All_local_env_app_inv in wΞ as [_ wΞ].
  induction Ξ as [|d Ξ ih] in wΞ |- *.
  - split; [exact w|exact h].
  - apply All_local_rel_tip in wΞ as [wΞ hj].
    destruct (ih wΞ) as [w' h'].
    assert (hj' : lift_typing0 (typing Σ (Γ' ,,, Ξ)) (j_decl_s d (Some d.(decl_sort)))).
    { eapply lift_typing_impl; [exact hj|].
      intros t T ht. exact (context_conversion_typing (wfΣ := wfΣ) h' w' ht). }
    split.
    + exact (All_local_env_snoc w' hj').
    + constructor; [exact h'|exact (cumul_pb_decls_refl hj')].
Qed.

(** The form the invariant uses: [Γ] converts to the witness context [Γr]. *)
Lemma conv_ctx_app_same {Γ Γr Δ} :
  conv_ctx Σ Γ Γr -> wf_local Σ Γ -> wf_local Σ Γr -> wf_local Σ (Γ ,,, Δ) ->
  wf_local Σ (Γr ,,, Δ) × conv_ctx Σ (Γ ,,, Δ) (Γr ,,, Δ).
Proof using gcc wfΣ.
  intros h w wr wx.
  pose proof (conv_ctx_sym (wfΣ := wfΣ) w wr h) as hs.
  destruct (conv_ctx_app_r hs wr wx) as [wrx hx].
  split; [exact wrx|]. exact (conv_ctx_sym (wfΣ := wfΣ) wrx wx hx).
Qed.

End Ctx.

(** ** [whnf_s] reads only which declarations have bodies *)

Definition has_body (d : context_decl) : bool := match d.(decl_body) with Some _ => true | None => false end.

Lemma conv_ctx_bodies {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext} {Γ Γ'} : conv_ctx Σ Γ Γ' ->
  forall i, option_map has_body (nth_error Γ i) = option_map has_body (nth_error Γ' i).
Proof.
  induction 1 as [|Δ Δ' d d' h ih hd]; intros i; [reflexivity|].
  destruct i as [|i]; cbn; [|exact (ih i)].
  destruct hd; reflexivity.
Qed.

Section Whnf.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : LazyGuardCorrect} {Σ : global_env_ext}.

Lemma body_none_transport {Γ Γ' i} :
  (forall i, option_map has_body (nth_error Γ i) = option_map has_body (nth_error Γ' i)) ->
  option_map decl_body (nth_error Γ' i) = Some None -> option_map decl_body (nth_error Γ i) = Some None.
Proof.
  intros H e. specialize (H i).
  destruct (nth_error Γ' i) as [d'|]; cbn in e; [|discriminate]. injection e as e.
  destruct (nth_error Γ i) as [d|]; cbn in H |- *; [|discriminate]. injection H as H.
  unfold has_body in H. rewrite e in H. destruct (decl_body d); [discriminate|reflexivity].
Qed.

Lemma whne_s_bodies {Γ Γ' t} :
  (forall i, option_map has_body (nth_error Γ i) = option_map has_body (nth_error Γ' i)) ->
  EngineSpec.whne_s Σ Γ' t -> EngineSpec.whne_s Σ Γ t.
Proof.
  intros H ne. induction ne.
  - apply EngineSpec.ws_rel. exact (body_none_transport H e).
  - eapply EngineSpec.ws_const; eassumption.
  - apply EngineSpec.ws_app; assumption.
  - eapply EngineSpec.ws_case; eassumption.
  - eapply EngineSpec.ws_case_irrel; eassumption.
  - apply EngineSpec.ws_proj; assumption.
  - apply EngineSpec.ws_proj_cofix.
  - apply EngineSpec.ws_fix_undef; assumption.
  - eapply EngineSpec.ws_fix_short; eassumption.
  - eapply EngineSpec.ws_fix_stuck; eassumption.
  - eapply EngineSpec.ws_fix_irrel; eassumption.
Qed.

Lemma whnf_s_bodies {Γ Γ' t} :
  (forall i, option_map has_body (nth_error Γ i) = option_map has_body (nth_error Γ' i)) ->
  EngineSpec.whnf_s Σ Γ' t -> EngineSpec.whnf_s Σ Γ t.
Proof.
  intros H nf. destruct nf.
  - apply EngineSpec.wf_ne; exact (whne_s_bodies H w).
  - apply EngineSpec.wf_sort.
  - apply EngineSpec.wf_prod.
  - apply EngineSpec.wf_lambda.
  - apply EngineSpec.wf_ind.
  - apply EngineSpec.wf_construct.
  - apply EngineSpec.wf_cofix.
  - apply EngineSpec.wf_cofix_app.
Qed.

Lemma whnf_s_conv_ctx {Γ Γ' t} : conv_ctx Σ Γ Γ' -> EngineSpec.whnf_s Σ Γ' t -> EngineSpec.whnf_s Σ Γ t.
Proof. intros h. apply whnf_s_bodies. exact (conv_ctx_bodies h). Qed.

End Whnf.
