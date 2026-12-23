(* Distributed under the terms of the MIT license. *)
(** Transport of typing and conversion along a chain of declaration types.

    Split from [PCUICNormalSound] so that [PCUICNormalInjectivity] can use it
    (Prop <= Type, design (C'): the codomains of two products whose lifts
    moved out are compared in one binder context).  Nothing here depends on
    the injectivity statements. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp
  PCUICConversionBoundary PCUICContextConversionTyp PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICProofSubstitution
  PCUICInstTyp PCUICInstDef PCUICLiftSubst PCUICSigmaCalculus
  PCUICWeakeningTyp PCUICCtxInst PCUICAnnotatedProjection
  PCUICProjectionConversion PCUICRenameDef PCUICRenameTyp
  PCUICAnnotatedBeta PCUICSubstCongr
  PCUICContextSubst PCUICSubslet PCUICCaseInstantiation PCUICIrrelevantIota
  PCUICTelescopeWf PCUICAnnotatedSpine PCUICGuardObligations PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalFormEquality.
From Stdlib Require Import ssreflect ssrbool.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Chains weaken: each step weakens, and the sortings of the lift steps
    weaken to the same sorts. *)
Lemma chain_weakening {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Γ' Γ'' X Z} :
  wf_local Σ (Γ ,,, Γ'') ->
  Chain Σ (Γ ,,, Γ') X Z ->
  Chain Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ')
    (lift #|Γ''| #|Γ'| X) (lift #|Γ''| #|Γ'| Z).
Proof.
  intros hw ch.
  induction ch as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists s.
    exact (weakening_convSpec0 (wfΣ := wfΣ) hw
      (typing_closed_context (conv_typing wfΣ _  _ _ _ st).1) st).
  - pose proof (weakening_typing (wfΣ := wfΣ) hw h) as h'. cbn [lift] in h'.
    cbn [lift] in IH. exact (chain_raise h' w l IH).
  - pose proof (weakening_typing (wfΣ := wfΣ) hw h) as h'. cbn [lift] in h'.
    cbn [lift]. exact (chain_lower h' w l IH).
Qed.

Lemma chain_weakening_0 {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Γ' X Z} :
  wf_local Σ (Γ ,,, Γ') ->
  Chain Σ Γ X Z ->
  Chain Σ (Γ ,,, Γ') (lift0 #|Γ'| X) (lift0 #|Γ'| Z).
Proof.
  intros hw ch.
  induction ch as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists s.
    exact (weakening_convSpec0_0 (wfΣ := wfΣ) hw
      (typing_closed_context (conv_typing wfΣ _  _ _ _ st).1) st).
  - pose proof (weakening Σ Γ Γ' _ _ wfΣ hw h) as h'. cbn [lift] in h'.
    cbn [lift] in IH. exact (chain_raise h' w l IH).
  - pose proof (weakening Σ Γ Γ' _ _ wfΣ hw h) as h'. cbn [lift] in h'.
    cbn [lift]. exact (chain_lower h' w l IH).
Qed.

(** Contexts whose declarations differ by a chain (vass) or a conversion
    are related by a transport of well-formedness, typing and conversion
    that also holds under any extension [Θ].  Domains compared up to lifts
    (ruling of note 37) need the chain case. *)
Lemma normal_chain_swap_ids {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Θ na na' s s' A A'} :
  wf_local Σ (Γ ,, vass na s A ,,, Θ) -> Chain Σ Γ A A' ->
  Σ ⨾ (Γ ,, vass na s A ,,, Θ) ⊢s ids : (Γ ,, vass na' s' A' ,,, Θ).
Proof.
  intros hw ch.
  assert (hsame : forall x decl, x <> #|Θ| ->
    nth_error (Γ ,, vass na' s' A' ,,, Θ) x = Some decl ->
    nth_error (Γ ,, vass na s A ,,, Θ) x = Some decl).
  { intros x decl hne hn. destruct (Nat.lt_ge_cases x #|Θ|) as [lt|ge].
    - unfold app_context in *. rw (nth_error_app1 _ _ lt) in hn. rw (nth_error_app1 _ _ lt). exact hn.
    - unfold app_context in *. rw (nth_error_app2 _ _ ge) in hn. rw (nth_error_app2 _ _ ge).
      destruct (x - #|Θ|) eqn:e; [lia|exact hn]. }
  split.
  - intros x decl hn. rw subst_ids.
    destruct (Nat.eq_dec x #|Θ|) as [->|hne].
    + unfold app_context in hn. rw (nth_error_app2 _ _ (le_n _)) Nat.sub_diag in hn. cbn in hn. noconf hn.
      assert (hn0 : nth_error (Γ ,, vass na s A ,,, Θ) #|Θ| = Some (vass na s A)).
      { unfold app_context. rw (nth_error_app2 _ _ (le_n _)) Nat.sub_diag. reflexivity. }
      pose proof (type_Rel Σ _ _ _ hw hn0) as hR. cbn in hR.
      assert (hw' : wf_local Σ (Γ ,,, (Θ ++ [vass na s A]))).
      { unfold app_context. rw -app_assoc. exact hw. }
      pose proof (chain_weakening_0 wfΣ hw' ch) as ch'.
      unfold app_context in ch'. rw -app_assoc length_app Nat.add_1_r in ch'. cbn in ch'.
      exact (type_chain_with_sortings ch' (chain_target_sortings_of wfΣ ch') _ hR).
    + exact (type_Rel Σ _ _ _ hw (hsame _ _ hne hn)).
  - intros x decl hn b hb.
    destruct (Nat.eq_dec x #|Θ|) as [->|hne].
    + unfold app_context in hn. rw (nth_error_app2 _ _ (le_n _)) Nat.sub_diag in hn. cbn in hn. noconf hn. discriminate hb.
    + left. exists x, decl.
      split; [reflexivity|]. split; [exact (hsame _ _ hne hn)|]. cbn. split.
      * rw hb. f_equal. sigma. reflexivity.
      * sigma. reflexivity.
Qed.

Definition normal_ctx_transport {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext)
    (Δ Γ : context) : Type :=
  (forall Θ, wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ)) ×
  (forall Θ t T, Σ ⨾ Γ ,,, Θ ⊢ t : T -> Σ ⨾ Δ ,,, Θ ⊢ t : T) ×
  (forall Θ  t u T, Σ ⨾ Γ ,,, Θ ⊢ t ≡ u : T ->
     Σ ⨾ Δ ,,, Θ ⊢ t ≡ u : T).

Section CtxTransport.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma normal_swap_typing {Γ Θ na na' s s' A A' t T} :
  wf_local Σ (Γ ,, vass na s A ,,, Θ) -> Chain Σ Γ A A' ->
  Σ ⨾ Γ ,, vass na' s' A' ,,, Θ ⊢ t : T -> Σ ⨾ Γ ,, vass na s A ,,, Θ ⊢ t : T.
Proof.
  intros hw ch ht.
  pose proof (type_inst (wfΣ := wfΣ) hw (normal_chain_swap_ids wfΣ hw ch) ht) as h.
  now rw !subst_ids in h.
Qed.

Lemma normal_swap_conv {Γ Θ na na' s s' A A'  t u T} :
  wf_local Σ (Γ ,, vass na s A ,,, Θ) -> Chain Σ Γ A A' ->
  Σ ⨾ Γ ,, vass na' s' A' ,,, Θ ⊢ t ≡ u : T ->
  Σ ⨾ Γ ,, vass na s A ,,, Θ ⊢ t ≡ u : T.
Proof.
  intros hw ch hc.
  pose proof (typing_wf_local (conv_typing wfΣ _  _ _ _ hc).1) as hwΓ.
  pose proof (convSpec0_inst (wfΣ := wfΣ) hw (normal_chain_swap_ids wfΣ hw ch)
    (wf_local_closed_context hwΓ) hc) as h.
  now rw !subst_ids in h.
Qed.

Lemma normal_swap_wf {Γ Θ na na' s s' A A'} :
  wf_local Σ (Γ ,, vass na s A) -> Chain Σ Γ A A' ->
  wf_local Σ (Γ ,, vass na' s' A' ,,, Θ) -> wf_local Σ (Γ ,, vass na s A ,,, Θ).
Proof.
  intros hw0 ch. induction Θ as [|d Θ IH]; intros hw; [exact hw0|].
  apply All_local_env_tip in hw as [hwΘ hj].
  pose proof (IH hwΘ) as hwΘ'.
  apply All_local_env_snoc; [exact hwΘ'|].
  eapply lift_typing_impl; [exact hj|].
  intros t T ht. exact (normal_swap_typing hwΘ' ch ht).
Qed.

Lemma normal_conv_ctx_app {Δ Γ Θ} :
  conv_ctx Σ Δ Γ -> wf_local Σ (Δ ,,, Θ) -> conv_ctx Σ (Δ ,,, Θ) (Γ ,,, Θ).
Proof.
  intros hc. induction Θ as [|d Θ IH]; intros hw; [exact hc|].
  apply All_local_env_tip in hw as [hwΘ hj].
  constructor; [exact (IH hwΘ)|].
  exact (conv_decls_refl hj).
Qed.


Lemma normal_ctx_transport_refl {Γ} : normal_ctx_transport Σ Γ Γ.
Proof. split; [|split]; intros *; auto. Qed.

Lemma normal_ctx_transport_trans {Δ Ξ Γ} : normal_ctx_transport Σ Δ Ξ -> normal_ctx_transport Σ Ξ Γ -> normal_ctx_transport Σ Δ Γ.
Proof.
  intros [w1 [t1 c1]] [w2 [t2 c2]]. split; [|split]; intros *; auto.
Qed.

Lemma normal_snoc_app (Γ : context) d Θ : Γ ,, d ,,, Θ = Γ ,,, (Θ ++ [d]).
Proof. unfold app_context. now rw -app_assoc. Qed.

Lemma normal_ctx_transport_snoc {Δ Γ d} : normal_ctx_transport Σ Δ Γ -> normal_ctx_transport Σ (Δ ,, d) (Γ ,, d).
Proof.
  intros [w [t c]]. split; [|split]; intros *; rw !normal_snoc_app; auto.
Qed.

Lemma normal_ctx_transport_conv_ctx {Δ Γ} :
  conv_ctx Σ Δ Γ -> wf_local Σ Δ -> normal_ctx_transport Σ Δ Γ.
Proof.
  intros hc hwΔ0.
  assert (hw : forall Θ, wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ)).
  { induction Θ as [|d Θ IH]; intros hwΓ.
    - exact hwΔ0.
    - apply All_local_env_tip in hwΓ as [hwΘ hj].
      pose proof (IH hwΘ) as hwΘ'.
      apply All_local_env_snoc; [exact hwΘ'|].
      eapply lift_typing_impl; [exact hj|].
      intros t T ht. exact (context_conversion_typing (wfΣ := wfΣ) (normal_conv_ctx_app hc hwΘ') hwΘ' ht). }
  split; [exact hw|split]; intros *.
  - intros ht. pose proof (hw _ (typing_wf_local ht)) as hwΔ.
    exact (context_conversion_typing (wfΣ := wfΣ) (normal_conv_ctx_app hc hwΔ) hwΔ ht).
  - intros h. pose proof (hw _ (typing_wf_local (conv_typing wfΣ _  _ _ _ h).1)) as hwΔ.
    exact (context_conversion_convSpec0 (wfΣ := wfΣ) (normal_conv_ctx_app hc hwΔ) hwΔ h).
Qed.

Lemma normal_ctx_transport_vass_chain {Γ na na' s s' A A'} :
  wf_local Σ (Γ ,, vass na s A) -> Chain Σ Γ A A' ->
  normal_ctx_transport Σ (Γ ,, vass na s A) (Γ ,, vass na' s' A').
Proof.
  intros hw0 ch. split; [|split]; intros *.
  - exact (normal_swap_wf hw0 ch).
  - intros ht. exact (normal_swap_typing (normal_swap_wf hw0 ch (typing_wf_local ht)) ch ht).
  - intros h. exact (normal_swap_conv (normal_swap_wf hw0 ch (typing_wf_local (conv_typing wfΣ _  _ _ _ h).1)) ch h).
Qed.

End CtxTransport.

End AbstractPositivity.
