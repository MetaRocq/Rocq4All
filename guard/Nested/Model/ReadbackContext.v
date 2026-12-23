(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICLiftSubst PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICWeakeningTyp
  PCUICInstTyp PCUICInstDef PCUICSigmaCalculus PCUICConversionChain PCUICGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICChainCollapse
  PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness
  TemplateConversionSplitTypes TemplateConversionVerdicts.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SetModel Require Import ReadbackCache ReplayCases NestedReadback.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
Import TemplateConversionContexts.
Set Default Goal Selector "!".

Module ReadbackContext.
Module E := Ast.Env.
Module N := NestedReadback.

(** Read local declarations as assumptions. Their types must erase to
    exactly the types in the input, in the same order. Ignoring let bodies
    makes the validation independent of those definitions. *)
Fixpoint matches (ctx : E.context) (Δ : context) :=
  match ctx, Δ with
  | [], [] => true
  | d :: ctx, mkdecl _ None A _ :: Δ =>
    eqb_template_term d.(TemplateBasicAst.decl_type) (trans A) && matches ctx Δ
  | _, _ => false
  end.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  {pc : PositivityCriterion} {pst : PositivityStable}.
Context {Σ : global_env_ext} (well : wf Σ).

Lemma only_assumptions ctx Δ : matches ctx Δ = true ->
  forall n e, nth_error Δ n = Some e -> decl_body e = None.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in ctx |- *;
    destruct ctx; try discriminate.
  - intros _ [|n] e; discriminate.
  - intros [_ tail]%andb_prop [|n] e sel.
    + now injection sel as <-.
    + exact (ih ctx tail n e sel).
Qed.

Lemma extend_ids Γ Δ d na s A ctx :
  matches ctx Δ = true ->
  wf_local Σ (d :: Γ) ->
  Σ ⨾ Γ ⊢s ids : Δ ->
  Chain Σ Γ d.(decl_type) A ->
  Σ ⨾ (d :: Γ) ⊢s ids : (vass na s A :: Δ).
Proof.
  intros same wfΓ [typed _] chain. split.
  - intros [|n] e sel; rewrite subst_ids.
    + injection sel as <-.
      exact (chain_retype well (chain_weakening_0 well (Γ' := [d]) wfΓ chain)
        (type_Rel Σ _ 0 d wfΓ eq_refl)).
    + specialize (typed n e sel). rewrite subst_ids in typed.
      rewrite simpl_lift0.
      exact (weakening Σ Γ [d] _ _ well wfΓ typed).
  - intros [|n] e sel b body.
    + injection sel as <-. discriminate.
    + rewrite (only_assumptions ctx Δ same n e sel) in body. discriminate.
Qed.


(** [ids] maps every reconstructed binder to the variable at the same
    position in the actual context. The sorts may differ because the
    Template translation forgets lifts. *)
Lemma context_ids (kernel : direct_kernel_assumptions) (cache : global_env)
    (agree : lookup_agree cache Σ.1) Γ Δ :
  wf_local Σ Γ -> wf_local (cache,Σ.2) Δ ->
  matches (trans_local Γ) Δ = true ->
  ∥ Σ ⨾ Γ ⊢s ids : Δ ∥.
Proof.
  induction Δ as [|[na [b|] A s] Δ ih] in Γ |- *;
    destruct Γ as [|d Γ]; intros local checked same; try discriminate.
  - apply sq. split; intros [|n] e; discriminate.
  - apply andb_prop in same as [head tail].
    destruct (All_local_env_tip local) as [wfΓ [_ [l [ty _]]]].
    destruct (All_local_env_tip checked) as [wfΔ [_ [k [other _]]]].
    destruct (ih Γ wfΓ wfΔ tail) as [sub].
    pose proof (weakening_env_typing_lookup _ _ _ _ other _ agree) as lifted.
    assert (typed : Σ ⨾ Δ ⊢ A : tSort k) by (destruct Σ; exact lifted).
    pose proof (type_inst (wfΣ := well) wfΓ sub typed) as moved.
    rewrite !subst_ids in moved.
    change (eqb_template_term (trans d.(decl_type)) (trans A) = true) in head.
    destruct (eqb_template_term_spec (trans d.(decl_type)) (trans A))
      as [erased|bad]; [|discriminate].
    destruct (kernel_injectivity kernel Σ well) as [inj].
    destruct (kernel_normalization kernel Σ well) as [norm].
    destruct (kernel_comparison kernel Σ well) as [cmp].
    apply sq. refine (extend_ids Γ Δ d na s A _ tail local sub _).
    refine (TemplateConversionTwoContextsShortcuts.erased_type_chain well inj
      (comparison_neutral_injectivity cmp) norm cmp _ ty moved).
    exact (TemplateConversionErasureCoherence.template_erasure_agreement
      well inj norm _ _ _ _ _ _ erased ty moved).
Qed.

End Sound.

Section Guard.
Context {cf : checker_flags} {gc : GuardChecker}.
Variable decide : global_env_ext -> context -> mfixpoint -> bool.

Definition validate (Σ : global_env_ext) (ctx : E.context) raw :=
  let Δ := ReadbackCache.fields Σ ctx in
  matches ctx Δ && ReplayCases.extend Σ [] Δ && N.validate Σ (decide Σ) Δ raw.

Context {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} {pst : PositivityStable}.
Hypothesis sound : forall Σ Γ mf, decide Σ Γ mf = true -> fix_guard Σ Γ mf.
Hypothesis kernel : direct_kernel_assumptions.

Lemma validate_sound (Σ : global_env_ext) cache Γ raw :
  lookup_agree cache Σ.1 -> wf Σ -> wf_local Σ Γ ->
  validate (cache,Σ.2) (trans_local Γ) raw = true ->
  ∥ ∑ out : mfixpoint, ProofProduct
    (map template_erased_definition out = raw)
    (forall n d, nth_error out n = Some d -> Σ ⨾ Γ ⊢ tFix out n : d.(dtype)) ∥.
Proof.
  intros agree well local. unfold validate.
  set (Δ := ReadbackCache.fields _ _).
  intros [[same checked]%andb_prop valid]%andb_prop.
  pose proof (ReplayCases.extend_sound _ [] Δ ltac:(constructor) checked) as wfΔ.
  rewrite app_context_nil_l in wfΔ.
  destruct (context_ids well kernel cache agree Γ Δ local wfΔ same) as [sub].
  destruct (N.validate_sound _ _ (sound _) Δ _ wfΔ valid) as [out [erase ready]].
  apply sq. exists out. split; [exact erase|].
  intros n d sel.
  pose proof (weakening_env_typing_lookup _ _ _ _ (ready n d sel) _ agree) as lifted.
  destruct Σ as [Σ φ].
  pose proof (type_inst (wfΣ := well) local sub lifted) as typed.
  now rewrite !subst_ids in typed.
Qed.
End Guard.
End ReadbackContext.
