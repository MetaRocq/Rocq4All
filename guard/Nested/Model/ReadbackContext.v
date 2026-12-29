(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Lia ssreflect.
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
From MetaRocq.SetModel Require Import ReadbackCache ReplayCases NestedReadback CandidateTyping.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations.
Import TemplateConversionContexts.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec PCUICSubstCongr PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICContextSelfInstantiation.
Import TemplateConversionTranslation.
Local Open Scope sigma_scope.
Set Default Goal Selector "!".

Module ReadbackContext.
Module E := Ast.Env.
Module N := NestedReadback.

(** Simultaneously substitute all local definitions while retaining
    every binder position. Lift older entries when passing a new binder. *)
Fixpoint entries (ctx : E.context) : list Ast.term :=
  match ctx with
  | [] => []
  | d :: rest =>
    let xs := entries rest in
    let x := match d.(TemplateBasicAst.decl_body) with
      | None => Ast.tRel 0
      | Some b => Ast.lift 1 0 (Ast.subst xs 0 (Ast.lift #|xs| #|xs| b))
      end in
    x :: map (Ast.lift 1 0) xs
  end.

Definition resolve expand ctx t :=
  if (expand : bool) then
    let xs := entries ctx in Ast.subst xs 0 (Ast.lift #|xs| #|xs| t)
  else t.

Lemma instantiate xs t :
  subst0 xs (lift #|xs| #|xs| t) = t.[xs ⋅n ↑^#|xs|].
Proof.
  rw subst0_inst lift_rename rename_inst inst_assoc.
  apply inst_ext. intro i. unfold subst_compose, ren, lift_renaming.
  destruct (Nat.leb_spec #|xs| i) as [ge|lt]; cbn [inst].
  - rw (subst_consn_ge (l:=xs) (i:=#|xs| + i) (σ:=ids) ltac:(lia)).
    rw (subst_consn_ge (l:=xs) (i:=i) (σ:=↑^#|xs|) ge).
    unfold ids, shiftk, shift. cbn [Basics.compose]. f_equal. lia.
  - rw (subst_consn_lt (σ:=ids) lt) (subst_consn_lt (σ:=↑^#|xs|) lt).
    reflexivity.
Qed.

Lemma entries_spec Γ : entries (trans_local Γ) = map trans (unfolded_context_entries Γ).
Proof.
  induction Γ as [|[na [b|] A s] Γ ih]; [reflexivity| |];
    unfold trans_local in *; cbn [map];
    cbn [entries trans_decl decl_body TemplateBasicAst.decl_body option_map unfolded_context_entries];
    rw ih; cbn [map]; f_equal; try (rw !map_map; apply map_ext; intro a; apply eq_sym; apply trans_lift).
  all: try reflexivity.
  unfold lift0. rw trans_lift. f_equal.
  rw unfold_local_definitions_inst.
  rw -(unfolded_context_entries_length Γ).
  rw -instantiate. unfold subst0. rw trans_subst trans_lift length_map. reflexivity.
Qed.

Fixpoint resolved expand (ctx : E.context) : E.context :=
  match ctx with
  | [] => []
  | d :: rest =>
    TemplateBasicAst.mkdecl d.(TemplateBasicAst.decl_name) None
      (resolve expand rest d.(TemplateBasicAst.decl_type)) :: resolved expand rest
  end.

(** Read local declarations as assumptions. Their types must erase to
    exactly the selected binder types, in the same order. The second
    attempt unfolds local definitions in those types before readback. *)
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
  - intros [|n] e sel; rw subst_ids.
    + injection sel as <-.
      exact (chain_retype well (chain_weakening_0 well (Γ' := [d]) wfΓ chain)
        (type_Rel Σ _ 0 d wfΓ eq_refl)).
    + specialize (typed n e sel). rw subst_ids in typed.
      rw simpl_lift0.
      exact (weakening Σ Γ [d] _ _ well wfΓ typed).
  - intros [|n] e sel b body.
    + injection sel as <-. discriminate.
    + rw (only_assumptions ctx Δ same n e sel) in body. discriminate.
Qed.


Lemma resolve_sound Γ t s expand :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ t : tSort s ->
  ∑ a, (trans a = resolve expand (trans_local Γ) (trans t)) *
    (Σ ⨾ Γ ⊢ a : tSort s) * Chain Σ Γ t a.
Proof.
  intros local ty. destruct expand; [|exists t; exact ((eq_refl,ty),chain_nil _ _ _)].
  assert (w : wf_local Σ ([] ,,, Γ)) by (now rw app_context_nil_l).
  pose proof (unfold_local_definitions_conversion (wfΣ := well) w) as sub.
  rw app_context_nil_l in sub.
  pose proof (typing_subst_congr (wfΣ := well) ty _ _ _ _ _ sub) as cv.
  rw subst_ids in cv. cbn in cv.
  exists t.[unfold_local_definitions Γ]. split; [split|].
  - unfold resolve. rw entries_spec unfold_local_definitions_inst.
    rw -(unfolded_context_entries_length Γ).
    rw -instantiate. unfold subst0. now rw trans_subst trans_lift length_map.
  - exact (conv_typing well _ _ _ _ cv).1.
  - apply chain_sym. exact (chain_cons (s;cv) (chain_nil _ _ _)).
Qed.

(** [ids] maps every reconstructed binder to the variable at the same
    position in the actual context. The sorts may differ because the
    Template translation forgets lifts. *)
Lemma context_ids (kernel : direct_kernel_assumptions) (cache : global_env)
    (agree : lookup_agree cache Σ.1) Γ Δ expand :
  wf_local Σ Γ -> wf_local (cache,Σ.2) Δ ->
  matches (resolved expand (trans_local Γ)) Δ = true ->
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
    rw !subst_ids in moved.
    destruct (resolve_sound Γ d.(decl_type) _ expand wfΓ ty) as [a [[alias sorted] ch]].
    change (eqb_template_term (resolve expand (trans_local Γ) (trans d.(decl_type))) (trans A) = true) in head.
    rw -alias in head.
    destruct (eqb_template_term_spec (trans a) (trans A))
      as [erased|bad]; [|discriminate].
    destruct (kernel_injectivity kernel Σ well) as [inj].
    destruct (kernel_normalization kernel Σ well) as [norm].
    destruct (kernel_comparison kernel Σ well) as [cmp].
    apply sq. refine (extend_ids Γ Δ d na s A _ tail local sub _).
    refine (chain_trans ch _).
    refine (TemplateConversionTwoContextsShortcuts.erased_type_chain well inj
      (comparison_neutral_injectivity cmp) norm cmp _ sorted moved).
    exact (TemplateConversionErasureCoherence.template_erasure_agreement
      well inj norm _ _ _ _ _ _ erased sorted moved).
Qed.

End Sound.

Section Guard.
Context {cf : checker_flags} {gc : GuardChecker}.
Variable decide : global_env_ext -> context -> mfixpoint -> bool.

Definition attempt (Σ : global_env_ext) (ctx : E.context) raw :=
  let Δ := ReadbackCache.fields Σ ctx in
  matches ctx Δ && ReplayCases.extend Σ [] Δ && N.validate Σ (decide Σ) Δ raw.

Definition validate Σ ctx raw :=
  attempt Σ (resolved false ctx) raw || attempt Σ (resolved true ctx) raw.

Context {gcc : GuardCheckerCorrect} {pc : PositivityCriterion} {pst : PositivityStable}.
Hypothesis sound : forall Σ Γ mf, decide Σ Γ mf = true -> fix_guard Σ Γ mf.
Hypothesis domains : CandidateTyping.domains_typed decide.
Hypothesis kernel : direct_kernel_assumptions.

Lemma attempt_sound (Σ : global_env_ext) cache Γ raw expand :
  lookup_agree cache Σ.1 -> wf Σ -> wf_local Σ Γ ->
  attempt (cache,Σ.2) (resolved expand (trans_local Γ)) raw = true ->
  ∥ ∑ out : mfixpoint, ProofProduct
    (map template_erased_definition out = raw)
    (forall n d, nth_error out n = Some d -> Σ ⨾ Γ ⊢ tFix out n : d.(dtype)) ∥.
Proof.
  intros agree well local. unfold attempt.
  set (Δ := ReadbackCache.fields _ _).
  intros [[same checked]%andb_prop valid]%andb_prop.
  pose proof (ReplayCases.extend_sound _ [] Δ ltac:(constructor) checked) as wfΔ.
  rw app_context_nil_l in wfΔ.
  destruct (context_ids well kernel cache agree Γ Δ expand local wfΔ same) as [sub].
  destruct (N.validate_sound _ _ (sound _) (domains _) Δ _ wfΔ valid) as [out [erase ready]].
  apply sq. exists out. split; [exact erase|].
  intros n d sel.
  pose proof (weakening_env_typing_lookup _ _ _ _ (ready n d sel) _ agree) as lifted.
  destruct Σ as [Σ φ].
  pose proof (type_inst (wfΣ := well) local sub lifted) as typed.
  now rw !subst_ids in typed.
Qed.
Lemma validate_sound (Σ : global_env_ext) cache Γ raw :
  lookup_agree cache Σ.1 -> wf Σ -> wf_local Σ Γ ->
  validate (cache,Σ.2) (trans_local Γ) raw = true ->
  ∥ ∑ out : mfixpoint, ProofProduct
    (map template_erased_definition out = raw)
    (forall n d, nth_error out n = Some d -> Σ ⨾ Γ ⊢ tFix out n : d.(dtype)) ∥.
Proof.
  intros agree well local [valid|valid]%orb_prop;
    exact (attempt_sound Σ cache Γ raw _ agree well local valid).
Qed.
End Guard.
End ReadbackContext.
