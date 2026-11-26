(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICCtxInst
  PCUICWfUniverses PCUICCumulativitySpec PCUICSubstitution PCUICGlobalEnv PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICQuotReductRetyping
  PCUICNormalCertificate PCUICNormalInjectivity PCUICDeepNormalDeterminism PCUICNormalSound.

(** Certificates for the declaration telescope, independently of the
    application nodes' annotations. Retyping uses exactly the normalization
    and product-injectivity hypotheses already used by quotient checking.
    This is not an unconditional model-soundness or normalization theorem. *)
Lemma quotient_schema_prefix_subst n : forall T Δ σ k,
  quotient_schema_prefix n T = Some Δ ->
  quotient_schema_prefix n (subst σ k T) = Some (subst_telescope σ k Δ).
Proof.
  induction n as [|n IH]; intros T Δ σ k prefix.
  - injection prefix as <-. reflexivity.
  - destruct T; try discriminate prefix.
    cbn in prefix. destruct (quotient_schema_prefix n T2) as [rest|] eqn:found;
      [ | discriminate prefix].
    injection prefix as <-. cbn [subst quotient_schema_prefix]. rewrite (IH T2 rest σ (S k) found).
    rewrite subst_telescope_cons. reflexivity.
Qed.

Definition quotient_schema_arity k :=
  match k with QuotType => 2 | QuotMk => 3 | QuotLift => 6 | QuotInd => 5 end.

Lemma quotient_schema_complete quot mk eq k u :
  { Δ : context |
    quotient_schema_prefix (quotient_schema_arity k)
      ((quot_type quot mk eq k)@[u]) = Some Δ }.
Proof. destruct k; eexists; reflexivity. Qed.

Section Certificates.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : DeepTypeCtorInjStatement Σ).

Lemma typed_spine_schema_arguments Γ args : forall f T U Δ,
  quotient_schema_prefix #|args| T = Some Δ ->
  Σ ⨾ Γ ⊢ f : T -> Σ ⨾ Γ ⊢ mkApps f args : U ->
  ctx_inst (typing Σ) Γ (map aa_arg args) Δ.
Proof.
  induction args as [|a args IH]; intros f T U Δ prefix head whole.
  - injection prefix as <-. constructor.
  - destruct T; try discriminate prefix.
    cbn in prefix. destruct (quotient_schema_prefix #|args| T2) as [rest|] eqn:found;
      [ | discriminate prefix].
    injection prefix as <-.
    change (Σ ⨾ Γ ⊢ mkApps (mkApp a f) args : U) in whole.
    destruct (annotated_mkApps_head whole) as [V first].
    destruct a as [name domain_sort codomain_sort domain codomain value].
    cbn [mkApp] in first |- *.
    destruct (spine_step wfΣ hNorm hInj first head) as [argument followed].
    constructor; [exact argument | ].
    exact (IH _ _ _ _ (quotient_schema_prefix_subst #|args| T2 rest [value] 0 found)
      followed whole).
Qed.

Lemma constant_spine_schema_arguments Γ c u decl args U Δ :
  declared_constant Σ c decl ->
  quotient_schema_prefix #|args| (decl.(cst_type)@[u]) = Some Δ ->
  Σ ⨾ Γ ⊢ mkApps (tConst c u) args : U ->
  ctx_inst (typing Σ) Γ (map aa_arg args) Δ.
Proof.
  intros declared prefix whole.
  destruct (annotated_mkApps_head whole) as [V head].
  destruct (inversion_Const_parts head) as [actual [look instance]].
  rewrite (declared_constant_unique wfΣ declared look) in instance.
  exact (typed_spine_schema_arguments Γ args _ _ _ Δ prefix
    (type_Const Σ Γ c u decl (typing_wf_local head) declared instance) whole).
Qed.

(** The whole redex may have a trailing application spine. Only the exact
    declaration prefix belongs to the eliminator schema. *)
Lemma constant_spine_prefix_arguments Γ c u decl args suffix U Δ :
  declared_constant Σ c decl ->
  quotient_schema_prefix #|args| (decl.(cst_type)@[u]) = Some Δ ->
  Σ ⨾ Γ ⊢ mkApps (tConst c u) (args ++ suffix) : U ->
  ctx_inst (typing Σ) Γ (map aa_arg args) Δ.
Proof.
  intros declared prefix whole.
  rewrite mkApps_app in whole.
  destruct (annotated_mkApps_head whole) as [V initial].
  exact (constant_spine_schema_arguments Γ c u decl args V Δ
    declared prefix initial).
Qed.

(** Both schema certificates required by the existing quotient lift and
    induction rules follow from their two actual typing premises. This
    statement allows arbitrary stored node annotations and trailing args;
    it does not silently assume they are the declaration annotations. *)
Lemma quotient_rule_schema_certificates Γ elim u decl mk u' decl'
    prefix payload suffix T Tq Δ Δ' :
  declared_constant Σ elim decl -> declared_constant Σ mk decl' ->
  quotient_schema_prefix #|prefix| (decl.(cst_type)@[u]) = Some Δ ->
  quotient_schema_prefix #|payload| (decl'.(cst_type)@[u']) = Some Δ' ->
  Σ ⨾ Γ ⊢ mkApps (tConst elim u) (prefix ++ suffix) : T ->
  Σ ⨾ Γ ⊢ mkApps (tConst mk u') payload : Tq ->
  ctx_inst (typing Σ) Γ (map aa_arg prefix) Δ ×
  ctx_inst (typing Σ) Γ (map aa_arg payload) Δ'.
Proof.
  intros elim_decl mk_decl elim_prefix mk_prefix redex matched.
  split.
  - exact (constant_spine_prefix_arguments Γ elim u decl prefix suffix T Δ
      elim_decl elim_prefix redex).
  - exact (constant_spine_schema_arguments Γ mk u' decl' payload Tq Δ'
      mk_decl mk_prefix matched).
Qed.

(** No schema-shape assumption is added here: declaration wellformedness
    supplies the actual quotient schema, including its universe instance.
    Applied to arities 6/3 and 5/3, these are the two certificates missing
    from a merely membership-based semantic reading of quotient reduction. *)
Lemma declared_quotient_spine_certificate Γ c u decl kind args suffix U :
  declared_constant Σ c decl -> decl.(cst_quot) = Some kind ->
  #|args| = quotient_schema_arity kind ->
  Σ ⨾ Γ ⊢ mkApps (tConst c u) (args ++ suffix) : U ->
  { Δ : context &
    (quotient_schema_prefix #|args| (decl.(cst_type)@[u]) = Some Δ) ×
    ctx_inst (typing Σ) Γ (map aa_arg args) Δ }.
Proof.
  intros declared tagged arity whole.
  destruct (quot_declared_schema wfΣ declared tagged)
    as [quot [mk [eq [declq [_ _ schema _ _ _ _]]]]].
  destruct (quotient_schema_complete quot mk eq kind u) as [Δ prefix].
  assert (actual : quotient_schema_prefix #|args| (decl.(cst_type)@[u]) = Some Δ).
  { rewrite arity, schema. exact prefix. }
  exists Δ. split; [exact actual | ].
  exact (constant_spine_prefix_arguments Γ c u decl args suffix U Δ
    declared actual whole).
Qed.
End Certificates.
