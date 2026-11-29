(* Distributed under the terms of the MIT license. *)
(** A positive-only check of a constant's type and body. Its caller supplies
    the already validated environment and universe context. *)
From MetaRocq.Utils Require Import utils.
From Partial Require Import Partial.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Reflect EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPrimitiveFree.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From MetaRocq.SafeChecker Require Import TemplateLNBinderInference TemplateDirectDeclarationCheck
  TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel
  TemplateConversionTwoContexts.
From MetaRocq.SafeChecker Require TemplateNatStagedContext.
From Stdlib Require Import List.
Import ListNotations.

Module TemplateLNConstantCheck.

Definition probe declarations valid_sort valid_instance fuel relevance
    (raw_type raw_body : Ast.term) : option sort :=
  match TemplateLNBinderInference.check_template declarations valid_sort valid_instance fuel [] raw_body raw_type with
  | Some s => if eq_relevance (relevance_of_sort s) relevance then Some s else None
  | None => None
  end.

Definition with_fallback declarations valid_sort valid_instance fuel relevance
    raw_type raw_body (reference : unit -> partial (option sort)) : partial (option sort) :=
  match probe declarations valid_sort valid_instance fuel relevance raw_type raw_body with
  | Some s => p_ret (Some s)
  | None => reference tt
  end.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma)
  (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hComparison : DeclarativeComparisonInjectivity Sigma).
Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sort_sound : forall s, valid_sort s = true -> wf_sort Sigma s)
  (instance_sound : forall u instance,
    valid_instance u instance = true -> consistent_instance_ext Sigma u instance).

Inductive body_evidence relevance raw_type raw_body s : Prop :=
| body_witness (A body : term) :
    lift_typing typing Sigma [] (Judge (Some body) A (Some s) (Some relevance)) ->
    trans A = raw_type -> trans body = raw_body ->
    body_evidence relevance raw_type raw_body s.

Theorem probe_sound fuel relevance raw_type raw_body s :
  probe declarations valid_sort valid_instance fuel relevance raw_type raw_body = Some s ->
  body_evidence relevance raw_type raw_body s.
Proof.
  unfold probe.
  destruct (TemplateLNBinderInference.check_template declarations valid_sort valid_instance fuel [] raw_body raw_type)
    as [sorted|] eqn:checked; [|discriminate].
  destruct (eq_relevance (relevance_of_sort sorted) relevance) eqn:matched; [|discriminate].
  assert (relevant : relevance_of_sort sorted = relevance).
  { destruct (relevance_of_sort sorted), relevance; cbn in matched; congruence. }
  intros [= <-].
  assert (local : wf_local Sigma []) by constructor.
  destruct (TemplateLNBinderInference.check_template_sound wfSigma hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sort_sound instance_sound fuel [] raw_body raw_type sorted local checked)
    as [[body [A [[[typed_A typed_body] erased_body] erased_A]]]].
  eapply body_witness; [|exact erased_A|exact erased_body].
  exact (typed_body, (sorted; (typed_A, box (conj eq_refl relevant)))).
Qed.

Theorem with_fallback_sound fuel relevance raw_type raw_body reference s :
  (reference tt ↦ Some s -> body_evidence relevance raw_type raw_body s) ->
  with_fallback declarations valid_sort valid_instance fuel relevance raw_type raw_body
    reference ↦ Some s ->
  body_evidence relevance raw_type raw_body s.
Proof.
  intros reference_sound.
  unfold with_fallback.
  destruct (probe declarations valid_sort valid_instance fuel relevance raw_type raw_body)
    as [answer|] eqn:computed; [|exact reference_sound].
  intros [ready returned]. specialize (returned ready).
  cbn in returned. inversion returned; subst answer.
  now apply (probe_sound fuel).
Qed.
End Soundness.

(** The constant entry uses the same cast view as the reference checker.
    Quotients and declarations without a body go directly to the reference. *)
Definition check_constant declarations universes
    {signatures : direct_signature_backend declarations}
    {backend : template_split_driver declarations universes}
    valid_sort valid_instance guard fuel retro kn (raw : Ast.Env.constant_body) :
    partial (option sort) :=
  let reference (_ : unit) :=
    direct_constant_declaration declarations universes valid_sort valid_instance guard retro kn raw in
  match raw.(Ast.Env.cst_quot), raw.(Ast.Env.cst_body) with
  | None, Some body =>
      with_fallback declarations valid_sort valid_instance fuel raw.(Ast.Env.cst_relevance)
        (direct_cast_view declarations valid_instance raw.(Ast.Env.cst_type))
        (direct_cast_view declarations valid_instance body) reference
  | _, _ => reference tt
  end.

Section ConstantSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma) {retro : RetroknowledgeWellformed Sigma}
  (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hComparison : DeclarativeComparisonInjectivity Sigma).
Context {declarations : Ast.Env.global_declarations}
  {signatures : direct_signature_backend declarations}
  {backend : template_split_backend declarations (template_universes Sigma)}
  (environment : direct_environment_contract Sigma declarations signatures)
  (conversion : direct_conversion_contract Sigma declarations backend)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Sigma s)
  (instances : forall u instance,
    valid_instance u instance = true <-> consistent_instance_ext Sigma u instance)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Sigma) guard).

Theorem check_constant_correct
    (eq_surface : quot_eq_surface Sigma.1 Sigma.1.(retroknowledge).(Retroknowledge.retro_eq))
    fuel kn raw :
  exists result, check_constant declarations (template_universes Sigma)
    valid_sort valid_instance guard fuel Sigma.1.(retroknowledge) kn raw ↦ result /\
  match result with
  | None => True
  | Some s => ∥ { d : constant_body &
      on_constant_decl (lift_typing typing) Sigma kn d *
      (trans_constant_body d = direct_constant_view declarations valid_instance raw) } ∥
  end.
Proof.
  pose proof (reference :=
    direct_constant_declaration_correct wfSigma hInj hNorm hComparison
      environment conversion valid_sort valid_instance sorts instances guard guard_sound
      eq_surface kn raw).
  unfold check_constant.
  destruct raw as [raw_type [raw_body|] univs relevance [quot|] height abbrev];
    cbn [Ast.Env.cst_quot Ast.Env.cst_body Ast.Env.cst_type Ast.Env.cst_relevance] in *;
    try exact reference.
  unfold with_fallback.
  destruct (probe declarations valid_sort valid_instance fuel relevance
    (direct_cast_view declarations valid_instance raw_type)
    (direct_cast_view declarations valid_instance raw_body)) as [s|] eqn:computed;
    [|exact reference].
  exists (Some s). split; [apply hasdef_ret|].
  destruct (probe_sound wfSigma hInj hHeads hNorm hComparison translated
    valid_sort valid_instance (fun s => proj1 (sorts s))
    (fun u inst => proj1 (instances u inst)) fuel relevance _ _ s computed)
    as [A body typed erased_A erased_body].
  constructor.
  exists {| cst_type := A; cst_body := Some body; cst_universes := univs;
            cst_relevance := relevance; cst_quot := None; cst_height := height;
            cst_abbrev := abbrev |}.
  split.
  - split; [|exact (box I)].
    destruct typed as [value [r [type_A [[equal rel]]]]]. cbn in equal, rel. subst r.
    split; [exact value|]. exists s. split; [exact type_A|].
    constructor; split; [exact I|exact rel].
  - unfold trans_constant_body, direct_constant_view.
    now cbn; rewrite erased_A, erased_body.
Qed.
End ConstantSoundness.

(** The staged variant has the same result interface as the current
    constant worker and can be used at its call site after universe checks. *)
Definition check_staged declarations universes valid_sort valid_instance
    guard fuel retro kn raw : partial (option Ast.Env.constant_body) :=
  p_bind (check_constant declarations universes
    (backend := TemplateNatStagedContext.arithmetic_staged_context_driver
      declarations universes valid_sort valid_instance guard)
    valid_sort valid_instance guard fuel retro kn raw)
    (fun result => p_ret (option_map (fun _ =>
      direct_constant_view declarations valid_instance raw) result)).

Section StagedSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma) {retro : RetroknowledgeWellformed Sigma}
  (hInj : DeepTypeCtorInjStatement Sigma)
  (hHeads : DeclarativeNeutralInjectivity Sigma)
  (hNorm : TypingCertificates.DeepNormalizationIn Sigma)
  (hComparison : DeclarativeComparisonInjectivity Sigma).
Context declarations
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Sigma)) =
    Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Sigma s)
  (instances : forall u instance,
    valid_instance u instance = true <-> consistent_instance_ext Sigma u instance)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Sigma) guard).

Theorem check_staged_correct
    (eq_surface : quot_eq_surface Sigma.1 Sigma.1.(retroknowledge).(Retroknowledge.retro_eq))
    fuel kn raw :
  exists result, check_staged declarations (template_universes Sigma)
    valid_sort valid_instance guard fuel Sigma.1.(retroknowledge) kn raw ↦ result /\
  match result with
  | None => True
  | Some checked =>
      (∥ { d : constant_body & on_constant_decl (lift_typing typing) Sigma kn d *
          (trans_constant_body d = checked) } ∥) /\
      checked = direct_constant_view declarations valid_instance raw
  end.
Proof.
  pose (model := TemplateNatStagedContext.arithmetic_direct_check_model wfSigma hInj hHeads
    hNorm hComparison declarations translated valid_sort valid_instance sorts instances
    guard guard_sound).
  destruct (check_constant_correct wfSigma hInj hHeads hNorm hComparison
    (direct_model_translation model) (direct_model_conversion model)
    translated valid_sort valid_instance sorts instances guard guard_sound eq_surface fuel kn raw)
    as [[s|] [computed sound]].
  - exists (Some (direct_constant_view declarations valid_instance raw)).
    split; [|now split].
    unfold check_staged. eapply hasdef_bind; [exact computed|apply hasdef_ret].
  - exists None. split; [|exact I].
    unfold check_staged. eapply hasdef_bind; [exact computed|apply hasdef_ret].
Qed.
End StagedSoundness.

End TemplateLNConstantCheck.
