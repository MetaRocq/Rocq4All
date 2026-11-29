(* Distributed under the terms of the MIT license. *)
(** Check an original recursive block with the reference guard and with
    LN inference in its actual signature and body contexts. *)
From Stdlib Require Import List BinPos.
From MetaRocq.Utils Require Import utils.
From Partial Require Import Partial.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel
  TemplateLNContexts TemplateLNReadback TemplateLNTyping TemplateLNCaseInference.

Module TemplateLNRecursiveInference.
Module C := TemplateLNContexts.
Module R := TemplateLNReadback.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison)
  {backend : template_split_driver declarations universes}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (fuel : nat).

Definition callbacks next delta (d : TemplateBasicAst.def Ast.term) :
    direct_recursive_input :=
  (d, ((fun _ : unit => TemplateLNCaseInference.infer_here declarations
    valid_sort valid_instance fuel next delta d.(TemplateBasicAst.dtype)),
    (fun extended => direct_check declarations universes extended
      (TemplateLNCaseInference.infer_branch
        (TemplateLNCaseInference.infer_child declarations valid_sort valid_instance fuel
          (TemplateLNCaseInference.infer_open declarations universes
            valid_sort valid_instance fuel fuel))
        next delta d.(TemplateBasicAst.dbody) extended)))).

Definition infer guard context (raw : Ast.term) : partial (option Ast.term) :=
  match raw with
  | Ast.tFix defs index =>
      match R.read_context_from context with
      | Some (next, delta) =>
          direct_recursive declarations universes guard context false
            (map (callbacks next delta) defs) index
      | None => p_ret None
      end
  | Ast.tCoFix defs index =>
      match R.read_context_from context with
      | Some (next, delta) =>
          direct_recursive declarations universes guard context true
            (map (callbacks next delta) defs) index
      | None => p_ret None
      end
  | _ => p_ret None
  end.
Definition check guard context raw expected :=
  TemplateLNCaseInference.check_inferred declarations universes valid_sort
    valid_instance fuel context expected (infer guard context raw).
End Algorithm.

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
  (instance_spec : forall u inst,
    valid_instance u inst = true <-> consistent_instance_ext Sigma u inst).
Context {signatures : direct_signature_backend declarations}
  {backend : template_split_backend declarations (template_universes Sigma)}
  (environment : direct_environment_contract Sigma declarations signatures)
  (conversion : direct_conversion_contract Sigma declarations backend).
Context guard (guard_sound : direct_recursive_guard_spec (Σ := Sigma) guard).
Local Abbreviation universes := (template_universes Sigma).

Lemma infer_block_correct fuel (kind : bool) Gamma next delta defs index :
  TemplateLNTyping.realizes Sigma delta Gamma -> C.above next delta ->
  direct_inference_correct (Σ := Sigma) Gamma
    (if kind then Ast.tCoFix defs index else Ast.tFix defs index)
    (direct_recursive declarations universes guard (trans_local Gamma) kind
      (map (callbacks declarations universes valid_sort valid_instance fuel
        next delta) defs) index).
Proof.
  intros realized fresh.
  pose proof (TemplateLNTyping.wellformed_context _ _ _ realized) as local.
  assert (same : direct_recursive_definitions
    (map (callbacks declarations universes valid_sort valid_instance fuel
      next delta) defs) = defs).
  { unfold direct_recursive_definitions. rewrite map_map. apply map_id. }
  destruct kind; rewrite <- same at 1.
  all: apply (direct_recursive_correct wfSigma hInj hNorm hComparison environment conversion
    guard guard_sound); [exact local| |].
  all: clear same.
  all: try (induction defs as [|d defs IH]; cbn [map]; constructor; auto;
    eapply TemplateLNCaseInference.infer_here_correct; eassumption).
  all: intros extension extended.
  all: induction defs as [|d defs IH]; cbn [map]; constructor; auto.
  all: apply (direct_check_contract_of wfSigma hInj hNorm hComparison environment conversion).
  all: eapply TemplateLNCaseInference.infer_branch_correct; [|exact realized|exact fresh|exact extended].
  all: apply TemplateLNCaseInference.infer_child_correct; try eassumption.
  all: eapply TemplateLNCaseInference.infer_open_correct; eassumption.
Qed.

Theorem infer_correct fuel Gamma raw :
  wf_local Sigma Gamma ->
  direct_inference_correct (Σ := Sigma) Gamma raw
    (infer declarations universes valid_sort valid_instance fuel guard (trans_local Gamma) raw).
Proof.
  intro local.
  destruct raw as [n|var|ev es|s|v cast A|na A B|na A b|na v A b|f args
    |kn u|ind u|ind k u|ci p c brs|p c|defs k|defs k|word|fl|str|u vs default A|ind value];
    cbn [infer]; try (exists None; split; [apply hasdef_ret|exact I]);
    destruct (R.read_context_from (trans_local Gamma)) as [[next delta]|] eqn:read;
    try (exists None; split; [apply hasdef_ret|exact I]);
    destruct (R.read_context_from_sound _ _ _ read) as [ordered [fresh erased]];
    assert (realized : TemplateLNTyping.realizes Sigma delta Gamma) by
      (constructor; [exact ordered|symmetry; exact erased|exact local]).
  - exact (infer_block_correct fuel false Gamma next delta defs k realized fresh).
  - exact (infer_block_correct fuel true Gamma next delta defs k realized fresh).
Qed.
Theorem check_correct fuel Gamma raw expected :
  wf_local Sigma Gamma ->
  exists result, check declarations universes valid_sort valid_instance fuel
    guard (trans_local Gamma) raw expected ↦ result /\
    match result with
    | None => True
    | Some s => ∥ { subject : term & { carrier : term &
        (Sigma ⨾ Gamma ⊢ carrier : tSort s) *
        (Sigma ⨾ Gamma ⊢ subject : carrier) *
        (trans subject = raw) * (trans carrier = expected) }} ∥
    end.
Proof.
  intros local. unfold check.
  eapply TemplateLNCaseInference.check_inferred_correct; try eassumption.
  now apply infer_correct.
Qed.
End Soundness.
End TemplateLNRecursiveInference.
