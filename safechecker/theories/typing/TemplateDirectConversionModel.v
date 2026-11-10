(* Distributed under the terms of the MIT license. *)
(** Typed operational contracts shared by direct checking over completed
    environments and environments with pending inductive signatures. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionEnvironmentModel
  TemplateConversionSplitTotality TemplateStaged
  TemplateConversionSplitInferred TemplateConversionCumul TemplateConversionCumulSound
  TemplateFenv TemplateConversionReader PartialFixpoint PartialFixpointCongruence.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionGlobalSoundness
  TemplateConversionTwoContextsTotal TemplateConversionTwoContextsReaderTotal TemplateConversionTwoContextsInferredTotal.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition infer_template_backend_conversion declarations universes
    `{backend : template_split_backend declarations universes} Γ t u : partial (option bool) :=
  infer_template_conversion_with (template_backend_run declarations universes) Γ t u.

(** The conversion model the direct checker consumes: a weak-head reducer
    for types ([model_head]), a conversion test ([model_convert]) and the
    comparison up to cumulativity ([model_cumul]).  The split step
    ([split_model]) is the default; a model comes with a
    [direct_conversion_contract] for it. *)
Class direct_conversion_model (declarations : Ast.Env.global_declarations)
    (universes : template_universe_comparison) := {
  model_head : Ast.Env.context -> Ast.term -> partial (option Ast.term);
  model_convert : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool);
  model_cumul : Ast.Env.context -> Ast.term -> Ast.term -> partial (option (option template_cumul_plan))
}.
Arguments model_head {declarations universes} {_} Γ A.
Arguments model_convert {declarations universes} {_} Γ t u.
Arguments model_cumul {declarations universes} {_} Γ B A.

(** The split step as a conversion model.  It is the instance found where
    no model is given explicitly (arities, tests); the constant declarations
    of the environment checker receive their model. *)
#[global] Instance split_model declarations universes
    `{backend : template_split_backend declarations universes} :
    direct_conversion_model declarations universes | 100 := {|
  model_head Γ A := template_backend_run declarations universes (split_local (request_whnf Γ A));
  model_convert := infer_template_backend_conversion declarations universes;
  model_cumul := template_backend_cumul declarations universes
|}.

Definition staged_split_model ds universes : direct_conversion_model (staged_completed_view ds) universes :=
  split_model (staged_completed_view ds) universes (backend := staged_split_backend ds universes).

Class direct_conversion_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
    declarations (backend : direct_conversion_model declarations (template_universes Σ)) : Prop := {
  direct_model_head_complete : forall Γ A s, typing Σ Γ A (tSort s) ->
    exists H,
      @model_head declarations (template_universes Σ) backend
        (trans_local Γ) (trans A) ↦ Some (trans H) /\
      ∥ typing Σ Γ H (tSort s) * cumulSpec0 typing Σ Γ Conv A H (tSort s) *
        TypingCertificates.whnf Σ Γ H ∥;
  direct_model_conversion_total : forall Γ t u A s,
    ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ -> ∥ typing Σ Γ A (tSort s) ∥ ->
    exists answer,
      @model_convert declarations (template_universes Σ) backend
        (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
      (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥);
  (** Two types of possibly different sorts, compared up to a chain (an inferred type
      against an expected one, until the Cumul check of note 46 replaces it). *)
  direct_model_types_total : forall Γ X Y a b,
    typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
    exists answer,
      @model_convert declarations (template_universes Σ) backend
        (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
      (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥);
  (** The Cumul comparison of a declaration's top level check (note 63):
      it accepts every raise, and an accepted plan elaborates a term of the
      inferred type into one of the expected type, read back up to eta. *)
  direct_model_cumul_complete : forall Γ X A sX sA,
    typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) -> PCUICArityRaise.Raise Σ Γ X A ->
    exists plan, @model_cumul declarations (template_universes Σ) backend
      (trans_local Γ) (trans X) (trans A) ↦ Some (Some plan);
  direct_model_cumul_total : forall Γ X A sX sA,
    typing Σ Γ X (tSort sX) -> typing Σ Γ A (tSort sA) ->
    exists r, @model_cumul declarations (template_universes Σ) backend
      (trans_local Γ) (trans X) (trans A) ↦ Some r;
  direct_model_cumul_sound : forall Γ B A sB sA plan,
    typing Σ Γ B (tSort sB) -> typing Σ Γ A (tSort sA) ->
    @model_cumul declarations (template_universes Σ) backend
      (trans_local Γ) (trans B) (trans A) ↦ Some (Some plan) ->
    TemplateConversionCumulSound.cumul_sound (Σ := Σ) Γ B A plan
}.

Lemma direct_model_head_total {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    {declarations backend} (conversion : direct_conversion_contract Σ declarations backend)
    Γ A s (sorted : typing Σ Γ A (tSort s)) :
  exists H,
    @model_head declarations (template_universes Σ) backend
      (trans_local Γ) (trans A) ↦ Some (trans H) /\
    ∥ typing Σ Γ H (tSort s) * cumulSpec0 typing Σ Γ Conv A H (tSort s) ∥.
Proof.
  destruct (@direct_model_head_complete cf gc pc pst Σ declarations backend conversion Γ A s sorted)
    as [H [computed [[[typed converted] normal]]]].
  exists H. split; [exact computed|]. apply sq. now split.
Qed.

(** The comparison up to cumulativity is monotone in its runner. *)
Lemma template_cumul_with_sub universes run run' Γ B A v : runner_sub run run' ->
  template_cumul_with universes run Γ B A ↦ v -> template_cumul_with universes run' Γ B A ↦ v.
Proof.
  intros sub. unfold template_cumul_with. apply (computational_pfix_sub (A := template_cumul_request) (B := template_cumul_response)). intros [Δ X Y].
  unfold template_cumul_step.
  apply orec_sub_bind; [apply orec_sub_lift, sub|]. intros [HB|]; [|apply orec_sub_refl].
  apply orec_sub_bind; [apply orec_sub_lift, sub|]. intros [HA|]; [|apply orec_sub_refl].
  destruct (template_cumul_heads HB HA); [apply orec_sub_refl| |].
  - destruct (eqb _ _); [|apply orec_sub_refl].
    apply orec_sub_bind; [apply orec_sub_lift; intros w; apply sub|]. intros ?. apply orec_sub_refl.
  - apply orec_sub_bind; [apply orec_sub_lift; intros w; apply sub|]. intros ?. apply orec_sub_refl.
Qed.

Lemma hasdef_unique {A} (e : partial A) v w : e ↦ v -> e ↦ w -> v = w.
Proof. intros [d hv] [_ hw]. rewrite <- (hv d). exact (hw d). Qed.

(** A contract is about values only: a model computing (at least) the
    values of a model with a contract has the contract. *)
Lemma direct_conversion_contract_sub {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    {declarations} (M M' : direct_conversion_model declarations (template_universes Σ)) :
  (forall Γ A v, @model_head _ _ M Γ A ↦ v -> @model_head _ _ M' Γ A ↦ v) ->
  (forall Γ t u v, @model_convert _ _ M Γ t u ↦ v -> @model_convert _ _ M' Γ t u ↦ v) ->
  (forall Γ B A v, @model_cumul _ _ M Γ B A ↦ v -> @model_cumul _ _ M' Γ B A ↦ v) ->
  direct_conversion_contract Σ declarations M -> direct_conversion_contract Σ declarations M'.
Proof.
  intros hh hc hu [head conv types ccomplete ctotal csound]. constructor.
  - intros Γ A s typed. destruct (head Γ A s typed) as [H [c r]].
    exists H. split; [now apply hh|exact r].
  - intros Γ t u A s l r so. destruct (conv Γ t u A s l r so) as [a [c r']].
    exists a. split; [now apply hc|exact r'].
  - intros Γ X Y a b hX hY. destruct (types Γ X Y a b hX hY) as [a' [c r']].
    exists a'. split; [now apply hc|exact r'].
  - intros Γ X A sX sA hX hA raise. destruct (ccomplete Γ X A sX sA hX hA raise) as [plan c].
    exists plan. now apply hu.
  - intros Γ X A sX sA hX hA. destruct (ctotal Γ X A sX sA hX hA) as [r c].
    exists r. now apply hu.
  - intros Γ B A sB sA plan hB hA c'.
    destruct (ctotal Γ B A sB sA hB hA) as [r c].
    have same := hasdef_unique _ _ _ (hu _ _ _ _ c) c'. injection same as ->.
    exact (csound Γ B A sB sA plan hB hA c).
Qed.

(** The split step over a declaration reader [lk] (the checker passes the
    reader of its indexed environment, [TemplateFenv.fe_lookup]).  Over the
    list's own reader it is [split_model] with the completed backend. *)
Definition reader_split_model (lk : template_reader) declarations universes :
    direct_conversion_model declarations universes := {|
  model_head Γ A := template_split_run lk universes (split_local (request_whnf Γ A));
  model_convert := infer_template_conversion_with (template_split_run lk universes);
  model_cumul := template_cumul_with universes (template_split_run lk universes)
|}.

Lemma reader_split_model_sub {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    declarations (lk : template_reader) (agree : forall kn, lk kn = template_lookup declarations kn) :
  direct_conversion_contract Σ declarations
    (split_model declarations (template_universes Σ) (backend := template_completed_backend declarations (template_universes Σ))) ->
  direct_conversion_contract Σ declarations (reader_split_model lk declarations (template_universes Σ)).
Proof.
  have sub := split_run_reader_sub (template_lookup declarations) lk (template_universes Σ) (fun kn => eq_sym (agree kn)).
  apply direct_conversion_contract_sub.
  - intros Γ A v. exact (sub (split_local (request_whnf Γ A)) v).
  - intros Γ t u v. exact (infer_template_conversion_with_sub _ _ Γ t u v sub).
  - intros Γ B A v. exact (template_cumul_with_sub _ _ _ Γ B A v sub).
Qed.

Lemma direct_model_conversion_iff {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    {declarations backend} (conversion : direct_conversion_contract Σ declarations backend)
    {Γ t u A s} (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
    (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
  @model_convert declarations (template_universes Σ) backend
    (trans_local Γ) (trans t) (trans u) ↦ Some true <->
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  destruct (@direct_model_conversion_total cf gc pc pst Σ declarations backend conversion _ _ _ _ _
    left right sorted) as [answer [computed correct]].
  split.
  - intro accepted. apply correct. assert (same : Some answer = Some true).
    { destruct computed as [h hx], accepted as [_ hy]. rw -(hx h). exact (hy h). }
    now injection same.
  - intro converted. apply correct in converted. now subst answer.
Qed.

Definition completed_direct_conversion_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations):
  direct_conversion_contract Σ declarations
    (split_model declarations (template_universes Σ)
      (backend := template_completed_backend declarations (template_universes Σ))).
Proof.
  constructor.
  - intros Γ A s typed.
    destruct (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated Γ A s typed)
      as [H [[converted normal] computed]].
    exists H. split.
    + exact (template_split_graph_value _ _ _ _ computed).
    + apply sq. split; [split; [|exact converted]|exact normal].
      exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
  - intros Γ t u A s left right sorted.
    exact (infer_template_conversion_split_total wfΣ hInj hHeads hNorm hComparison translated
      left right sorted).
  - intros Γ X Y a b hX hY.
    exact (infer_template_conversion_split_types wfΣ hInj hHeads hNorm hComparison translated hX hY).
  - intros Γ X A sX sA hX hA r.
    exact (template_split_cumul_complete wfΣ hInj hHeads hNorm hComparison translated hX hA r).
  - intros Γ X A sX sA hX hA.
    exact (template_split_cumul_total wfΣ hInj hHeads hNorm hComparison translated hX hA).
  - intros Γ B A sB sA plan hB hA run.
    exact (template_split_cumul_sound wfΣ hInj hHeads hNorm hComparison translated hB hA run).
Qed.

Definition staged_direct_conversion_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds):
  direct_conversion_contract Σ (staged_completed_view ds)
    (staged_split_model ds (template_universes Σ)).
Proof.
  constructor.
  - intros Γ A s typed.
    destruct (staged_type_head_total wfΣ hInj hHeads hNorm hComparison ds translated Γ A s typed)
      as [H [[converted normal] computed]].
    exists H. split.
    + exact (staged_split_graph_value _ _ _ _ computed).
    + apply sq. split; [split; [|exact converted]|exact normal].
      exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
  - intros Γ t u A s left right sorted.
    exact (infer_template_conversion_staged_total wfΣ hInj hHeads hNorm hComparison ds translated
      left right sorted).
  - intros Γ X Y a b hX hY.
    exact (infer_template_conversion_staged_types wfΣ hInj hHeads hNorm hComparison ds translated hX hY).
  - intros Γ X A sX sA hX hA r.
    exact (staged_cumul_complete wfΣ hInj hHeads hNorm hComparison ds translated hX hA r).
  - intros Γ X A sX sA hX hA.
    exact (staged_cumul_total wfΣ hInj hHeads hNorm hComparison ds translated hX hA).
  - intros Γ B A sB sA plan hB hA run.
    exact (staged_cumul_sound wfΣ hInj hHeads hNorm hComparison ds translated hB hA run).
Qed.

(** Reading an inductive signature does not confer constructor or elimination
    capabilities. Completed lookups retain their separate reflection proof. *)
Class direct_signature_backend (declarations : Ast.Env.global_declarations) := {
  direct_signature_lookup : inductive -> option (template_mutual_signature * template_inductive_signature);
  (** The reader the checker looks globals up with; it agrees with
      [template_lookup declarations] by [direct_signature_read_agree]. *)
  direct_signature_read : template_reader
}.
Arguments direct_signature_lookup {declarations direct_signature_backend} _.
Arguments direct_signature_read {declarations direct_signature_backend} _.

#[global] Instance completed_direct_signatures declarations : direct_signature_backend declarations | 100 := {
  direct_signature_lookup := fun ind => option_map
    (fun pair => (completed_mutual_signature pair.1, completed_inductive_signature pair.2))
    (template_inductive declarations ind);
  direct_signature_read := template_lookup declarations
}.

Definition staged_direct_signatures ds : direct_signature_backend (staged_completed_view ds) := {|
  direct_signature_lookup := staged_signature ds;
  direct_signature_read := template_lookup (staged_completed_view ds)
|}.

(** The signatures of the indexed environment: globals are read through the
    map ([fe_lookup]), mutual signatures from the precomputed cells. *)
Definition fenv_direct_signatures declarations (fe : fenv) : direct_signature_backend declarations := {|
  direct_signature_lookup := fe_signature fe;
  direct_signature_read := fe_lookup fe
|}.

(** The constructor sites of the spine checker ([direct_saturated],
    [direct_global_application]) read through [direct_signature_read]; on the
    indexed backend this is the map lookup [fe_constructor]. *)
Lemma fenv_signatures_constructor declarations fe ind k :
  template_constructor_with (@direct_signature_read declarations (fenv_direct_signatures declarations fe)) ind k =
  fe_constructor fe ind k.
Proof.
  cbn [direct_signature_read fenv_direct_signatures].
  unfold template_constructor_with, template_inductive_with, fe_constructor, fe_inductive.
  now destruct (fe_lookup fe (inductive_mind ind)) as [[]|].
Qed.

Lemma fenv_signatures_constructor_of declarations ind k :
  template_constructor_with (@direct_signature_read declarations (fenv_direct_signatures declarations (fenv_of declarations))) ind k =
  template_constructor declarations ind k.
Proof. rw fenv_signatures_constructor. apply fe_constructor_of. Qed.

Class direct_environment_contract {cf : checker_flags} (Σ : global_env_ext)
    declarations (signatures : direct_signature_backend declarations) : Prop := {
  direct_environment_view : template_environment_view Σ declarations;
  direct_completed_reflection : forall kn raw, template_lookup declarations kn = Some raw ->
    exists d, lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some d /\
      trans_global_decl kn d = Some raw;
  direct_signature_forward : forall ind md id, declared_inductive Σ ind md id ->
    @direct_signature_lookup declarations signatures ind =
      Some (trans_mutual_signature md, trans_inductive_signature id);
  direct_signature_reflection : forall ind sm sb,
    @direct_signature_lookup declarations signatures ind = Some (sm, sb) ->
    exists md id, declared_inductive Σ ind md id /\
      sm = trans_mutual_signature md /\ sb = trans_inductive_signature id;
  direct_signature_read_agree : forall kn,
    @direct_signature_read declarations signatures kn = template_lookup declarations kn
}.

(** The checker's reader agrees with the declaration list. *)
Lemma direct_read_agree {cf : checker_flags} {Σ : global_env_ext} {declarations signatures}
    (environment : direct_environment_contract Σ declarations signatures) kn :
  @direct_signature_read declarations signatures kn = template_lookup declarations kn.
Proof. exact (direct_signature_read_agree kn). Qed.

Lemma direct_read_inductive {cf : checker_flags} {Σ : global_env_ext} {declarations signatures}
    (environment : direct_environment_contract Σ declarations signatures) ind :
  template_inductive_with (@direct_signature_read declarations signatures) ind = template_inductive declarations ind.
Proof. exact (template_inductive_with_agree _ _ (direct_read_agree environment) ind). Qed.

Lemma direct_read_constructor {cf : checker_flags} {Σ : global_env_ext} {declarations signatures}
    (environment : direct_environment_contract Σ declarations signatures) ind k :
  template_constructor_with (@direct_signature_read declarations signatures) ind k = template_constructor declarations ind k.
Proof. exact (template_constructor_with_agree _ _ (direct_read_agree environment) ind k). Qed.

Lemma completed_direct_signature_lookup declarations ind :
  @direct_signature_lookup declarations (completed_direct_signatures declarations) ind =
    staged_signature (stage_completed declarations) ind.
Proof.
  cbn [direct_signature_lookup completed_direct_signatures].
  unfold staged_signature. rw staged_lookup_completed.
  unfold template_inductive. destruct (template_lookup declarations ind.(inductive_mind)) as [[cb|md]|];
    try reflexivity.
  cbn. rw nth_error_map.
  destruct (nth_error md.(Ast.Env.ind_bodies) ind.(inductive_ind)); reflexivity.
Qed.

Definition staged_direct_environment_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds) :
  direct_environment_contract Σ (staged_completed_view ds) (staged_direct_signatures ds).
Proof.
  constructor.
  - exact (staged_environment_view wfΣ ds translated).
  - intros kn raw found. rw staged_completed_view_lookup in found.
    exact (staged_completed_lookup_translation _ _ _ _ translated found).
  - intros ind md id declared.
    destruct (declared_inductive_to_gen (wfΣ := wfΣ) declared) as [global position].
    exact (staged_signature_translation _ _ _ _ _ translated global position).
  - intros ind sm sb found.
    destruct (staged_signature_lookup _ _ _ _ _ translated found)
      as [md [id [global [position [block one]]]]].
    exists md, id. split; [|now split].
    apply declared_inductive_from_gen. split; assumption.
  - reflexivity.
Qed.

Definition completed_direct_environment_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations):
  direct_environment_contract Σ declarations (completed_direct_signatures declarations).
Proof.
  pose proof (staged := staged_translation_completed _ _ translated).
  constructor.
  - exact (template_completed_environment_view wfΣ declarations translated).
  - intros kn raw found.
    assert (lookup : staged_completed_lookup (stage_completed declarations) kn = Some raw).
    { unfold staged_completed_lookup. now rw staged_lookup_completed found. }
    exact (staged_completed_lookup_translation _ _ _ _ staged lookup).
  - intros ind md id declared. rw completed_direct_signature_lookup.
    destruct (declared_inductive_to_gen (wfΣ := wfΣ) declared) as [global position].
    exact (staged_signature_translation _ _ _ _ _ staged global position).
  - intros ind sm sb found. rw completed_direct_signature_lookup in found.
    destruct (staged_signature_lookup _ _ _ _ _ staged found)
      as [md [id [global [position [block one]]]]].
    exists md, id. split; [|now split].
    apply declared_inductive_from_gen. split; assumption.
  - reflexivity.
Qed.

Definition fenv_direct_environment_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations):
  direct_environment_contract Σ declarations (fenv_direct_signatures declarations (fenv_of declarations)).
Proof.
  pose proof (completed := completed_direct_environment_contract wfΣ declarations translated).
  constructor.
  - exact direct_environment_view.
  - exact direct_completed_reflection.
  - intros ind md id declared. cbn [direct_signature_lookup fenv_direct_signatures].
    rw fe_signature_of. exact (@direct_signature_forward _ _ _ _ completed ind md id declared).
  - intros ind sm sb. cbn [direct_signature_lookup fenv_direct_signatures].
    rw fe_signature_of. exact (@direct_signature_reflection _ _ _ _ completed ind sm sb).
  - exact (fe_lookup_of declarations).
Qed.

Lemma direct_global_lookup {cf : checker_flags} {Σ : global_env_ext} {declarations signatures}
    (environment : direct_environment_contract Σ declarations signatures) kn raw
    (found : template_lookup declarations kn = Some raw) :
  ∑ d, (lookup_global Σ.1.(PCUICEnvironment.declarations) kn = Some d) *
    (trans_global_decl kn d = Some raw).
Proof.
  destruct (lookup_global Σ.1.(PCUICEnvironment.declarations) kn) as [d|] eqn:lookup.
  - exists d. split; [reflexivity|].
    destruct (@direct_completed_reflection cf Σ declarations signatures environment kn raw found) as [d' [same erased]].
    rw lookup in same. now injection same as <-.
  - exfalso. destruct (@direct_completed_reflection cf Σ declarations signatures environment kn raw found)
      as [d [same erased]]. rw lookup in same. discriminate.
Qed.

(** The environment and conversion capabilities shared by correctness,
    totality, and completeness. Validators and guard completeness stay with
    their respective consumers, so this bundle adds no proof obligations. *)
Record direct_check_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) := {
  direct_model_environment : wf Σ;
  direct_model_injectivity : DeepTypeCtorInjStatement Σ;
  direct_model_retro : RetroknowledgeWellformed Σ;
  direct_model_normalization : TypingCertificates.DeepNormalizationIn Σ;
  direct_model_comparison : DeclarativeComparisonInjectivity Σ;
  direct_model_declarations : Ast.Env.global_declarations;
  direct_model_signatures : direct_signature_backend direct_model_declarations;
  direct_model_backend : direct_conversion_model direct_model_declarations (template_universes Σ);
  direct_model_translation : direct_environment_contract Σ direct_model_declarations direct_model_signatures;
  direct_model_conversion : direct_conversion_contract Σ direct_model_declarations direct_model_backend
}.

Arguments direct_model_environment {cf gc pc pst Σ} _.
Arguments direct_model_injectivity {cf gc pc pst Σ} _.
Arguments direct_model_retro {cf gc pc pst Σ} _.
Arguments direct_model_normalization {cf gc pc pst Σ} _.
Arguments direct_model_comparison {cf gc pc pst Σ} _.
Arguments direct_model_declarations {cf gc pc pst Σ} _.
Arguments direct_model_signatures {cf gc pc pst Σ} _.
Arguments direct_model_backend {cf gc pc pst Σ} _.
Arguments direct_model_translation {cf gc pc pst Σ} _.
Arguments direct_model_conversion {cf gc pc pst Σ} _.

(** The neutral injectivity is the comparison's first component. *)
Definition direct_model_heads {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (model : direct_check_model Σ) : DeclarativeNeutralInjectivity Σ :=
  comparison_neutral_injectivity model.(direct_model_comparison).

Definition completed_direct_check_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations): direct_check_model Σ := {|
  direct_model_environment := wfΣ;
  direct_model_injectivity := hInj;
  direct_model_retro := retro;
  direct_model_normalization := hNorm;
  direct_model_comparison := hComparison;
  direct_model_declarations := declarations;
  direct_model_signatures := completed_direct_signatures declarations;
  direct_model_backend := split_model declarations (template_universes Σ)
    (backend := template_completed_backend declarations (template_universes Σ));
  direct_model_translation := completed_direct_environment_contract wfΣ declarations translated;
  direct_model_conversion := completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated
|}.

Definition staged_direct_check_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds): direct_check_model Σ := {|
  direct_model_environment := wfΣ;
  direct_model_injectivity := hInj;
  direct_model_retro := retro;
  direct_model_normalization := hNorm;
  direct_model_comparison := hComparison;
  direct_model_declarations := staged_completed_view ds;
  direct_model_signatures := staged_direct_signatures ds;
  direct_model_backend := staged_split_model ds (template_universes Σ);
  direct_model_translation := staged_direct_environment_contract wfΣ ds translated;
  direct_model_conversion := staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated
|}.

(** ** Readers of the indexed staged environment

    The completed view of an [sfenv] (pending names hidden) and its
    signatures, read from the index; stated against the list readers on
    [se_list se] under [fenv_built (se_env se)].  They live here (not in
    [TemplateStagedFenv], which imports this file) because the checker's
    staged model [se_split_model] reads them. *)

(** The completed declarations with the pending name hidden. *)
Definition se_view_lookup (se : sfenv) (kn : kername) : option Ast.Env.global_decl :=
  match se.(se_pending) with
  | Some (k, _) => if eqb kn k then None else fe_lookup se.(se_env) kn
  | None => fe_lookup se.(se_env) kn
  end.

Lemma se_view_lookup_completed se kn : se_view_lookup se kn = se_completed_lookup se kn.
Proof.
  unfold se_view_lookup, se_completed_lookup, se_lookup.
  destruct se.(se_pending) as [[k s]|].
  - destruct (eqb kn k); [reflexivity|]. destruct (fe_lookup _ kn); reflexivity.
  - destruct (fe_lookup _ kn); reflexivity.
Qed.

Lemma se_view_lookup_spec se kn : fenv_built se.(se_env) ->
  se_view_lookup se kn = template_lookup (staged_completed_view (se_list se)) kn.
Proof.
  intros built. rw se_view_lookup_completed staged_completed_view_lookup.
  now apply se_completed_lookup_spec.
Qed.

(** Signatures from the cells. *)
Definition se_fast_signature (se : sfenv) ind
  : option (template_mutual_signature * template_inductive_signature) :=
  match se.(se_pending) with
  | Some (k, s) =>
      if eqb ind.(inductive_mind) k
      then option_map (fun b => (s,b)) (nth_error s.(signature_bodies) ind.(inductive_ind))
      else fe_signature se.(se_env) ind
  | None => fe_signature se.(se_env) ind
  end.

Lemma se_fast_signature_of Σ p ind :
  se_fast_signature {| se_env := fenv_of Σ; se_pending := p |} ind =
  se_signature {| se_env := fenv_of Σ; se_pending := p |} ind.
Proof.
  assert (completed : fe_signature (fenv_of Σ) ind = se_signature (se_of (fenv_of Σ)) ind).
  { rw fe_signature_of se_signature_spec; [apply fenv_built_of|].
    rw se_list_of. exact (completed_direct_signature_lookup Σ ind). }
  destruct p as [[k s]|]; [|exact completed].
  unfold se_fast_signature, se_signature, se_lookup; cbn [se_pending se_env].
  destruct (eqb_spec (inductive_mind ind) k) as [same|different]; [reflexivity|].
  rw completed. reflexivity.
Qed.

Lemma se_fast_signature_spec se ind : fenv_built se.(se_env) ->
  se_fast_signature se ind = staged_signature (se_list se) ind.
Proof.
  destruct se as [fe p]; cbn [se_env]. intros built.
  rw (fenv_built_pin fe built) se_fast_signature_of.
  apply se_signature_spec, fenv_built_of.
Qed.

(** ** The split step over the indexed staged environment

    [staged_split_step (se_list se)] with its two readers replaced by the
    index: the pending block's inductive types from [se_fast_signature],
    every other read through [se_view_lookup].  The list step rebuilds the
    completed view ([staged_completed_view], a filter of the whole list) and
    scans it on every read; this one reads the map.  Same call trees up to
    pointwise-equal continuations ([orec_eq]), hence the same values. *)
Definition se_split_step (se : sfenv) universes :=
  fun q : template_split_request =>
  match q as q return orec template_split_request template_split_response (template_split_response q) with
  | split_local (request_infer _ (Ast.tInd ind inst)) =>
      o_ret (option_map (fun mdid => subst_instance inst mdid.2.(signature_type))
        (se_fast_signature se ind))
  | q => TemplateSplit.step (se_view_lookup se) universes q
  end.

Lemma se_split_step_agree se universes q : fenv_built se.(se_env) ->
  orec_eq (se_split_step se universes q) (staged_split_step (se_list se) universes q).
Proof.
  intros built.
  have agree : forall kn, se_view_lookup se kn = template_lookup (staged_completed_view (se_list se)) kn
    := fun kn => se_view_lookup_spec se kn built.
  destruct q as [q| |]; [destruct q as [Γ t|Γ t|Γ t| |]| |];
    try (cbn [se_split_step staged_split_step]; exact (split_step_reader_agree _ _ agree _ _)).
  destruct t; try (cbn [se_split_step staged_split_step]; exact (split_step_reader_agree _ _ agree _ _)).
  cbn [se_split_step staged_split_step]. rw se_fast_signature_spec; [exact built|].
  apply orec_eq_refl.
Qed.

Definition se_split_run se universes q := computational_pfix (se_split_step se universes) q.

Lemma se_split_graph_value se universes q result :
  graph (se_split_step se universes) q result -> se_split_run se universes q ↦ result.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.

(** The checker's staged conversion model: the split step over the index. *)
Definition se_split_model (se : sfenv) universes :
    direct_conversion_model (staged_completed_view (se_list se)) universes := {|
  model_head Γ A := se_split_run se universes (split_local (request_whnf Γ A));
  model_convert := infer_template_conversion_with (se_split_run se universes);
  model_cumul := template_cumul_with universes (se_split_run se universes)
|}.

Lemma se_split_run_sub se universes : fenv_built se.(se_env) ->
  runner_sub (@template_backend_run (staged_completed_view (se_list se)) universes
    (staged_split_backend (se_list se) universes)) (se_split_run se universes).
Proof.
  intros built q v. unfold se_split_run.
  exact (proj2 (computational_pfix_eq _ _ (fun a => se_split_step_agree se universes a built) q v)).
Qed.

Lemma se_split_contract {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) (se : sfenv) (built : fenv_built se.(se_env))
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) (se_list se)) :
  direct_conversion_contract Σ (staged_completed_view (se_list se)) (se_split_model se (template_universes Σ)).
Proof.
  have sub := se_split_run_sub se (template_universes Σ) built.
  apply (direct_conversion_contract_sub (staged_split_model (se_list se) (template_universes Σ))).
  - intros Γ A v. exact (sub (split_local (request_whnf Γ A)) v).
  - intros Γ t u v. exact (infer_template_conversion_with_sub _ _ Γ t u v sub).
  - intros Γ B A v. exact (template_cumul_with_sub _ _ _ Γ B A v sub).
  - exact (staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison (se_list se) translated).
Qed.

(** A conversion model for every universe set over the staged view of
    [ds]: what the constructor checks of a block take ([se_split_model se]
    at [ds = se_list se]). *)
Definition staged_conversion_model ds :=
  forall universes, direct_conversion_model (staged_completed_view ds) universes.

(** The check model over the indexed environment of the declarations (the
    one [direct_global_declaration] checks against): the split step over the
    reader [fe_lookup], with the signatures of the environment's cells.
    [completed_direct_check_model] is the same model over the list, up to
    the readers' pointwise agreement. *)
Definition fenv_direct_check_model {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {retro : RetroknowledgeWellformed Σ}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) : direct_check_model Σ := {|
  direct_model_environment := wfΣ;
  direct_model_injectivity := hInj;
  direct_model_retro := retro;
  direct_model_normalization := hNorm;
  direct_model_comparison := hComparison;
  direct_model_declarations := declarations;
  direct_model_signatures := fenv_direct_signatures declarations (fenv_of declarations);
  direct_model_backend := reader_split_model (fe_lookup (fenv_of declarations)) declarations (template_universes Σ);
  direct_model_translation := fenv_direct_environment_contract wfΣ declarations translated;
  direct_model_conversion := reader_split_model_sub declarations (fe_lookup (fenv_of declarations)) (fe_lookup_of declarations)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
|}.
