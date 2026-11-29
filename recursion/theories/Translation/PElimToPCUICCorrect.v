(* Distributed under the terms of the MIT license. *)
(** Joint typing and conversion preservation for implementations of PElim
    eliminators, with implementation-specific primitive-head congruence. *)
From Stdlib Require Import ssrbool.
From MetaRocq.Utils Require Import utils MROption monad_utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICGuard PCUICTyping PCUICClosedTyp.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties.
From MetaRocq.PElim.Syntax Require Import PElimLiftSubst.
From MetaRocq.PElim Require PElimEliminators.
From MetaRocq.Recursion.Specification Require Import
  PElimToPCUICSpecification.
From MetaRocq.Recursion.Translation Require Import PElimToPCUIC PElimToPCUICLemmas.
Import MRMonadNotation.
Local Open Scope monad_scope.

Section Preservation.
Context {cf : checker_flags}.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Universe validity is independent of the calculus's term constructors. *)
Lemma translation_wf_sort Σ ΣP s :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.wf_sort Σ s ->
  PCUICAst.PCUICLookup.wf_sort ΣP s.
Proof.
  intros agreement.
  destruct agreement as [universes retro extension declarations].
  unfold PElimEnvironmentTyping.PElimLookup.wf_sort,
    PCUICAst.PCUICLookup.wf_sort.
  destruct s; try exact (fun h => h).
  unfold PElimEnvironmentTyping.PElimLookup.wf_universe,
    PCUICAst.PCUICLookup.wf_universe,
    PElimEnvironmentTyping.PElimLookup.global_ext_levels,
    PCUICAst.PCUICLookup.global_ext_levels.
  now rewrite <- universes, <- extension.
Qed.

(** Comparison sees exactly the same universe constraints in both calculi. *)
Lemma translation_universe_constraints Σ ΣP :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.global_ext_constraints Σ =
    PCUICAst.PCUICLookup.global_ext_constraints ΣP.
Proof.
  intros [universes retro extension declarations].
  unfold PElimEnvironmentTyping.PElimLookup.global_ext_constraints,
    PCUICAst.PCUICLookup.global_ext_constraints,
    PElimEnvironmentTyping.PElimLookup.global_constraints,
    PCUICAst.PCUICLookup.global_constraints.
  now rewrite <- universes, <- extension.
Qed.

(** Instantiation checks use the same universe graph and abstract declaration. *)
Lemma translation_consistent_instance Σ ΣP univs u :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.consistent_instance_ext Σ univs u ->
  PCUICAst.PCUICLookup.consistent_instance_ext ΣP univs u.
Proof.
  intros agreement.
  destruct agreement as [universes retro extension declarations].
  unfold PElimEnvironmentTyping.PElimLookup.consistent_instance_ext,
    PCUICAst.PCUICLookup.consistent_instance_ext,
    PElimEnvironmentTyping.PElimLookup.consistent_instance,
    PCUICAst.PCUICLookup.consistent_instance,
    PElimEnvironmentTyping.PElimLookup.global_ext_levels,
    PCUICAst.PCUICLookup.global_ext_levels,
    PElimEnvironmentTyping.PElimLookup.global_ext_constraints,
    PCUICAst.PCUICLookup.global_ext_constraints,
    PElimEnvironmentTyping.PElimLookup.global_constraints,
    PCUICAst.PCUICLookup.global_constraints.
  now rewrite <- universes, <- extension.
Qed.

(** A constant lookup keeps its universe declaration and translates its type.
    This fact uses only declaration agreement, not typing preservation. *)
Lemma translation_declared_constant Σ ΣP kn constant :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 kn constant ->
  ∑ constantP,
    PCUICAst.PCUICLookup.declared_constant ΣP.1 kn constantP ×
    (constantP.(PCUICAst.PCUICEnvironment.cst_universes) =
      constant.(PElimAst.PElimEnvironment.cst_universes)) ×
    (translate_term translate_eliminator ΣP
      constant.(PElimAst.PElimEnvironment.cst_type) =
      Some constantP.(PCUICAst.PCUICEnvironment.cst_type)).
Proof.
  intros agreement declared.
  destruct (translation_declared _ _ _ agreement kn _ declared)
    as [declarationP [declaredP translated]].
  cbn [PElimToPCUIC.translate_global_decl] in translated.
  unfold DeclarationTranslation.translate_constant_body in translated.
  destruct (translate_term translate_eliminator ΣP
    constant.(PElimAst.PElimEnvironment.cst_type)) as [ty|] eqn:type_translation;
    [|discriminate].
  destruct constant.(PElimAst.PElimEnvironment.cst_body) as [body|] eqn:body_shape.
  - destruct (translate_term translate_eliminator ΣP body) as [bodyP|]
      eqn:body_translation; [|discriminate].
    inversion translated; subst declarationP.
    eexists. split; [exact declaredP|]. split; reflexivity.
  - inversion translated; subst declarationP.
    eexists. split; [exact declaredP|]. split; reflexivity.
Qed.

(** Recover a translated block from a source declaration. Component and
    constructor lookups can then be transported through its structural maps. *)
Lemma translation_declared_minductive Σ ΣP kn mib :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.declared_minductive Σ.1 kn mib ->
  ∑ mibP,
    PCUICAst.PCUICLookup.declared_minductive ΣP.1 kn mibP ×
    (translate_mutual_inductive_body translate_eliminator ΣP kn mib = Some mibP).
Proof.
  intros agreement declared.
  destruct (translation_declared _ _ _ agreement kn _ declared)
    as [declarationP [declaredP translated]].
  cbn [PElimToPCUIC.translate_global_decl] in translated.
  destruct (translate_mutual_inductive_body translate_eliminator ΣP kn mib)
    as [mibP|] eqn:block_translation; [|discriminate].
  inversion translated; subst declarationP.
  exists mibP. split; [exact declaredP|reflexivity].
Qed.

(** The induction invariant records successful syntax traversal together
    with the target derivation, using one target environment throughout. *)
Definition translated_typing (ΣP : PCUICAst.PCUICEnvironment.global_env_ext)
    (Γ : PElimAst.PElimEnvironment.context) (t A : PElimAst.term) : Type :=
  ∑ ΓP tP AP,
    (translate_context translate_eliminator ΣP Γ = Some ΓP) ×
    (translate_term translate_eliminator ΣP t = Some tP) ×
    (translate_term translate_eliminator ΣP A = Some AP) ×
    PCUICTyping.typing ΣP ΓP tP AP.

(** Comparison translation produces the intermediate terms as well as the
    endpoints. In particular, transitivity never assumes that its middle term
    was supplied as a successful translation by the caller. *)
Definition translated_comparison (ΣP : PCUICAst.PCUICEnvironment.global_env_ext)
    (Γ : PElimAst.PElimEnvironment.context)
    (t u A : PElimAst.term) : Type :=
  ∑ ΓP tP uP AP,
    (translate_context translate_eliminator ΣP Γ = Some ΓP) ×
    (translate_term translate_eliminator ΣP t = Some tP) ×
    (translate_term translate_eliminator ΣP u = Some uP) ×
    (translate_term translate_eliminator ΣP A = Some AP) ×
    PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP tP uP AP.

(** Determinism identifies the witnesses produced by separate comparison
    premises with the context and terms already chosen by their caller. *)
Lemma translated_comparison_at_context ΣP Γ ΓP t u A :
  translate_context translate_eliminator ΣP Γ = Some ΓP ->
  translated_comparison ΣP Γ t u A ->
  ∑ tP uP AP,
    (translate_term translate_eliminator ΣP t = Some tP) ×
    (translate_term translate_eliminator ΣP u = Some uP) ×
    (translate_term translate_eliminator ΣP A = Some AP) ×
    PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP tP uP AP.
Proof.
  intros context_translation [ΓP' [tP [uP [AP
    [context_translation' [left_translation [right_translation
      [type_translation compared]]]]]]]].
  rewrite context_translation in context_translation'.
  inversion context_translation'; subst ΓP'.
  exists tP, uP, AP. repeat split; assumption.
Qed.

(** A translated sorting derivation retains its exact recorded sort. *)
Lemma translated_sorting ΣP Γ A s :
  translated_typing ΣP Γ A (PElimAst.tSort s) ->
  ∑ ΓP AP,
    (translate_context translate_eliminator ΣP Γ = Some ΓP) ×
    (translate_term translate_eliminator ΣP A = Some AP) ×
    PCUICTyping.typing ΣP ΓP AP (PCUICAst.tSort s).
Proof.
  intros [ΓP [AP [sortP [context_translation [type_translation
    [sort_translation sorted]]]]]].
  cbn in sort_translation. inversion sort_translation; subst sortP.
  exists ΓP, AP. repeat split; assumption.
Qed.

(** Independent premises over the same source context use the same target
    context, because the syntax traversal is a function. *)
Lemma translated_typing_at_context ΣP Γ ΓP t A :
  translate_context translate_eliminator ΣP Γ = Some ΓP ->
  translated_typing ΣP Γ t A ->
  ∑ tP AP,
    (translate_term translate_eliminator ΣP t = Some tP) ×
    (translate_term translate_eliminator ΣP A = Some AP) ×
    PCUICTyping.typing ΣP ΓP tP AP.
Proof.
  intros context_translation [ΓP' [tP [AP
    [context_translation' [term_translation [type_translation typed]]]]]].
  rewrite context_translation in context_translation'.
  inversion context_translation'; subst ΓP'.
  exists tP, AP. repeat split; assumption.
Qed.

(** Specialize a sorted-type induction result to the context already chosen
    by another premise of the same rule. *)
Lemma translated_sorting_at_context ΣP Γ ΓP A s :
  translate_context translate_eliminator ΣP Γ = Some ΓP ->
  translated_typing ΣP Γ A (PElimAst.tSort s) ->
  ∑ AP,
    (translate_term translate_eliminator ΣP A = Some AP) ×
    PCUICTyping.typing ΣP ΓP AP (PCUICAst.tSort s).
Proof.
  intros context_translation translated.
  destruct (translated_typing_at_context _ _ _ _ _ context_translation translated)
    as [AP [sortP [type_translation [sort_translation sorted]]]].
  cbn in sort_translation. inversion sort_translation; subst sortP.
  exists AP. split; assumption.
Qed.

Section LocalRules.
Context (intermediate : PElimToPCUICIntermediateSpecification pelim_positivity
  scheme translate_eliminator).

(** The new source constructor is handled exactly at the generated type:
    its sorting premise has already been translated by induction. *)
Lemma translation_eliminator_typing Σ ΣP Γ ind u s mib idecl T q :
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
  PElimEnvironmentTyping.PElimLookup.consistent_instance_ext Σ
    mib.(PElimAst.PElimEnvironment.ind_universes) u ->
  PElimEnvironmentTyping.PElimLookup.wf_sort Σ s ->
  forallb (fun component => is_allowed_ind_elimination
    component.(PElimAst.PElimEnvironment.ind_kelim) s)
    mib.(PElimAst.PElimEnvironment.ind_bodies) = true ->
  PElimEliminators.generate_eliminator_type scheme Σ mib ind u s = Some T ->
  translated_typing ΣP Γ T (PElimAst.tSort q) ->
  translated_typing ΣP Γ (PElimAst.tElim ind u s) T.
Proof.
  intros source_wf target_wf agreement declared instance_valid sort_valid
    allowed generated translated_type.
  destruct (translated_sorting _ _ _ _ translated_type)
    as [ΓP [TP [context_translation [type_translation type_sorted]]]].
  assert (expansion : ∑ body,
    (translate_eliminator ΣP ind u s = Some body) ×
    PCUICTyping.typing ΣP ΓP body TP).
  { eapply eliminator_translation_typing with
      (Σ := Σ) (Γ := Γ) (mib := mib) (idecl := idecl) (T := T) (q := q);
      eassumption. }
  destruct expansion as [body [expanded typed]].
  exists ΓP, body, TP. repeat split; assumption.
Qed.

(** Local substitution commutes with expansion because eliminators are closed
    in their ambient local context. *)
Lemma translation_subst0 ΣP arg argP body bodyP :
  PCUICTyping.wf_ext ΣP ->
  translate_term translate_eliminator ΣP arg = Some argP ->
  translate_term translate_eliminator ΣP body = Some bodyP ->
  translate_term translate_eliminator ΣP (PElimAst.subst [arg] 0 body) =
    Some (PCUICAst.subst [argP] 0 bodyP).
Proof.
  intros target_wf argument_translation body_translation.
  assert (closed_expansions : forall ind u s expansion,
    translate_eliminator ΣP ind u s = Some expansion ->
    PCUICAst.closedn 0 expansion = true).
  { intros. eapply eliminator_translation_closed; eassumption. }
  rewrite (translate_term_subst translate_eliminator ΣP closed_expansions
    [arg] [argP] body 0).
  - now rewrite body_translation.
  - cbn. now rewrite argument_translation.
Qed.

(** Local lookup follows the translated context entry, and expansion commutes
    with the lift used by the variable typing rule. *)
Lemma translation_rel_typing ΣP Γ ΓP n declaration :
  PCUICTyping.wf_ext ΣP ->
  translate_context translate_eliminator ΣP Γ = Some ΓP ->
  PCUICAst.PCUICEnvTyping.All_local_env
    (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΓP ->
  nth_error Γ n = Some declaration ->
  ∑ AP,
    (translate_term translate_eliminator ΣP
      (PElimAst.lift (S n) 0 declaration.(decl_type)) = Some AP) ×
    PCUICTyping.typing ΣP ΓP (PCUICAst.tRel n) AP.
Proof.
  intros target_wf context_translation context_wf lookup.
  destruct (translate_context_nth_error translate_eliminator ΣP Γ ΓP n
    declaration context_translation lookup)
    as [declarationP [lookupP [name [recorded [type_translation body_translation]]]]].
  assert (closed_expansions : forall ind u s expansion,
    translate_eliminator ΣP ind u s = Some expansion ->
    PCUICAst.closedn 0 expansion = true).
  { intros. eapply eliminator_translation_closed; eassumption. }
  exists (PCUICAst.lift (S n) 0 declarationP.(decl_type)). split.
  - rewrite (translate_term_lift translate_eliminator ΣP closed_expansions).
    now rewrite type_translation.
  - eapply PCUICTyping.type_Rel; eassumption.
Qed.

(** Sort annotations and their successors are shared by the two calculi. *)
Lemma translation_sort_typing Σ ΣP ΓP s :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PCUICAst.PCUICEnvTyping.All_local_env
    (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΓP ->
  PElimEnvironmentTyping.PElimLookup.wf_sort Σ s ->
  PCUICTyping.typing ΣP ΓP (PCUICAst.tSort s) (PCUICAst.tSort (Sort.super s)).
Proof.
  intros agreement context_wf sort_wf.
  apply PCUICTyping.type_Sort; [exact context_wf|].
  eapply translation_wf_sort; eassumption.
Qed.

(** Relevance and the stored sort are copied, while the domain's sorting is
    supplied by the recursive typing argument. *)
Lemma translation_assumption_sorting Σ Γ ΣP ΓP (na : aname) A AP s :
  PElimEnvTyping.lift_typing
    (PElimTyping.typing scheme) Σ Γ
    (j_vass_s na A s) ->
  PCUICTyping.typing ΣP ΓP AP (PCUICAst.tSort s) ->
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing ΣP ΓP
    (j_vass_s na AP s).
Proof.
  intros [_ [q [domain_typing [[recorded relevance]]]]] translated_sorting.
  cbn in recorded. subst q.
  split; [exact tt|]. exists s. split; [exact translated_sorting|].
  constructor. split; [reflexivity|exact relevance].
Qed.

(** Rebuild products from the translated domain and codomain derivations. *)
Lemma translation_product_typing Σ Γ ΣP ΓP na A AP B BP sA sB :
  translate_term translate_eliminator ΣP A = Some AP ->
  translate_term translate_eliminator ΣP B = Some BP ->
  PElimEnvTyping.lift_typing
    (PElimTyping.typing scheme) Σ Γ
    (j_vass_s na A sA) ->
  PCUICTyping.typing ΣP ΓP AP (PCUICAst.tSort sA) ->
  PCUICTyping.typing ΣP (PCUICAst.PCUICEnvironment.vass na sA AP :: ΓP)
    BP (PCUICAst.tSort sB) ->
  (translate_term translate_eliminator ΣP (PElimAst.tProd na sA sB A B) =
    Some (PCUICAst.tProd na sA sB AP BP)) ×
  PCUICTyping.typing ΣP ΓP (PCUICAst.tProd na sA sB AP BP)
    (PCUICAst.tSort (Sort.sort_of_product sA sB)).
Proof.
  intros domain_translation codomain_translation domain_sorting
    translated_domain_sorting translated_codomain_sorting.
  split.
  - cbn. now rewrite domain_translation, codomain_translation.
  - apply PCUICTyping.type_Prod.
    + eapply translation_assumption_sorting with (Σ := Σ) (Γ := Γ) (A := A); eassumption.
    + exact translated_codomain_sorting.
Qed.

(** Lambda reconstruction uses the same translated declaration for the body
    and its annotated codomain. *)
Lemma translation_lambda_typing Σ Γ ΣP ΓP na A AP B BP body bodyP sA sB :
  translate_term translate_eliminator ΣP A = Some AP ->
  translate_term translate_eliminator ΣP B = Some BP ->
  translate_term translate_eliminator ΣP body = Some bodyP ->
  PElimEnvTyping.lift_typing
    (PElimTyping.typing scheme) Σ Γ
    (j_vass_s na A sA) ->
  PCUICTyping.typing ΣP ΓP AP (PCUICAst.tSort sA) ->
  PCUICTyping.typing ΣP (PCUICAst.PCUICEnvironment.vass na sA AP :: ΓP)
    BP (PCUICAst.tSort sB) ->
  PCUICTyping.typing ΣP (PCUICAst.PCUICEnvironment.vass na sA AP :: ΓP)
    bodyP BP ->
  (translate_term translate_eliminator ΣP
    (PElimAst.tLambda na sA sB A B body) =
    Some (PCUICAst.tLambda na sA sB AP BP bodyP)) ×
  PCUICTyping.typing ΣP ΓP (PCUICAst.tLambda na sA sB AP BP bodyP)
    (PCUICAst.tProd na sA sB AP BP).
Proof.
  intros domain_translation codomain_translation body_translation domain_sorting
    translated_domain_sorting translated_codomain_sorting translated_body_typing.
  split.
  - cbn. now rewrite domain_translation, codomain_translation, body_translation.
  - apply PCUICTyping.type_Lambda.
    + eapply translation_assumption_sorting with (Σ := Σ) (Γ := Γ) (A := A); eassumption.
    + exact translated_codomain_sorting.
    + exact translated_body_typing.
Qed.

(** The application's result type follows from the syntactic substitution
    law; no substitution theorem for target typing is needed here. *)
Lemma translation_application_typing Σ Γ ΣP ΓP na A AP B BP f fP arg argP sA sB :
  PCUICTyping.wf_ext ΣP ->
  translate_term translate_eliminator ΣP A = Some AP ->
  translate_term translate_eliminator ΣP B = Some BP ->
  translate_term translate_eliminator ΣP f = Some fP ->
  translate_term translate_eliminator ΣP arg = Some argP ->
  PElimEnvTyping.lift_typing
    (PElimTyping.typing scheme) Σ Γ
    (j_vass_s na A sA) ->
  PCUICTyping.typing ΣP ΓP AP (PCUICAst.tSort sA) ->
  PCUICTyping.typing ΣP (PCUICAst.PCUICEnvironment.vass na sA AP :: ΓP)
    BP (PCUICAst.tSort sB) ->
  PCUICTyping.typing ΣP ΓP fP (PCUICAst.tProd na sA sB AP BP) ->
  PCUICTyping.typing ΣP ΓP argP AP ->
  (translate_term translate_eliminator ΣP
    (PElimAst.tApp na sA sB A B f arg) =
    Some (PCUICAst.tApp na sA sB AP BP fP argP)) ×
  (translate_term translate_eliminator ΣP (PElimAst.subst [arg] 0 B) =
    Some (PCUICAst.subst [argP] 0 BP)) ×
  PCUICTyping.typing ΣP ΓP (PCUICAst.tApp na sA sB AP BP fP argP)
    (PCUICAst.subst [argP] 0 BP).
Proof.
  intros target_wf domain_translation codomain_translation function_translation
    argument_translation domain_sorting translated_domain_sorting
    translated_codomain_sorting function_typing argument_typing.
  split.
  - cbn. now rewrite domain_translation, codomain_translation,
      function_translation, argument_translation.
  - split.
    + eapply translation_subst0; eassumption.
    + eapply PCUICTyping.type_App.
      * eapply translation_assumption_sorting with (Σ := Σ) (Γ := Γ) (A := A); eassumption.
      * exact translated_codomain_sorting.
      * exact function_typing.
      * exact argument_typing.
Qed.

(** A local definition keeps the stored sort/relevance evidence and uses
    the translated value and type derivations. *)
Lemma translation_definition_sorting Σ Γ ΣP ΓP (na : aname) value ty valueP tyP s :
  PElimEnvTyping.lift_typing
    (PElimTyping.typing scheme) Σ Γ
    (Judge (Some value) ty (Some s) (Some na.(binder_relevance))) ->
  PCUICTyping.typing ΣP ΓP valueP tyP ->
  PCUICTyping.typing ΣP ΓP tyP (PCUICAst.tSort s) ->
  PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing ΣP ΓP
    (Judge (Some valueP) tyP (Some s) (Some na.(binder_relevance))).
Proof.
  intros [_ [q [type_sorting [[recorded relevance]]]]]
    translated_value_typing translated_type_sorting.
  cbn in recorded. subst q.
  split; [exact translated_value_typing|].
  exists s. split; [exact translated_type_sorting|].
  constructor. split; [reflexivity|exact relevance].
Qed.

(** A let is checked by the same source rule after translation. Its displayed
    result is obtained by commuting translation with the one substitution. *)
Lemma translation_let_typing Σ Γ ΣP ΓP na value valueP ty tyP
    body bodyP result resultP s sResult :
  PCUICTyping.wf_ext ΣP ->
  translate_term translate_eliminator ΣP value = Some valueP ->
  translate_term translate_eliminator ΣP ty = Some tyP ->
  translate_term translate_eliminator ΣP body = Some bodyP ->
  translate_term translate_eliminator ΣP result = Some resultP ->
  PElimEnvTyping.lift_typing
    (PElimTyping.typing scheme) Σ Γ
    (Judge (Some value) ty (Some s) (Some na.(binder_relevance))) ->
  PCUICTyping.typing ΣP ΓP valueP tyP ->
  PCUICTyping.typing ΣP ΓP tyP (PCUICAst.tSort s) ->
  PCUICTyping.typing ΣP (PCUICAst.PCUICEnvironment.vdef na s valueP tyP :: ΓP)
    resultP (PCUICAst.tSort sResult) ->
  PCUICTyping.typing ΣP (PCUICAst.PCUICEnvironment.vdef na s valueP tyP :: ΓP)
    bodyP resultP ->
  (translate_term translate_eliminator ΣP
    (PElimAst.tLetIn na s value ty body result) =
    Some (PCUICAst.tLetIn na s valueP tyP bodyP resultP)) ×
  (translate_term translate_eliminator ΣP (PElimAst.subst [value] 0 result) =
    Some (PCUICAst.subst [valueP] 0 resultP)) ×
  PCUICTyping.typing ΣP ΓP (PCUICAst.tLetIn na s valueP tyP bodyP resultP)
    (PCUICAst.subst [valueP] 0 resultP).
Proof.
  intros target_wf value_translation type_translation body_translation
    result_translation value_sorting translated_value_typing translated_type_sorting
    translated_result_sorting translated_body_typing.
  split.
  - cbn. now rewrite value_translation, type_translation,
      body_translation, result_translation.
  - split.
    + eapply translation_subst0; eassumption.
    + eapply PCUICTyping.type_LetIn.
      * eapply translation_definition_sorting with
          (Σ := Σ) (Γ := Γ) (value := value) (ty := ty); eassumption.
      * exact translated_result_sorting.
      * exact translated_body_typing.
Qed.

(** Fold the induction hypotheses stored in a source local context. This
    reconstructs formation independently of the rule using that context. *)
Lemma translation_local_context Σ ΣP Γ :
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing_conj
      (PElimTyping.typing scheme Σ)
      (translated_typing ΣP)) Γ ->
  ∑ ΓP,
    (translate_context translate_eliminator ΣP Γ = Some ΓP) ×
    PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΓP.
Proof.
  intros formed. induction formed as
    [|Γ na s A formed [ΓP [context_translation context_formed]] domain
     |Γ na s value A formed [ΓP [context_translation context_formed]] definition].
  - exists []. split; [reflexivity|constructor].
  - destruct domain as [_ [q [[source_sorting translated_domain] [[recorded relevance]]]]].
    cbn in recorded. subst q.
    destruct (translated_sorting _ _ _ _ translated_domain)
      as [ΓP' [AP [context_translation' [type_translation type_sorted]]]].
    cbn in type_translation.
    rewrite context_translation in context_translation'.
    inversion context_translation'; subst ΓP'.
    exists (PCUICAst.PCUICEnvironment.vass na s AP :: ΓP). split.
    + change ((mlet ΔP <- translate_context translate_eliminator ΣP Γ ;;
        mlet declarationP <- DeclarationTranslation.translate_decl
          (fun _ => translate_term translate_eliminator ΣP) (0 + #|Γ|)
          (PElimAst.PElimEnvironment.vass na s A) ;;
        Some (declarationP :: ΔP)) =
        Some (PCUICAst.PCUICEnvironment.vass na s AP :: ΓP)).
      rewrite context_translation. unfold DeclarationTranslation.translate_decl.
      cbn.
      now rewrite type_translation.
    + constructor; [exact context_formed|].
      split; [exact tt|]. exists s. split; [exact type_sorted|].
      constructor. split; [reflexivity|exact relevance].
  - destruct definition as [[source_value translated_value]
      [q [[source_sorting translated_domain] [[recorded relevance]]]]].
    cbn in recorded. subst q.
    destruct (translated_sorting _ _ _ _ translated_domain)
      as [ΓP' [AP [context_translation' [type_translation type_sorted]]]].
    destruct translated_value as [ΓP'' [valueP [AP'
      [context_translation'' [value_translation [type_translation' value_typed]]]]]].
    cbn in type_translation, value_translation, type_translation'.
    rewrite context_translation in context_translation', context_translation''.
    inversion context_translation'; subst ΓP'.
    inversion context_translation''; subst ΓP''.
    rewrite type_translation in type_translation'. inversion type_translation'; subst AP'.
    exists (PCUICAst.PCUICEnvironment.vdef na s valueP AP :: ΓP). split.
    + change ((mlet ΔP <- translate_context translate_eliminator ΣP Γ ;;
        mlet declarationP <- DeclarationTranslation.translate_decl
          (fun _ => translate_term translate_eliminator ΣP) (0 + #|Γ|)
          (PElimAst.PElimEnvironment.vdef na s value A) ;;
        Some (declarationP :: ΔP)) =
        Some (PCUICAst.PCUICEnvironment.vdef na s valueP AP :: ΓP)).
      rewrite context_translation. unfold DeclarationTranslation.translate_decl.
      cbn.
      now rewrite type_translation, value_translation.
    + constructor; [exact context_formed|].
      split; [exact value_typed|]. exists s. split; [exact type_sorted|].
      constructor. split; [reflexivity|exact relevance].
Qed.

(** Constants are reconstructed from declaration lookup and the universe
    syntax law. No source universe-instantiation typing theorem is required. *)
Lemma translation_constant_typing Σ ΣP Γ kn u constant :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing_conj
      (PElimTyping.typing scheme Σ)
      (translated_typing ΣP)) Γ ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 kn constant ->
  PElimEnvironmentTyping.PElimLookup.consistent_instance_ext Σ
    constant.(PElimAst.PElimEnvironment.cst_universes) u ->
  translated_typing ΣP Γ (PElimAst.tConst kn u)
    (PElimAst.subst_instance_constr u constant.(PElimAst.PElimEnvironment.cst_type)).
Proof.
  intros agreement context_formed declared instance_valid.
  destruct (translation_local_context _ _ _ context_formed)
    as [ΓP [context_translation context_formedP]].
  destruct (translation_declared_constant _ _ _ _ agreement declared)
    as [constantP [declaredP [universes type_translation]]].
  assert (universe_law : forall ind v s,
    translate_eliminator ΣP ind (subst_instance_instance u v) (subst_instance_sort u s) =
    option_map (PCUICAst.subst_instance_constr u) (translate_eliminator ΣP ind v s)).
  { intros. eapply eliminator_translation_universes. exact intermediate. }
  exists ΓP, (PCUICAst.tConst kn u),
    (PCUICAst.subst_instance_constr u constantP.(PCUICAst.PCUICEnvironment.cst_type)).
  split; [exact context_translation|]. split; [reflexivity|]. split.
  - rewrite (translate_term_universes_all translate_eliminator ΣP u universe_law),
      type_translation. reflexivity.
  - eapply PCUICTyping.type_Const.
    + exact context_formedP.
    + exact declaredP.
    + rewrite universes. eapply translation_consistent_instance; eassumption.
Qed.

End LocalRules.

End Preservation.

(* Environment preservation and final assembly follow the local preservation
   theorem. This boundary is also the safe append point for that independent
   proof section. *)

Section EnvironmentPreservation.
Context {cf : checker_flags}.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Global formation is assembled oldest declaration first. The step transports
    one declaration over already formed prefixes; it does not assume preservation
    for the extended environment that this induction constructs. *)
Lemma translation_global_declarations
    (declaration_step : forall univs retro declarations declarationsP kn declaration,
      Box (PElimEnvironmentTyping.PElimGlobalMaps.on_global_univs univs) ->
      DeclarationTranslation.translate_global_declarations
        (translate_global_decl translate_eliminator) univs retro declarations =
        Some declarationsP ->
      @PElimEnvironmentTyping.PElimGlobalMaps.on_global_decls
        (pelim_positivity)
        (PElimEnvironmentTyping.PElimEnvTyping.lift_typing
          (PElimTyping.typing scheme))
        univs retro declarations ->
      PCUICAst.PCUICGlobalMaps.on_global_decls
        (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing)
        univs retro declarationsP ->
      @PElimEnvironmentTyping.PElimGlobalMaps.on_global_decls_data
        (pelim_positivity)
        (PElimEnvironmentTyping.PElimEnvTyping.lift_typing
          (PElimTyping.typing scheme))
        univs retro declarations kn declaration ->
      ∑ declarationP,
        (translate_global_decl translate_eliminator
          (PCUICAst.PCUICEnvironment.mk_global_env univs declarationsP retro,
            DeclarationTranslation.declaration_universes declaration)
          kn declaration = Some declarationP) ×
        PCUICAst.PCUICGlobalMaps.on_global_decls_data
          (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing)
          univs retro declarationsP kn declarationP)
    univs retro declarations :
  Box (PElimEnvironmentTyping.PElimGlobalMaps.on_global_univs univs) ->
  @PElimEnvironmentTyping.PElimGlobalMaps.on_global_decls
    (pelim_positivity)
    (PElimEnvironmentTyping.PElimEnvTyping.lift_typing
      (PElimTyping.typing scheme))
    univs retro declarations ->
  ∑ declarationsP,
    (DeclarationTranslation.translate_global_declarations
      (translate_global_decl translate_eliminator) univs retro declarations =
      Some declarationsP) ×
    PCUICAst.PCUICGlobalMaps.on_global_decls
      (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing)
      univs retro declarationsP.
Proof.
  intros universes_formed formed.
  induction formed as [|declarations kn declaration formed ih data].
  - exists []. split; [reflexivity|constructor].
  - destruct ih as [declarationsP [translated formedP]].
    destruct (declaration_step _ _ _ _ _ _ universes_formed translated formed formedP data)
      as [declarationP [translated_declaration dataP]].
    exists ((kn, declarationP) :: declarationsP). split.
    + change (DeclarationTranslation.translate_global_declarations
        (translate_global_decl translate_eliminator) univs retro
        ((kn, declaration) :: declarations) = Some ((kn, declarationP) :: declarationsP)).
      cbn [DeclarationTranslation.translate_global_declarations].
      rewrite translated. cbn. now rewrite translated_declaration.
    + constructor; assumption.
Qed.

End EnvironmentPreservation.

Section BlockTranslation.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** The information used to type an inductive head is translated before any
    constructor payload is exposed. *)
Definition translated_inductive_signature Σ
    (idecl : PElimAst.PElimEnvironment.one_inductive_body)
    (ideclP : PCUICAst.PCUICEnvironment.one_inductive_body) : Prop :=
  translate_context translate_eliminator Σ idecl.(PElimAst.PElimEnvironment.ind_indices) =
    Some ideclP.(PCUICAst.PCUICEnvironment.ind_indices) /\
  translate_term translate_eliminator Σ idecl.(PElimAst.PElimEnvironment.ind_type) =
    Some ideclP.(PCUICAst.PCUICEnvironment.ind_type) /\
  ideclP.(PCUICAst.PCUICEnvironment.ind_sort) =
    idecl.(PElimAst.PElimEnvironment.ind_sort) /\
  ideclP.(PCUICAst.PCUICEnvironment.ind_type_sort) =
    idecl.(PElimAst.PElimEnvironment.ind_type_sort) /\
  ideclP.(PCUICAst.PCUICEnvironment.ind_relevance) =
    idecl.(PElimAst.PElimEnvironment.ind_relevance).

(** The structural component map translates its telescope and keeps its sorts. *)
Lemma translation_component_signature Σ nparams nprojectionparams idecl ideclP :
  DeclarationTranslation.translate_one_inductive_body
    (fun _ => translate_term translate_eliminator Σ)
    nparams nprojectionparams idecl = Some ideclP ->
  translated_inductive_signature Σ idecl ideclP.
Proof.
  unfold DeclarationTranslation.translate_one_inductive_body.
  destruct (DeclarationTranslation.translate_context
    (fun _ => translate_term translate_eliminator Σ) nparams
    idecl.(PElimAst.PElimEnvironment.ind_indices)) as [indicesP|] eqn:indices;
    [|discriminate].
  destruct (translate_term translate_eliminator Σ
    idecl.(PElimAst.PElimEnvironment.ind_type)) as [typeP|] eqn:arity_type;
    [|discriminate].
  destruct (map_option_out _) as [constructorsP|]; [|discriminate].
  destruct (map_option_out _) as [projectionsP|]; [|discriminate].
  intros translated. inversion translated; subst ideclP.
  unfold translated_inductive_signature. cbn. repeat split; try reflexivity.
  - unfold translate_context.
    rewrite (translate_context_depth translate_eliminator Σ 0 nparams).
    exact indices.
  - exact arity_type.
Qed.

(** Completing a component preserves the signature established at the arity
    stage, regardless of the environment used for its constructor payloads. *)
Lemma translation_complete_signature Σ staged params idecl arity component :
  translated_inductive_signature Σ idecl arity ->
  complete_inductive_body translate_eliminator staged params idecl arity = Some component ->
  translated_inductive_signature Σ idecl component.
Proof.
  intros signature. unfold complete_inductive_body.
  destruct (map_option_out _) as [constructorsP|]; [|discriminate].
  destruct (map_option_out _) as [projectionsP|]; [|discriminate].
  intros translated. inversion translated; subst component. exact signature.
Qed.

(** Completion copies the elimination permission and preserves the number of
    constructor/projection entries. In particular, empty payloads remain empty. *)
Lemma translation_complete_metadata staged params idecl arity component :
  complete_inductive_body translate_eliminator staged params idecl arity = Some component ->
  (component.(PCUICAst.PCUICEnvironment.ind_kelim) =
    idecl.(PElimAst.PElimEnvironment.ind_kelim)) ×
  (#|component.(PCUICAst.PCUICEnvironment.ind_ctors)| =
    #|idecl.(PElimAst.PElimEnvironment.ind_ctors)|) ×
  (#|component.(PCUICAst.PCUICEnvironment.ind_projs)| =
    #|idecl.(PElimAst.PElimEnvironment.ind_projs)|).
Proof.
  unfold complete_inductive_body.
  destruct (map_option_out _) as [constructorsP|] eqn:constructors; [|discriminate].
  match goal with
  | |- context [map_option_out ?choices] =>
      destruct (map_option_out choices) as [projectionsP|] eqn:projections
  end; [|discriminate].
  intros translated. inversion translated; subst component. cbn.
  split; [reflexivity|]. split.
  - pose proof (map_option_out_length _ _ constructors) as count.
    rewrite length_map in count. symmetry. exact count.
  - pose proof (map_option_out_length _ _ projections) as count.
    rewrite length_map in count. symmetry. exact count.
Qed.

(** Arity traversal relates signatures component by component, in their
    original order. Constructor and projection lists are absent at this stage. *)
Lemma translation_arity_signatures Σ nparams nprojectionparams components arities :
  map_option_out (map
    (DeclarationTranslation.translate_one_inductive_body
      (fun _ => translate_term translate_eliminator Σ) nparams nprojectionparams)
    (map PElimAst.PElimEnvironment.arities_body components)) = Some arities ->
  All2 (translated_inductive_signature Σ) components arities.
Proof.
  induction components as [|idecl components ih] in arities |- *; cbn [map].
  - intros translated. inversion translated. constructor.
  - cbn [map_option_out].
    destruct (DeclarationTranslation.translate_one_inductive_body
      (fun _ => translate_term translate_eliminator Σ) nparams nprojectionparams
      (PElimAst.PElimEnvironment.arities_body idecl)) as [arity|] eqn:head;
      [|discriminate].
    destruct (map_option_out _) as [tail|] eqn:rest; [|discriminate].
    intros translated. inversion translated; subst arities. constructor.
    + exact (translation_component_signature _ _ _ _ _ head).
    + exact (ih _ eq_refl).
Qed.

(** Finishing payloads leaves the componentwise signature relation intact. *)
Lemma translation_complete_signatures Σ staged params components arities result :
  All2 (translated_inductive_signature Σ) components arities ->
  map_option_out (map2i (fun _ =>
    complete_inductive_body translate_eliminator staged params) components arities) =
    Some result ->
  All2 (translated_inductive_signature Σ) components result.
Proof.
  unfold map2i. generalize 0 as start.
  intros start signatures. induction signatures as
    [|idecl arity components arities signature signatures ih] in start, result |- *.
  - cbn. intros translated. inversion translated. constructor.
  - cbn [map2i_rec map_option_out].
    destruct (complete_inductive_body translate_eliminator staged params idecl arity)
      as [component|] eqn:head; [|discriminate].
    destruct (map_option_out _) as [tail|] eqn:rest; [|discriminate].
    intros translated. inversion translated; subst result. constructor.
    + exact (translation_complete_signature _ _ _ _ _ _ signature head).
    + exact (ih _ (S start) rest).
Qed.

(** Payload metadata follows source component order, independently of the
    arity contents or of the environment used to translate constructor types. *)
Lemma translation_complete_metadata_all2 staged params components arities result :
  #|components| = #|arities| ->
  map_option_out (map2i (fun _ =>
    complete_inductive_body translate_eliminator staged params) components arities) =
    Some result ->
  All2 (fun idecl component =>
    (component.(PCUICAst.PCUICEnvironment.ind_kelim) =
      idecl.(PElimAst.PElimEnvironment.ind_kelim)) ×
    (#|component.(PCUICAst.PCUICEnvironment.ind_ctors)| =
      #|idecl.(PElimAst.PElimEnvironment.ind_ctors)|) ×
    (#|component.(PCUICAst.PCUICEnvironment.ind_projs)| =
      #|idecl.(PElimAst.PElimEnvironment.ind_projs)|)) components result.
Proof.
  unfold map2i. generalize 0 as start.
  intros start. induction components as [|idecl components ih] in arities, result, start |- *;
    destruct arities as [|arity arities]; cbn [length]; try discriminate.
  - intros _ translated. inversion translated. constructor.
  - intros count. injection count as count.
    cbn [map2i_rec map_option_out].
    destruct (complete_inductive_body translate_eliminator staged params idecl arity)
      as [component|] eqn:head; [|discriminate].
    destruct (map_option_out _) as [tail|] eqn:rest; [|discriminate].
    intros translated. inversion translated; subst result. constructor.
    + exact (translation_complete_metadata _ _ _ _ _ head).
    + exact (ih _ _ (S start) count rest).
Qed.

(** Inductive-head typing only uses signatures, all translated at the original
    environment view; staging affects constructors and projections alone. *)
Lemma translation_block_signatures Σ kn mib mibP :
  translate_mutual_inductive_body translate_eliminator Σ kn mib = Some mibP ->
  All2 (translated_inductive_signature Σ)
    mib.(PElimAst.PElimEnvironment.ind_bodies)
    mibP.(PCUICAst.PCUICEnvironment.ind_bodies).
Proof.
  unfold translate_mutual_inductive_body,
    DeclarationTranslation.translate_mutual_inductive_body.
  destruct (DeclarationTranslation.translate_context
    (fun _ => translate_term translate_eliminator Σ) 0
    (PElimAst.PElimEnvironment.arities_decl mib).(PElimAst.PElimEnvironment.ind_params))
    as [paramsP|] eqn:parameters; [|discriminate].
  destruct (map_option_out _) as [aritiesP|] eqn:arities; [|discriminate].
  cbn.
  match goal with
  | |- context [map_option_out ?choices] =>
      destruct (map_option_out choices) as [bodiesP|] eqn:bodies
  end; [|discriminate].
  intros translated. inversion translated; subst mibP. cbn.
  eapply translation_complete_signatures; [|exact bodies].
  eapply translation_arity_signatures. exact arities.
Qed.

(** The completed block retains elimination permissions and payload sizes.
    This transfers constructor/projection emptiness without staging arguments. *)
Lemma translation_block_payload_metadata Σ kn mib mibP :
  translate_mutual_inductive_body translate_eliminator Σ kn mib = Some mibP ->
  All2 (fun idecl component =>
    (component.(PCUICAst.PCUICEnvironment.ind_kelim) =
      idecl.(PElimAst.PElimEnvironment.ind_kelim)) ×
    (#|component.(PCUICAst.PCUICEnvironment.ind_ctors)| =
      #|idecl.(PElimAst.PElimEnvironment.ind_ctors)|) ×
    (#|component.(PCUICAst.PCUICEnvironment.ind_projs)| =
      #|idecl.(PElimAst.PElimEnvironment.ind_projs)|))
    mib.(PElimAst.PElimEnvironment.ind_bodies)
    mibP.(PCUICAst.PCUICEnvironment.ind_bodies).
Proof.
  unfold translate_mutual_inductive_body,
    DeclarationTranslation.translate_mutual_inductive_body.
  destruct (DeclarationTranslation.translate_context
    (fun _ => translate_term translate_eliminator Σ) 0
    (PElimAst.PElimEnvironment.arities_decl mib).(PElimAst.PElimEnvironment.ind_params))
    as [paramsP|] eqn:parameters; [|discriminate].
  destruct (map_option_out _) as [aritiesP|] eqn:arities; [|discriminate].
  cbn.
  match goal with
  | |- context [map_option_out ?choices] =>
      destruct (map_option_out choices) as [bodiesP|] eqn:bodies
  end; [|discriminate].
  intros translated. inversion translated; subst mibP. cbn.
  eapply translation_complete_metadata_all2; [|exact bodies].
  eapply All2_length. eapply translation_arity_signatures. exact arities.
Qed.

(** Completing constructors changes neither translated parameters nor the
    block's universe declaration. These belong to its earlier arity stage. *)
Lemma translation_block_parameters Σ kn mib mibP :
  translate_mutual_inductive_body translate_eliminator Σ kn mib = Some mibP ->
  (translate_context translate_eliminator Σ
    mib.(PElimAst.PElimEnvironment.ind_params) =
    Some mibP.(PCUICAst.PCUICEnvironment.ind_params)) ×
  (mibP.(PCUICAst.PCUICEnvironment.ind_universes) =
    mib.(PElimAst.PElimEnvironment.ind_universes)).
Proof.
  unfold translate_mutual_inductive_body.
  unfold DeclarationTranslation.translate_mutual_inductive_body.
  destruct (DeclarationTranslation.translate_context
    (fun _ => translate_term translate_eliminator Σ) 0
    (PElimAst.PElimEnvironment.arities_decl mib).(PElimAst.PElimEnvironment.ind_params))
    as [paramsP|] eqn:parameters; [|discriminate].
  destruct (map_option_out _) as [aritiesP|] eqn:arities; [|discriminate].
  cbn.
  match goal with
  | |- context [map_option_out ?choices] =>
      destruct (map_option_out choices) as [bodiesP|] eqn:bodies
  end; [|discriminate].
  intros translated. inversion translated; subst mibP.
  split; [exact parameters|reflexivity].
Qed.

(** Block-level metadata is copied, rather than inferred from translated terms. *)
Lemma translation_block_metadata Σ kn mib mibP :
  translate_mutual_inductive_body translate_eliminator Σ kn mib = Some mibP ->
  (mibP.(PCUICAst.PCUICEnvironment.ind_finite) =
    mib.(PElimAst.PElimEnvironment.ind_finite)) ×
  (mibP.(PCUICAst.PCUICEnvironment.ind_npars) =
    mib.(PElimAst.PElimEnvironment.ind_npars)) ×
  (mibP.(PCUICAst.PCUICEnvironment.ind_npars_rec) =
    mib.(PElimAst.PElimEnvironment.ind_npars_rec)) ×
  (mibP.(PCUICAst.PCUICEnvironment.ind_universes) =
    mib.(PElimAst.PElimEnvironment.ind_universes)) ×
  (mibP.(PCUICAst.PCUICEnvironment.ind_variance) =
    mib.(PElimAst.PElimEnvironment.ind_variance)).
Proof.
  unfold translate_mutual_inductive_body,
    DeclarationTranslation.translate_mutual_inductive_body.
  destruct (DeclarationTranslation.translate_context
    (fun _ => translate_term translate_eliminator Σ) 0
    (PElimAst.PElimEnvironment.arities_decl mib).(PElimAst.PElimEnvironment.ind_params))
    as [paramsP|]; [|discriminate].
  destruct (map_option_out _) as [aritiesP|]; [|discriminate].
  cbn.
  destruct (map_option_out _) as [bodiesP|]; [|discriminate].
  intros translated. inversion translated; subst mibP. repeat split; reflexivity.
Qed.

(** Translating a staged view neither installs constructors nor invents
    elimination permissions or variance. *)
Lemma translation_block_arities Σ kn mib mibP :
  translate_mutual_inductive_body translate_eliminator Σ kn mib = Some mibP ->
  PElimAst.PElimEnvironment.arities_decl mib = mib ->
  PCUICAst.PCUICEnvironment.arities_decl mibP = mibP.
Proof.
  intros translated staged.
  pose proof (translation_block_payload_metadata _ _ _ _ translated) as payloads.
  destruct (translation_block_metadata _ _ _ _ translated)
    as [_ [_ [_ [_ variance]]]].
  pose proof (f_equal PElimAst.PElimEnvironment.ind_variance staged) as source_variance.
  cbn in source_variance. rewrite <- source_variance in variance.
  pose proof (f_equal PElimAst.PElimEnvironment.ind_bodies staged) as source_bodies.
  cbn in source_bodies.
  assert (target_bodies :
    map PCUICAst.PCUICEnvironment.arities_body
      mibP.(PCUICAst.PCUICEnvironment.ind_bodies) =
      mibP.(PCUICAst.PCUICEnvironment.ind_bodies)).
  { clear -payloads source_bodies.
    induction payloads as [|body bodyP bodies bodiesP metadata rest IH]; [reflexivity|].
    cbn in source_bodies. injection source_bodies as staged_body staged_bodies.
    destruct metadata as [kelim [ctors projs]].
    rewrite <- staged_body in kelim, ctors, projs. cbn in kelim, ctors, projs.
    cbn. rewrite (IH staged_bodies). f_equal.
    destruct bodyP as [name indices sort ty ty_sort permission constructors projections relevance].
    cbn in kelim, ctors, projs. subst permission.
    destruct constructors, projections; try discriminate; reflexivity. }
  destruct mibP. unfold PCUICAst.PCUICEnvironment.arities_decl.
  cbn in *. now rewrite target_bodies, variance.
Qed.

(** With empty constructor lists, movability only reads the parameter and
    index telescopes and the block metadata. *)
Lemma translation_empty_ind_movable Σ ind mib mibP idecl ideclP :
  translate_mutual_inductive_body translate_eliminator Σ ind.(inductive_mind) mib = Some mibP ->
  nth_error mib.(PElimAst.PElimEnvironment.ind_bodies) ind.(inductive_ind) = Some idecl ->
  nth_error mibP.(PCUICAst.PCUICEnvironment.ind_bodies) ind.(inductive_ind) = Some ideclP ->
  idecl.(PElimAst.PElimEnvironment.ind_ctors) = [] ->
  PElimCumulativitySpec.InductiveMovability.ind_movable ind mib idecl = true ->
  PCUICCumulativitySpec.ind_movable ind mibP ideclP = true.
Proof.
  intros translated selected selectedP empty movable.
  destruct (translation_block_parameters _ _ _ _ translated) as [parameters _].
  destruct (translation_block_metadata _ _ _ _ translated) as [finite _].
  pose proof (translation_block_signatures _ _ _ _ translated) as signatures.
  pose proof (translation_block_payload_metadata _ _ _ _ translated) as payloads.
  destruct (All2_nth_error _ _ _ signatures selected selectedP) as [indices _].
  destruct (All2_nth_error _ _ _ payloads selected selectedP) as [_ [ctors projs]].
  unfold PElimCumulativitySpec.InductiveMovability.ind_movable,
    PElimEnvironmentTyping.eta_record in movable.
  rewrite empty in movable. cbn in movable.
  destruct mib.(PElimAst.PElimEnvironment.ind_finite) eqn:finiteness;
    try discriminate.
  all: destruct idecl.(PElimAst.PElimEnvironment.ind_projs) eqn:projection_list;
    try discriminate.
  all: assert (emptyP : ideclP.(PCUICAst.PCUICEnvironment.ind_ctors) = [])
    by (rewrite empty in ctors; destruct ideclP.(PCUICAst.PCUICEnvironment.ind_ctors); [reflexivity|discriminate]).
  all: assert (no_projectionsP : ideclP.(PCUICAst.PCUICEnvironment.ind_projs) = [])
    by (destruct ideclP.(PCUICAst.PCUICEnvironment.ind_projs); [reflexivity|discriminate]).
  all: apply andb_true_iff in movable as [movable _];
    apply andb_true_iff in movable as [movable other_indices].
  all: assert (telescope :
    translate_context translate_eliminator Σ
      (List.rev (mib.(PElimAst.PElimEnvironment.ind_params) ,,,
        idecl.(PElimAst.PElimEnvironment.ind_indices))) =
    Some (List.rev (mibP.(PCUICAst.PCUICEnvironment.ind_params) ,,,
      ideclP.(PCUICAst.PCUICEnvironment.ind_indices))))
      by (apply translate_context_rev, translate_context_app; assumption).
  all: destruct (translate_movable_telescope _ _ _ _ telescope movable)
    as [movableP other_entries].
  all: apply All2_rev in other_entries; rewrite !rev_involutive in other_entries.
  all: destruct (All2_app_inv _ _ _ _ _ _ _
    (translate_context_length _ _ _ _ indices) other_entries) as [other_indices_related _].
  all: assert (other_indicesP : forallb (fun decl => PCUICCumulativitySpec.other_entry decl.(decl_type))
    ideclP.(PCUICAst.PCUICEnvironment.ind_indices) = true).
  all: try solve [
    clear -other_indices_related other_indices;
    induction other_indices_related; cbn in *; [reflexivity|];
    apply andb_true_iff in other_indices as [head tail];
    rewrite r, head; cbn; now apply IHother_indices_related].
  all: unfold PCUICCumulativitySpec.ind_movable, PCUICCumulativitySpec.eta_record;
    rewrite emptyP, no_projectionsP, finite; try rewrite finiteness; cbn;
    now rewrite movableP, other_indicesP.
Qed.

End BlockTranslation.

Section QuotientTranslation.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Quotient schemas contain ordinary syntax only; their translation does not
    depend on the implementation of eliminators. *)
Lemma translation_quot_schema Σ retro kind :
  match PElimAst.PElimEnvironment.quot_schema retro kind with
  | Some ty => translate_term translate_eliminator Σ ty
  | None => None
  end = PCUICAst.PCUICEnvironment.quot_schema retro kind.
Proof.
  unfold PElimAst.PElimEnvironment.quot_schema, PCUICAst.PCUICEnvironment.quot_schema.
  destruct (Retroknowledge.retro_quot retro), (Retroknowledge.retro_quot_mk retro),
    (Retroknowledge.retro_eq retro); try reflexivity.
  destruct kind; reflexivity.
Qed.

End QuotientTranslation.

Section ConstantFormation.
Context {cf : checker_flags} {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Assemble a constant's optional body and sorted type from their induction
    hypotheses. Quotient certification is a separate, syntactic obligation. *)
Lemma translation_constant_sorting Σ ΣP constant :
  PElimEnvironmentTyping.PElimEnvTyping.lift_typing_conj
    (PElimTyping.typing scheme Σ)
    (translated_typing translate_eliminator ΣP) []
    (TermoptTypRel
      constant.(PElimAst.PElimEnvironment.cst_body)
      constant.(PElimAst.PElimEnvironment.cst_type)
      constant.(PElimAst.PElimEnvironment.cst_relevance)) ->
  ∑ constantP,
    (DeclarationTranslation.translate_constant_body
      (fun _ => translate_term translate_eliminator ΣP) constant = Some constantP) ×
    PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing ΣP []
      (TermoptTypRel
        constantP.(PCUICAst.PCUICEnvironment.cst_body)
        constantP.(PCUICAst.PCUICEnvironment.cst_type)
        constantP.(PCUICAst.PCUICEnvironment.cst_relevance)).
Proof.
  intros [body [s [[source_sorting sort_translation_ih] [[recorded relevance]]]]].
  destruct (translated_sorting translate_eliminator ΣP [] _ s sort_translation_ih)
    as [ΓP [typeP [context_translation [type_translation type_sorted]]]].
  cbn [translate_context DeclarationTranslation.translate_context] in context_translation.
  inversion context_translation; subst ΓP.
  cbn in type_translation.
  destruct constant.(PElimAst.PElimEnvironment.cst_body) as [value|] eqn:value_shape.
  - cbn in body. destruct body as [source_body translated_body].
    destruct (translated_typing_at_context translate_eliminator ΣP [] [] _ _
      eq_refl translated_body) as [valueP [typeP'
      [value_translation [type_translation' value_typed]]]].
    cbn in type_translation, type_translation', value_translation.
    rewrite type_translation in type_translation'. inversion type_translation'; subst typeP'.
    exists {| PCUICAst.PCUICEnvironment.cst_type := typeP;
      PCUICAst.PCUICEnvironment.cst_body := Some valueP;
      PCUICAst.PCUICEnvironment.cst_universes := constant.(PElimAst.PElimEnvironment.cst_universes);
      PCUICAst.PCUICEnvironment.cst_relevance := constant.(PElimAst.PElimEnvironment.cst_relevance);
      PCUICAst.PCUICEnvironment.cst_quot := constant.(PElimAst.PElimEnvironment.cst_quot);
      PCUICAst.PCUICEnvironment.cst_height := constant.(PElimAst.PElimEnvironment.cst_height);
      PCUICAst.PCUICEnvironment.cst_abbrev := constant.(PElimAst.PElimEnvironment.cst_abbrev) |}.
    split.
    + unfold DeclarationTranslation.translate_constant_body.
      rewrite type_translation, value_shape, value_translation. reflexivity.
    + split; [exact value_typed|]. exists s. split; [exact type_sorted|].
      constructor. split; [exact I|exact relevance].
  - exists {| PCUICAst.PCUICEnvironment.cst_type := typeP;
      PCUICAst.PCUICEnvironment.cst_body := None;
      PCUICAst.PCUICEnvironment.cst_universes := constant.(PElimAst.PElimEnvironment.cst_universes);
      PCUICAst.PCUICEnvironment.cst_relevance := constant.(PElimAst.PElimEnvironment.cst_relevance);
      PCUICAst.PCUICEnvironment.cst_quot := constant.(PElimAst.PElimEnvironment.cst_quot);
      PCUICAst.PCUICEnvironment.cst_height := constant.(PElimAst.PElimEnvironment.cst_height);
      PCUICAst.PCUICEnvironment.cst_abbrev := constant.(PElimAst.PElimEnvironment.cst_abbrev) |}.
    split.
    + unfold DeclarationTranslation.translate_constant_body.
      rewrite type_translation, value_shape. reflexivity.
    + split; [exact tt|]. exists s. split; [exact type_sorted|].
      constructor. split; [exact I|exact relevance].
Qed.

End ConstantFormation.

Section InductiveTyping.
Context {cf : checker_flags}.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).
Context (intermediate : PElimToPCUICIntermediateSpecification pelim_positivity
  scheme translate_eliminator).

(** Component lookup follows the same list position in the translated mutual
    block. The signature fields are translated before constructor completion. *)
Lemma translation_declared_inductive Σ ΣP ind mib idecl :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
  ∑ mibP ideclP,
    PCUICAst.PCUICLookup.declared_inductive ΣP.1 ind mibP ideclP ×
    translated_inductive_signature translate_eliminator ΣP idecl ideclP ×
    (translate_context translate_eliminator ΣP mib.(PElimAst.PElimEnvironment.ind_params) =
      Some mibP.(PCUICAst.PCUICEnvironment.ind_params)) ×
    (mibP.(PCUICAst.PCUICEnvironment.ind_universes) =
      mib.(PElimAst.PElimEnvironment.ind_universes)).
Proof.
  intros agreement [declared component_lookup].
  destruct (translation_declared_minductive translate_eliminator _ _ _ _ agreement declared)
    as [mibP [declaredP translated_block]].
  pose proof (translation_block_signatures translate_eliminator _ _ _ _ translated_block)
    as signatures.
  destruct (All2_nth_error_Some ind.(inductive_ind) idecl signatures component_lookup)
    as [ideclP [component_lookupP signature]].
  destruct (translation_block_parameters translate_eliminator _ _ _ _ translated_block)
    as [parameters npars].
  destruct (translation_block_metadata translate_eliminator _ _ _ _ translated_block)
    as [finite [npars' [nparsrec [universes variance]]]].
  exists mibP, ideclP. split; [split; assumption|].
  split; [exact signature|]. split; assumption.
Qed.

(** A saturated inductive node uses only the translated parameter/index
    telescope and argument derivations. Constructors are not involved. *)
Lemma translation_inductive_typing Σ ΣP Γ ind u args mib idecl :
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing_conj
      (PElimTyping.typing scheme Σ)
      (translated_typing translate_eliminator ΣP)) Γ ->
  PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
  PElimEnvironmentTyping.PElimLookup.consistent_instance_ext Σ
    mib.(PElimAst.PElimEnvironment.ind_universes) u ->
  PElimEnvTyping.ctx_inst
    (fun Δ t T => PElimTyping.typing scheme Σ Δ t T ×
      translated_typing translate_eliminator ΣP Δ t T)
    Γ args (List.rev (PElimEnvironmentTyping.ind_telescope mib idecl u)) ->
  translated_typing translate_eliminator ΣP Γ (PElimAst.tInd ind u args)
    (PElimAst.tSort (subst_instance_sort u idecl.(PElimAst.PElimEnvironment.ind_sort))).
Proof.
  intros target_wf agreement context_formed declared instance_valid instantiation.
  assert (formedP : ∑ ΓP,
    (translate_context translate_eliminator ΣP Γ = Some ΓP) ×
    PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΓP).
  { eapply translation_local_context. exact context_formed. }
  destruct formedP as [ΓP [context_translation context_formedP]].
  destruct (translation_declared_inductive _ _ _ _ _ agreement declared)
    as [mibP [ideclP [declaredP [signature [parameters universes]]]]].
  destruct signature as [indices [arity [component_sort [arity_sort relevance]]]].
  assert (universe_law : forall ind' v s,
    translate_eliminator ΣP ind' (subst_instance_instance u v) (subst_instance_sort u s) =
    option_map (PCUICAst.subst_instance_constr u) (translate_eliminator ΣP ind' v s)).
  { intros. eapply eliminator_translation_universes. exact intermediate. }
  assert (telescope_translation :
    translate_context translate_eliminator ΣP
      (List.rev (PElimEnvironmentTyping.ind_telescope mib idecl u)) =
    Some (List.rev (PCUICCumulativitySpec.ind_telescope mibP ideclP u))).
  { apply translate_context_rev.
    unfold PElimEnvironmentTyping.ind_telescope, PCUICCumulativitySpec.ind_telescope.
    eapply translate_context_universes; [exact universe_law|].
    apply translate_context_app; assumption. }
  assert (closed_expansions : forall ind' v s expansion,
    translate_eliminator ΣP ind' v s = Some expansion ->
    PCUICAst.closedn 0 expansion = true).
  { intros. eapply eliminator_translation_closed; eassumption. }
  assert (argument_transfer : forall arg ty,
    (PElimTyping.typing scheme Σ Γ arg ty ×
      translated_typing translate_eliminator ΣP Γ arg ty) ->
    ∑ argP tyP,
      (translate_term translate_eliminator ΣP arg = Some argP) ×
      (translate_term translate_eliminator ΣP ty = Some tyP) ×
      PCUICTyping.typing ΣP ΓP argP tyP).
  { intros arg ty [_ translated].
    eapply translated_typing_at_context; eassumption. }
  destruct (translate_ctx_inst translate_eliminator ΣP closed_expansions
    (fun Δ t T => PElimTyping.typing scheme Σ Δ t T ×
      translated_typing translate_eliminator ΣP Δ t T)
    (PCUICTyping.typing ΣP) Γ ΓP argument_transfer args
    (List.rev (PElimEnvironmentTyping.ind_telescope mib idecl u))
    (List.rev (PCUICCumulativitySpec.ind_telescope mibP ideclP u)) instantiation telescope_translation)
    as [argsP [arguments_translation instantiationP]].
  exists ΓP, (PCUICAst.tInd ind u argsP),
    (PCUICAst.tSort (subst_instance_sort u idecl.(PElimAst.PElimEnvironment.ind_sort))).
  split; [exact context_translation|]. split.
  - cbn. now rewrite arguments_translation.
  - split; [reflexivity|]. rewrite <- component_sort.
    eapply PCUICTyping.type_Ind.
    + exact context_formedP.
    + exact declaredP.
    + rewrite universes. eapply translation_consistent_instance; eassumption.
    + exact instantiationP.
Qed.

End InductiveTyping.

Section InductiveFormation.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Folding binder sorts is unchanged: translation preserves recorded sorts
    and the distinction between assumptions and local definitions. *)
Lemma translation_sort_of_prod Σ Γ ΓP s :
  translate_context translate_eliminator Σ Γ = Some ΓP ->
  PElimAst.PElimEnvironment.it_sort_of_prod Γ s =
    PCUICAst.PCUICEnvironment.it_sort_of_prod ΓP s.
Proof.
  intros translated.
  pose proof (translate_context_all2 _ _ 0 _ _ translated) as related.
  clear translated. induction related as
    [|decl declP tail tailP relation related ih] in s |- *.
  - reflexivity.
  - change (PElimAst.PElimEnvironment.it_sort_of_prod tail
      (PElimAst.PElimEnvironment.sort_of_prod_or_LetIn decl s) =
      PCUICAst.PCUICEnvironment.it_sort_of_prod tailP
      (PCUICAst.PCUICEnvironment.sort_of_prod_or_LetIn declP s)).
    rewrite (translated_sort_of_prod_or_LetIn translate_eliminator Σ decl declP s relation).
    apply ih.
Qed.

(** The declared arity equation is transported by the product/let folds,
    rather than re-established by typing inversion. *)
Lemma translation_inductive_arity Σ params paramsP idecl ideclP :
  translate_context translate_eliminator Σ params = Some paramsP ->
  translated_inductive_signature translate_eliminator Σ idecl ideclP ->
  idecl.(PElimAst.PElimEnvironment.ind_type) =
    PElimAst.PElimEnvironment.it_mkProd_or_LetIn params
      (PElimAst.PElimEnvironment.it_sort_of_prod idecl.(PElimAst.PElimEnvironment.ind_indices)
        (Sort.super idecl.(PElimAst.PElimEnvironment.ind_sort)))
      (PElimAst.PElimEnvironment.it_mkProd_or_LetIn idecl.(PElimAst.PElimEnvironment.ind_indices)
        (Sort.super idecl.(PElimAst.PElimEnvironment.ind_sort))
        (PElimAst.tSort idecl.(PElimAst.PElimEnvironment.ind_sort))) ->
  ideclP.(PCUICAst.PCUICEnvironment.ind_type) =
    PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn paramsP
      (PCUICAst.PCUICEnvironment.it_sort_of_prod ideclP.(PCUICAst.PCUICEnvironment.ind_indices)
        (Sort.super ideclP.(PCUICAst.PCUICEnvironment.ind_sort)))
      (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn ideclP.(PCUICAst.PCUICEnvironment.ind_indices)
        (Sort.super ideclP.(PCUICAst.PCUICEnvironment.ind_sort))
        (PCUICAst.tSort ideclP.(PCUICAst.PCUICEnvironment.ind_sort))).
Proof.
  intros parameters [indices [arity_type [recorded_sort rest]]] arity.
  rewrite recorded_sort.
  assert (indices_type : translate_term translate_eliminator Σ
    (PElimAst.PElimEnvironment.it_mkProd_or_LetIn idecl.(PElimAst.PElimEnvironment.ind_indices)
      (Sort.super idecl.(PElimAst.PElimEnvironment.ind_sort))
      (PElimAst.tSort idecl.(PElimAst.PElimEnvironment.ind_sort))) =
    Some (PCUICAst.PCUICEnvironment.it_mkProd_or_LetIn ideclP.(PCUICAst.PCUICEnvironment.ind_indices)
      (Sort.super idecl.(PElimAst.PElimEnvironment.ind_sort))
      (PCUICAst.tSort idecl.(PElimAst.PElimEnvironment.ind_sort)))).
  { eapply translate_it_mkProd_or_LetIn; [exact indices|reflexivity]. }
  pose proof (translate_it_mkProd_or_LetIn _ _ _ _ _ _
    (PElimAst.PElimEnvironment.it_sort_of_prod idecl.(PElimAst.PElimEnvironment.ind_indices)
      (Sort.super idecl.(PElimAst.PElimEnvironment.ind_sort))) parameters indices_type) as translated.
  rewrite <- arity, arity_type in translated.
  rewrite (translation_sort_of_prod _ _ _ _ indices) in translated.
  now inversion translated.
Qed.

End InductiveFormation.

Section EmptyInductiveFormation.
Context {cf : checker_flags}.
Context {source_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion}
  {target_positivity : PCUICAst.PositivityCriterion}.
Context (source_judgment : PElimAst.PElimEnvironment.global_env_ext ->
  PElimAst.PElimEnvironment.context -> judgment_ sort PElimAst.term -> Type)
  (target_judgment : PCUICAst.PCUICEnvironment.global_env_ext ->
  PCUICAst.PCUICEnvironment.context -> judgment_ sort PCUICAst.term -> Type).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Empty constructor lists impose the same sort conditions in both calculi;
    there is no constructor typing or positivity certificate to transport. *)
Lemma translation_empty_inductive_sorts Σ ΣP kelim finite s :
  PElimEnvironmentTyping.PElimGlobalMaps.check_ind_sorts Σ kelim [] [] finite s ->
  PCUICAst.PCUICGlobalMaps.check_ind_sorts ΣP kelim [] [] finite s.
Proof.
  unfold PElimEnvironmentTyping.PElimGlobalMaps.check_ind_sorts,
    PCUICAst.PCUICGlobalMaps.check_ind_sorts.
  intros [allowed [bounds]]. split; [exact allowed|]. constructor.
  destruct (Sort.to_family s); try exact bounds. constructor.
Qed.

(** The stored sort of an arity is determined by its parameter and index
    binder sorts, which translation preserves. *)
Lemma translation_inductive_type_sort Σ params paramsP idecl ideclP :
  translate_context translate_eliminator Σ params = Some paramsP ->
  translated_inductive_signature translate_eliminator Σ idecl ideclP ->
  idecl.(PElimAst.PElimEnvironment.ind_type_sort) =
    PElimAst.PElimEnvironment.it_sort_of_prod params
      (PElimAst.PElimEnvironment.it_sort_of_prod idecl.(PElimAst.PElimEnvironment.ind_indices)
        (Sort.super idecl.(PElimAst.PElimEnvironment.ind_sort))) ->
  ideclP.(PCUICAst.PCUICEnvironment.ind_type_sort) =
    PCUICAst.PCUICEnvironment.it_sort_of_prod paramsP
      (PCUICAst.PCUICEnvironment.it_sort_of_prod ideclP.(PCUICAst.PCUICEnvironment.ind_indices)
        (Sort.super ideclP.(PCUICAst.PCUICEnvironment.ind_sort))).
Proof.
  intros parameters [indices [arity [recorded_sort [recorded_type_sort relevance]]]] sorted.
  rewrite recorded_type_sort, recorded_sort.
  rewrite <- (translation_sort_of_prod _ _ _ _ _ parameters).
  rewrite <- (translation_sort_of_prod _ _ _ _ _ indices).
  exact sorted.
Qed.

(** Rebuild one empty inductive component from its translated arity judgment.
    This is the local declaration step; it assumes no preservation theorem for
    the environment after the component has been added. *)
Lemma translation_empty_inductive_body Σ ΣP kn mib mibP i idecl ideclP :
  PElimEnvironmentTyping.PElimGlobalMaps.on_ind_body
    source_judgment Σ kn mib i idecl ->
  translate_context translate_eliminator ΣP mib.(PElimAst.PElimEnvironment.ind_params) =
    Some mibP.(PCUICAst.PCUICEnvironment.ind_params) ->
  translated_inductive_signature translate_eliminator ΣP idecl ideclP ->
  mibP.(PCUICAst.PCUICEnvironment.ind_finite) = mib.(PElimAst.PElimEnvironment.ind_finite) ->
  idecl.(PElimAst.PElimEnvironment.ind_ctors) = [] ->
  ideclP.(PCUICAst.PCUICEnvironment.ind_ctors) = [] ->
  ideclP.(PCUICAst.PCUICEnvironment.ind_projs) = [] ->
  ideclP.(PCUICAst.PCUICEnvironment.ind_kelim) = idecl.(PElimAst.PElimEnvironment.ind_kelim) ->
  target_judgment ΣP [] (TypRel ideclP.(PCUICAst.PCUICEnvironment.ind_type) rel_of_Type) ->
  PCUICAst.PCUICGlobalMaps.on_ind_body
    target_judgment ΣP kn mibP i ideclP.
Proof.
  intros checked parameters signature finite constructors constructorsP projectionsP
    eliminations arity_typed.
  pose proof (PElimEnvironmentTyping.PElimGlobalMaps.onConstructors checked) as checked_constructors.
  rewrite constructors in checked_constructors.
  assert (constructor_sorts : PElimEnvironmentTyping.PElimGlobalMaps.ind_cunivs checked = []).
  { inversion checked_constructors. reflexivity. }
  refine {| PCUICAst.PCUICGlobalMaps.ind_arity_eq := _;
    PCUICAst.PCUICGlobalMaps.ind_type_sort_eq := _;
    PCUICAst.PCUICGlobalMaps.onArity := arity_typed;
    PCUICAst.PCUICGlobalMaps.ind_cunivs := [];
    PCUICAst.PCUICGlobalMaps.onConstructors := _;
    PCUICAst.PCUICGlobalMaps.onProjections := _;
    PCUICAst.PCUICGlobalMaps.ind_sorts := _;
    PCUICAst.PCUICGlobalMaps.ind_relevance_compat := _ |}.
  - eapply translation_inductive_arity; [exact parameters|exact signature|].
    exact (PElimEnvironmentTyping.PElimGlobalMaps.ind_arity_eq checked).
  - eapply translation_inductive_type_sort; [exact parameters|exact signature|].
    exact (PElimEnvironmentTyping.PElimGlobalMaps.ind_type_sort_eq checked).
  - rewrite constructorsP. constructor.
  - rewrite projectionsP. exact tt.
  - rewrite constructorsP, eliminations, finite.
    destruct signature as [_ [_ [recorded_sort _]]]. rewrite recorded_sort.
    apply translation_empty_inductive_sorts with (Σ := Σ).
    pose proof (PElimEnvironmentTyping.PElimGlobalMaps.ind_sorts checked) as bounds.
    now rewrite constructors, constructor_sorts in bounds.
  - destruct signature as [_ [_ [recorded_sort [_ relevance]]]].
    rewrite recorded_sort, relevance.
    exact (PElimEnvironmentTyping.PElimGlobalMaps.ind_relevance_compat checked).
Qed.

(** Assemble an empty block once the parameter context and arity judgments
    have been transported. All remaining fields are copied structural data. *)
Lemma translation_empty_inductive Σ ΣP kn mib mibP :
  PElimEnvironmentTyping.PElimGlobalMaps.on_inductive
    (pc := source_positivity) source_judgment Σ kn mib ->
  translate_mutual_inductive_body translate_eliminator ΣP kn mib = Some mibP ->
  (forall i idecl, nth_error mib.(PElimAst.PElimEnvironment.ind_bodies) i = Some idecl ->
    idecl.(PElimAst.PElimEnvironment.ind_ctors) = []) ->
  PCUICAst.PCUICGlobalMaps.on_context target_judgment ΣP
    mibP.(PCUICAst.PCUICEnvironment.ind_params) ->
  (forall i ideclP, nth_error mibP.(PCUICAst.PCUICEnvironment.ind_bodies) i = Some ideclP ->
    target_judgment ΣP [] (TypRel ideclP.(PCUICAst.PCUICEnvironment.ind_type) rel_of_Type)) ->
  PCUICAst.pcuic_inductive_variance_ok kn mibP = true ->
  ((PCUICAst.PCUICEnvironment.arities_decl mibP = mibP) +
    @PCUICAst.positive_inductive target_positivity ΣP kn mibP)%type ->
  PCUICAst.PCUICGlobalMaps.on_inductive
    (pc := target_positivity) target_judgment ΣP kn mibP.
Proof.
  intros checked translated empty parameters_typed arities_typed variance positivity.
  destruct (translation_block_parameters _ _ _ _ _ translated) as [parameters universes].
  destruct (translation_block_metadata _ _ _ _ _ translated)
    as [finite [npars [npars_rec rest]]].
  pose proof (translation_block_signatures _ _ _ _ _ translated) as signatures.
  pose proof (translation_block_payload_metadata _ _ _ _ _ translated) as payloads.
  refine {| PCUICAst.PCUICGlobalMaps.onInductives := _;
    PCUICAst.PCUICGlobalMaps.onParams := parameters_typed;
    PCUICAst.PCUICGlobalMaps.onNpars := _;
    PCUICAst.PCUICGlobalMaps.onVariance := variance;
    PCUICAst.PCUICGlobalMaps.onNparsRec := _;
    PCUICAst.PCUICGlobalMaps.on_inductive_positive := positivity |}.
  - apply forall_nth_error_Alli. intros i ideclP selectedP. cbn [Nat.add].
    destruct (All2_nth_error_Some_r _ _ signatures selectedP)
      as [idecl [selected signature]].
    pose proof (Alli_nth_error _ _ _ _ _ _
      (PElimEnvironmentTyping.PElimGlobalMaps.onInductives checked) selected) as component.
    cbn [Nat.add] in component.
    pose proof (All2_nth_error _ _ _ payloads selected selectedP)
      as [eliminations [constructors_count projections_count]].
    pose proof (empty _ _ selected) as constructors.
    assert (projections : idecl.(PElimAst.PElimEnvironment.ind_projs) = []).
    { pose proof (PElimEnvironmentTyping.PElimGlobalMaps.onProjections component) as checked_projections.
      rewrite constructors in checked_projections.
      destruct idecl.(PElimAst.PElimEnvironment.ind_projs); [reflexivity|destruct checked_projections]. }
    assert (constructorsP : ideclP.(PCUICAst.PCUICEnvironment.ind_ctors) = []).
    { rewrite constructors in constructors_count.
      destruct ideclP.(PCUICAst.PCUICEnvironment.ind_ctors); [reflexivity|cbn in constructors_count; lia]. }
    assert (projectionsP : ideclP.(PCUICAst.PCUICEnvironment.ind_projs) = []).
    { rewrite projections in projections_count.
      destruct ideclP.(PCUICAst.PCUICEnvironment.ind_projs); [reflexivity|cbn in projections_count; lia]. }
    eapply translation_empty_inductive_body with
      (Σ := Σ) (mib := mib) (idecl := idecl); try eassumption.
    exact (arities_typed i ideclP selectedP).
  - rewrite npars, <- (translate_context_assumptions _ _ _ _ parameters).
    exact (PElimEnvironmentTyping.PElimGlobalMaps.onNpars checked).
  - rewrite npars_rec, npars.
    exact (PElimEnvironmentTyping.PElimGlobalMaps.onNparsRec checked).
Qed.

End EmptyInductiveFormation.

Section PrimitiveTyping.
Context {cf : checker_flags}.
Context {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Primitive registrations live in retroknowledge, which environment
    translation copies without inspecting term syntax. *)
Lemma translation_primitive_constant Σ ΣP tag kn :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimAst.PElimEnvironment.primitive_constant Σ.1 tag = Some kn ->
  PCUICAst.PCUICEnvironment.primitive_constant ΣP.1 tag = Some kn.
Proof.
  intros agreement registered.
  pose proof (translation_retroknowledge _ _ _ agreement) as retro.
  unfold PElimAst.PElimEnvironment.primitive_constant,
    PCUICAst.PCUICEnvironment.primitive_constant in *.
  destruct tag; cbn in *; now rewrite <- retro.
Qed.

(** A primitive type declaration has a fixed ordinary syntax, so its
    invariants transport without any hypothesis on eliminator expansion. *)
Lemma translation_primitive_declaration Σ ΣP tag kn constant :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 kn constant ->
  PElimAst.PElimEnvironment.primitive_invariants tag constant ->
  ∑ constantP,
    PCUICAst.PCUICLookup.declared_constant ΣP.1 kn constantP ×
    PCUICAst.PCUICEnvironment.primitive_invariants tag constantP.
Proof.
  intros agreement declared invariants.
  destruct (translation_declared _ _ _ agreement kn _ declared)
    as [declarationP [declaredP translated]].
  cbn [translate_global_decl] in translated.
  unfold DeclarationTranslation.translate_constant_body in translated.
  destruct tag; cbn [PElimAst.PElimEnvironment.primitive_invariants] in invariants;
    destruct invariants as [type_shape body_shape universe_shape];
    rewrite type_shape, body_shape in translated;
    cbn [PElimAst.PElimEnvironment.tImpl PElimAst.lift translate_term] in translated;
    inversion translated; subst declarationP.
  all: eexists; split.
  all: try exact declaredP.
  all: constructor; try reflexivity; exact universe_shape.
Qed.

(** Primitive payloads use the induction hypotheses for their embedded
    terms. Array elements all have the same translated element type. *)
Lemma translation_primitive_payload Σ ΣP Γ ΓP primitive prim_ty :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  translate_context translate_eliminator ΣP Γ = Some ΓP ->
  PElimCumulativitySpec.primitive_typing_hyps
    (fun Σ' Δ t T =>
      PElimTyping.typing scheme Σ' Δ t T ×
      translated_typing translate_eliminator ΣP Δ t T) Σ Γ primitive ->
  ∑ primitiveP : PCUICAst.prim_val,
    (prim_val_tag primitiveP = prim_val_tag primitive) ×
    (translate_term translate_eliminator ΣP (PElimAst.tPrim primitive) =
      Some (PCUICAst.tPrim primitiveP)) ×
    (translate_term translate_eliminator ΣP
      (PElimCumulativitySpec.prim_type primitive prim_ty) =
      Some (PCUICCumulativitySpec.prim_type primitiveP prim_ty)) ×
    PCUICCumulativitySpec.primitive_typing_hyps PCUICTyping.typing ΣP ΓP primitiveP.
Proof.
  intros agreement context_translation payload.
  destruct payload as [integer|floating|string_value|
    array universe_valid [source_type translated_type]
    [source_default translated_default] values].
  - exists (primInt; primIntModel integer). repeat split; try reflexivity. constructor.
  - exists (primFloat; primFloatModel floating). repeat split; try reflexivity. constructor.
  - exists (primString; primStringModel string_value).
    repeat split; try reflexivity. constructor.
  - destruct (translated_sorting _ _ _ _ _ translated_type)
      as [ΓP' [typeP [context_translation' [type_translation type_sorted]]]].
    rewrite context_translation in context_translation'.
    inversion context_translation'; subst ΓP'.
    destruct (translated_typing_at_context _ _ _ _ _ _ context_translation translated_default)
      as [defaultP [default_typeP [default_translation
        [default_type_translation default_typed]]]].
    rewrite type_translation in default_type_translation.
    inversion default_type_translation; subst default_typeP.
    assert (valuesP : ∑ valuesP,
      (map_option_out (map (translate_term translate_eliminator ΣP)
        array.(array_value)) = Some valuesP) ×
      All (fun value => PCUICTyping.typing ΣP ΓP value typeP) valuesP).
    { induction values as [|value remaining [source_value translated_value] rest
        [remainingP [remaining_translation remaining_typed]]].
      - exists []. split; [reflexivity|constructor].
      - destruct (translated_typing_at_context _ _ _ _ _ _
          context_translation translated_value)
          as [valueP [value_typeP [value_translation [value_type_translation value_typed]]]].
        rewrite type_translation in value_type_translation.
        inversion value_type_translation; subst value_typeP.
        exists (valueP :: remainingP). split.
        + cbn. now rewrite value_translation, remaining_translation.
        + constructor; assumption. }
    destruct valuesP as [valuesP [values_translation values_typed]].
    exists (primArray; primArrayModel
      {| array_universe := array.(array_universe); array_type := typeP;
         array_default := defaultP; array_value := valuesP |}).
    split; [reflexivity|]. split.
    + cbn. now rewrite values_translation, default_translation, type_translation.
    + split.
      * rewrite PElimCumulativitySpec.prim_type_equation_4,
          PCUICCumulativitySpec.prim_type_equation_4.
        cbn [translate_term]. now rewrite type_translation.
      * constructor.
        -- change (PCUICAst.PCUICLookup.wf_sort ΣP (sType array.(array_universe))).
           eapply translation_wf_sort; eassumption.
        -- exact type_sorted.
        -- exact default_typed.
        -- exact values_typed.
Qed.

(** Reconstruct a primitive node from its copied registration and translated
    payload. The target guard is arbitrary. *)
Lemma translation_primitive_typing Σ ΣP Γ primitive prim_ty constant :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvTyping.All_local_env
    (PElimEnvTyping.lift_typing_conj
      (PElimTyping.typing scheme Σ)
      (translated_typing translate_eliminator ΣP)) Γ ->
  PElimAst.PElimEnvironment.primitive_constant Σ.1 (prim_val_tag primitive) = Some prim_ty ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 prim_ty constant ->
  PElimAst.PElimEnvironment.primitive_invariants (prim_val_tag primitive) constant ->
  PElimCumulativitySpec.primitive_typing_hyps
    (fun Σ' Δ t T =>
      PElimTyping.typing scheme Σ' Δ t T ×
      translated_typing translate_eliminator ΣP Δ t T) Σ Γ primitive ->
  translated_typing translate_eliminator ΣP Γ (PElimAst.tPrim primitive)
    (PElimCumulativitySpec.prim_type primitive prim_ty).
Proof.
  intros agreement context_formed registered declared invariants payload.
  assert (formedP : ∑ ΓP,
    (translate_context translate_eliminator ΣP Γ = Some ΓP) ×
    PCUICAst.PCUICEnvTyping.All_local_env
      (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΓP).
  { eapply translation_local_context. exact context_formed. }
  destruct formedP as [ΓP [context_translation context_formedP]].
  destruct (translation_primitive_declaration _ _ _ _ _ agreement declared invariants)
    as [constantP [declaredP invariantsP]].
  destruct (translation_primitive_payload _ _ _ _ _ prim_ty agreement context_translation payload)
    as [primitiveP [same_tag [term_translation [type_translation payloadP]]]].
  exists ΓP, (PCUICAst.tPrim primitiveP),
    (PCUICCumulativitySpec.prim_type primitiveP prim_ty).
  split; [exact context_translation|]. split; [exact term_translation|].
  split; [exact type_translation|].
  eapply PCUICTyping.type_Prim.
  - exact context_formedP.
  - rewrite same_tag. eapply translation_primitive_constant; eassumption.
  - exact declaredP.
  - now rewrite same_tag.
  - exact payloadP.
Qed.

End PrimitiveTyping.

Section ConstantMetadata.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Translating the terms of a constant copies its declaration metadata and
    preserves whether it is an axiom. *)
Lemma translation_constant_metadata Σ constant constantP :
  DeclarationTranslation.translate_constant_body
    (fun _ => translate_term translate_eliminator Σ) constant = Some constantP ->
  (constantP.(PCUICAst.PCUICEnvironment.cst_universes) =
    constant.(PElimAst.PElimEnvironment.cst_universes)) ×
  (constantP.(PCUICAst.PCUICEnvironment.cst_relevance) =
    constant.(PElimAst.PElimEnvironment.cst_relevance)) ×
  (constantP.(PCUICAst.PCUICEnvironment.cst_quot) =
    constant.(PElimAst.PElimEnvironment.cst_quot)) ×
  (constant.(PElimAst.PElimEnvironment.cst_body) = None ->
    constantP.(PCUICAst.PCUICEnvironment.cst_body) = None).
Proof.
  unfold DeclarationTranslation.translate_constant_body.
  destruct (translate_term translate_eliminator Σ constant.(PElimAst.PElimEnvironment.cst_type))
    as [typeP|]; [|discriminate].
  destruct constant.(PElimAst.PElimEnvironment.cst_body) as [value|] eqn:body.
  - destruct (translate_term translate_eliminator Σ value) as [valueP|]; [|discriminate].
    intros translated. inversion translated; subst constantP.
    repeat split; try reflexivity. discriminate.
  - intros translated. inversion translated; subst constantP.
    repeat split; reflexivity.
Qed.

(** Declaration agreement retains the complete constant-body translation,
    which is needed for quotient tags as well as for its declared type. *)
Lemma translation_declared_constant_body Σ ΣP kn constant :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 kn constant ->
  ∑ constantP,
    PCUICAst.PCUICLookup.declared_constant ΣP.1 kn constantP ×
    (DeclarationTranslation.translate_constant_body
      (fun _ => translate_term translate_eliminator ΣP) constant = Some constantP).
Proof.
  intros agreement declared.
  destruct (translation_declared _ _ _ agreement kn _ declared)
    as [declarationP [declaredP translated]].
  cbn [translate_global_decl] in translated.
  destruct (DeclarationTranslation.translate_constant_body
    (fun _ => translate_term translate_eliminator ΣP) constant)
    as [constantP|] eqn:body_translation; [|discriminate].
  inversion translated; subst declarationP.
  exists constantP. split; [exact declaredP|reflexivity].
Qed.

End ConstantMetadata.

Section QuotientFormation.
Context {cf : checker_flags} {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Quotient-name certification only reads a constant's declaration tag.
    Successful translation copies that tag, including for axioms. *)
Lemma translation_quot_name_kind Σ ΣP name kind :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PCUICTyping.wf_ext ΣP ->
  PElimEnvironmentTyping.PElimGlobalMaps.quot_name_kind Σ.1 name kind ->
  PCUICAst.PCUICGlobalMaps.quot_name_kind ΣP.1 name kind.
Proof.
  intros agreement [formed extension].
  unfold PElimEnvironmentTyping.PElimGlobalMaps.quot_name_kind,
    PCUICAst.PCUICGlobalMaps.quot_name_kind.
  destruct name as [name|]; [|contradiction].
  destruct (PElimAst.PElimEnvironment.lookup_env Σ.1 name) as [declaration|]
    eqn:found; [|contradiction].
  destruct declaration as [constant|mib]; [|contradiction].
  intros tag.
  assert (declared : PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 name constant).
  { eapply PElimAst.PElimEnvironment.lookup_global_Some_if_In. exact found. }
  destruct (translation_declared_constant_body _ _ _ _ _ agreement declared)
    as [constantP [declaredP translated]].
  assert (unique : NoDup (map fst ΣP.1.(PCUICAst.PCUICEnvironment.declarations))).
  { destruct formed as [universes declarations].
    eapply PCUICAst.PCUICGlobalMaps.NoDup_on_global_decls. exact declarations. }
  assert (foundP : PCUICAst.PCUICEnvironment.lookup_env ΣP.1 name =
    Some (PCUICAst.PCUICEnvironment.ConstantDecl constantP)).
  { apply (proj1 (PCUICAst.PCUICEnvironment.lookup_global_Some_iff_In_NoDup _ _ _ unique)).
    exact declaredP. }
  rewrite foundP.
  destruct (translation_constant_metadata _ _ _ _ translated)
    as [_ [_ [tagP body]]].
  now rewrite tagP.
Qed.

(** The only quotient-name condition inspecting constructors is [Quot.lift]'s
    equality schema. In an empty-constructor source it cannot be certified. *)
Lemma translation_quot_names_kinds Σ ΣP kn kind :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PCUICTyping.wf_ext ΣP ->
  (forall name, PElimEnvironmentTyping.PElimGlobalMaps.quot_eq_shape Σ.1 name -> False) ->
  PElimEnvironmentTyping.PElimGlobalMaps.quot_names_kinds Σ.1 kn kind ->
  PCUICAst.PCUICGlobalMaps.quot_names_kinds ΣP.1 kn kind.
Proof.
  intros agreement formed no_equality.
  pose proof (translation_retroknowledge _ _ _ agreement) as retro.
  unfold PElimEnvironmentTyping.PElimGlobalMaps.quot_names_kinds,
    PCUICAst.PCUICGlobalMaps.quot_names_kinds.
  rewrite <- retro. destruct kind; intros names.
  - exact names.
  - destruct names as [name kind]. split; [exact name|].
    eapply translation_quot_name_kind; eassumption.
  - destruct names as [quot [constructor equality]].
    exact (False_rect _ (no_equality _ equality)).
  - destruct names as [quot constructor]. split;
      eapply translation_quot_name_kind; eassumption.
Qed.

(** Quotient certification follows the copied tag and universe declaration,
    the ordinary syntax of its schema, and the translated named constants. *)
Lemma translation_quot_declaration Σ ΣP kn constant constantP :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PCUICTyping.wf_ext ΣP ->
  (forall name, PElimEnvironmentTyping.PElimGlobalMaps.quot_eq_shape Σ.1 name -> False) ->
  DeclarationTranslation.translate_constant_body
    (fun _ => translate_term translate_eliminator ΣP) constant = Some constantP ->
  PElimEnvironmentTyping.PElimGlobalMaps.on_quot_decl Σ kn constant ->
  PCUICAst.PCUICGlobalMaps.on_quot_decl ΣP kn constantP.
Proof.
  intros agreement formed no_equality translated.
  destruct (translation_constant_metadata _ _ _ _ translated)
    as [universes [relevance [tag body]]].
  unfold PElimEnvironmentTyping.PElimGlobalMaps.on_quot_decl,
    PCUICAst.PCUICGlobalMaps.on_quot_decl.
  rewrite tag.
  destruct constant.(PElimAst.PElimEnvironment.cst_quot) as [kind|] eqn:kind_shape;
    [|exact (fun _ => I)].
  intros [axiom [universe_shape [schema names]]].
  assert (type_translation : translate_term translate_eliminator ΣP
    constant.(PElimAst.PElimEnvironment.cst_type) =
    Some constantP.(PCUICAst.PCUICEnvironment.cst_type)).
  { unfold DeclarationTranslation.translate_constant_body in translated.
    rewrite axiom in translated.
    destruct (translate_term translate_eliminator ΣP
      constant.(PElimAst.PElimEnvironment.cst_type)) as [typeP|] eqn:typed;
      [|discriminate].
    inversion translated; subst constantP. reflexivity. }
  split; [exact (body axiom)|]. split.
  - now rewrite universes.
  - split.
    + rewrite <- (translation_retroknowledge _ _ _ agreement).
      pose proof (translation_quot_schema translate_eliminator ΣP
        Σ.1.(PElimAst.PElimEnvironment.retroknowledge) kind) as naturality.
      rewrite schema, type_translation in naturality. symmetry. exact naturality.
    + eapply translation_quot_names_kinds; eassumption.
Qed.

(** Constant formation combines transported typing judgments with the
    independently transported quotient certificate. *)
Lemma translation_constant_formation scheme
    Σ ΣP kn constant :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PCUICTyping.wf_ext ΣP ->
  (forall name, PElimEnvironmentTyping.PElimGlobalMaps.quot_eq_shape Σ.1 name -> False) ->
  PElimEnvironmentTyping.PElimEnvTyping.lift_typing_conj
    (PElimTyping.typing scheme Σ)
    (translated_typing translate_eliminator ΣP) []
    (TermoptTypRel constant.(PElimAst.PElimEnvironment.cst_body)
      constant.(PElimAst.PElimEnvironment.cst_type)
      constant.(PElimAst.PElimEnvironment.cst_relevance)) ->
  PElimEnvironmentTyping.PElimGlobalMaps.on_quot_decl Σ kn constant ->
  ∑ constantP,
    (DeclarationTranslation.translate_constant_body
      (fun _ => translate_term translate_eliminator ΣP) constant = Some constantP) ×
    PCUICAst.PCUICGlobalMaps.on_constant_decl
      (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing) ΣP kn constantP.
Proof.
  intros agreement formed no_equality typed quotient.
  destruct (translation_constant_sorting scheme
    translate_eliminator Σ ΣP constant typed) as [constantP [translated typedP]].
  exists constantP. split; [exact translated|]. split; [exact typedP|]. constructor.
  eapply translation_quot_declaration; eassumption.
Qed.

End QuotientFormation.

Section DeclarationMetadata.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** A translated declaration is checked under precisely the universe extension
    used for its source; translation never chooses a new declaration instance. *)
Lemma translation_global_decl_universes Σ kn declaration declarationP :
  translate_global_decl translate_eliminator Σ kn declaration = Some declarationP ->
  PCUICAst.PCUICLookup.universes_decl_of_decl declarationP =
    DeclarationTranslation.declaration_universes declaration.
Proof.
  destruct declaration as [constant|mib]; cbn [translate_global_decl].
  - destruct (DeclarationTranslation.translate_constant_body
      (fun _ => translate_term translate_eliminator Σ) constant)
      as [constantP|] eqn:translated; [|discriminate].
    intros equality. inversion equality; subst declarationP. cbn.
    exact (translation_constant_metadata _ _ _ _ translated).1.
  - destruct (translate_mutual_inductive_body translate_eliminator Σ kn mib)
      as [mibP|] eqn:translated; [|discriminate].
    intros equality. inversion equality; subst declarationP. cbn.
    destruct (translation_block_metadata _ _ _ _ _ translated)
      as [_ [_ [_ [universes variance]]]]. exact universes.
Qed.

(** Source freshness transfers because the declaration traversal keeps names. *)
Lemma translation_global_fresh univs retro declarations declarationsP kn :
  DeclarationTranslation.translate_global_declarations
    (translate_global_decl translate_eliminator) univs retro declarations = Some declarationsP ->
  PElimEnvironmentTyping.PElimGlobalMaps.fresh_global kn declarations ->
  PCUICAst.PCUICGlobalMaps.fresh_global kn declarationsP.
Proof.
  intros translated fresh.
  apply (proj2 (PCUICAst.PCUICGlobalMaps.fresh_global_iff_not_In _ _)).
  rewrite (translate_global_declarations_names _ _ _ _ _ translated).
  exact (proj1 (PElimEnvironmentTyping.PElimGlobalMaps.fresh_global_iff_not_In _ _) fresh).
Qed.

End DeclarationMetadata.



Section ComparisonRules.
Context {cf : checker_flags}.
Context {pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion}.
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Sorting an assumption supplies both its translated context and its domain.
    The relevance annotation is inherited from the same source judgment. *)
Lemma translation_comparison_assumption Σ ΣP Γ (na : aname) A s :
  PElimEnvTyping.lift_typing
    (fun Σ Γ t T =>
      PElimTyping.typing scheme Σ Γ t T ×
      translated_typing translate_eliminator ΣP Γ t T) Σ Γ (j_vass_s na A s) ->
  ∑ ΓP AP,
    (translate_context translate_eliminator ΣP Γ = Some ΓP) ×
    (translate_term translate_eliminator ΣP A = Some AP) ×
    PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing ΣP ΓP
      (j_vass_s na AP s).
Proof.
  intros [_ [q [[source_sorted translated_sorted] [[recorded relevance]]]]].
  cbn in recorded. subst q.
  destruct (translated_sorting _ _ _ _ _ translated_sorted)
    as [ΓP [AP [context_translation [type_translation sortedP]]]].
  exists ΓP, AP. split; [exact context_translation|]. split; [exact type_translation|].
  split; [exact tt|]. exists s. split; [exact sortedP|].
  constructor. split; [reflexivity|exact relevance].
Qed.

(** A local definition additionally translates its value; its sorting and
    relevance evidence are retained from the source lifted judgment. *)
Lemma translation_comparison_definition Σ ΣP Γ (na : aname) value A s :
  PElimEnvTyping.lift_typing
    (fun Σ Γ t T =>
      PElimTyping.typing scheme Σ Γ t T ×
      translated_typing translate_eliminator ΣP Γ t T) Σ Γ
      (Judge (Some value) A (Some s) (Some na.(binder_relevance))) ->
  ∑ ΓP valueP AP,
    (translate_context translate_eliminator ΣP Γ = Some ΓP) ×
    (translate_term translate_eliminator ΣP value = Some valueP) ×
    (translate_term translate_eliminator ΣP A = Some AP) ×
    PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing ΣP ΓP
      (Judge (Some valueP) AP (Some s) (Some na.(binder_relevance))).
Proof.
  intros [[source_typed translated_value]
    [q [[source_sorted translated_sorted] [[recorded relevance]]]]].
  cbn in recorded. subst q.
  destruct translated_value
    as [ΓP [valueP [AP [context_translation [value_translation [type_translation typedP]]]]]].
  destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation translated_sorted)
    as [AP' [type_translation' sortedP]].
  rewrite type_translation in type_translation'. inversion type_translation'; subst AP'.
  exists ΓP, valueP, AP. split; [exact context_translation|].
  split; [exact value_translation|]. split; [exact type_translation|].
  split; [exact typedP|]. exists s. split; [exact sortedP|].
  constructor. split; [reflexivity|exact relevance].
Qed.

(** Reflexivity requires exactly the translated typing premise. *)
Lemma translation_comparison_refl ΣP Γ t A :
  translated_typing translate_eliminator ΣP Γ t A ->
  translated_comparison translate_eliminator ΣP Γ t t A.
Proof.
  intros [ΓP [tP [AP [context_translation [term_translation [type_translation typed]]]]]].
  exists ΓP, tP, tP, AP. repeat split; try assumption.
  now apply PCUICCumulativitySpec.conv_Refl.
Qed.

(** Symmetry reuses the witnesses in reverse endpoint order. *)
Lemma translation_comparison_sym ΣP Γ t u A :
  translated_comparison translate_eliminator ΣP Γ t u A ->
  translated_comparison translate_eliminator ΣP Γ u t A.
Proof.
  intros [ΓP [tP [uP [AP [context_translation [left_translation
    [right_translation [type_translation compared]]]]]]]].
  exists ΓP, uP, tP, AP. repeat split; try assumption.
  now apply PCUICCumulativitySpec.conv_Sym.
Qed.

(** Retyping a comparison uses the sorting and type-comparison premises;
    their independently produced witnesses coincide by determinism. *)
Lemma translation_comparison_cumul ΣP Γ t u A B s :
  translated_comparison translate_eliminator ΣP Γ t u A ->
  translated_typing translate_eliminator ΣP Γ B (PElimAst.tSort s) ->
  translated_comparison translate_eliminator ΣP Γ A B (PElimAst.tSort s) ->
  translated_comparison translate_eliminator ΣP Γ t u B.
Proof.
  intros [ΓP [tP [uP [AP [context_translation [left_translation
    [right_translation [type_translation compared]]]]]]]] sorted type_compared.
  destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation sorted)
    as [BP [result_translation result_sorted]].
  destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation type_compared)
    as [AP' [BP' [sortP [type_translation' [result_translation'
      [sort_translation compared_types]]]]]].
  rewrite type_translation in type_translation'. inversion type_translation'; subst AP'.
  rewrite result_translation in result_translation'. inversion result_translation'; subst BP'.
  cbn in sort_translation. inversion sort_translation; subst sortP.
  exists ΓP, tP, uP, BP. repeat split; try assumption.
  eapply PCUICCumulativitySpec.conv_Conv; eassumption.
Qed.

(** Only this rule depends on how primitive eliminator heads are expanded.
    All applied arguments are handled by ordinary application congruence. *)
Lemma translation_comparison_eliminator
    (intermediate : PElimToPCUICIntermediateSpecification pelim_positivity
      scheme translate_eliminator)
    ΣP Γ ind u u' s s' T :
  PCUICTyping.wf_ext ΣP ->
  translated_typing translate_eliminator ΣP Γ (PElimAst.tElim ind u s) T ->
  translated_typing translate_eliminator ΣP Γ (PElimAst.tElim ind u' s') T ->
  PCUICEquality.cmp_universe_instance
    (compare_universe (PCUICAst.PCUICLookup.global_ext_constraints ΣP) Conv) u u' ->
  compare_sort (PCUICAst.PCUICLookup.global_ext_constraints ΣP) Conv s s' ->
  translated_comparison translate_eliminator ΣP Γ (PElimAst.tElim ind u s) (PElimAst.tElim ind u' s') T.
Proof.
  intros target_wf [ΓP [body [TP [context_translation [expanded [type_translation typed]]]]]]
    other_typed instances sorts.
  destruct (translated_typing_at_context _ _ _ _ _ _ context_translation other_typed)
    as [body' [TP' [expanded' [type_translation' typed']]]].
  rewrite type_translation in type_translation'. inversion type_translation'; subst TP'.
  exists ΓP, body, body', TP. repeat split; try assumption.
  eapply eliminator_translation_congruent; eassumption.
Qed.

End ComparisonRules.

Section LocalTypingPreservation.
Context {cf : checker_flags}.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).
Context (intermediate : PElimToPCUICIntermediateSpecification pelim_positivity
  scheme translate_eliminator).

(** Reconstruct typing over corresponding environments containing empty
    inductives. The ordinary rules are shared by every eliminator instance;
    only constructor and projection rules use the empty-component hypothesis. *)
Lemma translation_typing_step_empty_inductives Σ ΣP bound :
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP ->
  (forall ind mib idecl,
    PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
    idecl.(PElimAst.PElimEnvironment.ind_ctors) = []) ->
  (forall Γ t A
      (derivation : PElimTyping.typing scheme Σ Γ t A),
    PElimTypingProperties.typing_size _ derivation < bound ->
    translated_typing translate_eliminator ΣP Γ t A) ->
  (forall Γ t u A
      (comparison : PElimCumulativitySpec.convSpec0 scheme
        (PElimTyping.typing scheme) Σ Γ t u A),
    PElimTypingProperties.cumulSpec0_size _
      (@PElimTypingProperties.typing_size cf scheme)
      comparison < bound ->
    translated_comparison translate_eliminator ΣP Γ t u A) ->
  forall Γ t A
    (derivation : PElimTyping.typing scheme Σ Γ t A),
    PElimTypingProperties.typing_size _ derivation < S bound ->
    translated_typing translate_eliminator ΣP Γ t A.
Proof.
  intros source_wf target_wf agreement empty_components IH comparisonIH
    Γ t A derivation size_bound.
    pose (formed := PElimTypingProperties.typing_wf_local _ _ _ _ _ derivation).
    pose proof (PElimTypingProperties.typing_wf_local_size _ derivation) as context_size.
    assert (formed_conj : PElimEnvTyping.All_local_env
      (PElimEnvTyping.lift_typing_conj
        (PElimTyping.typing scheme Σ)
        (translated_typing translate_eliminator ΣP)) Γ).
    { eapply PElimTypingProperties.wf_local_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := formed) (bound := bound).
      - exact IH.
      - unfold formed. lia. }
    assert (formedP : ∑ ΓP,
      (translate_context translate_eliminator ΣP Γ = Some ΓP) ×
      PCUICAst.PCUICEnvTyping.All_local_env
        (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΓP).
    { eapply translation_local_context. exact formed_conj. }
    destruct formedP as [ΓP [context_translation context_formedP]].
    clear context_size formed.
    destruct derivation as
      [Σ0 Γ0 i declaration local lookup
      |Σ0 Γ0 s local sort_valid
      |Σ0 Γ0 na domain codomain sA sB domain_sorting codomain_sorting
      |Σ0 Γ0 na domain body codomain sA sB domain_sorting codomain_sorting body_typing
      |Σ0 Γ0 na value ty body result s sResult value_sorting result_sorting body_typing
      |Σ0 Γ0 function na domain codomain sA sB arg domain_sorting codomain_sorting function_typing argument_typing
      |Σ0 Γ0 kn u constant local declared instance_valid
      |Σ0 Γ0 ind u args mib idecl local declared instance_valid instantiation
      |Σ0 Γ0 ind constructor u args mib idecl cdecl local declared instance_valid instantiation
      |Σ0 Γ0 ind u s mib idecl T q local declared instance_valid sort_valid allowed generated type_sorting
      |Σ0 Γ0 projection value u mib idecl cdecl pdecl args s declared instance_valid value_typing npars instantiation result_sorting sort_comparison
      |Σ0 Γ0 primitive prim_ty constant local registered declared invariants payload
      |Σ0 Γ0 value ty result s value_typing result_sorting comparison
      |Σ0 Γ0 A s s' sorted valid allowed
      |Σ0 Γ0 t A s s' typed sorted valid allowed
      |Σ0 Γ0 t A s s' typed sorted valid allowed
      |Σ0 Γ0 na sA sB A B s s' sT sU f typed sorted conclusion relevant valid allowed raised_sorted
      |Σ0 Γ0 key value md view local declared].
    - assert (variable : ∑ AP,
        (translate_term translate_eliminator ΣP
          (PElimAst.lift (S i) 0 declaration.(decl_type)) = Some AP) ×
        PCUICTyping.typing ΣP ΓP (PCUICAst.tRel i) AP).
      { eapply translation_rel_typing; eassumption. }
      destruct variable as [AP [type_translation typed]].
      exists ΓP, (PCUICAst.tRel i), AP.
      split; [exact context_translation|]. split; [reflexivity|]. split; assumption.
    - exists ΓP, (PCUICAst.tSort s), (PCUICAst.tSort (Sort.super s)).
      repeat split; try reflexivity; try assumption.
      eapply translation_sort_typing; eassumption.
    - pose proof domain_sorting as source_domain.
      destruct domain_sorting as [domain_unit [q [domain_derivation [[recorded relevance]]]]].
      cbn in recorded. subst q.
      cbn in domain_derivation.
      change (S (Nat.max
        (PElimTypingProperties.typing_size _ codomain_sorting)
        (PElimTypingProperties.typing_size _ domain_derivation)) < S bound) in size_bound.
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ domain_derivation ltac:(lia)))
        as [domainP [domain_translation domain_sortedP]].
      assert (extended : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vass na sA domain :: Γ0) =
        Some (PCUICAst.PCUICEnvironment.vass na sA domainP :: ΓP)).
      { eapply translate_context_vass; eassumption. }
      destruct (translated_sorting_at_context _ _ _ _ _ _ extended
        (IH _ _ _ codomain_sorting ltac:(lia)))
        as [codomainP [codomain_translation codomain_sortedP]].
      assert (translated_product :
        (translate_term translate_eliminator ΣP (PElimAst.tProd na sA sB domain codomain) =
          Some (PCUICAst.tProd na sA sB domainP codomainP)) ×
        PCUICTyping.typing ΣP ΓP (PCUICAst.tProd na sA sB domainP codomainP)
          (PCUICAst.tSort (Sort.sort_of_product sA sB))).
      { eapply translation_product_typing with (Σ := Σ0) (Γ := Γ0) (A := domain);
          eassumption. }
      destruct translated_product as [term_translation typed].
      exists ΓP, (PCUICAst.tProd na sA sB domainP codomainP),
        (PCUICAst.tSort (Sort.sort_of_product sA sB)).
      split; [exact context_translation|]. split; [exact term_translation|].
      split; [reflexivity|exact typed].
    - pose proof domain_sorting as source_domain.
      destruct domain_sorting as [domain_unit [q [domain_derivation [[recorded relevance]]]]].
      cbn in recorded. subst q.
      cbn in domain_derivation.
      change (S (Nat.max
        (Nat.max (PElimTypingProperties.typing_size _ codomain_sorting)
          (PElimTypingProperties.typing_size _ body_typing))
        (PElimTypingProperties.typing_size _ domain_derivation)) < S bound) in size_bound.
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ domain_derivation ltac:(lia)))
        as [domainP [domain_translation domain_sortedP]].
      assert (extended : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vass na sA domain :: Γ0) =
        Some (PCUICAst.PCUICEnvironment.vass na sA domainP :: ΓP)).
      { eapply translate_context_vass; eassumption. }
      destruct (translated_sorting_at_context _ _ _ _ _ _ extended
        (IH _ _ _ codomain_sorting ltac:(lia)))
        as [codomainP [codomain_translation codomain_sortedP]].
      destruct (translated_typing_at_context _ _ _ _ _ _ extended
        (IH _ _ _ body_typing ltac:(lia)))
        as [bodyP [body_typeP [body_translation [body_type_translation body_typedP]]]].
      rewrite codomain_translation in body_type_translation.
      inversion body_type_translation; subst body_typeP.
      assert (translated_lambda :
        (translate_term translate_eliminator ΣP
          (PElimAst.tLambda na sA sB domain codomain body) =
          Some (PCUICAst.tLambda na sA sB domainP codomainP bodyP)) ×
        PCUICTyping.typing ΣP ΓP (PCUICAst.tLambda na sA sB domainP codomainP bodyP)
          (PCUICAst.tProd na sA sB domainP codomainP)).
      { eapply translation_lambda_typing with (Σ := Σ0) (Γ := Γ0) (A := domain);
          eassumption. }
      destruct translated_lambda as [term_translation typed].
      exists ΓP, (PCUICAst.tLambda na sA sB domainP codomainP bodyP),
        (PCUICAst.tProd na sA sB domainP codomainP).
      split; [exact context_translation|]. split; [exact term_translation|]. split.
      + cbn. now rewrite domain_translation, codomain_translation.
      + exact typed.
    - pose proof value_sorting as source_value.
      destruct value_sorting as [value_derivation [q [type_derivation [[recorded relevance]]]]].
      cbn in recorded. subst q.
      cbn in type_derivation, value_derivation.
      change (S (Nat.max
        (Nat.max (PElimTypingProperties.typing_size _ result_sorting)
          (PElimTypingProperties.typing_size _ body_typing))
        (PElimTypingProperties.typing_size _ value_derivation +
          PElimTypingProperties.typing_size _ type_derivation)) < S bound) in size_bound.
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ type_derivation ltac:(lia)))
        as [typeP [type_translation type_sortedP]].
      destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ value_derivation ltac:(lia)))
        as [valueP [value_typeP [value_translation [value_type_translation value_typedP]]]].
      rewrite type_translation in value_type_translation.
      inversion value_type_translation; subst value_typeP.
      assert (extended : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vdef na s value ty :: Γ0) =
        Some (PCUICAst.PCUICEnvironment.vdef na s valueP typeP :: ΓP)).
      { eapply translate_context_vdef; eassumption. }
      destruct (translated_sorting_at_context _ _ _ _ _ _ extended
        (IH _ _ _ result_sorting ltac:(lia)))
        as [resultP [result_translation result_sortedP]].
      destruct (translated_typing_at_context _ _ _ _ _ _ extended
        (IH _ _ _ body_typing ltac:(lia)))
        as [bodyP [body_typeP [body_translation [body_type_translation body_typedP]]]].
      rewrite result_translation in body_type_translation.
      inversion body_type_translation; subst body_typeP.
      assert (translated_let :
        (translate_term translate_eliminator ΣP (PElimAst.tLetIn na s value ty body result) =
          Some (PCUICAst.tLetIn na s valueP typeP bodyP resultP)) ×
        (translate_term translate_eliminator ΣP (PElimAst.subst [value] 0 result) =
          Some (PCUICAst.subst [valueP] 0 resultP)) ×
        PCUICTyping.typing ΣP ΓP (PCUICAst.tLetIn na s valueP typeP bodyP resultP)
          (PCUICAst.subst [valueP] 0 resultP)).
      { eapply translation_let_typing with
          (Σ := Σ0) (Γ := Γ0) (value := value) (ty := ty); eassumption. }
      destruct translated_let as [term_translation [result_type_translation typed]].
      exists ΓP, (PCUICAst.tLetIn na s valueP typeP bodyP resultP),
        (PCUICAst.subst [valueP] 0 resultP).
      split; [exact context_translation|]. split; [exact term_translation|]. split; assumption.
    - pose proof domain_sorting as source_domain.
      destruct domain_sorting as [domain_unit [q [domain_derivation [[recorded relevance]]]]].
      cbn in recorded. subst q.
      cbn in domain_derivation.
      change (S (Nat.max
        (PElimTypingProperties.typing_size _ domain_derivation)
        (Nat.max (PElimTypingProperties.typing_size _ codomain_sorting)
          (Nat.max (PElimTypingProperties.typing_size _ function_typing)
            (PElimTypingProperties.typing_size _ argument_typing)))) < S bound) in size_bound.
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ domain_derivation ltac:(lia)))
        as [domainP [domain_translation domain_sortedP]].
      assert (extended : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vass na sA domain :: Γ0) =
        Some (PCUICAst.PCUICEnvironment.vass na sA domainP :: ΓP)).
      { eapply translate_context_vass; eassumption. }
      destruct (translated_sorting_at_context _ _ _ _ _ _ extended
        (IH _ _ _ codomain_sorting ltac:(lia)))
        as [codomainP [codomain_translation codomain_sortedP]].
      destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ function_typing ltac:(lia)))
        as [functionP [function_typeP [function_translation [function_type_translation function_typedP]]]].
      cbn in function_type_translation.
      rewrite domain_translation, codomain_translation in function_type_translation.
      inversion function_type_translation; subst function_typeP.
      destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ argument_typing ltac:(lia)))
        as [argumentP [argument_typeP [argument_translation [argument_type_translation argument_typedP]]]].
      rewrite domain_translation in argument_type_translation.
      inversion argument_type_translation; subst argument_typeP.
      assert (translated_app :
        (translate_term translate_eliminator ΣP (PElimAst.tApp na sA sB domain codomain function arg) =
          Some (PCUICAst.tApp na sA sB domainP codomainP functionP argumentP)) ×
        (translate_term translate_eliminator ΣP (PElimAst.subst [arg] 0 codomain) =
          Some (PCUICAst.subst [argumentP] 0 codomainP)) ×
        PCUICTyping.typing ΣP ΓP (PCUICAst.tApp na sA sB domainP codomainP functionP argumentP)
          (PCUICAst.subst [argumentP] 0 codomainP)).
      { eapply translation_application_typing with
          (Σ := Σ0) (Γ := Γ0) (A := domain); eassumption. }
      destruct translated_app as [term_translation [result_type_translation typed]].
      exists ΓP, (PCUICAst.tApp na sA sB domainP codomainP functionP argumentP),
        (PCUICAst.subst [argumentP] 0 codomainP).
      split; [exact context_translation|]. split; [exact term_translation|]. split; assumption.
    - eapply translation_constant_typing; eassumption.
    - change (S (S (Nat.max
        (PElimEnvTyping.All_local_env_size
          (@PElimTypingProperties.typing_size cf scheme Σ0) _ local)
        (PElimTypingProperties.ctx_inst_size _
          (@PElimTypingProperties.typing_size cf scheme) instantiation)))
          < S bound) in size_bound.
      assert (arguments_conj : PElimEnvTyping.ctx_inst
        (fun Δ t T => PElimTyping.typing scheme Σ0 Δ t T ×
          translated_typing translate_eliminator ΣP Δ t T)
        Γ0 args (List.rev (PElimEnvironmentTyping.ind_telescope mib idecl u))).
      { eapply PElimTypingProperties.ctx_inst_conj_bounded with
          (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
          (proof := instantiation) (bound := bound).
        - exact (IH Γ0).
        - change (PElimTypingProperties.ctx_inst_size _
            (@PElimTypingProperties.typing_size cf scheme)
            instantiation < bound). lia. }
      eapply translation_inductive_typing; eassumption.
    - clear size_bound. destruct declared as [inductive_declared constructor_lookup].
      rewrite (empty_components _ _ _ inductive_declared) in constructor_lookup.
      destruct constructor; discriminate.
    - change (S (Nat.max
        (PElimEnvTyping.All_local_env_size
          (@PElimTypingProperties.typing_size cf scheme Σ0) _ local)
        (PElimTypingProperties.typing_size _ type_sorting)) < S bound) in size_bound.
      eapply translation_eliminator_typing; try eassumption.
      exact (IH _ _ _ type_sorting
        ltac:(lia)).
    - clear size_bound. destruct declared as [[inductive_declared constructor_lookup] rest].
      rewrite (empty_components _ _ _ inductive_declared) in constructor_lookup.
      discriminate.
    - change (S (Nat.max
        (PElimEnvTyping.All_local_env_size
          (@PElimTypingProperties.typing_size cf scheme Σ0) _ local)
        (PElimTypingProperties.primitive_typing_hyps_size _
          (@PElimTypingProperties.typing_size cf scheme)
          _ _ _ payload)) < S bound) in size_bound.
      assert (payload_conj : PElimCumulativitySpec.primitive_typing_hyps
        (fun Σ' Δ t T =>
          PElimTyping.typing scheme Σ' Δ t T ×
          translated_typing translate_eliminator ΣP Δ t T) Σ0 Γ0 primitive).
      { eapply PElimTypingProperties.primitive_typing_hyps_conj_bounded with
          (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
          (proof := payload) (bound := bound).
        - exact (IH Γ0).
        - change (PElimTypingProperties.primitive_typing_hyps_size _
            (@PElimTypingProperties.typing_size cf scheme)
            _ _ _ payload < bound). lia. }
      eapply translation_primitive_typing; eassumption.
    - change (S (Nat.max
        (PElimTypingProperties.typing_size _ value_typing)
        (Nat.max (PElimTypingProperties.typing_size _ result_sorting)
          (PElimTypingProperties.cumulSpec0_size _
            (@PElimTypingProperties.typing_size cf scheme)
            comparison))) < S bound) in size_bound.
      destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ value_typing
          ltac:(lia)))
        as [valueP [typeP [value_translation [type_translation value_typedP]]]].
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ result_sorting
          ltac:(lia)))
        as [resultP [result_translation result_sortedP]].
      exists ΓP, valueP, resultP.
      split; [exact context_translation|]. split; [exact value_translation|].
      split; [exact result_translation|].
      destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
        (comparisonIH _ _ _ _ comparison ltac:(lia)))
        as [typeP' [resultP' [sortP [type_translation'
          [result_translation' [sort_translation comparisonP]]]]]].
      rewrite type_translation in type_translation'. inversion type_translation'; subst typeP'.
      rewrite result_translation in result_translation'. inversion result_translation'; subst resultP'.
      cbn in sort_translation. inversion sort_translation; subst sortP.
      eapply PCUICTyping.type_Conv; eassumption.
    - change (S (PElimTypingProperties.typing_size _ sorted) < S bound) in size_bound.
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ sorted ltac:(lia))) as [AP [translated_A typed_A]].
      exists ΓP, (PCUICAst.tUp s s' AP), (PCUICAst.tSort s').
      split; [exact context_translation|].
      split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
      split; [reflexivity|].
      apply PCUICTyping.type_Up; [exact typed_A| |].
      + eapply translation_wf_sort; eassumption.
      + now rewrite <- (translation_universe_constraints _ _ _ agreement).
    - change (S (Nat.max (PElimTypingProperties.typing_size _ typed)
        (PElimTypingProperties.typing_size _ sorted)) < S bound) in size_bound.
      destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ typed ltac:(lia))) as [tP [AP [translated_t [translated_A typed_t]]]].
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ sorted ltac:(lia))) as [AP' [translated_A' typed_A]].
      rewrite translated_A in translated_A'. injection translated_A' as <-.
      exists ΓP, tP, (PCUICAst.tUp s s' AP).
      split; [exact context_translation|]. split; [exact translated_t|].
      split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
      eapply PCUICTyping.type_Raise; [exact typed_t|exact typed_A| |].
      + eapply translation_wf_sort; eassumption.
      + now rewrite <- (translation_universe_constraints _ _ _ agreement).
    - change (S (Nat.max (PElimTypingProperties.typing_size _ typed)
        (PElimTypingProperties.typing_size _ sorted)) < S bound) in size_bound.
      destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ typed ltac:(lia))) as [tP [raisedP [translated_t [translated_raised typed_t]]]].
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ sorted ltac:(lia))) as [AP [translated_A typed_A]].
      cbn [translate_term bind option_monad] in translated_raised.
      rewrite translated_A in translated_raised. injection translated_raised as <-.
      exists ΓP, tP, AP. split; [exact context_translation|].
      split; [exact translated_t|]. split; [exact translated_A|].
      eapply PCUICTyping.type_Lower; [exact typed_t|exact typed_A| |].
      + eapply translation_wf_sort; eassumption.
      + now rewrite <- (translation_universe_constraints _ _ _ agreement).
    - change (S (Nat.max (PElimTypingProperties.typing_size _ typed)
        (Nat.max (PElimTypingProperties.typing_size _ sorted)
          (PElimTypingProperties.typing_size _ raised_sorted))) < S bound) in size_bound.
      destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ typed ltac:(lia))) as [fP [TP [translated_f [translated_T typed_f]]]].
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ sorted ltac:(lia))) as [TP' [translated_T' sorted_T]].
      destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
        (IH _ _ _ raised_sorted ltac:(lia))) as [UP [translated_U sorted_U]].
      rewrite translated_T in translated_T'. injection translated_T' as <-.
      pose proof (translate_term_arity translate_eliminator ΣP (tProd na sA sB A B) TP s s' conclusion translated_T)
        as [conclusionP [relevanceP [_ translated_U']]].
      rewrite translated_U in translated_U'. injection translated_U' as same_U. subst UP.
      cbn [translate_term bind option_monad] in translated_T.
      destruct (translate_term translate_eliminator ΣP A) as [AP|] eqn:translated_A; [|discriminate].
      destruct (translate_term translate_eliminator ΣP B) as [BP|] eqn:translated_B; [|discriminate].
      injection translated_T as <-.
      exists ΓP, (PCUICAst.tUpA (PCUICAst.tProd na sA sB AP BP) s' fP),
        (PCUICAst.arity_up (PCUICAst.tProd na sA sB AP BP) s').
      split; [exact context_translation|].
      split; [cbn [translate_term bind option_monad]; now rewrite translated_A, translated_B, translated_f|].
      split; [exact translated_U|].
      eapply PCUICTyping.type_UpA; [exact typed_f|exact sorted_T|exact conclusionP| | | |exact sorted_U].
      + now rewrite <- relevanceP.
      + eapply translation_wf_sort; eassumption.
      + now rewrite <- (translation_universe_constraints _ _ _ agreement).
    - pose proof (literal_nat_has_constructor _ _ _ view declared)
        as [declared_nat declared_zero].
      rewrite (empty_components _ _ _ declared_nat) in declared_zero.
      discriminate.
Qed.


End LocalTypingPreservation.

Section EnvironmentFormation.
Context {cf : checker_flags}.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

Context (agreement_of_translation : forall Σ ΣP,
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  PCUICTyping.wf_ext ΣP ->
  translate_environment translate_eliminator Σ = Some ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP).
Context (declaration_step : forall Σ ΣP kn declaration,
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimGlobalMaps.on_global_decl
    (pc := pelim_positivity)
    (PElimEnvTyping.lift_typing
      (PElimTyping.typing scheme)) Σ kn declaration ->
  ∑ declarationP,
    (translate_global_decl translate_eliminator ΣP kn declaration = Some declarationP) ×
    PCUICAst.PCUICGlobalMaps.on_global_decl
      (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing) ΣP kn declarationP).

(** Build the target environment oldest declaration first. The local step only
    sees already formed prefixes; freshness and universe declarations are copied. *)
Theorem translation_environment_formation Σ :
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  ∑ ΣP,
    (translate_environment translate_eliminator Σ = Some ΣP) × PCUICTyping.wf_ext ΣP.
Proof.
  intros source_formed.
  assert (step : forall univs retro declarations declarationsP kn declaration,
    Box (PElimGlobalMaps.on_global_univs univs) ->
    DeclarationTranslation.translate_global_declarations
      (translate_global_decl translate_eliminator) univs retro declarations = Some declarationsP ->
    PElimGlobalMaps.on_global_decls
      (pc := pelim_positivity)
      (PElimEnvTyping.lift_typing
        (PElimTyping.typing scheme))
      univs retro declarations ->
    PCUICAst.PCUICGlobalMaps.on_global_decls
      (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing)
      univs retro declarationsP ->
    PElimGlobalMaps.on_global_decls_data
      (pc := pelim_positivity)
      (PElimEnvTyping.lift_typing
        (PElimTyping.typing scheme))
      univs retro declarations kn declaration ->
    ∑ declarationP,
      (translate_global_decl translate_eliminator
        (PCUICAst.PCUICEnvironment.mk_global_env univs declarationsP retro,
          DeclarationTranslation.declaration_universes declaration) kn declaration =
        Some declarationP) ×
      PCUICAst.PCUICGlobalMaps.on_global_decls_data
        (PCUICAst.PCUICEnvTyping.lift_typing PCUICTyping.typing)
        univs retro declarationsP kn declarationP).
  { intros univs retro declarations declarationsP kn declaration universes_formed
      prefix_translated prefix_formed prefix_formedP checked.
    pose (prefix := (PElimEnvironment.mk_global_env univs declarations retro,
      DeclarationTranslation.declaration_universes declaration)).
    pose (prefixP := (PCUICAst.PCUICEnvironment.mk_global_env univs declarationsP retro,
      DeclarationTranslation.declaration_universes declaration)).
    assert (prefix_wf : PElimTyping.wf_ext pelim_positivity
      scheme prefix).
    { split.
      - split; [exact universes_formed|exact prefix_formed].
      - constructor. exact (PElimGlobalMaps.on_udecl_udecl _ _ _ _ _ _ checked). }
    assert (prefix_wfP : PCUICTyping.wf_ext prefixP).
    { split.
      - split; [exact universes_formed|exact prefix_formedP].
      - constructor. exact (PElimGlobalMaps.on_udecl_udecl _ _ _ _ _ _ checked). }
    assert (translated_prefix : translate_environment translate_eliminator prefix = Some prefixP).
    { unfold translate_environment, DeclarationTranslation.translate_environment,
        DeclarationTranslation.translate_global_env, prefix, prefixP. cbn.
      now rewrite prefix_translated. }
    pose proof (agreement_of_translation prefix prefixP prefix_wf prefix_wfP translated_prefix)
      as agreement.
    destruct (declaration_step prefix prefixP kn declaration prefix_wf prefix_wfP
      agreement (PElimGlobalMaps.on_global_decl_d _ _ _ _ _ _ checked))
      as [declarationP [translated_declaration declaration_formedP]].
    exists declarationP. split; [exact translated_declaration|].
    pose proof (translation_global_decl_universes _ _ _ _ _ translated_declaration)
      as universes.
    constructor.
    - eapply translation_global_fresh; [exact prefix_translated|].
      exact (PElimGlobalMaps.kn_fresh _ _ _ _ _ _ checked).
    - rewrite universes. exact (PElimGlobalMaps.on_udecl_udecl _ _ _ _ _ _ checked).
    - rewrite universes. exact declaration_formedP. }
  destruct Σ as [[univs declarations retro] extension].
  destruct source_formed as [[universes_formed declarations_formed] extension_formed].
  destruct (translation_global_declarations pelim_positivity scheme translate_eliminator step univs retro declarations
    universes_formed declarations_formed)
    as [declarationsP [translated declarations_formedP]].
  exists (PCUICAst.PCUICEnvironment.mk_global_env univs declarationsP retro, extension).
  split.
  - unfold translate_environment, DeclarationTranslation.translate_environment,
      DeclarationTranslation.translate_global_env. cbn. now rewrite translated.
  - split.
    + split; [exact universes_formed|exact declarations_formedP].
    + exact extension_formed.
Qed.

End EnvironmentFormation.

Section ConstantUnfoldingTranslation.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** A translated definition retains its body and its declared type, separately
    from the environment lookup that selected the definition. *)
Lemma translation_constant_body_parts Σ constant constantP body :
  DeclarationTranslation.translate_constant_body
    (fun _ => translate_term translate_eliminator Σ) constant = Some constantP ->
  constant.(PElimAst.PElimEnvironment.cst_body) = Some body ->
  ∑ bodyP,
    (constantP.(PCUICAst.PCUICEnvironment.cst_body) = Some bodyP) ×
    (translate_term translate_eliminator Σ body = Some bodyP) ×
    (translate_term translate_eliminator Σ constant.(PElimAst.PElimEnvironment.cst_type) =
      Some constantP.(PCUICAst.PCUICEnvironment.cst_type)).
Proof.
  intros translated has_body.
  unfold DeclarationTranslation.translate_constant_body in translated.
  rewrite has_body in translated.
  destruct (translate_term translate_eliminator Σ constant.(PElimAst.PElimEnvironment.cst_type))
    as [typeP|] eqn:translated_type; [|discriminate].
  destruct (translate_term translate_eliminator Σ body) as [bodyP|] eqn:translated_body;
    [|discriminate].
  inversion translated; subst constantP. exists bodyP.
  repeat split; assumption || reflexivity.
Qed.

(** Quotient computation reads the same declaration tags after translation. *)
Lemma translation_quotient_constant Σ ΣP kn constant kind :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 kn constant ->
  constant.(PElimAst.PElimEnvironment.cst_quot) = Some kind ->
  ∑ constantP,
    PCUICAst.PCUICLookup.declared_constant ΣP.1 kn constantP ×
    (constantP.(PCUICAst.PCUICEnvironment.cst_quot) = Some kind).
Proof.
  intros agreement declared tag.
  destruct (translation_declared_constant_body _ _ _ _ _ agreement declared)
    as [constantP [declaredP translated]].
  destruct (translation_constant_metadata _ _ _ _ translated) as [_ [_ [tagP body]]].
  exists constantP. split; [exact declaredP|]. now rewrite tagP.
Qed.

(** Global unfolding is transported using declaration agreement and universe
    naturality. No preservation theorem for the unfolded body's typing is used. *)
Lemma translation_delta_conversion Σ ΣP ΓP kn constant body u AP :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  (forall ind v s instance,
    translate_eliminator ΣP ind (subst_instance_instance instance v) (subst_instance_sort instance s) =
    option_map (PCUICAst.subst_instance_constr instance) (translate_eliminator ΣP ind v s)) ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 kn constant ->
  constant.(PElimAst.PElimEnvironment.cst_body) = Some body ->
  translate_term translate_eliminator ΣP
    (PElimAst.subst_instance_constr u constant.(PElimAst.PElimEnvironment.cst_type)) = Some AP ->
  PCUICTyping.typing ΣP ΓP (PCUICAst.tConst kn u) AP ->
  ∑ bodyP,
    (translate_term translate_eliminator ΣP (PElimAst.subst_instance_constr u body) = Some bodyP) ×
    PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP (PCUICAst.tConst kn u) bodyP AP.
Proof.
  intros agreement universes declared has_body type_translation typed.
  destruct (translation_declared_constant_body _ _ _ _ _ agreement declared)
    as [constantP [declaredP declaration_translation]].
  destruct (translation_constant_body_parts _ _ _ _ declaration_translation has_body)
    as [bodyP [body_shape [body_translation declared_type]]].
  rewrite (translate_term_universes_all _ _ _ (fun ind v s => universes ind v s u)), declared_type in type_translation.
  cbn in type_translation. injection type_translation as <-.
  exists (PCUICAst.subst_instance_constr u bodyP). split.
  - rewrite (translate_term_universes_all _ _ _ (fun ind v s => universes ind v s u)), body_translation. reflexivity.
  - eapply PCUICCumulativitySpec.conv_delta; eassumption.
Qed.

End ConstantUnfoldingTranslation.

Section LocalUnfoldingTranslation.
Context {cf : checker_flags} {gc : PCUICGuard.GuardChecker}.
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Local unfolding uses the same entry in the translated context; both its
    stored body and type are lifted by the same number of binders. *)
Lemma translation_rel_conversion ΣP Γ ΓP i declaration body :
  (forall ind u s expansion, translate_eliminator ΣP ind u s = Some expansion ->
    PCUICAst.closedn 0 expansion = true) ->
  translate_context translate_eliminator ΣP Γ = Some ΓP ->
  PCUICAst.PCUICEnvTyping.All_local_env
    (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΓP ->
  nth_error Γ i = Some declaration ->
  declaration.(decl_body) = Some body ->
  ∑ bodyP typeP,
    (translate_term translate_eliminator ΣP (PElimAst.lift (S i) 0 body) = Some bodyP) ×
    (translate_term translate_eliminator ΣP
      (PElimAst.lift (S i) 0 declaration.(decl_type)) = Some typeP) ×
    PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP (PCUICAst.tRel i) bodyP typeP.
Proof.
  intros closed translated formed selected has_body.
  destruct (translate_context_nth_error _ _ _ _ _ _ translated selected)
    as [declarationP [selectedP [names [sorts [type_translation body_translation]]]]].
  rewrite has_body in body_translation.
  destruct declarationP.(decl_body) as [bodyP|] eqn:bodyP_shape;
    [|contradiction].
  exists (PCUICAst.lift (S i) 0 bodyP),
    (PCUICAst.lift (S i) 0 declarationP.(decl_type)).
  split.
  - rewrite (translate_term_lift _ _ closed), body_translation. reflexivity.
  - split.
    + rewrite (translate_term_lift _ _ closed), type_translation. reflexivity.
    + eapply PCUICCumulativitySpec.conv_rel; eassumption.
Qed.

End LocalUnfoldingTranslation.
Section InductiveComparisonTranslation.
Context {cf : checker_flags}.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).
Context (intermediate : PElimToPCUICIntermediateSpecification pelim_positivity
  scheme translate_eliminator).

(** Inductive comparison uses the translated declaration and the dependent
    comparison of its arguments, with the same instantiated telescope. *)
Lemma translation_inductive_comparison Σ ΣP Γ ΓP ind u u' args args' mib idecl :
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP ->
  translate_context translate_eliminator ΣP Γ = Some ΓP ->
  PCUICAst.PCUICEnvTyping.All_local_env
    (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΓP ->
  PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
  PElimEnvironmentTyping.PElimLookup.consistent_instance_ext Σ
    mib.(PElimAst.PElimEnvironment.ind_universes) u ->
  PElimEnvironmentTyping.PElimLookup.consistent_instance_ext Σ
    mib.(PElimAst.PElimEnvironment.ind_universes) u' ->
  PElimCumulativitySpec.cmp_universe_instance
    (compare_universe (PElimEnvironmentTyping.PElimLookup.global_ext_constraints Σ) Conv) u u' ->
  PElimCumulativitySpec.conv_ctx_inst
    (fun Δ t v T => PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Δ t v T ×
      translated_comparison translate_eliminator ΣP Δ t v T)
    Γ args args' (List.rev (PElimEnvironmentTyping.ind_telescope mib idecl u)) ->
  translated_comparison translate_eliminator ΣP Γ (PElimAst.tInd ind u args)
    (PElimAst.tInd ind u' args')
    (PElimAst.tSort (subst_instance_sort u idecl.(PElimAst.PElimEnvironment.ind_sort))).
Proof.
  intros target_wf agreement context_translation context_formedP declared
    instance_valid instance_valid' compared_instances instantiation.
  destruct (translation_declared_inductive translate_eliminator _ _ _ _ _ agreement declared)
    as [mibP [ideclP [declaredP [signature [parameters universes]]]]].
  destruct signature as [indices [arity [component_sort [arity_sort relevance]]]].
  assert (universe_law : forall ind' v s,
    translate_eliminator ΣP ind' (subst_instance_instance u v) (subst_instance_sort u s) =
    option_map (PCUICAst.subst_instance_constr u) (translate_eliminator ΣP ind' v s)).
  { intros. eapply eliminator_translation_universes. exact intermediate. }
  assert (telescope_translation :
    translate_context translate_eliminator ΣP
      (List.rev (PElimEnvironmentTyping.ind_telescope mib idecl u)) =
    Some (List.rev (PCUICCumulativitySpec.ind_telescope mibP ideclP u))).
  { apply translate_context_rev.
    unfold PElimEnvironmentTyping.ind_telescope, PCUICCumulativitySpec.ind_telescope.
    eapply translate_context_universes; [exact universe_law|].
    apply translate_context_app; assumption. }
  assert (closed_expansions : forall ind' v s expansion,
    translate_eliminator ΣP ind' v s = Some expansion ->
    PCUICAst.closedn 0 expansion = true).
  { intros. eapply eliminator_translation_closed; eassumption. }
  assert (argument_transfer : forall arg arg' ty,
    (PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Γ arg arg' ty ×
      translated_comparison translate_eliminator ΣP Γ arg arg' ty) ->
    ∑ argP argP' tyP,
      (translate_term translate_eliminator ΣP arg = Some argP) ×
      (translate_term translate_eliminator ΣP arg' = Some argP') ×
      (translate_term translate_eliminator ΣP ty = Some tyP) ×
      PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP argP argP' tyP).
  { intros arg arg' ty [_ translated].
    eapply translated_comparison_at_context; eassumption. }
  destruct (translate_cumul_ctx_inst translate_eliminator ΣP closed_expansions
    (fun Δ t v T => PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Δ t v T ×
      translated_comparison translate_eliminator ΣP Δ t v T)
    (fun Δ => PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP Δ)
    Γ ΓP argument_transfer args args'
    (List.rev (PElimEnvironmentTyping.ind_telescope mib idecl u))
    (List.rev (PCUICCumulativitySpec.ind_telescope mibP ideclP u)) instantiation telescope_translation)
    as [argsP [argsP' [arguments_translation [arguments_translation' instantiationP]]]].
  exists ΓP, (PCUICAst.tInd ind u argsP), (PCUICAst.tInd ind u' argsP'),
    (PCUICAst.tSort (subst_instance_sort u idecl.(PElimAst.PElimEnvironment.ind_sort))).
  split; [exact context_translation|]. split.
  - cbn. now rewrite arguments_translation.
  - split; [cbn; now rewrite arguments_translation'|].
    split; [reflexivity|]. rewrite <- component_sort.
    eapply PCUICCumulativitySpec.conv_Ind.
    + exact context_formedP.
    + exact declaredP.
    + rewrite universes. eapply translation_consistent_instance; eassumption.
    + rewrite universes. eapply translation_consistent_instance; eassumption.
    + unfold PCUICEquality.cmp_universe_instance, PElimCumulativitySpec.cmp_universe_instance in *.
      rewrite <- (translation_universe_constraints translate_eliminator _ _ agreement).
      exact compared_instances.
    + exact instantiationP.
Qed.

End InductiveComparisonTranslation.

Section PrimitiveComparisonTranslation.
Context {cf : checker_flags} {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** Primitive comparison shares the payload translation used by typing;
    pairwise array comparison supplies exactly its remaining premises. *)
Lemma translation_primitive_comparison Σ ΣP Γ ΓP primitive primitive' prim_ty constant :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  translate_context translate_eliminator ΣP Γ = Some ΓP ->
  PCUICAst.PCUICEnvTyping.All_local_env
    (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΓP ->
  PElimAst.PElimEnvironment.primitive_constant Σ.1 (prim_val_tag primitive) = Some prim_ty ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 prim_ty constant ->
  PElimAst.PElimEnvironment.primitive_invariants (prim_val_tag primitive) constant ->
  PElimCumulativitySpec.primitive_typing_hyps
    (fun Σ' Δ t T => PElimTyping.typing scheme Σ' Δ t T ×
      translated_typing translate_eliminator ΣP Δ t T) Σ Γ primitive ->
  PElimCumulativitySpec.primitive_typing_hyps
    (fun Σ' Δ t T => PElimTyping.typing scheme Σ' Δ t T ×
      translated_typing translate_eliminator ΣP Δ t T) Σ Γ primitive' ->
  PElimCumulativitySpec.conv_prims
    (fun Δ t v T => PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Δ t v T ×
      translated_comparison translate_eliminator ΣP Δ t v T)
    (compare_universe (PElimEnvironmentTyping.PElimLookup.global_ext_constraints Σ) Conv)
    Γ primitive primitive' ->
  translated_comparison translate_eliminator ΣP Γ (PElimAst.tPrim primitive) (PElimAst.tPrim primitive')
    (PElimCumulativitySpec.prim_type primitive prim_ty).
Proof.
  intros agreement context_translation context_formedP registered declared invariants
    payload payload' comparison.
  destruct (translation_primitive_declaration translate_eliminator _ _ _ _ _ agreement declared invariants)
    as [constantP [declaredP invariantsP]].
  destruct (translation_primitive_payload scheme
    translate_eliminator _ _ _ _ _ prim_ty agreement context_translation payload)
    as [primitiveP [same_tag [term_translation [type_translation payloadP]]]].
  destruct (translation_primitive_payload scheme
    translate_eliminator _ _ _ _ _ prim_ty agreement context_translation payload')
    as [primitiveP' [same_tag' [term_translation' [type_translation' payloadP']]]].
  assert (universe_transfer : forall u u',
    compare_universe (PElimEnvironmentTyping.PElimLookup.global_ext_constraints Σ) Conv u u' ->
    compare_universe (PCUICAst.PCUICLookup.global_ext_constraints ΣP) Conv u u').
  { rewrite <- (translation_universe_constraints translate_eliminator _ _ agreement). trivial. }
  assert (comparison_transfer : forall value value' ty,
    (PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Γ value value' ty ×
      translated_comparison translate_eliminator ΣP Γ value value' ty) ->
    ∑ valueP valueP' tyP,
      (translate_term translate_eliminator ΣP value = Some valueP) ×
      (translate_term translate_eliminator ΣP value' = Some valueP') ×
      (translate_term translate_eliminator ΣP ty = Some tyP) ×
      PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP valueP valueP' tyP).
  { intros value value' ty [_ translated].
    eapply translated_comparison_at_context; eassumption. }
  destruct (translate_cumul_prims translate_eliminator ΣP
    (fun Δ t v T => PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Δ t v T ×
      translated_comparison translate_eliminator ΣP Δ t v T)
    (fun Δ => PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP Δ) Γ ΓP _ _
    universe_transfer comparison_transfer _ _ comparison)
    as [otherP [otherP' [translated [translated' comparisonP]]]].
  rewrite term_translation in translated. injection translated as <-.
  rewrite term_translation' in translated'. injection translated' as <-.
  exists ΓP, (PCUICAst.tPrim primitiveP), (PCUICAst.tPrim primitiveP'),
    (PCUICCumulativitySpec.prim_type primitiveP prim_ty).
  repeat split; try assumption.
  eapply PCUICCumulativitySpec.conv_Prim.
  - exact context_formedP.
  - rewrite same_tag. eapply translation_primitive_constant; eassumption.
  - exact declaredP.
  - now rewrite same_tag.
  - exact payloadP.
  - exact payloadP'.
  - exact comparisonP.
Qed.
End PrimitiveComparisonTranslation.

Section QuotientComparisonTranslation.
Context {cf : checker_flags} {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).

(** The relevant quotient payload and both computational endpoints transport
    independently; the syntactic spine equations choose the same target rule. *)
Lemma translation_quot_lift_comparison Σ ΣP Γ lift u constant mk u' constructor
    n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 lift constant ->
  constant.(PElimAst.PElimEnvironment.cst_quot) = Some QuotLift ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 mk constructor ->
  constructor.(PElimAst.PElimEnvironment.cst_quot) = Some QuotMk ->
  n6.(PElimAst.aa_arg) = PElimAst.mkApps (PElimAst.tConst mk u') [m1; m2; m3] ->
  fa.(PElimAst.aa_arg) = m3.(PElimAst.aa_arg) ->
  Sort.is_propositional m3.(PElimAst.aa_scod) = false ->
  translated_typing translate_eliminator ΣP Γ n6.(PElimAst.aa_arg) Tq ->
  PElimCumulativitySpec.is_relevant
    (fun Σ' Δ t A => PElimTyping.typing scheme Σ' Δ t A ×
      translated_typing translate_eliminator ΣP Δ t A) Σ Γ Tq ->
  translated_typing translate_eliminator ΣP Γ
    (PElimAst.mkApps (PElimAst.tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args)) T ->
  translated_typing translate_eliminator ΣP Γ
    (PElimAst.mkApps n4.(PElimAst.aa_arg) (fa :: args)) T ->
  translated_comparison translate_eliminator ΣP Γ (PElimAst.mkApps (PElimAst.tConst lift u) (n1 :: n2 :: n3 :: n4 :: n5 :: n6 :: args))
    (PElimAst.mkApps n4.(PElimAst.aa_arg) (fa :: args)) T.
Proof.
  intros agreement declared tag declared_mk tag_mk redex_payload reduct_argument
    argument_relevant payload_typed [sq [[source_sort translated_sort] relevant_sort]]
    [ΓP [leftP [TP [context_translation [left_translation [type_translation left_typed]]]]]]
    right_typing.
  destruct (translated_typing_at_context _ _ _ _ _ _ context_translation right_typing)
    as [rightP [TP' [right_translation [type_translation' right_typed]]]].
  rewrite type_translation in type_translation'. injection type_translation' as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ context_translation payload_typed)
    as [payloadP [TqP [payload_translation [payload_type_translation payload_typedP]]]].
  destruct (translated_sorting _ _ _ _ _ translated_sort)
    as [sortΓP [sortedTqP [sort_context_translation [sorted_type_translation sortingP]]]].
  rewrite context_translation in sort_context_translation. injection sort_context_translation as <-.
  rewrite payload_type_translation in sorted_type_translation. injection sorted_type_translation as <-.
  assert (relevantP : PCUICCumulativitySpec.is_relevant PCUICTyping.typing ΣP ΓP TqP).
  { exists sq. split; assumption. }
  destruct (translation_quotient_constant translate_eliminator _ _ _ _ _ agreement declared tag)
    as [constantP [declaredP tagP]].
  destruct (translation_quotient_constant translate_eliminator _ _ _ _ _ agreement declared_mk tag_mk)
    as [constructorP [declared_mkP tag_mkP]].
  destruct (translate_mkApps_success_inv _ _ _ _ _ left_translation)
    as [spineP [headP [spine_translation [head_translation left_shape]]]].
  cbn in head_translation. injection head_translation as <-.
  cbn [map map_option_out] in spine_translation.
  destruct (translate_app_annot translate_eliminator ΣP n1) as [n1P|] eqn:n1_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP n2) as [n2P|] eqn:n2_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP n3) as [n3P|] eqn:n3_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP n4) as [n4P|] eqn:n4_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP n5) as [n5P|] eqn:n5_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP n6) as [n6P|] eqn:n6_at; [|discriminate].
  destruct (map_option_out (map (translate_app_annot translate_eliminator ΣP) args))
    as [argsP|] eqn:args_at; [|discriminate].
  cbn in spine_translation. injection spine_translation as <-.
  destruct (translate_app_annot_fields _ _ _ _ n6_at)
    as [_ [_ [_ [_ [_ n6_argument_at]]]]].
  rewrite n6_argument_at in payload_translation. injection payload_translation as <-.
  rewrite redex_payload in n6_argument_at.
  destruct (translate_mkApps_success_inv _ _ _ _ _ n6_argument_at)
    as [constructor_spineP [constructor_headP [constructor_spine_at [constructor_head_at constructor_shape]]]].
  cbn in constructor_head_at. injection constructor_head_at as <-.
  cbn [map map_option_out] in constructor_spine_at.
  destruct (translate_app_annot translate_eliminator ΣP m1) as [m1P|] eqn:m1_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP m2) as [m2P|] eqn:m2_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP m3) as [m3P|] eqn:m3_at; [|discriminate].
  cbn in constructor_spine_at. injection constructor_spine_at as <-.
  destruct (translate_mkApps_success_inv _ _ _ _ _ right_translation)
    as [right_spineP [right_headP [right_spine_at [right_head_at right_shape]]]].
  cbn [map map_option_out] in right_spine_at.
  destruct (translate_app_annot translate_eliminator ΣP fa) as [faP|] eqn:fa_at; [|discriminate].
  rewrite args_at in right_spine_at. cbn in right_spine_at. injection right_spine_at as <-.
  destruct (translate_app_annot_fields _ _ _ _ n4_at)
    as [_ [_ [_ [_ [_ n4_argument_at]]]]].
  rewrite n4_argument_at in right_head_at. injection right_head_at as <-.
  destruct (translate_app_annot_fields _ _ _ _ fa_at)
    as [_ [_ [_ [_ [_ fa_argument_at]]]]].
  destruct (translate_app_annot_fields _ _ _ _ m3_at)
    as [_ [_ [m3_codomain_sort [_ [_ m3_argument_at]]]]].
  assert (reduct_argumentP : faP.(PCUICAst.aa_arg) = m3P.(PCUICAst.aa_arg)).
  { rewrite reduct_argument, m3_argument_at in fa_argument_at. now injection fa_argument_at. }
  exists ΓP, leftP, rightP, TP. repeat split; try assumption.
  rewrite left_shape, right_shape in *.
  eapply PCUICCumulativitySpec.conv_quot_lift
    with (decl := constantP) (decl' := constructorP) (m1 := m1P) (m2 := m2P) (m3 := m3P).
  all: try eassumption.
  - now rewrite m3_codomain_sort.
Qed.
(** The relevant quotient payload and both computational endpoints transport
    independently; the syntactic spine equations choose the same target rule. *)
Lemma translation_quot_ind_comparison Σ ΣP Γ ind u constant mk u' constructor
    n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T :
  translation_environment_agreement translate_eliminator Σ ΣP ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 ind constant ->
  constant.(PElimAst.PElimEnvironment.cst_quot) = Some QuotInd ->
  PElimEnvironmentTyping.PElimLookup.declared_constant Σ.1 mk constructor ->
  constructor.(PElimAst.PElimEnvironment.cst_quot) = Some QuotMk ->
  n5.(PElimAst.aa_arg) = PElimAst.mkApps (PElimAst.tConst mk u') [m1; m2; m3] ->
  fa.(PElimAst.aa_arg) = m3.(PElimAst.aa_arg) ->
  translated_typing translate_eliminator ΣP Γ n5.(PElimAst.aa_arg) Tq ->
  PElimCumulativitySpec.is_relevant
    (fun Σ' Δ t A => PElimTyping.typing scheme Σ' Δ t A ×
      translated_typing translate_eliminator ΣP Δ t A) Σ Γ Tq ->
  translated_typing translate_eliminator ΣP Γ
    (PElimAst.mkApps (PElimAst.tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args)) T ->
  translated_typing translate_eliminator ΣP Γ
    (PElimAst.mkApps n4.(PElimAst.aa_arg) (fa :: args)) T ->
  translated_comparison translate_eliminator ΣP Γ (PElimAst.mkApps (PElimAst.tConst ind u) (n1 :: n2 :: n3 :: n4 :: n5 :: args))
    (PElimAst.mkApps n4.(PElimAst.aa_arg) (fa :: args)) T.
Proof.
  intros agreement declared tag declared_mk tag_mk redex_payload reduct_argument
    payload_typed [sq [[source_sort translated_sort] relevant_sort]]
    [ΓP [leftP [TP [context_translation [left_translation [type_translation left_typed]]]]]]
    right_typing.
  destruct (translated_typing_at_context _ _ _ _ _ _ context_translation right_typing)
    as [rightP [TP' [right_translation [type_translation' right_typed]]]].
  rewrite type_translation in type_translation'. injection type_translation' as <-.
  destruct (translated_typing_at_context _ _ _ _ _ _ context_translation payload_typed)
    as [payloadP [TqP [payload_translation [payload_type_translation payload_typedP]]]].
  destruct (translated_sorting _ _ _ _ _ translated_sort)
    as [sortΓP [sortedTqP [sort_context_translation [sorted_type_translation sortingP]]]].
  rewrite context_translation in sort_context_translation. injection sort_context_translation as <-.
  rewrite payload_type_translation in sorted_type_translation. injection sorted_type_translation as <-.
  assert (relevantP : PCUICCumulativitySpec.is_relevant PCUICTyping.typing ΣP ΓP TqP).
  { exists sq. split; assumption. }
  destruct (translation_quotient_constant translate_eliminator _ _ _ _ _ agreement declared tag)
    as [constantP [declaredP tagP]].
  destruct (translation_quotient_constant translate_eliminator _ _ _ _ _ agreement declared_mk tag_mk)
    as [constructorP [declared_mkP tag_mkP]].
  destruct (translate_mkApps_success_inv _ _ _ _ _ left_translation)
    as [spineP [headP [spine_translation [head_translation left_shape]]]].
  cbn in head_translation. injection head_translation as <-.
  cbn [map map_option_out] in spine_translation.
  destruct (translate_app_annot translate_eliminator ΣP n1) as [n1P|] eqn:n1_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP n2) as [n2P|] eqn:n2_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP n3) as [n3P|] eqn:n3_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP n4) as [n4P|] eqn:n4_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP n5) as [n5P|] eqn:n5_at; [|discriminate].
  destruct (map_option_out (map (translate_app_annot translate_eliminator ΣP) args))
    as [argsP|] eqn:args_at; [|discriminate].
  cbn in spine_translation. injection spine_translation as <-.
  destruct (translate_app_annot_fields _ _ _ _ n5_at)
    as [_ [_ [_ [_ [_ n5_argument_at]]]]].
  rewrite n5_argument_at in payload_translation. injection payload_translation as <-.
  rewrite redex_payload in n5_argument_at.
  destruct (translate_mkApps_success_inv _ _ _ _ _ n5_argument_at)
    as [constructor_spineP [constructor_headP [constructor_spine_at [constructor_head_at constructor_shape]]]].
  cbn in constructor_head_at. injection constructor_head_at as <-.
  cbn [map map_option_out] in constructor_spine_at.
  destruct (translate_app_annot translate_eliminator ΣP m1) as [m1P|] eqn:m1_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP m2) as [m2P|] eqn:m2_at; [|discriminate].
  destruct (translate_app_annot translate_eliminator ΣP m3) as [m3P|] eqn:m3_at; [|discriminate].
  cbn in constructor_spine_at. injection constructor_spine_at as <-.
  destruct (translate_mkApps_success_inv _ _ _ _ _ right_translation)
    as [right_spineP [right_headP [right_spine_at [right_head_at right_shape]]]].
  cbn [map map_option_out] in right_spine_at.
  destruct (translate_app_annot translate_eliminator ΣP fa) as [faP|] eqn:fa_at; [|discriminate].
  rewrite args_at in right_spine_at. cbn in right_spine_at. injection right_spine_at as <-.
  destruct (translate_app_annot_fields _ _ _ _ n4_at)
    as [_ [_ [_ [_ [_ n4_argument_at]]]]].
  rewrite n4_argument_at in right_head_at. injection right_head_at as <-.
  destruct (translate_app_annot_fields _ _ _ _ fa_at)
    as [_ [_ [_ [_ [_ fa_argument_at]]]]].
  destruct (translate_app_annot_fields _ _ _ _ m3_at)
    as [_ [_ [m3_codomain_sort [_ [_ m3_argument_at]]]]].
  assert (reduct_argumentP : faP.(PCUICAst.aa_arg) = m3P.(PCUICAst.aa_arg)).
  { rewrite reduct_argument, m3_argument_at in fa_argument_at. now injection fa_argument_at. }
  exists ΓP, leftP, rightP, TP. repeat split; try assumption.
  rewrite left_shape, right_shape in *.
  eapply PCUICCumulativitySpec.conv_quot_ind
    with (decl := constantP) (decl' := constructorP) (m1 := m1P) (m2 := m2P) (m3 := m3P).
  all: try eassumption.
Qed.
End QuotientComparisonTranslation.

Section JointPreservation.
Context {cf : checker_flags}.
Context (pelim_positivity : PElimEnvironmentTyping.PElimGlobalMaps.PositivityCriterion).
Context {pcuic_positivity : PCUICAst.PositivityCriterion}
  {pcuic_guard : PCUICGuard.GuardChecker}.
#[local] Existing Instance pcuic_positivity.
#[local] Existing Instance pcuic_guard.
Context (scheme : PElimEliminators.induction_hypothesis_scheme).
Context (translate_eliminator : PCUICAst.PCUICEnvironment.global_env_ext -> inductive ->
  Instance.t -> sort -> option PCUICAst.term).
Context (intermediate : PElimToPCUICIntermediateSpecification pelim_positivity
  scheme translate_eliminator).

Local Lemma source_arity_lift_is_syntactic Σ Γ T s' f U :
  PElimTyping.typing scheme Σ Γ (PElimAst.tUpA T s' f) U ->
  ∑ s, PElimAst.arity_concl T = Some s.
Proof.
  intro typed. remember (PElimAst.tUpA T s' f) as node eqn:shape.
  induction typed; try discriminate; try solve [eauto].
  injection shape as <- _ _. cbn. eexists. eassumption.
Qed.

Local Lemma source_literal_impossible Σ Γ ind value T :
  (forall ind mib idecl,
    PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
    idecl.(PElimAst.PElimEnvironment.ind_ctors) = []) ->
  PElimTyping.typing scheme Σ Γ (PElimAst.tNat ind value) T -> False.
Proof.
  intros empty typed. remember (PElimAst.tNat ind value) as node eqn:shape.
  induction typed; try discriminate; try solve [eauto].
  match goal with
  | view : PElimTyping.literal_nat_rule_view ?key ?md,
    declared : PElimEnvironmentTyping.PElimLookup.declared_minductive _ ?key ?md |- _ =>
    destruct (literal_nat_has_constructor _ _ _ view declared) as [inductive_declared ctor];
    rewrite (empty _ _ _ inductive_declared) in ctor; discriminate
  end.
Qed.

Lemma translation_comparison_step_empty_inductives Σ ΣP bound :
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP ->
  (forall ind mib idecl,
    PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
    idecl.(PElimAst.PElimEnvironment.ind_ctors) = []) ->
  (forall Γ t A
      (derivation : PElimTyping.typing scheme Σ Γ t A),
    PElimTypingProperties.typing_size _ derivation < bound ->
    translated_typing translate_eliminator ΣP Γ t A) ->
  (forall Γ t u A
      (comparison : PElimCumulativitySpec.convSpec0 scheme
        (PElimTyping.typing scheme) Σ Γ t u A),
    PElimTypingProperties.cumulSpec0_size _
      (@PElimTypingProperties.typing_size cf scheme)
      comparison < bound ->
    translated_comparison translate_eliminator ΣP Γ t u A) ->
  forall Γ t u A
    (comparison : PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Γ t u A),
    PElimTypingProperties.cumulSpec0_size _
      (@PElimTypingProperties.typing_size cf scheme)
      comparison < S bound ->
    translated_comparison translate_eliminator ΣP Γ t u A.
Proof.
  intros source_wf target_wf agreement empty_components typedIH comparisonIH
    Γ t u A comparison size_bound.
  assert (closed_expansions : forall ind u s body,
    translate_eliminator ΣP ind u s = Some body -> PCUICAst.closedn 0 body = true).
  { intros. eapply eliminator_translation_closed; eassumption. }
  assert (localIH : forall Δ
      (local : PElimEnvTyping.All_local_env
        (PElimEnvTyping.lift_typing1
          (PElimTyping.typing scheme Σ)) Δ),
    PElimEnvTyping.All_local_env_size
      (@PElimTypingProperties.typing_size cf scheme Σ)
      _ local < bound ->
    ∑ ΔP, (translate_context translate_eliminator ΣP Δ = Some ΔP) ×
      PCUICAst.PCUICEnvTyping.All_local_env
        (PCUICAst.PCUICEnvTyping.lift_typing1 (PCUICTyping.typing ΣP)) ΔP).
  { intros Δ local smaller. eapply translation_local_context.
    eapply PElimTypingProperties.wf_local_conj_bounded with
      (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
      (proof := local) (bound := bound); assumption. }
  destruct comparison as
    [t u v A local left right
    |t u A compared
    |t A typed
    |t u A B s compared sorted compared_types
    |ind u u' args args' mib idecl local declared instance_valid instance_valid' instances arguments
    |ind ctor u u' args args' mib idecl cdecl local declared instance_valid instance_valid' instances arguments
    |s s' local sort_valid sort_valid' sorts
    |kn constant u u' local declared instance_valid instance_valid' instances
    |na na' t t' u u' A A' B B' sA sA' sB sB' names sortsA sort_validA sortsB sort_validB binder domains codomains functions arguments
    |na na' A A' B B' sA sA' sB sB' t t' names sortsA sort_validA sortsB sort_validB binder domains codomains bodies
    |na na' A A' B B' sA sA' sB sB' names sortsA sort_validA sortsB sort_validB binder domains codomains
    |na na' t t' A A' B B' s s' sB b b' names sorts sort_valid binder values domains codomains bodies
    |projection value value' u u' mib idecl cdecl pdecl args args' s s' declared sorts sort_valid instances instance_valid instance_valid' nargs sorted arguments values result_sort
    |primitive primitive' prim_ty constant local registered declared invariants payload payload' compared_payload
    |na A t arg B sA sB na' A' B' sA' sB' binder sorted typed argument_typed typed_lambda
    |na A t arg B sA sB binder typed sorted
    |i body decl local lookup has_body
    |kn constant body declared u typed has_body
    |projection u params s mib idecl cdecl pdecl args u' arg T typed typed_arg lookup declared arguments result_type
    |lift u constant mk u' constant' n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T declared lift_tag declared' mk_tag spine_same argument_same nonpropositional quotient_typed relevant typed typed_result
    |ind u constant mk u' constant' n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T declared ind_tag declared' mk_tag spine_same argument_same quotient_typed relevant typed typed_result
    |t u A typed typed' irrelevant
    |na t u A B sA sB binder sorted typed typed' compared
    |t u ind mib idecl cdecl instance args declared eta typed typed' compared
    |ind u u' s s' T typed typed' instances sorts
    |ind u s prefix argument ctor ctor_u ctor_args mib idecl cdecl rhs T declared argument_shape computation typed typed_rhs
    |t u A s s' compared sorted valid allowed
    |t u A s s' compared sorted valid allowed
    |A A' s s' t t' valid_s valid_s' valid_t valid_t' sorts sorts' allowed allowed' compared
    |A s s' sorted valid sorts
    |A s s' s'' sorted valid valid' allowed allowed'
    |na A B sA sB s' binder sorted valid allowed
    |na A B s1 s1' s2 binder sorted raised_sorted valid product_valid allowed
    |T T' s' t' f f' sU typed typed' arities sorts compared
    |na sA sB A B na' sA' sB' A' B' s s' f a binder codomain argument conclusion lifted contracted
    |ind u u' args args' mib idecl v s' local declared variance movable instance_valid instance_valid' instances
      instantiation instantiation' arg_shapes valid allowed sorts
    |ind ctor u u' params params' fields fields' mib idecl cdecl v T local declared variance
      instance_valid instance_valid' instances nparams nparams' typed typed' args_cmp
    |ind value T typed typed_view
    |ind u s s' mib idecl names return_type params indices scrutinee T
      declared single empty closed params_count indices_count names_count
      valid allowed raised original].
  all: cbn [PElimTypingProperties.cumulSpec0_size] in size_bound.
  all: repeat match goal with
    | comparison : PElimCumulativitySpec.convSpec0 _ _ _ _ _ _ _ |- _ =>
      progress fold (PElimTypingProperties.cumulSpec0_size scheme
        (@PElimTypingProperties.typing_size cf scheme)
        comparison) in size_bound
    end.
  - destruct (localIH _ local ltac:(lia)) as [ΓP [context_translation context_formed]].
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
      (comparisonIH _ _ _ _ left ltac:(lia)))
      as [tP [uP [AP [left_translation [middle_translation [type_translation leftP]]]]]].
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
      (comparisonIH _ _ _ _ right ltac:(lia)))
      as [uP' [vP [AP' [middle_translation' [right_translation [type_translation' rightP]]]]]].
    rewrite middle_translation in middle_translation'. inversion middle_translation'; subst uP'.
    rewrite type_translation in type_translation'. inversion type_translation'; subst AP'. clear type_translation'.
    exists ΓP, tP, vP, AP. repeat split; try assumption.
    eapply PCUICCumulativitySpec.conv_Trans; [|exact leftP|exact rightP].
    exact (@PCUICClosedTyp.wf_local_closed_context pcuic_positivity cf pcuic_guard
      ΣP ΓP target_wf.1 context_formed).
  - apply translation_comparison_sym.
    apply comparisonIH with (comparison := compared). lia.
  - apply translation_comparison_refl.
    apply typedIH with (derivation := typed). lia.
  - eapply translation_comparison_cumul.
    + apply comparisonIH with (comparison := compared). lia.
    + apply typedIH with (derivation := sorted). lia.
    + apply comparisonIH with (comparison := compared_types). lia.
  - (* The declared telescope and its two argument lists are transported together. *)
    destruct (localIH _ local ltac:(lia)) as [ΓP [context_translation context_formed]].
    assert (arguments_conj : PElimCumulativitySpec.conv_ctx_inst
      (fun Δ t u A =>
        PElimCumulativitySpec.convSpec0 scheme
          (PElimTyping.typing scheme) Σ Δ t u A ×
        translated_comparison translate_eliminator ΣP Δ t u A)
      Γ args args' (List.rev (PElimEnvironmentTyping.ind_telescope mib idecl u))).
    { change (S (Nat.max
        (PElimTypingProperties.cumul_ctx_inst_size
          (fun Δ t u A proof => PElimTypingProperties.cumulSpec0_size scheme
            (@PElimTypingProperties.typing_size cf scheme) proof)
          arguments)
        (Nat.max (PElimEnvTyping.All_local_env_size
          (@PElimTypingProperties.typing_size cf scheme Σ) _ local) 0))
        < S bound) in size_bound.
      eapply PElimTypingProperties.cumul_ctx_inst_conj_bounded with
        (P := fun Δ t u A => translated_comparison translate_eliminator ΣP Δ t u A)
        (proof := arguments) (bound := bound).
      - intros. eapply comparisonIH; eassumption.
      - change (PElimTypingProperties.cumul_ctx_inst_size
          (fun Δ t u A proof => PElimTypingProperties.cumulSpec0_size scheme
            (@PElimTypingProperties.typing_size cf scheme) proof)
          arguments < bound). lia. }
    eapply translation_inductive_comparison; eassumption.
  - clear size_bound. destruct declared as [inductive_declared constructor_lookup].
    rewrite (empty_components _ _ _ inductive_declared) in constructor_lookup.
    destruct ctor; discriminate.
  - destruct (localIH _ local ltac:(lia)) as [ΓP [context_translation context_formed]].
    exists ΓP, (PCUICAst.tSort s), (PCUICAst.tSort s'), (PCUICAst.tSort (Sort.super s')).
    repeat split; try reflexivity; try assumption.
    eapply PCUICCumulativitySpec.conv_Sort.
    + exact context_formed.
    + eapply translation_wf_sort; eassumption.
    + eapply translation_wf_sort; eassumption.
    + rewrite <- (translation_universe_constraints _ _ _ agreement). exact sorts.
  - destruct (localIH _ local ltac:(lia)) as [ΓP [context_translation context_formed]].
    destruct (translation_declared_constant _ _ _ _ _ agreement declared)
      as [constantP [declaredP [universes type_translation]]].
    exists ΓP, (PCUICAst.tConst kn u), (PCUICAst.tConst kn u'),
      (PCUICAst.subst_instance_constr u constantP.(PCUICAst.PCUICEnvironment.cst_type)).
    split; [exact context_translation|]. split; [reflexivity|]. split; [reflexivity|]. split.
    + rewrite (translate_term_universes_all _ _ u).
      * now rewrite type_translation.
      * intros. apply (eliminator_translation_universes _ _ _ intermediate).
    + eapply PCUICCumulativitySpec.conv_Const; try exact context_formed; try exact declaredP.
      * rewrite universes. eapply translation_consistent_instance; eassumption.
      * rewrite universes. eapply translation_consistent_instance; eassumption.
      * rewrite <- (translation_universe_constraints _ _ _ agreement). exact instances.
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ (j_vass_s na A sA)).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound).
      - exact (typedIH Γ).
      - change (PElimEnvTyping.lift_typing_size
          (@PElimTypingProperties.typing_size cf scheme Σ Γ)
          _ binder < bound). lia. }
    destruct (translation_comparison_assumption scheme
      translate_eliminator Σ ΣP Γ na A sA binder_conj)
      as [ΓP [AP [context_translation [domain_translation binderP]]]].
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
      (comparisonIH _ _ _ _ domains ltac:(lia)))
      as [AP0 [AP' [sortP [domain_translation0 [domain_translation'
        [sort_translation compared_domains]]]]]].
    rewrite domain_translation in domain_translation0. inversion domain_translation0; subst AP0. clear domain_translation0.
    cbn in sort_translation. inversion sort_translation; subst sortP. clear sort_translation.
    assert (extended_context : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vass na sA A :: Γ) =
      Some (PCUICAst.PCUICEnvironment.vass na sA AP :: ΓP)).
    { apply translate_context_vass; assumption. }
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ extended_context
      (comparisonIH _ _ _ _ codomains ltac:(lia)))
      as [BP [BP' [sortP [codomain_translation [codomain_translation'
        [sort_translation compared_codomains]]]]]].
    cbn in sort_translation. inversion sort_translation; subst sortP. clear sort_translation.
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
      (comparisonIH _ _ _ _ functions ltac:(lia)))
      as [tP [tP' [productP [function_translation [function_translation'
        [product_translation compared_functions]]]]]].
    cbn in product_translation. rewrite domain_translation, codomain_translation in product_translation.
    inversion product_translation; subst productP. clear product_translation.
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
      (comparisonIH _ _ _ _ arguments ltac:(lia)))
      as [argP [argP' [AP0 [argument_translation [argument_translation'
        [domain_translation0 compared_arguments]]]]]].
    rewrite domain_translation in domain_translation0. inversion domain_translation0; subst AP0. clear domain_translation0.
    exists ΓP, (PCUICAst.tApp na sA sB AP BP tP argP),
      (PCUICAst.tApp na' sA' sB' AP' BP' tP' argP'), (PCUICAst.subst [argP] 0 BP).
    split; [exact context_translation|]. split.
    + cbn. now rewrite domain_translation, codomain_translation, function_translation, argument_translation.
    + split.
      * cbn. now rewrite domain_translation', codomain_translation', function_translation', argument_translation'.
      * split.
        -- eapply translation_subst0; eassumption.
        -- eapply PCUICCumulativitySpec.conv_App; try eassumption.
           ++ rewrite <- (translation_universe_constraints _ _ _ agreement). exact sortsA.
           ++ eapply translation_wf_sort; eassumption.
           ++ rewrite <- (translation_universe_constraints _ _ _ agreement). exact sortsB.
           ++ eapply translation_wf_sort; eassumption.
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ (j_vass_s na A sA)).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound); [exact (typedIH Γ)|].
      change (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder < bound). lia. }
    destruct (translation_comparison_assumption scheme
      translate_eliminator Σ ΣP Γ na A sA binder_conj)
      as [ΓP [AP [context_translation [domain_translation binderP]]]].
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
      (comparisonIH _ _ _ _ domains ltac:(lia)))
      as [AP0 [AP' [sortP [domain_translation0 [domain_translation'
        [sort_translation compared_domains]]]]]].
    rewrite domain_translation in domain_translation0. inversion domain_translation0; subst AP0. clear domain_translation0.
    cbn in sort_translation. inversion sort_translation; subst sortP. clear sort_translation.
    assert (extended_context : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vass na sA A :: Γ) =
      Some (PCUICAst.PCUICEnvironment.vass na sA AP :: ΓP)).
    { apply translate_context_vass; assumption. }
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ extended_context
      (comparisonIH _ _ _ _ codomains ltac:(lia)))
      as [BP [BP' [sortP [codomain_translation [codomain_translation'
        [sort_translation compared_codomains]]]]]].
    cbn in sort_translation. inversion sort_translation; subst sortP. clear sort_translation.
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ extended_context
      (comparisonIH _ _ _ _ bodies ltac:(lia)))
      as [tP [tP' [BP0 [body_translation [body_translation'
        [codomain_translation0 compared_bodies]]]]]].
    rewrite codomain_translation in codomain_translation0. inversion codomain_translation0; subst BP0. clear codomain_translation0.
    exists ΓP, (PCUICAst.tLambda na sA sB AP BP tP),
      (PCUICAst.tLambda na' sA' sB' AP' BP' tP'), (PCUICAst.tProd na sA sB AP BP).
    split; [exact context_translation|]. split.
    + cbn. now rewrite domain_translation, codomain_translation, body_translation.
    + split.
      * cbn. now rewrite domain_translation', codomain_translation', body_translation'.
      * split; [cbn; now rewrite domain_translation, codomain_translation|].
        eapply PCUICCumulativitySpec.conv_Lambda; try eassumption.
        -- rewrite <- (translation_universe_constraints _ _ _ agreement). exact sortsA.
        -- eapply translation_wf_sort; eassumption.
        -- rewrite <- (translation_universe_constraints _ _ _ agreement). exact sortsB.
        -- eapply translation_wf_sort; eassumption.
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ (j_vass_s na A sA)).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound); [exact (typedIH Γ)|].
      change (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder < bound). lia. }
    destruct (translation_comparison_assumption scheme
      translate_eliminator Σ ΣP Γ na A sA binder_conj)
      as [ΓP [AP [context_translation [domain_translation binderP]]]].
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
      (comparisonIH _ _ _ _ domains ltac:(lia)))
      as [AP0 [AP' [sortP [domain_translation0 [domain_translation'
        [sort_translation compared_domains]]]]]].
    rewrite domain_translation in domain_translation0. inversion domain_translation0; subst AP0. clear domain_translation0.
    cbn in sort_translation. inversion sort_translation; subst sortP. clear sort_translation.
    assert (extended_context : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vass na sA A :: Γ) =
      Some (PCUICAst.PCUICEnvironment.vass na sA AP :: ΓP)).
    { apply translate_context_vass; assumption. }
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ extended_context
      (comparisonIH _ _ _ _ codomains ltac:(lia)))
      as [BP [BP' [sortP [codomain_translation [codomain_translation'
        [sort_translation compared_codomains]]]]]].
    cbn in sort_translation. inversion sort_translation; subst sortP. clear sort_translation.
    exists ΓP, (PCUICAst.tProd na sA sB AP BP),
      (PCUICAst.tProd na' sA' sB' AP' BP'), (PCUICAst.tSort (Sort.sort_of_product sA sB)).
    split; [exact context_translation|]. split.
    + cbn. now rewrite domain_translation, codomain_translation.
    + split.
      * cbn. now rewrite domain_translation', codomain_translation'.
      * split; [reflexivity|].
        eapply PCUICCumulativitySpec.conv_Prod; try eassumption.
        -- rewrite <- (translation_universe_constraints _ _ _ agreement). exact sortsA.
        -- eapply translation_wf_sort; eassumption.
        -- rewrite <- (translation_universe_constraints _ _ _ agreement). exact sortsB.
        -- eapply translation_wf_sort; eassumption.
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ
        (Judge (Some t) A (Some s) (Some na.(binder_relevance)))).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound); [exact (typedIH Γ)|].
      change (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder < bound). lia. }
    destruct (translation_comparison_definition scheme
      translate_eliminator Σ ΣP Γ na t A s binder_conj)
      as [ΓP [tP [AP [context_translation [value_translation [domain_translation binderP]]]]]].
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
      (comparisonIH _ _ _ _ values ltac:(lia)))
      as [tP0 [tP' [AP0 [value_translation0 [value_translation'
        [domain_translation0 compared_values]]]]]].
    rewrite value_translation in value_translation0. inversion value_translation0; subst tP0. clear value_translation0.
    rewrite domain_translation in domain_translation0. inversion domain_translation0; subst AP0. clear domain_translation0.
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ context_translation
      (comparisonIH _ _ _ _ domains ltac:(lia)))
      as [AP0 [AP' [sortP [domain_translation0 [domain_translation'
        [sort_translation compared_domains]]]]]].
    rewrite domain_translation in domain_translation0. inversion domain_translation0; subst AP0. clear domain_translation0.
    cbn in sort_translation. inversion sort_translation; subst sortP. clear sort_translation.
    assert (extended_context : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vdef na s t A :: Γ) =
      Some (PCUICAst.PCUICEnvironment.vdef na s tP AP :: ΓP)).
    { apply translate_context_vdef; assumption. }
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ extended_context
      (comparisonIH _ _ _ _ codomains ltac:(lia)))
      as [BP [BP' [sortP [codomain_translation [codomain_translation'
        [sort_translation compared_codomains]]]]]].
    cbn in sort_translation. inversion sort_translation; subst sortP. clear sort_translation.
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ extended_context
      (comparisonIH _ _ _ _ bodies ltac:(lia)))
      as [bP [bP' [BP0 [body_translation [body_translation'
        [codomain_translation0 compared_bodies]]]]]].
    rewrite codomain_translation in codomain_translation0. inversion codomain_translation0; subst BP0. clear codomain_translation0.
    exists ΓP, (PCUICAst.tLetIn na s tP AP bP BP),
      (PCUICAst.tLetIn na' s' tP' AP' bP' BP'), (PCUICAst.subst [tP] 0 BP).
    split; [exact context_translation|]. split.
    + cbn. now rewrite value_translation, domain_translation, body_translation, codomain_translation.
    + split.
      * cbn. now rewrite value_translation', domain_translation', body_translation', codomain_translation'.
      * split; [eapply translation_subst0; eassumption|].
        eapply PCUICCumulativitySpec.conv_LetIn; try eassumption.
        -- rewrite <- (translation_universe_constraints _ _ _ agreement). exact sorts.
        -- eapply translation_wf_sort; eassumption.
  - clear size_bound. destruct declared as [[inductive_declared constructor_lookup] rest].
    rewrite (empty_components _ _ _ inductive_declared) in constructor_lookup. discriminate.
  - destruct (localIH _ local ltac:(lia)) as [ΓP [context_translation context_formed]].
    assert (payload_conj : PElimCumulativitySpec.primitive_typing_hyps
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ primitive).
    { fold (PElimTypingProperties.primitive_typing_hyps_size scheme
        (@PElimTypingProperties.typing_size cf scheme) _ _ _ payload) in size_bound.
      eapply PElimTypingProperties.primitive_typing_hyps_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := payload) (bound := bound); [exact (typedIH Γ)|].
      change (PElimTypingProperties.primitive_typing_hyps_size scheme
        (@PElimTypingProperties.typing_size cf scheme) _ _ _ payload < bound). lia. }
    assert (payload_conj' : PElimCumulativitySpec.primitive_typing_hyps
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ primitive').
    { fold (PElimTypingProperties.primitive_typing_hyps_size scheme
        (@PElimTypingProperties.typing_size cf scheme) _ _ _ payload') in size_bound.
      eapply PElimTypingProperties.primitive_typing_hyps_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := payload') (bound := bound); [exact (typedIH Γ)|].
      change (PElimTypingProperties.primitive_typing_hyps_size scheme
        (@PElimTypingProperties.typing_size cf scheme) _ _ _ payload' < bound). lia. }
    assert (comparison_conj : PElimCumulativitySpec.conv_prims
      (fun Δ t u A =>
        PElimCumulativitySpec.convSpec0 scheme
          (PElimTyping.typing scheme) Σ Δ t u A ×
        translated_comparison translate_eliminator ΣP Δ t u A)
      (compare_universe Σ Conv) Γ primitive primitive').
    { change (S (Nat.max
        (PElimTypingProperties.cumul_prims_size
          (fun Δ t u A proof => PElimTypingProperties.cumulSpec0_size scheme
            (@PElimTypingProperties.typing_size cf scheme) proof)
          compared_payload)
        (Nat.max
          (PElimTypingProperties.primitive_typing_hyps_size scheme
            (@PElimTypingProperties.typing_size cf scheme) _ _ _ payload)
          (Nat.max
            (PElimTypingProperties.primitive_typing_hyps_size scheme
              (@PElimTypingProperties.typing_size cf scheme) _ _ _ payload')
            (Nat.max (PElimEnvTyping.All_local_env_size
              (@PElimTypingProperties.typing_size cf scheme Σ) _ local) 0))))
        < S bound) in size_bound.
      eapply PElimTypingProperties.cumul_prims_conj_bounded with
        (P := fun Δ t u A => translated_comparison translate_eliminator ΣP Δ t u A)
        (proof := compared_payload) (bound := bound).
      - intros. eapply comparisonIH; eassumption.
      - change (PElimTypingProperties.cumul_prims_size
          (fun Δ t u A proof => PElimTypingProperties.cumulSpec0_size scheme
            (@PElimTypingProperties.typing_size cf scheme) proof)
          compared_payload < bound). lia. }
    eapply translation_primitive_comparison; eassumption.
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ (j_vass_s na A sA)).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound); [exact (typedIH Γ)|].
      change (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder < bound). lia. }
    destruct (translation_comparison_assumption scheme
      translate_eliminator Σ ΣP Γ na A sA binder_conj)
      as [ΓP [AP [context_translation [domain_translation binderP]]]].
    assert (extended_context : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vass na sA A :: Γ) =
      Some (PCUICAst.PCUICEnvironment.vass na sA AP :: ΓP)).
    { apply translate_context_vass; assumption. }
    destruct (translated_sorting_at_context _ _ _ _ _ _ extended_context
      (typedIH _ _ _ sorted ltac:(lia))) as [BP [codomain_translation sortedP]].
    destruct (translated_typing_at_context _ _ _ _ _ _ extended_context
      (typedIH _ _ _ typed ltac:(lia))) as [tP [BP0 [body_translation [codomain_translation0 typedP]]]].
    rewrite codomain_translation in codomain_translation0. inversion codomain_translation0; subst BP0. clear codomain_translation0.
    destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
      (typedIH _ _ _ argument_typed ltac:(lia))) as [argP [AP0 [argument_translation [domain_translation0 argumentP]]]].
    rewrite domain_translation in domain_translation0. inversion domain_translation0; subst AP0. clear domain_translation0.
    destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
      (typedIH _ _ _ typed_lambda ltac:(lia)))
      as [lambdaP [productP [lambda_translation [product_translation lambda_typedP]]]].
    cbn [translate_term bind option_monad] in lambda_translation, product_translation.
    rewrite domain_translation, codomain_translation in product_translation.
    injection product_translation as <-.
    destruct (translate_term translate_eliminator ΣP A') as [AP'|] eqn:lambda_domain;
      [|discriminate].
    destruct (translate_term translate_eliminator ΣP B') as [BP'|] eqn:lambda_codomain;
      [|discriminate].
    rewrite body_translation in lambda_translation. injection lambda_translation as <-.
    exists ΓP, (PCUICAst.tApp na sA sB AP BP (PCUICAst.tLambda na' sA' sB' AP' BP' tP) argP),
      (PCUICAst.subst [argP] 0 tP), (PCUICAst.subst [argP] 0 BP).
    split; [exact context_translation|]. split.
    + cbn. now rewrite domain_translation, codomain_translation, lambda_domain,
        lambda_codomain, body_translation, argument_translation.
    + split; [eapply translation_subst0; eassumption|].
      split; [eapply translation_subst0; eassumption|].
      eapply PCUICCumulativitySpec.conv_beta; eassumption.
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ
        (Judge (Some arg) A (Some sA) (Some na.(binder_relevance)))).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound); [exact (typedIH Γ)|].
      change (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder < bound). lia. }
    destruct (translation_comparison_definition scheme
      translate_eliminator Σ ΣP Γ na arg A sA binder_conj)
      as [ΓP [argP [AP [context_translation [argument_translation [domain_translation binderP]]]]]].
    assert (extended_context : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vdef na sA arg A :: Γ) =
      Some (PCUICAst.PCUICEnvironment.vdef na sA argP AP :: ΓP)).
    { apply translate_context_vdef; assumption. }
    destruct (translated_sorting_at_context _ _ _ _ _ _ extended_context
      (typedIH _ _ _ sorted ltac:(lia))) as [BP [codomain_translation sortedP]].
    destruct (translated_typing_at_context _ _ _ _ _ _ extended_context
      (typedIH _ _ _ typed ltac:(lia))) as [tP [BP0 [body_translation [codomain_translation0 typedP]]]].
    rewrite codomain_translation in codomain_translation0. inversion codomain_translation0; subst BP0. clear codomain_translation0.
    exists ΓP, (PCUICAst.tLetIn na sA argP AP tP BP),
      (PCUICAst.subst [argP] 0 tP), (PCUICAst.subst [argP] 0 BP).
    split; [exact context_translation|]. split.
    + cbn. now rewrite domain_translation, codomain_translation, body_translation, argument_translation.
    + split; [eapply translation_subst0; eassumption|].
      split; [eapply translation_subst0; eassumption|].
      eapply PCUICCumulativitySpec.conv_zeta; eassumption.
  - destruct (localIH _ local ltac:(lia)) as [ΓP [context_translation context_formed]].
    destruct (translation_rel_conversion translate_eliminator ΣP Γ ΓP i decl body closed_expansions context_translation context_formed lookup has_body)
      as [bodyP [typeP [body_translation [type_translation comparedP]]]].
    exists ΓP, (PCUICAst.tRel i), bodyP, typeP. repeat split; try reflexivity; assumption.
  - destruct (typedIH _ _ _ typed ltac:(lia))
      as [ΓP [constantP [AP [context_translation [constant_translation [type_translation typedP]]]]]].
    cbn in constant_translation. inversion constant_translation; subst constantP.
    destruct (translation_delta_conversion translate_eliminator Σ ΣP ΓP kn constant body u AP agreement (eliminator_translation_universes _ _ _ intermediate ΣP)
      declared has_body type_translation typedP) as [bodyP [body_translation comparedP]].
    exists ΓP, (PCUICAst.tConst kn u), bodyP, AP. repeat split; try reflexivity; assumption.
  - clear size_bound. destruct declared as [[inductive_declared constructor_lookup] rest].
    rewrite (empty_components _ _ _ inductive_declared) in constructor_lookup. discriminate.
  - (* Quotient-lift transport uses the annotated-spine helper. *)
    destruct relevant as [q [payload_sorted relevance]]. cbn in size_bound.
    repeat match goal with
      | derivation : PElimTyping.typing _ _ _ _ _ |- _ =>
        progress fold (PElimTypingProperties.typing_size scheme derivation) in size_bound
      end.
    assert (relevance_conj : PElimCumulativitySpec.is_relevant
      (fun Σ Δ t A =>
        PElimTyping.typing scheme Σ Δ t A ×
        translated_typing translate_eliminator ΣP Δ t A) Σ Γ Tq).
    { exists q. split; [split; [exact payload_sorted|apply typedIH with (derivation := payload_sorted); lia]|exact relevance]. }
    eapply translation_quot_lift_comparison; try eassumption.
    + apply typedIH with (derivation := quotient_typed); lia.
    + apply typedIH with (derivation := typed).
      lazymatch type of size_bound with
      | S (Nat.max _ (Nat.max _ (Nat.max ?rank _))) < S bound =>
        change (rank < bound); lia
      end.
    + apply typedIH with (derivation := typed_result).
      lazymatch type of size_bound with
      | S (Nat.max _ (Nat.max _ (Nat.max _ (Nat.max ?rank _)))) < S bound =>
        change (rank < bound); lia
      end.
  - (* Quotient induction uses the same spine translation. *)
    destruct relevant as [q [payload_sorted relevance]]. cbn in size_bound.
    repeat match goal with
      | derivation : PElimTyping.typing _ _ _ _ _ |- _ =>
        progress fold (PElimTypingProperties.typing_size scheme derivation) in size_bound
      end.
    assert (relevance_conj : PElimCumulativitySpec.is_relevant
      (fun Σ Δ t A =>
        PElimTyping.typing scheme Σ Δ t A ×
        translated_typing translate_eliminator ΣP Δ t A) Σ Γ Tq).
    { exists q. split; [split; [exact payload_sorted|apply typedIH with (derivation := payload_sorted); lia]|exact relevance]. }
    eapply translation_quot_ind_comparison; try eassumption.
    + apply typedIH with (derivation := quotient_typed); lia.
    + apply typedIH with (derivation := typed).
      lazymatch type of size_bound with
      | S (Nat.max _ (Nat.max _ (Nat.max ?rank _))) < S bound =>
        change (rank < bound); lia
      end.
    + apply typedIH with (derivation := typed_result).
      lazymatch type of size_bound with
      | S (Nat.max _ (Nat.max _ (Nat.max _ (Nat.max ?rank _)))) < S bound =>
        change (rank < bound); lia
      end.
  - destruct irrelevant as [s [sorted relevance]]. cbn in size_bound.
    repeat match goal with
      | derivation : PElimTyping.typing _ _ _ _ _ |- _ =>
        progress fold (PElimTypingProperties.typing_size scheme derivation) in size_bound
      end.
destruct (typedIH _ _ _ typed ltac:(lia))
      as [ΓP [tP [AP [context_translation [left_translation [type_translation typedP]]]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
      (typedIH _ _ _ typed' ltac:(lia)))
      as [uP [AP' [right_translation [type_translation' typedP']]]].
    rewrite type_translation in type_translation'. inversion type_translation'; subst AP'. clear type_translation'.
    destruct (translated_sorting_at_context _ _ _ _ _ _ context_translation
      (typedIH _ _ _ sorted ltac:(lia))) as [AP' [type_translation' sortedP]].
    rewrite type_translation in type_translation'. inversion type_translation'; subst AP'. clear type_translation'.
    exists ΓP, tP, uP, AP. repeat split; try assumption.
    eapply PCUICCumulativitySpec.conv_PI; [exact typedP|exact typedP'|].
    exists s. split; assumption.
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ (j_vass_s na A sA)).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound); [exact (typedIH Γ)|].
      change (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ)
        _ binder < bound). lia. }
    destruct (translation_comparison_assumption scheme
      translate_eliminator Σ ΣP Γ na A sA binder_conj)
      as [ΓP [AP [context_translation [domain_translation binderP]]]].
    assert (extended_context : translate_context translate_eliminator ΣP
        (PElimAst.PElimEnvironment.vass na sA A :: Γ) =
      Some (PCUICAst.PCUICEnvironment.vass na sA AP :: ΓP)).
    { apply translate_context_vass; assumption. }
    destruct (translated_sorting_at_context _ _ _ _ _ _ extended_context
      (typedIH _ _ _ sorted ltac:(lia))) as [BP [codomain_translation sortedP]].
    destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
      (typedIH _ _ _ typed ltac:(lia))) as [tP [productP [left_translation [product_translation typedP]]]].
    cbn in product_translation. rewrite domain_translation, codomain_translation in product_translation.
    inversion product_translation; subst productP. clear product_translation.
    destruct (translated_typing_at_context _ _ _ _ _ _ context_translation
      (typedIH _ _ _ typed' ltac:(lia))) as [uP [productP [right_translation [product_translation typedP']]]].
    cbn in product_translation. rewrite domain_translation, codomain_translation in product_translation.
    inversion product_translation; subst productP. clear product_translation.
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ extended_context
      (comparisonIH _ _ _ _ compared ltac:(lia)))
      as [leftP [rightP [BP0 [expanded_left [expanded_right [codomain_translation0 comparedP]]]]]].
    rewrite codomain_translation in codomain_translation0. inversion codomain_translation0; subst BP0. clear codomain_translation0.
    cbn in expanded_left, expanded_right.
    rewrite ! (translate_term_lift translate_eliminator ΣP closed_expansions),
      domain_translation, codomain_translation, left_translation in expanded_left.
    rewrite ! (translate_term_lift translate_eliminator ΣP closed_expansions),
      domain_translation, codomain_translation, right_translation in expanded_right.
    cbn in expanded_left, expanded_right.
    inversion expanded_left; subst leftP. inversion expanded_right; subst rightP.
    exists ΓP, tP, uP, (PCUICAst.tProd na sA sB AP BP).
    split; [exact context_translation|]. split; [exact left_translation|].
    split; [exact right_translation|]. split.
    + cbn. now rewrite domain_translation, codomain_translation.
    + eapply PCUICCumulativitySpec.conv_η_fun; eassumption.
  - clear size_bound. destruct declared as [inductive_declared constructor_lookup].
    rewrite (empty_components _ _ _ inductive_declared) in constructor_lookup. discriminate.
  - eapply translation_comparison_eliminator; [exact intermediate|exact target_wf| | | |].
    + apply typedIH with (derivation := typed); lia.
    + apply typedIH with (derivation := typed'); lia.
    + rewrite <- (translation_universe_constraints _ _ _ agreement). exact instances.
    + rewrite <- (translation_universe_constraints _ _ _ agreement). exact sorts.
  - clear size_bound. destruct declared as [inductive_declared constructor_lookup].
    rewrite (empty_components _ _ _ inductive_declared) in constructor_lookup.
    destruct ctor; discriminate.
  - destruct (comparisonIH _ _ _ _ compared ltac:(lia))
      as [ΓP [tP [uP [AP [contextP [translated_t [translated_u [translated_A comparedP]]]]]]]].
    destruct (translated_sorting_at_context _ _ _ _ _ _ contextP
      (typedIH _ _ _ sorted ltac:(lia))) as [AP' [translated_A' sortedP]].
    rewrite translated_A in translated_A'. injection translated_A' as <-.
    exists ΓP, tP, uP, (PCUICAst.tUp s s' AP).
    split; [exact contextP|]. split; [exact translated_t|]. split; [exact translated_u|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
    apply PCUICCumulativitySpec.conv_Raise; [exact comparedP|exact sortedP| |].
    + eapply translation_wf_sort; eassumption.
    + now rewrite <- (translation_universe_constraints _ _ _ agreement).
  - destruct (comparisonIH _ _ _ _ compared ltac:(lia))
      as [ΓP [tP [uP [raisedP [contextP [translated_t [translated_u [translated_raised comparedP]]]]]]]].
    destruct (translated_sorting_at_context _ _ _ _ _ _ contextP
      (typedIH _ _ _ sorted ltac:(lia))) as [AP [translated_A sortedP]].
    cbn [translate_term bind option_monad] in translated_raised.
    rewrite translated_A in translated_raised. injection translated_raised as <-.
    exists ΓP, tP, uP, AP.
    split; [exact contextP|]. split; [exact translated_t|]. split; [exact translated_u|].
    split; [exact translated_A|].
    eapply PCUICCumulativitySpec.conv_Lower; [exact comparedP|exact sortedP| |].
    + eapply translation_wf_sort; eassumption.
    + now rewrite <- (translation_universe_constraints _ _ _ agreement).
  - destruct (comparisonIH _ _ _ _ compared ltac:(lia))
      as [ΓP [AP [AP' [sortP [contextP [translated_A [translated_A' [translated_sort comparedP]]]]]]]].
    cbn in translated_sort. injection translated_sort as <-.
    exists ΓP, (PCUICAst.tUp s s' AP), (PCUICAst.tUp t t' AP'), (PCUICAst.tSort s').
    split; [exact contextP|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A'|].
    split; [reflexivity|].
    apply PCUICCumulativitySpec.conv_Up; try (eapply translation_wf_sort; eassumption);
      try now rewrite <- (translation_universe_constraints _ _ _ agreement).
    exact comparedP.
  - destruct (translated_sorting _ _ _ _ _ (typedIH _ _ _ sorted ltac:(lia)))
      as [ΓP [AP [contextP [translated_A sortedP]]]].
    exists ΓP, (PCUICAst.tUp s s' AP), AP, (PCUICAst.tSort s').
    split; [exact contextP|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
    split; [exact translated_A|]. split; [reflexivity|].
    apply PCUICCumulativitySpec.conv_up_refl; [exact sortedP| |].
    + eapply translation_wf_sort; eassumption.
    + now rewrite <- (translation_universe_constraints _ _ _ agreement).
  - destruct (translated_sorting _ _ _ _ _ (typedIH _ _ _ sorted ltac:(lia)))
      as [ΓP [AP [contextP [translated_A sortedP]]]].
    exists ΓP, (PCUICAst.tUp s' s'' (PCUICAst.tUp s s' AP)),
      (PCUICAst.tUp s s'' AP), (PCUICAst.tSort s'').
    split; [exact contextP|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A|].
    split; [reflexivity|].
    eapply PCUICCumulativitySpec.conv_up_up; [exact sortedP| | | |].
    all: try (eapply translation_wf_sort; eassumption);
      now rewrite <- (translation_universe_constraints _ _ _ agreement).
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ (j_vass_s na A sA)).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ) _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound); [exact (typedIH Γ)|].
      change (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ) _ binder < bound). lia. }
    destruct (translation_comparison_assumption scheme
      translate_eliminator Σ ΣP Γ na A sA binder_conj)
      as [ΓP [AP [contextP [translated_A binderP]]]].
    pose proof (translate_context_vass translate_eliminator ΣP Γ ΓP na sA A AP contextP translated_A)
      as extended.
    destruct (translated_sorting_at_context _ _ _ _ _ _ extended
      (typedIH _ _ _ sorted ltac:(lia))) as [BP [translated_B sortedP]].
    exists ΓP, (PCUICAst.tUp (Sort.sort_of_product sA sB) s' (PCUICAst.tProd na sA sB AP BP)),
      (PCUICAst.tProd na sA s' AP (PCUICAst.tUp sB s' BP)), (PCUICAst.tSort s').
    split; [exact contextP|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A, translated_B|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A, translated_B|].
    split; [reflexivity|].
    apply PCUICCumulativitySpec.conv_up_Prod; [exact binderP|exact sortedP| |].
    + eapply translation_wf_sort; eassumption.
    + now rewrite <- (translation_universe_constraints _ _ _ agreement).
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ (j_vass_s na A s1)).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ) _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound); [exact (typedIH Γ)|].
      change (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ) _ binder < bound). lia. }
    destruct (translation_comparison_assumption scheme
      translate_eliminator Σ ΣP Γ na A s1 binder_conj)
      as [ΓP [AP [contextP [translated_A binderP]]]].
    pose proof (translate_context_vass translate_eliminator ΣP Γ ΓP na s1 A AP contextP translated_A)
      as extended.
    assert (translated_up : translate_term translate_eliminator ΣP (PElimAst.tUp s1 s1' A) =
      Some (PCUICAst.tUp s1 s1' AP)).
    { cbn [translate_term bind option_monad]. now rewrite translated_A. }
    pose proof (translate_context_vass translate_eliminator ΣP Γ ΓP na s1' (PElimAst.tUp s1 s1' A)
      (PCUICAst.tUp s1 s1' AP) contextP translated_up)
      as raised.
    destruct (translated_sorting_at_context _ _ _ _ _ _ extended
      (typedIH _ _ _ sorted ltac:(lia))) as [BP [translated_B sortedP]].
    destruct (translated_sorting_at_context _ _ _ _ _ _ raised
      (typedIH _ _ _ raised_sorted ltac:(lia))) as [BP' [translated_B' raised_sortedP]].
    rewrite translated_B in translated_B'. injection translated_B' as <-.
    exists ΓP, (PCUICAst.tProd na s1' s2 (PCUICAst.tUp s1 s1' AP) BP),
      (PCUICAst.tUp (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2)
        (PCUICAst.tProd na s1 s2 AP BP)), (PCUICAst.tSort (Sort.sort_of_product s1' s2)).
    split; [exact contextP|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A, translated_B|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_A, translated_B|].
    split; [reflexivity|].
    apply PCUICCumulativitySpec.conv_up_dom; [exact binderP|exact sortedP|exact raised_sortedP| | |].
    all: try (eapply translation_wf_sort; eassumption);
      now rewrite <- (translation_universe_constraints _ _ _ agreement).
  - destruct (source_arity_lift_is_syntactic _ _ _ _ _ _ typed) as [s conclusion].
    destruct (comparisonIH _ _ _ _ arities ltac:(lia))
      as [ΓP [TP [TP' [sortP [contextP [translated_T [translated_T' [translated_sort aritiesP]]]]]]]].
    cbn in translated_sort. injection translated_sort as <-.
    destruct (translated_comparison_at_context _ _ _ _ _ _ _ contextP
      (comparisonIH _ _ _ _ compared ltac:(lia)))
      as [fP [fP' [TP0 [translated_f [translated_f' [translated_T0 comparedP]]]]]].
    rewrite translated_T in translated_T0. injection translated_T0 as <-.
    destruct (translate_term_arity _ _ _ _ s s' conclusion translated_T) as [_ [_ [_ translated_U]]].
    assert (translated_left : translate_term translate_eliminator ΣP (PElimAst.tUpA T s' f) =
      Some (PCUICAst.tUpA TP s' fP)).
    { cbn [translate_term bind option_monad]. now rewrite translated_T, translated_f. }
    assert (translated_right : translate_term translate_eliminator ΣP (PElimAst.tUpA T' t' f') =
      Some (PCUICAst.tUpA TP' t' fP')).
    { cbn [translate_term bind option_monad]. now rewrite translated_T', translated_f'. }
    destruct (translated_typing_at_context _ _ _ _ _ _ contextP (typedIH _ _ _ typed ltac:(lia)))
      as [leftP [UP [translated_left' [translated_U0 typedP]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ contextP (typedIH _ _ _ typed' ltac:(lia)))
      as [rightP [UP' [translated_right' [translated_U1 typedP']]]].
    rewrite translated_left in translated_left'. injection translated_left' as same. subst leftP.
    rewrite translated_right in translated_right'. injection translated_right' as same. subst rightP.
    rewrite translated_U in translated_U0, translated_U1.
    injection translated_U0 as same. subst UP. injection translated_U1 as same. subst UP'.
    exists ΓP, (PCUICAst.tUpA TP s' fP), (PCUICAst.tUpA TP' t' fP'),
      (PCUICAst.arity_up TP s').
    repeat split; try assumption.
    eapply PCUICCumulativitySpec.conv_UpA; try eassumption.
    now rewrite <- (translation_universe_constraints _ _ _ agreement).
  - assert (binder_conj : PElimEnvTyping.lift_typing
      (fun Σ Γ t T =>
        PElimTyping.typing scheme Σ Γ t T ×
        translated_typing translate_eliminator ΣP Γ t T) Σ Γ (j_vass_s na A sA)).
    { fold (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ) _ binder) in size_bound.
      eapply PElimTypingProperties.lift_typing_conj_bounded with
        (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
        (proof := binder) (bound := bound); [exact (typedIH Γ)|].
      change (PElimEnvTyping.lift_typing_size
        (@PElimTypingProperties.typing_size cf scheme Σ Γ) _ binder < bound). lia. }
    destruct (translation_comparison_assumption scheme
      translate_eliminator Σ ΣP Γ na A sA binder_conj)
      as [ΓP [AP [contextP [translated_A binderP]]]].
    pose proof (translate_context_vass translate_eliminator ΣP Γ ΓP na sA A AP contextP translated_A)
      as extended.
    destruct (translated_sorting_at_context _ _ _ _ _ _ extended
      (typedIH _ _ _ codomain ltac:(lia))) as [BP [translated_B sortedP]].
    destruct (translated_typing_at_context _ _ _ _ _ _ contextP
      (typedIH _ _ _ argument ltac:(lia))) as [aP [AP0 [translated_a [translated_A0 typed_a]]]].
    rewrite translated_A in translated_A0. injection translated_A0 as <-.
    destruct (translated_typing_at_context _ _ _ _ _ _ contextP
      (typedIH _ _ _ lifted ltac:(lia))) as [liftedP [TP [translated_lifted [translated_T typed_lift]]]].
    cbn [translate_term bind option_monad] in translated_T.
    rewrite translated_A, translated_B in translated_T. injection translated_T as <-.
    cbn [translate_term bind option_monad] in translated_lifted.
    destruct (translate_term translate_eliminator ΣP A') as [AP'|] eqn:translated_A'; [|discriminate].
    destruct (translate_term translate_eliminator ΣP B') as [BP'|] eqn:translated_B'; [|discriminate].
    destruct (translate_term translate_eliminator ΣP f) as [fP|] eqn:translated_f; [|discriminate].
    injection translated_lifted as <-.
    destruct (translated_typing_at_context _ _ _ _ _ _ contextP
      (typedIH _ _ _ contracted ltac:(lia))) as [contractedP [UP [translated_contracted [translated_U typed_contraction]]]].
    pose proof (translation_subst0 pelim_positivity scheme translate_eliminator intermediate ΣP a aP B BP
      target_wf translated_a translated_B) as substituted_B.
    pose proof (translation_subst0 pelim_positivity scheme translate_eliminator intermediate ΣP a aP B' BP'
      target_wf translated_a translated_B') as substituted_B'.
    change (translate_term translate_eliminator ΣP (PElimAst.subst [a] 0 B) = Some UP)
      in translated_U.
    rewrite substituted_B in translated_U. injection translated_U as same_U. subst UP.
    assert (translated_app :
      translate_term translate_eliminator ΣP (PElimAst.tApp na' sA' sB' A' B' f a) =
      Some (PCUICAst.tApp na' sA' sB' AP' BP' fP aP)).
    { cbn [translate_term bind option_monad]. now rewrite translated_A', translated_B', translated_f, translated_a. }
    pose proof (PElimLiftSubst.subst_arity_concl [a] 0 B' s conclusion) as source_arity.
    pose proof (translate_term_up_at _ _ _ _ _ _ s s' source_arity substituted_B' translated_app)
      as translated_right.
    change (translate_term translate_eliminator ΣP
      (PElimAst.up_at (PElimAst.subst [a] 0 B') s' (PElimAst.tApp na' sA' sB' A' B' f a)) =
        Some contractedP) in translated_contracted.
    rewrite translated_right in translated_contracted. injection translated_contracted as same_contraction.
    subst contractedP.
    pose proof (translate_term_arity _ _ _ _ s s' conclusion translated_B')
      as [conclusionP _].
    exists ΓP,
      (PCUICAst.tApp na sA sB AP BP (PCUICAst.tUpA (PCUICAst.tProd na' sA' sB' AP' BP') s' fP) aP),
      (PCUICAst.up_at (PCUICAst.subst [aP] 0 BP') s' (PCUICAst.tApp na' sA' sB' AP' BP' fP aP)),
      (PCUICAst.subst [aP] 0 BP).
    split; [exact contextP|].
    split; [cbn [translate_term bind option_monad];
      now rewrite translated_A, translated_B, translated_A', translated_B', translated_f, translated_a|].
    split; [exact translated_right|]. split; [exact substituted_B|].
    eapply PCUICCumulativitySpec.conv_upA_beta; eassumption.
  - pose proof (empty_components _ _ _ declared) as empty.
    destruct declared as [declared_block selected].
    destruct (translation_declared_minductive translate_eliminator _ _ _ _ agreement declared_block)
      as [mibP [declared_blockP translated_block]].
    pose proof (translation_block_signatures translate_eliminator _ _ _ _ translated_block)
      as signatures.
    destruct (All2_nth_error_Some _ _ signatures selected) as [ideclP [selectedP signature]].
    destruct signature as [indices [_ [component_sort _]]].
    destruct (translation_block_parameters translate_eliminator _ _ _ _ translated_block)
      as [parameters universes].
    destruct (translation_block_metadata translate_eliminator _ _ _ _ translated_block)
      as [_ [_ [_ [_ varianceP]]]].
    pose proof (translation_empty_ind_movable translate_eliminator ΣP ind mib mibP idecl ideclP
      translated_block selected selectedP empty movable) as movableP.
    destruct (localIH _ local ltac:(lia)) as [ΓP [contextP context_formed]].
    assert (argument_transfer : forall arg ty,
      (PElimTyping.typing scheme Σ Γ arg ty ×
        translated_typing translate_eliminator ΣP Γ arg ty) ->
      ∑ argP tyP,
        (translate_term translate_eliminator ΣP arg = Some argP) ×
        (translate_term translate_eliminator ΣP ty = Some tyP) ×
        PCUICTyping.typing ΣP ΓP argP tyP).
    { intros arg ty [_ translated]. eapply translated_typing_at_context; eassumption. }
    assert (transport_instantiation : forall instance args0
      (checked : PElimEnvTyping.ctx_inst (PElimTyping.typing scheme Σ) Γ args0
        (List.rev (PElimEnvironmentTyping.ind_telescope mib idecl instance))),
      PElimTypingProperties.ctx_inst_size scheme (@PElimTypingProperties.typing_size cf scheme)
        checked < bound ->
      ∑ args0P,
        map_option_out (map (translate_term translate_eliminator ΣP) args0) = Some args0P ×
        PCUICAst.PCUICEnvTyping.ctx_inst (PCUICTyping.typing ΣP) ΓP args0P
          (List.rev (PCUICCumulativitySpec.ind_telescope mibP ideclP instance))).
    { intros instance args0 checked smaller.
      eapply (translate_ctx_inst translate_eliminator ΣP closed_expansions
        (fun Δ t T => PElimTyping.typing scheme Σ Δ t T ×
          translated_typing translate_eliminator ΣP Δ t T)
        (PCUICTyping.typing ΣP) Γ ΓP argument_transfer).
      - eapply PElimTypingProperties.ctx_inst_conj_bounded with
          (P := fun _ Δ t T => translated_typing translate_eliminator ΣP Δ t T)
          (proof := checked) (bound := bound); [exact (typedIH Γ)|exact smaller].
      - apply translate_context_rev.
        unfold PElimEnvironmentTyping.ind_telescope, PCUICCumulativitySpec.ind_telescope.
        eapply translate_context_universes.
        + intros. eapply eliminator_translation_universes. exact intermediate.
        + apply translate_context_app; assumption. }
    destruct (transport_instantiation u args instantiation ltac:(lia))
      as [argsP [translated_args instantiated]].
    destruct (transport_instantiation u' args' instantiation' ltac:(lia))
      as [argsP' [translated_args' instantiated']].
    pose proof (translate_argument_lifts _ _ _ _ _ _ arg_shapes translated_args translated_args')
      as shapesP.
    exists ΓP,
      (PCUICAst.tUp
        (subst_instance_sort u idecl.(PElimAst.PElimEnvironment.ind_sort)) s'
        (PCUICAst.tInd ind u argsP)),
      (PCUICAst.tInd ind u' argsP'), (PCUICAst.tSort s').
    split; [exact contextP|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_args|].
    split; [cbn [translate_term bind option_monad]; now rewrite translated_args'|].
    split; [reflexivity|].
    rewrite <- component_sort. eapply PCUICCumulativitySpec.conv_up_Ind with (v := v);
      try eassumption.
    + split; assumption.
    + now rewrite varianceP.
    + rewrite universes. eapply translation_consistent_instance; eassumption.
    + rewrite universes. eapply translation_consistent_instance; eassumption.
    + change (PCUICEquality.cmp_universe_instance_variance
        (compare_universe (PCUICAst.PCUICLookup.global_ext_constraints ΣP) Conv) v u u').
      rewrite <- (translation_universe_constraints _ _ _ agreement).
      unfold cmp_universe_instance_variance in instances.
      unfold PCUICEquality.cmp_universe_instance_variance.
      clear - instances. induction instances; constructor; trivial.
      destruct x; assumption.
    + eapply translation_wf_sort; eassumption.
    + now rewrite component_sort, <- (translation_universe_constraints _ _ _ agreement).
    + change (compare_sort (PCUICAst.PCUICLookup.global_ext_constraints ΣP) Conv
        (subst_instance_sort u' ideclP.(PCUICAst.PCUICEnvironment.ind_sort)) s').
      now rewrite component_sort, <- (translation_universe_constraints _ _ _ agreement).
  - destruct declared as [inductive_declared constructor_lookup].
    rewrite (empty_components _ _ _ inductive_declared) in constructor_lookup.
    destruct ctor; discriminate.
  - exfalso. exact (source_literal_impossible _ _ _ _ _ empty_components typed).
  - destruct (typedIH _ _ _ raised ltac:(lia)) as
      [ΓP [tP [TP [contextP [translated_t [translated_T typed_t]]]]]].
    destruct (translated_typing_at_context _ _ _ _ _ _ contextP
      (typedIH _ _ _ original ltac:(lia))) as [uP [TP' [translated_u [translated_T' typed_u]]]].
    rewrite translated_T in translated_T'. injection translated_T' as <-.
    exists ΓP, tP, uP, TP. repeat split; try assumption.
    eapply eliminator_translation_motive_up with
      (Γ := Γ) (T := T) (s := s) (s' := s')
      (params := params) (indices := indices) (scrutinee := scrutinee); eassumption.
Qed.

(** Typing and conversion are proved together. A type-conversion rule uses
    only the smaller comparison proof, and comparison rules use only their
    smaller typing premises. Neither theorem assumes the other as an oracle. *)
Theorem translation_typing_comparison_empty_inductives Σ ΣP :
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP ->
  (forall ind mib idecl,
    PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
    idecl.(PElimAst.PElimEnvironment.ind_ctors) = []) ->
  (forall Γ t A, PElimTyping.typing scheme Σ Γ t A ->
    translated_typing translate_eliminator ΣP Γ t A) ×
  (forall Γ t u A,
    PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Γ t u A ->
    translated_comparison translate_eliminator ΣP Γ t u A).
Proof.
  intros source_wf target_wf agreement empty_components.
  apply (PElimTypingProperties.typing_cumulSpec0_size_ind scheme Σ).
  - intros Γ t A derivation typedIH comparisonIH.
    eapply translation_typing_step_empty_inductives with
      (derivation := derivation)
      (bound := PElimTypingProperties.typing_size _ derivation);
      try eassumption. lia.
  - intros Γ t u A comparison typedIH comparisonIH.
    eapply translation_comparison_step_empty_inductives with
      (comparison := comparison)
      (bound := PElimTypingProperties.cumulSpec0_size _
        (@PElimTypingProperties.typing_size cf scheme) comparison);
      try eassumption. lia.
Qed.


(** Typing is the first projection of the joint induction, without a separate
    conversion-preservation premise. *)
Theorem translation_typing_empty_inductives Σ ΣP :
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP ->
  (forall ind mib idecl,
    PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
    idecl.(PElimAst.PElimEnvironment.ind_ctors) = []) ->
  forall Γ t A, PElimTyping.typing scheme Σ Γ t A ->
    translated_typing translate_eliminator ΣP Γ t A.
Proof.
  intros source_wf target_wf agreement empty_components.
  exact (translation_typing_comparison_empty_inductives Σ ΣP
    source_wf target_wf agreement empty_components).1.
Qed.

(** Supplied syntax equations are identified with the witnesses produced by
    the joint theorem; thus callers retain the original comparison contract. *)
Theorem translation_conversion_empty_inductives Σ ΣP :
  PElimTyping.wf_ext pelim_positivity scheme Σ ->
  PCUICTyping.wf_ext ΣP ->
  translation_environment_agreement translate_eliminator Σ ΣP ->
  (forall ind mib idecl,
    PElimEnvironmentTyping.PElimLookup.declared_inductive Σ.1 ind mib idecl ->
    idecl.(PElimAst.PElimEnvironment.ind_ctors) = []) ->
  forall Γ ΓP t tP u uP A AP,
    translate_context translate_eliminator ΣP Γ = Some ΓP ->
    translate_term translate_eliminator ΣP t = Some tP ->
    translate_term translate_eliminator ΣP u = Some uP ->
    translate_term translate_eliminator ΣP A = Some AP ->
    PElimCumulativitySpec.convSpec0 scheme
      (PElimTyping.typing scheme) Σ Γ t u A ->
    PCUICCumulativitySpec.convSpec0 PCUICTyping.typing ΣP ΓP tP uP AP.
Proof.
  intros source_wf target_wf agreement empty_components
    Γ ΓP t tP u uP A AP context_translation left_translation right_translation
    type_translation comparison.
  destruct ((translation_typing_comparison_empty_inductives Σ ΣP
    source_wf target_wf agreement empty_components).2 Γ t u A comparison)
    as [ΓP' [tP' [uP' [AP' [context_translation' [left_translation'
      [right_translation' [type_translation' compared]]]]]]]].
  rewrite context_translation in context_translation'. inversion context_translation'; subst ΓP'.
  rewrite left_translation in left_translation'. inversion left_translation'; subst tP'.
  rewrite right_translation in right_translation'. inversion right_translation'; subst uP'.
  rewrite type_translation in type_translation'. inversion type_translation'; subst AP'. clear type_translation'.
  exact compared.
Qed.

End JointPreservation.
