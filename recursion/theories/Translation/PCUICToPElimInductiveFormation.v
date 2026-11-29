(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Environment config Universes.
From MetaRocq.Recursion.Translation Require Import PCUICToPElim PCUICToPElimLemmas.
From MetaRocq.PElim Require Import PElimEnvironmentTyping PElimEmptyInductiveFormation.
From MetaRocq.Utils Require Import monad_utils.
Module Source := PCUICAst.PCUICEnvironment.
Module Target := PElimAst.PElimEnvironment.

(** Successful structural translation preserves component numbering and
    supplies the translated parameter and selected index contexts. *)
Lemma translate_inductive_component_at
    (f : nat -> PCUICAst.term -> option PElimAst.term) mib mibE i idecl :
  DeclarationTranslation.translate_mutual_inductive_body f mib = Some mibE ->
  nth_error mib.(Source.ind_bodies) i = Some idecl ->
  ∑ ideclE, nth_error mibE.(Target.ind_bodies) i = Some ideclE ×
    DeclarationTranslation.translate_context f 0 mib.(Source.ind_params) =
      Some mibE.(Target.ind_params) ×
    DeclarationTranslation.translate_context f #|mib.(Source.ind_params)| idecl.(Source.ind_indices) =
      Some ideclE.(Target.ind_indices) ×
    ideclE.(Target.ind_kelim) = idecl.(Source.ind_kelim) ×
    mibE.(Target.ind_universes) = mib.(Source.ind_universes) ×
    ideclE.(Target.ind_sort) = idecl.(Source.ind_sort) ×
    mibE.(Target.ind_finite) = mib.(Source.ind_finite) ×
    mibE.(Target.ind_npars) = mib.(Source.ind_npars) ×
    ideclE.(Target.ind_relevance) = idecl.(Source.ind_relevance).
Proof.
  unfold DeclarationTranslation.translate_mutual_inductive_body.
  destruct (DeclarationTranslation.translate_context f 0 mib.(Source.ind_params))
    as [params|] eqn:parameters; [|discriminate].
  cbn [bind option_monad].
  set (translate_component := DeclarationTranslation.translate_one_inductive_body f
    #|mib.(Source.ind_params)| (Source.context_assumptions mib.(Source.ind_params))).
  destruct (map_option_out (map translate_component mib.(Source.ind_bodies)))
    as [bodies|] eqn:components; [|discriminate].
  intros [= <-] selected. cbn [Target.ind_bodies Target.ind_params].
  pose proof (map_option_out_length _ _ components) as len.
  rw length_map in len.
  destruct (nth_error bodies i) as [ideclE|] eqn:target_at.
  - rw -(mapi_cst_map translate_component) in components.
    destruct (nth_map_option_out (fun _ => translate_component) _ _ _ _ components target_at)
      as [component [at_index translated]].
    assert (component = idecl) by congruence. subst component.
    exists ideclE. split; [reflexivity|]. split; [reflexivity|].
    unfold translate_component, DeclarationTranslation.translate_one_inductive_body in translated.
    destruct (DeclarationTranslation.translate_context f #|mib.(Source.ind_params)|
      idecl.(Source.ind_indices)) as [indices|] eqn:indices_at; [|discriminate].
    cbn [bind option_monad] in translated.
    destruct (f 0 idecl.(Source.ind_type)); [|discriminate].
    cbn [bind option_monad] in translated.
    destruct (map_option_out (map _ idecl.(Source.ind_ctors))) in translated; [|discriminate].
    cbn [bind option_monad] in translated.
    destruct (map_option_out (map _ idecl.(Source.ind_projs))) in translated; [|discriminate].
    now injection translated as <-.
  - apply nth_error_None in target_at.
    assert (i < #|mib.(Source.ind_bodies)|).
    { apply nth_error_Some. now rw selected. }
    lia.
Qed.

Section EmptyBlock.
Context (translate_case : Target.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : Target.global_env_ext ->
  BasicAst.mfixpoint Universes.sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : Target.global_env_ext).
Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix Σ).

(** The component built by structural translation of a constructor-free declaration. *)
Definition empty_component_translation (idecl : Source.one_inductive_body)
    (indices : Target.context) (arity : PElimAst.term) : Target.one_inductive_body :=
  {| Target.ind_name := idecl.(Source.ind_name); Target.ind_indices := indices;
     Target.ind_sort := idecl.(Source.ind_sort); Target.ind_type := arity;
     Target.ind_type_sort := idecl.(Source.ind_type_sort);
     Target.ind_kelim := idecl.(Source.ind_kelim); Target.ind_ctors := [];
     Target.ind_projs := []; Target.ind_relevance := idecl.(Source.ind_relevance) |}.

Lemma translate_empty_component nparams nprojectionparams idecl indices arity :
  DeclarationTranslation.translate_context (fun _ => trans) nparams
    idecl.(Source.ind_indices) = Some indices ->
  trans idecl.(Source.ind_type) = Some arity ->
  idecl.(Source.ind_ctors) = [] -> idecl.(Source.ind_projs) = [] ->
  DeclarationTranslation.translate_one_inductive_body (fun _ => trans)
    nparams nprojectionparams idecl = Some (empty_component_translation idecl indices arity).
Proof.
  intros indicesE arityE ctors projs.
  unfold DeclarationTranslation.translate_one_inductive_body.
  now rw indicesE arityE ctors projs.
Qed.

(** Empty component traversals need only successful arity and index translations.
    Return the correspondence for every component, in declaration order. *)
Lemma translate_empty_components nparams nprojectionparams components :
  (forall i idecl, nth_error components i = Some idecl ->
    ∑ indices arity,
      DeclarationTranslation.translate_context (fun _ => trans) nparams
        idecl.(Source.ind_indices) = Some indices ×
      trans idecl.(Source.ind_type) = Some arity ×
      idecl.(Source.ind_ctors) = [] × idecl.(Source.ind_projs) = []) ->
  ∑ componentsE,
    map_option_out (map (DeclarationTranslation.translate_one_inductive_body
      (fun _ => trans) nparams nprojectionparams) components) = Some componentsE ×
    All2 (fun idecl ideclE => ∑ indices arity,
      DeclarationTranslation.translate_context (fun _ => trans) nparams
        idecl.(Source.ind_indices) = Some indices ×
      trans idecl.(Source.ind_type) = Some arity ×
      ideclE = empty_component_translation idecl indices arity) components componentsE.
Proof.
  induction components as [|idecl components ih]; intros translates.
  - exists []. split; constructor.
  - destruct (translates 0 idecl eq_refl) as
      [indices [arity [indicesE [arityE [ctors projs]]]]].
    destruct (ih (fun i d h => translates (S i) d h)) as [componentsE [translated rest]].
    exists (empty_component_translation idecl indices arity :: componentsE). split.
    + cbn [map]. rw (translate_empty_component nparams nprojectionparams _ _ _ indicesE arityE ctors projs).
      cbn [map_option_out]. now rw translated.
    + constructor; [|exact rest]. now exists indices, arity.
Qed.

End EmptyBlock.

Section Formation.
Context {cf : checker_flags}.
Context {source_positivity : PCUICAst.PositivityCriterion}.
Context (source_judgment : Source.global_env_ext -> Source.context ->
  judgment_ Universes.sort PCUICAst.term -> Type).
Context (target_judgment : Target.global_env_ext -> Target.context ->
  judgment_ Universes.sort PElimAst.term -> Type).
Context (translate_case : Target.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : Target.global_env_ext ->
  BasicAst.mfixpoint Universes.sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : Source.global_env_ext) (ΣE : Target.global_env_ext).
Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).

(** The declaration step gets local arity judgments from the induction on the
    already formed prefix. Recover the translated block and its component
    typing and arity equations without invoking translation on the new prefix. *)
Lemma translate_empty_inductive_declaration kn mib paramsE :
  PCUICAst.PCUICGlobalMaps.on_inductive (pc := source_positivity)
    source_judgment Σ kn mib ->
  translate_context translate_case translate_fix translate_cofix ΣE
    mib.(Source.ind_params) = Some paramsE ->
  (forall i idecl, nth_error mib.(Source.ind_bodies) i = Some idecl ->
    idecl.(Source.ind_ctors) = [] × idecl.(Source.ind_projs) = [] ×
    ∑ arity, trans idecl.(Source.ind_type) = Some arity ×
      target_judgment ΣE [] (TypRel arity rel_of_Type)) ->
  ∑ mibE,
    DeclarationTranslation.translate_mutual_inductive_body (fun _ => trans) mib =
      Some mibE ×
    mibE.(Target.ind_params) = paramsE × mibE.(Target.ind_finite) = mib.(Source.ind_finite) ×
    mibE.(Target.ind_npars) = mib.(Source.ind_npars) ×
    mibE.(Target.ind_npars_rec) = mib.(Source.ind_npars_rec) ×
    mibE.(Target.ind_universes) = mib.(Source.ind_universes) ×
    mibE.(Target.ind_variance) = mib.(Source.ind_variance) ×
    All2 (fun idecl ideclE =>
      ideclE.(Target.ind_ctors) = [] × ideclE.(Target.ind_projs) = [] ×
      ideclE.(Target.ind_kelim) = idecl.(Source.ind_kelim) ×
      ideclE.(Target.ind_sort) = idecl.(Source.ind_sort) ×
      (ideclE.(Target.ind_type) =
        Target.it_mkProd_or_LetIn paramsE
          (Target.it_sort_of_prod ideclE.(Target.ind_indices)
            (Universes.Sort.super ideclE.(Target.ind_sort)))
          (Target.it_mkProd_or_LetIn ideclE.(Target.ind_indices)
            (Universes.Sort.super ideclE.(Target.ind_sort)) (PElimAst.tSort ideclE.(Target.ind_sort)))) ×
      (ideclE.(Target.ind_type_sort) =
        Target.it_sort_of_prod paramsE (Target.it_sort_of_prod ideclE.(Target.ind_indices)
          (Universes.Sort.super ideclE.(Target.ind_sort)))) ×
      target_judgment ΣE [] (TypRel ideclE.(Target.ind_type) rel_of_Type) ×
      isSortRel ideclE.(Target.ind_sort) ideclE.(Target.ind_relevance))
      mib.(Source.ind_bodies) mibE.(Target.ind_bodies).
Proof.
  intros formation parameter_translation arities.
  change (DeclarationTranslation.translate_context (fun _ => trans) 0
    mib.(Source.ind_params) = Some paramsE) in parameter_translation.
  assert (component_data : forall i idecl, nth_error mib.(Source.ind_bodies) i = Some idecl ->
    ∑ indicesE arityE,
      DeclarationTranslation.translate_context (fun _ => trans) #|mib.(Source.ind_params)|
        idecl.(Source.ind_indices) = Some indicesE ×
      trans idecl.(Source.ind_type) = Some arityE ×
      idecl.(Source.ind_ctors) = [] × idecl.(Source.ind_projs) = []).
  { intros i idecl found.
    destruct (arities i idecl found) as [ctors [projs [arity [translated typed]]]].
    pose proof (Alli_nth_error _ _ _ _ _ _
      (PCUICAst.PCUICGlobalMaps.onInductives formation) found) as component.
    cbn [Nat.add] in component.
    pose proof translated as folded.
    rw (PCUICAst.PCUICGlobalMaps.ind_arity_eq component) in folded.
    destruct (translate_arity_fold _ _ _ _ _ _ _ _ 0 folded)
      as [params [inner [params_translation [inner_translation _]]]].
    destruct (translate_arity_fold _ _ _ _ _ _ _ _ #|mib.(Source.ind_params)| inner_translation)
      as [indices [sort [indices_translation _]]].
    exists indices, arity. repeat split; assumption. }
  destruct (translate_empty_components translate_case translate_fix translate_cofix ΣE
    #|mib.(Source.ind_params)| (Source.context_assumptions mib.(Source.ind_params))
    _ component_data) as [componentsE [translated components]].
  eexists {| Target.ind_finite := _; Target.ind_npars := _; Target.ind_npars_rec := _;
    Target.ind_params := paramsE; Target.ind_bodies := componentsE;
    Target.ind_universes := _; Target.ind_variance := _ |}.
  split.
  { unfold DeclarationTranslation.translate_mutual_inductive_body.
    now rw parameter_translation translated. }
  repeat split.
  eapply All2_from_nth_error; [exact (All2_length components)|].
  intros i idecl ideclE bound found foundE.
  pose proof (All2_nth_error _ _ _ components found foundE) as related.
  destruct related as [indicesE [arityE [indices_translation [arity_translation ->]]]].
  pose proof (Alli_nth_error _ _ _ _ _ _
    (PCUICAst.PCUICGlobalMaps.onInductives formation) found) as component.
  cbn [Nat.add] in component.
  destruct (arities i idecl found) as [_ [_ [arity [translated_arity typed]]]].
  rw arity_translation in translated_arity. injection translated_arity as <-.
  pose proof arity_translation as folded.
  rw (PCUICAst.PCUICGlobalMaps.ind_arity_eq component) in folded.
  destruct (translate_arity_fold _ _ _ _ _ _ _ _ 0 folded)
    as [params [inner [params_translation [inner_translation ->]]]].
  rw parameter_translation in params_translation. injection params_translation as <-.
  destruct (translate_arity_fold _ _ _ _ _ _ _ _ #|mib.(Source.ind_params)| inner_translation)
    as [indices [sort [indices_translation' [sort_translation ->]]]].
  rw indices_translation in indices_translation'. injection indices_translation' as <-.
  cbn in sort_translation. injection sort_translation as <-.
  destruct (translate_context_sort_data _ _ _ _ _ _ _ indices_translation) as [_ sorts_indices].
  destruct (translate_context_sort_data _ _ _ _ _ _ _ parameter_translation) as [_ sorts_params].
  cbn [Target.ind_ctors Target.ind_projs Target.ind_kelim Target.ind_sort Target.ind_type
    Target.ind_type_sort Target.ind_relevance].
  repeat split.
  - now rw -sorts_indices.
  - rw -sorts_indices -sorts_params. exact (PCUICAst.PCUICGlobalMaps.ind_type_sort_eq component).
  - exact typed.
  - exact (PCUICAst.PCUICGlobalMaps.ind_relevance_compat component).
Qed.

End Formation.

Section RawFormation.
Context {cf : checker_flags}.
Context {source_positivity : PCUICAst.PositivityCriterion}
  {target_positivity : PElimGlobalMaps.PositivityCriterion}.
Context (source_judgment : Source.global_env_ext -> Source.context ->
  judgment_ sort PCUICAst.term -> Type).
Context (target_judgment : Target.global_env_ext -> Target.context ->
  judgment_ sort PElimAst.term -> Type).
Context (translate_case : Target.global_env_ext ->
  case_info -> translated_predicate -> PElimAst.term ->
  list (list aname * PElimAst.term) -> option PElimAst.term).
Context (translate_fix translate_cofix : Target.global_env_ext ->
  BasicAst.mfixpoint sort PCUICAst.term -> nat -> option PElimAst.term).
Context (Σ : Source.global_env_ext) (ΣE : Target.global_env_ext).

Local Abbreviation trans := (translate_term translate_case translate_fix translate_cofix ΣE).

(** Constructor-free sort checks agree when the stored permission is unchanged. *)
Lemma translate_empty_inductive_sorts kelim finite s :
  PCUICAst.PCUICGlobalMaps.check_ind_sorts Σ kelim [] [] finite s ->
  PElimGlobalMaps.check_ind_sorts ΣE kelim [] [] finite s.
Proof.
  intros [allowed [bounds]]. split; [exact allowed|].
  constructor. destruct s; cbn in *; try assumption; constructor.
Qed.

(** Prove formation of the structural target block from the typing results
    that a declaration step obtains in the already formed prefix. *)
Lemma translate_empty_inductive_formation kn mib paramsE :
  PCUICAst.PCUICGlobalMaps.on_inductive (pc := source_positivity)
    source_judgment Σ kn mib ->
  translate_context translate_case translate_fix translate_cofix ΣE
    mib.(Source.ind_params) = Some paramsE ->
  PElimGlobalMaps.on_context target_judgment ΣE paramsE ->
  (forall i idecl, nth_error mib.(Source.ind_bodies) i = Some idecl ->
    idecl.(Source.ind_ctors) = [] × idecl.(Source.ind_projs) = [] ×
    ∑ arity, trans idecl.(Source.ind_type) = Some arity ×
      target_judgment ΣE [] (TypRel arity rel_of_Type)) ->
  (forall mibE,
    mibE.(Target.ind_variance) = mib.(Source.ind_variance) ->
    All2 (fun source target => target.(Target.ind_kelim) = source.(Source.ind_kelim))
      mib.(Source.ind_bodies) mibE.(Target.ind_bodies) ->
    (forall idecl, In idecl mibE.(Target.ind_bodies) ->
      idecl.(Target.ind_ctors) = [] /\ idecl.(Target.ind_projs) = []) ->
    (Target.arities_decl mibE = mibE) +
      @PElimGlobalMaps.positive_inductive target_positivity ΣE kn mibE) ->
  ∑ mibE,
    DeclarationTranslation.translate_mutual_inductive_body (fun _ => trans) mib = Some mibE ×
    PElimGlobalMaps.on_inductive (pc := target_positivity) target_judgment ΣE kn mibE ×
    (forall idecl, In idecl mibE.(Target.ind_bodies) ->
      idecl.(Target.ind_ctors) = [] /\ idecl.(Target.ind_projs) = []).
Proof.
  intros formation parameters typed_parameters arities positivity_at.
  destruct (translate_empty_inductive_declaration source_judgment target_judgment
    translate_case translate_fix translate_cofix Σ ΣE kn mib paramsE formation parameters arities)
    as [mibE [translated [params [finite [npars [npars_rec [universes [variance components]]]]]]]].
  assert (empty : forall idecl, In idecl mibE.(Target.ind_bodies) ->
    idecl.(Target.ind_ctors) = [] /\ idecl.(Target.ind_projs) = []).
  { intros ideclE member. apply In_nth_error in member as [i foundE].
    destruct (All2_nth_error_Some_r _ _ components foundE)
      as [idecl [found [constructors [projections _]]]].
    now split. }
  exists mibE. split; [exact translated|]. split; [|exact empty].
  eapply empty_inductive_block.
  - now rw params.
  - rw params npars.
    destruct (translate_context_sort_data _ _ _ _ _ _ _ parameters) as [assumptions _].
    rw -assumptions. exact (PCUICAst.PCUICGlobalMaps.onNpars formation).
  - apply empty_inductive_variance.
    + unfold PElimEnvironmentTyping.variance_universes_ok. rw variance universes.
      pose proof (PCUICAst.PCUICGlobalMaps.onVariance formation) as variance_ok.
      unfold PCUICAst.PCUICTermUtils.inductive_variance_ok,
        PCUICAst.pcuic_inductive_variance_ok in variance_ok.
      apply andb_true_iff in variance_ok as [ok _]. exact ok.
    + exact empty.
  - rw npars_rec npars. exact (PCUICAst.PCUICGlobalMaps.onNparsRec formation).
  - intros i ideclE foundE.
    destruct (All2_nth_error_Some_r _ _ components foundE)
      as [idecl [found [constructors [projections [permission [sort_eq
        [arity_eq [arity_sort [typed relevance]]]]]]]]].
    rw params. do 5 (split; [assumption|]). split; [|exact relevance].
    rw permission finite sort_eq. apply translate_empty_inductive_sorts.
    pose proof (Alli_nth_error _ _ _ _ _ _
      (PCUICAst.PCUICGlobalMaps.onInductives formation) found) as component.
    cbn [Nat.add] in component.
    destruct (arities i idecl found) as [source_constructors _].
    pose proof (PCUICAst.PCUICGlobalMaps.onConstructors component) as checked_constructors.
    rw source_constructors in checked_constructors.
    assert (constructor_sorts : PCUICAst.PCUICGlobalMaps.ind_cunivs component = []).
    { inversion checked_constructors. reflexivity. }
    pose proof (PCUICAst.PCUICGlobalMaps.ind_sorts component) as checks.
    now rw source_constructors constructor_sorts in checks.
  - apply positivity_at; [exact variance| |exact empty].
    eapply All2_impl; [exact components|].
    intros source target [_ [_ [permission _]]]. exact permission.
Qed.

End RawFormation.
