(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.GuardCompilation Require Export PCUICGuardCompilation.
Import PCUICEnvironment.

Definition uninhabited (cf : checker_flags) (gc : GuardChecker)
    (Σ : global_env_ext) (T : term) : Prop :=
  forall t, @typing cf gc Σ [] t T -> False.

Definition False_impredicative (na : aname) (s : sort) :=
  tProd na (Sort.super s) s (tSort s) (tRel 0).

Lemma translate_fixpoints_false_impredicative compile_tFix Σ na s :
  translate_fixpoints compile_tFix Σ (False_impredicative na s) =
    Some (False_impredicative na s).
Proof. reflexivity. Qed.

Definition consistency (cf : checker_flags) (gc : GuardChecker)
    (Σ : global_env_ext) : Prop :=
  forall na s, Sort.is_propositional s = true ->
    uninhabited cf gc Σ (False_impredicative na s).

Section Preservation.
Context (cf : checker_flags) (pc : PositivityCriterion)
    (gc_source gc_target : GuardChecker) (compile : guard_compiler).

Definition compilation_preserves_environment : Type :=
  forall Σ, @wf_ext pc cf gc_source Σ ->
    ∑ Σ', translate_environment compile Σ = Some Σ' × @wf_ext pc cf gc_target Σ'.

Definition compilation_preserves_typing : Type :=
  forall Σ Σ' Γ t T,
    @wf_ext pc cf gc_source Σ ->
    translate_environment compile Σ = Some Σ' ->
    @typing cf gc_source Σ Γ t T ->
    let f := compile Σ' in
    ∑ Γ' t' T',
        translate_context f Γ = Some Γ'
      × f t = Some t'
      × f T = Some T'
      × @typing cf gc_target Σ' Γ' t' T'.

End Preservation.

(** The two guards share checker flags and a single positivity criterion.
    A typed input supplies successful translations, including its assigned type. *)
Record GuardCompilationSpecification (cf : checker_flags) (pc : PositivityCriterion)
    (gc_source gc_target : GuardChecker) (compile : guard_compiler) : Type := {
  compilation_environment : compilation_preserves_environment cf pc gc_source gc_target compile;
  compilation_typing : compilation_preserves_typing cf pc gc_source gc_target compile;

  (** The translation of impredicative false succeeds independently of
      typing. It is uninhabited whenever the target is consistent. *)
  compilation_false_impredicative : forall Σ' na s,
    Sort.is_propositional s = true ->
    ∑ T', compile Σ' (False_impredicative na s) = Some T' ×
      (consistency cf gc_target Σ' -> uninhabited cf gc_target Σ' T')
}.

Arguments compilation_environment {_ _ _ _ _} _ _ _.
Arguments compilation_typing {_ _ _ _ _} _ _ _ _ _ _ _ _ _.

Arguments compilation_false_impredicative {_ _ _ _ _} _ _ _ _ _.

Section Reflection.
Context {cf pc gc_source gc_target compile}
  (spec : GuardCompilationSpecification cf pc gc_source gc_target compile).

Theorem reflect_uninhabited Σ Σ' T T' :
  @wf_ext pc cf gc_source Σ ->
  translate_environment compile Σ = Some Σ' ->
  compile Σ' T = Some T' ->
  uninhabited cf gc_target Σ' T' ->
  uninhabited cf gc_source Σ T.
Proof.
  intros wfΣ env translated empty t typed.
  destruct (compilation_typing spec Σ Σ' [] t T wfΣ env typed)
    as (Γ' & t' & U & ctx & _ & ty & typed').
  change (Some [] = Some Γ') in ctx. injection ctx as <-.
  rewrite translated in ty. injection ty as <-. exact (empty t' typed').
Qed.

Theorem relative_consistency Σ :
  @wf_ext pc cf gc_source Σ ->
  (forall Σ', translate_environment compile Σ = Some Σ' ->
    @wf_ext pc cf gc_target Σ' -> consistency cf gc_target Σ') ->
  consistency cf gc_source Σ.
Proof.
  intros wfΣ consistent na s prop.
  destruct (compilation_environment spec Σ wfΣ) as (Σ' & env & wfΣ').
  destruct (compilation_false_impredicative spec Σ' na s prop)
    as (T' & translated & empty).
  exact (reflect_uninhabited Σ Σ' _ T' wfΣ env translated
    (empty (consistent Σ' env wfΣ'))).
Qed.

End Reflection.

Section FixpointCompilation.
Context {cf : checker_flags} {pc : PositivityCriterion} {gc_source gc_target : GuardChecker}
  (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Local Abbreviation compile := (translate_fixpoints compile_tFix).
Context
  (preserve_environment : compilation_preserves_environment cf pc gc_source gc_target compile)
  (preserve_typing : compilation_preserves_typing cf pc gc_source gc_target compile).

Definition fixpoint_compilation_specification :
  GuardCompilationSpecification cf pc gc_source gc_target compile.
Proof.
  refine {| compilation_environment := preserve_environment;
            compilation_typing := preserve_typing |}.
  intros Σ' na s propositional.
  exists (False_impredicative na s). split.
  - apply translate_fixpoints_false_impredicative.
  - intros consistent. exact (consistent na s propositional).
Defined.

Theorem fixpoint_relative_consistency Σ :
  @wf_ext pc cf gc_source Σ ->
  (forall Σ', translate_environment compile Σ = Some Σ' ->
    @wf_ext pc cf gc_target Σ' -> consistency cf gc_target Σ') ->
  consistency cf gc_source Σ.
Proof. exact (relative_consistency fixpoint_compilation_specification Σ). Qed.
End FixpointCompilation.

(** * Local specification of a fixpoint compiler *)

Section FixpointSyntax.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ).

Definition lift_mfixpoint lift_amount binder_depth (translated_defs : mfixpoint) :=
  map (map_def (lift lift_amount binder_depth) (lift lift_amount (#|translated_defs| + binder_depth))) translated_defs.

Definition compile_tFix_lift : Type :=
  forall translated_defs member_index compiled_term lift_amount binder_depth,
    compile_tFix Σ translated_defs member_index = Some compiled_term ->
    compile_tFix Σ (lift_mfixpoint lift_amount binder_depth translated_defs) member_index = Some (lift lift_amount binder_depth compiled_term).

Definition subst_mfixpoint translated_substitution binder_depth (translated_defs : mfixpoint) :=
  map (map_def (subst translated_substitution binder_depth)
    (subst translated_substitution (#|translated_defs| + binder_depth))) translated_defs.

Definition compile_tFix_subst : Type :=
  forall translated_defs member_index compiled_term source_substitution translated_substitution binder_depth,
    translate_list f source_substitution = Some translated_substitution ->
    compile_tFix Σ translated_defs member_index = Some compiled_term ->
    compile_tFix Σ (subst_mfixpoint translated_substitution binder_depth translated_defs) member_index = Some (subst translated_substitution binder_depth compiled_term).

Definition instance_mfixpoint universe_instance (translated_defs : mfixpoint) :=
  map (map_def_su (subst_instance_sort universe_instance)
    (subst_instance_constr universe_instance) (subst_instance_constr universe_instance)) translated_defs.

Definition compile_tFix_instance : Type :=
  forall translated_defs member_index compiled_term universe_instance,
    compile_tFix Σ translated_defs member_index = Some compiled_term ->
    compile_tFix Σ (instance_mfixpoint universe_instance translated_defs) member_index = Some (subst_instance_constr universe_instance compiled_term).

End FixpointSyntax.

(** The ambient declaration list extends the local list without shadowing earlier
    names. A declaration's local universe extension can differ from that
    of the final program. *)
Definition compile_tFix_prefix_coherent
    (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term) : Prop :=
  forall univs retro older newer prefix_univs ambient_univs defs index compiled,
    NoDup (map fst (newer ++ older)) ->
    compile_tFix (mk_global_env univs older retro, prefix_univs) defs index = Some compiled ->
    compile_tFix (mk_global_env univs (newer ++ older) retro, ambient_univs) defs index =
      Some compiled.

Section FixpointRules.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (compile_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Context (Σ Σ' : global_env_ext).
Local Abbreviation f := (translate_fixpoints compile_tFix Σ').
Local Abbreviation source_typing := (@typing cf gc_source Σ).
Local Abbreviation target_typing := (@typing cf gc_target Σ').
Local Abbreviation target_conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').

(** A mutual block satisfies the typing and guard premises of [type_Fix]
    before a member is selected. *)
Record typed_fixpoint_block (Γ : context) (defs : mfixpoint) : Type := {
  typed_fixpoint_block_context : All_local_env (lift_typing1 source_typing) Γ;
  typed_fixpoint_block_guard : @fix_guard gc_source Σ Γ defs;
  typed_fixpoint_block_types : All_def_type_c source_typing Γ defs;
  typed_fixpoint_block_bodies : All_def_body_c source_typing (fix_context defs) Γ defs;
  typed_fixpoint_block_shape : wf_fixpoint Σ defs
}.

(** Local obligations for proving that fixpoint compilation preserves
    typing and conversion in the translated environment. *)
Record FixpointCompilationSpecification : Type := {
  (** De Bruijn lifting commutes with compilation of a block obtained
      from a well-typed source fixpoint. *)
  compilation_fixpoint_lift :
    forall Γ source_defs translated_defs member_index compiled_term
        lift_amount binder_depth,
      (* Source typing and guard, and translation of the block *)
      typed_fixpoint_block Γ source_defs ->
      translate_mfixpoint f source_defs = Some translated_defs ->
      (* Compilation before and after the lift *)
      compile_tFix Σ' translated_defs member_index = Some compiled_term ->
      compile_tFix Σ' (lift_mfixpoint lift_amount binder_depth translated_defs) member_index =
        Some (lift lift_amount binder_depth compiled_term);

  (** Substitution commutes with compilation on the same domain. *)
  compilation_fixpoint_substitution :
    forall Γ source_defs translated_defs member_index compiled_term
        source_substitution translated_substitution binder_depth,
      (* Source typing and guard, and translation of the block and substitution *)
      typed_fixpoint_block Γ source_defs ->
      translate_mfixpoint f source_defs = Some translated_defs ->
      translate_list f source_substitution = Some translated_substitution ->
      (* Compilation before and after substitution *)
      compile_tFix Σ' translated_defs member_index = Some compiled_term ->
      compile_tFix Σ' (subst_mfixpoint translated_substitution binder_depth translated_defs)
        member_index = Some (subst translated_substitution binder_depth compiled_term);

  (** Universe instantiation commutes with every successful compilation. *)
  compilation_fixpoint_instance :
    forall translated_defs member_index compiled_term universe_instance,
      compile_tFix Σ' translated_defs member_index = Some compiled_term ->
      compile_tFix Σ' (instance_mfixpoint universe_instance translated_defs) member_index =
        Some (subst_instance_constr universe_instance compiled_term);

  (** If the source block satisfies the fixpoint typing rule and the
      translated definitions type-check, compilation succeeds for each
      member. Its result has the translated type of that member. *)
  compilation_fixpoint_typing :
    forall Γ Γ' source_defs translated_defs,
      (* Translation of the context and mutual block *)
      translate_context f Γ = Some Γ' ->
      translate_mfixpoint f source_defs = Some translated_defs ->
      (* Source typing and translated definition premises *)
      typed_fixpoint_block Γ source_defs ->
      All_local_env (lift_typing1 target_typing) Γ' ->
      All_def_type_c target_typing Γ' translated_defs ->
      All_def_body_c target_typing (fix_context translated_defs) Γ' translated_defs ->
      Alli (fun member_index selected_def =>
        ∑ compiled_term,
            (compile_tFix Σ' translated_defs member_index = Some compiled_term)
          × target_typing Γ' compiled_term selected_def.(dtype)) 0 translated_defs;

  (** If the translated blocks are convertible definition by definition,
      compiling the same member of both blocks yields convertible terms. *)
  compilation_fixpoint_congruence :
    forall Γ Γ' source_defs source_defs' translated_defs translated_defs'
        member_index selected_def compiled_term compiled_term',
      (* Translation of the context and both blocks *)
      translate_context f Γ = Some Γ' ->
      translate_mfixpoint f source_defs = Some translated_defs ->
      translate_mfixpoint f source_defs' = Some translated_defs' ->
      (* Typed source blocks and comparison of the translated definitions *)
      typed_fixpoint_block Γ source_defs ->
      typed_fixpoint_block Γ source_defs' ->
      All_def_type_c target_typing Γ' translated_defs ->
      All_def_body_c target_typing (fix_context translated_defs) Γ' translated_defs ->
      All_def_type_c target_typing Γ' translated_defs' ->
      All_def_body_c target_typing (fix_context translated_defs') Γ' translated_defs' ->
      conv_mfixpoint target_conv (eq_sort Σ') Γ' translated_defs translated_defs' ->
      (* Selected definition and compiled terms *)
      nth_error translated_defs member_index = Some selected_def ->
      compile_tFix Σ' translated_defs member_index = Some compiled_term ->
      compile_tFix Σ' translated_defs' member_index = Some compiled_term' ->
      target_typing Γ' compiled_term selected_def.(dtype) ->
      target_typing Γ' compiled_term' selected_def.(dtype) ->
      target_conv Γ' compiled_term compiled_term' selected_def.(dtype);

  (** Compiling a member before and after raising the block's declared
      types yields convertible terms at their common type. *)
  compilation_fixpoint_raising :
    forall Γ Γ' source_defs raised_source_defs translated_defs translated_raised_defs
        member_index translated_type compiled_term compiled_raised_term,
      use_cumulativity = true ->
      (* Translation of the context and the two versions of the block *)
      translate_context f Γ = Some Γ' ->
      translate_mfixpoint f source_defs = Some translated_defs ->
      translate_mfixpoint f raised_source_defs = Some translated_raised_defs ->
      (* Only explicit root lifts. Congruence handles convertible types. *)
      All2 (fun d raised => ∑ s,
        (raised = up_def s d) × wf_sort Σ' s ×
        leq_sort (global_ext_constraints Σ') d.(dsort) s)
        translated_defs translated_raised_defs ->
      (* Results of compiling the selected member *)
      compile_tFix Σ' translated_defs member_index = Some compiled_term ->
      compile_tFix Σ' translated_raised_defs member_index = Some compiled_raised_term ->
      target_typing Γ' compiled_term translated_type ->
      target_typing Γ' compiled_raised_term translated_type ->
      target_conv Γ' compiled_raised_term compiled_term translated_type;

  (** When the source fixpoint unfolds on a constructor, its compiled
      application through the structural argument is convertible to the translated body with compiled
      recursive calls substituted for the mutual definitions. *)
  compilation_fixpoint_unfolding :
    forall Γ Γ' source_defs translated_defs member_index source_arguments translated_arguments
        structural_position unfolded_body structural_argument structural_type
        source_type translated_type compiled_term selected_def compiled_recursive_calls,
      (* Translation of the context, block, application spine and recursive substitution *)
      translate_context f Γ = Some Γ' ->
      translate_mfixpoint f source_defs = Some translated_defs ->
      translate_spine f source_arguments = Some translated_arguments ->
      nth_error translated_defs member_index = Some selected_def ->
      compile_tFix Σ' translated_defs member_index = Some compiled_term ->
      translate_list f (fix_subst source_defs) = Some compiled_recursive_calls ->
      (* Premises of the source unfolding rule *)
      source_typing Γ (mkApps (tFix source_defs member_index) source_arguments) source_type ->
      unfold_fix source_defs member_index = Some (structural_position, unfolded_body) ->
      is_constructor structural_position (map aa_arg source_arguments) = true ->
      nth_error source_arguments structural_position = Some structural_argument ->
      source_typing Γ structural_argument.(aa_arg) structural_type ->
      is_relevant (fun _ => source_typing) Σ Γ structural_type ->
      (* Type of the translated application and its expected computation *)
      #|source_arguments| = S structural_position ->
      target_typing Γ' (mkApps compiled_term translated_arguments) translated_type ->
      target_conv Γ' (mkApps compiled_term translated_arguments)
        (mkApps (subst0 compiled_recursive_calls selected_def.(dbody)) translated_arguments)
        translated_type
}.

End FixpointRules.

Arguments FixpointCompilationSpecification cf gc_source gc_target compile_tFix Σ Σ' : clear implicits.
