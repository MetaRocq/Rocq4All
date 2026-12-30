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
    let translate := compile Σ' in
    ∑ Γ' t' T',
        translate_context translate Γ = Some Γ'
      × translate t = Some t'
      × translate T = Some T'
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

(** * Local specification of a fixpoint compiler *)

Section FixpointSyntax.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
  (Σ : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ).

Definition lift_mfixpoint n k (translated_mfix : mfixpoint) :=
  map (map_def (lift n k) (lift n (#|translated_mfix| + k))) translated_mfix.

(** The structural lemmas for arbitrary syntax use [raw_tFix_lift] and
    [raw_tFix_subst]. These quantify over malformed inputs too. At a typed
    fixpoint use the two stability fields of [FixpointCompilationSpecification]
    below, which give the encoder access to the original guarded block. *)
Definition raw_tFix_lift : Type :=
  forall translated_mfix focus t n k,
    translate_tFix Σ translated_mfix focus = Some t ->
    translate_tFix Σ (lift_mfixpoint n k translated_mfix) focus = Some (lift n k t).

Definition subst_mfixpoint translated_substitution k (translated_mfix : mfixpoint) :=
  map (map_def (subst translated_substitution k)
    (subst translated_substitution (#|translated_mfix| + k))) translated_mfix.

Definition raw_tFix_subst : Type :=
  forall translated_mfix focus t source_substitution translated_substitution k,
    translate_list translate source_substitution = Some translated_substitution ->
    translate_tFix Σ translated_mfix focus = Some t ->
    translate_tFix Σ (subst_mfixpoint translated_substitution k translated_mfix) focus = Some (subst translated_substitution k t).

Definition instance_mfixpoint universe_instance (translated_mfix : mfixpoint) :=
  map (map_def_su (subst_instance_sort universe_instance)
    (subst_instance_constr universe_instance) (subst_instance_constr universe_instance)) translated_mfix.

Definition compile_tFix_instance : Type :=
  forall translated_mfix focus t universe_instance,
    translate_tFix Σ translated_mfix focus = Some t ->
    translate_tFix Σ (instance_mfixpoint universe_instance translated_mfix) focus = Some (subst_instance_constr universe_instance t).

End FixpointSyntax.

(** The ambient declaration list extends the local list without shadowing earlier
    names. A declaration's local universe extension can differ from that
    of the final program. *)
Definition compile_tFix_prefix_coherent
    (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term) : Prop :=
  forall univs retro older newer prefix_univs ambient_univs mfix focus translated,
    NoDup (map fst (newer ++ older)) ->
    translate_tFix (mk_global_env univs older retro, prefix_univs) mfix focus = Some translated ->
    translate_tFix (mk_global_env univs (newer ++ older) retro, ambient_univs) mfix focus =
      Some translated.

(** Reuse the per-member guarantee when proving typing and unfolding. *)
Definition typed_translated_members {cf : checker_flags} {gc_target : GuardChecker}
    (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term)
    (Σ' : global_env_ext) (Γ' : context) (translated_mfix : mfixpoint) : Type :=
  Alli (fun focus selected_def =>
    ∑ t,
        (translate_tFix Σ' translated_mfix focus = Some t)
      × @typing cf gc_target Σ' Γ' t selected_def.(dtype)) 0 translated_mfix.

Section FixpointRules.
Context {cf : checker_flags} {gc_source gc_target : GuardChecker}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Context (Σ Σ' : global_env_ext).
Local Abbreviation translate := (translate_term translate_tFix Σ').
Local Abbreviation source_typing := (@typing cf gc_source Σ).
Local Abbreviation target_typing := (@typing cf gc_target Σ').
Local Abbreviation target_conv := (@convSpec0 cf gc_target (@typing cf gc_target) Σ').

(** Source declarations and guard evidence shared by all members.
    The member lookup and any separate [guard_obligations] are omitted. *)
Record typed_fixpoint_block (Γ : context) (mfix : mfixpoint) : Type := {
  typed_fixpoint_block_context : All_local_env (lift_typing1 source_typing) Γ;
  typed_fixpoint_block_guard : @fix_guard gc_source Σ Γ mfix;
  typed_fixpoint_block_types : All_def_type_c source_typing Γ mfix;
  typed_fixpoint_block_bodies : All_def_body_c source_typing (fix_context mfix) Γ mfix;
  typed_fixpoint_block_shape : wf_fixpoint Σ mfix
}.

(** The translated declarations type-check in the target context. The
    target guard need not accept the block itself. *)
Record translated_fixpoint_block (Γ' : context) (translated_mfix : mfixpoint) : Type := {
  translated_block_context : All_local_env (lift_typing1 target_typing) Γ';
  translated_block_types : All_def_type_c target_typing Γ' translated_mfix;
  translated_block_bodies : All_def_body_c target_typing (fix_context translated_mfix) Γ' translated_mfix
}.

(** De Bruijn lifting commutes with compilation of a block obtained
    from a well-typed source fixpoint. *)
Definition FixpointCompilationIsStableUnderLift : Type :=
  forall Γ mfix translated_mfix focus t n k,
    (* Source typing and guard, and translation of the block *)
    typed_fixpoint_block Γ mfix ->
    translate_mfixpoint translate mfix = Some translated_mfix ->
    (* Compilation before and after the lift *)
    translate_tFix Σ' translated_mfix focus = Some t ->
    translate_tFix Σ' (lift_mfixpoint n k translated_mfix) focus =
      Some (lift n k t).

(** Substitution commutes with compilation on the same domain. *)
Definition FixpointCompilationIsStableUnderSubstitution : Type :=
  forall Γ mfix translated_mfix focus t
      source_substitution translated_substitution k,
    (* Source typing and guard, and translation of the block and substitution *)
    typed_fixpoint_block Γ mfix ->
    translate_mfixpoint translate mfix = Some translated_mfix ->
    translate_list translate source_substitution = Some translated_substitution ->
    (* Compilation before and after substitution *)
    translate_tFix Σ' translated_mfix focus = Some t ->
    translate_tFix Σ' (subst_mfixpoint translated_substitution k translated_mfix)
      focus = Some (subst translated_substitution k t).

(** Universe instantiation commutes with every successful compilation. *)
Definition FixpointCompilationIsStableUnderInstance : Type :=
  compile_tFix_instance translate_tFix Σ'.

(** If the source block satisfies the fixpoint typing rule and the
    translated definitions type-check, compilation succeeds for each
    member. Its result has the translated type of that member. *)
Definition FixpointCompilationPreservesTyping : Type :=
  forall Γ Γ' mfix translated_mfix,
    (* Translation of the context and mutual block *)
    translate_context translate Γ = Some Γ' ->
    translate_mfixpoint translate mfix = Some translated_mfix ->
    (* Source typing and translated definition premises *)
    typed_fixpoint_block Γ mfix ->
    translated_fixpoint_block Γ' translated_mfix ->
    @typed_translated_members cf gc_target translate_tFix Σ' Γ' translated_mfix.

(** If the translated blocks are convertible definition by definition,
    compiling the same member of both blocks yields convertible terms. *)
Definition FixpointCompilationPreservesCongruence : Type :=
  forall Γ Γ' mfix mfix' translated_mfix translated_mfix'
      focus selected_def t t',
    (* Translation of the context and both blocks *)
    translate_context translate Γ = Some Γ' ->
    translate_mfixpoint translate mfix = Some translated_mfix ->
    translate_mfixpoint translate mfix' = Some translated_mfix' ->
    (* Typed source blocks and comparison of the translated definitions *)
    typed_fixpoint_block Γ mfix ->
    typed_fixpoint_block Γ mfix' ->
    translated_fixpoint_block Γ' translated_mfix ->
    translated_fixpoint_block Γ' translated_mfix' ->
    conv_mfixpoint target_conv (eq_sort Σ') Γ' translated_mfix translated_mfix' ->
    (* Selected definition and translated terms *)
    nth_error translated_mfix focus = Some selected_def ->
    translate_tFix Σ' translated_mfix focus = Some t ->
    translate_tFix Σ' translated_mfix' focus = Some t' ->
    target_typing Γ' t selected_def.(dtype) ->
    target_typing Γ' t' selected_def.(dtype) ->
    target_conv Γ' t t' selected_def.(dtype).

(** Compiling a member before and after raising the block's declared
    types yields convertible terms at their common type. *)
Definition FixpointCompilationPreservesRaising : Type :=
  forall Γ Γ' mfix raised_mfix translated_mfix translated_raised_mfix
      focus translated_type t raised_t,
    use_cumulativity = true ->
    (* Translation of the context and the two versions of the block *)
    translate_context translate Γ = Some Γ' ->
    translate_mfixpoint translate mfix = Some translated_mfix ->
    translate_mfixpoint translate raised_mfix = Some translated_raised_mfix ->
    (* Only explicit root lifts. Congruence handles convertible types. *)
    All2 (fun d raised => ∑ s,
      (raised = up_def s d) × wf_sort Σ' s ×
      leq_sort (global_ext_constraints Σ') d.(dsort) s)
      translated_mfix translated_raised_mfix ->
    (* Results of compiling the selected member *)
    translate_tFix Σ' translated_mfix focus = Some t ->
    translate_tFix Σ' translated_raised_mfix focus = Some raised_t ->
    target_typing Γ' t translated_type ->
    target_typing Γ' raised_t translated_type ->
    target_conv Γ' raised_t t translated_type.

(** When the source fixpoint unfolds on a constructor, its translated
    application through the structural argument is convertible to the
    translated body after substituting the translated recursive calls. *)
Definition FixpointCompilationPreservesUnfolding : Type :=
  forall Γ Γ' mfix translated_mfix focus source_arguments translated_arguments
      structural_position unfolded_body structural_argument structural_type
      source_type translated_type t selected_def translated_recursive_calls,
    (* Translation of the context, block, application spine and recursive substitution *)
    translate_context translate Γ = Some Γ' ->
    translate_mfixpoint translate mfix = Some translated_mfix ->
    typed_fixpoint_block Γ mfix ->
    translated_fixpoint_block Γ' translated_mfix ->
    @typed_translated_members cf gc_target translate_tFix Σ' Γ' translated_mfix ->
    translate_spine translate source_arguments = Some translated_arguments ->
    nth_error translated_mfix focus = Some selected_def ->
    translate_tFix Σ' translated_mfix focus = Some t ->
    translate_list translate (fix_subst mfix) = Some translated_recursive_calls ->
    (* Premises of the source unfolding rule *)
    source_typing Γ (mkApps (tFix mfix focus) source_arguments) source_type ->
    unfold_fix mfix focus = Some (structural_position, unfolded_body) ->
    is_constructor structural_position (map aa_arg source_arguments) = true ->
    nth_error source_arguments structural_position = Some structural_argument ->
    source_typing Γ structural_argument.(aa_arg) structural_type ->
    is_relevant (fun _ => source_typing) Σ Γ structural_type ->
    (* Type of the translated application and its expected computation *)
    #|source_arguments| = S structural_position ->
    target_typing Γ' (mkApps t translated_arguments) translated_type ->
    target_conv Γ' (mkApps t translated_arguments)
      (mkApps (subst0 translated_recursive_calls selected_def.(dbody)) translated_arguments)
      translated_type.

(** Local obligations for proving that fixpoint compilation preserves
    typing and conversion in the translated environment. *)
Record FixpointCompilationSpecification : Type := {
  compilation_fixpoint_lift : FixpointCompilationIsStableUnderLift;
  compilation_fixpoint_substitution : FixpointCompilationIsStableUnderSubstitution;
  compilation_fixpoint_instance : FixpointCompilationIsStableUnderInstance;
  compilation_fixpoint_typing : FixpointCompilationPreservesTyping;
  compilation_fixpoint_congruence : FixpointCompilationPreservesCongruence;
  compilation_fixpoint_raising : FixpointCompilationPreservesRaising;
  compilation_fixpoint_unfolding : FixpointCompilationPreservesUnfolding
}.

End FixpointRules.

Arguments FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ' : clear implicits.
