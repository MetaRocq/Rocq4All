(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICTyping PCUICGuardSpecification PCUICAlwaysRejectGuard.
From MetaRocq.PCUIC.GuardCompilation Require Import PCUICGuardCompilation
  PCUICGuardCompilationSpecification PCUICGuardCompilationPreservation.
From MetaRocq.PCUIC.GuardCompilation.Instance Require Import PCUICGuardCompilationIdentityInstance PCUICGuardCompilationInclusionInstance.
From MetaRocq.PCUIC.ElimGuard Require PCUICFixElimGuard PCUICFixElimGuardCorrect.
Import PCUICEnvironment.

Module FixpointTranslationTests.
Definition binder := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition a_sort := Sort.type0.
Definition a_type := tSort a_sort.
Definition block body : mfixpoint :=
  [{| dname := binder; dtype := a_type; dbody := body; rarg := 0; dsort := a_sort |}].

(** Return the body to check that nested fixpoints are compiled first. *)
Definition inline_body (_ : global_env_ext) (defs : mfixpoint) (i : nat) : option term :=
  option_map dbody (nth_error defs i).

Definition test_env :=
  empty_ext (mk_global_env ContextSet.empty [] Retroknowledge.empty).

Example nested_fixpoint_in_annotation :
  translate_term inline_body test_env
    (tLambda binder a_sort a_sort a_type
      (tFix (block (tFix (block (tRel 1)) 0)) 0) (tRel 0)) =
  Some (tLambda binder a_sort a_sort a_type (tRel 1) (tRel 0)).
Proof. reflexivity. Qed.

Example failure_in_annotation :
  translate_term inline_body test_env
    (tLambda binder a_sort a_sort a_type (tFix (block a_type) 1) (tRel 0)) = None.
Proof. reflexivity. Qed.

Example cofixpoint_keeps_its_outer_constructor :
  translate_term inline_body test_env
    (tCoFix (block (tFix (block (tRel 0)) 0)) 0) =
  Some (tCoFix (block (tRel 0)) 0).
Proof. reflexivity. Qed.
End FixpointTranslationTests.

Module CompilationTests.
Definition older := (MPfile ["CompilationTests"], "older").
Definition newer := (MPfile ["CompilationTests"], "newer").
Definition declaration (ty : term) (body : option term) :=
  ConstantDecl {| cst_type := ty; cst_body := body;
    cst_universes := Monomorphic_ctx; cst_relevance := Relevant;
    cst_quot := None; cst_height := 7; cst_abbrev := true; cst_opaque := true |}.

(** Expose the number of already compiled declarations at every visit. *)
Definition prefix_size : guard_compiler :=
  fun Σ _ => Some (tRel #|Σ.1.(declarations)|).

Definition env (ds : global_declarations) :=
  mk_global_env ContextSet.empty ds Retroknowledge.empty.

Example fixpoint_callback_sees_translated_prefix :
  let body := tFix (FixpointTranslationTests.block (tRel 0)) 0 in
  let translate_tFix (Σ : global_env_ext) (_ : mfixpoint) (_ : nat) :=
    Some (tRel #|Σ.1.(declarations)|) in
  translate_program (translate_term translate_tFix)
    (env [(newer, declaration body (Some body));
          (older, declaration body None)], body) =
  Some (env [(newer, declaration (tRel 1) (Some (tRel 1)));
             (older, declaration (tRel 0) None)], tRel 2).
Proof. reflexivity. Qed.

Example dependency_order :
  translate_program prefix_size
    (env [(newer, declaration (tRel 9) (Some (tRel 9)));
          (older, declaration (tRel 9) None)], tRel 9) =
  Some (env [(newer, declaration (tRel 1) (Some (tRel 1)));
             (older, declaration (tRel 0) None)], tRel 2).
Proof. reflexivity. Qed.

Definition reject_rel (t : term) :=
  match t with tRel _ => None | _ => Some t end.

Example missing_body_is_preserved :
  let d := declaration (tSort Sort.type0) None in
  translate_global_decl reject_rel d = Some d.
Proof. reflexivity. Qed.

Example failed_body_aborts_environment :
  translate_global_env (fun _ => reject_rel)
    (env [(newer, declaration (tSort Sort.type0) None);
          (older, declaration (tSort Sort.type0) (Some (tRel 0)))]) = None.
Proof. reflexivity. Qed.

Example failed_constructor_index :
  translate_constructor_body reject_rel
    {| cstr_name := "ctor"; cstr_args := []; cstr_indices := [tRel 0];
       cstr_type := tSort Sort.type0; cstr_arity := 0 |} = None.
Proof. reflexivity. Qed.

Example failed_local_definition :
  translate_context reject_rel
    [vdef {| binder_name := nAnon; binder_relevance := Relevant |}
       Sort.type0 (tRel 0) (tSort Sort.type0)] = None.
Proof. reflexivity. Qed.
End CompilationTests.

Module InclusionTests.
#[local] Existing Instance always_reject_guard_correct.
#[local] Existing Instance PCUICFixElimGuardCorrect.elim_guard_checker_correct.
Local Abbreviation elim := PCUICFixElimGuard.elim_guard_checker.

Example reject_to_elim : GuardInclusion always_reject_guard elim.
Proof. intros kind Σ Γ defs rejected. contradiction. Qed.

Example identity_compiles_between_guards pc :
  GuardCompilationSpecification prop_checker_flags pc always_reject_guard elim
    (translate_term identity_tFix).
Proof. apply guard_inclusion_compilation; [exact reject_to_elim|reflexivity]. Qed.

Example local_identity_compiles_between_guards Σ :
  FixpointCompilationSpecification prop_checker_flags always_reject_guard elim
    identity_tFix Σ Σ.
Proof. exact (guard_inclusion_fixpoint_specification reject_to_elim (fun _ _ => eq_refl) Σ). Qed.

Example generic_identity_compiles_between_guards (pc : PositivityCriterion) {stable : @PositivityStable pc} :
  GuardCompilationSpecification prop_checker_flags pc always_reject_guard elim
    (translate_term identity_tFix).
Proof.
  apply compile_fixpoints_correct.
  - exact (compilation_environment (identity_compiles_between_guards pc)).
  - intros univs retro older newer prefix ambient defs index compiled _ result.
    exact result.
  - intros Σ Σ' _ _ translated _.
    rewrite translate_environment_identity in translated. injection translated as <-.
    exact (guard_inclusion_fixpoint_specification reject_to_elim (fun _ _ => eq_refl) Σ).
  - intros Σ _ Γ defs hguard. contradiction.
  - reflexivity.
  - reflexivity.
Qed.

Example generic_identity_relative_consistency (pc : PositivityCriterion) {stable : @PositivityStable pc} Σ :
  @wf_ext pc prop_checker_flags always_reject_guard Σ ->
  consistency prop_checker_flags elim Σ ->
  consistency prop_checker_flags always_reject_guard Σ.
Proof.
  intros wf_source consistent.
  apply (relative_consistency (generic_identity_compiles_between_guards pc) Σ wf_source).
  intros Σ' translated _.
  rewrite translate_environment_identity in translated. now injection translated as <-.
Qed.

End InclusionTests.


(** The entry theorem derives typing preservation from the local specification
    without requiring equations about compilation of malformed blocks. *)
Section GenericCompilationInterface.
Context {pc : PositivityCriterion} {cf : checker_flags}
  {gc_source gc_target : GuardChecker}
  {positivity_stable : @PositivityStable pc}
  {source_correct : @GuardCheckerCorrect cf gc_source}
  {target_correct : @GuardCheckerCorrect cf gc_target}.
Context (translate_tFix : global_env_ext -> mfixpoint -> nat -> option term).
Local Abbreviation compile := (translate_term translate_tFix).

Example generic_compilation_requires_local_specification :
  compilation_preserves_environment cf pc gc_source gc_target compile ->
  compile_tFix_prefix_coherent translate_tFix ->
  (forall Σ Σ', @wf_ext pc cf gc_source Σ -> @wf_ext pc cf gc_target Σ' ->
    translate_environment compile Σ = Some Σ' ->
    translated_declarations compile Σ Σ' ->
    FixpointCompilationSpecification cf gc_source gc_target translate_tFix Σ Σ') ->
  (forall Σ, @wf_ext pc cf gc_source Σ ->
    forall Γ mfix, @cofix_guard gc_source Σ Γ mfix -> False) ->
  (forall Σ mfix, @guard_obligations gc_source Σ mfix = []) ->
  (forall Σ mfix, @guard_obligations gc_target Σ mfix = []) ->
  GuardCompilationSpecification cf pc gc_source gc_target compile.
Proof.
  intros environment coherent local_spec reject_cofix source_empty target_empty.
  eapply compile_fixpoints_correct; eassumption.
Qed.

End GenericCompilationInterface.
