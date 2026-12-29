(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require PCUICComparisonPositivity.
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation PCUICPositivityDefault PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICStructuralGuardTests PCUICFixShape PCUICGuardCorrectProofs
  TemplateStructuralGuard TemplateLeanGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification TemplateDirectInductiveCorrectness
  TemplateConversionFoundations TemplateDirectCheckEliminations.
From MetaRocq.SetModel Require Import ReplayWitness ReplayObligations ModelLeanGuard SetTheory.
Import TemplateConversionContexts TemplateStaged.
Set Default Goal Selector "!".
Local Existing Instance sprop_checker_flags.

(** The erased function is constant on a two-constructor type. In one
    annotation the branch returns an element of [(fun _ : U => U) (f x)].
    This type is convertible to [U]. Its argument calls [f] on the original
    input, so abstracting the annotated branch cannot find a smaller field.
    Only the lambda and application codomain annotations contain the call. *)
Module LeanGuardBoundary.
Definition key : kername := (MPfile ["LeanGuard"], "Bit").
Definition ind := mkInd key 0.
Definition U := tInd ind g_inst [].
Definition u := tConstruct ind 0 g_inst [].
Definition ctor0 : constructor_body :=
  {| cstr_name := "lo"; cstr_args := []; cstr_indices := []; cstr_type := U; cstr_arity := 0 |}.
Definition ctor1 : constructor_body :=
  {| cstr_name := "hi"; cstr_args := []; cstr_indices := []; cstr_type := U; cstr_arity := 0 |}.
Definition unit_body : one_inductive_body :=
  {| ind_name := "Bit"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny; ind_ctors := [ctor0;ctor1];
     ind_projs := []; ind_relevance := Relevant |}.
Definition md := block_with unit_body.
Definition env := add_global_decl empty_global_env (key, InductiveDecl md).
Definition Σ := empty_ext env.
Definition ds := stage_completed (match trans_global_decls env.(declarations) with
  | Some l => l | None => [] end).
Definition arg := vass g_name g_sort U.
Definition pred : predicate term :=
  {| pparams := []; pindices := []; psort := g_sort; puinst := g_inst;
     pcontext := [arg]; preturn := U |}.
Definition result x :=
  tApp g_name g_sort (Sort.super g_sort) U (tSort g_sort)
    (tLambda g_name g_sort (Sort.super g_sort) U (tSort g_sort) U) x.
Definition hidden n := result (tApp g_name g_sort g_sort U U (tRel (S n)) (tRel n)).
Definition branch_at B :=
  tApp g_name g_sort g_sort U B (tLambda g_name g_sort g_sort U B u) u.
Definition info := mk_case_info ind 0 Relevant.
Definition fn := tProd g_name g_sort g_sort U U.
Definition member B : def sort term :=
  {| dname := g_name; dtype := fn; dsort := g_sort; rarg := 0;
     dbody := tLambda g_name g_sort g_sort U U
       (tCase info pred (tRel 0) [mk_branch [] (branch_at B); mk_branch [] u]) |}.
Definition bad := [member (hidden 1)].
Definition good := [member U].
Definition accepts mf := @template_recursive_guard lean_template_guard
   Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false [] (map template_erased_definition mf).
(** The only difference is in the codomain annotations of the
    application and its lambda. Both are erased by translation. *)
Lemma same_input : map template_erased_definition bad = map template_erased_definition good.
Proof. reflexivity. Qed.

Example decisions :
  accepts bad = true /\ accepts good = true /\
  GuardDef.structural_guard Fix env bad = true /\
  wf_fixpoint_gen (lookup_env env) bad = true /\
  FixShape.fix_obligations env bad = None /\
  match FixShape.fix_obligations env good with Some _ => True | _ => False end.
Proof. vm_compute. repeat split. Qed.

Section Typed.
Context {cf : checker_flags} {gc : GuardChecker}.
Local Abbreviation prefix := (empty_ext empty_global_env).
Local Lemma admissible cd : cd.(cstr_type) = U -> cd.(cstr_args) = [] ->
  cd.(cstr_indices) = [] -> cd.(cstr_arity) = 0 ->
  on_constructor (lift_typing typing) prefix key md 0 unit_body [] cd [].
Proof.
  destruct cd as [name args indices ty ar]. cbn. intros -> -> -> ->.
  constructor; try reflexivity.
  - split; [exact tt|]. exists g_sort. split.
    + apply (ReplayObligations.check_sound _ 2); [constructor|vm_compute; reflexivity].
    + constructor. split; [exact I|reflexivity].
  - constructor.
Qed.

Local Lemma block_wf : on_inductive (lift_typing typing) prefix key md.
Proof.
  refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
  - constructor; [|constructor]. refine {| ind_cunivs := [[];[]] |}.
    + reflexivity.
    + reflexivity.
    + split; [exact tt|]. exists (Sort.super g_sort). split.
      * apply type_Sort; [constructor|apply wf_sort_type0].
      * constructor. split; reflexivity.
    + constructor; [apply admissible; reflexivity|].
      constructor; [apply admissible; reflexivity|constructor].
    + exact tt.
    + split; constructor; try (left; reflexivity); try reflexivity.
      repeat constructor.
    + reflexivity.
  - constructor.
  - reflexivity.
  - reflexivity.
  - constructor.
  - exact (bodies_sorts_uniform_singleton _).
  - reflexivity.
  - right. constructor; [|constructor].
    constructor; [apply cpc_outer_conclusion; constructor|].
    constructor; [apply cpc_outer_conclusion; constructor|constructor].
  - repeat constructor.
Qed.
Local Lemma empty_universes : on_global_univs ContextSet.empty.
Proof.
 repeat split.
 - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
 - intros x member. unfold global_levels in member. cbn in member.
   apply LevelSet.singleton_spec in member. subst x. reflexivity.
 - exists {|valuation_mono:=fun _=>xH;valuation_poly:=fun _=>0|}.
   intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
Qed.
Lemma empty_udecl : on_udecl ContextSet.empty Monomorphic_ctx.
Proof.
 repeat split.
 - intros x member. exfalso. now apply LevelSet.empty_spec in member.
 - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
 - exists {|valuation_mono:=fun _=>xH;valuation_poly:=fun _=>0|}.
   intros x member. apply UnivConstraintSet.union_spec in member.
   destruct member as[member|member];exfalso;now apply UnivConstraintSet.empty_spec in member.
Qed.
Lemma environment_wf : wf Σ.
Proof.
  split; [exact (box empty_universes)|].
  constructor; [constructor|]. constructor; [constructor|exact empty_udecl|exact block_wf].
Qed.

Local Abbreviation body_ctx := (fix_context bad ,, arg).
Lemma fix_wf : wf_local Σ (fix_context bad).
Proof.
  change (wf_local Σ [vass g_name g_sort fn]).
  constructor; [constructor|]. apply ReplayObligations.checked_binder; [reflexivity|].
  apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
Qed.

Lemma wf_body : wf_local Σ body_ctx.
Proof.
  constructor; [exact fix_wf|]. apply ReplayObligations.checked_binder; [reflexivity|].
  apply (ReplayObligations.check_sound Σ 2); [exact fix_wf|vm_compute; reflexivity].
Qed.

Lemma hidden_branch :
  Σ ⨾ body_ctx ⊢ branch_at (hidden 1) : U.
Proof.
  have w := wf_body.
  have w' : wf_local Σ (body_ctx ,, arg).
  { constructor; [exact w|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity]. }
  have e : (hidden 1){0 := u} = hidden 0 by reflexivity.
  apply (type_Conv _ _ _ (hidden 0) _ g_sort).
  - rw -e. apply (type_App _ _ _ g_name U (hidden 1) g_sort g_sort).
    + apply ReplayObligations.checked_binder; [reflexivity|].
      apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 6); [exact w'|vm_compute; reflexivity].
    + apply type_Lambda.
      * apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ 6); [exact w'|vm_compute; reflexivity].
      * apply ReplayObligations.beta_target_sound; [exact w'|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
  - refine (ReplayObligations.beta_result_sound Σ _ (hidden 0) U g_sort w _).2.
    vm_compute. reflexivity.
Qed.

Lemma case_typed B (arm : Σ ⨾ body_ctx ⊢ branch_at B : U) :
  Σ ⨾ body_ctx ⊢ tCase info pred (tRel 0)
    [mk_branch [] (branch_at B); mk_branch [] u] : U.
Proof.
  have w := wf_body.
  have ext : wf_local Σ (body_ctx ,, arg).
  { constructor; [exact w|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity]. }
  have ctx : case_predicate_context ind md unit_body pred = [arg]
    by (apply eqb_eq; vm_compute; reflexivity).
  apply (type_Conv _ _ _ (case_type (case_predicate_context ind md unit_body pred)
    pred [] (tRel 0)) _ g_sort).
  - apply (type_Case Σ body_ctx info pred (tRel 0) [mk_branch [] (branch_at B); mk_branch [] u] [] g_sort md unit_body).
    + split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
    + rw ctx. apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
    + constructor; try reflexivity.
      * split; [reflexivity|constructor; [reflexivity|constructor]].
      * rw ctx. exact (wf_local_c_of_wf_local ext).
      * vm_compute. repeat constructor.
      * constructor.
    + constructor; [repeat constructor|].
      constructor; [|constructor; [|constructor]].
      * split; [constructor|]. cbn zeta.
        match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
          have e : case_branch_type i m d p b mot k cd = ([],result u)
            by (apply eqb_eq;vm_compute; reflexivity) end.
        rw e. split; [exact (wf_local_c_of_wf_local w)|]. split.
        -- apply (type_Conv _ _ _ U _ g_sort); [exact arm| |].
           ++ apply (ReplayObligations.check_sound Σ 6); [exact w|vm_compute; reflexivity].
           ++ apply conv_Sym. refine (ReplayObligations.beta_result_sound Σ _ (result u) U g_sort w _).2.
              vm_compute. reflexivity.
        -- apply (ReplayObligations.check_sound Σ 6); [exact w|vm_compute; reflexivity].
      * split; [constructor|]. cbn zeta.
        match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
          have e : case_branch_type i m d p b mot k cd = ([],result (tConstruct ind 1 g_inst []))
            by (apply eqb_eq;vm_compute; reflexivity) end.
        rw e. split; [exact (wf_local_c_of_wf_local w)|]. split.
        -- apply ReplayObligations.beta_target_sound; [exact w|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ 6); [exact w|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 6); [exact w|vm_compute; reflexivity].
  - apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
  - rw ctx. refine (ReplayObligations.beta_result_sound Σ _ (result (tRel 0)) U g_sort w _).2.
    vm_compute. reflexivity.
Qed.

Lemma types : All (on_def_type (lift_typing1 (typing Σ)) []) bad.
Proof.
  apply All_def_type_of_c. econstructor 2 with (s:=g_sort); [repeat constructor| |constructor].
  apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
Qed.

Local Lemma body_of B (arm : Σ ⨾ body_ctx ⊢ branch_at B : U) :
  All_def_body_c (typing Σ) (fix_context [member B]) [] [member B].
Proof.
  econstructor 2 with (s:=g_sort); [repeat constructor| | |constructor].
  - change (Σ ⨾ fix_context bad ⊢ (member B).(dbody) : fn).
    apply type_Lambda.
    + apply ReplayObligations.checked_binder; [reflexivity|].
      apply (ReplayObligations.check_sound Σ 2); [exact fix_wf|vm_compute; reflexivity].
    + apply (ReplayObligations.check_sound Σ 2); [exact wf_body|vm_compute; reflexivity].
    + exact (case_typed B arm).
  - apply (ReplayObligations.check_sound Σ 4); [exact fix_wf|vm_compute; reflexivity].
Qed.

Lemma bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context bad) []) bad.
Proof. exact (All_def_body_of_c (body_of _ hidden_branch)). Qed.

Lemma canonical_bodies :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context good) []) good.
Proof.
  apply All_def_body_of_c. apply body_of.
  apply (ReplayObligations.check_sound Σ 5); [exact wf_body|vm_compute; reflexivity].
Qed.

Lemma translated : staged_declarations_translation Σ.1.(declarations) ds.
Proof.
  unfold ds. generalize (staged_translation_completed env.(declarations)).
  destruct (trans_global_decls _) eqn:h; [intro step; exact (step _ eq_refl)|].
  vm_compute in h. discriminate.
Qed.

Lemma impossible (mismatch : guard_obligations Σ bad = [FixShape.annotation_mismatch]) :
  ~ ∥ All (on_obligation (typing Σ) []) (guard_obligations Σ bad) ∥.
Proof.
  rw mismatch. intros [obs]. inversion obs as [|? ? [body _] _].
  exact (typing_annotation_mismatch body).
Qed.

Theorem spec_fails (mismatch : guard_obligations Σ bad = [FixShape.annotation_mismatch]) :
  ~ direct_recursive_guard_strong (Σ := Σ)
    (@template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  intro spec. apply (impossible mismatch).
  exact (proj2 (proj2 (spec false [] bad localenv_nil types bodies (proj1 decisions)))).
Qed.

Theorem obligation_law_fails {pc : PositivityCriterion} {pst : PositivityStable}
    (mismatch : guard_obligations Σ bad = [FixShape.annotation_mismatch]) :
  ~ @TemplateGuardObligations cf gc pc pst lean_template_guard.
Proof.
  intros [ob]. apply (impossible mismatch).
  apply (ob Σ ds [] bad translated localenv_nil types bodies).
  vm_compute. reflexivity.
Qed.
(** No decision on erased syntax can accept this ordinary constant
    function and guarantee the obligations of every annotation. *)
Theorem erased_obstruction (mismatch : guard_obligations Σ bad = [FixShape.annotation_mismatch])
    (test : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) :
  direct_recursive_guard_strong (Σ := Σ) test ->
  test false [] (map template_erased_definition good) = false.
Proof.
  intros spec. rw -same_input.
  destruct (test false [] (map template_erased_definition bad)) eqn:h; [|reflexivity].
  exfalso. apply (impossible mismatch).
  exact (proj2 (proj2 (spec false [] bad localenv_nil types bodies h))).
Qed.

(** The same erased input does have a well-typed representative. *)
Lemma canonical_typed
    (guarded : fix_guard Σ [] good)
    (obs : ReplayObligations.pending Σ [] (guard_obligations Σ good) = [])
    (depth : guard_depth Σ (member U) = 1) :
  Σ ⨾ [] ⊢ tFix good 0 : fn.
Proof.
  apply (type_Fix Σ [] good 0 (member U)).
  - constructor.
  - exact guarded.
  - reflexivity.
  - econstructor 2 with (s:=g_sort); [repeat constructor| |constructor].
    apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
  - exact (All_def_body_c_of canonical_bodies).
  - vm_compute. reflexivity.
  - apply (ReplayObligations.complete_pending Σ); [constructor|rw obs; constructor].
  - unfold domain_obligations, domain_obligations_at.
    change good with [member U]. cbn [flat_map]. rw depth.
    match goal with |- All _ ?l0 =>
      let l := eval vm_compute in l0 in
      change (All (fun ob => Σ ⨾ [] ,,, fix_context good ,,, ob_ctx ob ⊢ ob_term ob : ob_type ob) l) end.
    repeat (constructor;
      [first
        [apply (ReplayObligations.check_sound Σ 6);
           [first [exact fix_wf|exact wf_body]|vm_compute; reflexivity]
        |apply case_typed; apply (ReplayObligations.check_sound Σ 5);
           [exact wf_body|vm_compute; reflexivity]]|]).
    constructor.
Qed.
End Typed.

(** The former certificate required obligations for every annotation. *)
Inductive exact_annotation_certificate {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop : Prop :=
| certify_exact_annotations {cf : checker_flags} {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf gc}
    {tgco : @TemplateGuardCorrespondence cf gc (@pcuic_positivity_criterion cf gc) (@PCUICComparisonPositivity.comparison_positivity_stable cf gc gcc) tgc}
    {tgob : @TemplateGuardObligations cf gc (@pcuic_positivity_criterion cf gc) (@PCUICComparisonPositivity.comparison_positivity_stable cf gc gcc) tgc} :
    sprop = @use_sprop cf -> @direct_kernel_assumptions cf gc (@pcuic_positivity_criterion cf gc) (@PCUICComparisonPositivity.comparison_positivity_stable cf gc gcc) ->
    @exact_annotation_certificate gc tgc sprop.

(** The certificate quantifies existentially over checker flags. The
    counterexample uses only data in Type, so it rules out either choice. *)
Theorem certificate_fails {gc : GuardChecker}
    (mismatch : guard_obligations Σ bad = [FixShape.annotation_mismatch]) sprop :
  ~ @exact_annotation_certificate gc lean_template_guard sprop.
Proof.
  intros [cf gcc tgco tgob flag assumptions].
  exact (@obligation_law_fails cf gc _ _ mismatch tgob).
Qed.

(** A rejected annotation does not rule out a typed representative of
    the same erased input. Use the same representative for every member. *)
Lemma canonical_witness {cf : checker_flags} {gc : GuardChecker}
    (typed : Σ ⨾ [] ⊢ tFix good 0 : fn) mf :
  map template_erased_definition mf = map template_erased_definition good ->
  ReplayWitness.representative (Σ := Σ) [] false mf.
Proof.
  intro erased. apply sq. exists good. split; [now symmetry|].
  intros [|[|n]] d sel; try discriminate. injection sel as <-.
  exact typed.
Qed.

Definition local_guard := @template_recursive_guard lean_template_guard
  Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds.

Lemma canonical_at {cf : checker_flags} {gc : GuardChecker}
    (typed : Σ ⨾ [] ⊢ tFix good 0 : fn) :
  ReplayWitness.witness_at (Σ := Σ) local_guard [] false (map template_erased_definition good).
Proof.
  intros mf erased _ _ _ _. exact (canonical_witness typed mf erased).
Qed.

Module Replay (Z : IZFU) (C : ChoiceOp Z).
Module R := ModelLeanGuard.ModelLeanGuard Z C.
Local Instance gc : GuardChecker := R.replay_guard (R.bounded_stages R.completed_stage).

Lemma mismatch : guard_obligations Σ bad = [FixShape.annotation_mismatch].
Proof. vm_compute. reflexivity. Qed.

Theorem replay_certificate_false sprop :
  ~ @exact_annotation_certificate gc lean_template_guard sprop.
Proof. exact (certificate_fails mismatch sprop). Qed.

Theorem replay_spec_false :
  ~ direct_recursive_guard_strong (Σ := Σ)
    (@template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof. exact (spec_fails mismatch). Qed.

Theorem requirements_false : ~ R.stage_requirements R.completed_stage Σ ds.
Proof.
  intro h. apply replay_spec_false.
  apply (proj2 (R.lean_guard_spec_iff R.completed_stage Σ ds eq_refl)). exact h.
Qed.

Theorem typed_boundary :
  ∥ wf Σ ∥ /\ ∥ staged_declarations_translation Σ.1.(declarations) ds ∥ /\
  ∥ All (on_def_type (lift_typing1 (typing Σ)) []) bad ∥ /\
  ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context bad) []) bad ∥ /\
  accepts bad = true /\ fix_guard Σ [] bad /\ wf_fixpoint Σ bad /\
  ~ ∥ All (on_obligation (typing Σ) []) (guard_obligations Σ bad) ∥.
Proof.
  split; [exact (sq environment_wf)|]. split; [exact (sq translated)|].
  split; [exact (sq types)|]. split; [exact (sq bodies)|].
  split; [exact (proj1 decisions)|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|exact (impossible mismatch)].
Qed.
Theorem typed_representative : Σ ⨾ [] ⊢ tFix good 0 : fn.
Proof. apply canonical_typed; vm_compute; reflexivity. Qed.
(** The representative covers every annotated version of this input,
    including the one with the untypable structural obligation. *)
Theorem input_witness mf :
  map template_erased_definition mf = map template_erased_definition good ->
  ReplayWitness.representative (Σ := Σ) [] false mf.
Proof. exact (canonical_witness typed_representative mf). Qed.

Example repaired : ReplayWitness.representative (Σ := Σ) [] false bad.
Proof. exact (input_witness bad same_input). Qed.
Example replay_at_input :
  ReplayWitness.witness_at (Σ := Σ) local_guard [] false (map template_erased_definition good).
Proof. exact (canonical_at typed_representative). Qed.
End Replay.

Module Structural.
Local Existing Instance structural_guard_checker.
Theorem structural_spec_false :
  ~ direct_recursive_guard_strong (Σ := Σ)
    (@template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof. apply spec_fails. vm_compute. reflexivity. Qed.

Theorem structural_certificate_false sprop :
  ~ @exact_annotation_certificate structural_guard_checker lean_template_guard sprop.
Proof. apply certificate_fails. vm_compute. reflexivity. Qed.

Theorem structural_at_input {cf : checker_flags} :
  @ReplayWitness.witness_at cf structural_guard_checker Σ local_guard [] false
    (map template_erased_definition good).
Proof.
  apply canonical_at. apply canonical_typed.
  - apply structural_guard_spec. vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
End Structural.
End LeanGuardBoundary.
