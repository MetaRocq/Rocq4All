(* Distributed under the terms of the MIT license. *)
(** The nested test accepts a typed helper application that is outside
    the recursor shape required by the current PCUIC guard. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAstUtils
  PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICStructuralGuardTests PCUICFixShape PCUICGuardCorrectProofs
  TemplateStructuralGuard TemplateNestedStructuralGuard TemplateNestedStructuralGuardTyping
  TemplateDirectListGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateRecursiveWellformed TemplateDirectCheckEliminations.
Import TemplateConversionContexts TemplateStaged.
Set Default Goal Selector "!".
Local Existing Instance sprop_checker_flags.
Local Existing Instance structural_guard_checker.

Module NestedBoundary.
Local Definition empty_kn : kername := (MPfile ["StructuralGuard"], "Empty").
Local Definition empty_inductive name s rel : one_inductive_body :=
  {| ind_name := name; ind_indices := []; ind_sort := s; ind_type := tSort s;
     ind_type_sort := Sort.super s; ind_kelim := Some IntoAny; ind_ctors := [];
     ind_projs := []; ind_relevance := rel |}.
Local Definition empty_body := empty_inductive "Empty" g_sort Relevant.
Local Definition env :=
  add_global_decl empty_global_env (empty_kn, InductiveDecl (block_with empty_body)).
Local Definition Σ := empty_ext env.
Local Definition empty_ind := mkInd empty_kn 0.
Local Definition empty_ty := tInd empty_ind g_inst [].
Local Definition empty_field := vass g_name g_sort empty_ty.
Local Definition result_pred r s : predicate term :=
  {| pparams := []; pindices := []; psort := s; puinst := g_inst;
     pcontext := [empty_field]; preturn := r |}.
Local Definition empty_match rel r s :=
  tCase (mk_case_info empty_ind 0 rel) (result_pred r s) (tRel 0) [].
Local Definition result_type r s :=
  case_type [empty_field] (result_pred r s) [] (tRel 0).
Local Lemma empty_declared : declared_inductive Σ empty_ind (block_with empty_body) empty_body.
Proof. split; [unfold declared_minductive; cbn; auto|reflexivity]. Qed.

Local Lemma empty_sorted Γ : wf_local Σ Γ -> Σ ⨾ Γ ⊢ empty_ty : tSort g_sort.
Proof.
  intro local.
  assert (inst : (empty_body.(ind_sort)@[g_inst]) = g_sort).
  { apply closedu_subst_instance_univ. vm_compute. reflexivity. }
  rewrite <- inst.
  exact (type_Ind Σ Γ empty_ind g_inst [] _ _ (wf_local_c_of_wf_local local) empty_declared eq_refl (ctx_inst_nil _ _)).
Qed.

Local Lemma empty_binder Γ : wf_local Σ Γ -> lift_typing1 (typing Σ) Γ (j_vass_s g_name empty_ty g_sort).
Proof.
  intro local. split; [exact tt|].
  exists g_sort. split; [exact (empty_sorted Γ local)|constructor; split; reflexivity].
Qed.

Local Lemma push_empty Γ : wf_local Σ Γ -> wf_local Σ (Γ ,, empty_field).
Proof. intro local. constructor; [exact local|exact (empty_binder Γ local)]. Qed.

Local Lemma empty_rel Γ : wf_local Σ Γ -> Σ ⨾ (Γ ,, empty_field) ⊢ tRel 0 : empty_ty.
Proof.
  intro local. exact (type_Rel Σ (Γ ,, empty_field) 0 empty_field
    (wf_local_c_of_wf_local (push_empty Γ local)) eq_refl).
Qed.

Local Lemma sorted_result Γ r s :
  (forall Δ, wf_local Σ Δ -> Σ ⨾ Δ ⊢ r : tSort s) ->
  wf_sort Σ s -> wf_local Σ Γ ->
  Σ ⨾ (Γ ,, empty_field) ⊢ result_type r s : tSort s.
Proof.
  intros sorted sort_wf local.
  change (Σ ⨾ (Γ ,, empty_field) ⊢
    tApp g_name g_sort (Sort.super s) empty_ty (tSort s)
      (tLambda g_name g_sort (Sort.super s) empty_ty (tSort s) r) (tRel 0) : tSort s).
  apply (type_App Σ _ _ g_name empty_ty (tSort s) g_sort (Sort.super s)).
  - exact (empty_binder _ (push_empty Γ local)).
  - apply type_Sort; [apply wf_local_c_of_wf_local; now apply push_empty, push_empty|exact sort_wf].
  - apply type_Lambda.
    + exact (empty_binder _ (push_empty Γ local)).
    + apply type_Sort; [apply wf_local_c_of_wf_local; now apply push_empty, push_empty|exact sort_wf].
    + apply sorted. now apply push_empty, push_empty.
  - now apply empty_rel.
Qed.

Local Lemma empty_case_context r s :
  case_predicate_context empty_ind (block_with empty_body) empty_body (result_pred r s) = [empty_field].
Proof.
  change ([vass g_name (subst_instance_sort g_inst g_sort) empty_ty] = [empty_field]).
  rewrite closedu_subst_instance_univ by (vm_compute; reflexivity).
  reflexivity.
Qed.

Local Lemma empty_match_typed Γ rel r s :
  (forall Δ, wf_local Σ Δ -> Σ ⨾ Δ ⊢ r : tSort s) ->
  wf_sort Σ s -> isSortRel s rel -> wf_local Σ Γ ->
  Σ ⨾ (Γ ,, empty_field) ⊢ empty_match rel r s : result_type r s.
Proof.
  intros sorted sort_wf relevance local.
  unfold empty_match, result_type.
  rewrite <- (empty_case_context r s).
  eapply (type_Case Σ _ (mk_case_info empty_ind 0 rel) (result_pred r s)
    (tRel 0) [] [] s (block_with empty_body) empty_body).
  - exact empty_declared.
  - apply sorted.
    rewrite empty_case_context.
    change (wf_local Σ ((Γ ,, empty_field) ,, empty_field)).
    now apply push_empty, push_empty.
  - now apply empty_rel.
  - constructor.
    + reflexivity.
    + split; [reflexivity|constructor; [reflexivity|constructor]].
    + reflexivity.
    + apply wf_local_c_of_wf_local.
      rewrite empty_case_context.
      change (wf_local Σ ((Γ ,, empty_field) ,, empty_field)).
      now apply push_empty, push_empty.
    + vm_compute. repeat constructor.
    + destruct s; reflexivity.
    + exact relevance.
    + constructor.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
  - constructor; constructor.
  - rewrite empty_case_context.
    exact (sorted_result Γ r s sorted sort_wf local).
Qed.

Local Lemma empty_block_wf prefix kn name s rel :
  wf_sort prefix s -> isSortRel s rel ->
  on_inductive (lift_typing typing) prefix kn (block_with (empty_inductive name s rel)).
Proof.
  intros sort_wf relevance.
  refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
  - constructor; [|constructor]. refine {| ind_cunivs := [] |}.
    + reflexivity.
    + reflexivity.
    + split; [exact tt|]. exists (Sort.super s). split.
      * apply type_Sort; [constructor|exact sort_wf].
      * constructor. split; [reflexivity | destruct s; reflexivity].
    + constructor.
    + exact tt.
    + destruct s; try discriminate sort_wf; split; constructor; try (left; reflexivity); exact I.
    + exact relevance.
  - constructor.
  - reflexivity.
  - reflexivity.
  - constructor.
  - exact (bodies_sorts_uniform_singleton _).
  - reflexivity.
  - right. constructor; constructor.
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
Local Lemma empty_udecl : on_udecl ContextSet.empty Monomorphic_ctx.
Proof.
 repeat split.
 - intros x member. exfalso. now apply LevelSet.empty_spec in member.
 - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
 - exists {|valuation_mono:=fun _=>xH;valuation_poly:=fun _=>0|}.
   intros x member. apply UnivConstraintSet.union_spec in member.
   destruct member as[member|member];exfalso;now apply UnivConstraintSet.empty_spec in member.
Qed.
Local Lemma environment_wf : wf Σ.
Proof.
  split.
  - exact (box empty_universes).
  - constructor.
    + constructor.
    + constructor.
      * constructor.
      * apply empty_udecl.
      * apply empty_block_wf; [apply wf_sort_type0 | reflexivity].
Qed.

(** In source notation, [helper z := match z with end] and
    [outer x := (fix helper z := match z with end) x]. The empty
    inductive keeps all the helper's branch obligations trivial. *)
Local Definition cod := result_type empty_ty g_sort.
Local Definition fn (body : term) : def sort term :=
  {| dname := g_name; rarg := 0;
     dsort := Sort.sort_of_product g_sort g_sort;
     dtype := tProd g_name g_sort g_sort empty_ty cod;
     dbody := tLambda g_name g_sort g_sort empty_ty cod body |}.
Local Definition helper := fn (empty_match Relevant empty_ty g_sort).
Local Definition outer := fn
  (tApp g_name g_sort g_sort empty_ty cod (tFix [helper] 0) (tRel 0)).

Local Lemma signature Γ body :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ (fn body).(dtype) : tSort (fn body).(dsort).
Proof.
  intro local. apply type_Prod.
  - now apply empty_binder.
  - apply sorted_result; [exact empty_sorted|apply wf_sort_type0|exact local].
Qed.

Local Lemma fix_local Γ body :
  wf_local Σ Γ -> wf_local Σ (Γ ,,, fix_context [fn body]).
Proof.
  intros local. change (wf_local Σ (Γ ,, vass g_name (fn body).(dsort) (fn body).(dtype))).
  constructor; [exact local|].
  split; [exact tt|]. exists (fn body).(dsort).
  split; [now apply signature|constructor; split; reflexivity].
Qed.

Local Lemma types Γ body :
  wf_local Σ Γ -> All_def_type_c (typing Σ) Γ [fn body].
Proof.
  intro local. refine (All_def_type_c_cons (d := fn body)
    (s := (fn body).(dsort)) (box (conj eq_refl eq_refl)) _ All_def_type_c_nil).
  now apply signature.
Qed.

Local Lemma bodies Γ body :
  wf_local Σ Γ ->
  (forall Δ, wf_local Σ Δ -> Σ ⨾ (Δ ,, empty_field) ⊢ body : cod) ->
  All_def_body_c (typing Σ) (fix_context [fn body]) Γ [fn body].
Proof.
  intros local typed.
  refine (All_def_body_c_cons (d := fn body) (s := (fn body).(dsort))
    (box (conj I eq_refl)) _ _ All_def_body_c_nil).
  - apply type_Lambda.
    + apply empty_binder, fix_local, local.
    + apply sorted_result; [exact empty_sorted|apply wf_sort_type0|now apply fix_local].
    + apply typed, fix_local, local.
  - apply (signature _ body), fix_local, local.
Qed.

Local Lemma typed_helper Γ : wf_local Σ Γ -> Σ ⨾ Γ ⊢ tFix [helper] 0 : helper.(dtype).
Proof.
  intros local. apply (type_Fix Σ Γ [helper] 0 helper).
  - now apply wf_local_c_of_wf_local.
  - apply structural_guard_spec. vm_compute. reflexivity.
  - reflexivity.
  - now apply types.
  - apply bodies; [exact local|]. intros Δ wfΔ.
    apply empty_match_typed; [exact empty_sorted|apply wf_sort_type0|reflexivity|exact wfΔ].
  - vm_compute. reflexivity.
  - assert (obs : guard_obligations Σ [helper] = []).
    { rewrite structural_obligations_spec. vm_compute. reflexivity. }
    rewrite obs. constructor.
  - pose proof (fl := fix_local Γ (empty_match Relevant empty_ty g_sort) local).
    change (fix_context [fn (empty_match Relevant empty_ty g_sort)]) with (fix_context [helper]) in fl.
    change (All (fun ob => Σ ⨾ (Γ ,,, fix_context [helper] ,,, ob_ctx ob) ⊢ ob_term ob : ob_type ob)
      (dom_obligations 1 [] helper.(dbody) (lift0 1 helper.(dtype)))).
    cbn.
    constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]];
      cbn [ob_ctx ob_term ob_type app_context app].
    + exact (empty_sorted _ fl).
    + exact (empty_rel _ fl).
    + refine (sorted_result (Γ ,,, fix_context [helper]) empty_ty g_sort empty_sorted _ fl).
      apply wf_sort_type0.
    + refine (empty_match_typed (Γ ,,, fix_context [helper]) Relevant empty_ty g_sort
        empty_sorted _ _ fl); [apply wf_sort_type0|reflexivity].
Qed.

Local Lemma outer_bodies :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context [outer]) []) [outer].
Proof.
  apply All_def_body_of_c, bodies; [constructor|].
  intros Δ local.
  apply (type_App Σ _ _ g_name empty_ty cod g_sort g_sort).
  - apply empty_binder, push_empty, local.
  - apply sorted_result; [exact empty_sorted|apply wf_sort_type0|now apply push_empty].
  - apply typed_helper, push_empty, local.
  - now apply empty_rel.
Qed.

Local Lemma outer_types :
  All (on_def_type (lift_typing1 (typing Σ)) []) [outer].
Proof. apply All_def_type_of_c, types. constructor. Qed.

(** The same typed counterexample survives enabling the list optimization.
    Its body contains no five-argument application. *)
Section BothModes.
Variable list_steps : bool.
Local Abbreviation erased := (map template_erased_definition [outer]).
Local Abbreviation run ds :=
  (@template_recursive_guard (nested_guard_mode list_steps)
    Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds false [] erased).

Local Lemma decisions :
  match trans_global_decls env.(declarations) with
  | Some raw =>
    let ds := stage_completed raw in
    template_structural_fix_guard ds erased = false /\
    nested_structural_fix_guard_using list_steps ds erased = true /\ run ds = true
  | None => False
  end.
Proof. destruct list_steps; vm_compute; repeat split; reflexivity. Qed.

Local Lemma no_guard : ~ fix_guard Σ [] [outer].
Proof.
  intro ok. apply structural_guard_spec in ok. vm_compute in ok. discriminate.
Qed.

Local Lemma no_typed_obligations :
  ~ ∥ All (on_obligation (typing Σ) []) (guard_obligations Σ [outer]) ∥.
Proof.
  assert (obs : guard_obligations Σ [outer] = [FixShape.annotation_mismatch]).
  { rewrite structural_obligations_spec. vm_compute. reflexivity. }
  rewrite obs. intros [typed]. inversion typed as [| ? ? [body _] _].
  exact (typing_annotation_mismatch body).
Qed.

(** The counterexample includes the outer shape checks and all premises
    of the direct specification. No kernel assumptions are needed. *)
Theorem nested_only_typed_counterexample :
  exists ds,
    ∥ wf Σ ∥ /\ ∥ staged_declarations_translation Σ.1.(declarations) ds ∥ /\
    ∥ All (on_def_type (lift_typing1 (typing Σ)) []) [outer] ∥ /\
    ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context [outer]) []) [outer] ∥ /\
    template_structural_fix_guard ds erased = false /\
    nested_structural_fix_guard_using list_steps ds erased = true /\ run ds = true /\
    wf_fixpoint Σ [outer] /\ ~ fix_guard Σ [] [outer] /\
    ~ ∥ All (on_obligation (typing Σ) []) (guard_obligations Σ [outer]) ∥.
Proof.
  pose proof decisions as checked.
  destruct (trans_global_decls env.(declarations)) as [raw|] eqn:tr; [|contradiction].
  destruct checked as [direct [nested accepted]].
  exists (stage_completed raw).
  split; [exact (sq environment_wf)|].
  split; [exact (sq (staged_translation_completed _ _ tr))|].
  split; [exact (sq outer_types)|]. split; [exact (sq outer_bodies)|].
  split; [exact direct|]. split; [exact nested|]. split; [exact accepted|].
  split; [vm_compute; reflexivity|]. exact (conj no_guard no_typed_obligations).
Qed.

Theorem nested_guard_direct_spec_counterexample :
  exists (Σ' : global_env_ext) ds,
    ∥ wf Σ' ∥ /\ ∥ staged_declarations_translation Σ'.1.(declarations) ds ∥ /\
    ~ direct_recursive_guard_strong (Σ := Σ')
        (@template_recursive_guard (nested_guard_mode list_steps) Σ'.1.(universes)
          Σ'.2 Σ'.1.(retroknowledge) ds).
Proof.
  destruct nested_only_typed_counterexample as
    [ds [wfΣ [tr [_ [_ [_ [_ [accepted _]]]]]]]].
  exists Σ, ds. split; [exact wfΣ|]. split; [exact tr|].
  intro spec. apply no_guard.
  exact (proj1 (spec false [] [outer] localenv_nil outer_types outer_bodies accepted)).
Qed.

Theorem nested_guard_obligations_impossible
  {pc : PositivityCriterion} {pst : PositivityStable} :
  ~ @TemplateGuardObligations sprop_checker_flags structural_guard_checker pc pst
        (nested_guard_mode list_steps).
Proof.
  intros [obligations].
  destruct nested_only_typed_counterexample as
    [ds [_ [[tr] [_ [_ [_ [_ [accepted _]]]]]]]].
  unfold template_recursive_guard in accepted.
  apply Bool.andb_true_iff in accepted as [tested _].
  exact (no_typed_obligations
    (obligations Σ ds [] [outer] tr localenv_nil outer_types outer_bodies tested)).
Qed.

Theorem nested_guard_coincidence_impossible
  {pc : PositivityCriterion} {pst : PositivityStable} :
  ~ @TemplateFixGuardCoincide sprop_checker_flags structural_guard_checker pc pst
        (nested_guard_mode list_steps).
Proof.
  intros [coincides].
  destruct nested_only_typed_counterexample as
    [ds [_ [[tr] [_ [_ [_ [_ [accepted _]]]]]]]].
  unfold template_recursive_guard in accepted.
  apply Bool.andb_true_iff in accepted as [tested _].
  exact (no_guard (proj1 (coincides Σ ds [] [outer] tr) tested)).
Qed.

(** The helper by itself inhabits the declared type. The wrapper with
    the same signature cannot be assigned any type by this instance. *)
Theorem nested_wrapper_untypable :
  ∥ Σ ⨾ [] ⊢ tFix [helper] 0 : outer.(dtype) ∥ /\
  forall A, (Σ ⨾ [] ⊢ tFix [outer] 0 : A) -> False.
Proof.
  split; [exact (sq (typed_helper [] localenv_nil))|].
  intros A typed. exact (no_guard (proj1 (structural_fix_typing_premises _ _ _ _ _ typed))).
Qed.
(** The strict dispatcher requires a case or verified list fold on
    the outer major. This particular nested-only wrapper is rejected. *)
Example strict_rejects_nested_wrapper :
  match trans_global_decls env.(declarations) with
  | Some raw =>
    @template_recursive_guard list_template_guard Σ.1.(universes) Σ.2
      Σ.1.(retroknowledge) (stage_completed raw) false [] erased = false
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

End BothModes.
End NestedBoundary.
