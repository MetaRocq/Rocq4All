(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation PCUICPositivityDefault PCUICReflect.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.PCUIC Require PCUICConversionChain.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICStructuralGuardTests PCUICFixShape PCUICGuardCorrectProofs
  TemplateStructuralGuard TemplateLeanGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateDirectCheckEliminations.
From MetaRocq.SetModel Require Import ReplayWitness ReplayObligations ModelLeanGuard SetTheory.
Import TemplateConversionContexts TemplateStaged.
Set Default Goal Selector "!".
Local Existing Instance sprop_checker_flags.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckApplication
  TemplateBidirectional TemplateDirectReconstruction TemplateDirectConversionModel
  TemplateConversion TemplateConversionTwoContexts TemplateConversionEnvironmentModel
  TemplateAnnotationSearch.
From MetaRocq.SetModel Require Import LeanGuardBoundary.
From Partial Require Import Util Partial.
Import LeanGuardBoundary.
Module R := DirectReconstruction.

Local Ltac discriminate_leaf :=
  try match goal with tr : context[direct_leaf_origin] |- _ => inversion tr end.

Local Ltac discriminate_global :=
  try solve [match goal with tr : context[direct_global_eta_trace] |- _ =>
    destruct tr as [eta|saturated]; [inversion eta|inversion saturated]
  end].

Section Boundary.
Definition decls := match trans_global_decls env.(declarations) with Some l => l | None => [] end.
Context {gc : GuardChecker}
  {sig : direct_signature_backend decls}
  {backend : template_split_backend decls (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).
Local Abbreviation derives := (R.annotation_derivation (Σ := Σ) (declarations := decls)
  valid_sort valid_instance guard).

(** A nullary constructor has the declared inductive type. The hidden
    redex erases to an application, so it cannot be this inferred type. *)
Lemma constructor_type Γ :
  derives (ej_infer Γ (trans u) u (hidden 1)) -> False.
Proof.
  intro h. inversion h; subst; try discriminate; discriminate_leaf.
  - match goal with computed : _ ↦ Some (trans (hidden 1)) |- _ =>
      rename computed into result
    end.
    change ((if valid_instance md.(ind_universes) g_inst
             then direct_bind (p_ret (Some tt)) (fun _ => p_ret (Some (trans U)))
             else p_ret None) ↦ Some (trans (hidden 1))) in result.
    destruct (valid_instance _ _) in result.
    + assert (eq : Some (trans (hidden 1)) = Some (trans U)).
      { eapply direct_hasdef_unique; [exact result|].
        eapply direct_bind_some; apply hasdef_ret. }
      discriminate.
    + pose proof (direct_hasdef_unique _ _ _ result (hasdef_ret _ None)). discriminate.
  - destruct co; discriminate.
Qed.

Lemma branch_type Γ A :
  derives (ej_check Γ (trans (branch_at U)) (branch_at (hidden 1)) A) -> False.
Proof.
  intro h. inversion h; subst.
  match goal with sh : ((_ = _) + _) |- _ =>
    destruct sh as [same|[factor [_ same]]]; [subst|destruct factor as [P rest]; destruct P; discriminate]
  end.
  match goal with hi : derives (ej_infer _ _ _ _) |- _ => inversion hi; subst; try discriminate; discriminate_leaf; discriminate_global end.
  - destruct x; try discriminate.
    + inversion H1; subst. inversion X0; subst; try discriminate; discriminate_leaf; discriminate_global.
      * eapply constructor_type. eassumption.
      * destruct co; discriminate.
    + inversion H1; subst. inversion X0; subst; try discriminate; discriminate_leaf; discriminate_global.
      destruct co; discriminate.
  - destruct co; discriminate.
Qed.

Lemma no_bad_block :
  derives (ej_mfix [] (fix_context bad) (map template_erased_definition good) bad) -> False.
Proof.
  intro h. inversion h; subst.
  match goal with tr : derives (ej_check _ _ _ _) |- _ => inversion tr; subst end.
  match goal with sh : ((_ = _) + _) |- _ =>
    destruct sh as [same|[factor [_ same]]]; [subst|destruct factor as [P rest]; destruct P; discriminate]
  end.
  match goal with hi : derives (ej_infer _ _ _ _) |- _ => inversion hi; subst; try discriminate; discriminate_leaf; discriminate_global end.
  - match goal with tr : derives (ej_infer _ _ (tCase _ _ _ _) _) |- _ =>
      inversion tr; subst; try discriminate; discriminate_leaf; discriminate_global end.
    all: try (destruct co; discriminate).
    all: match goal with tr : derives (ej_branches _ _ _ _ _ _ _ _ _ _ _) |- _ =>
      inversion tr; subst; eapply branch_type; eassumption end.
  - destruct co; discriminate.
Qed.
End Boundary.

(** Inserting explicit casts changes the reconstructed annotations. The
    direct guard still gets the same block because it sees [direct_cast_view].
    This exercises the specification, independently of any completeness
    assumptions on the conversion backend. *)
Section Casts.
Context {gc : GuardChecker}
  {backend : template_split_backend decls (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (valid : valid_instance md.(ind_universes) g_inst = true).
Local Abbreviation derives := (R.annotation_derivation (Σ := Σ) (declarations := decls)
  valid_sort valid_instance guard).
Local Abbreviation ctx := (fix_context bad ,, arg).

Definition source_branch :=
  Ast.tApp (Ast.tLambda g_name (trans U)
    (Ast.tCast (trans u) Cast (trans (hidden 1)))) [trans u].
Definition source_case :=
  Ast.tCase info (template_erased_predicate pred) (Ast.tRel 0)
    [{| Ast.bcontext := []; Ast.bbody := source_branch |};
     {| Ast.bcontext := []; Ast.bbody := trans u |}].
Definition source_block :=
  [{| TemplateBasicAst.dname := g_name; TemplateBasicAst.dtype := trans fn;
      TemplateBasicAst.dbody := Ast.tLambda g_name (trans U) (Ast.tCast source_case Cast (trans U));
      TemplateBasicAst.rarg := 0 |}].

Lemma cast_view :
  map (TemplateBasicAst.map_def (direct_cast_view decls valid_instance)
    (direct_cast_view decls valid_instance)) source_block = map template_erased_definition good.
Proof. reflexivity. Qed.

Lemma infer_U Γ (w : wf_local Σ Γ) :
  derives (ej_infer Γ (trans U) U (tSort g_sort)).
Proof.
  apply R.global; try reflexivity.
  - change ((if valid_instance md.(ind_universes) g_inst
             then direct_bind (p_ret (Some tt)) (fun _ => p_ret (Some (trans (tSort (subst_instance_sort g_inst g_sort)))))
             else p_ret None) ↦ Some (trans (tSort g_sort))).
    have e : subst_instance_sort g_inst g_sort = g_sort by (apply eqb_eq; vm_compute; reflexivity).
    rw valid e. eapply direct_bind_some; apply hasdef_ret.
  - apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
  - right.
    have e : subst_instance_sort g_inst unit_body.(ind_sort) = g_sort by
      (apply eqb_eq; vm_compute; reflexivity).
    rw -e.
    refine (direct_global_trace_ind _ ind g_inst md unit_body [] [] _ _).
    + split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
    + constructor.
Qed.

Lemma extend Γ (w : wf_local Σ Γ) : wf_local Σ (Γ ,, arg).
Proof.
  constructor; [exact w|]. apply ReplayObligations.checked_binder; [reflexivity|].
  apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
Qed.

Lemma sort_U Γ (w : wf_local Σ Γ) :
  derives (ej_sort Γ (trans U) U g_sort).
Proof.
  have ty : Σ ⨾ Γ ⊢ U : tSort g_sort.
  { apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity]. }
  eapply R.sorting; [exact (infer_U _ w)|exact ty].
Qed.

Lemma infer_u Γ (w : wf_local Σ Γ) :
  derives (ej_infer Γ (trans u) u U).
Proof.
  apply R.global; try reflexivity.
  - change ((if valid_instance md.(ind_universes) g_inst
             then direct_bind (p_ret (Some tt)) (fun _ => p_ret (Some (trans U)))
             else p_ret None) ↦ Some (trans U)).
    rw valid. eapply direct_bind_some; apply hasdef_ret.
  - apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
  - right.
    refine (direct_global_trace_cstr _ ind 0 g_inst md unit_body ctor0 [] [] _ _).
    + repeat split; try reflexivity. apply lookup_global_Some_if_In. reflexivity.
    + constructor.
Qed.

Lemma check_u Γ (w : wf_local Σ Γ) :
  derives (ej_check Γ (trans u) u U).
Proof.
  eapply R.checking; [apply infer_u; exact w|left; reflexivity|].
  apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
Qed.

Example plain_branch :
  derives (ej_check ctx (trans (branch_at U)) (branch_at U) U).
Proof.
  have ext := extend _ wf_body.
  eapply R.checking; [|left; reflexivity|].
  - eapply (R.application _ _ _ _ (Ast.tLambda g_name (trans U) (trans u)) (trans u)).
    + apply R.abstraction; [apply sort_U; exact wf_body|apply infer_u; exact ext].
    + apply check_u. exact wf_body.
    + apply hasdef_ret.
    + apply R.product_exposure_refl.
  - apply (ReplayObligations.check_sound Σ 6); [exact wf_body|vm_compute; reflexivity].
Qed.

Local Lemma hidden_sort :
  derives (ej_sort (ctx ,, arg) (trans (hidden 1)) (hidden 1) g_sort).
Proof.
  have w := extend _ wf_body.
  eapply R.sorting; [|apply (ReplayObligations.check_sound Σ 6); [exact w|vm_compute; reflexivity]].
  eapply (R.application _ _ _ _ (Ast.tLambda g_name (trans U) (trans U))
    (Ast.tApp (Ast.tRel 2) [Ast.tRel 1])).
  - apply R.abstraction; [apply sort_U; exact w|apply infer_U; now apply extend].
  - eapply R.checking; [|left; reflexivity|].
    + eapply (R.application _ _ _ _ (Ast.tRel 2) (Ast.tRel 1) _ _ fn).
      * eapply R.relative with (d := vass g_name g_sort fn). reflexivity.
      * eapply (R.checking _ _ _ _ _ _ U); [|left; reflexivity|].
        -- eapply R.relative with (d := arg). reflexivity.
        -- apply (ReplayObligations.check_sound Σ 3); [exact w|vm_compute; reflexivity].
      * apply hasdef_ret.
      * apply R.product_exposure_refl.
    + apply (ReplayObligations.check_sound Σ 4); [exact w|vm_compute; reflexivity].
  - apply hasdef_ret.
  - apply R.product_exposure_refl.
Qed.

Lemma cast_branch :
  derives (ej_check ctx source_branch (branch_at (hidden 1)) (result u)).
Proof.
  eapply R.checking; [|left; reflexivity|].
  - eapply (R.application _ _ _ _
      (Ast.tLambda g_name (trans U) (Ast.tCast (trans u) Cast (trans (hidden 1)))) (trans u)).
    + apply R.abstraction; [apply sort_U; exact wf_body|].
      eapply R.cast; [exact hidden_sort|].
      eapply R.checking; [apply infer_u; exact (extend _ wf_body)|left; reflexivity|].
      apply ReplayObligations.beta_target_sound; [exact (extend _ wf_body)|vm_compute; reflexivity].
    + apply check_u. exact wf_body.
    + apply hasdef_ret.
    + apply R.product_exposure_refl.
  - apply (type_Conv _ _ _ U _ g_sort); [exact hidden_branch| |].
    + apply (ReplayObligations.check_sound Σ 6); [exact wf_body|vm_compute; reflexivity].
    + apply conv_Sym. refine (ReplayObligations.beta_result_sound Σ _ (result u) U g_sort wf_body _).2.
      vm_compute. reflexivity.
Qed.

Local Lemma cast_case :
  derives (ej_check ctx source_case
    (tCase info pred (tRel 0) [mk_branch [] (branch_at (hidden 1)); mk_branch [] u]) U).
Proof.
  eapply R.checking; [|left; reflexivity|exact (case_typed _ hidden_branch)].
  eapply (R.elimination _ _ _ _ _ _ _ _ _ _ _ md unit_body).
  - split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
  - reflexivity.
  - have eq : case_predicate_context info.(ci_ind) md unit_body pred = [arg]
      by (apply eqb_eq; vm_compute; reflexivity).
    rw eq. apply sort_U. exact (extend _ wf_body).
  - eapply (R.checking _ _ _ _ _ _ U); [|left; reflexivity|].
    + eapply R.relative with (d := arg). reflexivity.
    + apply (ReplayObligations.check_sound Σ 2); [exact wf_body|vm_compute; reflexivity].
  - apply R.branches_cons; [reflexivity| |].
    + cbn zeta.
      match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
        have e : case_branch_type i m d p b mot k cd = ([],result u)
          by (apply eqb_eq; vm_compute; reflexivity) end.
      rw e. exact cast_branch.
    + apply R.branches_cons; [reflexivity| |apply R.branches_nil].
      cbn zeta.
      match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
        have e : case_branch_type i m d p b mot k cd = ([],result (tConstruct ind 1 g_inst []))
          by (apply eqb_eq; vm_compute; reflexivity) end.
      rw e. eapply R.checking; [apply infer_u; exact wf_body|left; reflexivity|].
      apply ReplayObligations.beta_target_sound; [exact wf_body|vm_compute; reflexivity].
  - constructor.
Qed.

Theorem cast_block :
  derives (ej_mfix [] (fix_context bad) source_block bad).
Proof.
  apply R.block_cons; [reflexivity|reflexivity| | |apply R.block_nil].
  - eapply R.sorting; [apply R.product|].
    + apply sort_U. constructor.
    + apply sort_U. apply extend. constructor.
    + apply (ReplayObligations.check_sound Σ 4); [constructor|vm_compute; reflexivity].
  - eapply R.checking; [|left; reflexivity|].
    + apply R.abstraction; [apply sort_U; exact fix_wf|].
      eapply R.cast; [apply sort_U; exact wf_body|exact cast_case].
    + change (Σ ⨾ fix_context bad ⊢ (member (hidden 1)).(dbody) : fn).
      apply type_Lambda.
      * apply ReplayObligations.checked_binder; [reflexivity|].
        apply (ReplayObligations.check_sound Σ 2); [exact fix_wf|vm_compute; reflexivity].
      * apply (ReplayObligations.check_sound Σ 2); [exact wf_body|vm_compute; reflexivity].
      * exact (case_typed _ hidden_branch).
Qed.

Theorem cast_obstruction
    (mismatch : guard_obligations Σ bad = [FixShape.annotation_mismatch])
    (accepted : guard false [] (map template_erased_definition good) = true) :
  ~ R.guard_spec (Σ := Σ) (declarations := decls) valid_sort valid_instance guard.
Proof.
  intro spec.
  pose proof (spec false [] source_block bad I localenv_nil types bodies cast_block cast_view accepted)
    as [_ [_ obs]].
  exact (impossible mismatch obs).
Qed.
End Casts.

Section ApplicationLifts.
Context {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {pst : PositivityStable}
  {backend : template_split_backend decls (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (wfΣ : wf Σ)
  (normalization : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  (injectivity : PCUICNormalInjectivity.DeepTypeCtorInjStatement Σ).

Local Abbreviation derives := (R.annotation_derivation (Σ := Σ) (declarations := decls)
  valid_sort valid_instance guard).

Context (Γ : context) (f p k : term) (A : term) (sA : sort).
Local Definition arity (s : sort) : term :=
  tProd g_name sA (Sort.super s) A (tSort s).
Local Definition two_argument_arity : term :=
  tProd g_name sA (Sort.sort_of_product sA (Sort.super Sort.type0)) A (arity Sort.type0).
Local Definition raw_f : Ast.term :=
  Ast.tCast (trans f) Cast (trans (arity_up two_argument_arity Sort.type1)).
Local Definition raw_prefix : Ast.term := Ast.mkApps raw_f [trans p].
Local Definition raw_call : Ast.term := Ast.mkApps raw_prefix [trans k].
Local Definition prefix : term :=
  tApp g_name sA (Sort.sort_of_product sA (Sort.super Sort.type0))
    A (arity Sort.type0) f p.
Local Definition lifted_prefix : term :=
  tUpA (subst0 [p] (arity Sort.type0)) Sort.type1 prefix.
Local Definition original_prefix : term :=
  tApp g_name sA (Sort.sort_of_product sA (Sort.super Sort.type1))
    A (arity Sort.type1) (tUpA two_argument_arity Sort.type1 f) p.
Local Definition moved_call : term :=
  tUp Sort.type0 Sort.type1
    (tApp g_name sA (Sort.super Sort.type0) (subst0 [p] A)
      (tSort Sort.type0) prefix k).

Example move_lift_past_first_argument
    (trace : derives (ej_infer Γ raw_prefix original_prefix (subst0 [p] (arity Sort.type1))))
    (typed : Σ ⨾ Γ ⊢ original_prefix : subst0 [p] (arity Sort.type1)) :
  derives (ej_infer Γ raw_prefix lifted_prefix (subst0 [p] (arity Sort.type1))).
Proof.
  exact (R.application_lift_after valid_sort valid_instance guard wfΣ injectivity normalization
    Γ raw_prefix g_name sA (Sort.sort_of_product sA (Sort.super Sort.type1)) A (arity Sort.type1)
    g_name sA (Sort.sort_of_product sA (Sort.super Sort.type0)) A (arity Sort.type0)
    Sort.type0 Sort.type1 f p _ eq_refl trace typed).1.1.
Qed.

Example move_lift_past_two_arguments
    (trace : derives (ej_infer Γ raw_prefix original_prefix (subst0 [p] (arity Sort.type1))))
    (typed : Σ ⨾ Γ ⊢ original_prefix : subst0 [p] (arity Sort.type1))
    (argument : derives (ej_check Γ (trans k) k (subst0 [p] A)))
    (view_product : direct_product_view decls (template_universes Σ) (trans_local Γ)
       (trans (subst0 [p] (arity Sort.type1))) ↦
       Some (trans (tProd g_name sA (Sort.super Sort.type1) (subst0 [p] A) (tSort Sort.type1))))
    (typed_call : Σ ⨾ Γ ⊢ tApp g_name sA (Sort.super Sort.type1)
       (subst0 [p] A) (tSort Sort.type1) lifted_prefix k : tSort Sort.type1) :
  derives (ej_check Γ raw_call moved_call (tSort Sort.type1)).
Proof.
  have call : derives (ej_infer Γ raw_call
    (tApp g_name sA (Sort.super Sort.type1) (subst0 [p] A)
      (tSort Sort.type1) lifted_prefix k) (tSort Sort.type1)).
  { refine (R.application valid_sort valid_instance guard Γ raw_prefix (trans k) lifted_prefix k
      (subst0 [p] (arity Sort.type1)) g_name sA (Sort.super Sort.type1)
      (subst0 [p] A) (tSort Sort.type1)
      (move_lift_past_first_argument trace typed) argument view_product _).
    apply R.product_exposure_refl. }
  destruct (R.application_lift_after valid_sort valid_instance guard wfΣ injectivity normalization
    Γ raw_call g_name sA (Sort.super Sort.type1) (subst0 [p] A) (tSort Sort.type1)
    g_name sA (Sort.super Sort.type0) (subst0 [p] A) (tSort Sort.type0)
    Sort.type0 Sort.type1 prefix k _ eq_refl call typed_call) as [[moved_trace moved_typed] _].
  eapply R.checking; [exact moved_trace|left; reflexivity|exact moved_typed].
Qed.
Example apply_to_moved_call outer outer_raw
    (outer_trace : derives (ej_infer Γ outer_raw outer
      (tProd g_name (Sort.super Sort.type1) (Sort.super Sort.type0)
        (tSort Sort.type1) (tSort Sort.type0))))
    (call_trace : derives (ej_check Γ raw_call moved_call (tSort Sort.type1))) :
  derives (ej_infer Γ (Ast.mkApps outer_raw [raw_call])
    (tApp g_name (Sort.super Sort.type1) (Sort.super Sort.type0)
      (tSort Sort.type1) (tSort Sort.type0) outer moved_call)
    (tSort Sort.type0)).
Proof.
  refine (R.application valid_sort valid_instance guard Γ outer_raw raw_call outer moved_call
    (tProd g_name (Sort.super Sort.type1) (Sort.super Sort.type0) (tSort Sort.type1) (tSort Sort.type0))
    g_name (Sort.super Sort.type1) (Sort.super Sort.type0) (tSort Sort.type1) (tSort Sort.type0)
    outer_trace call_trace _ _).
  - apply hasdef_ret.
  - apply R.product_exposure_refl.
Qed.
End ApplicationLifts.

Section AnnotationEvidence.
Context {gc : GuardChecker}
  {backend : template_split_backend decls (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (Γ : context).

Local Abbreviation derives := (R.annotation_derivation (Σ := Σ) (declarations := decls)
  valid_sort valid_instance guard).
Local Abbreviation argument_trace :=
  (fun raw value A => derives (ej_check Γ raw value A)).

Context (recursive_index smaller_index : nat).
Local Definition raw_recursive_call :=
  Ast.mkApps (Ast.tRel recursive_index) [Ast.tRel smaller_index].
Local Definition recursive_call :=
  tApp g_name g_sort g_sort U U (tRel recursive_index) (tRel smaller_index).

(** A local definition in the constructor telescope can precede the
    argument's binder. Inversion must recover the trace after substitution. *)
Local Lemma singleton_argument_trace raw value Δ :
  direct_argument_trace argument_trace [raw] [value] Δ ->
  ∑ A, argument_trace raw value A.
Proof.
  remember [raw] as inputs eqn:raw_shape.
  remember [value] as outputs eqn:value_shape.
  intro trace. induction trace; inversion raw_shape; inversion value_shape; subst.
  - now eexists.
  - now apply IHtrace.
Qed.

Example saturated_argument_retains_call ctor_ind ctor_index inst T
    (trace : derives (ej_infer Γ
      (Ast.tApp (Ast.tConstruct ctor_ind ctor_index inst) [raw_recursive_call])
      (tConstruct ctor_ind ctor_index inst [recursive_call]) T)) :
  ∑ A, derives (ej_check Γ raw_recursive_call recursive_call A).
Proof.
  inversion trace; subst; try discriminate; discriminate_leaf; discriminate_global.
  - match goal with tr : context[direct_global_application_trace] |- _ => inversion tr; subst end.
    eapply singleton_argument_trace. eassumption.
  - destruct co; discriminate.
Qed.

(** The second argument of a dependent decision uses the first argument
    twice in its result, as in [Nat.eq_dec]. Both occurrences are under
    the binder for the second argument. *)
Context (decision : inductive) (outer_raw right_raw : Ast.term)
  (outer right : term).
Local Definition decision_result : term :=
  tInd decision g_inst [tRel 1; tRel 0; tRel 1].
Local Definition decision_codomain : term :=
  tProd g_name g_sort g_sort U decision_result.
Local Definition decision_type : term :=
  tProd g_name g_sort g_sort U decision_codomain.
Local Definition first_application : term :=
  tApp g_name g_sort g_sort U decision_codomain outer recursive_call.
Local Definition cached_codomain : term :=
  tInd decision g_inst [lift0 1 recursive_call; tRel 0; lift0 1 recursive_call].

Example dependent_application_copies_the_checked_argument
    (head_trace : derives (ej_infer Γ outer_raw outer decision_type))
    (first_argument : derives (ej_check Γ raw_recursive_call recursive_call U))
    (second_argument : derives (ej_check Γ right_raw right U)) :
  derives (ej_infer Γ (Ast.mkApps (Ast.mkApps outer_raw [raw_recursive_call]) [right_raw])
    (tApp g_name g_sort g_sort U cached_codomain first_application right)
    (subst0 [right] cached_codomain)).
Proof.
  assert (prefix : derives (ej_infer Γ (Ast.mkApps outer_raw [raw_recursive_call])
    first_application (tProd g_name g_sort g_sort U cached_codomain))).
  { refine (R.application valid_sort valid_instance guard Γ outer_raw raw_recursive_call outer recursive_call
      decision_type g_name g_sort g_sort U decision_codomain head_trace first_argument _ _).
    - apply hasdef_ret.
    - apply R.product_exposure_refl. }
  refine (R.application valid_sort valid_instance guard Γ (Ast.mkApps outer_raw [raw_recursive_call])
    right_raw first_application right (tProd g_name g_sort g_sort U cached_codomain)
    g_name g_sort g_sort U cached_codomain prefix second_argument _ _).
  - apply hasdef_ret.
  - apply R.product_exposure_refl.
Qed.
(** The stored lambda codomain must come from the declaration of a
    projection or primitive array when the body is one of these forms. *)
Example projection_inference_retains_principal_type raw p inst params s subject T
    (trace : derives (ej_infer Γ (Ast.tProj p raw) (tProj p inst params s subject) T)) :
  TemplateAnnotationSearch.principal_type Σ Γ (tProj p inst params s subject) = Some T.
Proof.
  inversion trace; subst; try discriminate; discriminate_leaf; discriminate_global.
  all: try solve [assumption | destruct co; discriminate].
Qed.

Example array_inference_retains_principal_type raw_values raw_default raw_type universe values default element_type T
    (trace : derives (ej_infer Γ (Ast.tArray universe raw_values raw_default raw_type)
      (array_node universe element_type default values) T)) :
  TemplateAnnotationSearch.principal_type Σ Γ (array_node universe element_type default values) = Some T.
Proof.
  inversion trace; subst; try discriminate; discriminate_leaf; discriminate_global.
  all: try solve [assumption | destruct co; discriminate].
Qed.
End AnnotationEvidence.

Section ArityEvidence.
Import PCUICNormalCertificate.TypingCertificates.
Context {gc : GuardChecker} (Γ : context).

Local Definition input_arity :=
  tProd g_name g_sort (Sort.super Sort.type0) U (tSort Sort.type0).

(** A weak head reduction of a product cannot expand its domain to a
    beta redex, even when that redex computes to the original domain. *)
Example arity_exposure_excludes_expanded_domain x :
  TemplateDirectReconstruction.arity_exposure (Σ := Σ) Γ input_arity
    (tProd g_name g_sort (Sort.super Sort.type0) (result x) (tSort Sort.type0)) ->
  False.
Proof.
  intros exposure. inversion exposure; subst.
  match goal with
  | reduced : whred _ _ _ (tProd _ _ _ _ _) |- _ =>
    cbv [input_arity] in reduced;
    apply PCUICNormalSound.certified_red_from_prod in reduced;
    discriminate reduced
  end.
Qed.

(** The second product is exposed below the first binder. Its domain
    keeps the reference to that binder. *)
Example arity_exposure_keeps_dependent_domain :
  let body_sort := Sort.sort_of_product Sort.type0 (Sort.super Sort.type0) in
  let inner := tProd g_name Sort.type0 (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0) in
  let delayed := tLetIn g_name g_sort u U (lift0 1 inner) (tSort body_sort) in
  TemplateDirectReconstruction.arity_exposure (Σ := Σ) Γ
    (tProd g_name (Sort.super Sort.type0) body_sort (tSort Sort.type0) delayed)
    (tProd g_name (Sort.super Sort.type0) body_sort (tSort Sort.type0) inner).
Proof.
  cbn zeta.
  eapply TemplateDirectReconstruction.expose_arity_product; [apply dn_red_refl|].
  eapply TemplateDirectReconstruction.expose_arity_product.
  - eapply dn_red_step; [apply dn_zeta|apply dn_red_refl].
  - apply TemplateDirectReconstruction.expose_arity_sort. apply PCUICConversionChain.chain_nil.
Qed.
End ArityEvidence.

Section Structural.
Local Existing Instance structural_guard_checker.
Theorem structural_cast_obstruction
    {backend : template_split_backend decls (template_universes Σ)}
    (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
    (valid : valid_instance md.(ind_universes) g_inst = true) :
  ~ R.guard_spec (Σ := Σ) (declarations := decls) valid_sort valid_instance
    (@template_recursive_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).
Proof.
  apply cast_obstruction; [exact valid|vm_compute; reflexivity|exact (proj1 (proj2 decisions))].
Qed.
End Structural.

(** Although the two checked views coincide, the cast-free guard premise
    can only be used on the original cast-free block in this example. *)
Example reconstruction_domain :
  R.cast_free_block (map template_erased_definition good) /\
  ~ R.cast_free_block source_block.
Proof. split; [reflexivity|discriminate]. Qed.
