(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation PCUICPositivityDefault PCUICReflect.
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
  TemplateConversion TemplateConversionTwoContexts TemplateConversionEnvironmentModel.
From MetaRocq.SetModel Require Import LeanGuardBoundary.
From Partial Require Import Util Partial.
Import LeanGuardBoundary.
Module R := DirectReconstruction.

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
  intro h. inversion h; subst; try discriminate.
  - change ((if valid_instance md.(ind_universes) g_inst
             then direct_bind (p_ret (Some tt)) (fun _ => p_ret (Some (trans U)))
             else p_ret None) ↦ Some (trans (hidden 1))) in H4.
    destruct (valid_instance _ _) in H4.
    + assert (eq : Some (trans (hidden 1)) = Some (trans U)).
      { eapply direct_hasdef_unique; [exact H4|].
        eapply direct_bind_some; apply hasdef_ret. }
      discriminate.
    + pose proof (direct_hasdef_unique _ _ _ H4 (hasdef_ret _ None)). discriminate.
  - destruct co; discriminate.
Qed.

Lemma branch_type Γ A :
  derives (ej_check Γ (trans (branch_at U)) (branch_at (hidden 1)) A) -> False.
Proof.
  intro h. inversion h; subst.
  match goal with sh : ((_ = _) + _) |- _ => destruct sh as [same|[P [b same]]]; [subst|destruct P; discriminate] end.
  match goal with hi : derives (ej_infer _ _ _ _) |- _ => inversion hi; subst; try discriminate end.
  - destruct x; try discriminate.
    + inversion H1; subst. inversion X0; subst; try discriminate.
      * eapply constructor_type. eassumption.
      * destruct co; discriminate.
    + inversion H1; subst. inversion X0; subst; try discriminate.
      destruct co; discriminate.
  - destruct co; discriminate.
Qed.

Lemma no_bad_block :
  derives (ej_mfix [] (fix_context bad) (map template_erased_definition good) bad) -> False.
Proof.
  intro h. inversion h; subst.
  match goal with tr : derives (ej_check _ _ _ _) |- _ => inversion tr; subst end.
  match goal with sh : ((_ = _) + _) |- _ => destruct sh as [same|[P [b same]]]; [subst|destruct P; discriminate] end.
  match goal with hi : derives (ej_infer _ _ _ _) |- _ => inversion hi; subst; try discriminate end.
  - match goal with tr : derives (ej_infer _ _ (tCase _ _ _ _) _) |- _ =>
      inversion tr; subst; try discriminate end.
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
  apply R.atom; try reflexivity.
  - change ((if valid_instance md.(ind_universes) g_inst
             then direct_bind (p_ret (Some tt)) (fun _ => p_ret (Some (trans (tSort (subst_instance_sort g_inst g_sort)))))
             else p_ret None) ↦ Some (trans (tSort g_sort))).
    have e : subst_instance_sort g_inst g_sort = g_sort by (apply eqb_eq; vm_compute; reflexivity).
    rw valid e. eapply direct_bind_some; apply hasdef_ret.
  - apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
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
  apply R.atom; try reflexivity.
  - change ((if valid_instance md.(ind_universes) g_inst
             then direct_bind (p_ret (Some tt)) (fun _ => p_ret (Some (trans U)))
             else p_ret None) ↦ Some (trans U)).
    rw valid. eapply direct_bind_some; apply hasdef_ret.
  - apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity].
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
      * apply R.atom; try reflexivity; [apply hasdef_ret|].
        apply (ReplayObligations.check_sound Σ 3); [exact w|vm_compute; reflexivity].
      * eapply (R.checking _ _ _ _ _ _ U); [|left; reflexivity|].
        -- apply R.atom; try reflexivity; [apply hasdef_ret|].
           apply (ReplayObligations.check_sound Σ 3); [exact w|vm_compute; reflexivity].
        -- apply (ReplayObligations.check_sound Σ 3); [exact w|vm_compute; reflexivity].
      * apply hasdef_ret.
    + apply (ReplayObligations.check_sound Σ 4); [exact w|vm_compute; reflexivity].
  - apply hasdef_ret.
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
  - have eq : case_predicate_context info.(ci_ind) md unit_body pred = [arg]
      by (apply eqb_eq; vm_compute; reflexivity).
    rw eq. apply sort_U. exact (extend _ wf_body).
  - eapply (R.checking _ _ _ _ _ _ U); [|left; reflexivity|].
    + apply R.atom; try reflexivity; [apply hasdef_ret|].
      apply (ReplayObligations.check_sound Σ 2); [exact wf_body|vm_compute; reflexivity].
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
