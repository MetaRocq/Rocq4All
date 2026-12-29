(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCertificate.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete.
From MetaRocq.PCUIC Require Import PCUICInstDef PCUICGuardSpecification PCUICCases PCUICAnnotationSkeletonLemmas.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICContextInsertion PCUICLiftSubst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation PCUICPositivityDefault PCUICReflect.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICStructuralGuardTests PCUICFixShape PCUICGuardCorrectProofs
  TemplateStructuralGuard TemplateLeanGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardReadback.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateDirectCheckEliminations.
From MetaRocq.SetModel Require Import ReplayWitness ReplayObligations ReplayCases ReplaySelection LeanReplayDirect ModelLeanGuard SetTheory.
From MetaRocq.PCUIC Require PCUICClosedTyp PCUICAlphaAdmissible PCUICComparisonPositivity.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuardTyping.
Import TemplateConversionContexts TemplateStaged.
Set Default Goal Selector "!".
Local Existing Instance sprop_checker_flags.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectCheckApplication
  TemplateBidirectional TemplateDirectReconstruction TemplateDirectConversionModel
  TemplateConversion TemplateConversionTwoContexts TemplateConversionEnvironmentModel.
From MetaRocq.SetModel Require CandidateTyping.
From MetaRocq.SetModel Require Import LeanGuardBoundary.
From Partial Require Import Util Partial.
Import LeanGuardBoundary.
From MetaRocq.SetModel Require Import LeanGuardReconstruction.

(** Two definitions with different numbers of fixed arguments. The second
    matches its major argument, then inspects an earlier argument. *)
Module NonrecursiveBranches.
Definition matchU n t :=
  tCase info pred (tRel n) [mk_branch [] t; mk_branch [] u].
Definition leaf := matchU 1 u.
Definition result_ty := result (tRel 0).
Definition arrow A := tProd g_name g_sort g_sort U A.
Definition lam A t := tLambda g_name g_sort g_sort U A t.
Definition short : def sort term :=
  {| dname := g_name; dtype := arrow result_ty; dsort := g_sort; rarg := 0;
     dbody := lam result_ty (matchU 0 u) |}.
Definition long : def sort term :=
  {| dname := g_name; dtype := arrow (arrow result_ty); dsort := g_sort; rarg := 1;
     dbody := lam (arrow result_ty) (lam result_ty (matchU 0 leaf)) |}.
Definition pair := [short;long].
Definition raw := map template_erased_definition pair.
Example decisions :
  accepts pair = true /\ R.cast_free_block raw /\
  GuardDef.structural_guard Fix env pair = false /\ wf_fixpoint_gen (lookup_env env) pair = true.
Proof. vm_compute. repeat split. Qed.

Section Typed.
Context {gc : GuardChecker}.
Local Abbreviation base := (fix_context pair).
Local Abbreviation one := (base ,, arg).
Local Abbreviation two := (one ,, arg).
Local Ltac checked w := apply (ReplayObligations.check_sound Σ 8); [exact w|vm_compute; reflexivity].
Local Ltac bindU w := apply ReplayObligations.checked_binder; [reflexivity|checked w].

Section AllFlags.
Context {cf : checker_flags}.

Lemma typed_case Γ n t (w : wf_local Σ Γ)
    (scrut : Σ ⨾ Γ ⊢ tRel n : U)
    (sorted : Σ ⨾ Γ ⊢ result (tRel n) : tSort g_sort)
    (arm : Σ ⨾ Γ ⊢ t : U) :
  Σ ⨾ Γ ⊢ matchU n t : result (tRel n).
Proof.
  have ext : wf_local Σ (Γ ,, arg).
  { constructor; [exact w|]. apply ReplayObligations.checked_binder; [reflexivity|].
    apply (ReplayObligations.check_sound Σ 2); [exact w|vm_compute; reflexivity]. }
  have ctx : case_predicate_context ind md unit_body pred = [arg]
    by (apply eqb_eq; vm_compute; reflexivity).
  have eq : case_type (case_predicate_context ind md unit_body pred) pred [] (tRel n) = result (tRel n).
  { rw ctx. reflexivity. }
  rw -eq.
  - apply (type_Case Σ Γ info pred (tRel n) [mk_branch [] (t); mk_branch [] u] [] g_sort md unit_body).
    + split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
    + rw ctx. apply (ReplayObligations.check_sound Σ 2); [exact ext|vm_compute; reflexivity].
    + exact scrut.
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
    + rw eq. exact sorted.
Qed.

Lemma types_pair : All (on_def_type (lift_typing1 (typing Σ)) []) pair.
Proof.
  have empty : wf_local Σ [] by constructor.
  apply All_def_type_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor|checked empty|].
  econstructor 2 with (s:=g_sort); [repeat constructor|checked empty|constructor].
Qed.

Lemma base_wf : wf_local Σ base.
Proof.
  have empty : wf_local Σ [] by constructor.
  have w : wf_local Σ [vass g_name g_sort short.(dtype)].
  { constructor; [constructor|bindU empty]. }
  change (wf_local Σ [vass g_name g_sort long.(dtype);vass g_name g_sort short.(dtype)]).
  constructor; [exact w|bindU w].
Qed.

Local Lemma extend_pair Γ (w : wf_local Σ Γ) : wf_local Σ (Γ ,, arg).
Proof. constructor; [exact w|bindU w]. Qed.

Lemma leaf_U : Σ ⨾ two ⊢ leaf : U.
Proof.
  have w := extend_pair _ (extend_pair _ base_wf).
  apply (type_Conv _ _ _ (result (tRel 1)) _ g_sort).
  - apply typed_case; [exact w|checked w|checked w|checked w].
  - checked w.
  - refine (ReplayObligations.beta_result_sound Σ _ (result (tRel 1)) U g_sort w _).2.
    vm_compute. reflexivity.
Qed.

Lemma typed_short : Σ ⨾ base ⊢ short.(dbody) : short.(dtype).
Proof.
  have w := extend_pair _ base_wf.
  apply type_Lambda; [bindU base_wf|checked w|].
  apply typed_case; [exact w|checked w|checked w|checked w].
Qed.

Lemma typed_long : Σ ⨾ base ⊢ long.(dbody) : long.(dtype).
Proof.
  have w := extend_pair _ base_wf.
  have v := extend_pair _ w.
  apply type_Lambda; [bindU base_wf|checked w|].
  apply type_Lambda; [bindU w|checked v|].
  apply typed_case; [exact v|checked v|checked v|exact leaf_U].
Qed.

Lemma bodies_pair : All (on_def_body (lift_typing1 (typing Σ)) base []) pair.
Proof.
  apply All_def_body_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor|exact typed_short|checked base_wf|].
  econstructor 2 with (s:=g_sort); [repeat constructor|exact typed_long|checked base_wf|constructor].
Qed.
End AllFlags.
Section Trace.
Context {backend : template_split_backend decls (template_universes Σ)}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (valid : valid_instance md.(ind_universes) g_inst = true).
Local Abbreviation derives := (R.annotation_derivation (Σ := Σ) (declarations := decls)
  valid_sort valid_instance guard).
Local Ltac sort_bit w := apply sort_U; [exact valid|exact w].

Lemma trace_var Γ n (w : wf_local Σ Γ)
    (ty : Σ ⨾ Γ ⊢ tRel n : U)
    (run : template_direct_infer_terms decls (template_universes Σ) valid_sort valid_instance
      guard (Ast.tRel n) (trans_local Γ) ↦ Some (trans U)) :
  derives (ej_check Γ (Ast.tRel n) (tRel n) U).
Proof.
  eapply (R.checking _ _ _ _ _ _ U); [|left; reflexivity|exact ty].
  apply R.atom; try reflexivity; assumption.
Qed.

Lemma trace_result Γ (w : wf_local Σ Γ) :
  derives (ej_sort (Γ ,, arg) (trans result_ty) result_ty g_sort).
Proof.
  have v := extend _ w.
  eapply R.sorting; [|checked v].
  eapply (R.application _ _ _ _ (Ast.tLambda g_name (trans U) (trans U)) (Ast.tRel 0)).
  - apply R.abstraction; [sort_bit v|]. apply infer_U; [exact valid|exact (extend _ v)].
  - apply trace_var; [exact v|checked v|apply hasdef_ret].
  - apply hasdef_ret.
Qed.

Lemma trace_arrow Γ (w : wf_local Σ Γ) :
  derives (ej_sort Γ (trans (arrow result_ty)) (arrow result_ty) g_sort).
Proof.
  eapply R.sorting; [apply R.product; [sort_bit w|exact (trace_result _ w)]|checked w].
Qed.

Lemma trace_u Γ (w : wf_local Σ Γ) :
  derives (ej_check Γ (trans u) u (result u)).
Proof.
  eapply R.checking; [apply infer_u; [exact valid|exact w]|left; reflexivity|].
  apply ReplayObligations.beta_target_sound; [exact w|vm_compute; reflexivity].
Qed.

Lemma trace_case Γ n t (w : wf_local Σ Γ)
    (scrut : derives (ej_check Γ (Ast.tRel n) (tRel n) U))
    (arm : derives (ej_check Γ (trans t) t (result u))) :
  derives (ej_infer Γ (trans (matchU n t)) (matchU n t) (result (tRel n))).
Proof.
  have eq : case_predicate_context info.(ci_ind) md unit_body pred = [arg]
      by (apply eqb_eq; vm_compute; reflexivity).
  have e : case_type (case_predicate_context info.(ci_ind) md unit_body pred) pred [] (tRel n) =
    result (tRel n) by (rw eq; reflexivity).
  rw -e.
  eapply (R.elimination _ _ _ Γ info (template_erased_predicate pred) (Ast.tRel n) _ pred (tRel n) [mk_branch [] t; mk_branch [] u] md unit_body).
  - split; [apply lookup_global_Some_if_In; reflexivity|reflexivity].
  - rw eq. apply sort_U; [exact valid|exact (extend _ w)].
  - exact scrut.
  - apply R.branches_cons; [reflexivity| |].
    + cbn zeta.
      match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
        have ty : case_branch_type i m d p b mot k cd = ([],result u)
          by (apply eqb_eq; vm_compute; reflexivity) end.
      rw ty. exact arm.
    + apply R.branches_cons; [reflexivity| |apply R.branches_nil].
      cbn zeta.
      match goal with |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
        have ty : case_branch_type i m d p b mot k cd = ([],result (tConstruct ind 1 g_inst []))
          by (apply eqb_eq; vm_compute; reflexivity) end.
      rw ty. eapply R.checking; [apply infer_u; [exact valid|exact w]|left; reflexivity|].
      apply ReplayObligations.beta_target_sound; [exact w|vm_compute; reflexivity].
Qed.

Lemma trace_leaf : derives (ej_check two (trans leaf) leaf (result u)).
Proof.
  have w := extend _ (extend _ base_wf).
  eapply R.checking; [|left; reflexivity|].
  - apply trace_case; [exact w| |exact (trace_u _ w)].
    apply trace_var; [exact w|checked w|apply hasdef_ret].
  - apply (type_Conv _ _ _ U _ g_sort); [exact leaf_U|checked w|].
    apply conv_Sym. refine (ReplayObligations.beta_result_sound Σ _ (result u) U g_sort w _).2.
    vm_compute. reflexivity.
Qed.

Lemma trace_pair : derives (ej_mfix [] base raw pair).
Proof.
  have empty : wf_local Σ [] by constructor.
  have w := extend _ base_wf.
  have v := extend _ w.
  apply R.block_cons; [reflexivity|reflexivity|exact (trace_arrow _ empty)| |].
  - eapply R.checking; [|left; reflexivity|exact typed_short].
    apply R.abstraction; [sort_bit base_wf|].
    apply trace_case; [exact w| |exact (trace_u _ w)].
    apply trace_var; [exact w|checked w|apply hasdef_ret].
  - apply R.block_cons; [reflexivity|reflexivity| | |apply R.block_nil].
    + eapply R.sorting; [apply R.product; [sort_bit empty|exact (trace_arrow _ (extend _ empty))]|checked empty].
    + eapply R.checking; [|left; reflexivity|exact typed_long].
      apply R.abstraction; [sort_bit base_wf|].
      apply R.abstraction; [sort_bit w|].
      apply trace_case; [exact v| |exact trace_leaf].
      apply trace_var; [exact v|checked v|apply hasdef_ret].
Qed.
End Trace.
End Typed.

(** Replacing the inner match by an ambient method application gives a second
    accepted input. Its free variable survives every reannotation. *)
Definition method_arg := vass g_name g_sort fn.
Definition open_long : def sort term :=
  {| dname := g_name; dtype := long.(dtype); dsort := g_sort; rarg := 1;
     dbody := lam (arrow result_ty) (lam result_ty (matchU 0 (tApp g_name g_sort g_sort U U (tRel 4) u))) |}.
Definition open_pair := [short;open_long].
Definition open_raw := map template_erased_definition open_pair.

Example no_recursive_calls :
  avoids_binders 2 0 short.(dbody) = true /\
  avoids_binders 2 0 open_long.(dbody) = true.
Proof. vm_compute. split; reflexivity. Qed.

Example open_accepted : local_guard false (trans_local [method_arg]) open_raw = true.
Proof. vm_compute. reflexivity. Qed.

Example open_cast_free : R.cast_free_block open_raw.
Proof. vm_compute. repeat split. Qed.

Section OpenTyping.
Context {cf : checker_flags} {gc : GuardChecker}.
Local Ltac checked w := apply (ReplayObligations.check_sound Σ 8); [exact w|vm_compute; reflexivity].
Local Ltac bindU w := apply ReplayObligations.checked_binder; [reflexivity|checked w].

Lemma ambient_wf : wf_local Σ [method_arg].
Proof. have w : wf_local Σ [] by constructor. constructor; [exact w|bindU w]. Qed.

Lemma open_types : All (on_def_type (lift_typing1 (typing Σ)) [method_arg]) open_pair.
Proof.
  apply All_def_type_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor|checked ambient_wf|].
  econstructor 2 with (s:=g_sort); [repeat constructor|checked ambient_wf|constructor].
Qed.

Lemma open_bodies :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context open_pair) [method_arg]) open_pair.
Proof.
  have w : wf_local Σ [vass g_name g_sort short.(dtype);method_arg].
  { constructor; [exact ambient_wf|bindU ambient_wf]. }
  have b : wf_local Σ ([method_arg] ,,, fix_context open_pair).
  { constructor; [exact w|bindU w]. }
  have x := extend_pair _ b. have y := extend_pair _ x.
  apply All_def_body_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor| |checked b|].
  - apply type_Lambda; [bindU b|checked x|].
    apply typed_case; [exact x|checked x|checked x|checked x].
  - econstructor 2 with (s:=g_sort); [repeat constructor| |checked b|constructor].
    apply type_Lambda; [bindU b|checked x|].
    apply type_Lambda; [bindU x|checked y|].
    apply typed_case; [exact y|checked y|checked y|checked y].
Qed.
End OpenTyping.

(** The open example is already the direct view of its bidirectional
    source. There are no casts, omitted indices or applied rules. *)
Module Bidirectional.
Import PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction PCUICSafeConversionComplete.
Local Existing Instance lean_template_guard.

Example open_view :
  template_guard_view Σ ds open_raw = open_raw /\
  LeanGuard.block open_raw = open_raw /\
  template_structural_fix_guard ds open_raw = false /\
  TemplateDirectListGuard.DirectList.guard 1 ds open_raw = true /\
  wf_fixpoint Σ open_pair.
Proof. vm_compute. repeat split. Qed.

(** The different structural positions force the descent route. The
    second member uses a checked cast whose type calls it on the original
    argument. *)
Definition two_args : def sort term :=
  {| dname := g_name; dtype := long.(dtype); dsort := g_sort; rarg := 1;
     dbody := lam (arrow result_ty) (lam result_ty (matchU 0 u)) |}.

Definition hidden_let := tLetIn g_name g_sort u U u (hidden 1).
Definition source_let := Ast.tLetIn g_name (trans u) (trans U)
    (Ast.tCast (trans u) Cast (trans (hidden 1))).
Definition source_match t := Ast.tCase info (template_erased_predicate pred) (Ast.tRel 0)
    [{| Ast.bcontext := []; Ast.bbody := t |}; {| Ast.bcontext := []; Ast.bbody := trans u |}].
Definition cast_def : def sort term :=
  {| dname := g_name; dtype := fn; dsort := g_sort; rarg := 0;
     dbody := lam U (matchU 0 hidden_let) |}.
Definition cast_pair := [two_args;cast_def].
Definition cast_input := [template_erased_definition two_args;
  {| TemplateBasicAst.dname := g_name; TemplateBasicAst.dtype := trans fn;
     TemplateBasicAst.dbody := Ast.tLambda g_name (trans U) (Ast.tCast (source_match source_let) Cast (trans U));
     TemplateBasicAst.rarg := 0 |}].
Example accepted_cast :
  template_guard_view Σ ds cast_input = map template_erased_definition cast_pair /\
  accepts cast_pair = true /\ wf_fixpoint Σ cast_pair /\
  GuardDef.structural_guard Fix env cast_pair = false.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The ordinary typing premises also hold, independently of the
    particular checker used for the outer fixpoint. *)
Section CastTyping.
Context {cf : checker_flags} {gc : GuardChecker}.
Local Ltac checked w := apply (ReplayObligations.check_sound Σ 8); [exact w|vm_compute; reflexivity].
Local Ltac bindU w := apply ReplayObligations.checked_binder; [reflexivity|checked w].

Lemma cast_types : All (on_def_type (lift_typing1 (typing Σ)) []) cast_pair.
Proof.
  have empty : wf_local Σ [] by constructor.
  apply All_def_type_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor|checked empty|].
  econstructor 2 with (s:=g_sort); [repeat constructor|checked empty|constructor].
Qed.

Local Lemma cast_context : wf_local Σ (fix_context cast_pair).
Proof.
  have empty : wf_local Σ [] by constructor.
  have w : wf_local Σ [vass g_name g_sort long.(dtype)].
  { constructor; [exact empty|bindU empty]. }
  constructor; [exact w|bindU w].
Qed.

Local Lemma let_typed :
  Σ ⨾ fix_context cast_pair ,, arg ⊢ hidden_let : U.
Proof.
  have w := extend_pair _ cast_context.
  have binding : lift_typing typing Σ (fix_context cast_pair ,, arg)
    (Judge (Some u) U (Some g_sort) (Some g_name.(binder_relevance))).
  { split; [checked w|exists g_sort; split; [checked w|repeat constructor]]. }
  have ext : wf_local Σ ((fix_context cast_pair ,, arg) ,, vdef g_name g_sort u U)
    by (constructor; [exact w|exact binding]).
  apply (type_Conv _ _ _ (hidden 0) _ g_sort).
  - apply (type_LetIn _ _ g_name u U u (hidden 1) g_sort g_sort).
    + exact binding.
    + checked ext.
    + apply ReplayObligations.beta_target_sound; [exact ext|vm_compute; reflexivity].
  - checked w.
  - exact (ReplayObligations.beta_result_sound Σ _ (hidden 0) U g_sort w eq_refl).2.
Qed.

Lemma cast_bodies :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context cast_pair) []) cast_pair.
Proof.
  have b := cast_context. have x := extend_pair _ b. have y := extend_pair _ x.
  apply All_def_body_of_c.
  econstructor 2 with (s:=g_sort); [repeat constructor| |checked b|].
  - apply type_Lambda; [bindU b|checked x|].
    apply type_Lambda; [bindU x|checked y|].
    apply typed_case; [exact y|checked y|checked y|checked y].
  - econstructor 2 with (s:=g_sort); [repeat constructor| |checked b|constructor].
    apply type_Lambda; [bindU b|checked x|].
    apply (type_Conv _ _ _ result_ty _ g_sort).
    + apply typed_case; [exact x|checked x|checked x|exact let_typed].
    + checked x.
    + exact (ReplayObligations.beta_result_sound Σ _ result_ty U g_sort x eq_refl).2.
Qed.
End CastTyping.

Section Derivation.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf gc}.
Local Abbreviation well := (@environment_wf cf gc).
Context (inj : DeepTypeCtorInjStatement Σ) (heads : DeclarativeNeutralInjectivity Σ)
  (norm : TypingCertificates.DeepNormalizationIn Σ) (cmp : DeclarativeComparisonInjectivity Σ).
Local Abbreviation derives := (TemplateBidirectional.annotation_derivation well inj heads norm cmp).
Local Ltac checked w := apply (ReplayObligations.check_sound Σ 8); [exact w|vm_compute; reflexivity].

Local Lemma declared : declared_inductive Σ ind md unit_body.
Proof. split; [apply lookup_global_Some_if_In|]; reflexivity. Qed.

Local Lemma same Γ t T s (ty : typing Σ Γ T (tSort s))
    (infer : derives (ej_infer Γ (trans t) t T)) :
  derives (ej_check Γ (trans t) t T).
Proof.
  eapply annotate_check with (hinferred := ty) (hexpected := ty).
  - exact infer.
  - apply isconv_term_view_reflexive.
Qed.

Local Lemma infer_bit Γ : derives (ej_infer Γ (trans U) U (tSort g_sort)).
Proof.
  have h : derives (ej_infer Γ (trans U) U (tSort (subst_instance_sort [] Sort.type0))).
  { exact (annotate_Ind well inj heads norm cmp Γ ind g_inst [] [] md unit_body
      declared eq_refl (annotate_arguments_nil _ _ _ _ _ Γ)). }
  now rw subst_instance_sort_type0 in h.
Qed.

Local Lemma sort_bit Γ : derives (ej_sort Γ (trans U) U g_sort).
Proof. eapply annotate_sort; [apply infer_bit|apply dn_red_refl]. Qed.

Local Lemma ctor Γ k cd (at_k : nth_error unit_body.(ind_ctors) k = Some cd)
    (ty : cstr_node_type ind md cd g_inst [] = U)
    (empty : cstr_telescope ind md cd g_inst = []) :
  derives (ej_infer Γ (trans (tConstruct ind k g_inst [])) (tConstruct ind k g_inst []) U).
Proof.
  rw -ty. refine (annotate_Construct well inj heads norm cmp Γ ind k g_inst [] []
    md unit_body cd (conj declared at_k) eq_refl _).
  rw empty. constructor.
Qed.

Local Lemma sort_result Γ x (w : wf_local Σ Γ)
    (hx : derives (ej_infer Γ (trans x) x U)) :
  derives (ej_sort Γ (trans (result x)) (result x) g_sort).
Proof.
  eapply annotate_sort; [|apply dn_red_refl].
  refine (annotate_App _ _ _ _ _ _ (Ast.tLambda g_name (trans U) (trans U))
    (trans x) _ _ _ _ _ _ _ _ _).
  - eapply annotate_product; [|apply dn_red_refl].
    apply annotate_Lambda; [apply sort_bit|reflexivity|apply infer_bit|].
    eapply annotate_sort; [apply annotate_Sort, wf_sort_type0|apply dn_red_refl].
  - apply (same _ _ _ g_sort); [checked w|exact hx].
Qed.
Local Abbreviation hi := (tConstruct ind 1 g_inst []).
Local Lemma infer_u Γ : derives (ej_infer Γ (trans u) u U).
Proof. exact (ctor Γ 0 ctor0 eq_refl eq_refl eq_refl). Qed.
Local Lemma infer_hi Γ : derives (ej_infer Γ (trans hi) hi U).
Proof. exact (ctor Γ 1 ctor1 eq_refl eq_refl eq_refl). Qed.

Local Lemma check_arm Γ t x (w : wf_local Σ Γ)
    (beta : ReplayObligations.beta_result Σ Γ (result x) = Some (U,g_sort))
    (ht : derives (ej_infer Γ (trans t) t U)) :
  derives (ej_check Γ (trans t) t (result x)).
Proof.
  destruct (ReplayObligations.beta_result_sound Σ _ _ _ _ w beta) as [sorted cv].
  have bit : typing Σ Γ U (tSort g_sort) by checked w.
  refine (annotate_check _ _ _ _ _ _ _ _ U (result x) g_sort bit sorted ht _).
  apply (isconv_term_view_iff _ _ _ _ _ _ _ _).2. apply sq. now apply conv_Sym.
Qed.

Local Abbreviation ctx Γ := (Γ ,, arg).
Local Lemma infer_x Γ : derives (ej_infer (ctx Γ) (Ast.tRel 0) (tRel 0) U).
Proof. exact (annotate_Rel well inj heads norm cmp (ctx Γ) 0 arg eq_refl). Qed.

Local Ltac branch_result x :=
  cbn zeta; match goal with
  | |- context [case_branch_type ?i ?m ?d ?p ?b ?mot ?k ?cd] =>
    let e := fresh "e" in assert (e : case_branch_type i m d p b mot k cd = ([], result x))
      by (apply eqb_eq; vm_compute; reflexivity); rw e end.

Local Lemma infer_match_checked Γ raw_arm t (w : wf_local Σ (ctx Γ))
    (ht : derives (ej_check (ctx Γ) raw_arm t (result u))) :
  derives (ej_infer (ctx Γ) (source_match raw_arm) (matchU 0 t) result_ty).
Proof.
  have pcx : case_predicate_context ind md unit_body pred = [arg]
    by (apply eqb_eq; vm_compute; reflexivity).
  change result_ty with (case_type [arg] pred [] (tRel 0)). rw -pcx.
  refine (annotate_Case well inj heads norm cmp (ctx Γ) info
    {| Ast.puinst := g_inst; Ast.pparams := []; Ast.pcontext := [g_name];
       Ast.preturn := trans U; Ast.pinvert := Some [] |} pred (Ast.tRel 0) (tRel 0)
    [{| Ast.bcontext := []; Ast.bbody := raw_arm |}; {| Ast.bcontext := []; Ast.bbody := trans u |}]
    [mk_branch [] t; mk_branch [] u] [] g_sort md unit_body
    declared eq_refl eq_refl _ _ _ _ _ _ _ _ _).
  - constructor; try reflexivity.
    + split; [reflexivity|]. constructor; [reflexivity|constructor].
    + constructor; [|constructor]. constructor. reflexivity.
  - repeat constructor.
  - constructor.
  - cbn zeta. rw pcx. apply annotate_context_ass; [constructor|apply sort_bit|reflexivity].
  - apply sort_bit.
  - eapply annotate_inductive; [apply infer_x|apply dn_red_refl].
  - constructor.
  - cbn zeta. rw pcx.
    apply annotate_branches_cons; [reflexivity|constructor|constructor| | |].
    + branch_result u. exact ht.
    + branch_result u. exact (sort_result _ _ w (infer_u _)).
    + apply annotate_branches_cons; [reflexivity|constructor|constructor| | |constructor].
      * branch_result (tConstruct ind 1 g_inst []). exact (check_arm _ _ hi w eq_refl (infer_u _)).
      * branch_result (tConstruct ind 1 g_inst []). exact (sort_result _ _ w (infer_hi _)).
  - cbn zeta. rw pcx. exact (sort_result _ (tRel 0) w (infer_x _)).
Qed.

Local Lemma infer_match Γ t (w : wf_local Σ (ctx Γ))
    (ht : derives (ej_infer (ctx Γ) (trans t) t U)) :
  derives (ej_infer (ctx Γ) (trans (matchU 0 t)) (matchU 0 t) result_ty).
Proof. exact (infer_match_checked Γ _ t w (check_arm _ _ u w eq_refl ht)). Qed.

Local Lemma sort_arrow Γ (w : wf_local Σ Γ) :
  derives (ej_sort Γ (trans (arrow result_ty)) (arrow result_ty) g_sort).
Proof.
  eapply annotate_sort; [|apply dn_red_refl].
  replace (tSort g_sort) with (tSort (Sort.sort_of_product g_sort g_sort))
    by (apply eqb_eq; vm_compute; reflexivity).
  apply annotate_Prod; [apply sort_bit|reflexivity|].
  exact (sort_result _ (tRel 0) (extend_pair _ w) (infer_x _)).
Qed.

Local Lemma sort_long Γ (w : wf_local Σ Γ) :
  derives (ej_sort Γ (trans (arrow (arrow result_ty))) (arrow (arrow result_ty)) g_sort).
Proof.
  eapply annotate_sort; [|apply dn_red_refl].
  replace (tSort g_sort) with (tSort (Sort.sort_of_product g_sort g_sort))
    by (apply eqb_eq; vm_compute; reflexivity).
  apply annotate_Prod; [apply sort_bit|reflexivity|exact (sort_arrow _ (extend_pair _ w))].
Qed.

Local Abbreviation base := ([method_arg] ,,, fix_context open_pair).
Local Abbreviation app := (tApp g_name g_sort g_sort U U (tRel 4) u).
Local Lemma infer_method (w : wf_local Σ (ctx (ctx base))) :
  derives (ej_infer (ctx (ctx base)) (trans app) app U).
Proof.
  refine (annotate_App _ _ _ _ _ _ (Ast.tRel 4) (trans u) _ _ _ _ _ _ _ _ _).
  - eapply annotate_product; [|apply dn_red_refl].
    exact (annotate_Rel well inj heads norm cmp (ctx (ctx base)) 4 method_arg eq_refl).
  - apply (same _ _ _ g_sort); [checked w|apply infer_u].
Qed.

Theorem open_reannotates :
  derives (ej_mfix [method_arg] (fix_context open_pair) open_raw open_pair).
Proof.
  have w : wf_local Σ [vass g_name g_sort short.(dtype);method_arg].
  { constructor; [exact ambient_wf|apply ReplayObligations.checked_binder; [reflexivity|checked ambient_wf]]. }
  have b : wf_local Σ base.
  { constructor; [exact w|apply ReplayObligations.checked_binder; [reflexivity|checked w]]. }
  have x := extend_pair _ b. have y := extend_pair _ x.
  apply annotate_mfix_cons;
    [reflexivity|reflexivity|exact (sort_arrow _ ambient_wf)|reflexivity|exact (sort_arrow _ b)| |].
  - apply (same base short.(dbody) short.(dtype) g_sort); [checked b|].
    apply annotate_Lambda; [apply sort_bit|reflexivity|exact (infer_match _ _ x (infer_u _))|].
    exact (sort_result _ (tRel 0) x (infer_x _)).
  - apply annotate_mfix_cons;
      [reflexivity|reflexivity|exact (sort_long _ ambient_wf)|reflexivity|exact (sort_long _ b)| |constructor].
    apply (same base open_long.(dbody) long.(dtype) g_sort); [checked b|].
    apply annotate_Lambda; [apply sort_bit|reflexivity| |exact (sort_arrow _ x)].
    apply annotate_Lambda; [apply sort_bit|reflexivity|exact (infer_match _ _ y (infer_method y))|].
    exact (sort_result _ (tRel 0) y (infer_x _)).
Qed.
Local Abbreviation block_ctx := (fix_context cast_pair).
Local Abbreviation branch_ctx := (block_ctx ,, arg).
Local Abbreviation let_ctx := (branch_ctx ,, vdef g_name g_sort u U).

Local Lemma hidden_sorted (w : wf_local Σ let_ctx) :
  derives (ej_sort let_ctx (trans (hidden 1)) (hidden 1) g_sort).
Proof.
  unfold hidden. apply sort_result; [exact w|].
  refine (annotate_App _ _ _ _ _ _ (Ast.tRel 2) (Ast.tRel 1) _ _ _ _ _ _ _ _ _).
  - eapply annotate_product; [|apply dn_red_refl].
    exact (annotate_Rel well inj heads norm cmp let_ctx 2 method_arg eq_refl).
  - apply (same _ (tRel 1) U g_sort); [checked w|].
    exact (annotate_Rel well inj heads norm cmp let_ctx 1 arg eq_refl).
Qed.

Local Lemma hidden_arm (w : wf_local Σ branch_ctx) :
  derives (ej_check branch_ctx source_let hidden_let (result u)).
Proof.
  have ext : wf_local Σ let_ctx.
  { constructor; [exact w|]. split; [checked w|exists g_sort; split; [checked w|repeat constructor]]. }
  destruct (ReplayObligations.beta_result_sound Σ let_ctx (hidden 1) U g_sort ext eq_refl)
    as [ty cv].
  destruct (ReplayObligations.beta_result_sound Σ branch_ctx (hidden 0) U g_sort w eq_refl)
    as [ty0 cv0].
  destruct (ReplayObligations.beta_result_sound Σ branch_ctx (result u) U g_sort w eq_refl)
    as [tyu cvu].
  refine (annotate_check _ _ _ _ _ _ _ _ _ _ _ ty0 tyu _ _).
  - eapply annotate_LetIn.
    + apply sort_bit.
    + reflexivity.
    + apply (same _ _ _ g_sort); [checked w|apply infer_u].
    + eapply annotate_Cast; [exact (hidden_sorted ext)|].
      have bit : typing Σ let_ctx U (tSort g_sort) by checked ext.
      refine (annotate_check _ _ _ _ _ _ _ _ _ _ _ bit ty (infer_u _) _).
      apply (isconv_term_view_iff _ _ _ _ _ _ _ _).2. apply sq. now apply conv_Sym.
    + exact (hidden_sorted ext).
  - apply (isconv_term_view_iff _ _ _ _ _ _ _ _).2. apply sq.
    eapply conv_Trans; [exact (PCUICClosedTyp.wf_local_closed_context (wfΣ := well) w)|exact cv0|now apply conv_Sym].
Qed.

Local Lemma sort_fn Γ : derives (ej_sort Γ (trans fn) fn g_sort).
Proof.
  eapply annotate_sort; [|apply dn_red_refl].
  replace (tSort g_sort) with (tSort (Sort.sort_of_product g_sort g_sort))
    by (apply eqb_eq; vm_compute; reflexivity).
  apply annotate_Prod; [apply sort_bit|reflexivity|apply sort_bit].
Qed.

Theorem cast_reannotates :
  derives (ej_mfix [] block_ctx cast_input cast_pair).
Proof.
  have empty : wf_local Σ [] by constructor.
  have b := @cast_context cf gc.
  have x := extend_pair _ b. have y := extend_pair _ x.
  apply annotate_mfix_cons;
    [reflexivity|reflexivity|exact (sort_long _ empty)|reflexivity|exact (sort_long _ b)| |].
  - apply (same block_ctx two_args.(dbody) long.(dtype) g_sort); [checked b|].
    apply annotate_Lambda; [apply sort_bit|reflexivity| |exact (sort_arrow _ x)].
    apply annotate_Lambda; [apply sort_bit|reflexivity|exact (infer_match _ _ y (infer_u _))|].
    exact (sort_result _ (tRel 0) y (infer_x _)).
  - apply annotate_mfix_cons;
      [reflexivity|reflexivity|apply sort_fn|reflexivity|apply sort_fn| |constructor].
    have sorted : typing Σ block_ctx fn (tSort g_sort) by checked b.
    eapply annotate_check with (hinferred := sorted) (hexpected := sorted);
      [|apply isconv_term_view_reflexive].
    apply annotate_Lambda; [apply sort_bit|reflexivity| |apply sort_bit].
    eapply annotate_Cast; [apply sort_bit|].
    destruct (ReplayObligations.beta_result_sound Σ branch_ctx result_ty U g_sort x eq_refl)
      as [ty cv].
    have bit : typing Σ branch_ctx U (tSort g_sort) by checked x.
    refine (annotate_check _ _ _ _ _ _ _ _ _ _ _ ty bit
      (infer_match_checked _ _ _ x (hidden_arm x)) _).
    apply (isconv_term_view_iff _ _ _ _ _ _ _ _).2. now apply sq.
Qed.

(** A cast-free source can also put a recursive call in an inferred
    annotation. Applying [fun z => match z return Bit with ... end] to
    [f x] substitutes the call into the result type. The enclosing lambda
    records that type before conversion to its declared codomain. This
    example is about recovery, before the outer guard is invoked. *)
Definition self_call := tApp g_name g_sort g_sort U U (tRel 1) (tRel 0).
Definition apply_match := tApp g_name g_sort g_sort U result_ty short.(dbody) self_call.
Definition inferred_def : def sort term :=
  {| dname := g_name; dtype := fn; dsort := g_sort; rarg := 0;
     dbody := lam (hidden 0) apply_match |}.
Definition inferred_pair := [two_args; inferred_def].
Definition inferred_input := map template_erased_definition inferred_pair.

Example inferred_cache :
  R.cast_free_block inferred_input /\
  template_guard_view Σ ds inferred_input = inferred_input /\
  wf_fixpoint Σ inferred_pair /\
  inferred_def.(dbody) = lam (result self_call) apply_match /\
  avoids_binders 2 2 result_ty = true /\
  avoids_binders 1 0 result_ty = false /\
  subst0 [self_call] result_ty = result self_call /\
  avoids_binders 2 1 (result self_call) = false.
Proof. vm_compute. repeat split. Qed.

Theorem cast_free_reannotates :
  derives (ej_mfix [] (fix_context inferred_pair) inferred_input inferred_pair).
Proof.
  have empty : wf_local Σ [] by constructor.
  have b := @cast_context cf gc.
  have x := extend_pair _ b. have y := extend_pair _ x.
  apply annotate_mfix_cons;
    [reflexivity|reflexivity|exact (sort_long _ empty)|reflexivity|exact (sort_long _ b)| |].
  - apply (same block_ctx two_args.(dbody) long.(dtype) g_sort); [checked b|].
    apply annotate_Lambda; [apply sort_bit|reflexivity| |exact (sort_arrow _ x)].
    apply annotate_Lambda; [apply sort_bit|reflexivity|exact (infer_match _ _ y (infer_u _))|].
    exact (sort_result _ (tRel 0) y (infer_x _)).
  - apply annotate_mfix_cons;
      [reflexivity|reflexivity|apply sort_fn|reflexivity|apply sort_fn| |constructor].
    have call : derives (ej_infer branch_ctx (trans self_call) self_call U).
    { refine (annotate_App _ _ _ _ _ _ (Ast.tRel 1) (Ast.tRel 0) _ _ _ _ _ _ _ _ _).
      - eapply annotate_product; [|apply dn_red_refl].
        exact (annotate_Rel well inj heads norm cmp branch_ctx 1 method_arg eq_refl).
      - apply (same _ (tRel 0) U g_sort); [checked x|apply infer_x]. }
    have sorted : typing Σ block_ctx fn (tSort g_sort) by checked b.
    have inferred : typing Σ block_ctx (arrow (hidden 0)) (tSort g_sort) by checked b.
    refine (annotate_check _ _ _ _ _ _ _ _ _ _ _ inferred sorted _ _).
    + apply annotate_Lambda; [apply sort_bit|reflexivity| |exact (sort_result _ self_call x call)].
      refine (annotate_App _ _ _ _ _ _ (trans short.(dbody)) (trans self_call)
        _ _ _ _ _ _ _ _ _).
      * eapply annotate_product; [|apply dn_red_refl].
        apply annotate_Lambda; [apply sort_bit|reflexivity|exact (infer_match _ _ y (infer_u _))|].
        exact (sort_result _ (tRel 0) y (infer_x _)).
      * apply (same _ self_call U g_sort); [checked x|exact call].
    + apply (isconv_term_view_iff _ _ _ _ _ _ _ _).2. apply sq.
      replace (tSort g_sort) with (tSort (Sort.sort_of_product g_sort g_sort))
        by (apply eqb_eq; vm_compute; reflexivity).
      apply conv_Prod; [reflexivity|apply eq_sort_refl|apply wf_sort_type0|
        apply eq_sort_refl|apply wf_sort_type0| | |].
      * apply ReplayObligations.checked_binder; [reflexivity|checked b].
      * apply conv_Refl. checked b.
      * exact (ReplayObligations.beta_result_sound Σ _ (hidden 0) U g_sort x eq_refl).2.
Qed.
End Derivation.

(** The direct cast view and erasure agree. The discrepancy is the extra
    descent path in Lean, independent of successful annotation recovery. *)
Theorem compatibility_requires_open
    {cf : checker_flags} {gc : GuardChecker}
    {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf gc}
    (assumptions : direct_kernel_assumptions)
    (compatible : TemplateGuardCompatibility) :
  fix_guard Σ [method_arg] open_pair.
Proof.
  pose well := @environment_wf cf gc.
  destruct (kernel_injectivity assumptions Σ well) as [i].
  destruct (kernel_normalization assumptions Σ well) as [n].
  destruct (kernel_comparison assumptions Σ well) as [c].
  pose proof (@open_reannotates cf gc gcc i (comparison_neutral_injectivity c) n c) as trace.
  apply (proj1 (@template_guard_iff cf gc _ _ gcc lean_template_guard compatible
    Σ ds false [method_arg] open_raw open_pair well i
    (comparison_neutral_injectivity c) n c translated ambient_wf trace)).
  rw (proj1 open_view). exact (proj1 (andb_prop _ _ open_accepted)).
Qed.
End Bidirectional.

(** Every possible PCUIC typing of a nonempty structural representative
    forces the structural check on the erased input itself. *)
Module StructuralBoundary.
Local Existing Instance structural_guard_checker.
Section Flags.
Context {cf : checker_flags}
  {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf structural_guard_checker}.

Theorem structural_incompatible (assumptions : direct_kernel_assumptions) :
  ~ @TemplateGuardCompatibility cf structural_guard_checker _ _ gcc lean_template_guard.
Proof.
  intro compatible.
  have guard := Bidirectional.compatibility_requires_open assumptions compatible.
  apply structural_guard_spec in guard. vm_compute in guard. discriminate.
Qed.

(** Even excluding every recursive reference in the annotated bodies
    cannot account for Lean's additional descent route. *)
Theorem independent_not_sound (assumptions : direct_kernel_assumptions) :
  ~ @guard_sound_on cf structural_guard_checker _ _ gcc lean_template_guard
      (fun _ _ _ _ _ out =>
        forall d, In d out -> avoids_binders #|out| 0 d.(dbody) = true).
Proof.
  intro sound. pose well := @environment_wf cf structural_guard_checker.
  destruct (kernel_injectivity assumptions Σ well) as [i].
  destruct (kernel_normalization assumptions Σ well) as [n].
  destruct (kernel_comparison assumptions Σ well) as [c].
  have trace := @Bidirectional.open_reannotates cf structural_guard_checker gcc i
    (PCUICNormalComparisonInduction.comparison_neutral_injectivity c) n c.
  destruct Bidirectional.open_view as [view [_ [_ [_ shape]]]].
  have free : forall d, In d open_pair -> avoids_binders #|open_pair| 0 d.(dbody) = true.
  { intros d [<-|[<-|[]]]; reflexivity. }
  have yes := proj1 (andb_prop _ _ open_accepted).
  have gd := sound Σ ds false [method_arg] open_raw open_pair well i n c
    translated ambient_wf (((free, trace), open_types), open_bodies) view shape.
  rw view in gd. specialize (gd yes).
  apply structural_guard_spec in gd. vm_compute in gd. discriminate.
Qed.

Lemma representative_requires_structural (assumptions : direct_kernel_assumptions)
    (Ξ : global_env_ext) decls Γ mf (well : wf Ξ)
    (tr : staged_declarations_translation Ξ.1.(declarations) decls)
    (nonempty : mf <> [])
    (rep : direct_recursive_representative (Σ := Ξ) Γ false mf) :
  template_structural_fix_guard decls (map template_erased_definition mf) = true.
Proof.
  destruct rep as [[chosen [same ready]]].
  destruct chosen as [|d rest].
  - destruct mf; [contradiction|discriminate].
  - destruct (PCUICAlphaAdmissible.inversion_tFix (wfΣ := well) (ready 0 d eq_refl))
      as (decl & local & gd & selected & types & bodies & shape & obs).
    rw -same. exact (proj2 (template_structural_fix_guard_of_typed well assumptions
      decls Γ _ tr types bodies) gd).
Qed.

Lemma no_representative (assumptions : direct_kernel_assumptions) :
  ~ direct_recursive_representative (Σ := Σ) [] false pair.
Proof.
  intro rep.
  have test := representative_requires_structural assumptions Σ ds [] pair
    environment_wf translated ltac:(discriminate) rep.
  vm_compute in test. discriminate.
Qed.

Lemma accepted_without_witness (assumptions : direct_kernel_assumptions) :
  ~ direct_recursive_witness_at (Σ := Σ) local_guard [] false raw.
Proof.
  intro at_pair. apply (no_representative assumptions).
  exact (at_pair pair eq_refl localenv_nil types_pair bodies_pair (proj1 decisions)).
Qed.
End Flags.

Theorem structural_certificate_fails sprop :
  ~ @direct_kernel_environment_certificate structural_guard_checker lean_template_guard sprop.
Proof.
  intros [cf gcc blocks _ assumptions].
  apply (@accepted_without_witness cf gcc assumptions).
  exact (blocks Σ ds environment_wf translated [] false raw).
Qed.
End StructuralBoundary.

Module Replay (Z : IZFU) (C : ChoiceOp Z).
Module Direct := LeanReplayDirect.LeanReplayDirect Z C.
Module Select := Direct.Select.
Module M := Direct.R.
Import Bidirectional.
Local Instance gc : GuardChecker := M.replay_guard (M.bounded_stages M.completed_stage).
(** A checked cast leaves its type on the annotated let. The recursive
    reference is invisible in the cast view and blocks independent replay. *)
Example cast_alignment_fails :
  M.alignment_at M.completed_stage Σ [] cast_pair (ReplayDepth.ReplayDepth.bound cast_pair) = false /\
  ~ fix_guard Σ [] cast_pair.
Proof. vm_compute. split; [reflexivity|discriminate]. Qed.

(** Changing just the cached result type of the let from a beta redex
    to its contractum preserves the guard input and restores alignment. *)
Definition reduced_pair := [two_args;
  {| dname := g_name; dtype := fn; dsort := g_sort; rarg := 0;
     dbody := lam U (matchU 0 (tLetIn g_name g_sort u U u U)) |}].

Example hidden_recursion_detected :
  no_hidden_recursion cast_pair = false /\ no_hidden_recursion reduced_pair = true.
Proof. vm_compute. split; reflexivity. Qed.

Example reduced_alignment :
  map template_erased_definition reduced_pair = template_guard_view Σ ds cast_input /\
  avoids_binders 2 0 cast_def.(dbody) = false /\
  M.alignment_at M.completed_stage Σ [] reduced_pair (ReplayDepth.ReplayDepth.bound reduced_pair) = true /\
  fix_guard Σ [] reduced_pair.
Proof. vm_compute. repeat split. Qed.

(** The same open source is covered by staged replay. Its alignment
    check succeeds on the body using the ambient method. *)
Example open_alignment :
  M.alignment_at M.completed_stage Σ [method_arg] open_pair
    (ReplayDepth.ReplayDepth.bound open_pair) = true.
Proof.
  apply (M.alignment_independent M.completed_stage Σ ds [method_arg]
    open_pair key md g_inst).
  - reflexivity.
  - exact (proj2 (proj2 (proj2 (proj2 open_view)))).
  - reflexivity.
  - apply Nat.lt_0_succ.
  - reflexivity.
  - left. exact (proj1 (proj2 (proj2 open_view))).
  - intros [|[|[|k]]] d nth; try discriminate; injection nth as <-.
    + split; [exists ind, []; reflexivity|].
      split; [reflexivity|]. split; [eexists; reflexivity|exact (proj1 no_recursive_calls)].
    + split; [exists ind, []; reflexivity|].
      split; [reflexivity|]. split; [eexists; reflexivity|exact (proj2 no_recursive_calls)].
Qed.

Section OpenReplay.
Context {cf : checker_flags}.
Example open_replay_iff :
  @template_guard lean_template_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    ds false (trans_local [method_arg]) (template_guard_view Σ ds open_raw) = true <->
  fix_guard Σ [method_arg] open_pair.
Proof.
  apply (M.lean_replay_guard_view_iff M.completed_stage Σ ds [method_arg]
    open_raw open_pair key md g_inst); [| | | | |exact open_alignment]; vm_compute; reflexivity.
Qed.

Theorem typed_open i d (sel : nth_error open_pair i = Some d) :
  Σ ⨾ [method_arg] ⊢ tFix open_pair i : d.(dtype).
Proof.
  apply (type_Fix Σ [method_arg] open_pair i d).
  - exact (wf_local_c_of_wf_local ambient_wf).
  - apply open_replay_iff. vm_compute. reflexivity.
  - exact sel.
  - exact (All_def_type_c_of open_types).
  - exact (All_def_body_c_of open_bodies).
  - vm_compute. reflexivity.
  - apply (ReplayCases.complete Σ [method_arg] open_pair _ ambient_wf open_bodies).
    have empty : ReplayCases.remaining Σ [method_arg] open_pair
        (guard_obligations Σ open_pair) = [] by (vm_compute; reflexivity).
    rw empty. constructor.
  - apply (CandidateTyping.CandidateTyping.domains_check_sound Σ [method_arg] open_pair);
      [exact (CandidateTyping.CandidateTyping.bodies_context Σ _ _ ambient_wf open_bodies)|vm_compute; reflexivity].
Qed.

End OpenReplay.

(** Both the plain and annotation-dependent blocks have the same verdict
    as their Template erasures. The latter still owes typing obligations. *)
Section Synchronized.
Local Instance sync : GuardChecker := M.pcuic_lean_guard.
Context {cf : checker_flags}.
Example synchronized_cast :
  fix_guard Σ [] cast_pair /\ fix_guard Σ [] reduced_pair /\
  guard_obligations Σ cast_pair = [FixShape.annotation_mismatch].
Proof. vm_compute. repeat split. Qed.

Theorem synchronized_open i d (sel : nth_error open_pair i = Some d) :
  Σ ⨾ [method_arg] ⊢ tFix open_pair i : d.(dtype).
Proof.
  apply (type_Fix Σ [method_arg] open_pair i d).
  - exact (wf_local_c_of_wf_local ambient_wf).
  - vm_compute. reflexivity.
  - exact sel.
  - exact (All_def_type_c_of open_types).
  - exact (All_def_body_c_of open_bodies).
  - vm_compute. reflexivity.
  - apply (ReplayCases.complete Σ [method_arg] open_pair _ ambient_wf open_bodies).
    have empty : ReplayCases.remaining Σ [method_arg] open_pair
        (guard_obligations Σ open_pair) = [] by (vm_compute; reflexivity).
    rw empty. constructor.
  - apply (CandidateTyping.CandidateTyping.domains_check_sound Σ [method_arg] open_pair);
      [exact (CandidateTyping.CandidateTyping.bodies_context Σ _ _ ambient_wf open_bodies)|vm_compute; reflexivity].
Qed.
End Synchronized.

(** The ambient method is applied to a constructor. Its replacement
    by the identity is a well-scoped application independent of the block. *)
Section Method.
Local Existing Instance sprop_checker_flags.
Local Existing Instance sync.
Local Definition replace_method : nat -> term := fun _ => lam U (tRel 0).

Lemma method_typed : Σ ⨾ [] ⊢s replace_method : [method_arg].
Proof.
  split.
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    change (Σ ⨾ [] ⊢ lam U (tRel 0) : fn).
    apply (ReplayObligations.check_sound Σ 8); [constructor|vm_compute; reflexivity].
  - intros [|[|x]] d atx; try discriminate. injection atx as <-.
    intros b hb. discriminate.
Qed.

Example synchronized_inst :
  (Σ ⨾ [] ⊢s replace_method : [method_arg]) ×
  (fix_guard Σ [method_arg] open_pair /\
   fix_guard Σ [] (inst_mfix open_pair replace_method)).
Proof. split; [exact method_typed|vm_compute; split; reflexivity]. Qed.
End Method.

(** Both bodies are independent. In particular the inner match on
    parameter 1 has no mark, and does not need one. *)
Example nonrecursive_pair :
  avoids_binders #|pair| 1 (matchU 0 u) = true /\
  avoids_binders #|pair| 2 (matchU 0 leaf) = true /\
  avoids_binders #|pair| 2 leaf = true /\
  avoids_binders #|pair| 2 (hidden 1) = false /\
  fix_guard Σ [] pair.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** The erased branches agree. Only one annotated branch can be moved
    out of the fix context. A reference to an outer variable also moves
    past both removed definitions. *)
Example binder_removal_scope :
  trans (branch_at U) = trans (branch_at (hidden 1)) /\
  avoids_binders #|bad| 1 (branch_at U) = true /\
  avoids_binders #|bad| 1 (branch_at (hidden 1)) = false /\
  avoids_binders #|pair| 2 (matchU 4 u) = true /\
  remove_binders #|pair| 2 (matchU 4 u) = matchU 2 u.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example whole_obligations :
  map ob_lambda (guard_obligations Σ pair) = map dbody pair /\
  map ob_pi (guard_obligations Σ pair) = map dtype pair.
Proof. split; apply eqb_eq; vm_compute; reflexivity. Qed.

Example resolved : ReplayCases.remaining Σ [] pair (guard_obligations Σ pair) = [].
Proof. vm_compute. reflexivity. Qed.

(** The ordinary bounded replay proves the guard and all obligations,
    with no choice of depth. *)
Theorem pair_guard :
  fix_guard Σ [] pair /\ wf_fixpoint Σ pair /\
  ∥ All (on_obligation (typing Σ) []) (guard_obligations Σ pair) ∥.
Proof.
  split; [exact (proj2 (proj2 (proj2 (proj2 nonrecursive_pair))))|].
  split; [exact (proj2 (proj2 (proj2 decisions)))|].
  apply sq. apply (ReplayCases.complete Σ [] pair _ localenv_nil bodies_pair).
  rw resolved. constructor.
Qed.

Theorem bounded_pair i d (sel : nth_error pair i = Some d) :
  Σ ⨾ [] ⊢ tFix pair i : d.(dtype).
Proof.
  apply (M.staged_replay_fix_cases M.completed_stage Σ ds [] pair i d).
  - reflexivity.
  - exact (proj1 decisions).
  - vm_compute. reflexivity.
  - exact (proj1 (proj2 pair_guard)).
  - exact resolved.
  - constructor.
  - exact sel.
  - exact (All_def_type_c_of types_pair).
  - exact (All_def_body_c_of bodies_pair).
  - apply (CandidateTyping.CandidateTyping.domains_check_sound Σ [] pair);
      [exact (CandidateTyping.CandidateTyping.bodies_context Σ _ _ localenv_nil bodies_pair)|vm_compute; reflexivity].
Qed.

Example bounded_both :
  (Σ ⨾ [] ⊢ tFix pair 0 : short.(dtype)) × (Σ ⨾ [] ⊢ tFix pair 1 : long.(dtype)).
Proof. exact (bounded_pair 0 short eq_refl, bounded_pair 1 long eq_refl). Qed.

(** Keep the same guard throughout the proof, with a choice of depth
    computed from the annotated block. Depth zero is a witness that the
    search can finish, not a required depth for the selected replay. *)
Local Instance chosen : GuardChecker := M.replay_guard (Select.selected M.completed_stage).

Theorem typed_pair i d (sel : nth_error pair i = Some d) :
  Σ ⨾ [] ⊢ tFix pair i : d.(dtype).
Proof.
  apply (Select.selected_fix M.completed_stage Σ pair i d 0).
  - reflexivity.
  - apply Nat.le_0_l.
  - vm_compute. reflexivity.
  - exact (proj2 (proj2 (proj2 decisions))).
  - exact sel.
  - exact (All_def_type_c_of types_pair).
  - exact (All_def_body_c_of bodies_pair).
  - apply (CandidateTyping.CandidateTyping.domains_check_sound Σ [] pair);
      [exact (CandidateTyping.CandidateTyping.bodies_context Σ _ _ localenv_nil bodies_pair)|vm_compute; reflexivity].
Qed.

Example typed_both :
  (Σ ⨾ [] ⊢ tFix pair 0 : short.(dtype)) × (Σ ⨾ [] ⊢ tFix pair 1 : long.(dtype)).
Proof. exact (typed_pair 0 short eq_refl, typed_pair 1 long eq_refl). Qed.

(** Both members of the very same erased input have a shared witness
    once the PCUIC guard can fall back on closed replay. *)
Section Combined.
Local Instance combined_guard : GuardChecker := Select.fallback.

Lemma fallback_pair i d (sel : nth_error pair i = Some d) :
  Σ ⨾ [] ⊢ tFix pair i : d.(dtype).
Proof.
  eapply type_Fix; [constructor|vm_compute; reflexivity|exact sel|exact types_pair|
    exact bodies_pair|exact (proj2 (proj2 (proj2 decisions)))| |].
  - apply (ReplayCases.complete Σ [] pair _ localenv_nil bodies_pair).
    have empty : ReplayCases.remaining Σ [] pair (guard_obligations Σ pair) = []
      by (vm_compute; reflexivity).
    rw empty. constructor.
  - apply (CandidateTyping.CandidateTyping.domains_check_sound Σ [] pair);
      [exact (CandidateTyping.CandidateTyping.bodies_context Σ _ _ localenv_nil bodies_pair)|vm_compute; reflexivity].
Qed.

Theorem fallback_at_input :
  direct_recursive_witness_at (Σ := Σ) local_guard [] false raw.
Proof.
  intros mf same _ _ _ _. apply sq. exists pair. split; [exact (eq_sym same)|].
  exact fallback_pair.
Qed.
End Combined.

(** Every typed representative has exactly the skeleton reconstructed
    from the erased block. Its structural test fails and its ambient
    method prevents closed replay, independently of cached annotations. *)
Section Coverage.
Context {cf : checker_flags} {policy : GuardChecker}
  {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf policy}
  (covered : forall mf, @fix_guard policy Σ [method_arg] mf ->
    Select.fallbackb Σ mf = true).

Theorem covered_incompatible (assumptions : direct_kernel_assumptions) :
  ~ @TemplateGuardCompatibility cf policy _ _ gcc lean_template_guard.
Proof.
  intro compatible.
  have guard := @Bidirectional.compatibility_requires_open cf policy gcc assumptions compatible.
  have accepted := covered open_pair guard. vm_compute in accepted. discriminate.
Qed.


Lemma no_open_witness (assumptions : direct_kernel_assumptions) :
  ~ direct_recursive_witness_at (Σ := Σ) local_guard [method_arg] false open_raw.
Proof.
  intro witness.
  destruct (witness open_pair eq_refl ambient_wf open_types open_bodies open_accepted)
    as [[[|d rest] [same ready]]]; [discriminate|].
  have well := @environment_wf cf policy.
  destruct (PCUICAlphaAdmissible.inversion_tFix (wfΣ := well) (ready 0 d eq_refl))
    as (decl & local & gd & selected & types & bodies & shape & obs).
  destruct (kernel_injectivity assumptions Σ well) as [inj].
  destruct (kernel_normalization assumptions Σ well) as [norm].
  destruct (kernel_comparison assumptions Σ well) as [cmp].
  have skeleton := template_guard_definitions_of_typed inj
    (PCUICNormalComparisonInduction.comparison_neutral_injectivity cmp) norm [method_arg] (d :: rest)
    well (All_def_type_c_of types) (All_def_body_c_of bodies).
  rw same in skeleton.
  destruct (proj1 (Select.fallback_accepts _ _) (covered _ gd)) as [structural|replay].
  - unfold FixShape.skeleton_accepted in structural. rw -skeleton in structural.
    vm_compute in structural. discriminate.
  - have cl := Select.closed_replay_skeleton _ _ replay.
    rw -skeleton in cl. vm_compute in cl. discriminate.
Qed.
End Coverage.

Theorem fallback_incompatible {cf : checker_flags}
    {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf Select.fallback}
    (assumptions : @direct_kernel_assumptions cf Select.fallback _
      (@PCUICComparisonPositivity.comparison_positivity_stable cf Select.fallback gcc)) :
  ~ @TemplateGuardCompatibility cf Select.fallback (@pcuic_positivity_criterion cf Select.fallback)
      (@PCUICComparisonPositivity.comparison_positivity_stable cf Select.fallback gcc)
      gcc lean_template_guard.
Proof.
  exact (@covered_incompatible cf Select.fallback gcc (fun _ gd => gd) assumptions).
Qed.

Theorem closed_incompatible {cf : checker_flags}
    {gcc : @PCUICGuardSpecification.GuardCheckerCorrect cf Select.closed_replay}
    (assumptions : @direct_kernel_assumptions cf Select.closed_replay _
      (@PCUICComparisonPositivity.comparison_positivity_stable cf Select.closed_replay gcc)) :
  ~ @TemplateGuardCompatibility cf Select.closed_replay (@pcuic_positivity_criterion cf Select.closed_replay)
      (@PCUICComparisonPositivity.comparison_positivity_stable cf Select.closed_replay gcc)
      gcc lean_template_guard.
Proof.
  refine (@covered_incompatible cf Select.closed_replay gcc _ assumptions).
  intros mf gd. apply Select.fallback_accepts. now right.
Qed.

Theorem fallback_certificate_fails sprop :
  ~ @direct_kernel_environment_certificate Select.fallback lean_template_guard sprop.
Proof.
  intros [cf gcc blocks _ assumptions].
  apply (@no_open_witness cf Select.fallback gcc (fun _ gd => gd) assumptions).
  exact (blocks Σ ds environment_wf translated [method_arg] false open_raw).
Qed.

Theorem closed_certificate_fails sprop :
  ~ @direct_kernel_environment_certificate Select.closed_replay lean_template_guard sprop.
Proof.
  intros [cf gcc blocks _ assumptions].
  refine (@no_open_witness cf Select.closed_replay gcc _ assumptions _).
  - intros mf gd. apply Select.fallback_accepts. now right.
  - exact (blocks Σ ds environment_wf translated [method_arg] false open_raw).
Qed.
End Replay.
End NonrecursiveBranches.
