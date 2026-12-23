(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedPositivityHelperDomainTests *)

(** SProp uniformity boundary without a permissive guard or divergent term.
    Two variables of the same SProp type are convertible, but the selected
    reduction relation does not identify them. The executable helper and its
    recursive-head abstraction caller reject the nonuniform argument.
    Substituting proof-irrelevant conversion for uniformity would therefore
    change the current criterion. All typing results hold for any guard. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateNestedPositivityReflection
 PCUICNestedPositivitySpec TemplateConversionFoundations
  TemplateConversionEnvironmentModel.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateOccurrence PCUICToTemplate.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityChecker.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From MetaRocq.PCUIC Require PCUICWfUniverses PCUICUniformParameters PCUICUniformParametersTests.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.SafeChecker Require TemplateNestedPositivityTypedChecker PCUICNestedPositivityAbstraction TemplateConversionTestFixtures TemplateConversionTwoContexts TemplateConversion TemplateDeclarationUniformity.
From MetaRocq.Template Require AstUtils TemplateBasicAst.
From Stdlib Require Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section ProofVariables.
Context {gc:GuardChecker}.
Let Σ:global_env_ext:=empty_ext {|universes:=ContextSet.empty;declarations:=[];retroknowledge:=Retroknowledge.empty|}.
Definition proof_type_name:aname:={|binder_name:=nAnon;binder_relevance:=Relevant|}.
Definition proof_value_name:aname:={|binder_name:=nAnon;binder_relevance:=Irrelevant|}.
Definition proof_type_decl:=vass proof_type_name (Sort.super sSProp)(tSort sSProp).
Definition proof_first_decl:=vass proof_value_name sSProp(tRel 0).
Definition proof_second_decl:=vass proof_value_name sSProp(tRel 1).
Definition proof_variables_context:context:=[proof_second_decl;proof_first_decl;proof_type_decl].
Lemma proof_type_context:wf_local Σ[proof_type_decl].
Proof.
 constructor;[constructor|]. split;[exact tt|]. exists(Sort.super sSProp). split.
 - apply type_Sort;[constructor|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_first_context:wf_local Σ[proof_first_decl;proof_type_decl].
Proof.
 constructor;[exact proof_type_context|]. split;[exact tt|]. exists sSProp. split.
 - change(typing Σ[proof_type_decl](tRel 0)(lift0 1(tSort sSProp))).
   apply type_Rel with(decl:=proof_type_decl);[exact proof_type_context|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_variables_local:wf_local Σ proof_variables_context.
Proof.
 constructor;[exact proof_first_context|]. split;[exact tt|]. exists sSProp. split.
 - change(typing Σ[proof_first_decl;proof_type_decl](tRel 1)(lift0 2(tSort sSProp))).
   apply type_Rel with(decl:=proof_type_decl);[exact proof_first_context|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_variables_sorted:Σ ⨾ proof_variables_context ⊢ tRel 2 : tSort sSProp.
Proof.
 change(typing Σ proof_variables_context(tRel 2)(lift0 3(tSort sSProp))).
 apply type_Rel with(decl:=proof_type_decl);[exact proof_variables_local|reflexivity].
Qed.
Lemma proof_variables_first:Σ ⨾ proof_variables_context ⊢ tRel 1 : tRel 2.
Proof.
 change(typing Σ proof_variables_context(tRel 1)(lift0 2(tRel 0))).
 apply type_Rel with(decl:=proof_first_decl);[exact proof_variables_local|reflexivity].
Qed.
Lemma proof_variables_second:Σ ⨾ proof_variables_context ⊢ tRel 0 : tRel 2.
Proof.
 change(typing Σ proof_variables_context(tRel 0)(lift0 1(tRel 1))).
 apply type_Rel with(decl:=proof_second_decl);[exact proof_variables_local|reflexivity].
Qed.
End ProofVariables.

(** * TemplateNestedPositivityTypedUniformTests *)

(** Executable proof-irrelevant uniformity regressions. Inference must compare
    proposition types, but must not unfold either proof value. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuard.
Import PCUICToTemplate.
Import TemplateNestedPositivityTypedChecker PCUICNestedPositivityAbstraction TemplateConversionTestFixtures TemplateConversionTwoContexts TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Definition typed_uniform_test_universes:template_universe_comparison:={|
 template_use_cumulativity:=true;
 template_sort_compare:=fun s r=>Some(eqb s r);
 template_sort_leq:=fun s r=>Some(eqb s r);
 template_instance_compare:=fun u v=>Some(eqb u v);
 template_instance_mask:=fun _=>None;
 template_retroknowledge:=MetaRocq.Common.Environment.Retroknowledge.empty;
 template_quot_names:=[]|}.
Ltac uniform_join :=
 unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
 unfold graph; apply orec_returns_graph; cbn [template_join_step];
 repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _);
   apply template_split_graph_value; solve_partial_graph|]; cbv beta iota);
 cbn; constructor.
Ltac uniform_infer :=
 unfold infer_template_conversion_with;
 repeat (eapply hasdef_bind;[first[apply template_split_graph_value;solve_partial_graph|uniform_join]|];cbv beta iota);
 first[apply hasdef_ret|apply template_split_graph_value;solve_partial_graph].
Lemma proof_variables_typed_uniform:
 nested_typed_uniform_with(nested_reference_reader (template_split_run [] typed_uniform_test_universes))
 (trans_local proof_variables_context)[Ast.tRel 0][Ast.tRel 1] ↦ Some true.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - apply hasdef_ret.
Qed.

Definition distinct_proof_types_context:PCUICAst.PCUICEnvironment.context:=
 [vass proof_value_name sSProp(tRel 1);vass proof_value_name sSProp(tRel 1);
  proof_type_decl;proof_type_decl].
Lemma different_proof_types_rejected:
 nested_typed_uniform_with(nested_reference_reader (template_split_run [] typed_uniform_test_universes))
 (trans_local distinct_proof_types_context)[Ast.tRel 0][Ast.tRel 1] ↦ Some false.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - apply hasdef_ret.
Qed.
Lemma unknown_proof_rejected:
 nested_typed_uniform_with(nested_reference_reader (template_split_run [] typed_uniform_test_universes))
 (trans_local proof_variables_context)[Ast.tRel 100][Ast.tRel 1] ↦ None.
Proof.
 cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - unfold infer_template_conversion_with.
   eapply hasdef_bind;[apply template_split_graph_value;solve_partial_graph|apply hasdef_ret].
 - apply hasdef_ret.
Qed.

(** The annotated specification accepts the same distinct proof variables as
    the executable typed helper. This result holds for every guard. *)
Section AnnotatedProofUniformity.
Context {gc:GuardChecker}.
#[local] Existing Instance sprop_checker_flags.
Example proof_variables_annotated_uniform {pc : PositivityCriterion} {pst : PositivityStable}:
 nested_typed_uniform_parameters
  (empty_ext {|universes:=ContextSet.empty;declarations:=[];retroknowledge:=Retroknowledge.empty|})
  proof_variables_context[tRel 0][tRel 1].
Proof.
 eapply nested_uniform_proof_parameter;
 [exact proof_variables_second|exact proof_variables_first|exact proof_variables_sorted].
Qed.
End AnnotatedProofUniformity.

(** * TemplateNestedPositivityTypedCandidatesTests *)

(** Candidate fallback and recursive-head uniformity must keep proofs opaque,
    including after the preferred field check rejects its result. *)
Import utils.
Import BasicAst Universes.
Import PCUICToTemplate.
Import TemplateNestedPositivityTypedChecker TemplateNestedPositivityChecker TemplateConversionFoundations TemplateConversion TemplateConversionTwoContexts TemplateConversionTestFixtures PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Module RecursiveProofUniformity.
Definition owner:=mkInd(MPfile [],"ProofUniformContainer")0.
Definition marker:=mkInd(MPfile [],"ProofUniformMarker")0.
Definition params:=trans_local[proof_first_decl;proof_type_decl].
Definition body:Ast.Env.one_inductive_body:={|
 Ast.Env.ind_name:="ProofUniformContainer";
 Ast.Env.ind_indices:=[];Ast.Env.ind_sort:=Sort.type0;
 Ast.Env.ind_type:=Ast.tProd proof_type_name(Ast.tSort sSProp)
   (Ast.tProd proof_value_name(Ast.tRel 0)(Ast.tSort Sort.type0));
 Ast.Env.ind_kelim:=IntoAny;
 Ast.Env.ind_ctors:=[];Ast.Env.ind_projs:=[];Ast.Env.ind_relevance:=Relevant|}.
Definition block:Ast.Env.mutual_inductive_body:={|
 Ast.Env.ind_finite:=Finite;Ast.Env.ind_npars:=2; Ast.Env.ind_npars_rec := 2;Ast.Env.ind_params:=params;
 Ast.Env.ind_bodies:=[body];Ast.Env.ind_universes:=Monomorphic_ctx;Ast.Env.ind_variance:=None|}.
Definition declarations:Ast.Env.global_declarations:=[(owner.(inductive_mind),Ast.Env.InductiveDecl block)].
Definition run:=nested_reference_reader (template_split_run declarations typed_uniform_test_universes).
Definition context:=trans_local proof_variables_context.
Definition formal:=[Ast.tRel 2;Ast.tRel 1].
Definition source:=Ast.mkApps(Ast.tInd owner [])[Ast.tRel 2;Ast.tRel 0].
Definition result:=Ast.tInd marker [].
Lemma source_classified:nested_source_sort_with run context source ↦ Some(Sort.super(subst_instance_sort [] Sort.type0)).
Proof.
 unfold nested_source_sort_with. eapply hasdef_bind.
 - apply template_split_graph_value;solve_partial_graph.
 - apply template_split_graph_value;solve_partial_graph.
Qed.
Lemma proof_prefix_uniform:nested_typed_uniform_with run context[Ast.tRel 2;Ast.tRel 0]formal ↦ Some true.
Proof.
 unfold formal. cbn[nested_typed_uniform_with]. eapply hasdef_bind.
 - uniform_infer.
 - eapply hasdef_bind.
   + uniform_infer.
   + apply hasdef_ret.
Qed.
Lemma recursive_proof_abstracted:
 nested_typed_abstraction declarations run owner marker [] 2 context formal source ↦ Some result.
Proof.
 apply(proj1(computational_pfix_graph_iff _ _ _)),orec_returns_graph.
 cbn[nested_typed_abstraction_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact source_classified.
 - change(orec_returns(nested_typed_abstraction_body declarations run owner marker [] 2)
   (orec_bind(o_lift(nested_typed_uniform_with run context[Ast.tRel 2;Ast.tRel 0]formal))
     (fun uniform=>o_ret(match uniform with Some true=>Some result|_=>None end)))(Some result)).
   eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact proof_prefix_uniform|constructor].
Qed.
Lemma recursive_proof_candidates:
 nested_typed_candidates declarations run owner marker [] 2 context formal source ↦ [result].
Proof.
 apply(proj1(computational_pfix_graph_iff _ _ _)),orec_returns_graph.
 cbn[nested_typed_candidate_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact source_classified.
 - change(orec_returns(nested_typed_candidate_body declarations run owner marker [] 2)
   (orec_bind(orec_bind(o_lift(nested_typed_uniform_with run context[Ast.tRel 2;Ast.tRel 0]formal))
     (fun uniform=>o_ret(match uniform with Some true=>[result]|_=>[]end)))(fun results=>o_ret results))[result]).
   eapply orec_returns_bind.
   + eapply orec_returns_bind;[apply nested_candidate_lift_returns;exact proof_prefix_uniform|constructor].
   + constructor.
Qed.
Lemma recursive_proof_specification:
 ∥nested_typed_raw_abstraction declarations run owner marker [] 2 context formal source result∥.
Proof. apply nested_typed_abstraction_sound. exact recursive_proof_abstracted. Qed.
End RecursiveProofUniformity.

(** * TemplateDeclarationUniformityTests *)

(** Executable checks of mutual-member bounds and proof-irrelevant parameters. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst.
Import PCUICToTemplate.
Import TemplateDeclarationUniformity TemplateNestedPositivityTypedChecker TemplateNestedPositivityChecker TemplateConversion TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionTestFixtures PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Module MutualSource.
Definition kn := (MPfile [], "UniformMutual").
Definition owner := mkInd kn 0.
Definition marker := mkInd (MPfile [], "UniformMarker") 0.
Definition arity : Ast.Env.one_inductive_body :=
 {| Ast.Env.ind_name := "member"; Ast.Env.ind_indices := [];
    Ast.Env.ind_sort := Sort.type0; Ast.Env.ind_type := Ast.tSort Sort.type0;
    Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := []; Ast.Env.ind_projs := [];
    Ast.Env.ind_relevance := Relevant |}.
Definition block : Ast.Env.mutual_inductive_body :=
 {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := 0; Ast.Env.ind_npars_rec := 0;
    Ast.Env.ind_params := []; Ast.Env.ind_bodies := [arity; arity];
    Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition declarations : Ast.Env.global_declarations := [(kn, Ast.Env.InductiveDecl block)].
Definition run := nested_reference_reader (template_split_run declarations typed_uniform_test_universes).
Definition source := Ast.tInd (mkInd kn 1) [].
Definition result := Ast.tInd marker [].
Lemma classified : nested_source_sort_with run [] source ↦ Some (Sort.super (subst_instance_sort [] Sort.type0)).
Proof.
 unfold nested_source_sort_with. eapply hasdef_bind.
 - apply template_split_graph_value; solve_partial_graph.
 - apply template_split_graph_value; solve_partial_graph.
Qed.
Lemma second_member_accepted :
 declaration_uniform_abstraction declarations run owner marker [] 2 0 [] [] source ↦ Some result.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)), orec_returns_graph.
 cbn [declaration_uniform_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact classified.
 - change (orec_returns (declaration_uniform_body declarations run owner marker [] 2 0)
     (orec_bind (o_lift (nested_typed_uniform_with run [] [] []))
      (fun uniform => o_ret (match uniform with Some true => Some result | _ => None end))) (Some result)).
   eapply orec_returns_bind.
   + apply nested_candidate_lift_returns, hasdef_ret.
   + constructor.
Qed.
Lemma member_outside_block_rejected :
 declaration_uniform_abstraction declarations run owner marker [] 1 0 [] [] source ↦ None.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)), orec_returns_graph.
 cbn [declaration_uniform_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact classified.
 - change (orec_returns (declaration_uniform_body declarations run owner marker [] 1 0) (o_ret (None : option Ast.term)) (None : option Ast.term)).
   constructor.
Qed.
End MutualSource.

Module ProofParameters.
Import RecursiveProofUniformity.
Lemma proof_parameter_values_remain_opaque :
 declaration_uniform_abstraction declarations run owner marker [] 1 2 context formal source ↦ Some result.
Proof.
 apply (proj1 (computational_pfix_graph_iff _ _ _)), orec_returns_graph.
 cbn [declaration_uniform_body]. eapply orec_returns_bind.
 - apply nested_candidate_lift_returns. exact source_classified.
 - change (orec_returns (declaration_uniform_body declarations run owner marker [] 1 2)
     (orec_bind (o_lift (nested_typed_uniform_with run context [Ast.tRel 2; Ast.tRel 0] formal))
      (fun uniform => o_ret (match uniform with Some true => Some result | _ => None end))) (Some result)).
   eapply orec_returns_bind.
   + apply nested_candidate_lift_returns. exact proof_prefix_uniform.
   + constructor.
Qed.
End ProofParameters.

(** * UniformPrefixSelectionTests *)

Import utils.
Import PCUICUniformParameters PCUICUniformParametersTests.
Import TemplateDeclarationUniformity.
Import Util Partial.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Section NonuniformSuffix.
  Context (Σ : global_env_ext).
  Definition changed_partial_check n : partial bool :=
    p_ret (match changed_prefix_check Σ n with Some _ => true | None => false end).

  Lemma changed_partial_check_sound n :
    changed_partial_check n ↦ true -> ∥ changed_prefix_certificate Σ n ∥.
  Proof.
    unfold changed_partial_check. intro checked.
    apply uniform_return_observation in checked.
    destruct (changed_prefix_check Σ n) as [cert|]; [now apply sq | discriminate].
  Qed.

  Lemma changed_partial_check_rejection n : n <= 2 ->
    changed_partial_check n ↦ false -> changed_prefix_certificate Σ n -> False.
  Proof.
    intros bounded checked cert. unfold changed_partial_check in checked.
    apply uniform_return_observation in checked.
    destruct (changed_prefix_check Σ n) eqn:observation; [discriminate |].
    eapply changed_prefix_check_complete; eassumption.
  Qed.

  Example partial_selector_retains_uniform_parameter :
    uniform_prefix_select changed_partial_check 2 ↦ Some 1.
  Proof.
    cbn [uniform_prefix_select].
    eapply hasdef_bind with (w := false); [apply hasdef_ret |].
    eapply hasdef_bind with (w := true); [apply hasdef_ret | apply hasdef_ret].
  Qed.

  Example partial_selected_count_is_maximal n : n <= 2 ->
    changed_prefix_certificate Σ n -> n <= 1.
  Proof.
    destruct (uniform_prefix_select_maximal changed_partial_check
      (changed_prefix_certificate Σ) 2 1
      (fun m _ => changed_partial_check_sound m) changed_partial_check_rejection
      partial_selector_retains_uniform_parameter) as [_ [_ largest]].
    exact (largest n).
  Qed.
End NonuniformSuffix.

(** Lack of a completed check must not silently become a smaller count. *)
Definition incomplete_prefix_check n : partial bool :=
  match n with 2 => undefined | _ => p_ret true end.

Example smaller_check_is_defined : incomplete_prefix_check 1 ↦ true.
Proof. apply hasdef_ret. Qed.

Example undefined_larger_check_remains_undefined result :
  uniform_prefix_select incomplete_prefix_check 2 ↦ result -> False.
Proof.
  intro execution. cbn [uniform_prefix_select] in execution.
  destruct (uniform_bind_observation _ _ _ execution) as [answer [[impossible _] _]].
  exact impossible.
Qed.
