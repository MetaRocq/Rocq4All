(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Relations.Relation_Operators Wellfounded.Transitive_Closure.
(** A functional field need not be recursive. In either propositional
    sort the following is a positive, nonrecursive inductive.

      Inductive Parcel : Prop :=
      | pack : (forall A : Prop, A -> A) -> Parcel.

    With [id := fun (A : Prop) (a : A) => a] and [x := pack id],
    [id Parcel x] reduces to [x] in two beta steps. The field has
    exactly two products. Arity alone therefore cannot justify a
    descent from [x] to every well-typed result of this field. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICCases PCUICAstUtils PCUICUnivSubst
  PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICFixObligation
  PCUICPositivityReduction PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard
  PCUICStructuralGuardTests PCUICFixShape PCUICGuardCorrectProofs
  TemplateStructuralGuard TemplateNestedStructuralGuard
  TemplateDirectListGuard TemplateDirectListGuardSoundness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification
  TemplateConversionFoundations TemplateRecursiveWellformed TemplateDirectCheckEliminations.
Import TemplateConversionContexts TemplateStaged DirectListSoundness.
Set Default Goal Selector "!".
Local Existing Instance structural_guard_checker.

Module FunctionalFieldAccessibility.
Section Counterexample.
Context {cf : checker_flags}.
Definition pr : sort := if use_sprop then sSProp else sProp.
Definition nm : aname :=
  {| binder_name := nAnon; binder_relevance := if use_sprop then Irrelevant else Relevant |}.
Definition arr := tProd nm pr pr (tRel 0) (tRel 1).
Definition poly := tProd g_name (Sort.super pr) pr (tSort pr) arr.
Definition poly_id := tLambda g_name (Sort.super pr) pr (tSort pr) arr
  (tLambda nm pr pr (tRel 0) (tRel 1) (tRel 0)).
Definition parcel_kn : kername := (MPfile ["FunctionalField"], "Parcel").
Definition parcel_ind := mkInd parcel_kn 0.
Definition parcel := tInd parcel_ind g_inst [].
Definition poly_arg := vass nm pr poly.
Definition parcel_arg := vass nm pr parcel.
Definition pack_decl : constructor_body :=
  {| cstr_name := "pack"; cstr_args := [poly_arg]; cstr_indices := [];
     cstr_type := tProd nm pr pr poly parcel; cstr_arity := 1 |}.
Definition parcel_body : one_inductive_body :=
  {| ind_name := "Parcel"; ind_indices := []; ind_sort := pr; ind_type := tSort pr;
     ind_type_sort := Sort.super pr; ind_kelim := Some IntoAny; ind_ctors := [pack_decl];
     ind_projs := []; ind_relevance := nm.(binder_relevance) |}.
Definition block := block_with parcel_body.
Definition env := add_global_decl empty_global_env (parcel_kn, InductiveDecl block).
Definition Σ := empty_ext env.
Definition packed := tConstruct parcel_ind 0 g_inst [poly_id].
Definition instantiate f x :=
  tApp nm pr pr parcel parcel (tApp g_name (Sort.super pr) pr (tSort pr) arr f parcel) x.

End Counterexample.
Section Proofs.
Context {cf : checker_flags}.
Local Lemma pr_wf E : wf_sort E pr.
Proof. destruct cf as [[]]; reflexivity. Qed.

Local Lemma pr_rel : isSortRel pr nm.(binder_relevance).
Proof. destruct cf as [[]]; reflexivity. Qed.

Local Lemma pr_prod s : Sort.sort_of_product s pr = pr.
Proof. destruct cf as [[]]; reflexivity. Qed.

Local Lemma pr_binder E Γ :
  wf_local E Γ -> lift_typing1 (typing E) Γ (j_vass_s g_name (tSort pr) (Sort.super pr)).
Proof.
  intro H. split; [exact tt|]. exists (Sort.super pr). split.
  - apply type_Sort; [now apply wf_local_c_of_wf_local|apply pr_wf].
  - constructor. split; [reflexivity|destruct cf as [[]]; reflexivity].
Qed.

Local Abbreviation extend Γ := (Γ ,, vass g_name (Sort.super pr) (tSort pr)).
Local Lemma extend_wf E Γ : wf_local E Γ -> wf_local E (extend Γ).
Proof. intros H. constructor; [exact H|now apply pr_binder]. Qed.

Local Lemma hyp_binder E Γ :
  wf_local E Γ -> lift_typing1 (typing E) (extend Γ) (j_vass_s nm (tRel 0) pr).
Proof.
  intro H. split; [exact tt|]. exists pr. split.
  - exact (type_Rel E (extend Γ) 0 (vass g_name (Sort.super pr) (tSort pr))
      (wf_local_c_of_wf_local (extend_wf _ _ H)) eq_refl).
  - constructor. split; [reflexivity|apply pr_rel].
Qed.

Local Lemma push_hyp E Γ : wf_local E Γ -> wf_local E (extend Γ ,, vass nm pr (tRel 0)).
Proof. intros H. constructor; [now apply extend_wf|now apply hyp_binder]. Qed.

Local Lemma cod_sorted E Γ :
  wf_local E Γ -> E ⨾ (extend Γ ,, vass nm pr (tRel 0)) ⊢ tRel 1 : tSort pr.
Proof.
  intros H. exact (type_Rel E _ 1 (vass g_name (Sort.super pr) (tSort pr))
    (wf_local_c_of_wf_local (push_hyp _ _ H)) eq_refl).
Qed.

Local Lemma arr_sorted E Γ : wf_local E Γ -> E ⨾ extend Γ ⊢ arr : tSort pr.
Proof.
  intros H. pose proof (type_Prod E (extend Γ) nm (tRel 0) (tRel 1) pr pr (hyp_binder _ _ H) (cod_sorted _ _ H)) as ty.
  rewrite pr_prod in ty. exact ty.
Qed.

Local Lemma poly_sorted E Γ : wf_local E Γ -> E ⨾ Γ ⊢ poly : tSort pr.
Proof.
  intros H. pose proof (type_Prod E Γ g_name (tSort pr) arr (Sort.super pr) pr (pr_binder _ _ H) (arr_sorted _ _ H)) as ty.
  rewrite pr_prod in ty. exact ty.
Qed.

Local Lemma poly_binder E Γ :
  wf_local E Γ -> lift_typing1 (typing E) Γ (j_vass_s nm poly pr).
Proof.
  intro H. split; [exact tt|]. exists pr. split.
  - now apply poly_sorted.
  - constructor. split; [reflexivity|apply pr_rel].
Qed.

Lemma id_typed E Γ : wf_local E Γ -> E ⨾ Γ ⊢ poly_id : poly.
Proof.
  intro H. apply type_Lambda; [now apply pr_binder|now apply arr_sorted|].
  apply type_Lambda; [now apply hyp_binder|now apply cod_sorted|].
  exact (type_Rel E _ 0 (vass nm pr (tRel 0)) (wf_local_c_of_wf_local (push_hyp _ _ H)) eq_refl).
Qed.

Local Lemma parcel_declared : declared_inductive Σ parcel_ind block parcel_body.
Proof. split; [unfold declared_minductive; cbn; auto|reflexivity]. Qed.

Local Lemma parcel_sorted Γ : wf_local Σ Γ -> Σ ⨾ Γ ⊢ parcel : tSort pr.
Proof.
  intro H. pose proof (type_Ind Σ Γ parcel_ind g_inst [] block parcel_body
    (wf_local_c_of_wf_local H) parcel_declared eq_refl (ctx_inst_nil _ _)) as ty.
  rewrite closedu_subst_instance_univ in ty; [exact ty|destruct cf as [[]]; reflexivity].
Qed.

Local Lemma parcel_binder Γ :
  wf_local Σ Γ -> lift_typing1 (typing Σ) Γ (j_vass_s nm parcel pr).
Proof.
  intro H. split; [exact tt|]. exists pr. split.
  - now apply parcel_sorted.
  - constructor. split; [reflexivity|apply pr_rel].
Qed.

Local Lemma push_parcel Γ : wf_local Σ Γ -> wf_local Σ (Γ ,, parcel_arg).
Proof. intro H. constructor; [exact H|now apply parcel_binder]. Qed.

Lemma instantiate_typed Γ f x :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ f : poly -> Σ ⨾ Γ ⊢ x : parcel ->
  Σ ⨾ Γ ⊢ instantiate f x : parcel.
Proof.
  intros H F X. apply (type_App Σ _ _ nm parcel parcel pr pr).
  - now apply parcel_binder.
  - now apply parcel_sorted, push_parcel.
  - apply (type_App Σ _ _ g_name (tSort pr) arr (Sort.super pr) pr).
    + now apply pr_binder.
    + now apply arr_sorted.
    + exact F.
    + now apply parcel_sorted.
  - exact X.
Qed.

Lemma two_betas x :
  positivity_reduction Σ [] (instantiate poly_id x) x.
Proof.
  eapply pos_red_step; [apply pos_step_app; [reflexivity|apply pos_beta]|].
  eapply pos_red_step; [apply pos_beta|]. change (positivity_reduction Σ [] (lift0 0 x) x).
  rewrite lift0_p. apply pos_red_refl.
Qed.

Local Abbreviation prefix := (empty_ext empty_global_env).
Local Abbreviation arities := (arities_env prefix parcel_kn block).
Local Lemma pack_sorted : arities ⨾ [] ⊢ pack_decl.(cstr_type) : tSort pr.
Proof.
  assert (push : wf_local arities [poly_arg]).
  { constructor; [constructor|apply poly_binder; constructor]. }
  assert (decl : declared_inductive arities parcel_ind (arities_decl block) (arities_body parcel_body)).
  { split; [unfold declared_minductive; cbn; auto|reflexivity]. }
  pose proof (type_Ind arities [poly_arg] parcel_ind g_inst [] _ _
    (wf_local_c_of_wf_local push) decl eq_refl (ctx_inst_nil _ _)) as ty.
  rewrite closedu_subst_instance_univ in ty; [|destruct cf as [[]]; reflexivity].
  rewrite <- (pr_prod pr).
  apply type_Prod; [apply poly_binder; constructor|exact ty].
Qed.

Local Lemma pack_admissible :
  on_constructor (lift_typing typing) prefix parcel_kn block 0 parcel_body [] pack_decl [pr].
Proof.
  constructor.
  - reflexivity.
  - reflexivity.
  - split; [exact tt|]. exists pr. split; [exact pack_sorted|].
    constructor. split; [exact I|apply pr_rel].
  - split; [exact tt|]. split; [apply poly_binder; constructor|constructor; reflexivity].
  - constructor.
  - exact I.
Qed.

Local Lemma block_wf :
  on_inductive (lift_typing typing) prefix parcel_kn block.
Proof.
  refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
  - constructor; [|constructor]. refine {| ind_cunivs := [[pr]] |}.
    + reflexivity.
    + reflexivity.
    + split; [exact tt|]. exists (Sort.super pr). split.
      * apply type_Sort; [constructor|apply pr_wf].
      * constructor. split; [reflexivity|destruct cf as [[]]; reflexivity].
    + constructor; [exact pack_admissible|constructor].
    + exact tt.
    + destruct cf as [[]]; split; constructor; try (left; reflexivity).
      * intros [|[|k]] d h; try discriminate. injection h as <-. discriminate.
      * reflexivity.
    + exact pr_rel.
  - constructor.
  - reflexivity.
  - reflexivity.
  - constructor.
  - exact (bodies_sorts_uniform_singleton _).
  - reflexivity.
  - right. constructor; [|constructor]. constructor; [|constructor].
  apply cpc_outer_product; [apply cpa_closed; reflexivity|apply cpc_outer_conclusion; constructor].
  - repeat constructor.
Qed.

Local Lemma pack_telescope :
  List.rev (cstr_telescope parcel_ind block pack_decl g_inst) = [poly_arg].
Proof.
  change ([vass nm (pr@[g_inst]) (poly@[g_inst])] = [poly_arg]).
  rewrite closedu_subst_instance, closedu_subst_instance_univ; destruct cf as [[]]; reflexivity.
Qed.

Lemma packed_typed : Σ ⨾ [] ⊢ packed : parcel.
Proof.
  apply (type_Construct Σ [] parcel_ind 0 g_inst [poly_id] block parcel_body pack_decl).
  - constructor.
  - split; [exact parcel_declared|reflexivity].
  - reflexivity.
  - rewrite pack_telescope. constructor; [apply id_typed|]; constructor.
Qed.

Local Lemma empty_universes : on_global_univs ContextSet.empty.
Proof.
  repeat split.
  - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
  - intros x member. unfold global_levels in member. cbn in member.
    apply LevelSet.singleton_spec in member. subst x. reflexivity.
  - exists {| valuation_mono := fun _ => xH; valuation_poly := fun _ => 0 |}.
    intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
Qed.

Local Lemma empty_udecl : on_udecl ContextSet.empty Monomorphic_ctx.
Proof.
  repeat split.
  - intros x member. exfalso. now apply LevelSet.empty_spec in member.
  - intros x member. exfalso. now apply UnivConstraintSet.empty_spec in member.
  - exists {| valuation_mono := fun _ => xH; valuation_poly := fun _ => 0 |}.
    intros x member. apply UnivConstraintSet.union_spec in member.
    destruct member as [member|member]; exfalso; now apply UnivConstraintSet.empty_spec in member.
Qed.

Lemma environment_wf : wf_ext Σ.
Proof.
  split; [|exact (box empty_udecl)]. split.
  - exact (box empty_universes).
  - constructor.
    + constructor.
    + constructor; [constructor|exact empty_udecl|exact block_wf].
Qed.

(** Restrict results to *closed well-typed* applications of the field
    type above. This is a tiny fragment of a general result relation.
    Both the argument and the result must themselves have type Parcel. *)
Definition results (f : Ast.term) (n : nat) (v : Ast.term) : Prop :=
  exists g x y, f = trans g /\ n = 2 /\ v = trans y /\
    squash (Σ ⨾ [] ⊢ g : poly) /\
    squash (Σ ⨾ [] ⊢ x : parcel) /\
    squash (Σ ⨾ [] ⊢ instantiate g x : parcel) /\
    squash (positivity_reduction Σ [] (instantiate g x) y) /\
    squash (Σ ⨾ [] ⊢ y : parcel).

Lemma identity_result : results (trans poly_id) 2 (trans packed).
Proof.
  exists poly_id, packed, packed. repeat split.
  - apply id_typed. constructor.
  - exact packed_typed.
  - apply instantiate_typed; [constructor|apply id_typed; constructor|exact packed_typed].
  - apply two_betas.
  - exact packed_typed.
Qed.

Local Lemma acc_cycle {A} (R : A -> A -> Prop) x : R x x -> ~ Acc R x.
Proof.
  intros self a. induction a as [x _ IH]. exact (IH x self self).
Qed.

Theorem identity_precludes_accessibility (R : Ast.term -> nat -> Ast.term -> Prop) :
  R (trans poly_id) 2 (trans packed) -> ~ Acc (child_of R) (trans packed).
Proof.
  intro id_edge. intro H. apply Acc_clos_trans in H. eapply acc_cycle; [|exact H].
  eapply t_trans.
  - apply t_step; eapply application. exact id_edge.
  - apply t_step, field. now left.
Qed.

Theorem typed_value_inaccessible : ~ Acc (child_of results) (trans packed).
Proof. apply identity_precludes_accessibility, identity_result. Qed.

(** loop x := match x with pack f => loop (f Parcel x) end. *)
Definition info := mk_case_info parcel_ind 0 nm.(binder_relevance).
Definition motive : predicate term :=
  {| pparams := []; pindices := []; psort := pr; puinst := g_inst;
     pcontext := [parcel_arg]; preturn := parcel |}.
Definition branch_body :=
  tApp nm pr pr parcel parcel (tRel 2) (instantiate (tRel 0) (tRel 1)).
Definition arm : branch term := {| bcontext := [poly_arg]; bbody := branch_body |}.
Definition loop : def sort term :=
  {| dname := nm; dsort := pr; rarg := 0;
     dtype := tProd nm pr pr parcel parcel;
     dbody := tLambda nm pr pr parcel parcel (tCase info motive (tRel 0) [arm]) |}.
Definition erased := map template_erased_definition [loop].

Lemma loop_self_call :
  block_call results erased (trans packed) (trans packed).
Proof.
  exists (template_erased_definition loop), []. split; [now left|]. split; [reflexivity|].
  apply under.
  eapply branch_call with (i := 0) (fields := [trans poly_id]) (args := [trans poly_id]) (u := g_inst).
  - reflexivity.
  - apply reference. reflexivity.
  - reflexivity.
  - apply incl_refl.
  - eapply here with (i := 0) (x := trans (instantiate (tRel 0) (tRel 1))).
    + cbn. auto.
    + reflexivity.
    + reflexivity.
    + eapply applied; [apply reference; reflexivity|exact identity_result].
Qed.

Theorem loop_not_accessible :
  ~ Acc (block_call results erased) (trans packed).
Proof. apply acc_cycle, loop_self_call. Qed.

(** The branch binds [f] ahead of [x]. The arity test alone classifies
    [f Parcel x] as a proper descendant, despite the cycle above. *)
Lemma arity_alone_accepts :
  match trans_global_decls env.(declarations) with
  | Some raw =>
    let ds := stage_completed raw in
    let major := Subterm [0] [] in
    let br := {| Ast.bcontext := [nm]; Ast.bbody := trans branch_body |} in
    let fields := branch_slots ds parcel_ind 0 br major in
    let arg := trans (instantiate (tRel 0) (tRel 1)) in
    fields = [FunctionalField 2 [0]] /\
    Ast.closedn 2 arg = true /\
    descends 0 (applied_slot (observe ds (fields ++ [major]) (Ast.tRel 0)) 2) = true /\
    descends 0 (observe ds (fields ++ [major]) arg) = false
  | None => False
  end.
Proof. unfold branch_body. destruct cf as [[]]; vm_compute; repeat split. Qed.

(** Both checker modes must reject the branch, even though its call
    passes the arity and closedness tests proved above. *)
Theorem loop_rejected :
  match trans_global_decls env.(declarations) with
  | Some raw =>
    let ds := stage_completed raw in
    DirectList.access ds (trans (instantiate (tRel 0) (tRel 1))) = false /\
    nested_structural_fix_guard ds erased = false /\
    nested_list_fix_guard ds erased = false /\
    list_guard_route 0 ds false erased = Rejected /\
    @template_recursive_guard list_template_guard Σ.1.(universes) Σ.2
      Σ.1.(retroknowledge) ds false [] erased = false
  | None => False
  end.
Proof.
  unfold erased, loop, info, motive, arm, branch_body.
  destruct cf as [[]]; vm_compute; repeat split.
Qed.

(** Typing of the recursive signature and body, independently of any
    criterion for the guard itself. *)
Local Definition motive_at x := tApp nm pr (Sort.super pr) parcel (tSort pr)
  (tLambda nm pr (Sort.super pr) parcel (tSort pr) parcel) x.

Local Lemma motive_sorted Γ x :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ x : parcel -> Σ ⨾ Γ ⊢ motive_at x : tSort pr.
Proof.
  intros H X.
  assert (w : Σ ⨾ (Γ ,, parcel_arg) ⊢ tSort pr : tSort (Sort.super pr)).
  { apply type_Sort; [apply wf_local_c_of_wf_local, push_parcel; exact H|apply pr_wf]. }
  apply (type_App Σ _ _ nm parcel (tSort pr) pr (Sort.super pr)).
  - now apply parcel_binder.
  - exact w.
  - apply type_Lambda; [now apply parcel_binder|exact w|now apply parcel_sorted, push_parcel].
  - exact X.
Qed.

Local Lemma motive_beta Γ x :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ x : parcel ->
  convSpec0 typing Σ Γ (motive_at x) parcel (tSort pr).
Proof.
  intros H X.
  assert (w : Σ ⨾ (Γ ,, parcel_arg) ⊢ tSort pr : tSort (Sort.super pr)).
  { apply type_Sort; [apply wf_local_c_of_wf_local, push_parcel; exact H|apply pr_wf]. }
  apply (conv_beta _ _ _ nm parcel parcel x (tSort pr) pr (Sort.super pr)).
  - now apply parcel_binder.
  - exact w.
  - now apply parcel_sorted, push_parcel.
  - exact X.
  - now apply parcel_binder.
  - exact w.
  - now apply parcel_sorted, push_parcel.
  - exact X.
  - apply type_Lambda; [now apply parcel_binder|exact w|now apply parcel_sorted, push_parcel].
Qed.

Local Lemma parcel_context :
  case_predicate_context parcel_ind block parcel_body motive = [parcel_arg].
Proof.
  change ([vass nm (subst_instance_sort g_inst pr) parcel] = [parcel_arg]).
  rewrite closedu_subst_instance_univ; destruct cf as [[]]; reflexivity.
Qed.

Local Abbreviation fixΓ := (fix_context [loop]).
Local Abbreviation matchΓ := (fixΓ ,, parcel_arg).
Local Abbreviation armΓ := (matchΓ ,, poly_arg).
Local Lemma loop_sort Γ :
  wf_local Σ Γ -> Σ ⨾ Γ ⊢ loop.(dtype) : tSort pr.
Proof.
  intro H. rewrite <- (pr_prod pr). apply type_Prod;
    [now apply parcel_binder|now apply parcel_sorted, push_parcel].
Qed.

Local Lemma fix_wf : wf_local Σ fixΓ.
Proof.
  change (wf_local Σ [vass nm pr loop.(dtype)]).
  constructor; [constructor|]. split; [exact tt|]. exists pr. split.
  - apply loop_sort. constructor.
  - constructor. split; [reflexivity|apply pr_rel].
Qed.

Local Lemma match_wf : wf_local Σ matchΓ.
Proof. apply push_parcel, fix_wf. Qed.

Local Lemma arm_wf : wf_local Σ armΓ.
Proof. constructor; [exact match_wf|apply poly_binder, match_wf]. Qed.

Local Lemma arm_typed : Σ ⨾ armΓ ⊢ branch_body : parcel.
Proof.
  apply (type_App Σ _ _ nm parcel parcel pr pr).
  - apply parcel_binder, arm_wf.
  - apply parcel_sorted, push_parcel, arm_wf.
  - exact (type_Rel Σ armΓ 2 (vass nm pr loop.(dtype))
      (wf_local_c_of_wf_local arm_wf) eq_refl).
  - apply instantiate_typed.
    + exact arm_wf.
    + exact (type_Rel Σ armΓ 0 poly_arg (wf_local_c_of_wf_local arm_wf) eq_refl).
    + exact (type_Rel Σ armΓ 1 parcel_arg (wf_local_c_of_wf_local arm_wf) eq_refl).
Qed.

Local Lemma pack_rel_typed :
  Σ ⨾ armΓ ⊢ tConstruct parcel_ind 0 g_inst [tRel 0] : parcel.
Proof.
  apply (type_Construct Σ _ parcel_ind 0 g_inst _ block parcel_body pack_decl).
  - exact (wf_local_c_of_wf_local arm_wf).
  - split; [exact parcel_declared|reflexivity].
  - reflexivity.
  - rewrite pack_telescope. constructor; [|constructor].
    exact (type_Rel Σ armΓ 0 poly_arg (wf_local_c_of_wf_local arm_wf) eq_refl).
Qed.

Local Lemma match_typed :
  Σ ⨾ matchΓ ⊢ tCase info motive (tRel 0) [arm] : parcel.
Proof.
  pose proof (type_Rel Σ matchΓ 0 parcel_arg (wf_local_c_of_wf_local match_wf) eq_refl) as X.
  apply (type_Conv Σ _ _ (motive_at (tRel 0)) parcel pr);
    [|apply parcel_sorted, match_wf|exact (motive_beta _ _ match_wf X)].
  change (Σ ⨾ matchΓ ⊢ tCase info motive (tRel 0) [arm] :
    case_type [parcel_arg] motive [] (tRel 0)).
  rewrite <- parcel_context.
  eapply (type_Case Σ _ info motive (tRel 0) [arm] [] pr block parcel_body).
  - exact parcel_declared.
  - cbn [info ci_ind]; rewrite parcel_context. apply parcel_sorted, push_parcel, match_wf.
  - exact X.
  - constructor.
    + reflexivity.
    + split; [reflexivity|constructor; [reflexivity|constructor]].
    + reflexivity.
    + cbn [info ci_ind]; rewrite parcel_context. apply wf_local_c_of_wf_local, push_parcel, match_wf.
    + vm_compute. repeat constructor.
    + destruct cf as [[]]; reflexivity.
    + apply pr_rel.
    + constructor.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
  - constructor.
    + repeat constructor.
    + constructor; [|constructor]. split.
      * repeat constructor.
      * cbn [info ci_ind]. rewrite parcel_context.
        assert (branch_eq : case_branch_type parcel_ind block parcel_body motive arm
          (case_motive [parcel_arg] motive) 0 pack_decl =
          ([poly_arg], motive_at (tConstruct parcel_ind 0 g_inst [tRel 0]))).
        { change (([vass nm (pr@[g_inst]) (poly@[g_inst])],
            tApp nm (pr@[g_inst]) (Sort.super pr) parcel (tSort pr)
              (tLambda nm pr (Sort.super pr) parcel (tSort pr) parcel)
              (tConstruct parcel_ind 0 g_inst [tRel 0])) = ([poly_arg], motive_at (tConstruct parcel_ind 0 g_inst [tRel 0]))).
          rewrite closedu_subst_instance, closedu_subst_instance_univ; try reflexivity; destruct cf as [[]]; reflexivity. }
        rewrite branch_eq. split; [apply wf_local_c_of_wf_local, arm_wf|]. split.
        -- eapply type_Conv; [exact arm_typed|apply motive_sorted; [exact arm_wf|exact pack_rel_typed]|].
           apply conv_Sym, motive_beta; [exact arm_wf|exact pack_rel_typed].
        -- apply motive_sorted; [exact arm_wf|exact pack_rel_typed].
  - cbn [info ci_ind]; rewrite parcel_context. exact (motive_sorted _ _ match_wf X).
Qed.

Theorem loop_signature :
  All (on_def_type (lift_typing1 (typing Σ)) []) [loop].
Proof.
  apply All_def_type_of_c.
  refine (All_def_type_c_cons (d := loop) (s := pr)
    (box (conj eq_refl pr_rel)) _ All_def_type_c_nil).
  apply loop_sort. constructor.
Qed.

Theorem loop_body :
  All (on_def_body (lift_typing1 (typing Σ)) fixΓ []) [loop].
Proof.
  apply All_def_body_of_c.
  refine (All_def_body_c_cons (d := loop) (s := pr)
    (box (conj I pr_rel)) _ _ All_def_body_c_nil).
  - apply type_Lambda.
    + apply parcel_binder, fix_wf.
    + apply parcel_sorted, push_parcel, fix_wf.
    + exact match_typed.
  - apply loop_sort, fix_wf.
Qed.
End Proofs.

(** In Prop mode the recursive argument is relevant. The concrete
    weak-head machine returns to the identical call after unfolding
    the fixpoint, a beta, an iota and the two betas of the field. *)
Section Computation.
Local Existing Instance prop_checker_flags.

Definition run x := tApp nm pr pr parcel parcel (tFix [loop] 0) x.
Local Definition annot := mk_app_annot nm pr pr parcel parcel.
Local Definition middle := tApp nm pr pr parcel parcel
  (tLambda nm pr pr parcel parcel (tRel 0)) packed.

Lemma one_turn :
  { y : term & (positivity_step Σ [] (run packed) y ×
                positivity_reduction Σ [] y (run packed))%type }.
Proof.
  eexists. split.
  - exact (pos_fix Σ [] [loop] 0 [annot packed] 0 _ eq_refl eq_refl eq_refl).
  - eapply pos_red_step; [apply pos_beta|].
    eapply pos_red_step with (u := run (instantiate poly_id packed)).
    + let br := constr:({| bcontext := [poly_arg];
          bbody := run (instantiate (tRel 0) packed) |}) in
      exact (pos_iota Σ [] info 0 g_inst [poly_id] motive [br] br
        block parcel_body pack_decl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    + eapply pos_red_step with (u := run middle).
      * eapply (pos_fix_arg Σ [] [loop] 0 [] (annot (instantiate poly_id packed))
          [] middle 0 _); [reflexivity|reflexivity|reflexivity|].
        apply pos_step_app; [reflexivity|apply pos_beta].
      * eapply pos_red_step; [|apply pos_red_refl].
        eapply (pos_fix_arg Σ [] [loop] 0 [] (annot middle) [] packed 0 _); [reflexivity|reflexivity|reflexivity|].
        apply pos_beta.
Qed.

(** The relation for [Acc] takes the reduct first. Use the actual
    one-step relation here, so reflexivity of the reduction closure
    cannot account for failure of accessibility. *)
Definition reduct y x := squash (positivity_step Σ [] x y).

Local Lemma reachable x y :
  positivity_reduction Σ [] x y ->
  forall z, reduct x z -> clos_trans term reduct y z.
Proof.
  intro steps. induction steps as [t|t u v edge _ IH]; intros z first.
  - now apply t_step.
  - eapply t_trans; [apply (IH t); now constructor|now apply t_step].
Qed.

Theorem run_inaccessible : ~ Acc reduct (run packed).
Proof.
  intro H. apply Acc_clos_trans in H. eapply acc_cycle; [|exact H].
  destruct one_turn as [y [first rest]]. eapply reachable; [exact rest|now constructor].
Qed.

End Computation.
End FunctionalFieldAccessibility.
