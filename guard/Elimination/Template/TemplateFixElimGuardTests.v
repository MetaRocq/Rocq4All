(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require Environment Universes UnivConstraintType config.
From MetaRocq.PCUIC Require PCUICReflect PCUICAst PCUICAnnotationSkeleton PCUICTyping PCUICWfUniverses PCUICCases
  PCUICAnnotationSkeletonLemmas.
From MetaRocq.Template Require Loader Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateGuardSpecification TemplateStaged
  TemplateConversionFoundations.
From MetaRocq.SafeChecker.ElimGuard Require TemplateFixElimGuard.
From MetaRocq.PCUIC.ElimGuard Require PCUICFixElimGuard.
From MetaRocq.SafeChecker.SyntacticPositivity Require TemplateSyntacticPositivityEliminators.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From Stdlib Require ssreflect ssrbool Lia.
Import utils.
Import Environment Universes UnivConstraintType.

Import Loader Ast TemplateBasicAst.
Import TemplateGuardSpecification TemplateStaged.
Import TemplateFixElimGuard.

Import TemplateSyntacticPositivityEliminators.
Import TemplateMonad.Common TemplateMonad.Core MRMonadNotation.

Definition quote_block (name : qualid) : TemplateMonad (inductive * Ast.Env.mutual_inductive_body) :=
  reference <- tmLocate1 name ;;
  match reference with
  | IndRef ind =>
      body <- tmQuoteInductive ind.(inductive_mind) ;;
      tmReturn (ind, body)
  | _ => tmFail "Expected an inductive name"
  end.

Definition staged_block (quoted : inductive * Ast.Env.mutual_inductive_body) :=
  stage_completed [(quoted.1.(inductive_mind), Ast.Env.InductiveDecl quoted.2)].

Definition check_term ds (t : Ast.term) : bool :=
  match t with
  | tFix defs _ => check_fix ds [] defs
  | _ => false
  end.

Definition check_generated quoted (s : sort) : option bool :=
  option_map (check_term (staged_block quoted))
    (TemplateSyntacticPositivityEliminators.gen_elim_term quoted.2 quoted.1 [] s).

Inductive guard_nat : Type :=
| guard_zero : guard_nat
| guard_succ : guard_nat -> guard_nat.

MetaRocq Run (tmBind (quote_block "guard_nat") (tmDefinition "guard_nat_quoted")).

Check eq_refl : check_generated guard_nat_quoted Sort.type0 = Some true.
Check eq_refl : check_generated guard_nat_quoted sProp = Some true.

(* A source eliminator with binder names that differ from generation. *)
MetaRocq Quote Definition renamed_nat_ind :=
  (fix recurse (M : guard_nat -> Prop) (at_zero : M guard_zero)
    (at_succ : forall predecessor, M predecessor -> M (guard_succ predecessor))
    (input : guard_nat) {struct input} : M input :=
      match input as selected return M selected with
      | guard_zero => at_zero
      | guard_succ predecessor => at_succ predecessor (recurse M at_zero at_succ predecessor)
      end).

Check eq_refl : check_term (staged_block guard_nat_quoted) renamed_nat_ind = true.

MetaRocq Quote Definition addition :=
  (fix add (left right : guard_nat) {struct left} : guard_nat :=
    match left with
    | guard_zero => right
    | guard_succ predecessor => guard_succ (add predecessor right)
    end).

Check eq_refl : check_term (staged_block guard_nat_quoted) addition = false.

Definition pending_nat :=
  staged_push guard_nat_quoted.1.(inductive_mind)
    (template_pending (completed_mutual_signature guard_nat_quoted.2)) (stage_completed []).

Check eq_refl : check_term pending_nat renamed_nat_ind = false.

Definition replace_recursive_position (t : Ast.term) : Ast.term :=
  match t with
  | tFix defs focus =>
      tFix (map (fun d => {| dname := d.(dname); dtype := d.(dtype);
                            dbody := d.(dbody); rarg := 0 |}) defs) focus
  | _ => t
  end.

Check eq_refl : check_term (staged_block guard_nat_quoted)
  (replace_recursive_position renamed_nat_ind) = false.

Fixpoint change_zero_branch (body : Ast.term) : Ast.term :=
  match body with
  | tLambda binder domain tail => tLambda binder domain (change_zero_branch tail)
  | tCase info pred scrutinee (zero_branch :: successor_branches) =>
      tCase info pred scrutinee
        ({| bcontext := zero_branch.(bcontext); bbody := tRel 0 |} :: successor_branches)
  | _ => body
  end.

Definition replace_method_application (t : Ast.term) : Ast.term :=
  match t with
  | tFix defs focus => tFix (map (map_def id change_zero_branch) defs) focus
  | _ => t
  end.

Check eq_refl : check_term (staged_block guard_nat_quoted)
  (replace_method_application renamed_nat_ind) = false.

CoInductive guard_stream : Type :=
| guard_stream_cons : guard_nat -> guard_stream -> guard_stream.

MetaRocq Quote Definition zeros :=
  (cofix zeros := guard_stream_cons guard_zero zeros).

Definition check_cofix_block (t : Ast.term) : bool :=
  match t with
  | tCoFix defs _ =>
      @template_guard elim_guard_checker ContextSet.empty Monomorphic_ctx
        Retroknowledge.empty (staged_block guard_nat_quoted) true [] defs
  | _ => true
  end.

Check eq_refl : check_cofix_block zeros = false.

Inductive guard_list (A : Type) : Type :=
| guard_nil : guard_list A
| guard_cons : A -> guard_list A -> guard_list A.

MetaRocq Run (tmBind (quote_block "guard_list") (tmDefinition "guard_list_quoted")).

Check eq_refl : check_generated guard_list_quoted Sort.type0 = Some true.

Inductive guard_vector (A : Type) : guard_nat -> Type :=
| guard_empty : guard_vector A guard_zero
| guard_extend : forall n, A -> guard_vector A n -> guard_vector A (guard_succ n).

MetaRocq Run (tmBind (quote_block "guard_vector") (tmDefinition "guard_vector_quoted")).

Check eq_refl : check_generated guard_vector_quoted sProp = Some true.

Inductive guard_tree : Type :=
| guard_node : guard_forest -> guard_tree
with guard_forest : Type :=
| guard_no_trees : guard_forest
| guard_trees : guard_tree -> guard_forest -> guard_forest.

MetaRocq Run (tmBind (quote_block "guard_tree") (tmDefinition "guard_tree_quoted")).
MetaRocq Run (tmBind (quote_block "guard_forest") (tmDefinition "guard_forest_quoted")).

Check eq_refl : check_generated guard_tree_quoted sProp = Some true.
Check eq_refl : check_generated guard_forest_quoted sProp = Some true.

Inductive guard_changing_parameter (n : guard_nat) : Type :=
| guard_end : guard_changing_parameter n
| guard_next : guard_changing_parameter (guard_succ n) -> guard_changing_parameter n.

MetaRocq Run (tmBind (quote_block "guard_changing_parameter")
  (tmDefinition "guard_changing_parameter_quoted")).

Check eq_refl : check_generated guard_changing_parameter_quoted sProp = Some true.

Inductive guard_function_tree : Type :=
| guard_leaf : guard_function_tree
| guard_function_node : (guard_nat -> guard_function_tree) -> guard_function_tree.

MetaRocq Run (tmBind (quote_block "guard_function_tree") (tmDefinition "guard_function_tree_quoted")).

Check eq_refl : check_generated guard_function_tree_quoted sProp = Some true.

Module LiftedMotive.
(* Distributed under the terms of the MIT license. *)
(** Regression for a lifted motive domain. The block keeps the generated
    eliminator shape and both guards accept it. Its declarations and bodies
    type-check using the ordinary PCUIC rules independently of acceptance. *)
Import utils.
Import PCUICToTemplate.
Import TemplateStaged TemplateConversionFoundations.

Module LiftedMotiveCorrespondence.
Import PCUICAst PCUICAnnotationSkeleton.
Import PCUICFixElimGuard.
Import PCUICEnvironment.

Definition candidate_name := mkBindAnn nAnon Relevant.
Definition candidate_empty_name : kername := (MPfile ["LiftedMotiveCandidate"], "Empty").
Definition candidate_empty := tInd (mkInd candidate_empty_name 0) [] [].
Definition candidate_low := Sort.type0.
Definition candidate_target := Sort.super candidate_low.
Definition candidate_high := Sort.super candidate_target.
Definition original_motive :=
  tProd candidate_name candidate_low candidate_target candidate_empty (tSort candidate_low).
Definition lifted_motive :=
  tProd candidate_name candidate_high candidate_target
    (tUp candidate_low candidate_high candidate_empty) (tSort candidate_low).

Example motive_erasure_agrees :
  annotation_skeleton original_motive = annotation_skeleton lifted_motive.
Proof. reflexivity. Qed.

Example lifted_motive_model_views_agree :
  PCUICReflect.eqb_term
    (model_sort_view lifted_motive) (model_sort_view original_motive) = true.
Proof. reflexivity. Qed.

Definition motive_domain := tUp candidate_low candidate_high candidate_empty.
Definition apply_lifted_motive (predicate argument : nat) :=
  tApp candidate_name candidate_high candidate_target
    motive_domain (tSort candidate_low) (tRel predicate) (tRel argument).
Definition lifted_rest_type :=
  tProd candidate_name candidate_low candidate_low candidate_empty
    (apply_lifted_motive 1 0).
Definition candidate_motive_sort := Sort.sort_of_product candidate_high candidate_target.
Definition candidate_rest_sort := Sort.sort_of_product candidate_low candidate_low.
Definition lifted_fix_type :=
  tProd candidate_name candidate_motive_sort candidate_rest_sort lifted_motive lifted_rest_type.
Definition lifted_empty_match :=
  tCase {| ci_ind := mkInd candidate_empty_name 0; ci_npar := 0;
           ci_relevance := Relevant |}
    {| puinst := []; psort := candidate_low; pparams := []; pindices := [];
       pcontext := [vass candidate_name candidate_low candidate_empty];
       preturn := apply_lifted_motive 2 0 |}
    (tRel 0) [].
Definition lifted_fix_body :=
  tLambda candidate_name candidate_motive_sort candidate_rest_sort lifted_motive lifted_rest_type
    (tLambda candidate_name candidate_low candidate_low candidate_empty
      (apply_lifted_motive 1 0) lifted_empty_match).
Definition lifted_fix_def : BasicAst.def sort term :=
  {| dname := candidate_name; dtype := lifted_fix_type;
     dsort := Sort.sort_of_product candidate_motive_sort candidate_rest_sort; dbody := lifted_fix_body; rarg := 1 |}.

Definition candidate_empty_body : one_inductive_body :=
  {| ind_name := "Empty"; ind_indices := []; ind_sort := candidate_low;
     ind_type := tSort candidate_low; ind_type_sort := candidate_target;
     ind_kelim := Some IntoAny; ind_ctors := []; ind_projs := [];
     ind_relevance := Relevant |}.
Definition candidate_empty_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0;
     ind_params := []; ind_bodies := [candidate_empty_body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition candidate_declared_env : global_env_ext :=
  ({| universes := ContextSet.empty;
      declarations := [(candidate_empty_name, InductiveDecl candidate_empty_block)];
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).
Example lifted_empty_guard_accepted :
  check_fix candidate_declared_env [] [lifted_fix_def] = true.
Proof. reflexivity. Qed.
Example lifted_empty_shape_matches_generated :
  option_map (fun defs => PCUICNamelessDef.nl (annotation_skeleton (tFix defs 0)))
    (PCUICSyntacticPositivityEliminators.gen_elim_block
      candidate_empty_block candidate_empty_name [] candidate_low) =
  Some (PCUICNamelessDef.nl (annotation_skeleton (tFix [lifted_fix_def] 0))).
Proof. reflexivity. Qed.
Example lifted_empty_structural_check :
  PCUICCumulativitySpec.wf_fixpoint candidate_declared_env.1 [lifted_fix_def] = true.
Proof. reflexivity. Qed.

Import config.
Import PCUICTyping PCUICWfUniverses PCUICCases PCUICAnnotationSkeletonLemmas.
Import ssreflect ssrbool Lia.
Definition candidate_ci := {| ci_ind := mkInd candidate_empty_name 0; ci_npar := 0; ci_relevance := Relevant |}.
Definition candidate_pred := {| puinst := []; psort := candidate_low;
  pparams := []; pindices := [];
  pcontext := [vass candidate_name candidate_low candidate_empty];
  preturn := apply_lifted_motive 2 0 |}.
Lemma candidate_predctx :
  case_predicate_context candidate_ci candidate_empty_block candidate_empty_body candidate_pred =
  [vass candidate_name candidate_low candidate_empty].
Proof.
  change ([vass candidate_name (subst_instance_sort [] Sort.type0) candidate_empty] = [vass candidate_name candidate_low candidate_empty]).
  now rw subst_instance_sort_type0.
Qed.
Section TypingCandidate.
Context {cf : checker_flags} {gc : GuardChecker}.
Context (Σ : global_env_ext).
Context (declared : declared_inductive Σ (mkInd candidate_empty_name 0)
  candidate_empty_block candidate_empty_body).

Lemma candidate_empty_typed Γ : wf_local Σ Γ ->
  typing Σ Γ candidate_empty (tSort candidate_low).
Proof.
  intro local.
  pose proof (type_Ind Σ Γ _ [] [] candidate_empty_block candidate_empty_body
    local declared eq_refl (ctx_inst_nil _ _)) as typed.
  change (typing Σ Γ candidate_empty (tSort (subst_instance_sort [] Sort.type0))) in typed.
  now rw subst_instance_sort_type0 in typed.
Qed.

Lemma candidate_vass_typed Γ A s :
  typing Σ Γ A (tSort s) -> isSortRel s Relevant ->
  lift_typing typing Σ Γ (j_vass_s candidate_name A s).
Proof.
  intros typed relevant. split; [exact tt|]. exists s. split; [exact typed|].
  constructor. now split.
Qed.

Lemma candidate_up_wf : wf_sort Σ candidate_high.
Proof. exact (wf_sort_super (wf_sort_super (wf_sort_type0 Σ))). Qed.

Lemma candidate_low_high : leq_sort (global_ext_constraints Σ) candidate_low candidate_high.
Proof. cbn. intros v satisfies. cbn. lia. Qed.

Lemma candidate_up_typed Γ : wf_local Σ Γ ->
  typing Σ Γ motive_domain (tSort candidate_high).
Proof.
  intro local. exact (type_Up Σ Γ candidate_empty candidate_low candidate_high
    (candidate_empty_typed Γ local) candidate_up_wf candidate_low_high).
Qed.

Lemma candidate_motive_typed Γ : wf_local Σ Γ ->
  typing Σ Γ lifted_motive (tSort candidate_motive_sort).
Proof.
  intro local.
  have domain := candidate_up_typed Γ local.
  have judge := candidate_vass_typed Γ motive_domain candidate_high domain eq_refl.
  have local' := localenv_cons_abs local judge.
  have codomain := type_Sort Σ _ candidate_low local' (wf_sort_type0 Σ).
  have product := type_Prod Σ Γ candidate_name motive_domain (tSort candidate_low)
    candidate_high candidate_target judge codomain.
  exact product.
Qed.

Lemma candidate_apply_typed Γ predicate argument :
  wf_local Σ Γ ->
  typing Σ Γ (tRel predicate) lifted_motive ->
  typing Σ Γ (tRel argument) candidate_empty ->
  typing Σ Γ (apply_lifted_motive predicate argument) (tSort candidate_low).
Proof.
  intros local pred arg.
  have domain := candidate_up_typed Γ local.
  have judge := candidate_vass_typed Γ motive_domain candidate_high domain eq_refl.
  have local' := localenv_cons_abs local judge.
  have codomain := type_Sort Σ _ candidate_low local' (wf_sort_type0 Σ).
  have raised := type_Raise Σ Γ (tRel argument) candidate_empty candidate_low candidate_high
    arg (candidate_empty_typed Γ local) candidate_up_wf candidate_low_high.
  exact (type_App Σ Γ (tRel predicate) candidate_name motive_domain (tSort candidate_low)
    candidate_high candidate_target (tRel argument) judge codomain pred raised).
Qed.

Lemma candidate_rest_typed Γ : wf_local Σ Γ ->
  typing Σ (Γ ,, vass candidate_name candidate_motive_sort lifted_motive)
    lifted_rest_type (tSort candidate_rest_sort).
Proof.
  intro local.
  have motive := candidate_motive_typed Γ local.
  have motivejudge := candidate_vass_typed Γ lifted_motive candidate_motive_sort motive eq_refl.
  have localP := localenv_cons_abs local motivejudge.
  have domain := candidate_empty_typed _ localP.
  have judge := candidate_vass_typed _ candidate_empty candidate_low domain eq_refl.
  have localX := localenv_cons_abs localP judge.
  have pred : typing Σ ((Γ ,, vass candidate_name candidate_motive_sort lifted_motive) ,, vass candidate_name candidate_low candidate_empty) (tRel 1) lifted_motive.
  { exact (type_Rel Σ _ 1 _ localX eq_refl). }
  have arg : typing Σ ((Γ ,, vass candidate_name candidate_motive_sort lifted_motive) ,, vass candidate_name candidate_low candidate_empty) (tRel 0) candidate_empty.
  { exact (type_Rel Σ _ 0 _ localX eq_refl). }
  have applied := candidate_apply_typed _ 1 0 localX pred arg.
  exact (type_Prod Σ _ candidate_name candidate_empty (apply_lifted_motive 1 0)
    candidate_low candidate_low judge applied).
Qed.

Lemma candidate_fix_type_typed Γ : wf_local Σ Γ ->
  typing Σ Γ lifted_fix_type
    (tSort (Sort.sort_of_product candidate_motive_sort candidate_rest_sort)).
Proof.
  intro local. apply type_Prod.
  - exact (candidate_vass_typed Γ lifted_motive candidate_motive_sort
      (candidate_motive_typed Γ local) eq_refl).
  - exact (candidate_rest_typed Γ local).
Qed.

Lemma candidate_case_typed Γ : wf_local Σ Γ ->
  typing Σ ((Γ ,, vass candidate_name candidate_motive_sort lifted_motive) ,,
    vass candidate_name candidate_low candidate_empty)
    lifted_empty_match (apply_lifted_motive 1 0).
Proof.
  intro local.
  have motive := candidate_motive_typed Γ local.
  have motivejudge := candidate_vass_typed Γ lifted_motive candidate_motive_sort motive eq_refl.
  have localP := localenv_cons_abs local motivejudge.
  have judge := candidate_vass_typed _ candidate_empty candidate_low
    (candidate_empty_typed _ localP) eq_refl.
  have localX := localenv_cons_abs localP judge.
  have judgeY := candidate_vass_typed _ candidate_empty candidate_low
    (candidate_empty_typed _ localX) eq_refl.
  have localY := localenv_cons_abs localX judgeY.
  set cx := ((Γ ,, vass candidate_name candidate_motive_sort lifted_motive) ,,
    vass candidate_name candidate_low candidate_empty).
  have pred : typing Σ (cx ,, vass candidate_name candidate_low candidate_empty)
    (tRel 2) lifted_motive.
  { exact (type_Rel Σ _ 2 _ localY eq_refl). }
  have arg : typing Σ (cx ,, vass candidate_name candidate_low candidate_empty)
    (tRel 0) candidate_empty.
  { exact (type_Rel Σ _ 0 _ localY eq_refl). }
  have preturn := candidate_apply_typed _ 2 0 localY pred arg.
  have predX : typing Σ cx (tRel 1) lifted_motive.
  { exact (type_Rel Σ _ 1 _ localX eq_refl). }
  have argX : typing Σ cx (tRel 0) candidate_empty.
  { exact (type_Rel Σ _ 0 _ localX eq_refl). }
  have result := candidate_apply_typed _ 1 0 localX predX argX.
  have codsort := type_Sort Σ _ candidate_low localY (wf_sort_type0 Σ).
  have lambdatyped := type_Lambda Σ cx candidate_name candidate_empty
    (apply_lifted_motive 2 0) (tSort candidate_low) candidate_low candidate_target
    judgeY codsort preturn.
  have fullresult := type_App Σ cx _ candidate_name candidate_empty (tSort candidate_low)
    candidate_low candidate_target (tRel 0) judgeY codsort lambdatyped argX.
  eapply (type_Conv Σ cx lifted_empty_match _ _ candidate_low).
  - eapply type_Case with (mdecl := candidate_empty_block) (idecl := candidate_empty_body)
    (indices := []) (ps := candidate_low).
    + exact declared.
    + change (typing Σ (cx ,,, case_predicate_context candidate_ci candidate_empty_block candidate_empty_body candidate_pred) (apply_lifted_motive 2 0) (tSort candidate_low)).
      rw candidate_predctx. exact preturn.
    + exact argX.
    + constructor; try reflexivity.
      * split; [reflexivity|]. constructor; [reflexivity|constructor].
      * apply wf_local_c_of_wf_local.
        change (wf_local Σ (cx ,,, case_predicate_context candidate_ci candidate_empty_block candidate_empty_body candidate_pred)).
        rw candidate_predctx. exact localY.
      * constructor; [|constructor]. constructor. reflexivity.
      * constructor.
    + constructor; constructor.
    + change (typing Σ cx (case_type
        (case_predicate_context candidate_ci candidate_empty_block candidate_empty_body candidate_pred)
        candidate_pred [] (tRel 0)) (tSort candidate_low)).
      rw candidate_predctx. exact fullresult.
  - exact result.
  - change (convSpec0 typing Σ cx (case_type
        (case_predicate_context candidate_ci candidate_empty_block candidate_empty_body candidate_pred)
        candidate_pred [] (tRel 0)) (apply_lifted_motive 1 0) (tSort candidate_low)).
    rw candidate_predctx.
    exact (conv_beta typing Σ cx candidate_name candidate_empty
      (apply_lifted_motive 2 0) (tRel 0) (tSort candidate_low)
      candidate_low candidate_target candidate_name candidate_empty (tSort candidate_low)
      candidate_low candidate_target judgeY codsort preturn argX judgeY codsort preturn argX lambdatyped).
Qed.

Lemma candidate_fix_body_typed Γ : wf_local Σ Γ ->
  typing Σ Γ lifted_fix_body lifted_fix_type.
Proof.
  intro local.
  have motive := candidate_motive_typed Γ local.
  have motivejudge := candidate_vass_typed Γ lifted_motive candidate_motive_sort motive eq_refl.
  have localP := localenv_cons_abs local motivejudge.
  have judge := candidate_vass_typed _ candidate_empty candidate_low
    (candidate_empty_typed _ localP) eq_refl.
  have localX := localenv_cons_abs localP judge.
  have pred : typing Σ ((Γ ,, vass candidate_name candidate_motive_sort lifted_motive) ,,
    vass candidate_name candidate_low candidate_empty) (tRel 1) lifted_motive.
  { exact (type_Rel Σ _ 1 _ localX eq_refl). }
  have arg : typing Σ ((Γ ,, vass candidate_name candidate_motive_sort lifted_motive) ,,
    vass candidate_name candidate_low candidate_empty) (tRel 0) candidate_empty.
  { exact (type_Rel Σ _ 0 _ localX eq_refl). }
  have result := candidate_apply_typed _ 1 0 localX pred arg.
  exact (type_Lambda Σ Γ candidate_name lifted_motive _ lifted_rest_type
    candidate_motive_sort candidate_rest_sort motivejudge (candidate_rest_typed Γ local)
    (type_Lambda Σ _ candidate_name candidate_empty _ (apply_lifted_motive 1 0)
      candidate_low candidate_low judge result (candidate_case_typed Γ local))).
Qed.

Lemma candidate_fix_declarations_typed :
  All (on_def_type (lift_typing1 (typing Σ)) []) [lifted_fix_def].
Proof.
  constructor; [|constructor]. split; [exact tt|].
  exists (Sort.sort_of_product candidate_motive_sort candidate_rest_sort).
  split; [exact (candidate_fix_type_typed [] localenv_nil)|].
  constructor. split; reflexivity.
Qed.

Lemma candidate_fix_bodies_typed :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context [lifted_fix_def]) [])
    [lifted_fix_def].
Proof.
  have local : wf_local Σ [].
  { constructor. }
  have typed := candidate_fix_type_typed [] local.
  have judge := candidate_vass_typed [] lifted_fix_type
    (Sort.sort_of_product candidate_motive_sort candidate_rest_sort) typed eq_refl.
  have fixlocal : wf_local Σ (fix_context [lifted_fix_def]).
  { exact (localenv_cons_abs local judge). }
  constructor; [|constructor]. split.
  - exact (candidate_fix_body_typed _ fixlocal).
  - exists (Sort.sort_of_product candidate_motive_sort candidate_rest_sort).
    split; [exact (candidate_fix_type_typed _ fixlocal)|].
    constructor. split; reflexivity.
Qed.
End TypingCandidate.

(** Translate the completed diagnostic declaration to the staged Template input. *)
Definition candidate_template_declarations :=
  match trans_global_decls candidate_declared_env.1.(declarations) with
  | Some declarations => declarations
  | None => []
  end.
Definition candidate_staged_declarations := stage_completed candidate_template_declarations.

Example candidate_staged_translation :
  staged_declarations_translation candidate_declared_env.1.(declarations)
    candidate_staged_declarations.
Proof. apply staged_translation_completed. reflexivity. Qed.

(** The Template guard sees the original generated shape after erasing lifts. *)
Example lifted_empty_template_accepted :
  TemplateFixElimGuard.check_fix candidate_staged_declarations []
    (map template_erased_definition [lifted_fix_def]) = true.
Proof. reflexivity. Qed.

(** The lifted representative satisfies the declaration and body typing
    premises that the correspondence theorem receives from SafeChecker. *)
Lemma lifted_empty_typed_premises {cf : checker_flags} {gc : GuardChecker} :
  All (on_def_type (lift_typing1 (typing candidate_declared_env)) []) [lifted_fix_def] ×
  All (on_def_body (lift_typing1 (typing candidate_declared_env))
    (fix_context [lifted_fix_def]) []) [lifted_fix_def].
Proof.
  have declared : declared_inductive candidate_declared_env
    (mkInd candidate_empty_name 0) candidate_empty_block candidate_empty_body.
  { split; [left; reflexivity | reflexivity]. }
  split.
  - exact (candidate_fix_declarations_typed candidate_declared_env declared).
  - exact (candidate_fix_bodies_typed candidate_declared_env declared).
Qed.

End LiftedMotiveCorrespondence.

End LiftedMotive.

From MetaRocq.PCUIC.ElimGuard Require Import PCUICFixElimGuardCorrect.
From MetaRocq.PCUIC.SyntacticPositivity Require Import PCUICSyntacticPositivityCorrect.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker.ElimGuard Require Import TemplateFixElimGuardCorrect.

(** The two kernel resource builders [template_guard_resources] and
    [template_guard_resources_complete] need [TemplateGuardCorrespondence],
    which quantifies over every typed block. With Prop <= Type that class
    does not hold for ElimGuard (see [PropLift] in the exploration notes), so
    the former tests [sound_resources] and [complete_resources] cannot be
    stated. The guard is registered through the reannotation contracts
    instead, conditionally on the agreement of model views, and the
    obligation class must still resolve. *)
Section KernelIntegration.
  Context {cf : config.checker_flags}.
  Local Existing Instance elim_guard_checker_correct.
  Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.

  Definition sound_contract allow (views : elim_model_views_allowed allow) :
    TemplateGuardReadback.guard_sound_on (cf := cf)
      (gc := PCUICFixElimGuard.elim_guard_checker)
      (tgc := TemplateFixElimGuard.elim_guard_checker) allow :=
    elim_guard_sound_on allow views.

  Definition compatible_contract allow (views : elim_model_views_allowed allow) :
    TemplateGuardReadback.guard_compatible_on (cf := cf)
      (gc := PCUICFixElimGuard.elim_guard_checker)
      (tgc := TemplateFixElimGuard.elim_guard_checker) allow :=
    elim_guard_compatible_on allow views.

  Definition obligation_resources :
    TemplateGuardSpecification.TemplateGuardObligations
      (gc := PCUICFixElimGuard.elim_guard_checker)
      (tgc := TemplateFixElimGuard.elim_guard_checker) := _.
End KernelIntegration.

(** * Bidirectional reannotation of an empty eliminator

    The cast view repairs the discrepancy caused by a checked cast.
    The reference case rule also admits inputs without inversion indices.
    The direct case checker requires these indices before running the guard. *)
From MetaRocq.Common Require BasicAst Kernames EnvironmentTyping.
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICAstUtils PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateDirectConversionModel TemplateDirectCheckEliminations
  TemplateBidirectional PCUICSafeConversionComplete.

Module BidirectionalElim.
Import config BasicAst Kernames EnvironmentTyping PCUICAst PCUICLiftSubst PCUICAstUtils
  PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICCases PCUICAnnotationSkeletonLemmas
  PCUICDeepNormal PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction
  PCUICToTemplate TemplateConversionFoundations TemplateConversionContexts
  TemplateBidirectional PCUICSafeConversionComplete ssreflect ssrbool
  LiftedMotive.LiftedMotiveCorrespondence.
Local Existing Instance PCUICFixElimGuard.elim_guard_checker.
Local Existing Instance elim_guard_checker_correct.
Local Existing Instances syntactic_positivity_criterion syntactic_positivity_stable.
Local Existing Instance TemplateFixElimGuard.elim_guard_checker.
Local Abbreviation Σ := candidate_declared_env.
Local Abbreviation E := candidate_empty.
Local Abbreviation lo := candidate_low.
Local Abbreviation hi := candidate_target.
Local Abbreviation ps := (Sort.sort_of_product lo hi).
Local Abbreviation rs := (Sort.sort_of_product lo lo).
Local Abbreviation ts := (Sort.sort_of_product ps rs).
Local Abbreviation b := candidate_name.
Local Abbreviation P := original_motive.

(** The motive takes an inhabitant of Empty to a type. Under the two
    lambdas [px 1] denotes [P x]. The source casts the empty match to
    this result type, which is convertible to the inferred case type. *)
Definition px i := tApp b lo hi E (tSort lo) (tRel i) (tRel 0).
Definition rest := tProd b lo lo E (px 1).
Definition ty := tProd b ps rs P rest.
Definition pred := {| puinst := []; psort := lo; pparams := []; pindices := [];
  pcontext := [vass b lo E]; preturn := px 2 |}.
Definition empty_case := tCase candidate_ci pred (tRel 0) [].
Definition body := tLambda b ps rs P rest (tLambda b lo lo E (px 1) empty_case).
Definition member : def sort term :=
  {| dname := b; dtype := ty; dsort := ts; dbody := body; rarg := 1 |}.
Definition raw := template_erased_definition member.
Definition source_predicate inv : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [b];
     Ast.preturn := trans (px 2); Ast.pinvert := inv |}.
Definition source_case inv := Ast.tCase candidate_ci (source_predicate inv) (Ast.tRel 0) [].
Definition cast_body inv := Ast.tLambda b (trans P) (Ast.tLambda b (trans E)
  (Ast.tCast (source_case inv) Cast (trans (px 1)))).
Definition source_member inv := TemplateBasicAst.map_def id (fun _ => cast_body inv) raw.
Definition cast_member := source_member (Some []).

(** The direct checker removes this cast. The raw Template guard retains
    it when comparing the block with the generated eliminator. *)
Example cast_view valid_instance :
  @TemplateDirectCheckEliminations.direct_cast_view
    (staged_completed_view candidate_staged_declarations)
    (TemplateDirectConversionModel.staged_direct_signatures candidate_staged_declarations) valid_instance
    (Ast.tFix [cast_member] 0) = Ast.tFix [raw] 0.
Proof. reflexivity. Qed.

Example verdicts :
  TemplateFixElimGuard.check_fix candidate_staged_declarations [] [raw] = true /\
  TemplateFixElimGuard.check_fix candidate_staged_declarations [] [cast_member] = false /\
  PCUICFixElimGuard.check_fix Σ [] [member] = true.
Proof. repeat split; reflexivity. Qed.

Local Abbreviation viewed := (template_guard_view Σ candidate_staged_declarations).

Example cast_view_accepted :
  viewed [cast_member] = [raw] /\
  TemplateFixElimGuard.check_fix candidate_staged_declarations [] (viewed [cast_member]) = true.
Proof. split; reflexivity. Qed.

(** Changing only [pinvert] survives the cast view. The generated
    predicate has [Some []], even though Empty has no indices. *)
Example missing_inversion_rejected :
  TemplateFixElimGuard.check_fix candidate_staged_declarations []
    (viewed [source_member None]) = false.
Proof. reflexivity. Qed.

(** This input never reaches the recursive guard in the direct checker.
    Even after the direct view maps the predicate, [pinvert] is absent. *)
Example direct_case_missing_inversion declarations universes backend valid Γ
    (view : Ast.term -> Ast.term) params indices motive scrutinee branches :
  @TemplateDirectCheckEliminations.direct_case declarations universes backend valid Γ
    candidate_ci (Ast.map_predicate id view view (source_predicate None)) (Ast.tRel 0)
    params indices motive scrutinee branches = Partial.p_ret None.
Proof. reflexivity. Qed.

Section Derivation.
Context {cf : checker_flags}.
Local Abbreviation prefix := (empty_ext empty_global_env).
Local Lemma block_wf : on_inductive (lift_typing typing) prefix candidate_empty_name candidate_empty_block.
Proof.
  refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
  - constructor; [|constructor]. refine {| ind_cunivs := [] |}.
    + reflexivity.
    + reflexivity.
    + split; [exact tt|]. exists hi. split.
      * apply type_Sort; [constructor|apply wf_sort_type0].
      * constructor. split; reflexivity.
    + constructor.
    + exact tt.
    + split; constructor; try (left; reflexivity); try reflexivity.
    + reflexivity.
  - constructor.
  - reflexivity.
  - reflexivity.
  - constructor.
  - exact (bodies_sorts_uniform_singleton _).
  - reflexivity.
  - right. constructor; reflexivity.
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
Lemma environment_wf : wf Σ.
Proof.
  split; [exact (box empty_universes)|].
  constructor; [constructor|]. constructor; [constructor|exact empty_udecl|exact block_wf].
Qed.

Local Lemma declared : declared_inductive Σ (mkInd candidate_empty_name 0)
    candidate_empty_block candidate_empty_body.
Proof. split; [left; reflexivity|reflexivity]. Qed.
Local Definition etype := candidate_empty_typed Σ declared.
Local Definition binder := candidate_vass_typed Σ.
Local Abbreviation ex := (vass b lo E).
Local Abbreviation parameter := (vass b ps P).
Local Lemma pw Γ (w : wf_local Σ Γ) : typing Σ Γ P (tSort ps).
Proof.
  have j := binder Γ E lo (etype Γ w) eq_refl.
  exact (type_Prod Σ Γ b E (tSort lo) lo hi j
    (type_Sort Σ _ lo (localenv_cons_abs w j) (wf_sort_type0 Σ))).
Qed.

Local Lemma extendE Γ (w : wf_local Σ Γ) : wf_local Σ (Γ ,, ex).
Proof. exact (localenv_cons_abs w (binder Γ E lo (etype Γ w) eq_refl)). Qed.

Local Lemma extendP Γ (w : wf_local Σ Γ) : wf_local Σ (Γ ,, parameter).
Proof. exact (localenv_cons_abs w (binder Γ P ps (pw Γ w) eq_refl)). Qed.

Local Lemma pxt Γ i (w : wf_local Σ Γ) (hp : typing Σ Γ (tRel i) P)
    (hx : typing Σ Γ (tRel 0) E) : typing Σ Γ (px i) (tSort lo).
Proof.
  exact (type_App Σ Γ (tRel i) b E (tSort lo) lo hi (tRel 0)
    (binder Γ E lo (etype Γ w) eq_refl)
    (type_Sort Σ _ lo (extendE Γ w) (wf_sort_type0 Σ)) hp hx).
Qed.

Local Lemma ty_typed Γ (w : wf_local Σ Γ) : typing Σ Γ ty (tSort ts).
Proof.
  have v := extendP Γ w. have x := extendE _ v.
  exact (type_Prod Σ Γ b P rest ps rs (binder Γ P ps (pw Γ w) eq_refl)
    (type_Prod Σ _ b E (px 1) lo lo (binder _ E lo (etype _ v) eq_refl)
      (pxt _ 1 x (type_Rel Σ _ 1 _ x eq_refl) (type_Rel Σ _ 0 _ x eq_refl)))).
Qed.

Context (inj : DeepTypeCtorInjStatement Σ) (heads : DeclarativeNeutralInjectivity Σ)
    (norm : TypingCertificates.DeepNormalizationIn Σ) (cmp : DeclarativeComparisonInjectivity Σ).
Local Abbreviation derives := (annotation_derivation environment_wf inj heads norm cmp).
Local Lemma check_same Γ source t T s (tyT : typing Σ Γ T (tSort s))
    (infer : derives (ej_infer Γ source t T)) :
  derives (ej_check Γ source t T).
Proof.
  eapply annotate_check with (hinferred := tyT) (hexpected := tyT).
  - exact infer.
  - apply isconv_term_view_reflexive.
Qed.

Local Lemma sortE Γ : derives (ej_sort Γ (trans E) E lo).
Proof.
  eapply annotate_sort.
  - exact (annotate_Ind environment_wf inj heads norm cmp Γ _ [] [] []
      candidate_empty_block candidate_empty_body declared eq_refl
      (annotate_arguments_nil _ _ _ _ _ Γ)).
  - change (whred Σ Γ (tSort (subst_instance_sort [] Sort.type0)) (tSort lo)). rw subst_instance_sort_type0. apply dn_red_refl.
Qed.

Local Lemma sortlo Γ : derives (ej_sort Γ (trans (tSort lo)) (tSort lo) hi).
Proof. eapply annotate_sort; [apply annotate_Sort, wf_sort_type0|apply dn_red_refl]. Qed.

Local Lemma sortP Γ : derives (ej_sort Γ (trans P) P ps).
Proof.
  eapply annotate_sort; [apply annotate_Prod; [apply sortE|reflexivity|apply sortlo]|apply dn_red_refl].
Qed.

Local Lemma infer_app Γ src f (w : wf_local Σ (Γ ,, ex))
    (hf : derives (ej_infer (Γ ,, ex) src f P)) :
  derives (ej_infer (Γ ,, ex) (Ast.mkApps src [Ast.tRel 0])
    (tApp b lo hi E (tSort lo) f (tRel 0)) (tSort lo)).
Proof.
  refine (annotate_App _ _ _ _ _ _ src (Ast.tRel 0) _ _ _ _ _ _ _ _ _).
  - eapply annotate_product; [exact hf|apply dn_red_refl].
  - apply (check_same _ _ _ _ _ (etype _ w)).
    exact (annotate_Rel environment_wf inj heads norm cmp (Γ ,, ex) 0 ex eq_refl).
Qed.

Local Lemma infer_px Γ i (w : wf_local Σ (Γ ,, ex))
    (h : nth_error (Γ ,, ex) i = Some parameter) :
  derives (ej_infer (Γ ,, ex) (trans (px i)) (px i) (tSort lo)).
Proof.
  apply (infer_app Γ (Ast.tRel i) (tRel i) w).
  exact (annotate_Rel environment_wf inj heads norm cmp _ i parameter h).
Qed.

Local Lemma sort_px Γ i (w : wf_local Σ (Γ ,, ex))
    (h : nth_error (Γ ,, ex) i = Some parameter) :
  derives (ej_sort (Γ ,, ex) (trans (px i)) (px i) lo).
Proof. eapply annotate_sort; [exact (infer_px _ _ w h)|apply dn_red_refl]. Qed.

Local Lemma sort_rest Γ (w : wf_local Σ (Γ ,, parameter)) :
  derives (ej_sort (Γ ,, parameter) (trans rest) rest rs).
Proof.
  eapply annotate_sort; [apply annotate_Prod; [apply sortE|reflexivity|]|apply dn_red_refl].
  exact (sort_px _ 1 (extendE _ w) eq_refl).
Qed.

Local Lemma sort_ty Γ (w : wf_local Σ Γ) : derives (ej_sort Γ (trans ty) ty ts).
Proof.
  eapply annotate_sort; [apply annotate_Prod; [apply sortP|reflexivity|]|apply dn_red_refl].
  exact (sort_rest _ (extendP _ w)).
Qed.
Local Abbreviation cx Γ := ((Γ ,, parameter) ,, ex).
Local Abbreviation redex := (tApp b lo hi E (tSort lo)
  (tLambda b lo hi E (tSort lo) (px 2)) (tRel 0)).
Local Lemma predctx :
  case_predicate_context candidate_ci candidate_empty_block candidate_empty_body pred = [ex].
Proof. exact candidate_predctx. Qed.

(** The same cast view also recovers the erasure of the typed lifted
    representative. The combined test proves both kernel checks. *)
Example lifted_cast_view_iff :
  template_recursive_guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge)
    candidate_staged_declarations false [] (viewed [cast_member]) = true <->
  PCUICGuard.fix_guard Σ [] [lifted_fix_def] /\ wf_fixpoint Σ [lifted_fix_def].
Proof.
  destruct (@lifted_empty_typed_premises cf PCUICFixElimGuard.elim_guard_checker)
    as [types bodies].
  exact (elim_recursive_guard_view_iff Σ candidate_staged_declarations false []
    [lifted_fix_def] environment_wf candidate_staged_translation inj norm cmp
    localenv_nil types bodies eq_refl (fun _ => eq_refl) [cast_member] eq_refl).
Qed.

Local Lemma infer_case inv Γ (w : wf_local Σ (cx Γ)) :
  derives (ej_infer (cx Γ) (source_case inv) empty_case redex).
Proof.
  have x := extendE _ w.
  have ret := sort_px _ 2 x eq_refl.
  change redex with (case_type [ex] pred [] (tRel 0)). rw -predctx.
  unfold empty_case, source_case.
  refine (annotate_Case environment_wf inj heads norm cmp (cx Γ) candidate_ci
    (source_predicate inv) pred (Ast.tRel 0) (tRel 0) [] [] [] lo candidate_empty_block candidate_empty_body
    declared eq_refl eq_refl _ _ _ _ _ _ _ _ _).
  - constructor; try reflexivity.
    + split; [reflexivity|]. constructor; [reflexivity|constructor].
    + constructor; [|constructor]. constructor. reflexivity.
  - constructor.
  - constructor.
  - cbn zeta. rw predctx. apply annotate_context_ass; [constructor|apply sortE|reflexivity].
  - cbn zeta. rw predctx. exact ret.
  - eapply annotate_inductive.
    + exact (annotate_Rel environment_wf inj heads norm cmp (cx Γ) 0 ex eq_refl).
    + apply dn_red_refl.
  - constructor.
  - constructor.
  - cbn zeta. rw predctx.
    eapply annotate_sort; [|apply dn_red_refl].
    apply (infer_app _ (Ast.tLambda b (trans E) (trans (px 2))) _ w).
    apply annotate_Lambda; [apply sortE|reflexivity|exact (infer_px _ 2 x eq_refl)|apply sortlo].
Qed.

(** Validate the cast by beta conversion of the motive applied to [x]. *)
Local Lemma check_case inv Γ (w : wf_local Σ (cx Γ)) :
  derives (ej_check (cx Γ) (source_case inv) empty_case (px 1)).
Proof.
  have x := extendE _ w.
  have arg := type_Rel Σ _ 0 _ w eq_refl.
  have cod := type_Sort Σ _ lo x (wf_sort_type0 Σ).
  have j := binder _ E lo (etype _ w) eq_refl.
  have ret := pxt _ 2 x (type_Rel Σ _ 2 _ x eq_refl) (type_Rel Σ _ 0 _ x eq_refl).
  have result := pxt _ 1 w (type_Rel Σ _ 1 _ w eq_refl) arg.
  have lam := type_Lambda Σ _ b E (px 2) (tSort lo) lo hi j cod ret.
  have full := type_App Σ _ _ b E (tSort lo) lo hi (tRel 0) j cod lam arg.
  refine (annotate_check _ _ _ _ _ _ _ _ redex (px 1) lo full result (infer_case inv Γ w) _).
  apply (isconv_term_view_iff _ _ _ _ _ _ _ _).2. apply sq.
  exact (conv_beta typing Σ _ b E (px 2) (tRel 0) (tSort lo)
    lo hi b E (tSort lo) lo hi j cod ret arg j cod ret arg lam).
Qed.

Local Lemma infer_body inv Γ (w : wf_local Σ Γ) :
  derives (ej_infer Γ (cast_body inv) body ty).
Proof.
  have v := extendP _ w. have x := extendE _ v.
  apply annotate_Lambda; [apply sortP|reflexivity| |exact (sort_rest _ v)].
  apply annotate_Lambda; [apply sortE|reflexivity| |exact (sort_px _ 1 x eq_refl)].
  eapply annotate_Cast; [exact (sort_px _ 1 x eq_refl)|exact (check_case inv _ x)].
Qed.

(** [annotate_Case] imposes no premise on the input's [pinvert]. *)
Lemma source_reannotates inv :
  derives (ej_mfix [] (fix_context [member]) [source_member inv] [member]).
Proof.
  have w : wf_local Σ (fix_context [member]).
  { constructor; [constructor|exact (binder [] ty ts (ty_typed [] localenv_nil) eq_refl)]. }
  apply annotate_mfix_cons.
  - reflexivity.
  - reflexivity.
  - exact (sort_ty [] localenv_nil).
  - reflexivity.
  - exact (sort_ty _ w).
  - exact (check_same _ _ _ _ _ (ty_typed _ w) (infer_body inv _ w)).
  - apply annotate_mfix_nil.
Qed.

Lemma cast_reannotates :
  derives (ej_mfix [] (fix_context [member]) [cast_member] [member]).
Proof. exact (source_reannotates (Some [])). Qed.

(** On the unmodified source the checked cast itself is an obstruction. *)
Theorem cast_incompatible : ~ TemplateGuardAgreement (fun _ _ src => src).
Proof.
  intros compatible.
  have iff := compatible Σ candidate_staged_declarations false []
    [cast_member] [member] environment_wf inj heads norm cmp candidate_staged_translation
    localenv_nil cast_reannotates.
  have yes := proj2 iff (proj2 (proj2 verdicts)).
  change (TemplateFixElimGuard.check_fix candidate_staged_declarations [] [cast_member] = true) in yes.
  rw (proj1 (proj2 verdicts)) in yes. discriminate.
Qed.

(** Even after removing casts, unrestricted agreement would accept
    the input with missing inversion indices. *)
Theorem missing_inversion_incompatible : ~ TemplateGuardCompatibility.
Proof.
  intros compatible.
  have iff := @template_guard_iff cf _ _ _ _ _ compatible Σ candidate_staged_declarations false []
    [source_member None] [member] environment_wf inj heads norm cmp candidate_staged_translation
    localenv_nil (source_reannotates None).
  have yes := proj2 iff (proj2 (proj2 verdicts)).
  change (TemplateFixElimGuard.check_fix candidate_staged_declarations []
    (viewed [source_member None]) = true) in yes.
  rw missing_inversion_rejected in yes. discriminate.
Qed.
End Derivation.

Theorem incompatible_under_kernel_assumptions {cf : checker_flags} :
  direct_kernel_assumptions -> ~ TemplateGuardCompatibility.
Proof.
  intros [injectivity normalization comparison].
  destruct (injectivity Σ environment_wf) as [inj].
  destruct (normalization Σ environment_wf) as [norm].
  destruct (comparison Σ environment_wf) as [cmp].
  exact (missing_inversion_incompatible inj (comparison_neutral_injectivity cmp) norm cmp).
Qed.
End BidirectionalElim.
