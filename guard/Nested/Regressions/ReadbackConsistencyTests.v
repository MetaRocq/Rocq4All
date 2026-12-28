(* Distributed under the terms of the MIT license. *)
(** Consistency of reconstructed outputs, including the complete nested
    rose-tree run and the plain [nat] and [Void] environments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuard PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import SetTheory ModelAxioms SupportedDec RecursorView ReplayClosedNat ReadbackConsistency.
From MetaRocq.SetModel Require Import ReadbackEnvironment ReadbackPipeline RoseSizeGuardTests RoseReadback.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveCorrectness TemplateKernelView.
From Partial Require Import Util Partial.
Set Default Goal Selector "!".

Module ReadbackConsistencyTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Module RC := ReadbackConsistency.ReadbackConsistency Z C.
Import NatEnv.

Example nat_checks :
  axiom_freeb env0 = true /\ RC.S.D.direct_okb env0 = true /\ constructor_fieldsb env0 = true.
Proof. vm_compute. repeat split. Qed.

Theorem nat_recursor_consistent (em : RC.S.D.em_hyp) na s t :
  Sort.is_propositional s = true ->
  @typing sprop_checker_flags RecursorView.checker (empty_ext env0) []
    t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
Proof.
  destruct nat_checks as [ha [hok hf]].
  exact (@RC.recursor_wf_consistency sprop_checker_flags em env0 na s t
    (@env0_wf RecursorView.checker) eq_refl ha hok hf).
Qed.

(** Run 340: the side conditions of [RC.readback_consistency_checked] that live
    on the accepted Template environment, evaluated on the translation of [env0]. *)
Example nat_template_checks :
  match trans_global_env env0 with
  | Some checked =>
      template_axiom_freeb checked && template_params_freshb checked
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** Run 340: why [constructor_fieldsb] cannot move to [checked]. Lifting the
    field of [S] by [tUp] leaves the translation unchanged but makes
    [prod_ind_shape] fail. (Well-formedness of [env1] is not claimed.) *)
Definition ctorS_up : constructor_body :=
  {| cstr_name := "S"; cstr_args := [vass g_name g_sort (tUp g_sort g_sort natT)]; cstr_indices := [];
     cstr_type := tProd g_name g_sort g_sort natT natT; cstr_arity := 1 |}.
Definition env1 :=
  add_global_decl empty_global_env
    (nat_kn, InductiveDecl {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
      ind_bodies := [{| ind_name := "nat"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
        ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny; ind_ctors := [ctorO; ctorS_up];
        ind_projs := []; ind_relevance := Relevant |}];
      ind_universes := Monomorphic_ctx; ind_variance := None |}).

Example fields_not_erasure_invariant :
  trans_global_env env1 = trans_global_env env0 /\
  constructor_fieldsb env0 = true /\ constructor_fieldsb env1 = false.
Proof. vm_compute. repeat split. Qed.
(** Run 341: all four side conditions of [RC.readback_consistency_output] on
    the translation of [env0]. [template_constructor_fieldsb] replays the
    readback on [checked]; it can only hold if the cache reconstructed [nat]. *)
Example nat_output_checks :
  match trans_global_env env0 with
  | Some checked =>
      checked.(Ast.Env.retroknowledge) = Retroknowledge.empty /\
      (template_axiom_freeb checked && template_params_freshb checked &&
       @template_constructor_fieldsb sprop_checker_flags checked) = true
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

(** A nonempty input for which the entire partial reconstruction executes.
    No successful run or well-formed PCUIC witness is assumed here. *)
Definition void_body : one_inductive_body :=
  {| ind_name := "Void"; ind_indices := []; ind_sort := g_sort; ind_type := tSort g_sort;
     ind_type_sort := Sort.super g_sort; ind_kelim := Some IntoAny; ind_ctors := [];
     ind_projs := []; ind_relevance := Relevant |}.
Definition void_key : kername := (MPfile ["Readback"], "Void").
Definition void_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := []; ind_bodies := [void_body];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition void_env := add_global_decl empty_global_env (void_key, InductiveDecl void_block).
Definition void_raw := match trans_global_env void_env with
| Some t => t | None => Ast.Env.empty_global_env end.
Example void_translation :
  trans_global_env void_env = Some void_raw /\
  map fst void_raw.(Ast.Env.declarations) = [void_key].
Proof. vm_compute. split; reflexivity. Qed.

Example void_run : @ReadbackPipeline.reconstructed sprop_checker_flags void_raw ↦ Some void_raw.
Proof.
  repeat first [apply hasdef_ret | eapply hasdef_bind].
Qed.

Local Instance recursor_correct :
  @PCUICGuardSpecification.GuardCheckerCorrect sprop_checker_flags RecursorView.checker :=
  RecursorView.correct sprop_checker_flags.

Theorem void_consistent
    (kernel : direct_kernel_assumptions (cf:=sprop_checker_flags) (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion sprop_checker_flags RecursorView.checker))
    (em : RC.S.D.em_hyp) :
  @RC.consistent_output sprop_checker_flags void_raw.
Proof.
  exact (@RC.readback_consistency_output sprop_checker_flags kernel em void_raw void_raw
    void_run eq_refl eq_refl eq_refl eq_refl).
Qed.

Theorem void_nested_consistent
    (kernel : direct_kernel_assumptions (cf:=sprop_checker_flags) (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion sprop_checker_flags RecursorView.checker))
    (em : RC.S.D.em_hyp) (pairs : RC.S.D.Fold.pair_induction) :
  @RC.consistent_output sprop_checker_flags void_raw.
Proof.
  exact (@RC.readback_nested_consistency sprop_checker_flags kernel em pairs void_raw void_raw
    void_run eq_refl eq_refl eq_refl).
Qed.

Module Nested.
Import RoseSizeData.

Include RoseInput.

Definition accepts_nested (env : global_env) :=
  match trans_global_env env with
  | Some t => template_axiom_freeb t && @RC.template_direct_okb sprop_checker_flags t
  | None => false
  end.

Example rose_output :
  accepts_nested trees = true /\
  match trans_global_env trees with
  | Some t => @template_constructor_fieldsb sprop_checker_flags t = false
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Example rose_cache :
  map fst (@ReadbackEnvironment.readback_cache sprop_checker_flags
    RecursorView.checker RecursorView.decision (kernel_env_view tree_input)) =
  [size_kn; add_kn; rose_kn; nat_kn; rl_kn].
Proof. vm_compute. reflexivity. Qed.

Example rose_view :
  trans_global_env trees = Some tree_input /\
  @template_constructor_fieldsb sprop_checker_flags (kernel_env_view tree_input) = false /\
  @RC.template_direct_okb sprop_checker_flags (kernel_env_view tree_input) = true.
Proof. vm_compute. repeat split. Qed.

Theorem rose_if_reconstructed
    (kernel : direct_kernel_assumptions (cf:=sprop_checker_flags) (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion sprop_checker_flags RecursorView.checker))
    (em : RC.S.D.em_hyp) (pairs : RC.S.D.Fold.pair_induction) checked :
  @ReadbackPipeline.reconstructed sprop_checker_flags tree_input ↦ Some checked ->
  @RC.consistent_output sprop_checker_flags checked.
Proof.
  intro run.
  pose proof (ReadbackEnvironment.run_with_view (cf:=sprop_checker_flags)
    (gc:=ReadbackPipeline.policy) RecursorView.decision tree_input checked run) as [view _].
  subst checked.
  eapply (@RC.readback_nested_consistency sprop_checker_flags kernel em pairs _ _ run);
    vm_compute; reflexivity.
Qed.

(** The run and output checks are proved for this input. The only
    remaining hypotheses are those of the generic nested model. *)
Theorem rose_consistent
    (kernel : direct_kernel_assumptions (cf:=sprop_checker_flags) (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion sprop_checker_flags RecursorView.checker))
    (em : RC.S.D.em_hyp) (pairs : RC.S.D.Fold.pair_induction) :
  @RC.consistent_output sprop_checker_flags (kernel_env_view tree_input).
Proof. exact (rose_if_reconstructed kernel em pairs _ RoseExecution.rose_run). Qed.

Example nat_nested : accepts_nested NatEnv.env0 = true.
Proof. vm_compute. reflexivity. Qed.

(** Replaying a block with its constructor type replaced by a sort
    cannot establish the canonical suffix. *)
Example missing_rose : accepts_nested wrapped_env = false.
Proof. vm_compute. reflexivity. Qed.

(** The ordinary [add] now enters the cache even when it precedes
    [rose]. A let-bound local fixpoint still exceeds the reader's
    fragment. Its absence matters only below the nested declaration. *)
Definition let_add : constant_body :=
  {| cst_type := add_ty;
     cst_body := Some (tLetIn (bn "f") Sort.type0 (tFix [add_def] 0) add_ty (tRel 0) add_ty);
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None;
     cst_height := 0; cst_abbrev := false; cst_opaque := false |}.

Definition before_rose (cb : constant_body) := mk_global_env univs
  ((rose_kn, InductiveDecl rose_decl) :: (add_kn, ConstantDecl cb) :: nl_env)
  Retroknowledge.empty.

Example cached_older_constant : accepts_nested (before_rose add_cb) = true.
Proof. vm_compute. reflexivity. Qed.

Example missing_older_constant :
  accepts_nested (before_rose let_add) = false.
Proof. vm_compute. reflexivity. Qed.

Example missing_newer_constant :
  accepts_nested (mk_global_env univs
    ((add_kn, ConstantDecl let_add) :: (rose_kn, InductiveDecl rose_decl) :: nl_env)
    Retroknowledge.empty) = true.
Proof. vm_compute. reflexivity. Qed.
End Nested.
End ReadbackConsistencyTests.
