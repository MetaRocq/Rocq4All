(* Distributed under the terms of the MIT license. *)
(** Execute the reconstruction branch on the nested size example. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SetModel Require Import ReadbackEnvironment ReadbackPipeline
  RecursorView RoseSizeGuardTests ReplayClosedNat.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require Import TemplateConversionTestFixtures
  TemplateDirectCheck TemplateNestedUniformPositivity TemplateKernelView.
Local Open Scope bs_scope.

Module RoseInput.
Import RoseSizeData.
(** Use the same nested block as RoseSizeData, replacing the shape-only
    constructor result with the full type that readback checks. *)
Definition rose_decl : mutual_inductive_body :=
  let args := [vass (bn "l") sa roses] in
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies := [{| ind_name := "rose"; ind_indices := []; ind_sort := sa;
       ind_type := tSort sa; ind_type_sort := Sort.super sa;
       ind_kelim := Some IntoAny;
       ind_ctors := [{| cstr_name := "node"; cstr_args := args;
          cstr_indices := []; cstr_type := it_mkProd_or_LetIn args sa rose; cstr_arity := 1 |}];
       ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition trees := mk_global_env univs
  (List.app wrapped_top ((rose_kn, InductiveDecl rose_decl) :: nl_env)) Retroknowledge.empty.

(** The checker returns the kernel view, which may change the raw
    declaration syntax. Check the actual view before using the theorem. *)
Definition tree_input := Eval vm_compute in
  match trans_global_env trees with
  | Some t => t | None => Ast.Env.empty_global_env end.

End RoseInput.

Module RoseExecution.
Import RoseInput.

(** Each prefix must return both its kernel view and the very cache
    computed from that view. [grow] checks the next declaration in that
    prefix, using the pipeline's actual guard and positivity decision. *)
Definition u := tree_input.(Ast.Env.universes).
Definition r := tree_input.(Ast.Env.retroknowledge).
Definition one := @ReadbackEnvironment.declaration sprop_checker_flags
  RecursorView.checker RecursorView.decision template_uniform_positivity_check u r.

Definition replay := @ReadbackEnvironment.replay sprop_checker_flags
  RecursorView.checker RecursorView.decision u r.
Definition walk := @ReadbackEnvironment.declarations sprop_checker_flags
  RecursorView.checker RecursorView.decision template_uniform_positivity_check u r.
Definition prefix_run ds :=
  let v := kernel_decls_view u r ds in walk ds ↦ Some (v, replay v).

Lemma grow kn d ds prefix cache :
  prefix_run ds ->
  kernel_decls_view u r ds = prefix ->
  replay prefix = cache ->
  one cache prefix kn d ↦ Some (kernel_decl_view u r prefix kn d) ->
  prefix_run ((kn,d)::ds).
Proof.
  intros prev <- <- head.
  unfold prefix_run, walk. cbn [kernel_decls_view ReadbackEnvironment.declarations].
  eapply direct_bind_some; [exact prev|].
  eapply direct_bind_some; [exact head|].
  apply hasdef_ret.
Qed.

Lemma finish :
  prefix_run tree_input.(Ast.Env.declarations) ->
  @ReadbackPipeline.reconstructed sprop_checker_flags tree_input ↦ Some (kernel_env_view tree_input).
Proof.
  intros prefix.
  eapply direct_bind_some; [exact prefix|].
  apply hasdef_ret.
Qed.

(** Evaluate intermediate answers before continuing a bind. Pure recursive
    calls have finite graph certificates. A conversion probe can also
    suspend a call while it waits for a separate partial computation. *)
Lemma eval_return {A} (x y : A) : x = y -> p_ret x ↦ y.
Proof. intros <-. apply hasdef_ret. Qed.
Lemma eval_tree {A B} (f : forall a : A, orec A B (B a)) C (x y : C) :
  x = y -> orec_returns f (o_ret x) y.
Proof. intros <-. constructor. Qed.
Lemma probe_tree {A B} (f : forall a : A, orec A B (B a)) (p : partial (option bool))
  (other : orec A B (option bool)) y x :
  p ↦ x ->
  orec_returns f (match x with Some b => o_ret (Some b) | None => other end) y ->
  orec_returns f (o_grd (defined p) (fun h =>
    match value p h with Some b => o_ret (Some b) | None => other end)) y.
Proof. intros [h e] step. eapply returns_guard with (h := h). now rw e. Qed.

Local Opaque p_bind p_ret computational_pfix o_lift orec_bind.
Ltac run_step :=
  lazymatch goal with
  | |- ?x ↦ _ =>
    first [eapply hasdef_bind
          |eapply eval_return; vm_compute; reflexivity
          |let v := eval hnf in x in
           lazymatch v with
           | @computational_pfix ?A ?B ?f ?q =>
             refine (proj1 (@computational_pfix_graph_iff A B f q _) _)
           end]
  | |- graph _ _ _ => first [solve_partial_graph | apply orec_returns_graph]
  | |- orec_returns _ _ _ =>
    first [eapply orec_returns_bind
          |refine (test_o_lift_returns _ _ _ _)
          |eapply eval_tree; vm_compute; reflexivity
          |eapply returns_call
          |eapply probe_tree]
  end.

Definition suffix n := List.skipn n tree_input.(Ast.Env.declarations).

(** Keep the computed prefix and cache shared during execution. The two
    equalities in [grow] verify both of them by conversion. *)
Ltac extend_run index :=
  let v := eval vm_compute in (suffix index) in
  lazymatch v with
  | (?kn,?d)::?ds =>
    let p := eval vm_compute in (kernel_decls_view u r ds) in
    let c := eval vm_compute in (replay p) in
    pose (prefix := p); pose (cache := c); pose (decl := d);
    refine (grow kn decl ds prefix cache _ _ _ _);
    [ | vm_compute; reflexivity | vm_compute; reflexivity | repeat run_step ]
  end.

Lemma size_step : prefix_run (suffix 1) -> prefix_run (suffix 0).
Proof. intro older. extend_run 0. exact older. Qed.
Lemma add_step : prefix_run (suffix 2) -> prefix_run (suffix 1).
Proof. intro older. extend_run 1. exact older. Qed.
Lemma rose_step : prefix_run (suffix 3) -> prefix_run (suffix 2).
Proof. intro older. extend_run 2. exact older. Qed.
Lemma nat_step : prefix_run (suffix 4) -> prefix_run (suffix 3).
Proof. intro older. extend_run 3. exact older. Qed.
Lemma list_step : prefix_run (suffix 4).
Proof. extend_run 4. apply hasdef_ret. Qed.

Theorem rose_run :
  @ReadbackPipeline.reconstructed sprop_checker_flags tree_input ↦ Some (kernel_env_view tree_input).
Proof. exact (finish (size_step (add_step (rose_step (nat_step list_step))))). Qed.

Theorem rose_pipeline :
  @ReadbackPipeline.run sprop_checker_flags tree_input ↦ Some (kernel_env_view tree_input).
Proof.
  unfold ReadbackPipeline.run. eapply hasdef_bind; [exact rose_run | apply hasdef_ret].
Qed.

Definition nat_input := Eval vm_compute in
  match trans_global_env NatEnv.env0 with Some t => t | None => Ast.Env.empty_global_env end.

Example nat_run :
  @ReadbackPipeline.reconstructed sprop_checker_flags nat_input ↦ Some nat_input.
Proof. repeat run_step. Qed.
End RoseExecution.
