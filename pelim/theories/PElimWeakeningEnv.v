(* Distributed under the terms of the MIT license. *)
(** Transport native PElim typing to an environment preserving the declarations
    and universe information used by the judgment. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Environment.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties
  PElimEliminators PElimEliminatorComputation.
Import PElimEnvTyping.

Section GlobalWeakening.
Context {cf : checker_flags}
  (scheme : induction_hypothesis_scheme)
  (Σ Σ' : global_env_ext).

Context
  (declaration_inclusion : forall kn decl,
    In (kn, decl) Σ.1.(declarations) -> In (kn, decl) Σ'.1.(declarations))
  (universe_levels : global_ext_levels Σ = global_ext_levels Σ')
  (universe_constraints : global_ext_constraints Σ = global_ext_constraints Σ')
  (primitive_inclusion : forall tag kn,
    primitive_constant Σ tag = Some kn -> primitive_constant Σ' tag = Some kn)
  (eliminator_type_inclusion : forall mib ind idecl u s T,
    declared_inductive Σ ind mib idecl ->
    generate_eliminator_type scheme Σ mib ind u s = Some T ->
    generate_eliminator_type scheme Σ' mib ind u s = Some T)
  (eliminator_step_inclusion : forall ind k mib idecl cdecl u s args rhs,
    declared_constructor Σ (ind, k) mib idecl cdecl ->
    generate_eliminator_reduct scheme Σ ind u s args = Some rhs ->
    generate_eliminator_reduct scheme Σ' ind u s args = Some rhs).

Local Abbreviation typing_in := (typing scheme).
Local Abbreviation comparison_in := (convSpec0 scheme typing_in).
Local Abbreviation ty_size := (@typing_size cf scheme).
Local Abbreviation cm_size := (cumulSpec0_size scheme (@typing_size cf scheme)).

Local Lemma weaken_declared_constant c decl :
  declared_constant Σ c decl -> declared_constant Σ' c decl.
Proof. exact (declaration_inclusion c (ConstantDecl decl)). Qed.

Local Lemma weaken_declared_inductive ind mib idecl :
  declared_inductive Σ ind mib idecl -> declared_inductive Σ' ind mib idecl.
Proof.
  intros [declared selected]. split; [|exact selected].
  exact (declaration_inclusion _ (InductiveDecl mib) declared).
Qed.

Local Lemma weaken_declared_constructor c mib idecl cdecl :
  declared_constructor Σ c mib idecl cdecl -> declared_constructor Σ' c mib idecl cdecl.
Proof. intros [declared selected]. split; [now apply weaken_declared_inductive|exact selected]. Qed.

Local Lemma weaken_declared_projection proj mib idecl cdecl pdecl :
  declared_projection Σ proj mib idecl cdecl pdecl ->
  declared_projection Σ' proj mib idecl cdecl pdecl.
Proof.
  intros [declared selected]. split; [now apply weaken_declared_constructor|exact selected].
Qed.

Local Lemma weaken_wf_universe u : wf_universe Σ u -> wf_universe Σ' u.
Proof. unfold wf_universe. now rw universe_levels. Qed.

Local Lemma weaken_wf_sort s : wf_sort Σ s -> wf_sort Σ' s.
Proof. destruct s; cbn; try tauto. apply weaken_wf_universe. Qed.

Local Lemma weaken_consistent_instance uctx u :
  consistent_instance_ext Σ uctx u -> consistent_instance_ext Σ' uctx u.
Proof. unfold consistent_instance_ext. now rw universe_levels universe_constraints. Qed.

Local Lemma weaken_compare_sort pb s s' :
  compare_sort Σ pb s s' -> compare_sort Σ' pb s s'.
Proof. now rw universe_constraints. Qed.

Local Lemma weaken_compare_universe pb u u' :
  compare_universe Σ pb u u' -> compare_universe Σ' pb u u'.
Proof. now rw universe_constraints. Qed.

Local Lemma weaken_compare_instance pb u u' :
  cmp_universe_instance (compare_universe Σ pb) u u' ->
  cmp_universe_instance (compare_universe Σ' pb) u u'.
Proof. now rw universe_constraints. Qed.

Local Lemma weaken_eq_sort s s' :
  eq_sort Σ s s' -> eq_sort Σ' s s'.
Proof. now rw universe_constraints. Qed.

Local Lemma weaken_eq_universe u u' :
  eq_universe Σ u u' -> eq_universe Σ' u u'.
Proof. now rw universe_constraints. Qed.

Local Lemma weaken_eq_instance u u' :
  cmp_universe_instance (eq_universe Σ) u u' ->
  cmp_universe_instance (eq_universe Σ') u u'.
Proof. now rw universe_constraints. Qed.

Local Lemma weaken_leq_sort s s' :
  leq_sort (global_ext_constraints Σ) s s' ->
  leq_sort (global_ext_constraints Σ') s s'.
Proof. now rw universe_constraints. Qed.

Local Lemma weaken_variance_instance variance u u' :
  cmp_universe_instance_variance (eq_universe Σ) variance u u' ->
  cmp_universe_instance_variance (eq_universe Σ') variance u u'.
Proof. now rw universe_constraints. Qed.

Create HintDb global_transport.
#[local] Hint Resolve weaken_declared_constant weaken_declared_inductive
  weaken_declared_constructor weaken_declared_projection weaken_wf_universe
  weaken_wf_sort weaken_consistent_instance weaken_compare_sort
  weaken_compare_universe weaken_compare_instance primitive_inclusion
  weaken_eq_sort weaken_eq_universe weaken_eq_instance weaken_leq_sort weaken_variance_instance
  eliminator_type_inclusion eliminator_step_inclusion : global_transport.

Local Ltac match_size_bound :=
  first [apply Nat.le_refl | assumption |
    lazymatch goal with
    | |- _ <= Nat.max ?left ?right =>
      first [eapply Nat.le_trans with (m := left); [match_size_bound | apply Nat.le_max_l]
           | eapply Nat.le_trans with (m := right); [match_size_bound | apply Nat.le_max_r]]
    | |- _ <= S _ => apply le_S; match_size_bound
    end].

Local Ltac solve_size_bound := apply Nat.lt_succ_r; match_size_bound.

Local Ltac transport_typing ty :=
  match goal with
  | premise : typing_in Σ _ _ _ |- _ =>
    exact (ty _ _ _ premise ltac:(solve_size_bound))
  end.

Local Ltac transport_comparison cm :=
  match goal with
  | premise : comparison_in Σ _ _ _ _ |- _ =>
    exact (cm _ _ _ _ premise ltac:(solve_size_bound))
  end.

Local Ltac transport_binder ty :=
  lazymatch goal with
  | premise : lift_typing0 (typing_in Σ ?gamma) ?j |- _ =>
    eapply lift_typing_size_impl with (tu := premise)
      (Psize := fun _ _ proof => ty_size proof);
      let subproof := fresh "subproof" in let smaller := fresh "smaller" in
      intros ? ? subproof smaller; apply (ty _ _ _ subproof); solve_size_bound
  end.

Local Ltac typing_bound ty :=
  lazymatch type of ty with
  | forall gamma t T (proof : typing_in Σ gamma t T), _ < ?bound -> _ => bound
  end.

Local Ltac transport_local ty :=
  lazymatch goal with
  | premise : All_local_env (lift_typing1 (typing_in Σ)) ?gamma |- _ =>
    let checked := fresh "checked" in let bound := typing_bound ty in
    assert (checked : All_local_env (lift_typing1
      (fun Γ t T => typing_in Σ Γ t T × typing_in Σ' Γ t T)) gamma) by
      (apply (@wf_local_conj_bounded cf scheme
        (fun _ => typing_in Σ') Σ gamma premise bound);
        [intros ? ? ? ? smaller; eapply ty; exact smaller | solve_size_bound]);
    apply (All_local_env_impl _ _ _ checked);
    intros ? ? judgment; eapply lift_typing_impl with (1 := judgment);
    intros ? ? pair; exact pair.2
  end.

Local Ltac transport_arguments ty :=
  match goal with
  | premise : ctx_inst (typing_in Σ) ?gamma ?args ?Δ |- _ =>
    let checked := fresh "checked" in let bound := typing_bound ty in
    assert (checked : ctx_inst (fun Γ t T => typing_in Σ Γ t T × typing_in Σ' Γ t T)
      gamma args Δ) by
      (apply (@ctx_inst_conj_bounded cf scheme
        (fun _ => typing_in Σ') Σ gamma args Δ premise bound);
        [intros ? ? ? smaller; eapply ty; exact smaller | solve_size_bound]);
    apply (ctx_inst_impl _ _ _ _ _ checked); intros ? ? pair; exact pair.2
  end.

Local Ltac transport_primitive ty :=
  match goal with
  | premise : primitive_typing_hyps typing_in Σ ?gamma ?p |- _ =>
    let checked := fresh "checked" in let bound := typing_bound ty in
    assert (checked : primitive_typing_hyps
      (fun env Γ t T => typing_in env Γ t T × typing_in Σ' Γ t T) Σ gamma p) by
      (apply (@primitive_typing_hyps_conj_bounded cf scheme
        (fun _ => typing_in Σ') Σ gamma p premise bound);
        [intros ? ? ? smaller; eapply ty; exact smaller | solve_size_bound]);
    destruct checked as [i|f|s|array universe hty hdef hvalue]; constructor;
    [now apply weaken_wf_universe|exact hty.2|exact hdef.2|
      eapply All_impl; [exact hvalue|intros ? pair; exact pair.2]]
  end.

Local Lemma typing_global_step env Γ t T
    (derivation : typing_in env Γ t T) :
  env = Σ ->
  (forall Γ t T (proof : typing_in Σ Γ t T), ty_size proof < ty_size derivation ->
    typing_in Σ' Γ t T) ->
  (forall Γ t u T (proof : comparison_in Σ Γ t u T),
    cm_size proof < ty_size derivation -> comparison_in Σ' Γ t u T) ->
  typing_in Σ' Γ t T.
Proof.
  intros same ty cm. destruct derivation; subst.
  all: cbn [typing_size] in ty, cm; fold (@typing_size cf scheme) in ty, cm.
  - eapply type_Rel; [transport_local ty|eassumption].
  - eapply type_Sort; [transport_local ty|now apply weaken_wf_sort].
  - eapply type_Prod; [transport_binder ty|transport_typing ty].
  - eapply type_Lambda; [transport_binder ty|transport_typing ty|transport_typing ty].
  - eapply type_LetIn; [transport_binder ty|transport_typing ty|transport_typing ty].
  - eapply type_App; [transport_binder ty|transport_typing ty|transport_typing ty|transport_typing ty].
  - eapply type_Const; [transport_local ty|now apply weaken_declared_constant|now apply weaken_consistent_instance].
  - eapply type_Ind; eauto with global_transport.
    + transport_local ty.
    + transport_arguments ty.
  - eapply type_Construct; eauto with global_transport.
    + transport_local ty.
    + transport_arguments ty.
  - eapply type_Elim; eauto with global_transport.
    + transport_local ty.
    + transport_typing ty.
  - eapply type_Proj; eauto with global_transport; try transport_typing ty.
    transport_arguments ty.
  - eapply type_Prim; eauto with global_transport.
    + transport_local ty.
    + transport_primitive ty.
  - eapply type_Conv; [transport_typing ty|transport_typing ty|transport_comparison cm].
  - eapply type_Up; [transport_typing ty|now apply weaken_wf_sort|now apply weaken_leq_sort].
  - eapply type_Raise; try transport_typing ty; eauto with global_transport.
  - eapply type_Lower; try transport_typing ty; eauto with global_transport.
  - eapply type_UpA; try transport_typing ty; eauto with global_transport.
  - eapply type_Nat; [eassumption|transport_local ty|eapply declaration_inclusion; eassumption].
Qed.

Local Lemma cumul_ctx_inst_second Γ args args' tel :
  conv_ctx_inst (fun Γ t u T =>
    comparison_in Σ Γ t u T × comparison_in Σ' Γ t u T) Γ args args' tel ->
  conv_ctx_inst (fun Γ => comparison_in Σ' Γ) Γ args args' tel.
Proof.
  induction 1 as [|na sd A a a' args args' tl head tail step|na sd b A args args' tl tail step].
  - apply conv_ctx_inst_nil.
  - apply conv_ctx_inst_ass; [exact head.2|exact step].
  - now apply conv_ctx_inst_def.
Qed.

Local Lemma cumul_prims_second Γ primitive primitive' :
  conv_prims (fun Γ t u T => comparison_in Σ Γ t u T × comparison_in Σ' Γ t u T)
    (compare_universe Σ Conv) Γ primitive primitive' ->
  conv_prims (fun Γ => comparison_in Σ' Γ) (compare_universe Σ' Conv) Γ primitive primitive'.
Proof.
  destruct 1 as [i|f|s|a a' instances types defaults values]; constructor.
  - now apply weaken_compare_universe.
  - exact types.2.
  - exact defaults.2.
  - eapply All2_impl; [exact values|intros ? ? pair; exact pair.2].
Qed.

Local Ltac comparison_bound cm :=
  lazymatch type of cm with
  | forall gamma t u T (proof : comparison_in Σ gamma t u T), _ < ?bound -> _ => bound
  | forall gamma t u T (proof : comparison_in Σ gamma t u T), _ < ?bound -> _ => bound
  end.

Local Ltac transport_compared_arguments cm :=
  lazymatch goal with
  | premise : conv_ctx_inst _ _ _ _ _ |- _ =>
    let bound := comparison_bound cm in
    apply cumul_ctx_inst_second;
    apply (@cumul_ctx_inst_conj_bounded cf scheme
      (comparison_in Σ') Σ _ _ _ _ premise bound);
    [intros ? ? ? ? ? smaller; eapply cm; exact smaller | solve_size_bound]
  end.

Local Ltac transport_compared_primitive cm :=
  lazymatch goal with
  | premise : conv_prims _ _ _ _ _ |- _ =>
    let bound := comparison_bound cm in
    apply cumul_prims_second;
    apply (@cumul_prims_conj_bounded cf scheme
      (comparison_in Σ') Σ _ _ _ premise bound);
    [intros ? ? ? ? ? smaller; eapply cm; exact smaller | solve_size_bound]
  end.

Local Lemma comparison_global_step Γ t u T (derivation : comparison_in Σ Γ t u T) :
  (forall Γ t T (proof : typing_in Σ Γ t T), ty_size proof < cm_size derivation ->
    typing_in Σ' Γ t T) ->
  (forall Γ t u T (proof : comparison_in Σ Γ t u T),
    cm_size proof < cm_size derivation -> comparison_in Σ' Γ t u T) ->
  comparison_in Σ' Γ t u T.
Proof.
  intros ty cm. destruct derivation.
  all: try (match goal with
    | relevance : is_irrelevant _ _ _ _ |- _ =>
      destruct relevance as [relevance_sort [sorted condition]]
    | relevance : is_relevant _ _ _ _ |- _ =>
      destruct relevance as [relevance_sort [sorted condition]]
    end).
  all: cbn [cumulSpec0_size] in ty, cm.
  - eapply conv_Trans; [transport_local ty|transport_comparison cm|transport_comparison cm].
  - eapply conv_Sym. transport_comparison cm.
  - apply conv_Refl. transport_typing ty.
  - eapply conv_Conv; [transport_comparison cm|transport_typing ty|transport_comparison cm].
  - eapply conv_Ind; eauto with global_transport.
    + transport_local ty.
    + transport_compared_arguments cm.
  - eapply conv_Construct; eauto with global_transport.
    + transport_local ty.
    + transport_compared_arguments cm.
  - eapply conv_Sort; eauto with global_transport. transport_local ty.
  - eapply conv_Const; eauto with global_transport. transport_local ty.
  - eapply conv_App; eauto with global_transport; try transport_binder ty; transport_comparison cm.
  - eapply conv_Lambda; eauto with global_transport; try transport_binder ty; transport_comparison cm.
  - eapply conv_Prod; eauto with global_transport; try transport_binder ty; transport_comparison cm.
  - eapply conv_LetIn; eauto with global_transport; try transport_binder ty; transport_comparison cm.
  - eapply conv_Proj; eauto with global_transport;
      try transport_typing ty; try transport_comparison cm; transport_compared_arguments cm.
  - eapply conv_Prim; eauto with global_transport.
    + transport_local ty.
    + transport_primitive ty.
    + transport_primitive ty.
    + transport_compared_primitive cm.
  - eapply conv_beta; [transport_binder ty|transport_typing ty..].
  - eapply conv_zeta; [transport_binder ty|transport_typing ty|transport_typing ty].
  - eapply conv_rel; try eassumption. transport_local ty.
  - eapply conv_delta; eauto with global_transport. transport_typing ty.
  - eapply conv_proj; eauto with global_transport; try transport_typing ty.
    transport_arguments ty.
  - eapply conv_quot_lift; eauto with global_transport; try transport_typing ty.
    exists relevance_sort. split; [transport_typing ty|exact condition].
  - eapply conv_quot_ind; eauto with global_transport; try transport_typing ty.
    exists relevance_sort. split; [transport_typing ty|exact condition].
  - apply conv_PI; try transport_typing ty.
    exists relevance_sort. split; [transport_typing ty|exact condition].
  - eapply conv_η_fun; [transport_binder ty|transport_typing ty|transport_typing ty|transport_typing ty|transport_comparison cm].
  - eapply conv_η_record; eauto with global_transport; try transport_typing ty.
    transport_comparison cm.
  - eapply conv_Elim; eauto with global_transport; transport_typing ty.
  - eapply conv_eliminator; eauto with global_transport; transport_typing ty.
  - eapply conv_Raise; try transport_comparison cm; try transport_typing ty;
      eauto with global_transport.
  - eapply conv_Lower; try transport_comparison cm; try transport_typing ty;
      eauto with global_transport.
  - eapply conv_Up; try transport_comparison cm; eauto with global_transport.
  - eapply conv_up_refl; try transport_typing ty; eauto with global_transport.
  - eapply conv_up_up; try transport_typing ty; eauto with global_transport.
  - eapply conv_up_Prod; try transport_binder ty; try transport_typing ty;
      eauto with global_transport.
  - eapply conv_up_dom; try transport_binder ty; try transport_typing ty;
      eauto with global_transport.
  - eapply conv_UpA; try transport_typing ty; try transport_comparison cm;
      eauto with global_transport.
  - eapply conv_upA_beta; try transport_binder ty; try transport_typing ty;
      eauto with global_transport.
  - eapply conv_up_Ind; try transport_local ty; try transport_arguments ty;
      eauto with global_transport.
  - eapply conv_Construct_irr; try transport_local ty; try transport_typing ty;
      try transport_compared_arguments cm; eauto with global_transport.
  - eapply conv_nat_view; transport_typing ty.
  - eapply conv_eliminator_motive_up; try eassumption; try transport_typing ty;
      eauto with global_transport.
Qed.

(** A declaration-only extension preserves all native typing and comparison
    judgments when the two eliminator operations are stable under it. *)
Lemma typing_comparison_global_weakening :
  (forall Γ t T, typing_in Σ Γ t T -> typing_in Σ' Γ t T) ×
  (forall Γ t u T, comparison_in Σ Γ t u T -> comparison_in Σ' Γ t u T).
Proof.
  eapply typing_cumulSpec0_size_ind.
  - intros Γ t T derivation. apply (typing_global_step Σ Γ t T derivation eq_refl).
  - exact comparison_global_step.
Qed.

End GlobalWeakening.

Section DeclaredArity.
Context {cf : checker_flags}
  (pc : PElimGlobalMaps.PositivityCriterion)
  (scheme : induction_hypothesis_scheme)
  (Σ : global_env).

Context
  (eliminator_type_extend : forall (base : global_env) univs mib ind idecl u s T,
    strictly_extends_decls base Σ ->
    declared_inductive base ind mib idecl ->
    generate_eliminator_type scheme (base, univs) mib ind u s = Some T ->
    generate_eliminator_type scheme (Σ, univs) mib ind u s = Some T)
  (eliminator_step_extend : forall (base : global_env) univs ind k mib idecl cdecl u s args rhs,
    strictly_extends_decls base Σ ->
    declared_constructor base (ind, k) mib idecl cdecl ->
    generate_eliminator_reduct scheme (base, univs) ind u s args = Some rhs ->
    generate_eliminator_reduct scheme (Σ, univs) ind u s args = Some rhs).

Local Lemma lookup_at_declared_universes {P : global_env_ext -> context -> judgment -> Type}
    {kn decl} :
  PElimGlobalMaps.on_global_env (pc := pc) P Σ ->
  lookup_env Σ kn = Some decl ->
  ∑ base : global_env,
    strictly_extends_decls base Σ ×
    PElimGlobalMaps.on_global_decl (pc := pc) P
      (base, universes_decl_of_decl decl) kn decl.
Proof.
  clear eliminator_type_extend eliminator_step_extend.
  unfold PElimGlobalMaps.on_global_env.
  destruct Σ as [univs declarations retro]; cbn.
  intros [valid declarations_wf].
  induction declarations_wf as [|base name declaration formed ih checked]; cbn; [discriminate|].
  case: eqb_specT => [same below|_ lookup].
  - subst name. injection below as ->. exists (mk_global_env univs base retro). split.
    + constructor; try reflexivity. now exists [(kn, decl)].
    + exact (PElimGlobalMaps.on_global_decl_d _ _ _ _ _ _ checked).
  - destruct (ih lookup) as [base_env [ext typed]].
    exists base_env. split; [|exact typed].
    destruct ext as [same_univs [prefix all_decls] same_retro]. constructor; try assumption.
    cbn in *. exists ((name, declaration) :: prefix). now rw all_decls.
Qed.

(** Lookup supplies an arity judgment in the full environment, under the
    universe context recorded by the inductive block. *)
Lemma declared_inductive_arity_typing ind mib idecl :
  wf pc scheme Σ ->
  declared_inductive Σ ind mib idecl ->
  ∑ s, typing scheme
    (Σ, mib.(ind_universes)) [] idecl.(ind_type) (tSort s).
Proof.
  intros formed [declared selected].
  assert (found : lookup_env Σ ind.(inductive_mind) = Some (InductiveDecl mib)).
  { apply lookup_global_Some_iff_In_NoDup; [|exact declared].
    eapply PElimGlobalMaps.NoDup_on_global_decls. exact formed.2. }
  destruct (lookup_at_declared_universes formed found) as [base [extended on_decl]].
  change (PElimGlobalMaps.on_inductive (pc := pc)
    (lift_typing (typing scheme))
    (base, mib.(ind_universes)) ind.(inductive_mind) mib) in on_decl.
  pose proof (Alli_nth_error _ _ _ _ _ _ (PElimGlobalMaps.onInductives on_decl) selected)
    as on_component.
  destruct (PElimGlobalMaps.onArity on_component) as [_ [s [arity _]]].
  destruct extended as [same_universes [prefix declarations] same_retroknowledge].
  assert (extended : strictly_extends_decls base Σ).
  { split; [exact same_universes|now exists prefix|exact same_retroknowledge]. }
  exists s.
  refine ((typing_comparison_global_weakening scheme
    (base, mib.(ind_universes)) (Σ, mib.(ind_universes)) _ _ _ _ _ _).1 _ _ _ arity).
  - intros kn decl member. cbn in *. rw declarations. now apply in_or_app; right.
  - unfold global_ext_levels. cbn. now rw same_universes.
  - unfold global_ext_constraints, global_constraints. cbn. now rw same_universes.
  - intros tag kn registered. unfold primitive_constant in *. cbn in *.
    now rw -same_retroknowledge.
  - intros. eapply eliminator_type_extend; eassumption.
  - intros. eapply eliminator_step_extend; eassumption.
Qed.

End DeclaredArity.
