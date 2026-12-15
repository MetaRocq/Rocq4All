(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool ssrfun Lia.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils MROption.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAnnotationSkeleton
  PCUICAstUtils PCUICWeakeningEnv PCUICAnnotationSkeletonLemmas PCUICInstConv
  PCUICSigmaCalculus PCUICInduction PCUICNamelessDef PCUICReflect PCUICEquality
  PCUICOnFreeVars PCUICUnivSubst PCUICClosed.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require PCUICRenameConv.
From MetaRocq.Recursion.PositivityCondition.SyntacticPositivity.Eliminators
  Require Import PCUICEliminators PCUICUniformParameters.
From MetaRocq.Recursion.GuardCondition.ElimGuard Require Import PCUICFixElimGuard
  PCUICFixElimGuardUniverses.
Import PCUICEnvironment OptionMonadNotation.

Local Lemma model_views_self_list {A} (compare : A -> A -> bool) xs :
  All (fun x => compare x x = true) xs ->
  forallb2 compare xs xs = true.
Proof.
  intros checked. induction checked as [|x xs hx _ ih]; cbn [forallb2]; [reflexivity|].
  now rw hx ih.
Qed.

Lemma compare_model_views_refl equal_bound :
  (forall s, equal_bound s s = true) ->
  forall t, compare_model_views equal_bound t t = true.
Proof.
  intros bounds t.
  induction t using term_forall_list_ind; cbn [compare_model_views];
    try solve [exact (introP (eqb_term_spec _ _) eq_refl)];
    try solve [now rw ?bounds ?eqb_refl ?IHt ?IHt1 ?IHt2 ?IHt3 ?IHt4].
  - rw !eqb_refl. now apply model_views_self_list.
  - rw !eqb_refl. now apply model_views_self_list.
  - destruct X as [params _].
    rw !eqb_refl (model_views_self_list _ _ params) IHt.
    apply model_views_self_list.
    eapply All_impl; [exact X0|]. intros b [_ hb].
    now rw Nat.eqb_refl hb.
  - rw Nat.eqb_refl. apply model_views_self_list.
    eapply All_impl; [exact X|]. intros d [ty body]. now rw ty body.
Qed.

Lemma check_component_model_view_refl Σ d :
  check_component_model_view (equal_model_bound Σ) d d = true.
Proof.
  have compare t := compare_model_views_refl (equal_model_bound Σ)
    (fun s => proj2 (equal_model_bound_spec Σ s s) ltac:(reflexivity)) t.
  unfold check_component_model_view.
  destruct (eliminator_body_model_view d.(dbody)).
  now rw compare !forallb2_refl.
Qed.

Local Lemma model_views_list_transport {A} (P : A -> Type)
    (before after : A -> A -> bool) xs ys :
  All P xs ->
  (forall x y, P x -> before x y = true -> after x y = true) ->
  forallb2 before xs ys = true -> forallb2 after xs ys = true.
Proof.
  intros ih transport checked.
  apply All2_forallb2.
  apply forallb2_All2 in checked.
  induction checked as [|x y xs ys head tail step] in ih |- *.
  - constructor.
  - depelim ih. constructor; eauto.
Qed.

Local Lemma compare_model_views_transport before after
    (bounds : forall s s', before s s' = true -> after s s' = true) t t' :
  compare_model_views before t t' = true ->
  compare_model_views after t t' = true.
Proof.
  induction t using term_forall_list_ind in t' |- *; destruct t';
    cbn [compare_model_views]; intros checked; try exact checked;
    repeat match goal with
    | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
    end;
    repeat match goal with
    | |- (_ && _) = true => apply andb_true_iff
    | |- _ /\ _ => split
    end; eauto.
  - eapply model_views_list_transport; [exact X| |eassumption].
    intros x y ih. exact (ih y).
  - eapply model_views_list_transport; [exact X| |eassumption].
    intros x y ih. exact (ih y).
  - destruct X as [params _].
    eapply model_views_list_transport; [exact params| |eassumption].
    intros x y ih. exact (ih y).
  - eapply model_views_list_transport; [exact X0| |eassumption].
    intros b b' [_ ih]. move/andP => [size body]. apply/andP; split; eauto.
  - eapply model_views_list_transport; [exact X| |eassumption].
    intros d d' [ih_ty ih_body]. move/andP => [ty body]. apply/andP; split; eauto.
Qed.

Local Lemma check_component_model_view_transport before after d c :
  (forall s s', before s s' = true -> after s s' = true) ->
  check_component_model_view before d c = true ->
  check_component_model_view after d c = true.
Proof.
  intros bounds. unfold check_component_model_view.
  destruct (eliminator_body_model_view d.(dbody)),
    (eliminator_body_model_view c.(dbody)).
  move/andP => [/andP [types lets] branches].
  have compare := compare_model_views_transport before after bounds.
  have lists xs ys : forallb2 (compare_model_views before) xs ys = true ->
      forallb2 (compare_model_views after) xs ys = true.
  { intros checked. apply All2_forallb2. apply forallb2_All2 in checked.
    eapply All2_impl; [exact checked|exact compare]. }
  now rw (compare _ _ types) (lists _ _ lets) (lists _ _ branches).
Qed.

(** Erasure preserves the data used by the guard to recover a generated block. *)
Local Lemma map_All2_eq {A C} (P : A -> Type) (R : A -> A -> Type) (f : A -> C) l l' :
  All P l -> All2 R l l' -> (forall x y, P x -> R x y -> f x = f y) -> map f l = map f l'.
Proof.
  intros a r h; induction r in a |- *; depelim a; cbn; f_equal; eauto.
Qed.

Local Lemma cmp_universe_instance_eq u u' :
  cmp_universe_instance eq u u' -> u = u'.
Proof. apply Forall2_eq. Qed.

Local Lemma anonymize_eq (na na' : aname) :
  eq_binder_annot na na' -> anonymize na = anonymize na'.
Proof. rw /eq_binder_annot /anonymize /map_binder_annot => e. now rw e. Qed.

Local Lemma nl_erased_context Γ Δ :
  eq_context_upto_names Γ Δ ->
  map (map_decl_anon nl) (erased_context Γ) = map (map_decl_anon nl) (erased_context Δ).
Proof.
  induction 1 as [|d d' Γ Δ e _ IH]; cbn; [done|].
  f_equal; [|done].
  destruct e as [na na' s T e|na na' s b T e];
    rw /map_decl_anon /=; now rw (anonymize_eq _ _ e).
Qed.

Lemma nl_skeleton_upto_names_gen t : forall pb napp t',
  eq_term_upto_univ_napp empty_global_env (fun _ => eq) (fun _ => eq) pb napp t t' ->
  nl (annotation_skeleton t) = nl (annotation_skeleton t').
Proof.
  induction t using term_forall_list_ind; intros pb napp t' e; depelim e; cbn in *; subst;
    try reflexivity.
  - (* Evar *)
    f_equal. rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto.
  - (* Const *)
    f_equal. now apply cmp_universe_instance_eq.
  - (* Ind *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
  - (* Construct *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
  - (* Case *)
    destruct X as [Xpars [Xidx [Xctx Xret]]].
    destruct e as [hpars [hidx [hsort [hinst [hctx hret]]]]].
    rw /nl_predicate /=. f_equal.
    + f_equal.
      * rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
      * rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
      * now apply cmp_universe_instance_eq.
      * now apply nl_erased_context.
      * eauto.
    + eauto.
    + rw !map_map. eapply map_All2_eq; tea.
      intros x y [hcx hbx] [hcxy hbxy]. rw /nl_branch /=.
      f_equal; eauto using nl_erased_context.
  - (* Proj *)
    f_equal; eauto.
  - (* Fix *)
    f_equal. rw !map_map. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & hr & hn & hs).
    rw /map_def_anon /map_def_su /=. f_equal; eauto using anonymize_eq.
  - (* CoFix *)
    f_equal. rw !map_map. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & hr & hn & hs).
    rw /map_def_anon /map_def_su /=. f_equal; eauto using anonymize_eq.
  - (* Prim *)
    depelim o; cbn in *; try reflexivity.
    destruct X as [Xty [Xdef Xval]].
    rw /mapu_array_model /=. do 2 f_equal. rw /id !map_map.
    destruct a as [u ty def val], a' as [u' ty' def' val']; cbn in *; subst.
    rw (Xty _ _ _ e1) (Xdef _ _ _ e0)
      (map_All2_eq _ _ (fun x => nl (annotation_skeleton x)) val val' Xval a0) //.
    cbn. eauto.
Qed.

Lemma nl_skeleton_upto_names t t' :
  upto_names t t' -> nl (annotation_skeleton t) = nl (annotation_skeleton t').
Proof. apply nl_skeleton_upto_names_gen. Qed.

Lemma nl_subst_instance u t : nl (subst_instance u t) = subst_instance u (nl t).
Proof.
  unfold subst_instance; cbn.
  induction t using term_forall_list_ind; cbn; try congruence.
  all: try solve [f_equal; solve_all].
  - f_equal; auto.
    + destruct X as (Xpar & Xind & Xret).
      rw /nl_predicate /map_predicate /=; f_equal; solve_all.
    + rw !map_map. solve_all. rw /nl_branch /map_branch /=. f_equal. solve_all.
  - f_equal. rw !map_map. solve_all.
    rw /map_def_anon /map_def_su /=. f_equal; solve_all.
  - f_equal. rw !map_map. solve_all.
    rw /map_def_anon /map_def_su /=. f_equal; solve_all.
Qed.

Lemma parameter_reference_skeleton refs t :
  PCUICUniformParameters.parameter_reference refs (annotation_skeleton t) = PCUICUniformParameters.parameter_reference refs t.
Proof. destruct t; reflexivity. Qed.
Lemma uniform_prefix_skeleton refs next remaining args :
  PCUICUniformParameters.uniform_prefix refs next remaining (map annotation_skeleton args) =
  PCUICUniformParameters.uniform_prefix refs next remaining args.
Proof.
  induction args as [|a args IH] in next, remaining |- *; destruct remaining; cbn; auto.
  rw parameter_reference_skeleton. destruct (PCUICUniformParameters.parameter_reference refs a); [|reflexivity].
  destruct (Nat.eqb n next); cbn; [now rw IH|reflexivity].
Qed.
Lemma uniform_field_skeleton kn ninds npars refs ty :
 PCUICUniformParameters.uniform_field kn ninds npars refs (annotation_skeleton ty) =
 PCUICUniformParameters.uniform_field kn ninds npars refs ty.
Proof.
 induction ty in refs |- *; cbn [PCUICUniformParameters.uniform_field annotation_skeleton]; try reflexivity; auto.
 destruct (_ && _); [apply uniform_prefix_skeleton|reflexivity].
Qed.
Lemma parameter_references_skeleton params next refs :
 PCUICUniformParameters.parameter_references (recursive_skeleton_context params) next refs =
 PCUICUniformParameters.parameter_references params next refs.
Proof.
 induction params as [|[na [b|] A s] params IH] in next, refs |- *;
 unfold recursive_skeleton_context, map_context_su in *; cbn; auto.
Qed.
Lemma uniform_fields_skeleton kn ninds npars refs fields :
 PCUICUniformParameters.uniform_fields kn ninds npars refs (recursive_skeleton_context fields) =
 PCUICUniformParameters.uniform_fields kn ninds npars refs fields.
Proof.
 induction fields as [|[na [b|] A s] fields IH] in refs |- *;
 unfold recursive_skeleton_context, map_context_su in *; cbn; auto.
 rw uniform_field_skeleton IH. reflexivity.
Qed.
Lemma count_uniform_parameters_skeleton kn mib :
 PCUICUniformParameters.count_uniform_parameters kn (guard_block_skeleton mib) = PCUICUniformParameters.count_uniform_parameters kn mib.
Proof.
 unfold PCUICUniformParameters.count_uniform_parameters. cbn [guard_block_skeleton].
 assert (params : PCUICUniformParameters.parameter_references
     (List.rev (recursive_skeleton_context (ind_params mib))) 0 [] =
     PCUICUniformParameters.parameter_references (List.rev (ind_params mib)) 0 []).
 { unfold recursive_skeleton_context, map_context_su.
   rw -map_rev. apply parameter_references_skeleton. }
 rw params length_map.
 set (refs := PCUICUniformParameters.parameter_references (List.rev (ind_params mib)) 0 []).
 assert (ctors : forall ctors initial,
  fold_left (fun count ctor => Nat.min count
    (PCUICUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) (map guard_constructor_skeleton ctors) initial =
  fold_left (fun count ctor => Nat.min count
    (PCUICUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) ctors initial).
 { intros ctors. induction ctors as [|ctor ctors IC]; intros initial; cbn; [reflexivity|].
   rw IC. f_equal. f_equal.
   unfold recursive_skeleton_context, map_context_su. rw -map_rev.
   apply uniform_fields_skeleton. }
 assert (bodies : forall bodies initial,
  fold_left (fun count ind => fold_left (fun count ctor => Nat.min count
    (PCUICUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) (ind_ctors ind) count)
    (map guard_inductive_skeleton bodies) initial =
  fold_left (fun count ind => fold_left (fun count ctor => Nat.min count
    (PCUICUniformParameters.uniform_fields kn #|ind_bodies mib| (ind_npars mib) refs
      (List.rev (cstr_args ctor)))) (ind_ctors ind) count) bodies initial).
 { intros bodies. induction bodies as [|body bodies IB]; intros initial; cbn; [reflexivity|].
   rw ctors. apply IB. }
 apply bodies.
Qed.


(** A passing block is the canonical generated block up to the exact
    annotation and binder-name erasure used by the comparison. *)
Lemma check_fix_generated_layout_with_model (Σ : global_env_ext) Γ defs :
  check_fix Σ Γ defs ->
  ∑ kn mib u, ∑ s : sort, ∑ generated raw,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    gen_elim_block (guard_block_skeleton mib) kn u s = Some generated ×
    nl (annotation_skeleton (tFix defs 0)) =
    nl (annotation_skeleton (tFix generated 0)) ×
    forallb (check_result_sorts s) defs ×
    gen_elim_block mib kn u s = Some raw ×
    forallb2 (check_component_model_view (equal_model_bound Σ)) defs raw.
Proof.
  unfold check_fix, check_eliminator_shape, check_block_result_sorts,
    check_model_layout, expected_model_eliminator.
  destruct defs as [|source defs]; [discriminate|].
  cbn [map].
  move/andP => [/andP [shape_ok sort_ok] model_ok].
  move: shape_ok.
  move/andP => [_ layout].
  unfold check_eliminator_layout, expected_eliminator_layout in layout.
  set def := skeleton_def source in layout, sort_ok, model_ok |- *.
  destruct (structural_domain def.(rarg) def.(dtype)) as [domain|]; [|discriminate].
  destruct domain; try discriminate.
  match type of layout with
  | context [lookup_env Σ.1 ?kn] =>
    destruct (lookup_env Σ.1 kn) as [[cb|mib]|] eqn:found; try discriminate
  end.
  match type of layout with
  | context [nth_error ?bodies 0] =>
    destruct (nth_error bodies 0) as [idecl|] eqn:component; [|discriminate]
  end.
  cbn -[count_uniform_parameters guard_block_skeleton split_parameter_prefix
    eliminator_sort gen_elim_block] in layout.
  destruct idecl.(ind_kelim); [|discriminate].
  repeat match type of layout with
  | context [let '(_, _) := ?pair in _] => destruct pair
  end.
  match type of layout with
  | context [eliminator_sort ?n def] =>
    destruct (eliminator_sort n def) as [s|] eqn:sort; [|discriminate]
  end.
  match type of layout with
  | context [gen_elim_block ?block ?kn ?u s] =>
    destruct (gen_elim_block block kn u s) as [generated|] eqn:canonical;
      [|discriminate]
  end.
  cbn beta iota zeta in model_ok.
  match type of model_ok with
  | context [gen_elim_block mib ?kn ?u s] =>
    destruct (gen_elim_block mib kn u s) as [raw|] eqn:annotated;
      [exists kn, mib, u, s, generated, raw|discriminate]
  end.
  split; [exact found|]. split; [exact canonical|]. split.
  - change (nl (tFix (def :: map skeleton_def defs) 0) =
      nl (annotation_skeleton (tFix generated 0))).
    apply eqb_eq. exact layout.
  - exact (sort_ok, (annotated, model_ok)).
Qed.

Lemma check_fix_generated_layout_with_sorts (Σ : global_env_ext) Γ defs :
  check_fix Σ Γ defs ->
  ∑ kn mib u, ∑ s : sort, ∑ generated,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    gen_elim_block (guard_block_skeleton mib) kn u s = Some generated ×
    nl (annotation_skeleton (tFix defs 0)) =
    nl (annotation_skeleton (tFix generated 0)) ×
    forallb (check_result_sorts s) defs.
Proof.
  intros accepted.
  destruct (check_fix_generated_layout_with_model Σ Γ defs accepted)
    as (kn & mib & u & s & generated & raw & declared & produced & shape & sorts & _).
  now exists kn, mib, u, s, generated.
Qed.

Lemma check_fix_generated_layout (Σ : global_env_ext) Γ defs :
  check_fix Σ Γ defs ->
  ∑ kn mib u, ∑ s : sort, ∑ generated,
    lookup_env Σ.1 kn = Some (InductiveDecl mib) ×
    gen_elim_block (guard_block_skeleton mib) kn u s = Some generated ×
    nl (annotation_skeleton (tFix defs 0)) =
    nl (annotation_skeleton (tFix generated 0)).
Proof.
  intros accepted.
  destruct (check_fix_generated_layout_with_sorts Σ Γ defs accepted)
    as (kn & mib & u & s & generated & declared & produced & shape & _).
  now exists kn, mib, u, s, generated.
Qed.

Lemma check_eliminator_shape_environment_reannotation Σ Σ' defs :
  guard_annotation_lookup_agreement Σ Σ' ->
  check_eliminator_shape Σ defs -> check_eliminator_shape Σ' defs.
Proof.
  intros agreement.
  unfold check_eliminator_shape.
  destruct (map skeleton_def defs) as [|fi rest]; [done|].
  destruct (closedn 0 (tFix (fi :: rest) 0)); [|done].
  unfold check_eliminator_layout, expected_eliminator_layout.
  destruct (structural_domain fi.(rarg) fi.(dtype)) as [domain|]; [|done].
  destruct domain; try done.
  match goal with
  | |- context [lookup_env Σ ?kn] =>
      destruct (lookup_env Σ kn) as [decl|] eqn:found; [|done]
  end.
  destruct decl as [cb|mib]; [done|].
  destruct (agreement _ _ found) as [decl [lookup same]].
  destruct decl as [cb|mib']; [discriminate|].
  have same_block : guard_block_skeleton mib = guard_block_skeleton mib'.
  { exact (f_equal (fun d => match d with InductiveDecl body => body | _ => mib end) same). }
  now rw lookup -same_block.
Qed.

Lemma check_block_result_sorts_environment_reannotation Σ Σ' defs :
  guard_annotation_lookup_agreement Σ Σ' ->
  check_block_result_sorts Σ defs -> check_block_result_sorts Σ' defs.
Proof.
  intros agreement.
  unfold check_block_result_sorts.
  destruct defs as [|fi remaining]; [done|].
  destruct (structural_domain _ _) as [domain|]; [|done].
  destruct domain; try done.
  match goal with
  | |- context [lookup_env Σ ?kn] =>
      destruct (lookup_env Σ kn) as [decl|] eqn:found; [|done]
  end.
  destruct decl as [cb|mib]; [done|].
  destruct (agreement _ _ found) as [decl [lookup same]].
  destruct decl as [cb|mib']; [discriminate|].
  have same_block : guard_block_skeleton mib = guard_block_skeleton mib'.
  { exact (f_equal (fun d => match d with InductiveDecl body => body | _ => mib end) same). }
  now rw lookup -same_block.
Qed.

Lemma check_fix_extends (Σ Σ' : global_env_ext) Γ defs :
  lookup_agree Σ.1 Σ'.1 ->
  UnivConstraintSet.Subset (global_ext_constraints Σ) (global_ext_constraints Σ') ->
  check_fix Σ Γ defs -> check_fix Σ' Γ defs.
Proof.
  intros [_ lookup _ _] constraints.
  have agreement : guard_annotation_lookup_agreement Σ.1 Σ'.1.
  { intros kn decl found. exists decl. split; [now apply lookup|reflexivity]. }
  move/andP => [/andP [shape sorts] model]. apply/andP. split.
  - apply/andP. split.
    + exact (check_eliminator_shape_environment_reannotation _ _ _ agreement shape).
    + exact (check_block_result_sorts_environment_reannotation _ _ _ agreement sorts).
  - move: model. unfold check_model_layout, expected_model_eliminator.
    destruct defs as [|def defs]; [done|].
    destruct (structural_domain _ _) as [domain|]; [|done].
    destruct domain; try done.
    match goal with
    | |- context [lookup_env Σ.1 ?kn] =>
      destruct (lookup_env Σ.1 kn) as [decl|] eqn:found; [|done]
    end.
    rw (lookup _ _ found).
    repeat match goal with
    | |- context [match ?r with Some _ => _ | None => _ end] =>
      destruct r
    end; try done.
    intros checked. apply All2_forallb2. apply forallb2_All2 in checked.
    eapply All2_impl; [exact checked|].
    intros d c. apply check_component_model_view_transport.
    intros s s' equality. apply equal_model_bound_spec.
    eapply eq_sort_subset; [exact constraints|].
    now apply equal_model_bound_spec in equality.
Qed.

Lemma check_fix_context Σ Γ Γ' defs :
  check_fix Σ Γ defs = check_fix Σ Γ' defs.
Proof. reflexivity. Qed.

#[export] Instance elim_guard_obligations_correct {cf : checker_flags} :
  @GuardObligationsCorrect cf elim_guard_checker.
Proof. constructor; intros; reflexivity. Qed.

(** Unfinished arities cannot supply an eliminator layout. *)
Lemma check_fix_remove_arities (Σ : global_env_ext) kn md Γ defs :
  check_fix (arities_env Σ kn md) Γ defs -> check_fix Σ Γ defs.
Proof.
  unfold check_fix, check_eliminator_shape, check_block_result_sorts.
  destruct defs as [|def defs]; [done|].
  cbn [map].
  destruct (closedn 0 (tFix (skeleton_def def :: map skeleton_def defs) 0)); [|done].
  unfold check_eliminator_layout, expected_eliminator_layout,
    check_model_layout, expected_model_eliminator.
  destruct (structural_domain (skeleton_def def).(rarg) (skeleton_def def).(dtype))
    as [domain|]; [|done].
  destruct domain; try done.
  unfold arities_env, lookup_env, add_global_decl; cbn.
  match goal with
  | |- context [eq_kername ?block kn] => destruct (eq_kername block kn); [|done]
  end.
  cbn [arities_decl guard_block_skeleton ind_bodies].
  destruct md.(ind_bodies); done.
Qed.

Lemma check_fix_complete (Σ : global_env_ext) kn md Γ defs :
  declared_minductive Σ kn md ->
  check_fix (arities_env Σ kn md) Γ defs -> check_fix Σ Γ defs.
Proof. intros _. apply check_fix_remove_arities. Qed.

(** All retained local references are bound by the eliminator's own telescope. *)
Lemma check_eliminator_shape_inst Σ defs σ :
  check_eliminator_shape Σ defs ->
  check_eliminator_shape Σ (inst_mfix defs σ).
Proof.
  unfold check_eliminator_shape.
  move/andP => [closed accepted].
  have unchanged := inst_closed0 (fun i => annotation_skeleton (σ i)) _ closed.
  change (tFix (inst_mfix (map skeleton_def defs)
    (fun i => annotation_skeleton (σ i))) 0 = tFix (map skeleton_def defs) 0) in unchanged.
  injection unchanged as unchanged.
  now rw skeleton_inst_mfix unchanged closed.
Qed.

Lemma structural_domain_nl rarg t :
  structural_domain rarg (nl t) = option_map nl (structural_domain rarg t).
Proof.
  induction t in rarg |- *; cbn; try reflexivity.
  - destruct rarg; cbn; auto.
  - apply IHt3.
Qed.

Lemma decompose_prod_decls_nl ty s :
  decompose_prod_decls (nl ty) s =
    let '(ctx, head, r) := decompose_prod_decls ty s in (nlctx ctx, nl head, r).
Proof.
  induction ty in s |- *; cbn; try reflexivity.
  - rw IHty2.
    match goal with
    | |- context [decompose_prod_decls ty2 ?sort] =>
      destruct (decompose_prod_decls ty2 sort) as [[ctx head] r]
    end.
    unfold nlctx. now rw map_app.
  - rw IHty3. destruct (decompose_prod_decls ty3 s) as [[ctx head] r].
    unfold nlctx. now rw map_app.
Qed.

Lemma eliminator_sort_nl n def :
  eliminator_sort n (map_def_anon nl nl def) = eliminator_sort n def.
Proof.
  unfold eliminator_sort. cbn. rw decompose_prod_decls_nl.
  destruct (decompose_prod_decls (dtype def) (dsort def)) as [[ctx head] r].
  unfold nlctx. rw -map_rev nth_error_map.
  destruct (nth_error (List.rev ctx) n) as [motive|]; [|reflexivity].
  cbn. rw decompose_prod_decls_nl.
  destruct (decompose_prod_decls (decl_type motive) (decl_sort motive))
    as [[motive_ctx result] result_sort].
  destruct result; reflexivity.
Qed.

Lemma expected_eliminator_layout_nl Σ defs :
  expected_eliminator_layout Σ (nl_mfix defs) = expected_eliminator_layout Σ defs.
Proof.
  unfold nl_mfix, expected_eliminator_layout.
  destruct defs as [|def rest]; [reflexivity|].
  cbn [map map_def_anon rarg dtype].
  rw structural_domain_nl.
  destruct (structural_domain (rarg def) (dtype def)) as [domain|]; [|reflexivity].
  destruct domain; cbn [option_map nl]; try reflexivity.
  match goal with
  | |- context [lookup_env Σ ?kn] => destruct (lookup_env Σ kn) as [[cb|mib]|];
      try reflexivity
  end.
  destruct (nth_error (ind_bodies (guard_block_skeleton mib)) 0) as [idecl|];
    [|reflexivity].
  destruct (ind_kelim idecl); [|reflexivity].
  now rw eliminator_sort_nl.
Qed.

Local Lemma test_context_k_nl (f : nat -> term -> bool) n Γ :
  onctx (fun t => forall k, f k (nl t) = f k t) Γ ->
  test_context_k f n (map (map_decl_anon nl) Γ) = test_context_k f n Γ.
Proof.
  induction 1 as [|d Γ [hb ht] _ IH]; cbn; [reflexivity|].
  rw length_map IH /test_decl /map_decl_anon /=. f_equal. f_equal; [|apply ht].
  destruct (decl_body d); cbn in *; [apply hb|reflexivity].
Qed.

Local Lemma forallb_map_All {A B} (f : B -> bool) (g : A -> B) (h : A -> bool) l :
  All (fun x => f (g x) = h x) l -> forallb f (map g l) = forallb h l.
Proof. induction 1; cbn; congruence. Qed.

Local Lemma closedn_nl k t : closedn k (nl t) = closedn k t.
Proof.
  induction t in k |- * using term_forall_list_ind; cbn; try congruence.
  all: try solve [rw ?forallb_map; solve_all; f_equal; solve_all].
  - destruct X as (Xpar & Xind & Xctx & Xret).
    rw /test_predicate_k /nl_predicate /= !length_map.
    rw (test_context_k_nl _ _ _ Xctx) Xret IHt.
    rw (forallb_map_All _ _ (closedn k) (pparams p)); [solve_all|].
    rw (forallb_map_All _ _ (closedn k) (pindices p)); [solve_all|].
    f_equal. apply forallb_map_All. solve_all.
    rw /test_branch_k /nl_branch /= length_map (test_context_k_nl _ _ _ a) b //.
    rw length_map //.
  - rw length_map. apply forallb_map_All. solve_all.
    rw /test_def /map_def_anon /=. f_equal; auto.
  - rw length_map. apply forallb_map_All. solve_all.
    rw /test_def /map_def_anon /=. f_equal; auto.
Qed.

Lemma check_eliminator_shape_upto_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_eliminator_shape Σ defs = check_eliminator_shape Σ defs'.
Proof.
  intros same.
  have named := nl_skeleton_upto_names _ _ same.
  have closed := f_equal (closedn 0) named.
  rw !closedn_nl in closed.
  injection named as named.
  change (nl_mfix (map skeleton_def defs) = nl_mfix (map skeleton_def defs')) in named.
  change (closedn 0 (tFix (map skeleton_def defs) 0) =
    closedn 0 (tFix (map skeleton_def defs') 0)) in closed.
  unfold check_eliminator_shape, check_eliminator_layout.
  rw closed -(expected_eliminator_layout_nl Σ (map skeleton_def defs))
    -(expected_eliminator_layout_nl Σ (map skeleton_def defs')) named.
  destruct (expected_eliminator_layout Σ (nl_mfix (map skeleton_def defs'))) as [generated|]; [|reflexivity].
  change (closedn 0 (tFix (map skeleton_def defs') 0) &&
      eqb_term (tFix (nl_mfix (map skeleton_def defs)) 0)
        (nl (annotation_skeleton (tFix generated 0))) =
    closedn 0 (tFix (map skeleton_def defs') 0) &&
      eqb_term (tFix (nl_mfix (map skeleton_def defs')) 0)
        (nl (annotation_skeleton (tFix generated 0)))).
  now rw named.
Qed.

Lemma eliminator_result_sort_inst ty σ s result :
  eliminator_result_sort ty s = Some result ->
  eliminator_result_sort (inst σ ty) s = Some result.
Proof.
  induction ty in σ, s |- *; cbn; try discriminate; auto.
Qed.

Lemma match_result_sort_inst body σ result :
  match_result_sort body = Some result ->
  match_result_sort (inst σ body) = Some result.
Proof.
  induction body in σ |- *; cbn; try discriminate; auto.
Qed.

Lemma check_result_sorts_inst s def σ σ' :
  check_result_sorts s def ->
  check_result_sorts s (map_def (inst σ) (inst σ') def).
Proof.
  unfold check_result_sorts. cbn [map_def map_def_su dtype dsort dbody].
  destruct (eliminator_result_sort _ _) as [result|] eqn:declared; [|done].
  destruct (match_result_sort _) as [result'|] eqn:body; [|done].
  now rw (eliminator_result_sort_inst _ σ _ _ declared)
    (match_result_sort_inst _ σ' _ body).
Qed.

Lemma check_block_result_sorts_map Σ defs defs' :
  (forall s, forallb (check_result_sorts s) defs ->
    forallb (check_result_sorts s) defs') ->
  map skeleton_def defs' = map skeleton_def defs ->
  check_block_result_sorts Σ defs ->
  check_block_result_sorts Σ defs'.
Proof.
  intros tests same. unfold check_block_result_sorts.
  destruct defs as [|def defs]; [done|].
  destruct defs' as [|def' defs']; [discriminate|].
  have first := f_equal (hd def) same.
  change (skeleton_def def' = skeleton_def def) in first.
  rw first.
  destruct (structural_domain _ _) as [domain|]; [|done].
  destruct domain; try done.
  match goal with
  | |- context [lookup_env Σ ?kn] =>
    destruct (lookup_env Σ kn) as [[cb|mib]|]; try done
  end.
  destruct (eliminator_sort _ _) as [s|]; [apply tests|done].
Qed.

Lemma check_eliminator_shape_and_sorts_inst Σ defs σ :
  check_eliminator_shape Σ defs && check_block_result_sorts Σ defs ->
  check_eliminator_shape Σ (inst_mfix defs σ) &&
    check_block_result_sorts Σ (inst_mfix defs σ).
Proof.
  move/andP => [shape sorts]. apply/andP. split.
  - exact (check_eliminator_shape_inst Σ defs σ shape).
  - move: shape. unfold check_eliminator_shape. move/andP => [closed _].
    have unchanged := inst_closed0 (fun i => annotation_skeleton (σ i)) _ closed.
    change (tFix (inst_mfix (map skeleton_def defs)
      (fun i => annotation_skeleton (σ i))) 0 = tFix (map skeleton_def defs) 0) in unchanged.
    injection unchanged as unchanged.
    have same : map skeleton_def (inst_mfix defs σ) = map skeleton_def defs.
    { now rw skeleton_inst_mfix unchanged. }
    eapply check_block_result_sorts_map; [|exact same|exact sorts].
    intros s. unfold inst_mfix. rw forallb_map.
    intros hall. apply forallb_forall. intros def member.
    apply check_result_sorts_inst.
    exact (proj1 (forallb_forall _ _) hall def member).
Qed.

Local Lemma result_sort_upto_names ty pb napp ty' s :
  eq_term_upto_univ_napp empty_global_env (fun _ => eq) (fun _ => eq) pb napp ty ty' ->
  eliminator_result_sort ty s = eliminator_result_sort ty' s.
Proof.
  induction ty in pb, napp, ty', s |- *; intros eqty; depelim eqty;
    cbn in *; subst; eauto.
Qed.

Local Lemma match_sort_upto_names body pb napp body' :
  eq_term_upto_univ_napp empty_global_env (fun _ => eq) (fun _ => eq) pb napp body body' ->
  match_result_sort body = match_result_sort body'.
Proof.
  induction body in pb, napp, body' |- *; intros eqbody; depelim eqbody;
    cbn in *; subst; eauto.
  match goal with
  | H : eq_predicate _ _ _ _ _ |- _ =>
    destruct H as [_ [_ [same _]]]; now rw same
  end.
Qed.

Local Lemma check_block_result_sorts_upto_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_block_result_sorts Σ defs = check_block_result_sorts Σ defs'.
Proof.
  intros named.
  have metadata := nl_skeleton_upto_names _ _ named.
  injection metadata as metadata.
  change (nl_mfix (map skeleton_def defs) = nl_mfix (map skeleton_def defs')) in metadata.
  have tests : forall s, forallb (check_result_sorts s) defs =
    forallb (check_result_sorts s) defs'.
  { depelim named. intros s.
    match goal with
    | [ H : eq_mfixpoint _ _ _ _ |- _ ] =>
      unfold eq_mfixpoint in H;
      clear metadata;
      induction H as [|d d' ds ds' agreement _ IH]
    end; [reflexivity|].
    destruct agreement as [type [body [_ [_ declared_sort]]]].
    cbn [forallb]. unfold check_result_sorts at 1 2.
    now rw (match_sort_upto_names _ _ _ _ body) declared_sort
      (result_sort_upto_names _ _ _ _ _ type) IH. }
  unfold check_block_result_sorts.
  destruct defs as [|def defs], defs' as [|def' defs']; try discriminate; [reflexivity|].
  have first := f_equal (hd def) metadata.
  change (map_def_anon nl nl (skeleton_def def) =
    map_def_anon nl nl (skeleton_def def')) in first.
  set erased := skeleton_def def in first |- *.
  set erased' := skeleton_def def' in first |- *.
  have head : option_map nl (structural_domain erased.(rarg) erased.(dtype)) =
    option_map nl (structural_domain erased'.(rarg) erased'.(dtype)).
  { rw -!structural_domain_nl.
    have same_rarg := f_equal rarg first.
    have same_dtype := f_equal dtype first.
    change (erased.(rarg) = erased'.(rarg)) in same_rarg.
    change (nl erased.(dtype) = nl erased'.(dtype)) in same_dtype.
    now rw same_rarg same_dtype. }
  destruct (structural_domain erased.(rarg) erased.(dtype)) as [domain|] eqn:structural;
    destruct (structural_domain erased'.(rarg) erased'.(dtype)) as [domain'|] eqn:different;
    try discriminate; [|reflexivity].
  destruct domain, domain'; cbn in head; try discriminate; try reflexivity.
  injection head as same_ind _ _.
  subst.
  match goal with
  | |- context [lookup_env Σ ?kn] =>
    destruct (lookup_env Σ kn) as [[cb|mib]|]; try reflexivity
  end.
  rw -(eliminator_sort_nl _ erased) -(eliminator_sort_nl _ erased') first.
  destruct (eliminator_sort _ _); [apply tests|reflexivity].
Qed.

Lemma check_eliminator_shape_and_sorts_upto_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  (check_eliminator_shape Σ defs && check_block_result_sorts Σ defs) =
  (check_eliminator_shape Σ defs' && check_block_result_sorts Σ defs').
Proof.
  intros named.
  rw (check_eliminator_shape_upto_names _ _ _ _ named).
  f_equal. apply (check_block_result_sorts_upto_names _ _ _ _ named).
Qed.

Lemma model_sort_view_rename f t :
  model_sort_view (rename f t) = rename f (model_sort_view t).
Proof.
  induction t in f |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift,
      map_branch_shift, map_branches, map_branch in *;
    cbn in *; autorewrite with map;
    try solve [f_equal; solve_all]; try reflexivity.
  - destruct X as [params [indices [ctx result]]].
    f_equal; solve_all; rw ?length_map; eauto.
    f_equal; solve_all.
Qed.

Lemma model_sort_view_lift n k t :
  model_sort_view (lift n k t) = lift n k (model_sort_view t).
Proof. now rw !lift_rename model_sort_view_rename. Qed.

Local Lemma model_sort_view_upto_names t : forall pb napp t',
  eq_term_upto_univ_napp empty_global_env (fun _ => eq) (fun _ => eq) pb napp t t' ->
  model_sort_view t = model_sort_view t'.
Proof.
  induction t using term_forall_list_ind; intros pb napp t' named;
    depelim named; cbn in *; subst; try reflexivity.
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal; eauto.
  - f_equal. now apply cmp_universe_instance_eq.
  - f_equal; [now apply cmp_universe_instance_eq|].
    eapply map_All2_eq; tea. eauto.
  - f_equal; [now apply cmp_universe_instance_eq|].
    eapply map_All2_eq; tea. eauto.
  - destruct X as [Xpars [Xidx [Xctx Xret]]].
    destruct e as [hpars [hidx [hsort [hinst [hctx hret]]]]].
    unfold map_branches. cbn. rw hsort (cmp_universe_instance_eq _ _ hinst). f_equal.
    + f_equal. eapply map_All2_eq; tea. eauto.
    + eauto.
    + eapply map_All2_eq; tea. intros b b' [hcx hbx] [hcxy hbxy].
      unfold map_branch. cbn. f_equal; [|eauto].
      have constant (Γ Δ : context) (d : context_decl) :
        #|Γ| = #|Δ| -> map (fun _ => d) Γ = map (fun _ => d) Δ.
      { induction Γ as [|entry Γ ih] in Δ |- *; destruct Δ as [|entry' Δ];
          cbn; try discriminate; [reflexivity|].
        injection 1 as len. now rw (ih Δ len). }
      exact (constant _ _ _ (All2_length hcxy)).
  - f_equal; eauto.
  - f_equal. eapply map_All2_eq; tea.
    intros d d' [ih_ty ih_body] [ty [body _]]. cbn.
    f_equal; eauto.
Qed.

Local Lemma eliminator_type_model_view_upto_names t : forall pb napp t',
  eq_term_upto_univ_napp empty_global_env (fun _ => eq) (fun _ => eq) pb napp t t' ->
  eliminator_type_model_view t = eliminator_type_model_view t'.
Proof.
  induction t; intros pb napp t' named;
    pose proof (model_sort_view_upto_names _ _ _ _ named) as view;
    depelim named; cbn in *; subst; try solve [exact view];
    f_equal; eauto using model_sort_view_upto_names.
Qed.

Local Lemma eliminator_body_model_view_upto_names t : forall pb napp t',
  eq_term_upto_univ_napp empty_global_env (fun _ => eq) (fun _ => eq) pb napp t t' ->
  eliminator_body_model_view t = eliminator_body_model_view t'.
Proof.
  induction t using term_forall_list_ind; intros pb napp t' named;
    depelim named; cbn in *; subst; try reflexivity; try solve [eauto].
  - match goal with
    | H : eq_term_upto_univ_napp _ _ _ _ _ _ _ |- _ =>
      progress rw (model_sort_view_upto_names _ _ _ _ H)
    end.
    match goal with
    | ih : forall _ _ _, _ -> eliminator_body_model_view _ = _ |- _ =>
      progress rw (ih _ _ _ ltac:(eassumption))
    end.
    reflexivity.
  - f_equal. eapply map_All2_eq; tea.
    intros b b' _ [ctx body]. now apply (model_sort_view_upto_names _ _ _ _ body).
Qed.

Local Lemma expected_model_eliminator_upto_names Σ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  expected_model_eliminator Σ defs = expected_model_eliminator Σ defs'.
Proof.
  intros named.
  have metadata := nl_skeleton_upto_names _ _ named.
  injection metadata as metadata.
  change (nl_mfix (map skeleton_def defs) = nl_mfix (map skeleton_def defs')) in metadata.
  unfold expected_model_eliminator.
  destruct defs as [|def defs], defs' as [|def' defs']; try discriminate; [reflexivity|].
  have first := f_equal (hd def) metadata.
  change (map_def_anon nl nl (skeleton_def def) =
    map_def_anon nl nl (skeleton_def def')) in first.
  set erased := skeleton_def def in first |- *.
  set erased' := skeleton_def def' in first |- *.
  have head : option_map nl (structural_domain erased.(rarg) erased.(dtype)) =
    option_map nl (structural_domain erased'.(rarg) erased'.(dtype)).
  { rw -!structural_domain_nl.
    have same_rarg := f_equal rarg first.
    have same_dtype := f_equal dtype first.
    change (erased.(rarg) = erased'.(rarg)) in same_rarg.
    change (nl erased.(dtype) = nl erased'.(dtype)) in same_dtype.
    now rw same_rarg same_dtype. }
  destruct (structural_domain erased.(rarg) erased.(dtype)) as [domain|];
    destruct (structural_domain erased'.(rarg) erased'.(dtype)) as [domain'|];
    try discriminate; [|reflexivity].
  destruct domain, domain'; cbn in head; try discriminate; try reflexivity.
  injection head as same_ind same_instance _.
  subst.
  match goal with
  | |- context [lookup_env Σ ?kn] =>
    destruct (lookup_env Σ kn) as [[cb|mib]|]; try reflexivity
  end.
  now rw -(eliminator_sort_nl _ erased) -(eliminator_sort_nl _ erased') first.
Qed.

Lemma check_fix_upto_names Σ Γ defs defs' focus :
  upto_names (tFix defs focus) (tFix defs' focus) ->
  check_fix Σ Γ defs = check_fix Σ Γ defs'.
Proof.
  intros named. unfold check_fix.
  rw (check_eliminator_shape_and_sorts_upto_names _ _ _ _ named).
  unfold check_model_layout. rw (expected_model_eliminator_upto_names _ _ _ _ named).
  destruct (expected_model_eliminator Σ.1 defs') as [canonical|]; [|reflexivity].
  f_equal. depelim named.
  match goal with
  | H : eq_mfixpoint _ _ _ _ |- _ =>
    unfold eq_mfixpoint in H;
    induction H as [|d d' ds ds' agreement _ ih] in canonical |- *
  end; destruct canonical as [|c cs]; try reflexivity.
  destruct agreement as [type [body _]].
  cbn [forallb2]. rw ih.
  unfold check_component_model_view.
  now rw (eliminator_type_model_view_upto_names _ _ _ _ type)
    (eliminator_body_model_view_upto_names _ _ _ _ body).
Qed.

(** Every preservation law is vacuous for the rejecting CoFix checker. *)
Lemma elim_cofix_guard_correct {cf : checker_flags} :
  @GuardFixCofixCorrect cf elim_guard_checker CoFix (fun _ _ _ => False).
Proof. constructor; intros; assumption. Qed.

Lemma structural_domain_subst_instance v ty : forall rarg,
  structural_domain rarg (subst_instance v ty) =
  option_map (subst_instance v) (structural_domain rarg ty).
Proof.
  induction ty; intros rarg; cbn; try reflexivity.
  - destruct rarg; [reflexivity|auto].
  - auto.
Qed.

Local Lemma motive_at_subst_instance v (Γ : context) n :
  nth_error (List.rev (subst_instance v Γ)) n =
  option_map (subst_instance v) (nth_error (List.rev Γ) n).
Proof.
  change (subst_instance v Γ) with (map (subst_instance v) Γ).
  now rw -map_rev nth_error_map.
Qed.

Lemma eliminator_sort_subst_instance v n (def : BasicAst.def sort term) :
  eliminator_sort n (map_def_su (subst_instance v) (subst_instance v) (subst_instance v) def) =
  option_map (subst_instance v) (eliminator_sort n def).
Proof.
  unfold eliminator_sort.
  cbn [map_def_su dtype dsort].
  rw decompose_prod_decls_subst_instance.
  destruct (decompose_prod_decls def.(dtype) def.(dsort)) as [[ctx head] result_sort].
  cbn zeta. rw motive_at_subst_instance.
  destruct (nth_error (List.rev ctx) n) as [motive|]; [|reflexivity].
  cbn [option_map].
  change ((subst_instance v motive).(decl_type)) with (subst_instance v motive.(decl_type)).
  change ((subst_instance v motive).(decl_sort)) with (subst_instance v motive.(decl_sort)).
  rw decompose_prod_decls_subst_instance.
  destruct (decompose_prod_decls motive.(decl_type) motive.(decl_sort)) as [[params body] s].
  destruct body; reflexivity.
Qed.

(** The inferred universe instance and motive sort are substituted along with
    the block. The lookup stays in the same global declarations. *)
Lemma expected_eliminator_layout_subst_instance v Σ defs :
  expected_eliminator_layout Σ (subst_instance_mfix defs v) =
    option_map (fun block => subst_instance_mfix block v)
      (expected_eliminator_layout Σ defs).
Proof.
  unfold subst_instance_mfix, expected_eliminator_layout.
  destruct defs as [|def rest]; [reflexivity|].
  cbn [map map_def_su rarg dtype].
  rw structural_domain_subst_instance.
  destruct (structural_domain def.(rarg) def.(dtype)) as [domain|]; [|reflexivity].
  destruct domain; cbv beta iota delta [option_map Universes.subst_instance
    PCUICAst.PCUICTerm.subst_instance_constr PCUICAst.subst_instance_constr]; try reflexivity.
  match goal with
  | |- context [lookup_env Σ ?kn] =>
    destruct (lookup_env Σ kn) as [[cb|mib]|]; try reflexivity
  end.
  destruct (nth_error (ind_bodies (guard_block_skeleton mib)) 0) as [idecl|];
    [|reflexivity].
  destruct (ind_kelim idecl); [|reflexivity].
  rw eliminator_sort_subst_instance.
  destruct (eliminator_sort _ def); [|reflexivity].
  apply gen_elim_block_subst_instance.
Qed.

Lemma check_eliminator_shape_subst_instance v Σ defs :
  check_eliminator_shape Σ defs ->
  check_eliminator_shape Σ (subst_instance_mfix defs v).
Proof.
  unfold check_eliminator_shape, check_eliminator_layout.
  move/andP => [closed accepted]. apply/andP.
  rw skeleton_subst_instance_mfix.
  set block := map skeleton_def defs in closed, accepted |- *.
  split.
  - change (closedn 0 (subst_instance v (tFix block 0)) = true).
    now rw closedn_subst_instance.
  - rw expected_eliminator_layout_subst_instance.
    destruct (expected_eliminator_layout Σ block) as [generated|]; [|discriminate].
    change (is_true (eqb_term (nl (subst_instance v (tFix block 0)))
      (nl (annotation_skeleton (subst_instance v (tFix generated 0)))))).
    rw annotation_skeleton_subst_instance !(nl_subst_instance v).
    apply (introP (eqb_term_spec _ _)). apply f_equal.
    exact (eqb_term_spec _ _ accepted).
Qed.

Local Lemma result_sort_subst_instance v ty s :
  eliminator_result_sort (subst_instance v ty) (subst_instance_sort v s) =
  option_map (subst_instance_sort v) (eliminator_result_sort ty s).
Proof. induction ty in s |- *; cbn; auto. Qed.

Local Lemma match_sort_subst_instance v body :
  match_result_sort (subst_instance v body) =
  option_map (subst_instance_sort v) (match_result_sort body).
Proof. induction body; cbn; auto. Qed.

Local Lemma check_result_sorts_subst_instance v s def :
  check_result_sorts (subst_instance_sort v s)
    (map_def_su (subst_instance v) (subst_instance v) (subst_instance v) def) =
  check_result_sorts s def.
Proof.
  unfold check_result_sorts. cbn [map_def_su dtype dsort dbody].
  rw result_sort_subst_instance match_sort_subst_instance.
  destruct (eliminator_result_sort _ _) as [result|]; [|reflexivity].
  destruct (match_result_sort _) as [match_sort|]; [|reflexivity].
  destruct s, result, match_sort; reflexivity.
Qed.

Local Lemma check_block_result_sorts_subst_instance v Σ defs :
  check_block_result_sorts Σ (subst_instance_mfix defs v) =
  check_block_result_sorts Σ defs.
Proof.
  have tests s : forallb (check_result_sorts (subst_instance_sort v s))
    (subst_instance_mfix defs v) = forallb (check_result_sorts s) defs.
  { unfold subst_instance_mfix. rw forallb_map.
    apply forallb_ext. intros def. apply check_result_sorts_subst_instance. }
  unfold check_block_result_sorts.
  destruct defs as [|def defs]; [reflexivity|].
  cbn [subst_instance_mfix map].
  have same :
    skeleton_def (map_def_su (subst_instance v) (subst_instance v)
      (subst_instance v) def) =
    map_def_su (subst_instance v) (subst_instance v)
      (subst_instance v) (skeleton_def def).
  { have h := skeleton_subst_instance_mfix [def] v.
    exact (f_equal (hd def) h). }
  rw same. cbn [map_def_su rarg dtype].
  rw structural_domain_subst_instance.
  destruct (structural_domain _ _) as [domain|]; [|reflexivity].
  destruct domain; cbv beta iota delta [option_map Universes.subst_instance
    PCUICAst.PCUICTerm.subst_instance_constr PCUICAst.subst_instance_constr]; try reflexivity.
  match goal with
  | |- context [lookup_env Σ ?kn] =>
    destruct (lookup_env Σ kn) as [[cb|mib]|]; try reflexivity
  end.
  rw eliminator_sort_subst_instance.
  destruct (eliminator_sort _ _); [apply tests|reflexivity].
Qed.

Lemma check_eliminator_shape_and_sorts_subst_instance v Σ defs :
  check_eliminator_shape Σ defs && check_block_result_sorts Σ defs ->
  check_eliminator_shape Σ (subst_instance_mfix defs v) &&
    check_block_result_sorts Σ (subst_instance_mfix defs v).
Proof.
  move/andP => [shape sorts]. apply/andP. split.
  - exact (check_eliminator_shape_subst_instance v Σ defs shape).
  - now rw (check_block_result_sorts_subst_instance v Σ defs).
Qed.

(** The generated comparison block uses the declaration in the original
    environment. Its recovered instance and target sort follow substitution. *)
Local Lemma expected_model_eliminator_subst_instance v Σ defs :
  expected_model_eliminator Σ (subst_instance_mfix defs v) =
  option_map (fun block => subst_instance_mfix block v)
    (expected_model_eliminator Σ defs).
Proof.
  unfold expected_model_eliminator.
  destruct defs as [|def defs]; [reflexivity|].
  cbn [subst_instance_mfix map].
  have same :
    skeleton_def (map_def_su (subst_instance v) (subst_instance v)
      (subst_instance v) def) =
    map_def_su (subst_instance v) (subst_instance v)
      (subst_instance v) (skeleton_def def).
  { exact (f_equal (hd def) (skeleton_subst_instance_mfix [def] v)). }
  rw same. cbn [map_def_su rarg dtype].
  rw structural_domain_subst_instance.
  destruct (structural_domain _ _) as [domain|]; [|reflexivity].
  destruct domain; cbv beta iota delta [option_map Universes.subst_instance
    PCUICAst.PCUICTerm.subst_instance_constr PCUICAst.subst_instance_constr]; try reflexivity.
  match goal with
  | |- context [lookup_env Σ ?kn] =>
    destruct (lookup_env Σ kn) as [[cb|mib]|]; try reflexivity
  end.
  rw eliminator_sort_subst_instance.
  destruct (eliminator_sort _ _); [apply gen_elim_block_subst_instance|reflexivity].
Qed.

Local Lemma model_sort_view_up k s s' :
  (forall j, model_sort_view (s j) = s' j) ->
  forall i, model_sort_view (up k s i) = up k s' i.
Proof.
  intros agreement i. unfold up. destruct (k <=? i); [now rw model_sort_view_rename agreement|reflexivity].
Qed.

Local Lemma model_sort_view_inst_gen s s' t :
  (forall i, model_sort_view (s i) = s' i) ->
  model_sort_view (inst s t) = inst s' (model_sort_view t).
Proof.
  induction t in s, s' |- * using term_forall_list_ind; intros related; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift,
      map_branch_shift, map_branches, map_branch in *;
    cbn in *; autorewrite with map;
    try solve [f_equal; solve_all; eauto using model_sort_view_up];
    try reflexivity.
  - destruct X as [params [indices [ctx result]]].
    f_equal; solve_all; rw ?length_map; eauto using model_sort_view_up.
    f_equal; solve_all; eauto using model_sort_view_up.
    f_equal. eauto using model_sort_view_up.
    all: try solve [match goal with H : forall _ _, _ -> _ |- _ =>
      eapply H; eauto using model_sort_view_up end].
  - rw ?length_map. f_equal; solve_all; eauto using model_sort_view_up.
    all: f_equal; solve_all; eauto using model_sort_view_up.
Qed.

Local Fixpoint projected_eliminator_type (ty : term) : term :=
  match ty with
  | tProd na sa sb domain codomain =>
      let flag := if Sort.is_propositional sb then sProp else Sort.type0 in
      tProd na sa flag domain (projected_eliminator_type codomain)
  | tLetIn na s value A body B =>
      tLetIn na s value A (projected_eliminator_type body) B
  | _ => ty
  end.

Local Lemma eliminator_type_model_view_of_projected ty :
  eliminator_type_model_view ty =
  projected_eliminator_type (model_sort_view ty).
Proof.
  induction ty; cbn; try reflexivity.
  - rw IHty2. now destruct sA, sB.
  - now rw IHty3.
Qed.

Local Fixpoint projected_eliminator_body (body : term) : list term * list term :=
  match body with
  | tLambda _ _ _ _ _ tail => projected_eliminator_body tail
  | tLetIn _ _ value _ tail _ =>
      let '(lets, branches) := projected_eliminator_body tail in
      (value :: lets, branches)
  | tCase _ _ _ branches => ([], map bbody branches)
  | _ => ([], [])
  end.

Local Lemma eliminator_body_model_view_of_projected body :
  eliminator_body_model_view body =
  projected_eliminator_body (model_sort_view body).
Proof.
  induction body; cbn; try reflexivity.
  - exact IHbody3.
  - now rw IHbody3.
  - unfold map_branches. rw map_map. reflexivity.
Qed.

Local Lemma model_sort_view_closed k t :
  closedn k (annotation_skeleton t) -> closedn k (model_sort_view t).
Proof.
  induction t using term_forall_list_ind in k |- *;
    cbn [annotation_skeleton model_sort_view closedn];
    try solve [intros cl; exact cl|intros _; reflexivity].
  all: try solve [rw !andb_and; intuition eauto].
  all: try solve [rw !forallb_map; intros cl;
    apply All_forallb; apply forallb_All in cl; solve_all].
  - destruct X as [params [indices [ctx result]]].
    move/andP => [/andP [cp ct] cb].
    apply/andP. split.
    + apply/andP. split; [|exact (IHt _ ct)].
      unfold test_predicate_k in cp |- *.
      move/andP: cp => [/andP [/andP [/andP [_ cl_params] _] _] _].
      cbn [pparams pcontext pindices preturn test_context_k].
      rw !Bool.andb_true_r forallb_map. apply All_forallb.
      rw forallb_map in cl_params. apply forallb_All in cl_params. solve_all.
    + unfold test_branches_k in cb |- *. apply forallb_All in cb.
      unfold map_branches, map_branch. apply All_forallb. solve_all.
      unfold test_branch_k in *. cbn [pparams bcontext bbody] in *.
      rw length_map. move/andP: b => [_ cl_body].
      rw /erased_context length_map in cl_body.
      apply/andP. split.
      * generalize #|map model_sort_view (pparams p)| as n.
        match goal with |- context [bcontext ?branch] => generalize (bcontext branch) as Γ end.
        intros Γ n. induction Γ in n |- *; cbn [map test_context_k test_decl
          vass decl_body decl_type option_default closedn]; [reflexivity|].
        now rw Bool.andb_true_r.
      * rw length_map. exact (b0 _ cl_body).
  - rw !length_map ?forallb_map.
    intros cl. apply All_forallb. apply forallb_All in cl. solve_all.
    unfold test_def, map_def_su in *. cbn [dtype dbody] in *.
    match goal with H : is_true (_ && _) |- _ => move/andP: H => [cl_type cl_body] end.
    apply/andP; split; eauto.
Qed.

Local Lemma model_sort_view_inst_closed s k t :
  closedn k (annotation_skeleton t) ->
  model_sort_view (inst (up k s) t) = model_sort_view t.
Proof.
  intros closed.
  epose proof (model_sort_view_inst_gen (up k s) _ t
    (model_sort_view_up k s _ (fun _ => eq_refl))) as commute.
  rw commute.
  eapply eq_trans; [eapply inst_ext; apply up_Upn|].
  apply PCUICRenameConv.inst_closed. now apply model_sort_view_closed.
Qed.

Local Lemma model_sort_view_inst_closed0 s t :
  closedn 0 (annotation_skeleton t) ->
  model_sort_view (inst s t) = model_sort_view t.
Proof.
  intros closed. rw (model_sort_view_inst_gen s _ t (fun _ => eq_refl)).
  apply inst_closed0. now apply model_sort_view_closed.
Qed.

Local Lemma check_model_views_inst equal_bound n s defs canonical :
  forallb (fun d => closedn 0 (annotation_skeleton d.(dtype)) &&
    closedn n (annotation_skeleton d.(dbody))) defs ->
  forallb2 (check_component_model_view equal_bound)
    (map (map_def (inst s) (inst (up n s))) defs) canonical =
  forallb2 (check_component_model_view equal_bound) defs canonical.
Proof.
  induction defs as [|d defs ih] in canonical |- *;
    destruct canonical as [|c canonical]; try reflexivity.
  cbn [map forallb forallb2]. move/andP => [/andP [ty body] rest].
  rw (ih _ rest). unfold check_component_model_view.
  cbn [map_def map_def_su dtype dbody].
  rw !eliminator_type_model_view_of_projected !eliminator_body_model_view_of_projected.
  now rw (model_sort_view_inst_closed0 _ _ ty) (model_sort_view_inst_closed _ _ _ body).
Qed.

Local Lemma expected_model_eliminator_skeleton_eq Σ defs defs' :
  map skeleton_def defs = map skeleton_def defs' ->
  expected_model_eliminator Σ defs = expected_model_eliminator Σ defs'.
Proof.
  unfold expected_model_eliminator.
  destruct defs as [|d defs], defs' as [|d' defs'];
    try discriminate; try reflexivity.
  intros same. have first := f_equal (hd d) same.
  change (skeleton_def d = skeleton_def d') in first. now rw first.
Qed.

Lemma check_fix_inst Σ Γ Γ' defs σ :
  check_fix Σ Γ defs -> check_fix Σ Γ' (inst_mfix defs σ).
Proof.
  move/andP => [syntax model]. apply/andP. split.
  - exact (check_eliminator_shape_and_sorts_inst _ _ _ syntax).
  - move/andP: syntax => [shape _].
    move/andP: shape => [closed _].
    have unchanged := inst_closed0 (fun i => annotation_skeleton (σ i)) _ closed.
    change (tFix (inst_mfix (map skeleton_def defs)
      (fun i => annotation_skeleton (σ i))) 0 = tFix (map skeleton_def defs) 0) in unchanged.
    injection unchanged as unchanged.
    have same : map skeleton_def (inst_mfix defs σ) = map skeleton_def defs.
    { now rw skeleton_inst_mfix unchanged. }
    unfold check_model_layout in *. rw (expected_model_eliminator_skeleton_eq _ _ _ same).
    destruct (expected_model_eliminator Σ.1 defs) as [canonical|]; [|done].
    unfold inst_mfix at 1.
    change (forallb (test_def (closedn 0) (closedn (#|map skeleton_def defs| + 0)))
      (map skeleton_def defs) = true) in closed.
    rw length_map Nat.add_0_r forallb_map in closed.
    now rw (check_model_views_inst _ _ _ _ _ closed).
Qed.

Local Lemma model_sort_flag_subst_instance v s :
  (if Sort.is_propositional (subst_instance_sort v s) then sProp else Sort.type0) =
  subst_instance_sort v (if Sort.is_propositional s then sProp else Sort.type0).
Proof. destruct s; try reflexivity; symmetry; apply subst_instance_sort_type0. Qed.

Local Lemma model_sort_product_subst_instance v sa sb :
  (if Sort.is_propositional (subst_instance_sort v sb) then sProp
    else Sort.sort_of_product (subst_instance_sort v sa) (subst_instance_sort v sb)) =
  subst_instance_sort v
    (if Sort.is_propositional sb then sProp else Sort.sort_of_product sa sb).
Proof. destruct sb as [| |t]; try reflexivity; symmetry; exact (product_subst_instance v sa (sType t)). Qed.

Local Lemma model_sort_view_subst_instance v t :
  model_sort_view (subst_instance v t) = subst_instance v (model_sort_view t).
Proof.
  induction t using term_forall_list_ind;
    cbn [subst_instance PCUICAst.PCUICTerm.subst_instance_constr
      PCUICAst.subst_instance_constr model_sort_view] in *;
    autorewrite with map;
    try solve [reflexivity];
    try solve [rw model_sort_flag_subst_instance; f_equal; solve_all].
  all: try solve [rw model_sort_product_subst_instance; f_equal; solve_all].
  all: try solve [f_equal; solve_all].
  - destruct X as [params [indices [ctx result]]].
    unfold map_branches, map_predicate, map_branch.
    cbn [pparams pindices pcontext psort puinst preturn bcontext bbody].
    rw model_sort_flag_subst_instance !map_map.
    f_equal; solve_all.
    all: f_equal; solve_all.
  - unfold map_def_su. cbn. f_equal; solve_all.
    all: f_equal; solve_all.
  all: match goal with |- ?g => idtac g end.
Qed.

Local Lemma eliminator_type_model_view_subst_instance v t :
  eliminator_type_model_view (subst_instance v t) =
  subst_instance v (eliminator_type_model_view t).
Proof.
  rw !eliminator_type_model_view_of_projected model_sort_view_subst_instance.
  generalize (model_sort_view t) as ty. intros ty.
  induction ty; cbn [subst_instance PCUICAst.PCUICTerm.subst_instance_constr
    PCUICAst.subst_instance_constr projected_eliminator_type] in *; try reflexivity.
  - now rw model_sort_flag_subst_instance IHty2.
  - now rw IHty3.
Qed.

Local Definition subst_instance_body_views v (p : list term * list term) :=
  (map (subst_instance v) p.1, map (subst_instance v) p.2).

Local Lemma eliminator_body_model_view_subst_instance v t :
  eliminator_body_model_view (subst_instance v t) =
  subst_instance_body_views v (eliminator_body_model_view t).
Proof.
  rw !eliminator_body_model_view_of_projected model_sort_view_subst_instance.
  generalize (model_sort_view t) as body. intros body.
  induction body; cbn [subst_instance PCUICAst.PCUICTerm.subst_instance_constr
    PCUICAst.subst_instance_constr projected_eliminator_body] in *; try reflexivity.
  - exact IHbody3.
  - rw IHbody3. now destruct (projected_eliminator_body body3).
  - unfold subst_instance_body_views. cbn [fst snd map].
    now rw !map_map.
Qed.

Local Lemma compare_model_views_subst_instance v (before after : sort -> sort -> bool)
    (bounds : forall s s', before s s' = true ->
      after (subst_instance v s) (subst_instance v s') = true) t t' :
  compare_model_views before t t' = true ->
  compare_model_views after (subst_instance v t) (subst_instance v t') = true.
Proof.
  induction t using term_forall_list_ind in t' |- *; destruct t';
    cbn [compare_model_views subst_instance PCUICAst.PCUICTerm.subst_instance_constr
      PCUICAst.subst_instance_constr map_predicate pparams psort puinst]; intros checked;
    try solve [apply (introP (eqb_term_spec _ _));
      exact (f_equal (subst_instance v) (eqb_term_spec _ _ checked))];
    try exact checked;
    repeat match goal with
    | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
    end;
    repeat match goal with
    | |- (_ && _) = true => apply andb_true_iff
    | |- _ /\ _ => split
    end; eauto;
    try solve [apply eqb_eq in H; now rw H eqb_refl].
  all: try solve [match goal with H : eqb ?x ?y = true |- _ =>
                      apply eqb_eq in H; now rw H eqb_refl end].
  - rw forallb2_map. eapply model_views_list_transport; [exact X| |eassumption].
    intros x y ih. exact (ih y).
  - rw forallb2_map. eapply model_views_list_transport; [exact X| |eassumption].
    intros x y ih. exact (ih y).
  - destruct X as [params _]. rw forallb2_map.
    eapply model_views_list_transport; [exact params| |eassumption].
    intros x y ih. exact (ih y).
  - unfold map_branches. rw forallb2_map.
    eapply model_views_list_transport; [exact X0| |eassumption].
    intros b b' [_ ih]. move/andP => [size body]. apply/andP; split.
    + exact size.
    + now apply ih.
  - rw forallb2_map. eapply model_views_list_transport; [exact X| |eassumption].
    intros d d' [ih_ty ih_body]. move/andP => [ty body]. apply/andP; split.
    + exact (ih_ty _ ty).
    + exact (ih_body _ body).
Qed.

Local Lemma check_component_model_view_subst_instance v (before after : sort -> sort -> bool) d c :
  (forall s s', before s s' = true ->
    after (subst_instance v s) (subst_instance v s') = true) ->
  check_component_model_view before d c ->
  check_component_model_view after
    (map_def_su (subst_instance v) (subst_instance v) (subst_instance v) d)
    (map_def_su (subst_instance v) (subst_instance v) (subst_instance v) c).
Proof.
  intros bounds.
  unfold check_component_model_view; cbn [map_def_su dtype dbody].
  rw !eliminator_type_model_view_subst_instance !eliminator_body_model_view_subst_instance.
  destruct (eliminator_body_model_view d.(dbody)) as [dlets dbranches].
  destruct (eliminator_body_model_view c.(dbody)) as [clets cbranches].
  cbn [subst_instance_body_views fst snd].
  move/andP => [/andP [types lets] branches].
  have compare := compare_model_views_subst_instance v before after bounds.
  have lists xs ys : forallb2 (compare_model_views before) xs ys = true ->
      forallb2 (compare_model_views after) (map (subst_instance v) xs)
        (map (subst_instance v) ys) = true.
  { intros checked. rw forallb2_map.
    apply All2_forallb2. apply forallb2_All2 in checked.
    eapply All2_impl; [exact checked|exact compare]. }
  now rw (compare _ _ types) (lists _ _ lets) (lists _ _ branches).
Qed.

Local Lemma check_model_view_block_subst_instance v (before after : sort -> sort -> bool) defs raw :
  (forall s s', before s s' = true ->
    after (subst_instance v s) (subst_instance v s') = true) ->
  forallb2 (check_component_model_view before) defs raw ->
  forallb2 (check_component_model_view after) (subst_instance_mfix defs v)
    (subst_instance_mfix raw v).
Proof.
  intros bounds.
  unfold subst_instance_mfix. rw forallb2_map.
  induction defs in raw |- *; destruct raw; try discriminate; try reflexivity.
  cbn [forallb2]. move/andP => [component_ok remaining_ok]. apply/andP; split.
  - exact (check_component_model_view_subst_instance v before after _ _ bounds component_ok).
  - now apply IHdefs.
Qed.

Lemma check_fix_rename Σ Γ Γ' defs f :
  check_fix Σ Γ defs -> check_fix Σ Γ' (rename_mfix defs f).
Proof.
  have same : rename_mfix defs f = inst_mfix defs (ren f).
  { unfold rename_mfix, inst_mfix. apply map_ext. intro fi.
    unfold map_def. f_equal.
    - apply rename_inst.
    - rw rename_inst. apply inst_ext. intro i. symmetry. apply ren_shiftn. }
  rw same. apply check_fix_inst.
Qed.

Lemma check_fix_subst_instance {cf : checker_flags}
    (Σ : global_env_ext) Γ defs v univs :
  valid_constraints (global_ext_constraints (Σ.1, univs))
    (subst_instance_cstrs v (global_ext_constraints Σ)) ->
  check_fix Σ Γ defs ->
  check_fix (Σ.1, univs) (subst_instance v Γ) (subst_instance_mfix defs v).
Proof.
  intros valid.
  move/andP => [syntax model]. apply/andP. split.
  - exact (check_eliminator_shape_and_sorts_subst_instance _ _ _ syntax).
  - change (check_model_layout (Σ.1, univs) (subst_instance_mfix defs v) = true).
    unfold check_model_layout in *. cbn [fst]. rw expected_model_eliminator_subst_instance.
    destruct (expected_model_eliminator Σ.1 defs) as [canonical|]; [|done].
    eapply check_model_view_block_subst_instance; [|exact model].
    intros s s' equality. apply equal_model_bound_spec.
    apply equal_model_bound_spec in equality.
    exact (eq_sort_subst_instance _ _ _ valid _ _ equality).
Qed.

(** The guard uses annotations when comparing product bounds. The abstract
    laws preserve the universe comparisons on the annotations it inspects. *)
Lemma elim_guard_checker_correct {cf : checker_flags} :
  @GuardCheckerCorrect cf elim_guard_checker.
Proof.
  constructor.
  - constructor.
    + intros Σ Γ defs defs' focus names accepted.
      change (check_fix Σ Γ defs' = true).
      now rw -(check_fix_upto_names Σ Γ defs defs' focus names).
    + intros Σ Σ' φ Γ defs agree accepted.
      exact (check_fix_extends (Σ, φ) (Σ', φ) Γ defs agree
        (lookup_agree_global_ext_constraints φ agree) accepted).
    + exact check_fix_complete.
    + intros flags Σ Γ Γ' defs _ accepted.
      change (check_fix Σ Γ' defs = true).
      now rw -(check_fix_context Σ Γ Γ' defs).
    + intros flags Σ Γ defs u univs _ valid accepted.
      exact (@check_fix_subst_instance flags Σ Γ defs u univs valid accepted).
    + intros flags pc Σ wfΣ Γ Δ defs σ _ accepted.
      exact (check_fix_inst Σ Δ Γ defs σ accepted).
    + intros flags pc P Σ wfΣ Γ Δ defs f _ accepted.
      exact (check_fix_rename Σ Γ Δ defs f accepted).
  - exact elim_cofix_guard_correct.
  - exact elim_guard_obligations_correct.
Qed.
