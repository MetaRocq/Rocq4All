(* Distributed under the terms of the MIT license. *)
(** Universe instantiation of PElim typing and its checking premises. *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst config Universes.
From MetaRocq.PCUIC Require PCUICTyping PCUICUnivSubstitutionConv PCUICUnivSubst PCUICGuard.
From MetaRocq.PElim Require Import PElimTyping PElimTypingProperties PElimEliminators PElimEmptySignatureLemmas.
From MetaRocq.PElim.Syntax Require Import PElimUnivSubst PElimClosed.
Import PElimEnvironment.

Section UniverseMetadata.
Context {cf : checker_flags}.
Local Instance empty_pcuic_guard : PCUICGuard.GuardChecker :=
  {| PCUICGuard.guard := fun _ _ _ _ => False; PCUICGuard.guard_obligations := fun _ _ => [] |}.

Local Instance empty_pcuic_positivity : PCUICAst.PositivityCriterion :=
  {| PCUICAst.positive_inductive := fun _ _ _ => False |}.
Local Instance empty_pcuic_positivity_stable :
    @PCUICAst.PositivityStable empty_pcuic_positivity.
Proof. constructor; intros; contradiction. Qed.

(** The PCUIC universe graph facts inspect universe data only. View that data
    in an empty environment to reuse them independently of either syntax. *)
Local Definition universe_environment (Σ : global_env) : PCUICAst.PCUICEnvironment.global_env :=
  PCUICAst.PCUICEnvironment.mk_global_env Σ.(universes) [] Σ.(retroknowledge).

Context (Σ : global_env_ext) (target : universes_decl) (instance : Instance.t).
Context (formed_universes : PElimGlobalMaps.on_global_univs Σ.1.(universes)).
Context (formed_extension : PElimGlobalMaps.on_udecl Σ.1.(universes) Σ.2).
Context (valid_instance : consistent_instance_ext (Σ.1, target) Σ.2 instance).

Local Lemma universe_environment_formed :
  PCUICTyping.wf (universe_environment Σ.1).
Proof. split; [now constructor|constructor]. Qed.

Local Lemma universe_environment_extension_formed :
  PCUICUnivSubstitutionConv.wf_ext_wk (universe_environment Σ.1, Σ.2).
Proof. split; [exact universe_environment_formed|exact (proj1 (proj2 formed_extension))]. Qed.

Lemma wf_universe_instance u :
  wf_universe Σ u -> wf_universe (Σ.1, target) (subst_instance instance u).
Proof.
  intro sorted.
  exact (PCUICUnivSubstitutionConv.wf_universe_subst_instance
    (universe_environment Σ.1, Σ.2) target instance u universe_environment_formed
    sorted valid_instance).
Qed.

Lemma wf_sort_universe_instance s :
  wf_sort Σ s -> wf_sort (Σ.1, target) (subst_instance_sort instance s).
Proof.
  intro sorted.
  exact (PCUICUnivSubstitutionConv.wf_sort_subst_instance
    (universe_environment Σ.1, Σ.2) target instance s universe_environment_formed
    sorted valid_instance).
Qed.

Lemma consistent_universe_instance declaration u :
  consistent_instance_ext Σ declaration u ->
  consistent_instance_ext (Σ.1, target) declaration (subst_instance instance u).
Proof.
  intro valid.
  exact (PCUICUnivSubstitutionConv.consistent_ext_trans
    (universe_environment Σ.1) Σ.2 target declaration u instance
      universe_environment_extension_formed valid valid_instance).
Qed.

Local Lemma subst_instance_preserves_constraints :
  valid_constraints (global_ext_constraints (Σ.1, target))
    (subst_instance_cstrs instance (global_ext_constraints Σ)).
Proof.
  exact (PCUICUnivSubstitutionConv.consistent_instance_valid_constraints
    (universe_environment Σ.1) Σ.2 instance target universe_environment_extension_formed valid_instance).
Qed.

Lemma compare_sort_universe_instance pb s s' :
  compare_sort Σ pb s s' ->
  compare_sort (global_ext_constraints (Σ.1, target)) pb (subst_instance_sort instance s) (subst_instance_sort instance s').
Proof.
  destruct pb.
  - exact (PCUICUnivSubstitutionConv.eq_sort_subst_instance _ _ instance
      subst_instance_preserves_constraints s s').
  - exact (PCUICUnivSubstitutionConv.leq_sort_subst_instance _ _ instance
      subst_instance_preserves_constraints s s').
Qed.

Lemma compare_instance_universe_instance pb u u' :
  cmp_universe_instance (compare_universe Σ pb) u u' ->
  cmp_universe_instance (compare_universe (global_ext_constraints (Σ.1, target)) pb)
    (subst_instance instance u) (subst_instance instance u').
Proof.
  intro compared. unfold cmp_universe_instance in *.
  apply Forall2_map. eapply Forall2_impl; [exact compared|].
  destruct pb.
  - exact (PCUICUnivSubstitutionConv.eq_universe_subst_instance _ _ instance
      subst_instance_preserves_constraints).
  - exact (PCUICUnivSubstitutionConv.leq_universe_subst_instance _ _ instance
      subst_instance_preserves_constraints).
Qed.

End UniverseMetadata.

Section UniverseTyping.
Context {cf : checker_flags}.
Context (scheme : induction_hypothesis_scheme).
Context (Σ : global_env_ext) (target : universes_decl) (instance : Instance.t).
Context (formed_universes : PElimGlobalMaps.on_global_univs Σ.1.(universes)).
Context (formed_extension : PElimGlobalMaps.on_udecl Σ.1.(universes) Σ.2).
Context (valid_instance : consistent_instance_ext (Σ.1, target) Σ.2 instance).

Local Abbreviation target_env := (Σ.1, target).
Local Abbreviation typing := (PElimTyping.typing scheme).
Local Abbreviation compare := (PElimCumulativitySpec.convSpec0 scheme typing).
Local Abbreviation result_typing Γ t T :=
  (typing target_env (subst_instance instance Γ) (subst_instance instance t) (subst_instance instance T)).
Local Abbreviation result_comparison Γ t u T :=
  (compare target_env (subst_instance instance Γ) (subst_instance instance t)
    (subst_instance instance u) (subst_instance instance T)).
Local Abbreviation conjoined_typing := (fun Γ t T => typing Σ Γ t T × result_typing Γ t T).
Local Abbreviation ty_size := (@typing_size cf scheme).
Local Abbreviation cm_size := (cumulSpec0_size scheme (@typing_size cf scheme)).

Local Lemma subst_instance_sorting Γ j :
  lift_typing0 (conjoined_typing Γ) j ->
  lift_typing0 (typing target_env (subst_instance instance Γ))
    (Judge (option_map (subst_instance instance) j.(j_term))
           (subst_instance instance j.(j_typ))
           (option_map (subst_instance_sort instance) j.(j_univ))
           j.(j_rel)).
Proof.
  destruct j as [term ty univ rel]. cbn. intro sorting.
  eapply lift_typing_mapu with (f := subst_instance instance) (fu := subst_instance_sort instance).
  - eapply lift_typing_impl; [exact sorting|]. intros t T pair. exact pair.2.
  - reflexivity.
  - intros r s. exact (relevance_subst_opt instance r s).
Qed.

Local Lemma subst_instance_local Γ :
  All_local_env (lift_typing1 conjoined_typing) Γ ->
  All_local_env (lift_typing1 (typing target_env)) (subst_instance instance Γ).
Proof.
  induction 1 using All_local_env_ind1; [constructor|].
  rw subst_instance_context_cons. apply All_local_env_snoc; [assumption|].
  exact (subst_instance_sorting _ _ X).
Qed.

Local Lemma subst_instance_telescope (values : list term) k Δ :
  subst_instance instance (subst_telescope values k Δ) =
  subst_telescope (map (subst_instance instance) values) k (subst_instance instance Δ).
Proof.
  unfold subst_telescope.
  change (map (subst_instance instance)
      (mapi (fun i d => map_decl (subst values (i + k)) d) Δ) =
    mapi (fun i d => map_decl (subst (map (subst_instance instance) values) (i + k)) d)
      (map (subst_instance instance) Δ)).
  rw map_mapi mapi_map. apply mapi_ext => i [na [value|] ty s].
  - change (vdef na (subst_instance_sort instance s)
      (subst_instance instance (subst values (i + k) value))
      (subst_instance instance (subst values (i + k) ty)) =
      vdef na (subst_instance_sort instance s)
        (subst (map (subst_instance instance) values) (i + k) (subst_instance instance value))
        (subst (map (subst_instance instance) values) (i + k) (subst_instance instance ty))).
    now rw !subst_instance_subst.
  - change (vass na (subst_instance_sort instance s)
      (subst_instance instance (subst values (i + k) ty)) =
      vass na (subst_instance_sort instance s)
        (subst (map (subst_instance instance) values) (i + k) (subst_instance instance ty))).
    now rw subst_instance_subst.
Qed.

Local Lemma subst_instance_open_context Γ args Δ :
  ctx_inst conjoined_typing Γ args Δ ->
  ctx_inst (typing target_env) (subst_instance instance Γ)
    (map (subst_instance instance) args) (subst_instance instance Δ).
Proof.
  induction 1 as [|na s T arg rest Δ head tail ih|na s value T rest Δ tail ih].
  - constructor.
  - rw subst_instance_context_cons. cbn [map]. constructor.
    + exact head.2.
    + now rw subst_instance_telescope in ih.
  - rw subst_instance_context_cons. constructor.
    now rw subst_instance_telescope in ih.
Qed.

Local Lemma subst_instance_closed_ind_telescope u mib idecl :
  subst_instance instance (List.rev (ind_telescope mib idecl u)) =
  List.rev (ind_telescope mib idecl (subst_instance instance u)).
Proof.
  rw subst_instance_rev_context. unfold ind_telescope.
  now rw subst_instance_context_compose.
Qed.

Local Lemma subst_instance_primitive_type primitive kn :
  subst_instance instance (prim_type primitive kn) =
  prim_type (mapu_prim (subst_instance_universe instance) (subst_instance instance) primitive) kn.
Proof.
  destruct primitive as [tag primitive]; destruct primitive;
    try reflexivity. rw !prim_type_equation_4.
  cbn. rw /subst_instance_sort /=. f_equal. all: f_equal.
  all: now rw [_@[instance]](PCUICUnivSubstitutionConv.subst_instance_universe_plus _ 1).
Qed.

Local Lemma subst_instance_primitive_hypotheses Γ primitive :
  primitive_typing_hyps (fun env Γ t T => typing env Γ t T × result_typing Γ t T) Σ Γ primitive ->
  primitive_typing_hyps typing target_env
    (subst_instance instance Γ)
    (mapu_prim (subst_instance_universe instance) (subst_instance instance) primitive).
Proof.
  intros [integer|float|string|array universe sorted default values].
  1-3: constructor.
  constructor.
  - eapply wf_universe_instance; eassumption.
  - exact sorted.2.
  - exact default.2.
  - apply All_map. eapply All_impl; [exact values|intros value pair; exact pair.2].
Qed.


Context
  (eliminator_universe_instance : forall mib ind idecl u s T,
    declared_inductive Σ.1 ind mib idecl ->
    generate_eliminator_type scheme Σ mib ind u s = Some T ->
    generate_eliminator_type scheme target_env mib ind (subst_instance instance u)
      (subst_instance_sort instance s) = Some (subst_instance instance T))
  (no_constructor : forall c mib idecl d, ~ declared_constructor Σ.1 c mib idecl d).

Local Ltac solve_max_bound :=
  first [apply Nat.le_refl | assumption |
    lazymatch goal with
    | |- _ <= Nat.max ?left ?right =>
      first [eapply Nat.le_trans with (m := left); [solve_max_bound | apply Nat.le_max_l]
           | eapply Nat.le_trans with (m := right); [solve_max_bound | apply Nat.le_max_r]]
    | |- _ <= S _ => apply le_S; solve_max_bound
    end].
Local Ltac solve_size_bound := apply Nat.lt_succ_r; solve_max_bound.

Local Ltac smaller_typing ty :=
  match goal with
  | premise : typing Σ _ _ _ |- _ =>
    exact (ty _ _ _ premise ltac:(solve_size_bound))
  end.

Local Ltac sorting_ih ty premise :=
  let j := lazymatch type of premise with | lift_typing0 _ ?j => j end in
  eapply (subst_instance_sorting _ j);
  eapply lift_typing_conj_bounded with (P := fun _ Γ t T => result_typing Γ t T) (proof := premise);
  [exact (ty _)|solve_size_bound].

Local Ltac local_ih ty premise :=
  apply subst_instance_local;
  eapply wf_local_conj_bounded with (P := fun _ Γ t T => result_typing Γ t T) (proof := premise);
  [exact ty|solve_size_bound].

Lemma typing_universe_instance_step env Γ t T (derivation : typing env Γ t T) :
  env = Σ ->
  (forall Γ t T (d : typing Σ Γ t T), ty_size d < ty_size derivation ->
    result_typing Γ t T) ->
  (forall Γ t u A (c : compare Σ Γ t u A), cm_size c < ty_size derivation ->
    result_comparison Γ t u A) ->
  result_typing Γ t T.
Proof.
  intros same ty cm.
  destruct derivation as
    [env Γ n decl local selected
    |env Γ s local sorted
    |env Γ na A B sA sB binder codomain
    |env Γ na A body B sA sB binder codomain body_typed
    |env Γ na value A body B sA sB binder codomain body_typed
    |env Γ f na A B sA sB arg binder codomain function_typed argument_typed
    |env Γ kn u decl local declared consistent
    |env Γ ind u args mib idecl local declared consistent arguments
    |env Γ ind i u args mib idecl cdecl local declared consistent arguments
    |env Γ ind u s mib idecl T q local declared consistent sorted allowed generated signature
    |env Γ p c u mib idecl cdecl pdecl args s declared consistent scrutinee parameters arguments sorted sorts
    |env Γ primitive kn cdecl local registered declared invariant payload
    |env Γ t A B s typed sorted compared
    |env Γ A s s' typed target_sorted leq
    |env Γ t A s s' typed sorted target_sorted leq
    |env Γ t A s s' typed sorted target_sorted leq
    |env Γ na sA sB A B s s' sT sU f typed sorted conclusion relevant target_sorted leq raised
    |env Γ key value block view local declared].
  all: subst env.
  all: cbn [typing_size] in ty, cm; fold (@typing_size cf scheme) in ty, cm.
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_lift.
    change (subst_instance instance decl.(decl_type)) with
      (decl_type (subst_instance instance decl)).
    eapply type_Rel.
    + local_ih ty local.
    + change (nth_error (map (subst_instance instance) Γ) n =
        Some (subst_instance instance decl)).
      now rw nth_error_map selected.
  - cbn [subst_instance PElimAst.subst_instance_constr].
    rw PCUICUnivSubstitutionConv.subst_instance_univ_super.
    eapply type_Sort.
    + local_ih ty local.
    + eapply wf_sort_universe_instance; eassumption.
  - cbn [subst_instance PElimAst.subst_instance_constr].
    rw PCUICUnivSubst.product_subst_instance.
    eapply type_Prod.
    + sorting_ih ty binder.
    + pose proof (ty _ _ _ codomain ltac:(solve_size_bound)) as codomain'.
      now rw subst_instance_context_cons in codomain'.
  - cbn [subst_instance PElimAst.subst_instance_constr]. eapply type_Lambda.
    + sorting_ih ty binder.
    + pose proof (ty _ _ _ codomain ltac:(solve_size_bound)) as codomain'.
      now rw subst_instance_context_cons in codomain'.
    + pose proof (ty _ _ _ body_typed ltac:(solve_size_bound)) as body_typed'.
      now rw subst_instance_context_cons in body_typed'.
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_subst.
    eapply type_LetIn.
    + sorting_ih ty binder.
    + pose proof (ty _ _ _ codomain ltac:(solve_size_bound)) as codomain'.
      now rw subst_instance_context_cons in codomain'.
    + pose proof (ty _ _ _ body_typed ltac:(solve_size_bound)) as body_typed'.
      now rw subst_instance_context_cons in body_typed'.
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_subst.
    eapply type_App.
    + sorting_ih ty binder.
    + pose proof (ty _ _ _ codomain ltac:(solve_size_bound)) as codomain'.
      now rw subst_instance_context_cons in codomain'.
    + smaller_typing ty.
    + smaller_typing ty.
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_compose.
    eapply type_Const.
    + local_ih ty local.
    + exact declared.
    + eapply consistent_universe_instance; eassumption.
  - cbn [subst_instance PElimAst.subst_instance_constr].
    rw PCUICUnivSubstitutionConv.subst_instance_univ_two.
    eapply type_Ind.
    + local_ih ty local.
    + exact declared.
    + eapply consistent_universe_instance; eassumption.
    + rw -subst_instance_closed_ind_telescope. apply subst_instance_open_context.
      eapply ctx_inst_conj_bounded with (P := fun _ Γ t T => result_typing Γ t T) (proof := arguments); [exact (ty _)|solve_size_bound].
  - exfalso. eapply no_constructor; eassumption.
  - cbn [subst_instance PElimAst.subst_instance_constr]. eapply type_Elim.
    + local_ih ty local.
    + exact declared.
    + eapply consistent_universe_instance; eassumption.
    + eapply wf_sort_universe_instance; eassumption.
    + eapply forallb_impl; [|exact allowed]. intros component member permits.
      move: permits. destruct component.(ind_kelim) as [[]|]; destruct s; exact (fun permits => permits).
    + eapply eliminator_universe_instance; eassumption.
    + smaller_typing ty.
  - exfalso. eapply no_constructor; exact (proj1 declared).
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_primitive_type.
    eapply type_Prim.
    + local_ih ty local.
    + destruct primitive as [tag value]. destruct value; exact registered.
    + exact declared.
    + destruct primitive as [tag value]. destruct value; exact invariant.
    + apply subst_instance_primitive_hypotheses.
      eapply primitive_typing_hyps_conj_bounded with (P := fun _ Γ t T => result_typing Γ t T) (proof := payload).
      * exact (ty _).
      * solve_size_bound.
  - eapply type_Conv.
    + exact (ty _ _ _ typed ltac:(solve_size_bound)).
    + exact (ty _ _ _ sorted ltac:(solve_size_bound)).
    + exact (cm _ _ _ _ compared ltac:(solve_size_bound)).
  - cbn [subst_instance PElimAst.subst_instance_constr].
    eapply type_Up; [smaller_typing ty|now apply wf_sort_universe_instance|].
    exact (compare_sort_universe_instance Σ target instance formed_universes formed_extension valid_instance Cumul _ _ leq).
  - cbn [subst_instance PElimAst.subst_instance_constr].
    eapply type_Raise; [smaller_typing ty|smaller_typing ty|now apply wf_sort_universe_instance|].
    exact (compare_sort_universe_instance Σ target instance formed_universes formed_extension valid_instance Cumul _ _ leq).
  - cbn [subst_instance PElimAst.subst_instance_constr] in *.
    eapply type_Lower; [smaller_typing ty|smaller_typing ty|now apply wf_sort_universe_instance|].
    exact (compare_sort_universe_instance Σ target instance formed_universes formed_extension valid_instance Cumul _ _ leq).
  - change (typing target_env (subst_instance instance Γ)
      (tUpA (subst_instance_constr instance (tProd na sA sB A B))
        (subst_instance_sort instance s') (subst_instance_constr instance f))
      (subst_instance instance (arity_up (tProd na sA sB A B) s'))).
    rewrite subst_instance_arity_up.
    eapply type_UpA.
    + smaller_typing ty.
    + smaller_typing ty.
    + eapply subst_instance_arity_concl; eassumption.
    + change (arity_relevant ((tProd na sA sB A B)@[instance]) = true).
      now rw subst_instance_arity_relevant.
    + now apply wf_sort_universe_instance.
    + exact (compare_sort_universe_instance Σ target instance formed_universes formed_extension valid_instance Cumul _ _ leq).
    + pose proof (ty _ _ _ raised ltac:(solve_size_bound)) as moved.
      now rewrite subst_instance_arity_up in moved.
  - eapply type_Nat; [exact view|local_ih ty local|exact declared].
Qed.

Local Abbreviation conjoined_comparison := (fun Γ t u T =>
  compare Σ Γ t u T × result_comparison Γ t u T).

Local Lemma subst_instance_compared_context Γ args args' Δ :
  conv_ctx_inst (conjoined_comparison) Γ args args' Δ ->
  conv_ctx_inst (fun Γ => compare target_env Γ) (subst_instance instance Γ)
    (map (subst_instance instance) args) (map (subst_instance instance) args')
    (subst_instance instance Δ).
Proof.
  induction 1 as [|na s T arg arg' rest rest' Δ head tail ih|na s value T rest rest' Δ tail ih].
  - constructor.
  - rw subst_instance_context_cons. cbn [map]. constructor.
    + exact head.2.
    + now rw subst_instance_telescope in ih.
  - rw subst_instance_context_cons. constructor.
    now rw subst_instance_telescope in ih.
Qed.

Local Lemma subst_instance_compared_primitives Γ primitive primitive' :
  conv_prims conjoined_comparison (compare_universe Σ Conv) Γ primitive primitive' ->
  conv_prims (fun Γ => compare target_env Γ)
    (compare_universe (global_ext_constraints target_env) Conv) (subst_instance instance Γ)
    (mapu_prim (subst_instance_universe instance) (subst_instance instance) primitive)
    (mapu_prim (subst_instance_universe instance) (subst_instance instance) primitive').
Proof.
  intros [integer|float|string|array array' compared_universes types defaults values].
  1-3: constructor.
  constructor.
  - eapply PCUICUnivSubstitutionConv.eq_universe_subst_instance;
      [eapply subst_instance_preserves_constraints; eassumption|exact compared_universes].
  - exact types.2.
  - exact defaults.2.
  - apply All2_map. eapply All2_impl; [exact values|]. intros left right pair. exact pair.2.
Qed.

Local Ltac smaller_comparison cm :=
  match goal with
  | premise : compare Σ _ _ _ _ |- _ =>
    exact (cm _ _ _ _ premise ltac:(solve_size_bound))
  end.
Local Ltac smaller_extended_typing ty :=
  match goal with
  | premise : typing Σ _ _ _ |- _ =>
    let checked := fresh "checked" in
    pose proof (ty _ _ _ premise ltac:(solve_size_bound)) as checked;
    now rw subst_instance_context_cons in checked
  end.
Local Ltac smaller_extended_comparison cm :=
  match goal with
  | premise : compare Σ _ _ _ _ |- _ =>
    let checked := fresh "checked" in
    pose proof (cm _ _ _ _ premise ltac:(solve_size_bound)) as checked;
    now rw subst_instance_context_cons in checked
  end.

Local Lemma eq_sort_universe_instance s s' :
  eq_sort Σ s s' ->
  eq_sort (global_ext_constraints target_env) (subst_instance_sort instance s) (subst_instance_sort instance s').
Proof.
  exact (compare_sort_universe_instance _ _ _ formed_universes formed_extension
    valid_instance Conv s s').
Qed.

Local Lemma eq_instance_universe_instance u u' :
  cmp_universe_instance (eq_universe Σ) u u' ->
  cmp_universe_instance (eq_universe (global_ext_constraints target_env))
    (subst_instance instance u) (subst_instance instance u').
Proof.
  exact (compare_instance_universe_instance _ _ _ formed_universes formed_extension
    valid_instance Conv u u').
Qed.

Local Lemma eq_variance_universe_instance v u u' :
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  cmp_universe_instance_variance (eq_universe (global_ext_constraints target_env)) v
    (subst_instance instance u) (subst_instance instance u').
Proof.
  unfold cmp_universe_instance_variance.
  intro compared.
  induction compared as [|position left right positions rest rest' equal tail ih].
  - constructor.
  - cbn. constructor; [|exact ih].
    destruct position; cbn in *; try exact I.
    all: eapply PCUICUnivSubstitutionConv.eq_universe_subst_instance;
      [eapply subst_instance_preserves_constraints; eassumption|exact equal].
Qed.

Lemma comparison_universe_instance_step Γ t u T (derivation : compare Σ Γ t u T) :
  (forall Γ t T (d : typing Σ Γ t T), ty_size d < cm_size derivation ->
    result_typing Γ t T) ->
  (forall Γ t u A (c : compare Σ Γ t u A), cm_size c < cm_size derivation ->
    result_comparison Γ t u A) ->
  result_comparison Γ t u T.
Proof.
  intros ty cm.
  destruct derivation as
    [t u v A local left right
    |t u A compared
    |t A typed
    |t u A B s compared sorted compared_types
    |ind u u' args args' mib idecl local declared ci ci' instances arguments
    |ind ctor u u' args args' mib idecl cdecl local declared ci ci' instances arguments
    |s s' local sorts sorts' compared
    |kn decl u u' local declared ci ci' instances
    |na na' t t' arg arg' A A' B B' sA sA' sB sB' names sortsA validA sortsB validB binder domains codomains functions arguments
    |na na' A A' B B' sA sA' sB sB' t t' names sortsA validA sortsB validB binder domains codomains bodies
    |na na' A A' B B' sA sA' sB sB' names sortsA validA sortsB validB binder domains codomains
    |na na' value value' A A' B B' sA sA' sB t t' names sorts valid binder values domains codomains bodies
    |p c c' u u' mib idecl cdecl pdecl args args' s s' declared sorts valid instances ci ci' count sorted args_cmp scrutinees result_sort
    |primitive primitive' kn decl local registered declared invariant payload payload' compared
    |na A t arg B sA sB na' A' B' sA' sB' binder sorted typed typed_arg lambda_typed
    |na A t value B sA sB binder typed sorted
    |i value declaration local selected has_value
    |kn decl body declared u typed has_body
    |p u params s mib idecl cdecl pdecl args u' arg T typed typed_arg selected declared walk result
    |lift u decl mk u' mkdecl n1 n2 n3 n4 n5 n6 m1 m2 m3 fa args Tq T declared tag declared_mk mk_tag payload payload_arg nonprop payload_typed relevant left_typed right_typed
    |ind u decl mk u' mkdecl n1 n2 n3 n4 n5 m1 m2 m3 fa args Tq T declared tag declared_mk mk_tag payload payload_arg payload_typed relevant left_typed right_typed
    |t u A typed typed' irrelevant
    |na t u A B sA sB binder sorted typed typed' compared
    |t u ind mib idecl cdecl univ args declared eta typed typed' compared
    |ind u u' s s' T typed typed' instances sorts
    |ind u s prefix argument ctor ctor_u ctor_args mib idecl cdecl rhs T declared
      argument_shape computation typed typed_rhs
    |t u A s s' compared sorted valid bounded
    |t u A s s' compared sorted valid bounded
    |A A' s s' t t' ws ws' wt wt' es es' ls lt compared
    |A s s' sorted valid equal
    |A s s' s'' sorted valid valid' bounded bounded'
    |na A B sA sB s' binder sorted valid bounded
    |na A B s1 s1' s2 binder sorted sorted' valid valid_product bounded
    |T T' s' t' f f' sU typed typed' arities sorts compared
    |na sA sB A B na' sA' sB' A' B' s s' f a binder sorted typed_arg concl lifted reduct
    |ind u u' args args' mib idecl v s' local declared variance movable ci ci' instances
      inst inst' shapes valid bounded equal
    |ind ctor u u' pars pars' fields fields' mib idecl cdecl v T local declared variance
      ci ci' instances count count' typed typed' arguments
    |ind value T typed viewed
    |ind u s s' mib idecl names return_type params indices scrutinee T
      declared singleton empty closed params_count indices_count names_count
      valid bounded typed typed'].
  all: try match goal with
    | r : is_relevant _ _ _ _ |- _ => destruct r as [relevance_sort [relevance_typed [relevance_condition]]]
    | r : is_irrelevant _ _ _ _ |- _ => destruct r as [relevance_sort [relevance_typed [relevance_condition]]]
    end.
  all: cbn [cumulSpec0_size] in ty, cm.
  - eapply conv_Trans; [local_ih ty local|smaller_comparison cm|smaller_comparison cm].
  - eapply conv_Sym. smaller_comparison cm.
  - eapply conv_Refl. smaller_typing ty.
  - eapply conv_Conv; [smaller_comparison cm|smaller_typing ty|smaller_comparison cm].
  - cbn [subst_instance PElimAst.subst_instance_constr].
    rw PCUICUnivSubstitutionConv.subst_instance_univ_two.
    eapply conv_Ind.
    + local_ih ty local.
    + exact declared.
    + eapply consistent_universe_instance; eassumption.
    + eapply consistent_universe_instance; eassumption.
    + eapply eq_instance_universe_instance; eassumption.
    + rw -subst_instance_closed_ind_telescope. apply subst_instance_compared_context.
      eapply cumul_ctx_inst_conj_bounded with (proof := arguments)
        (P := fun Γ t u T => result_comparison Γ t u T).
      * intros ? ? ? ? c smaller. exact (cm _ _ _ _ c smaller).
      * solve_size_bound.
  - exfalso. eapply no_constructor; eassumption.
  - cbn [subst_instance PElimAst.subst_instance_constr].
    rw PCUICUnivSubstitutionConv.subst_instance_univ_super.
    eapply conv_Sort.
    + local_ih ty local.
    + eapply wf_sort_universe_instance; eassumption.
    + eapply wf_sort_universe_instance; eassumption.
    + eapply eq_sort_universe_instance; eassumption.
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_compose.
    eapply conv_Const.
    + local_ih ty local.
    + exact declared.
    + eapply consistent_universe_instance; eassumption.
    + eapply consistent_universe_instance; eassumption.
    + eapply eq_instance_universe_instance; eassumption.
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_subst.
    eapply conv_App; try exact names;
      try solve [eapply eq_sort_universe_instance; eassumption
                |eapply wf_sort_universe_instance; eassumption
                |sorting_ih ty binder|smaller_comparison cm|smaller_extended_comparison cm].
  - cbn [subst_instance PElimAst.subst_instance_constr].
    eapply conv_Lambda; try exact names;
      try solve [eapply eq_sort_universe_instance; eassumption
                |eapply wf_sort_universe_instance; eassumption
                |sorting_ih ty binder|smaller_comparison cm|smaller_extended_comparison cm].
  - cbn [subst_instance PElimAst.subst_instance_constr].
    rw PCUICUnivSubst.product_subst_instance.
    eapply conv_Prod; try exact names;
      try solve [eapply eq_sort_universe_instance; eassumption
                |eapply wf_sort_universe_instance; eassumption
                |sorting_ih ty binder|smaller_comparison cm|smaller_extended_comparison cm].
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_subst.
    eapply conv_LetIn; try exact names;
      try solve [eapply eq_sort_universe_instance; eassumption
                |eapply wf_sort_universe_instance; eassumption
                |sorting_ih ty binder|smaller_comparison cm|smaller_extended_comparison cm].
  - exfalso. eapply no_constructor; exact (proj1 declared).
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw subst_instance_primitive_type.
    eapply conv_Prim.
    + local_ih ty local.
    + destruct primitive as [tag value]. destruct value; exact registered.
    + exact declared.
    + destruct primitive as [tag value]. destruct value; exact invariant.
    + apply subst_instance_primitive_hypotheses.
      eapply primitive_typing_hyps_conj_bounded
        with (P := fun _ Γ t T => result_typing Γ t T) (proof := payload).
      * exact (ty _).
      * solve_size_bound.
    + apply subst_instance_primitive_hypotheses.
      eapply primitive_typing_hyps_conj_bounded
        with (P := fun _ Γ t T => result_typing Γ t T) (proof := payload').
      * exact (ty _).
      * solve_size_bound.
    + apply subst_instance_compared_primitives.
      eapply cumul_prims_conj_bounded with (proof := compared)
        (P := fun Γ t u T => result_comparison Γ t u T).
      * intros ? ? ? ? c smaller. exact (cm _ _ _ _ c smaller).
      * solve_size_bound.
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw !subst_instance_subst.
    eapply conv_beta.
    + sorting_ih ty binder.
    + smaller_extended_typing ty.
    + smaller_extended_typing ty.
    + smaller_typing ty.
    + smaller_typing ty.
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw !subst_instance_subst.
    eapply conv_zeta.
    + sorting_ih ty binder.
    + smaller_extended_typing ty.
    + smaller_extended_typing ty.
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw !subst_instance_lift.
    change (subst_instance instance declaration.(decl_type)) with
      (decl_type (subst_instance instance declaration)).
    eapply conv_rel.
    + local_ih ty local.
    + change (nth_error (map (subst_instance instance) Γ) i =
        Some (subst_instance instance declaration)). now rw nth_error_map selected.
    + destruct declaration as [na [b|] A s]; cbn in has_value; [now injection has_value as <-|discriminate].
  - cbn [subst_instance PElimAst.subst_instance_constr]. rw !subst_instance_compose.
    eapply conv_delta; [exact declared| |exact has_body].
    pose proof (ty _ _ _ typed ltac:(solve_size_bound)) as typed'.
    cbn in typed'; now rw subst_instance_compose in typed'.
  - exfalso. eapply no_constructor; exact (proj1 declared).
  - rw !subst_instance_mkApps. cbn [map subst_instance PElimAst.subst_instance_constr].
    eapply conv_quot_lift with
      (m1 := subst_instance instance m1) (m2 := subst_instance instance m2)
      (m3 := subst_instance instance m3) (Tq := subst_instance instance Tq);
      try eassumption.
    + cbn. rw payload. exact (subst_instance_mkApps instance (tConst mk u') [m1; m2; m3]).
    + cbn. now rw payload_arg.
    + destruct m3 as [na sA sB A B arg]; cbn in *. destruct sB; exact nonprop.
    + smaller_typing ty.
    + exists (subst_instance_sort instance relevance_sort). split.
      * smaller_typing ty.
      * constructor. now apply relevance_subst.
    + pose proof (ty _ _ _ left_typed ltac:(solve_size_bound)) as typed'.
      rw subst_instance_mkApps in typed'. exact typed'.
    + pose proof (ty _ _ _ right_typed ltac:(solve_size_bound)) as typed'.
      rw subst_instance_mkApps in typed'. exact typed'.
  - rw !subst_instance_mkApps. cbn [map subst_instance PElimAst.subst_instance_constr].
    eapply conv_quot_ind with
      (m1 := subst_instance instance m1) (m2 := subst_instance instance m2)
      (m3 := subst_instance instance m3) (Tq := subst_instance instance Tq);
      try eassumption.
    + cbn. rw payload. exact (subst_instance_mkApps instance (tConst mk u') [m1; m2; m3]).
    + cbn. now rw payload_arg.
    + smaller_typing ty.
    + exists (subst_instance_sort instance relevance_sort). split.
      * smaller_typing ty.
      * constructor. now apply relevance_subst.
    + pose proof (ty _ _ _ left_typed ltac:(solve_size_bound)) as typed'.
      rw subst_instance_mkApps in typed'. exact typed'.
    + pose proof (ty _ _ _ right_typed ltac:(solve_size_bound)) as typed'.
      rw subst_instance_mkApps in typed'. exact typed'.
  - eapply conv_PI.
    + smaller_typing ty.
    + smaller_typing ty.
    + exists (subst_instance_sort instance relevance_sort). split.
      * smaller_typing ty.
      * constructor. now apply relevance_subst.
  - cbn [subst_instance PElimAst.subst_instance_constr]. eapply conv_η_fun.
    + sorting_ih ty binder.
    + smaller_extended_typing ty.
    + smaller_typing ty.
    + smaller_typing ty.
    + pose proof (cm _ _ _ _ compared ltac:(solve_size_bound)) as compared'.
      rw subst_instance_context_cons in compared'.
      cbn [subst_instance PElimAst.subst_instance_constr] in compared'.
      now rw !subst_instance_lift in compared'.
  - exfalso. eapply no_constructor; eassumption.
  - cbn [subst_instance PElimAst.subst_instance_constr]. eapply conv_Elim.
    + smaller_typing ty.
    + smaller_typing ty.
    + eapply eq_instance_universe_instance; eassumption.
    + eapply eq_sort_universe_instance; eassumption.
  - exfalso. eapply no_constructor; eassumption.
  - cbn [subst_instance PElimAst.subst_instance_constr].
    eapply conv_Raise; [smaller_comparison cm|smaller_typing ty|now apply wf_sort_universe_instance|].
    now apply (compare_sort_universe_instance _ _ _ formed_universes formed_extension valid_instance Cumul).
  - cbn [subst_instance PElimAst.subst_instance_constr] in *.
    eapply conv_Lower; [smaller_comparison cm|smaller_typing ty|now apply wf_sort_universe_instance|].
    now apply (compare_sort_universe_instance _ _ _ formed_universes formed_extension valid_instance Cumul).
  - cbn [subst_instance PElimAst.subst_instance_constr].
    eapply conv_Up.
    1-4: now apply wf_sort_universe_instance.
    1-2: now eapply (compare_sort_universe_instance _ _ _ formed_universes formed_extension valid_instance Conv).
    1-2: now eapply (compare_sort_universe_instance _ _ _ formed_universes formed_extension valid_instance Cumul).
    smaller_comparison cm.
  - cbn [subst_instance PElimAst.subst_instance_constr].
    eapply conv_up_refl; [smaller_typing ty|now apply wf_sort_universe_instance|].
    now eapply (compare_sort_universe_instance _ _ _ formed_universes formed_extension valid_instance Conv).
  - cbn [subst_instance PElimAst.subst_instance_constr].
    eapply conv_up_up; [smaller_typing ty|now apply wf_sort_universe_instance|now apply wf_sort_universe_instance|..].
    all: now eapply (compare_sort_universe_instance _ _ _ formed_universes formed_extension valid_instance Cumul).
  - cbn [subst_instance PElimAst.subst_instance_constr].
    rw PCUICUnivSubst.product_subst_instance.
    eapply conv_up_Prod.
    + sorting_ih ty binder.
    + smaller_extended_typing ty.
    + now apply wf_sort_universe_instance.
    + rw -PCUICUnivSubst.product_subst_instance.
      now eapply (compare_sort_universe_instance _ _ _ formed_universes formed_extension valid_instance Cumul).
  - cbn [subst_instance PElimAst.subst_instance_constr].
    rw !PCUICUnivSubst.product_subst_instance.
    eapply conv_up_dom.
    + sorting_ih ty binder.
    + smaller_extended_typing ty.
    + pose proof (ty _ _ _ sorted' ltac:(solve_size_bound)) as moved.
      rw subst_instance_context_cons in moved. exact moved.
    + now apply wf_sort_universe_instance.
    + rw -PCUICUnivSubst.product_subst_instance. now apply wf_sort_universe_instance.
    + now eapply (compare_sort_universe_instance _ _ _ formed_universes formed_extension valid_instance Cumul).
  - rewrite subst_instance_arity_up.
    cbn [subst_instance PElimAst.subst_instance_constr].
    eapply conv_UpA.
    + pose proof (ty _ _ _ typed ltac:(solve_size_bound)) as moved.
      now rewrite subst_instance_arity_up in moved.
    + pose proof (ty _ _ _ typed' ltac:(solve_size_bound)) as moved.
      now rewrite subst_instance_arity_up in moved.
    + smaller_comparison cm.
    + now eapply (compare_sort_universe_instance _ _ _ formed_universes formed_extension valid_instance Conv).
    + smaller_comparison cm.
  - rewrite subst_instance_up_at.
    cbn [subst_instance PElimAst.subst_instance_constr].
    rw !subst_instance_subst.
    eapply conv_upA_beta.
    + sorting_ih ty binder.
    + smaller_extended_typing ty.
    + smaller_typing ty.
    + eapply subst_instance_arity_concl; exact concl.
    + smaller_typing ty.
    + pose proof (ty _ _ _ reduct ltac:(solve_size_bound)) as moved.
      rw subst_instance_up_at in moved.
      cbn [subst_instance PElimAst.subst_instance_constr] in moved.
      now rw !subst_instance_subst in moved.
  - cbn [subst_instance PElimAst.subst_instance_constr].
    rw PCUICUnivSubstitutionConv.subst_instance_univ_two.
    eapply conv_up_Ind.
    + local_ih ty local.
    + exact declared.
    + exact variance.
    + exact movable.
    + eapply consistent_universe_instance; eassumption.
    + eapply consistent_universe_instance; eassumption.
    + now apply eq_variance_universe_instance.
    + rw -subst_instance_closed_ind_telescope. apply subst_instance_open_context.
      eapply ctx_inst_conj_bounded with (P := fun _ Γ t T => result_typing Γ t T) (proof := inst);
        [exact (ty _)|solve_size_bound].
    + rw -subst_instance_closed_ind_telescope. apply subst_instance_open_context.
      eapply ctx_inst_conj_bounded with (P := fun _ Γ t T => result_typing Γ t T) (proof := inst');
        [exact (ty _)|solve_size_bound].
    + apply All2_map. eapply All2_impl; [exact shapes|].
      intros x y []; cbn; constructor.
    + now apply wf_sort_universe_instance.
    + pose proof (compare_sort_universe_instance _ _ _ formed_universes formed_extension
        valid_instance Cumul _ _ bounded) as moved.
      change ((ind_sort idecl)@[u]) with (subst_instance_sort u (ind_sort idecl)) in moved.
      now rw PCUICUnivSubstitutionConv.subst_instance_univ_two in moved.
    + pose proof (compare_sort_universe_instance _ _ _ formed_universes formed_extension
        valid_instance Conv _ _ equal) as moved.
      change ((ind_sort idecl)@[u']) with (subst_instance_sort u' (ind_sort idecl)) in moved.
      now rw PCUICUnivSubstitutionConv.subst_instance_univ_two in moved.
  - exfalso. eapply no_constructor; eassumption.
  - rewrite instance_nat_literal_view. eapply conv_nat_view.
    + smaller_typing ty.
    + pose proof (ty _ _ _ viewed ltac:(solve_size_bound)) as moved.
      now rewrite instance_nat_literal_view in moved.
  - rewrite !subst_instance_empty_case_application.
    eapply conv_eliminator_motive_up; try eassumption.
    + now rewrite length_map.
    + now rewrite length_map.
    + rewrite <- motive_arguments_universes, subst_instance_length. assumption.
    + eapply wf_sort_universe_instance; eassumption.
    + exact (compare_sort_universe_instance Σ target instance formed_universes formed_extension
        valid_instance Cumul _ _ bounded).
    + pose proof (ty _ _ _ typed ltac:(solve_size_bound)) as moved.
      now rewrite subst_instance_empty_case_application in moved.
    + pose proof (ty _ _ _ typed' ltac:(solve_size_bound)) as moved.
      now rewrite subst_instance_empty_case_application in moved.
Qed.

(** Universe substitution changes the local judgment and the extension of
    the fixed global environment. The only extra obligation furnished by the
    constructor-free calculus is the naturality of its eliminator type. *)
Theorem typing_comparison_universe_instance :
  (forall Γ t T, typing Σ Γ t T -> result_typing Γ t T) ×
  (forall Γ t u T, compare Σ Γ t u T -> result_comparison Γ t u T).
Proof.
  apply (typing_cumulSpec0_size_ind scheme Σ
    (fun Γ t T => result_typing Γ t T) (fun Γ t u T => result_comparison Γ t u T)).
  - intros Γ t T derivation ty cm.
    apply (typing_universe_instance_step Σ _ _ _ derivation eq_refl ty cm).
  - apply comparison_universe_instance_step.
Qed.

(** Instantiate any typing judgment in the constructor-free calculus. *)
Lemma typing_universe_instance Γ t T :
  typing Σ Γ t T -> result_typing Γ t T.
Proof. exact (typing_comparison_universe_instance.1 Γ t T). Qed.

End UniverseTyping.
