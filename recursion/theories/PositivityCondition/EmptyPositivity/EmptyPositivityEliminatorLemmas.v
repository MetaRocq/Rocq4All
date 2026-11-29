(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils MROption monad_utils.
From MetaRocq.Common Require Import Environment BasicAst Universes.
From MetaRocq.PElim Require Import PElimEnvironmentTyping PElimEliminators.
From MetaRocq.Recursion.PositivityCondition.EmptyPositivity Require Import
  EmptyPositivity EmptyPositivityEliminators.

Import PElimEnvironment PElimLookup.

(** Neither an arities view nor a completed block certified by EmptyPositivity
    has constructors. *)
Lemma formed_block_empty_constructors P Σ kn mib :
  PElimGlobalMaps.on_inductive (pc := pelim_empty_positivity_criterion) P Σ kn mib ->
  All (fun component => component.(ind_ctors) = []) mib.(ind_bodies).
Proof.
  intro formed. destruct (PElimGlobalMaps.on_inductive_positive formed) as [arities | [empty]].
  - rewrite <- arities. cbn. induction (ind_bodies mib); constructor; assumption || reflexivity.
  - unfold pelim_empty_positivity_checker, singleton_constructor_free in empty.
    destruct (ind_bodies mib) as [|component [|other rest]]; try discriminate.
    destruct (ind_ctors component) eqn:ctors; [|discriminate].
    constructor; [exact ctors|constructor].
Qed.

Lemma formed_component_empty P Σ kn mib i idecl :
  PElimGlobalMaps.on_inductive (pc := pelim_empty_positivity_criterion) P Σ kn mib ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  idecl.(ind_ctors) = [].
Proof.
  intros formed selected.
  exact (All_nth_error _ _ _ _ _ (formed_block_empty_constructors _ _ _ _ formed) selected).
Qed.

(** Empty components cannot have primitive record projections. *)
Lemma formed_component_no_projections P Σ kn mib i idecl :
  PElimGlobalMaps.on_ind_body P Σ kn mib i idecl ->
  idecl.(ind_ctors) = [] ->
  idecl.(ind_projs) = [].
Proof.
  intros formed constructors.
  pose proof (PElimGlobalMaps.onProjections formed) as projections.
  rewrite constructors in projections.
  destruct idecl.(ind_projs); [reflexivity|].
  destruct projections.
Qed.

Lemma formed_block_empty_components P Σ kn mib :
  PElimGlobalMaps.on_inductive (pc := pelim_empty_positivity_criterion) P Σ kn mib ->
  All (fun component => (component.(ind_ctors) = []) × (component.(ind_projs) = []))
    mib.(ind_bodies).
Proof.
  intro formed. apply forall_nth_error_All.
  intros n component selected.
  pose proof (formed_component_empty _ _ _ _ _ _ formed selected) as constructors.
  split; [exact constructors|].
  eapply formed_component_no_projections; [|exact constructors].
  exact (Alli_nth_error _ _ _ _ _ _ (PElimGlobalMaps.onInductives formed) selected).
Qed.

(** An eliminable component cannot be an unfinished arity. *)
Lemma formed_eliminable_component_singleton P Σ kn mib i idecl :
  PElimGlobalMaps.on_inductive (pc := pelim_empty_positivity_criterion) P Σ kn mib ->
  nth_error mib.(ind_bodies) i = Some idecl ->
  idecl.(ind_kelim) <> None ->
  mib.(ind_bodies) = [idecl].
Proof.
  intros formed selected completed.
  destruct (PElimGlobalMaps.on_inductive_positive formed) as [arities | [empty]].
  - rewrite <- arities in selected. cbn in selected.
    rewrite nth_error_map in selected.
    destruct (nth_error mib.(ind_bodies) i); [|discriminate].
    injection selected as <-. contradiction (completed eq_refl).
  - unfold pelim_empty_positivity_checker, singleton_constructor_free in empty.
    destruct (ind_bodies mib) as [|component [|other rest]]; try discriminate.
    destruct i as [|i].
    + now injection selected as ->.
    + cbn in selected. now rewrite nth_error_nil in selected.
Qed.

Section SharedEmptyLayout.

(** On the constructor-free fragment, the native layout has no method
    binders and coincides with the dependent signature used for translation. *)
Lemma native_empty_eliminator_signature Σ mib ind idecl u s :
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  (match mib.(ind_finite) with CoFinite => false | _ => true end) = true ->
  All (fun component => component.(ind_ctors) = []) mib.(ind_bodies) ->
  PElimEliminators.eliminator_signature empty_positivity_induction_hypotheses
    Σ mib ind u s =
  Some (PElimEmptySignature.eliminator_context ind mib idecl u s,
    PElimEmptySignature.result_type ind mib idecl u s).
Proof.
  intros selected finite empty.
  assert (all_uniform :
    PElimEliminators.count_uniform_parameters ind.(inductive_mind) mib =
      context_assumptions mib.(ind_params)).
  { clear selected finite. unfold PElimEliminators.count_uniform_parameters.
    generalize (context_assumptions mib.(ind_params)).
    generalize (PElimEliminators.parameter_references (List.rev mib.(ind_params)) 0 []).
    generalize #|mib.(ind_bodies)|.
    induction empty as [|component components constructors empty IH];
      intros components_count references params_count; cbn; [reflexivity|].
    rw constructors. cbn. apply IH. }
  assert (no_methods : PElimEliminators.constructors mib = []).
  { clear selected finite. unfold PElimEliminators.constructors.
    change (concat (mapi_rec (fun i component =>
      mapi (fun j constructor => (i, j, constructor)) component.(ind_ctors))
      mib.(ind_bodies) 0) = []).
    enough (forall position, concat (mapi_rec (fun i component =>
      mapi (fun j constructor => (i, j, constructor)) component.(ind_ctors))
      mib.(ind_bodies) position) = []) by apply H.
    induction empty as [|component components constructors empty IH];
      intros position; cbn; [reflexivity|].
    rw constructors. cbn. apply IH. }
  assert (arguments : forall component body,
    PElimEliminators.argument_context ind.(inductive_mind) u component body
      (subst_instance u mib.(ind_params)) [] =
    PElimEmptySignature.argument_context (mkInd ind.(inductive_mind) component) mib body u).
  { intros component body.
    unfold PElimEliminators.argument_context, PElimEmptySignature.argument_context,
      PElimEliminators.get_indices. cbn. now rw app_nil_r. }
  assert (predicates :
    PElimEliminators.make_pred_context ind.(inductive_mind) u mib s
      (subst_instance u mib.(ind_params)) [] =
    PElimEmptySignature.motive_context ind mib u s).
  { unfold PElimEliminators.make_pred_context, PElimEmptySignature.motive_context.
    f_equal. apply mapi_ext. intros component body. now rw arguments. }
  unfold PElimEliminators.eliminator_signature.
  destruct mib.(ind_finite); try discriminate;
    cbn [bind option_monad]; rw selected all_uniform;
    unfold PElimEliminators.get_params_sep;
    rw context_assumptions_subst_instance Nat.eqb_refl predicates no_methods;
    cbn [bind option_monad PElimEliminators.make_ctor_context];
    rw arguments;
    destruct ind as [kn component]; cbn in *;
    unfold PElimEliminators.eliminator_context, PElimEliminators.eliminator_result_type,
      PElimEmptySignature.eliminator_context, PElimEmptySignature.result_type,
      PElimEmptySignature.apply_motive;
    reflexivity.
Qed.

(** Empty blocks keep the same generated type after selecting the native scheme. *)
Lemma native_empty_eliminator_type Σ mib ind idecl u s :
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some idecl ->
  (match mib.(ind_finite) with CoFinite => false | _ => true end) = true ->
  All (fun component => component.(ind_ctors) = []) mib.(ind_bodies) ->
  PElimEliminators.generate_eliminator_type empty_positivity_induction_hypotheses
    Σ mib ind u s = Some (PElimEmptySignature.eliminator_type ind mib idecl u s).
Proof.
  intros selected finite empty.
  unfold PElimEliminators.generate_eliminator_type.
  now rw (native_empty_eliminator_signature Σ mib ind idecl u s selected finite empty).
Qed.

End SharedEmptyLayout.

Section EmptyDeclarations.
Context {P} (Σ : global_env)
  (formed : PElimGlobalMaps.on_global_env (pc := pelim_empty_positivity_criterion) P Σ).

Local Lemma empty_positivity_declared_formed kn mib :
  declared_minductive Σ kn mib ->
  ∑ prefix, PElimGlobalMaps.on_inductive (pc := pelim_empty_positivity_criterion)
    P prefix kn mib.
Proof.
  intro declared.
  apply (lookup_global_Some_iff_In_NoDup _ _ _) in declared.
  2: { eapply PElimGlobalMaps.NoDup_on_global_decls. exact formed.2. }
  destruct (PElimGlobalMaps.lookup_on_global_env formed declared)
    as [prefix [_ [_ checked]]].
  exists prefix. exact checked.
Qed.

Lemma empty_positivity_declared_components_empty kn mib :
  declared_minductive Σ kn mib ->
  All (fun component => component.(ind_ctors) = []) mib.(ind_bodies).
Proof.
  intro declared.
  destruct (empty_positivity_declared_formed _ _ declared) as [prefix checked].
  exact (formed_block_empty_constructors _ _ _ _ checked).
Qed.

Lemma empty_positivity_declared_singleton ind mib idecl :
  declared_inductive Σ ind mib idecl ->
  idecl.(ind_kelim) <> None ->
  mib.(ind_bodies) = [idecl].
Proof.
  intros [declared selected] completed.
  destruct (empty_positivity_declared_formed _ _ declared) as [prefix checked].
  eapply formed_eliminable_component_singleton; eassumption.
Qed.

Lemma empty_positivity_no_declared_constructor ind k mib idecl ctor :
  declared_constructor Σ (ind, k) mib idecl ctor -> False.
Proof.
  intros [[declared selected] constructor].
  pose proof (empty_positivity_declared_components_empty _ _ declared) as empty.
  pose proof (All_nth_error _ _ _ _ _ empty selected) as constructors.
  cbn in constructor. rewrite constructors in constructor. now destruct k.
Qed.

Lemma native_empty_eliminator_type_inv ΣE mib ind idecl u s ty :
  declared_inductive Σ ind mib idecl ->
  generate_eliminator_type empty_positivity_induction_hypotheses ΣE mib ind u s = Some ty ->
  ((match mib.(ind_finite) with CoFinite => false | _ => true end) = true) ×
  (ty = PElimEmptySignature.eliminator_type ind mib idecl u s).
Proof.
  intros [declared selected] generated.
  assert (finite : (match mib.(ind_finite) with CoFinite => false | _ => true end) = true).
  { unfold generate_eliminator_type, eliminator_signature in generated.
    destruct mib.(ind_finite); try reflexivity. discriminate generated. }
  split; [exact finite|].
  pose proof (empty_positivity_declared_components_empty _ _ declared) as empty.
  rw (native_empty_eliminator_type ΣE mib ind idecl u s selected finite empty)
    in generated.
  now injection generated as <-.
Qed.

End EmptyDeclarations.
