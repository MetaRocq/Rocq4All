(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PElim Require Import PElimEnvironmentTyping.

Section Formation.
Context {cf : checker_flags} {positivity : PElimGlobalMaps.PositivityCriterion}.
Context (judgment : global_env_ext -> context -> judgment_ sort term -> Type).

(** An empty component requires only its arity judgment and metadata checks. *)
Lemma empty_inductive_component Σ kn mib i idecl :
  idecl.(ind_ctors) = [] ->
  idecl.(ind_projs) = [] ->
  idecl.(ind_type) =
    it_mkProd_or_LetIn mib.(ind_params)
      (it_sort_of_prod idecl.(ind_indices) (Sort.super idecl.(ind_sort)))
      (it_mkProd_or_LetIn idecl.(ind_indices) (Sort.super idecl.(ind_sort))
        (tSort idecl.(ind_sort))) ->
  idecl.(ind_type_sort) =
    it_sort_of_prod mib.(ind_params)
      (it_sort_of_prod idecl.(ind_indices) (Sort.super idecl.(ind_sort))) ->
  judgment Σ [] (TypRel idecl.(ind_type) rel_of_Type) ->
  PElimGlobalMaps.check_ind_sorts Σ idecl.(ind_kelim) [] []
    mib.(ind_finite) idecl.(ind_sort) ->
  isSortRel idecl.(ind_sort) idecl.(ind_relevance) ->
  PElimGlobalMaps.on_ind_body judgment Σ kn mib i idecl.
Proof.
  intros constructors projections arity arity_sort typed sorts relevance.
  refine {| PElimGlobalMaps.ind_arity_eq := arity;
    PElimGlobalMaps.ind_type_sort_eq := arity_sort;
    PElimGlobalMaps.onArity := typed;
    PElimGlobalMaps.ind_cunivs := [];
    PElimGlobalMaps.onConstructors := _;
    PElimGlobalMaps.onProjections := _;
    PElimGlobalMaps.ind_sorts := _;
    PElimGlobalMaps.ind_relevance_compat := relevance |}.
  - rw constructors. constructor.
  - rw projections. exact tt.
  - now rw constructors.
Qed.

(** Assemble an empty block from its parameter and component certificates. *)
Lemma empty_inductive_block Σ kn mib :
  PElimGlobalMaps.on_context judgment Σ mib.(ind_params) ->
  context_assumptions mib.(ind_params) = mib.(ind_npars) ->
  pelim_inductive_variance_ok kn mib = true ->
  mib.(ind_npars_rec) <= mib.(ind_npars) ->
  (forall i idecl, nth_error mib.(ind_bodies) i = Some idecl ->
    idecl.(ind_ctors) = [] × idecl.(ind_projs) = [] ×
    (idecl.(ind_type) =
      it_mkProd_or_LetIn mib.(ind_params)
        (it_sort_of_prod idecl.(ind_indices) (Sort.super idecl.(ind_sort)))
        (it_mkProd_or_LetIn idecl.(ind_indices) (Sort.super idecl.(ind_sort))
          (tSort idecl.(ind_sort)))) ×
    (idecl.(ind_type_sort) = it_sort_of_prod mib.(ind_params)
      (it_sort_of_prod idecl.(ind_indices) (Sort.super idecl.(ind_sort)))) ×
    judgment Σ [] (TypRel idecl.(ind_type) rel_of_Type) ×
    PElimGlobalMaps.check_ind_sorts Σ idecl.(ind_kelim) [] []
      mib.(ind_finite) idecl.(ind_sort) ×
    isSortRel idecl.(ind_sort) idecl.(ind_relevance)) ->
  (arities_decl mib = mib) + PElimGlobalMaps.positive_inductive Σ kn mib ->
  PElimGlobalMaps.on_inductive (pc := positivity) judgment Σ kn mib.
Proof.
  intros params npars variance npars_rec components positive.
  refine {| PElimGlobalMaps.onInductives := _;
    PElimGlobalMaps.onParams := params; PElimGlobalMaps.onNpars := npars;
    PElimGlobalMaps.onVariance := variance; PElimGlobalMaps.onNparsRec := npars_rec;
    PElimGlobalMaps.on_inductive_positive := positive |}.
  apply forall_nth_error_Alli. intros i idecl selected.
  destruct (components i idecl selected) as
    [constructors [projections [arity [arity_sort [typed [sorts relevance]]]]]].
  eapply empty_inductive_component; eassumption.
Qed.

End Formation.

(** Empty payloads impose no additional conditions on irrelevant levels. *)
Lemma empty_inductive_variance kn mib :
  variance_universes_ok mib = true ->
  (forall idecl, In idecl mib.(ind_bodies) ->
    idecl.(ind_ctors) = [] /\ idecl.(ind_projs) = []) ->
  pelim_inductive_variance_ok kn mib = true.
Proof.
  intros universe_variance empty.
  unfold pelim_inductive_variance_ok. rw universe_variance. cbn.
  unfold irrelevant_variance_ok.
  destruct mib.(ind_variance) as [variance|]; [|reflexivity].
  apply forallb_forall. intros idecl member.
  destruct (empty idecl member) as [constructors projections].
  unfold irrelevant_variance_ok_body. now rw constructors projections.
Qed.
