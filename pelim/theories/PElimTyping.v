(* Distributed under the terms of the MIT license. *)
(** PElim typing with a choice of induction hypotheses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PElim Require Export PElimCumulativitySpec.
From MetaRocq.PElim Require Import PElimEliminators PElimEliminatorComputation.
From MetaRocq.Common Require Import NatRegistration.
Import PElimEnvTyping PElimLookup.

Reserved Notation "'wf_local' Σ Γ" (at level 9, Σ, Γ at next level).
Reserved Notation "Σ ;;; Γ |- t : T" (at level 50, Γ, t, T at next level).

Inductive literal_self_view (key : kername) : term -> Type :=
| literal_self_head : literal_self_view key (tInd (mkInd key 0) [] [])
| literal_self_up s s' A : literal_self_view key A ->
    literal_self_view key (tUp s s' A).
Arguments literal_self_head key : assert.
Arguments literal_self_up {key} s s' {A} _.

Record literal_constructor_view key (c : constructor_body) : Type := {
 literal_field : context_decl;
 literal_field_arguments : c.(cstr_args) = [literal_field];
 literal_field_body : literal_field.(decl_body) = None;
 literal_field_indices : c.(cstr_indices) = [];
 literal_field_self : literal_self_view key literal_field.(decl_type) }.

Record literal_nat_rule_view key (md : mutual_inductive_body) : Type := {
 literal_rule_body : one_inductive_body;
 literal_rule_zero : constructor_body;
 literal_rule_next : constructor_body;
 literal_rule_body_lookup : nth_error md.(ind_bodies) 0 = Some literal_rule_body;
 literal_rule_header : (md.(ind_finite) <> CoFinite /\ md.(ind_npars) = 0 /\
    md.(ind_params) = [] /\ LiteralMetadata.universe_free md.(ind_universes) /\
    md.(ind_variance) = None /\ literal_rule_body.(ind_indices) = [] /\
    literal_rule_body.(ind_sort) = Sort.type1 /\
    literal_rule_body.(ind_relevance) = Relevant /\
    literal_rule_body.(ind_kelim) <> None /\ literal_rule_body.(ind_projs) = []);
 literal_rule_constructors : literal_rule_body.(ind_ctors) =
   [literal_rule_zero;literal_rule_next];
 literal_rule_zero_empty : (literal_rule_zero.(cstr_args) = [] /\ literal_rule_zero.(cstr_indices) = []);
 literal_rule_next_view : literal_constructor_view key literal_rule_next }.

Inductive typing `{checker_flags}
    (scheme : PElimEliminators.induction_hypothesis_scheme) : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type :=
| type_Rel : forall (Σ : global_env_ext) (Γ : context) n decl,
    wf_local Σ Γ ->
    nth_error Γ n = Some decl ->
    Σ ;;; Γ |- tRel n : lift0 (S n) decl.(decl_type)

| type_Sort : forall (Σ : global_env_ext) (Γ : context) s,
    wf_local Σ Γ ->
    wf_sort Σ s ->
    Σ ;;; Γ |- tSort s : tSort (Sort.super s)

| type_Prod : forall (Σ : global_env_ext) (Γ : context) na A B s1 s2,
    lift_typing (typing scheme) Σ Γ (j_vass_s na A s1) ->
    Σ ;;; Γ ,, vass na s1 A |- B : tSort s2 ->
    Σ ;;; Γ |- tProd na s1 s2 A B : tSort (Sort.sort_of_product s1 s2)

| type_Lambda : forall (Σ : global_env_ext) (Γ : context) na A t B s1 s2,
    lift_typing (typing scheme) Σ Γ (j_vass_s na A s1) ->
    Σ ;;; Γ ,, vass na s1 A |- B : tSort s2 ->
    Σ ;;; Γ ,, vass na s1 A |- t : B ->
    Σ ;;; Γ |- tLambda na s1 s2 A B t : tProd na s1 s2 A B

| type_LetIn : forall (Σ : global_env_ext) (Γ : context) na b B t A s sA,
    lift_typing (typing scheme) Σ Γ (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ->
    Σ ;;; Γ ,, vdef na s b B |- A : tSort sA ->
    Σ ;;; Γ ,, vdef na s b B |- t : A ->
    Σ ;;; Γ |- tLetIn na s b B t A : A{0 := b}

| type_App : forall (Σ : global_env_ext) (Γ : context) t na A B sA sB u,
    lift_typing (typing scheme) Σ Γ (j_vass_s na A sA) ->
    Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
    Σ ;;; Γ |- t : tProd na sA sB A B ->
    Σ ;;; Γ |- u : A ->
    Σ ;;; Γ |- tApp na sA sB A B t u : B{0 := u}

| type_Const : forall (Σ : global_env_ext) (Γ : context) cst u decl,
    wf_local Σ Γ ->
    declared_constant Σ cst decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    Σ ;;; Γ |- tConst cst u : decl.(cst_type)@[u]

| type_Ind : forall (Σ : global_env_ext) (Γ : context) ind u args mdecl idecl,
    wf_local Σ Γ ->
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    ctx_inst (typing scheme Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->

    Σ ;;; Γ |- tInd ind u args : tSort (idecl.(ind_sort)@[u])

| type_Construct : forall (Σ : global_env_ext) (Γ : context) ind i u args mdecl idecl cdecl,
    wf_local Σ Γ ->
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    ctx_inst (typing scheme Σ) Γ args (List.rev (cstr_telescope ind mdecl cdecl u)) ->

    Σ ;;; Γ |- tConstruct ind i u args : cstr_node_type ind mdecl cdecl u args

| type_Elim : forall (Σ : global_env_ext) (Γ : context) ind u s mib idecl T q,
    wf_local Σ Γ ->
    declared_inductive Σ ind mib idecl ->
    consistent_instance_ext Σ mib.(ind_universes) u ->
    wf_sort Σ s ->
    forallb (fun body => is_allowed_ind_elimination body.(ind_kelim) s) mib.(ind_bodies) = true ->
    PElimEliminators.generate_eliminator_type scheme Σ mib ind u s = Some T ->
    Σ ;;; Γ |- T : tSort q ->
    Σ ;;; Γ |- tElim ind u s : T

| type_Proj : forall (Σ : global_env_ext) (Γ : context) p c u mdecl idecl cdecl pdecl args s,
    declared_projection Σ p mdecl idecl cdecl pdecl ->

    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    Σ ;;; Γ |- c : tInd p.(proj_ind) u args ->
    #|args| = ind_npars mdecl ->

    ctx_inst (typing scheme Σ) Γ args
      (List.rev (subst_instance u (ind_params mdecl : context))) ->

    Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->

    eq_sort Σ (subst_instance_sort u pdecl.(proj_sort)) s ->
    Σ ;;; Γ |- tProj p u args s c
        : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]

| type_Prim : forall (Σ : global_env_ext) (Γ : context) p prim_ty cdecl,
    wf_local Σ Γ ->
    primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
    declared_constant Σ prim_ty cdecl ->
    primitive_invariants (prim_val_tag p) cdecl ->
    primitive_typing_hyps (typing scheme) Σ Γ p ->
    Σ ;;; Γ |- tPrim p : prim_type p prim_ty

| type_Conv : forall (Σ : global_env_ext) (Γ : context) t A B s,
    Σ ;;; Γ |- t : A ->
    Σ ;;; Γ |- B : tSort s ->
    convSpec0 scheme (typing scheme) Σ Γ A B (tSort s) ->
    Σ ;;; Γ |- t : B

(** Explicit universe lifts (TO_REVIEW 1.12).  [tUp s s' A] is the code
    [A : tSort s] read as a code of [tSort s'].  [leq_sort] relates SProp to
    SProp, Prop to Prop and Type to Type only, so a lift never changes a
    type's relevance.  The three rules come after [type_Conv] so that proofs
    by induction keep their case order. *)
| type_Up : forall Σ Γ A s s',
    Σ ;;; Γ |- A : tSort s ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ |- tUp s s' A : tSort s'

(* Tarski coherence [El (tUp s s' A) = El A], as two rules that move a term
   between the two types without changing it.  [type_Conv] stays conversion
   only; "types equal up to lifts" is the closure of the three rules. *)
| type_Raise : forall Σ Γ t A s s',
    Σ ;;; Γ |- t : A ->
    Σ ;;; Γ |- A : tSort s ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ |- t : tUp s s' A

| type_Lower : forall Σ Γ t A s s',
    Σ ;;; Γ |- t : tUp s s' A ->
    Σ ;;; Γ |- A : tSort s ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ |- t : A

(** The arity lift (TO_REVIEW notes 87 and 88).  [tUpA T s' f] is a family
    [f : T] whose arity [T = Π Δ. tSort s] has a first binder, read as a
    family of codes of [tSort s'].  Its type [arity_up T s'] replaces the
    conclusion; [tUp] is the case of an empty telescope.  The second premise
    sorts the stored arity, so that congruences under a substitution have an
    induction hypothesis for the annotation; the last one types the raised
    arity, so that validity needs no induction on [T].  The side condition
    [arity_relevant] compares the stored codomain sorts of the arity with the
    ones [arity_up] recomputes: none is propositional (TO_REVIEW note 112). *)
| type_UpA : forall Σ Γ na sA sB A B s s' sT sU f,
    Σ ;;; Γ |- f : tProd na sA sB A B ->
    Σ ;;; Γ |- tProd na sA sB A B : tSort sT ->
    arity_concl B = Some s ->
    arity_relevant (tProd na sA sB A B) ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ;;; Γ |- arity_up (tProd na sA sB A B) s' : tSort sU ->
    Σ ;;; Γ |- tUpA (tProd na sA sB A B) s' f : arity_up (tProd na sA sB A B) s'
(** A literal records its named Nat block. Completed shape evidence is
    required here; requested-name selection belongs to the importer/checker.
    The environment's typing justifies the constructor interpretation. *)
| type_Nat : forall Σ Γ key value md (view : literal_nat_rule_view key md),
    wf_local Σ Γ ->
    declared_minductive Σ key md ->
    Σ ;;; Γ |- tNat (mkInd key 0) value : tInd (mkInd key 0) [] []

where " Σ ;;; Γ |- t : T " := (@typing _ _ Σ Γ t T)
and "'wf_local' Σ Γ " := (All_local_env (lift_typing1 (@typing _ _ Σ)) Γ).

(** Global formation uses exactly the selected public positivity criterion. *)
Definition wf {cf : checker_flags}
    (pc : PElimGlobalMaps.PositivityCriterion)
    (scheme : PElimEliminators.induction_hypothesis_scheme) : global_env -> Type :=
  @PElimGlobalMaps.on_global_env pc
    (lift_typing (typing scheme)).

(** Formation of an environment together with a universe extension. *)
Definition wf_ext {cf : checker_flags}
    (pc : PElimGlobalMaps.PositivityCriterion)
    (scheme : PElimEliminators.induction_hypothesis_scheme) : global_env_ext -> Type :=
  @PElimGlobalMaps.on_global_env_ext pc
    (lift_typing (typing scheme)).
