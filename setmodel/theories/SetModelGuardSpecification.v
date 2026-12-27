(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets SupportedSpec ModelFixType.

(** * Guards for the set model

    A guard proof uses the interpretation of the environment and the
    soundness of the premises of the typing rule. *)

Module SetModelGuardSpecification (Import Z : IZFU).
Include ModelFixType.ModelFixType Z.
Import L.

(** ** Facts about the environment *)

(** The semantic information available both for completed declarations and
    while checking constructors against temporary arities. *)
Record guard_environment_facts {cf : checker_flags} (Σ : global_env_ext) (g : genv) : Type := {
  ge_ok : genv_ok g;
  (** A fixpoint signature may unfold a global definition even when the
      recursive context has no satisfying valuation. Supply the same
      constant interpretation used by the typing and conversion proofs. *)
  ge_constants : const_interp Σ g;
  ge_ctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args;
  ge_closed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl;
  (** The constructor telescopes are small in the declared sort.
      Together with [ge_ind] this gives [ind_sem_sorted] even before
      we have any values for the recursive variables. *)
  ge_small : forall ind mdecl idecl k cdecl u v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    tsmall g (subst_instance_valuation u v) (lvl (subst_instance_valuation u v) idecl.(ind_sort))
      (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv);
  ge_branch : forall ind k mdecl idecl u v pv iv cv, declared_inductive Σ ind mdecl idecl ->
    forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
    g.(g_branch) ind k u v pv iv cv ≡ branch_sem g mdecl idecl k u v pv iv cv;
  (** Constructing values requires the forward interpretation, even when
      the recursive context has no satisfying valuation. *)
  ge_ind : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    g.(g_ind) ind u v args ≡ ind_sem g mdecl idecl u v args;
  ge_ind_sub : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints Σ) -> x ∈ g.(g_ind) ind u v args ->
    pars_fit g mdecl (subst_instance_valuation u v) args ∧ x ∈ ind_sem g mdecl idecl u v args ∧ projs_ok idecl x;
  ge_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  ge_single_args : forall ind mdecl idecl (s : sort) cdecl u v pv iv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u -> satisfies v (global_ext_constraints Σ) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs ->
    cindices g (subst_instance_valuation u v) mdecl cdecl pv bs ≡ iv ->
    bs ≡ prop_fields idecl cdecl iv;
  ge_single_args_at : forall ind mdecl idecl (s : sort) cdecl v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ.1, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    Box (bs ≡ prop_fields idecl cdecl (cindices g v mdecl cdecl pv bs));
  ge_uniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m';
  ge_rec : forall kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl -> check_recursivity_kind (lookup_env Σ) kn Finite ->
    satisfies v (global_ext_constraints Σ) ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step g kn mdecl u v P ->
    forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x;
  ge_recinst : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl;
  (** The indices of a value of a declared inductive type are in its
      telescope of indices, which is well-scoped. *)
  ge_idxsem : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> consistent_instance_ext Σ mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints Σ) -> x ∈ g.(g_ind) ind u v args ->
    tsat g (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
      (penv g (subst_instance_valuation u v) mdecl (firstn mdecl.(ind_npars) args)) (skipn mdecl.(ind_npars) args);
  ge_idxcl : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  ge_cidx : forall ind mdecl idecl k cdecl v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ.1, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    Box (tsat g v (List.rev idecl.(ind_indices))
           (penv g v mdecl pv) (cindices g v mdecl cdecl pv bs))
}.

Definition guard_solutions {cf : checker_flags} (Σ : global_env_ext) (g : genv)
    (other : GuardChecker) : Type :=
  forall Γ mfix, @fix_prems cf other Σ g Γ mfix ->
    Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
      exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix)))).

(** Global definitions must belong to the fragment interpreted by the
    model, including bodies which may be unfolded during conversion.
    [ge_replay] lets us interpret an independent derivation under a
    different guard. The caller must supply that guard's solutions and
    its exclusion of cofixpoints. In particular this gives no solutions
    for the guard currently being verified. *)
Record guard_environment {cf : checker_flags} (Σ : global_env_ext) (g : genv) : Type := {
  ge_facts :> guard_environment_facts (cf:=cf) Σ g;
  ge_wfm : forall c cb, declared_constant Σ c cb ->
    wfm (declared_name Σ) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name Σ) 0 b;
  ge_replay : forall other, @guard_solutions cf Σ g other ->
    (forall Γ mf, @cofix_prems cf other Σ g Γ mf -> False) ->
    @sound_par cf other Σ g
}.

(** ** Constructor induction *)

(** Constructor induction using the hypotheses supplied for product and let
    spines. Completed models can provide it for every declared block, while
    the staged environment only needs it for completed blocks. *)
Definition spine_induction_at
    (Sp : global_env -> universes_decl -> valuation -> Prop)
    (Σ : global_env) (g : genv) (eligible : kername -> mutual_inductive_body -> Prop) : Type :=
  forall kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl -> eligible kn mdecl -> forall φ, Sp Σ φ v ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step_with_spines g kn mdecl u v P ->
    forall j args x, x ∈ g.(g_ind) (mkInd kn j) u v args -> Box (P j args x).

(** The plain model presents recursive fields as products and lets ending
    in the block. The eliminator proof uses this to read their semantic
    induction hypotheses from the constructor telescope. *)
Definition plain_constructor_fields kn (mdecl : mutual_inductive_body) : Prop :=
  forall i idecl k cdecl,
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    plain_tel kn cdecl.(cstr_args).

Definition declaration_constructor_fields kn (d : global_decl) : Prop :=
  match d with
  | InductiveDecl mdecl => plain_constructor_fields kn mdecl
  | ConstantDecl _ => True
  end.

Definition environment_constructor_fields (Σ : global_env) : Prop :=
  forall kn mdecl, declared_minductive Σ kn mdecl -> plain_constructor_fields kn mdecl.

Definition spine_induction_when spines Sp Σ g : Type :=
  spines = true ->
  (spine_induction_at Sp Σ g (fun _ _ => True) × environment_constructor_fields Σ)%type.

Definition guard_spine_induction_when spines (Σ : global_env) g : Type :=
  spines = true ->
  (spine_induction_at (fun Σ' φ v => satisfies v (global_ext_constraints (Σ', φ)))
    Σ g (fun _ md => arities_decl md <> md) × environment_constructor_fields Σ)%type.

(** ** Obligations of a guard *)

(** Solve accepted fixpoints relative to the global interpretation in
    use. A model can rule out cofixpoints using all their typing premises. *)
Record semantic_guard_sound_with_induction (cf : checker_flags) (gc : GuardChecker)
    (pc : PositivityCriterion) (spines : bool) : Type := {
  sgs_fix : forall (Σ : global_env_ext) (g : genv),
    @wf pc cf gc Σ.1 -> guard_environment (cf:=cf) Σ g ->
    guard_spine_induction_when spines Σ.1 g ->
    forall Γ mfix, @fix_prems cf gc Σ g Γ mfix ->
      Box (forall v γ, satisfies v (global_ext_constraints Σ) -> sat_ctx g v γ Γ ->
        exS (list ZFSet) (uniqueS (fix_sol #|mfix| (fix_tys g v γ mfix) (fix_bods g v γ mfix))));
  sgs_cofix : forall (Σ : global_env_ext) (g : genv),
    @wf pc cf gc Σ.1 ->
    forall Γ mfix, @cofix_prems cf gc Σ g Γ mfix -> False
}.

(** The plain model supplies induction hypotheses for functional recursive
    fields, including products and lets. A guard may ignore those hypotheses. *)
Definition semantic_guard_sound cf gc pc : Type :=
  semantic_guard_sound_with_induction cf gc pc true.

End SetModelGuardSpecification.
