(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas
  ModelTelescope ModelInductive.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require ModelEnvironment.
From MetaRocq.Recursion.Specification Require Export RecursionHelpers.
Import PCUICEnvironment.

(** No constructor argument or index mentions the block. *)
Definition variant_ctor (kn : kername) (cdecl : constructor_body) : Prop :=
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) /\
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Definition variant_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl => Forall (variant_ctor kn) idecl.(ind_ctors)) mdecl.(ind_bodies).

(** All types propositions, possibly recursive; no [let] of a constructor
    mentions the block. *)
Definition prop_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

(** Constructor arguments [T], outermost first, [recs] the de Bruijn indices
    of the earlier recursive ones: an argument mentioning the block is
    recursive, and later fields cannot depend on earlier recursive fields.
    This independence is used to bound the constructor interpretation
    in the declared universe. *)
Fixpoint rec_args_ok (kn : kername) (recs : list nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    forallb (fun i => noccur_between i 1 d.(decl_type) &&
                      option_default (noccur_between i 1) d.(decl_body) true) recs &&
    let isrec := match d.(decl_body) with
                 | None => negb (no_ind_occ kn d.(decl_type))
                 | Some _ => false
                 end in
    rec_args_ok kn (if isrec then 0 :: map S recs else map S recs) T
  end.

(** All types in [Type], in any universes; recursive arguments as in
    [rec_args_ok]; no [let] of a constructor mentions the block. *)
Definition rel_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) = false /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args) /\
                         rec_args_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition supported_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  variant_decl kn mdecl \/ prop_block kn mdecl \/ rel_block kn mdecl.

(** A strict proposition with a non-propositional elimination has only
    proofs as fields. *)
Definition sprop_elim_proofs (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl => idecl.(ind_sort) = sSProp ->
      forall s, Sort.is_propositional s = false -> is_allowed_ind_elimination idecl.(ind_kelim) s ->
      Forall (fun cdecl => constructor_fields_are_proofs cdecl) idecl.(ind_ctors))
    mdecl.(ind_bodies).

(** The explicit scope of the current model's inductive interpretation. *)
Definition model_inductive_restrictions (Σ : global_env) : Type :=
  All (fun d => match d.2 with
    | InductiveDecl mib => (supported_decl d.1 mib /\ sprop_elim_proofs mib)%type
    | ConstantDecl _ => True
    end) Σ.(declarations).

Lemma model_inductive_restrictions_tail univs retro kn d rest :
  model_inductive_restrictions (mk_global_env univs ((kn, d) :: rest) retro) ->
  model_inductive_restrictions (mk_global_env univs rest retro).
Proof. intros restrictions. inversion restrictions. assumption. Qed.

(** Semantic laws required of an inductive interpretation. *)
Module PositivityModelSemantics (Import Z : IZFU) (C : ChoiceOp Z).
Module Environment := ModelEnvironment.ModelEnvironment Z C.
Include ModelInductive.ModelInductive Z.
Import L.

(** Constructor and scope laws used by both the guard proof and the
    interpretation of completed declarations. An arity under construction
    has no constructors or elimination permissions. *)
Record guard_inductive_laws {cf : checker_flags} (Σ : global_env) (g : genv) : Type := {
  (** Membership recovers valid parameters, the indexed carrier and projection laws. *)
  ind_env_sub :
    forall ind mdecl idecl u v args x,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    x ∈ g.(g_ind) ind u v args ->
    (** Conclusion *)
    Box (pars_fit g mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem g mdecl idecl u v args ∧ projs_ok idecl x);

  (** Constructor operations agree with the constructor interpretation. *)
  ind_env_ctor :
    forall ind k mdecl idecl u v args,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    (** Conclusion *)
    Box (g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args);

  (** Branch operations recover the constructor fields used by case analysis. *)
  ind_env_branch :
    forall ind k mdecl idecl u v pv cv,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    (** Conclusion *)
    Box (g.(g_branch) ind k u v pv cv ≡
         branch_sem g mdecl idecl k u v pv cv);

  (** Inductive arities and constructors mention only declared global names. *)
  ind_env_closed :
    forall ind mdecl idecl,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    (** Conclusion *)
    ind_closed (declared_name Σ) mdecl idecl;

  (** Elimination from a proposition into an informative sort permits at most one
      constructor. *)
  ind_env_single_ctors :
    forall ind mdecl idecl (s : sort) k cdecl,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) ->
    Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    (** Conclusion *)
    k = 0;

  (** Fields of that constructor denote the empty set, as required for proof erasure. *)
  ind_env_single_args :
    forall ind mdecl idecl (s : sort) cdecl v pv bs,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) ->
    Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    (** Conclusion *)
    Box (all_in (fun x => x ≡ ∅) bs);

  (** Index telescopes mention only declared global names and the block parameters. *)
  ind_env_idxcl :
    forall ind mdecl idecl,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    (** Conclusion *)
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));

  (** Interpreted constructor indices satisfy the inductive index telescope. *)
  ind_env_cidx :
    forall ind mdecl idecl k cdecl v pv bs,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    (** Conclusion *)
    Box (tsat g v (List.rev idecl.(ind_indices))
           (penv g v mdecl pv) (cindices g v mdecl cdecl pv bs))
}.

(** During inductive construction, the guard may use constructor induction
    on a completed block. The lifting is selected by the inductive model. *)
Record guard_environment {cf : checker_flags}
    (operations : InductiveModelOperations) (Σ : global_env) (g : genv) : Type := {
  guard_env_laws : guard_inductive_laws Σ g;

  (** Induction holds when each constructor preserves [P], using the supplied recursive
      hypotheses. *)
  guard_env_rec :
    forall kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    (** Hypotheses *)
    declared_minductive Σ kn mdecl ->
    All (fun component => component.(ind_kelim) <> None) mdecl.(ind_bodies) ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    constructor_induction_step operations.(inductive_hypotheses) g kn mdecl u v P ->
    (** Conclusion *)
    forall j a x,
    x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
    Box (P j a x)
}.

(** Additional laws provided by the completed inductive interpretation. *)
Record inductive_environment {cf : checker_flags}
    (operations : InductiveModelOperations) (Σ : global_env) (g : genv) : Type := {
  ind_env_guard_laws : guard_inductive_laws Σ g;

  (** The inductive carrier consists of constructor values at the supplied indices. *)
  ind_env_ind :
    forall φ ind mdecl idecl u v args,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    (** Conclusion *)
    Box (g.(g_ind) ind u v args ≡
         ind_sem g mdecl idecl u v args);

  (** When [ind_informative] fails, the carrier still belongs to its declared sort. *)
  ind_env_empty :
    forall ind mdecl idecl u v args,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    (** Conclusion *)
    Box (g.(g_ind) ind u v args ∈
         interp_sort v (subst_instance_sort u idecl.(ind_sort)));

  (** An inductive type without constructors has no semantic inhabitants. *)
  ind_env_noctors :
    forall ind mdecl idecl u v args x,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ g.(g_ind) ind u v args ->
    (** Conclusion *)
    Box FalseS;

  (** Constructor fields fit in the universe assigned to an informative inductive. *)
  ind_env_small :
    forall ind mdecl idecl k cdecl v pv,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    (** Conclusion *)
    Box (tsmall g v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv g v mdecl pv));

  (** An irrelevant inductive declaration has a propositional sort. *)
  ind_env_irr :
    forall ind mdecl idecl,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant ->
    (** Conclusion *)
    Sort.is_propositional idecl.(ind_sort);

  (** Primitive projections come from a single constructor with valid projection
      metadata. *)
  ind_env_proj_rec :
    forall ind mdecl idecl,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] ->
    (** Conclusion *)
    ∑ cdecl,
        (idecl.(ind_ctors) = [cdecl])
      × on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl
      × (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));

  (** Propositional record fields are erased to the empty set. *)
  ind_env_field_prop :
    forall ind mdecl idecl cdecl v pv bs,
    (** Hypotheses *)
    declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    forall j,
    j < #|bs| ->
    Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    (** Conclusion *)
    Box (nth j bs ∅ ≡ ∅);

  (** Induction holds when each constructor preserves [P], using the supplied recursive
      hypotheses. *)
  ind_env_rec :
    forall kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    (** Hypotheses *)
    declared_minductive Σ kn mdecl ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    constructor_induction_step operations.(inductive_hypotheses) g kn mdecl u v P ->
    (** Conclusion *)
    forall j a x,
    x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
    Box (P j a x);

  (** Interpretation is invariant under semantically equal universe instances. *)
  ind_env_ok : Box (genv_ok g)
}.

Definition inductive_guard_environment {cf : checker_flags} operations Σ g
    (environment : inductive_environment operations Σ g) : guard_environment operations Σ g.
Proof.
  refine {| guard_env_laws := ind_env_guard_laws operations Σ g environment |}.
  intros kn mib u v P declared _ instance step j args x member.
  exact (ind_env_rec operations Σ g environment kn mib u v P declared instance step j args x member).
Defined.

Section Specification.
Context {cf : checker_flags} {gc : GuardChecker} (pc : PositivityCriterion).
#[local] Existing Instance pc.

(** A positivity implementation supplies a certified interpretation of every
    accepted environment in the explicitly stated model fragment. *)
Class PositivityModelSpecification (operations : InductiveModelOperations)
    {pst : @PositivityStable pc} : Type := {
  (** Strengthening recursive hypotheses preserves the constructor lifting. *)
  positivity_lifting_monotone :
    Box (constructor_lifting_monotone operations.(inductive_hypotheses));

  (** Every accepted environment in the model fragment has a certified inductive
      interpretation. *)
  positivity_inductive_environment :
    forall Σ,
    (** Hypotheses *)
    (* environment *)
    Σ.(retroknowledge) = Retroknowledge.empty ->
    wf Σ ->
    (* inductive restrictions *)
    model_inductive_restrictions Σ ->
    (* interpretation of axioms *)
    Environment.axioms_valid operations Σ ->
    (** Conclusion *)
    inductive_environment operations Σ (Environment.genv_of_with operations Σ.(declarations))
}.
End Specification.

End PositivityModelSemantics.
