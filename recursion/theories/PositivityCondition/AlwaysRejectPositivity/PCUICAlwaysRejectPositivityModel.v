(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnvTyp PCUICClosedTyp
  PCUICPrimitiveFree.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.Recursion.Specification Require Import ModelPositivitySpecification.
From MetaRocq.Recursion.PositivityCondition.AlwaysRejectPositivity Require Import
  AlwaysRejectPositivity.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelInterp ModelTelescope
  ModelInductive ModelSyntax ModelSemanticConsistency.
From MetaRocq.Recursion.GuardCondition.AlwaysRejectGuard Require Import AlwaysRejectGuard.
Import PCUICEnvironment.

#[local] Existing Instance always_reject_positivity_criterion.
#[local] Existing Instance always_reject_positivity_stable.

(** Constructor-wise rejection permits declarations with empty constructor lists. *)
Lemma always_reject_declared_constructors {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} (Σ : global_env) ind mib component :
  wf Σ -> declared_inductive Σ ind mib component -> component.(ind_ctors) = [].
Proof.
  intros wellformed declared.
  destruct (on_declared_inductive (wfΣ := wellformed) declared) as [formed checked].
  destruct component.(ind_ctors) as [|ctor ctors] eqn:constructors; [reflexivity|].
  pose proof (constructor_positivity_of_formation always_reject_positivity_checker
    _ _ _ _ _ _ 0 ctor formed (proj2 declared) ltac:(now rewrite constructors)) as rejected.
  discriminate rejected.
Qed.

Module AlwaysRejectPositivityModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Module Core := ModelSemanticConsistency.ModelSemanticConsistency Z C.
Module RejectingGuard := AlwaysRejectGuardModel Z C.
Module Import Spec := Core.M.Positivity.
Module Syntax := ModelSyntax.ModelSyntax Z.
Module Sound := Environment.Sound.
Import L.

(** Empty inductive types have empty carriers; there are no recursive fields. *)
Definition always_reject_inductive_operations : InductiveModelOperations :=
  {| inductive_carrier := fun _ _ _ _ _ _ _ => ∅;
     inductive_hypotheses := fun _ _ _ _ _ _ _ _ => TrueS |}.

Lemma always_reject_lifting_monotone :
  Box (constructor_lifting_monotone always_reject_inductive_operations.(inductive_hypotheses)).
Proof. constructor. intros g kn u v w P Q ctor E implication hypotheses. exact ttS. Qed.

Definition rejecting_environment := Environment.genv_of_with always_reject_inductive_operations.

Lemma rejecting_ind_empty decls ind u v args :
  (rejecting_environment decls).(g_ind) ind u v args = ∅.
Proof.
  induction decls as [|[kn [cb|mib]] rest ih]; cbn; [reflexivity|exact ih|].
  unfold Environment.extend_inductive_environment. cbn.
  destruct (ind.(inductive_mind) == kn); [reflexivity|exact ih].
Qed.

Lemma rejecting_environment_ok decls : genv_ok (rejecting_environment decls).
Proof.
  induction decls as [|[kn [cb|mib]] rest ih]; cbn.
  - split; [|split; [|split]]; intros; reflexivity.
  - pose proof ih as previous. destruct previous as [hc [hi [hk hb]]].
    split; [|split; [exact hi|split; [exact hk|exact hb]]].
    intros c u1 u2 v1 v2 [hm hp]. unfold Environment.const_of, Environment.const_val. cbn.
    destruct (c == kn); [|now apply hc; split].
    destruct cst_body; [|destruct cst_quot; [|apply (fequal ZFchoice)]].
    2: { apply (Sound.quot_val_ext _ _ _ _ (fun _ _ => true)); [|easy|reflexivity].
         intros k t γ _. apply interp_agree; [exact ih|]; split; [exact hm|exact hp]. }
    all: apply interp_agree; [exact ih|]; split; [exact hm|exact hp].
  - pose proof ih as previous. destruct previous as [hc [hi [hk hb]]].
    split; [exact hc|split].
    + intros ind u1 u2 v1 v2 args agreement.
      change ((rejecting_environment ((kn, InductiveDecl mib) :: rest)).(g_ind) ind u1 v1 args ≡
              (rejecting_environment ((kn, InductiveDecl mib) :: rest)).(g_ind) ind u2 v2 args).
      now rw !rejecting_ind_empty.
    + split.
      * intros ind k u1 u2 v1 v2 args [hm hp]. cbn. unfold Environment.ctor_of.
        destruct (ind.(inductive_mind) == kn); [|now apply hk; split].
        destruct nth_error; reflexivity.
      * intros ind k u1 u2 v1 v2 pv cv [hm hp]. cbn. unfold Environment.branch_of.
        destruct (ind.(inductive_mind) == kn); [|now apply hb; split].
        destruct nth_error; [|reflexivity].
        apply branch_sem_agree, ind_agree_vagree; [exact ih|]. split; [exact hm|exact hp].
Qed.

Lemma empty_ind_sem g mib component u v args : component.(ind_ctors) = [] ->
  ind_sem g mib component u v args ≡ ∅.
Proof.
  intros empty. unfold ind_sem. apply ZFext; intros x member; [|destruct (ZFinempty _ member)].
  apply ZFincomp in member. destruct member as [_ [k [fields [_ fits]]]].
  unfold ctor_fits in fits. rw empty in fits. destruct k; destruct fits.
Qed.

Lemma rejecting_ctor_lookup decls ind mib component :
  lookup_global decls ind.(inductive_mind) = Some (InductiveDecl mib) ->
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component ->
  forall k u v args, (rejecting_environment decls).(g_ctor) ind k u v args =
    ctor_sem mib component k u v args.
Proof.
  induction decls as [|[kn [cb|block]] rest ih]; cbn; [discriminate| |].
  - destruct (ind.(inductive_mind) == kn) eqn:head; [discriminate|].
    intros found selected. exact (ih found selected).
  - destruct (ind.(inductive_mind) == kn) eqn:head.
    + intros found selected k u v args. injection found as <-.
      cbn. unfold Environment.ctor_of. rw head selected. reflexivity.
    + intros found selected k u v args. cbn. unfold Environment.ctor_of.
      rw head. exact (ih found selected k u v args).
Qed.

Lemma rejecting_branch_lookup decls ind mib component :
  lookup_global decls ind.(inductive_mind) = Some (InductiveDecl mib) ->
  nth_error mib.(ind_bodies) ind.(inductive_ind) = Some component ->
  component.(ind_ctors) = [] ->
  forall k u v params value, (rejecting_environment decls).(g_branch) ind k u v params value = [].
Proof.
  induction decls as [|[kn [cb|block]] rest ih]; cbn; [discriminate| |].
  - destruct (ind.(inductive_mind) == kn) eqn:head; [discriminate|].
    intros found selected empty. exact (ih found selected empty).
  - destruct (ind.(inductive_mind) == kn) eqn:head.
    + intros found selected empty k u v params value. injection found as <-.
      cbn. unfold Environment.branch_of. rw head selected.
      unfold branch_sem, Environment.branch_sem. rw empty. destruct k; reflexivity.
    + intros found selected empty k u v params value. cbn. unfold Environment.branch_of.
      rw head. exact (ih found selected empty k u v params value).
Qed.

Section Formation.
Context {cf : checker_flags}.

Lemma rejecting_declared_scope (Σ : global_env) ind mib component :
  Σ.(retroknowledge) = Retroknowledge.empty -> wf Σ ->
  declared_inductive Σ ind mib component ->
  ind_closed (declared_name Σ) mib component /\
  tclosed (declared_name Σ) #|mib.(ind_params)| (List.rev component.(ind_indices)).
Proof.
  intros retro formed declared.
  destruct (on_declared_inductive (wfΣ := formed) declared) as [block checked].
  pose (no_primitives := (retro : PrimitiveFree (Σ, mib.(ind_universes)))).
  have parameters := @Syntax.wfl_tclosed cf always_reject_guard
    (Σ, mib.(ind_universes)) (fun _ _ rejected => rejected) no_primitives _ (onParams block).
  split.
  - constructor; [exact (eq_sym (onNpars block))|exact parameters|].
    rw (always_reject_declared_constructors (gcc := always_reject_guard_correct) Σ ind mib component formed declared). constructor.
  - destruct (onArity checked) as [_ [sort [typed _]]].
    have scope := @Syntax.typing_wfm cf always_reject_guard
      (Σ, mib.(ind_universes)) (fun _ _ rejected => rejected) no_primitives [] _ _ typed.
    cbn in scope. rw (ind_arity_eq checked) in scope.
    destruct (Syntax.wfm_it_mkProd _ _ _ _ _ scope) as [_ rest].
    destruct (Syntax.wfm_it_mkProd _ _ _ _ _ rest) as [indices _].
    now rw Nat.add_0_r in indices.
Qed.

Lemma rejecting_declared_irrelevance (Σ : global_env) ind mib component :
  wf Σ -> declared_inductive Σ ind mib component ->
  component.(ind_relevance) = Irrelevant -> Sort.is_propositional component.(ind_sort).
Proof.
  intros formed declared relevance.
  destruct (on_declared_inductive (wfΣ := formed) declared) as [_ checked].
  apply Sound.irrelevant_propositional. rw -relevance. exact (ind_relevance_compat checked).
Qed.

Lemma rejecting_declared_no_projections (Σ : global_env) ind mib component :
  wf Σ -> declared_inductive Σ ind mib component -> component.(ind_projs) = [].
Proof.
  intros formed declared.
  destruct (on_declared_inductive (wfΣ := formed) declared) as [_ checked].
  pose proof (onProjections checked) as projections.
  rw (always_reject_declared_constructors (gcc := always_reject_guard_correct) Σ ind mib component formed declared) in projections.
  destruct component.(ind_projs); [reflexivity|destruct projections].
Qed.
End Formation.

(** The rejecting guard has no recursive blocks whose equations require a solution. *)
#[export] Instance rejecting_guard_semantics {cf : checker_flags} :
  Core.M.Guard.GuardModelSpecification always_reject_guard
    always_reject_positivity_criterion always_reject_inductive_operations.
Proof.
  destruct (@RejectingGuard.always_reject_guard_model cf
    always_reject_positivity_criterion always_reject_inductive_operations) as [reject_cofix solution].
  constructor; [exact reject_cofix|].
  intros stable Σ g Γ mfix formed coherent environment premises.
  refine (solution stable Σ g Γ mfix formed coherent _ premises).
  destruct environment as [laws induction].
  constructor; [destruct laws; constructor; assumption|exact induction].
Defined.

(** The rejecting criterion models every admitted block as an empty family.
    Its proof uses only PCUIC formation and the generic interpretation laws. *)
#[export] Instance always_reject_positivity_model {cf : checker_flags} :
  @PositivityModelSpecification cf always_reject_guard
    always_reject_positivity_criterion always_reject_inductive_operations
    always_reject_positivity_stable.
Proof.
  refine {| positivity_lifting_monotone := always_reject_lifting_monotone;
            positivity_inductive_environment := _ |}.
  intros Σ retro formed restricted valid_axioms. constructor.
  - constructor.
    + intros ind mib component u v args x declared informative member. constructor.
      rw rejecting_ind_empty in member. destruct (ZFinempty _ member).
    + intros ind k mib component u v args declared. constructor.
      pose proof (declared_minductive_to_gen (wfΣ := formed) (proj1 declared)) as found.
      change (lookup_global Σ.(declarations) ind.(inductive_mind) = Some (InductiveDecl mib)) in found.
      rw (rejecting_ctor_lookup _ _ _ _ found (proj2 declared) k u v args). reflexivity.
    + intros ind k mib component u v params value declared. constructor.
      have empty := always_reject_declared_constructors (gcc := always_reject_guard_correct) Σ ind mib component formed declared.
      pose proof (declared_minductive_to_gen (wfΣ := formed) (proj1 declared)) as found.
      change (lookup_global Σ.(declarations) ind.(inductive_mind) = Some (InductiveDecl mib)) in found.
      rw (rejecting_branch_lookup _ _ _ _ found (proj2 declared) empty k u v params value).
      unfold branch_sem. rw empty. destruct k; reflexivity.
    + intros ind mib component declared. exact (proj1 (rejecting_declared_scope Σ ind mib component retro formed declared)).
    + intros ind mib component sort k ctor declared _ _ _ selected.
      rw (always_reject_declared_constructors (gcc := always_reject_guard_correct) Σ ind mib component formed declared) in selected.
      destruct k; discriminate selected.
    + intros ind mib component sort ctor v params fields declared _ _ _ selected.
      rw (always_reject_declared_constructors (gcc := always_reject_guard_correct) Σ ind mib component formed declared) in selected.
      discriminate selected.
    + intros ind mib component declared. exact (proj2 (rejecting_declared_scope Σ ind mib component retro formed declared)).
    + intros ind mib component k ctor v params fields declared selected.
      rw (always_reject_declared_constructors (gcc := always_reject_guard_correct) Σ ind mib component formed declared) in selected.
      destruct k; discriminate selected.
  - intros φ ind mib component u v args declared informative instance valuation parameters. constructor.
    rw rejecting_ind_empty. apply sym, empty_ind_sem.
    exact (always_reject_declared_constructors (gcc := always_reject_guard_correct) Σ ind mib component formed declared).
  - intros ind mib component u v args declared uninformative parameters. constructor.
    rw rejecting_ind_empty. unfold interp_sort.
    destruct (Sort.to_csort v (subst_instance_sort u component.(ind_sort)));
      [apply empty_in_power|apply empty_in_power|apply empty_in_univ].
  - intros ind mib component u v args x declared empty member. constructor.
    rw rejecting_ind_empty in member. exact (ZFinempty _ member).
  - intros ind mib component k ctor v params declared selected.
    rw (always_reject_declared_constructors (gcc := always_reject_guard_correct) Σ ind mib component formed declared) in selected.
    destruct k; discriminate selected.
  - intros ind mib component declared irrelevant.
    exact (rejecting_declared_irrelevance Σ ind mib component formed declared irrelevant).
  - intros ind mib component declared projections.
    exfalso. apply projections. exact (rejecting_declared_no_projections Σ ind mib component formed declared).
  - intros ind mib component ctor v params fields declared projections selected.
    rw (always_reject_declared_constructors (gcc := always_reject_guard_correct) Σ ind mib component formed declared) in selected.
    discriminate selected.
  - intros kn mib u v P declared instance step j args x member. constructor.
    rw rejecting_ind_empty in member. destruct (ZFinempty _ member).
  - constructor. exact (rejecting_environment_ok _).
Defined.

(** Inputs for the common model theorem interface. *)
Definition guard := always_reject_guard.
Definition positivity (_ : checker_flags) := always_reject_positivity_criterion.
Definition stable (_ : checker_flags) := always_reject_positivity_stable.
Definition operations := always_reject_inductive_operations.
Definition guard_pcuic_correct (cf : checker_flags) := @always_reject_guard_correct cf.
Definition guard_correct (cf : checker_flags) := @rejecting_guard_semantics cf.
Definition positivity_correct (cf : checker_flags) := @always_reject_positivity_model cf.

End AlwaysRejectPositivityModel.
