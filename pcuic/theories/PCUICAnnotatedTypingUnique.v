(* Distributed under the terms of the MIT license. *)
(** Uniqueness of typing for the fully annotated syntax. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst
  PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICConversionChain PCUICAnnotatedCumulTyping.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** A head type is the result fixed by the last rule before any trailing
    [type_Cumul].  Only declaration lookup and the two list lookups remain as
    evidence; every other component is stored on the subject term. *)
Inductive head_type {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
    term -> term -> Type :=
| head_Rel n decl :
    nth_error Γ n = Some decl ->
    head_type Σ Γ (tRel n) (lift0 (S n) decl.(decl_type))
| head_Sort s :
    head_type Σ Γ (tSort s) (tSort (Sort.super s))
| head_Prod na sA sB A B :
    head_type Σ Γ (tProd na sA sB A B)
      (tSort (Sort.sort_of_product sA sB))
| head_Lambda na sA sB A B t :
    head_type Σ Γ (tLambda na sA sB A B t) (tProd na sA sB A B)
| head_LetIn na sB b B t T :
    head_type Σ Γ (tLetIn na sB b B t T) (T{0 := b})
| head_App na sA sB A B f a :
    head_type Σ Γ (tApp na sA sB A B f a) (B{0 := a})
| head_Const c u decl :
    declared_constant Σ c decl ->
    head_type Σ Γ (tConst c u) decl.(cst_type)@[u]
| head_Ind ind u args mdecl idecl :
    declared_inductive Σ ind mdecl idecl ->
    head_type Σ Γ (tInd ind u args) (tSort idecl.(ind_sort)@[u])
| head_Construct ind i u args mdecl idecl cdecl :
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    head_type Σ Γ (tConstruct ind i u args)
      (cstr_node_type ind mdecl cdecl u args)
| head_Case ci p c brs indices mdecl idecl :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    p.(pindices) = indices ->
    head_type Σ Γ (tCase ci p c brs)
      (case_type (case_predicate_context ci.(ci_ind) mdecl idecl p)
        p indices c)
| head_Proj p u args s c mdecl idecl cdecl pdecl :
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    head_type Σ Γ (tProj p u args s c)
      (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
| head_Fix mfix n decl :
    nth_error mfix n = Some decl ->
    head_type Σ Γ (tFix mfix n) decl.(dtype)
| head_CoFix mfix n decl :
    nth_error mfix n = Some decl ->
    head_type Σ Γ (tCoFix mfix n) decl.(dtype).

Derive Signature for head_type.

(** A head type is unique because lookups are functional. *)
Lemma head_type_unique {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ t A B} : head_type Σ Γ t A -> head_type Σ Γ t B -> A = B.
Proof.
  intros hA. depind hA; intro hB; depelim hB; try reflexivity.
  - congruence.
  - assert (decl = decl0).
    { unshelve eapply declared_constant_to_gen in d; tea.
      unshelve eapply declared_constant_to_gen in d0; tea.
      eapply declared_constant_inj; eassumption. }
    now subst decl0.
  - unshelve eapply declared_inductive_to_gen in d; tea.
    unshelve eapply declared_inductive_to_gen in d0; tea.
    destruct (declared_inductive_inj d d0) as [-> ->]. reflexivity.
  - unshelve eapply declared_constructor_to_gen in d; tea.
    unshelve eapply declared_constructor_to_gen in d0; tea.
    destruct (declared_constructor_inj d d0) as [-> [-> ->]]. reflexivity.
  - unshelve eapply declared_inductive_to_gen in d; tea.
    unshelve eapply declared_inductive_to_gen in d0; tea.
    destruct (declared_inductive_inj d d0) as [-> ->].
    congruence.
  - unshelve eapply declared_projection_to_gen in d; tea.
    unshelve eapply declared_projection_to_gen in d0; tea.
    destruct (declared_projection_inj d d0) as [-> [-> [-> ->]]].
    reflexivity.
  - congruence.
  - congruence.
Qed.

(** Removing trailing cumulative rules yields a head type and records those
    rules as a heterogeneous chain, one sort index per step. *)
Lemma typing_head_chain {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ t T} :
  Σ ;;; Γ |- t : T ->
  ∑ A, head_type Σ Γ t A * Chain Σ Γ A T.
Proof.
  intro h. induction h.
  all: try solve [eexists; split; [econstructor; try eassumption|constructor]].
  - destruct c0.
    eexists. split; [econstructor; eassumption|constructor].
  - destruct IHh1 as [A0 [hhead ch]].
    exists A0. split; [exact hhead|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

(** The head type is itself a type of the term: the last step of a typing
    derivation's chain starts from a derivation at the head type. *)
Lemma typing_head_typing {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    {Γ t T} (ht : Σ ;;; Γ |- t : T) :
  ∑ A, head_type Σ Γ t A * (Σ ;;; Γ |- t : A) * Chain Σ Γ A T.
Proof.
  pose proof ht as ht0. induction ht.
  all: try solve [eexists; split; [split; [econstructor; try eassumption|exact ht0]|constructor]].
  - destruct c0.
    eexists. split; [split; [econstructor; eassumption|exact ht0]|constructor].
  - destruct (IHht1 ht1) as [A0 [[hhead hprincipal] ch]].
    exists A0. split; [split; [exact hhead|exact hprincipal]|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

(** Principality: every type of an annotated term is reached from its head
    type by directed typed cumulativity steps.  Uniqueness of typing does not
    survive cumulative subsumption; two types of one term are only both above
    the head type. *)
Theorem typing_principal {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ) :
  forall Γ t A B, Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t : B ->
  ∑ P, head_type Σ Γ t P * Chain Σ Γ P A * Chain Σ Γ P B.
Proof.
  intros Γ t A B hA hB.
  destruct (typing_head_chain hA) as (A0 & hA0 & chA).
  destruct (typing_head_chain hB) as (B0 & hB0 & chB).
  pose proof (head_type_unique wfΣ hA0 hB0) as ->.
  exact (B0; (hB0, chA, chB)).
Qed.

(** The conversion boundary decorates every edge of a chain with the target
    sorting needed to retype along it. *)
Lemma chain_target_sortings_of {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ A B} (ch : Chain Σ Γ A B) :
  chain_target_sortings ch.
Proof.
  induction ch as [A|A B C [s c] ch IH]; cbn; [exact tt|].
  exact ((cumul_typing wfΣ Γ Cumul A B (tSort s) c).2, IH).
Qed.

Corollary typing_principal_path {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ t A B :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t : B ->
  ∑ P, head_type Σ Γ t P * typed_cumul_path Σ Γ P A * typed_cumul_path Σ Γ P B.
Proof.
  intros hA hB. destruct (typing_principal wfΣ Γ t A B hA hB) as (P & (hP & chA) & chB).
  exact (P; (hP, existT _ chA (chain_target_sortings_of wfΣ chA),
             existT _ chB (chain_target_sortings_of wfΣ chB))).
Qed.
