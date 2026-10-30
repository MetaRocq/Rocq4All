(* Distributed under the terms of the MIT license. *)
(** A neutral projection is typed at the projection's declared type read off
    its scrutinee's own type, whose instance and parameters may differ from
    the node's stored ones. This is the type an algorithm that infers the
    scrutinee's type computes for the projection. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICCtxInst PCUICWfUniverses PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
  PCUICAnnotatedProjection PCUICConversionChain PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICComputationalNormalSound PCUICUnivSubstitutionConv PCUICSortClassAgreement.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ProjectionRetyping.
Import PCUICNormalCertificate.TypingCertificates.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma projection_inductive_telescope {p md id cd pd}
    (declared : declared_projection Σ p md id cd pd) u :
  ind_telescope md id u = subst_instance u md.(ind_params).
Proof.
  destruct (on_declared_projection declared) as [[_ _] [[[_ projections] _] _]].
  pose proof (empty := on_projs_noidx _ _ _ _ _ _ projections).
  apply length_zero_iff_nil in empty. unfold ind_telescope. now rw empty.
Qed.

Lemma inductive_node_arguments {Γ ind u args T md id}
    (declared : declared_inductive Σ ind md id) (typed : typing Σ Γ (tInd ind u args) T) :
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)).
Proof.
  depind typed.
  - assert (same : mdecl = md /\ idecl = id).
    { pose proof declared as left. pose proof d as right.
      unshelve eapply declared_inductive_to_gen in left; tea.
      unshelve eapply declared_inductive_to_gen in right; tea.
      exact (declared_inductive_inj left right). }
    destruct same as [-> ->]. assumption.
  - eauto.
Qed.

Lemma typing_at_head_type {Γ t A B} :
  typing Σ Γ t A -> head_type Σ Γ t B -> typing Σ Γ t B.
Proof.
  intros typed canonical.
  destruct (typing_head_typing typed) as [C [[source typedC] _]].
  pose proof (head_type_unique wfΣ source canonical) as same. subst C.
  exact typedC.
Qed.

(** The node compared with the projection read off the scrutinee's inferred
    type, taken as the left endpoint so that the comparison sits at the read
    type; its right endpoint is the node, retyped there. *)
Lemma projection_retyping_at_sort {Γ p u pars s c T md id cd pd v args}
  (typed : typing Σ Γ (tProj p u pars s c) T)
  (declared : declared_projection Σ p md id cd pd)
  (exposed : typing Σ Γ c (tInd p.(proj_ind) v args)) :
  (#|args| = md.(ind_npars)) *
  typing Σ Γ (tProj p u pars s c) (subst0 (c :: List.rev args) pd.(proj_type)@[v]) *
  typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[v]) (tSort s).
Proof.
  destruct (annotated_projection_inversion typed)
    as [md' [id' [cd' [pd' [declared' [cu [old [count [walk [sorted [sorts rest]]]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared')
    as [-> [-> [-> ->]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old) as [sold old_head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) exposed) as [snew new_head].
  destruct (type_conv_ind wfΣ hNorm hInj old exposed) as [S heads].
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ new_head old_head heads)
    as [md0 [id0 [declared0 [new_instance [old_instance [instances arguments]]]]]].
  assert (same : md0 = md' /\ id0 = id').
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 (proj1 declared')))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  pose proof (sizes := All2_length (cumul_ctx_inst_All2 arguments)).
  assert (count' : #|args| = md'.(ind_npars)) by lia.
  pose proof (new_walk := inductive_node_arguments (proj1 (proj1 declared')) new_head).
  rw (projection_inductive_telescope declared' v) in new_walk.
  rw (projection_inductive_telescope declared' v) in arguments.
  pose proof (new_sorted := declared_projection_sorting (wfΣ := wfΣ) declared' exposed count' new_walk).
  assert (sorts' : compare_sort Σ Conv pd'.(proj_sort)@[v] s).
  { eapply compare_sort_trans; [|exact sorts].
    apply (compare_sort_substu _ Conv). exact instances. }
  pose proof (ws := typing_wf_sort wfΣ sorted).
  assert (compared : cumulSpec0 typing Σ Γ Conv
    (tProj p v args pd'.(proj_sort)@[v] c) (tProj p u pars s c)
    (subst0 (c :: List.rev args) pd'.(proj_type)@[v])).
  { eapply cumul_Proj; try eassumption.
    - exact (cumul_Refl typing Σ Γ Conv c _ exposed).
    - reflexivity. }
  split; [split; [exact count'|exact (cumul_typing wfΣ _ Conv _ _ _ compared).2]|].
  pose proof (wfΓ := typing_wf_local typed).
  eapply type_Cumul; [exact new_sorted|apply type_Sort; [exact wfΓ|exact ws]|].
  apply cumul_Sort; [exact wfΓ|exact (typing_wf_sort wfΣ new_sorted)|exact ws|].
  exact (PCUICConversionBoundary.compare_sort_cumul' sorts').
Qed.

(** The node's typing transported to the type read off the scrutinee's
    inferred instance and parameters, through projection congruence. *)
Lemma projection_retyping {Γ p u pars s c T md id cd pd v args}
  (typed : typing Σ Γ (tProj p u pars s c) T)
  (declared : declared_projection Σ p md id cd pd)
  (exposed : typing Σ Γ c (tInd p.(proj_ind) v args)) :
  (#|args| = md.(ind_npars)) *
  typing Σ Γ (tProj p u pars s c) (subst0 (c :: List.rev args) pd.(proj_type)@[v]).
Proof. exact (projection_retyping_at_sort typed declared exposed).1. Qed.

(** The read type is sorted where the node's stored type is. *)
Lemma projection_retyping_sorted {Γ p u pars s c md id cd pd v args}
  (typed : typing Σ Γ (tProj p u pars s c) (subst0 (c :: List.rev pars) pd.(proj_type)@[u]))
  (sorted : typing Σ Γ (subst0 (c :: List.rev pars) pd.(proj_type)@[u]) (tSort s))
  (declared : declared_projection Σ p md id cd pd)
  (exposed : typing Σ Γ c (tInd p.(proj_ind) v args)) :
  typing Σ Γ (tProj p u pars s c) (subst0 (c :: List.rev args) pd.(proj_type)@[v]) *
  typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[v]) (tSort s).
Proof.
  destruct (projection_retyping_at_sort typed declared exposed) as [[_ retyped] resorted].
  exact (retyped, resorted).
Qed.
End ProjectionRetyping.
