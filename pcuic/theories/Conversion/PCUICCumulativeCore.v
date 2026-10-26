(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionChain
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalComplete PCUICNormalCumulativity PCUICTypeCumulativity.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Retired exact-annotation experiment. [PCUICUpperBoundTyping] replaces this
    fragment for universe promotion with cumulative context formation and
    substitution, root beta preservation, and typing validity. This module is
    retained to document the failed boundary and its counterexample.

    A recursive application/lambda fragment with principal inference and
    subsumption only in checking premises. Exact, sorted leaves embed the
    existing language. Annotations remain exactly sorted. Applications also
    require exact sorting of their substituted result: deriving this from a
    cumulatively checked argument needs the enlarged substitution theory.
    This explicit boundary is not an assumption of cumulative normalization.

    This candidate is NOT closed under beta reduction. The checked
    counterexample [cumulative_core_subject_reduction_counterexample] in
    PCUICCumulativeCoreTests exhibits an accepted application whose reduct
    cannot check at any type. Its principal-inference/checking theorems below
    concern this restricted judgment, not a reduction-stable cumulative
    calculus. Do not use this core as the production typing specification. *)
Inductive cumulative_core_infer {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) : context -> term -> term -> Prop :=
| cci_exact Γ t A s :
    typing Σ Γ t A -> typing Σ Γ A (tSort s) -> head_type Σ Γ t A ->
    cumulative_core_infer Σ Γ t A
| cci_lambda Γ na sa sb A B t T :
    lift_typing typing Σ Γ (j_vass_s na A sa) ->
    typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
    cumulative_core_infer Σ (Γ ,, vass na sa A) t T ->
    type_cumul Σ (Γ ,, vass na sa A) T B ->
    cumulative_core_infer Σ Γ (tLambda na sa sb A B t) (tProd na sa sb A B)
| cci_app Γ na sa sb A B f u F U s :
    lift_typing typing Σ Γ (j_vass_s na A sa) ->
    typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
    cumulative_core_infer Σ Γ f F -> type_cumul Σ Γ F (tProd na sa sb A B) ->
    cumulative_core_infer Σ Γ u U -> type_cumul Σ Γ U A ->
    typing Σ Γ (subst10 u B) (tSort s) ->
    cumulative_core_infer Σ Γ (tApp na sa sb A B f u) (subst10 u B).

Definition cumulative_core_check {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) Γ t B : Prop :=
  exists A, cumulative_core_infer Σ Γ t A /\ type_cumul Σ Γ A B.

Section Principal.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.

Lemma cumulative_core_head {Γ t A} :
  cumulative_core_infer Σ Γ t A -> ∥ head_type Σ Γ t A ∥.
Proof. intro h. destruct h; constructor; [assumption|constructor|constructor]. Qed.

Lemma cumulative_core_sorted {Γ t A} :
  cumulative_core_infer Σ Γ t A -> ∥ ∑ s, typing Σ Γ A (tSort s) ∥.
Proof.
  intro h. destruct h; constructor.
  - eexists; eassumption.
  - eexists. eapply type_Prod; eassumption.
  - eexists; eassumption.
Qed.

Lemma cumulative_core_local {Γ t A} :
  cumulative_core_infer Σ Γ t A -> ∥ wf_local Σ Γ ∥.
Proof.
  intro h. destruct (cumulative_core_sorted h) as [[s sorted]].
  constructor. exact (typing_wf_local sorted).
Qed.

Lemma cumulative_core_lambda {Γ na sa sb A B t} :
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
  cumulative_core_check Σ (Γ ,, vass na sa A) t B ->
  cumulative_core_infer Σ Γ (tLambda na sa sb A B t) (tProd na sa sb A B).
Proof. intros binder body [T [inferred ordered]]. eapply cci_lambda; eassumption. Qed.

Lemma cumulative_core_app {Γ na sa sb A B f u s} :
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
  cumulative_core_check Σ Γ f (tProd na sa sb A B) ->
  cumulative_core_check Σ Γ u A -> typing Σ Γ (subst10 u B) (tSort s) ->
  cumulative_core_infer Σ Γ (tApp na sa sb A B f u) (subst10 u B).
Proof. intros binder body [F [fi fo]] [U [ui uo]] sorted. eapply cci_app; eassumption. Qed.
End Principal.

Section CheckingProperties.
Context {cf : checker_flags} {gc : GuardChecker}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : wf Σ) (normalizes : DeepNormalizationIn Σ) (injective : Property1 Σ)
  (heads : DeclarativeComparisonInjectivity Σ).

(** Inference itself has no subsumption rule. Its result is the literal head
    type fixed by the annotated syntax, even for newly accepted applications. *)
Theorem cumulative_core_infer_unique {Γ t A B} :
  cumulative_core_infer Σ Γ t A -> cumulative_core_infer Σ Γ t B -> A = B.
Proof.
  intros a b. destruct (cumulative_core_head a) as [ha].
  destruct (cumulative_core_head b) as [hb]. exact (head_type_unique wfΣ ha hb).
Qed.

Theorem cumulative_core_check_principal {Γ t A B} : cumulative_core_infer Σ Γ t A ->
  (cumulative_core_check Σ Γ t B <-> type_cumul Σ Γ A B).
Proof.
  intro inferred. split.
  - intros [A' [inferred' ordered]].
    pose proof (cumulative_core_infer_unique inferred inferred') as ->. exact ordered.
  - intro ordered. exists A. auto.
Qed.

Theorem cumulative_core_check_spec {Γ t A B n m s u}
    (inferred : cumulative_core_infer Σ Γ t A)
    (source : deep_type Σ Γ A n s) (target : deep_type Σ Γ B m u) :
  normal_form_leqb Σ n m = true <-> cumulative_core_check Σ Γ t B.
Proof.
  rewrite (cumulative_core_check_principal inferred).
  exact (type_cumul_spec wfΣ normalizes injective source target).
Qed.

Corollary cumulative_core_check_reject {Γ t A B n m s u}
    (inferred : cumulative_core_infer Σ Γ t A)
    (source : deep_type Σ Γ A n s) (target : deep_type Σ Γ B m u) :
  normal_form_leqb Σ n m = false <-> ~ cumulative_core_check Σ Γ t B.
Proof.
  rewrite <-(cumulative_core_check_spec inferred source target).
  destruct (normal_form_leqb Σ n m); intuition discriminate.
Qed.

(** This decision consumes an inference derivation and type certificates;
    it is not a raw-term inference or normalization procedure. *)
Definition cumulative_core_check_dec {Γ t A B n m s u}
    (inferred : cumulative_core_infer Σ Γ t A)
    (source : deep_type Σ Γ A n s) (target : deep_type Σ Γ B m u) :
  {cumulative_core_check Σ Γ t B} + {~ cumulative_core_check Σ Γ t B}.
Proof.
  destruct (normal_form_leqb Σ n m) eqn:answer.
  - left. exact (proj1 (cumulative_core_check_spec inferred source target) answer).
  - right. exact (proj1 (cumulative_core_check_reject inferred source target) answer).
Defined.

Lemma cumulative_core_check_widen {Γ t A B} : cumulative_core_check Σ Γ t A ->
  type_cumul Σ Γ A B -> cumulative_core_check Σ Γ t B.
Proof.
  intros [P [inferred ordered]] widened. exists P. split; [exact inferred|].
  exact (type_cumul_trans wfΣ normalizes injective ordered widened).
Qed.

(** Strip the old conversion-only typing tail, retaining an exactly typed
    principal result. This imports every sorted old derivation, not just
    leaves whose stated type happens to equal their annotated head type. *)
Lemma cumulative_core_exact_principal {Γ t A s} (typed : typing Σ Γ t A)
    (sorted : typing Σ Γ A (tSort s)) :
  exists P, cumulative_core_infer Σ Γ t P /\ ∥ typing Σ Γ t P ∥ /\
    type_cumul Σ Γ P A /\ type_cumul Σ Γ A P.
Proof.
  destruct (typing_head_chain typed) as [P [head chain]].
  pose proof (chain_sym chain) as back.
  pose proof (type_chain_with_sortings back (chain_target_sortings_of wfΣ back) t typed) as principal.
  assert (sortedP : ∥ ∑ u, typing Σ Γ P (tSort u) ∥).
  { destruct chain as [P|P X A [u converted] tail].
    - constructor. exists s. exact sorted.
    - constructor. exists u. exact (cumul_typing wfΣ _ _ _ _ _ converted).1. }
  destruct sortedP as [[u sortedP]]. exists P. split.
  - eapply cci_exact; eassumption.
  - split; [now constructor|]. split.
    + exact (type_cumul_chain wfΣ normalizes injective heads chain u sortedP).
    + exact (type_cumul_chain wfΣ normalizes injective heads back s sorted).
Qed.

Theorem cumulative_core_import_check {Γ t B} :
  cumulative_check Σ Γ t B -> cumulative_core_check Σ Γ t B.
Proof.
  intros [A [[typed] ordered]].
  destruct (type_cumul_boundary ordered) as [[[s sorted] target]].
  destruct (cumulative_core_exact_principal typed sorted) as [P [inferred [principal [pa ap]]]].
  exists P. split; [exact inferred|].
  exact (type_cumul_trans wfΣ normalizes injective pa ordered).
Qed.

(** On old exactly typable subjects, recursive checking is conservative.
    New recursive derivations cannot change that subject's principal result. *)
Theorem cumulative_core_exact_check_iff {Γ t A B s} :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  (cumulative_core_check Σ Γ t B <-> cumulative_check Σ Γ t B).
Proof.
  intros typed sorted. split; [|exact cumulative_core_import_check].
  intro checked.
  destruct (cumulative_core_exact_principal typed sorted) as [P [inferred [[principal] [pa ap]]]].
  exists P. split; [now constructor|].
  exact (proj1 (cumulative_core_check_principal inferred) checked).
Qed.
End CheckingProperties.
