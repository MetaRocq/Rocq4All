(* Distributed under the terms of the MIT license. *)
(** * ValueEngines.v — urp-u7f4: the fuel-free engines (WP-U7f4)

    [LAZY_URP_NOFUEL.md] §3 WP-U7f4.  Gate [lazy/gates/WP-urp-u7f4.md].

    [lazy_engine] is [ValueDirectEntries.entries_conversion_engine] (WP-LIM-9/10; formerly U3's
    [partial_conversion_engine]) at the fuel-free lazy entries [ValueTreeEntries.lazy_entries]: the
    comparison [ValueTreeEngine.value_compare_p_lazy] (a partial fixpoint, no fuel), the type agreement
    and the weak-head request ([ValueTreeEntries.value_types_pw]/[value_head_pw]), their verdicts
    [value_entries_verdicts] (definedness under the engine assumptions and the verdict of every
    answer), and the same entries as its staged ones (urp-u8staged, WP-U7h route A):
    [ValueDirectModel.staged_view_comparator] runs it on the completed declarations below the pending
    block of a staged environment ([StagedAgree.staged_engine_view]), with
    [ValueTreeRoot.staged_lazy_verdicts]; so the engine answers every conversion call of the checker,
    the constructor types of an inductive block included.  Its assumptions are
    [ValueTreeRoot.lazy_engine_assumptions] (ONE definition: the §2.12 SN_k redesign changes it in
    one place).  [lazy_engine_resources]: the engine part of the checker's certificate follows from
    [SN_k] of every well-formed environment and the kernel's [Property1]
    ([kernel_injectivity]); [certify_lazy_engine] packs it into
    [direct_kernel_environment_certificate_with lazy_engine].

    The engines live here rather than in [ValueDirectModel] (the plan's name): [ValueDirectModel]
    is below the fuel-free comparisons in the dependency order.  [eager_engine] (WP-U7f4 task 2) is
    the same at [value_compare_p_eager], with the same assumptions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICGuardSpecification.
From MetaRocq.Lazy Require Import LazyGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectConversionModel
  TemplateDirectKernelEnvironment.
From MetaRocq.Lazy Require EngineSpec Red1aK ValueDirectModel ValueTreeEngine ValueTreeRoot
  ValueDirectEntries ValueTreeEntries ValueTreeEntriesTypes ValueTreeEntriesHead.

(** ** The entries' verdicts (WP-LIM-9 entry, WP-LIM-10)

    The three entries of [ValueTreeEntries.value_entries delta] (the term
    comparison, the type agreement, the weak-head request) meet their
    verdicts under the engines' assumptions: [ValueTreeRoot]'s for the
    comparison, [ValueTreeEntriesTypes.types_verdict_value] and
    [ValueTreeEntriesHead.head_verdict_value] for the other two. *)
Theorem value_entries_verdicts (delta : bool) :
  ValueDirectEntries.lazy_entries_verdicts ValueTreeRoot.lazy_engine_assumptions (ValueTreeEntries.value_entries delta).
Proof.
  intros cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated.
  split; [|split].
  - destruct delta.
    + exact (ValueTreeRoot.eager_verdicts_lazy cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated).
    + exact (ValueTreeRoot.lazy_verdicts_lazy cf gc gcc Σ wfΣ hInj hNorm hComparison assumed declarations translated).
  - exact (ValueTreeEntriesTypes.types_verdict_value delta Σ wfΣ hInj hNorm hComparison assumed declarations translated).
  - exact (ValueTreeEntriesHead.head_verdict_value delta Σ wfΣ hInj hNorm hComparison assumed declarations translated).
Qed.

(** The agreement form (the guard stability from the assumptions; no
    quotient decline, WP-Q Q4). *)
Theorem value_entries_agree (delta : bool) :
  ValueDirectEntries.agree_entries_verdicts ValueTreeRoot.lazy_engine_assumptions
    (ValueTreeEntries.value_entries delta).
Proof. exact (ValueDirectEntries.lazy_agree_entries _ _ (fun _ _ _ a => proj2 a) (value_entries_verdicts delta)). Qed.

(** ** The lazy engine

    Every conversion-related request of the checker goes to the engine
    first (WP-LIM-9/10): the term comparison, the type agreement and the
    weak-head requests; the split step answers where an entry declines
    ([ValueDirectEntries.conversion_or]/[types_or]/[head_or]). *)

Definition lazy_engine : conversion_engine :=
  ValueDirectEntries.entries_conversion_engine ValueTreeRoot.lazy_engine_assumptions
    ValueTreeEntries.lazy_entries
    (ValueDirectEntries.agree_completed_entries _ _ (value_entries_agree false))
    (ValueDirectEntries.staged_view_entries ValueTreeEntries.lazy_entries)
    (ValueDirectEntries.agree_staged_entries _ _ (value_entries_agree false)).

(** Strong normalisation of every well-formed environment for the kernel's reduction
    ([Red1aK.SN_k]: [red1a] and the field-less irrelevant case inversion, §2.12/§2.13): what the
    fuel-free engines assume beyond the checker's own resources. *)
Definition sn_resources {cf : checker_flags} {gc : GuardChecker} : Prop :=
  forall Σ : global_env_ext, wf Σ -> ∥ Red1aK.SN_k Σ ∥.

(** The guard's stability under one reduction step in a (co)fixpoint block
    ([PCUICRed1Guard.GuardRed1Stable]): on lv-lazy-urp a field of
    [GuardCheckerCorrect]; on PR #8 an engine assumption (upstream proves
    [GuardCheckerCorrect] for concrete guards). *)
Definition guard_resources {cf : checker_flags} {gc : GuardChecker} : Prop := ∥ GuardRed1Stable ∥.

Lemma lazy_engine_resources {cf : checker_flags} {gc : GuardChecker} :
  direct_kernel_assumptions -> sn_resources -> guard_resources -> engine_resources lazy_engine.
Proof.
  intros assumptions sn stable Σ wfΣ. split; [|exact stable]. intros φ. split.
  - exact (sn (Σ.1, φ) wfΣ).
  - exact (kernel_injectivity assumptions (Σ.1, φ) wfΣ).
Qed.

Definition certify_lazy_engine {gc : GuardChecker} {tgc : TemplateGuardChecker}
    {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgco : TemplateGuardCoincide}
    {tgob : TemplateGuardObligations} sprop
    (flags : sprop = use_sprop) (assumptions : direct_kernel_assumptions) (sn : sn_resources)
    (stable : guard_resources) :
  direct_kernel_environment_certificate_with lazy_engine sprop :=
  certify_direct_kernel_environment_with lazy_engine sprop flags assumptions (lazy_engine_resources assumptions sn stable).

(** ** The eager engine

    The same construction at the fuel-free eager comparison [ValueTreeEngine.value_compare_p_eager]
    ([ValueTreeRoot.eager_verdicts]), under the SAME assumptions (the definition is shared). *)

Definition eager_engine : conversion_engine :=
  ValueDirectEntries.entries_conversion_engine ValueTreeRoot.lazy_engine_assumptions
    ValueTreeEntries.eager_entries
    (ValueDirectEntries.agree_completed_entries _ _ (value_entries_agree true))
    (ValueDirectEntries.staged_view_entries ValueTreeEntries.eager_entries)
    (ValueDirectEntries.agree_staged_entries _ _ (value_entries_agree true)).

Lemma eager_engine_resources {cf : checker_flags} {gc : GuardChecker} :
  direct_kernel_assumptions -> sn_resources -> guard_resources -> engine_resources eager_engine.
Proof. exact lazy_engine_resources. Qed.

Definition certify_eager_engine {gc : GuardChecker} {tgc : TemplateGuardChecker}
    {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgco : TemplateGuardCoincide}
    {tgob : TemplateGuardObligations} sprop
    (flags : sprop = use_sprop) (assumptions : direct_kernel_assumptions) (sn : sn_resources)
    (stable : guard_resources) :
  direct_kernel_environment_certificate_with eager_engine sprop :=
  certify_direct_kernel_environment_with eager_engine sprop flags assumptions (eager_engine_resources assumptions sn stable).

(** ** The guard stability at the executable's guard

    [pipeline/Driver.v] runs the checker at [accept_all_guard]
    ([safechecker/theories/GuardChecker/PCUICUncheckedGuard.v]): every block
    is guarded and there are no obligations, so [guard_resources] holds
    there.  (For the structural guard of [GuardChecker/PCUICStructuralGuard.v]
    it is open: see lazy/gates/PR8-BASELINE.md.) *)
From MetaRocq.SafeChecker.GuardChecker Require PCUICUncheckedGuard.

Lemma accept_all_guard_red1_stable {cf : checker_flags} :
  @GuardRed1Stable cf PCUICUncheckedGuard.accept_all_guard.
Proof.
  intros Σ wfΣ Γ mfix mfix' idx. split.
  - intros _ _. split; [exact I|]. intros _. constructor.
  - intros _ _. exact I.
Qed.

Lemma accept_all_guard_resources {cf : checker_flags} :
  @guard_resources cf PCUICUncheckedGuard.accept_all_guard.
Proof. exact (sq accept_all_guard_red1_stable). Qed.
