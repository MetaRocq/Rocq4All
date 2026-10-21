# WP-INT: the value-level driver instantiated with the eager engine

Branch `lv-int` (from `lv-V4` 8e9d44352), 2026-10-21.

## Spec version: v6.11, not lazy-value's tip

- Merged `lv-V2` at **bb7a5062d** (`ValueEager.EagerValueM`,
  `EagerValueM_check : VALUE_ENGINE`), not a later lv-V2 head.
- `lazy/theories/ValueSpec.v` is spec **v6.11** as of **180ef1f16**
  (checked: no diff against 180ef1f16).
- Spec v6.12 (f3d667b86, now lazy-value's tip) is **not** taken: it drops
  `view_of`'s `ho_fix` rule, and `EagerValueM` does not satisfy v6.12
  yet. Moving lv-int to v6.12 waits for the instance.
- `lv-V5` (completeness, still running) is not merged.

## Merge

`git merge lv-V2` into lv-int: `lazy/_RocqProject.in` and
`ValueSpec.v` merged without conflict; `VALUE_PLAN.md` conflicted (both
sides appended a notes section at the same place) and keeps both the
WP-V4 and the WP-V2 notes. All files of both sides are kept.

## New file

`lazy/theories/ValueDriverEager.v`:

    Module VDE := ValueDriverVerdict EagerValueM.

## Theorem statements (in `VDE`, Section `Verdict` of ValueDriverVerdict.v)

Context: `wfΣ : wf Σ`, `hInj : Property1 Σ`,
`hNorm : DeepNormalizationIn Σ`, `hComparison`, `guards`,
`compatible`, `translated` (the Section context of
`TemplateConversionCompleteness`'s verdict theorems).

    Theorem template_direct_acceptance_sound_value oracle fuel {Γ A s t u}
     (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
     (computed : value_compare declarations universes oracle fuel (trans_local Γ)
       (trans A) s (trans t) (trans u) = Some true) :
     ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

    Theorem template_direct_verdict_value oracle fuel {Γ A s t u answer}
     (rejections : value_compare declarations universes oracle fuel (trans_local Γ)
       (trans A) s (trans t) (trans u) = Some false -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False)
     (sorted : ...) (left : ...) (right : ...)
     (computed : value_compare ... = Some answer) : template_verdict Σ Γ A t u answer.

`rejections` is WP-V5's direction (completeness), still a hypothesis.

## Assumptions

`Print Assumptions` of `VDE.template_direct_verdict_value`,
`VDE.template_direct_acceptance_sound_value` and the term-level
`TemplateConversionCompleteness.template_direct_verdict`: **36 axioms
each, the three outputs textually identical** (cmp). No `L.*`/
`EagerValueM` field, no instance-side axiom:

- `PCUICCumulativitySpec.guard_checking`,
  `PCUICGuardCondition.guard_checking_correct`;
- `ProofIrrelevance.proof_irrelevance`;
- the primitive integer, float and string axioms
  (`PrimInt63.*` 9, `Uint63Axioms.*` 5, `PrimFloat.*` 10,
  `FloatAxioms.SF2Prim_Prim2SF`, `PrimString.*` 6,
  `PrimStringAxioms.*` 2).

## Cost of the functor application

Switch `plazy-dev`, `rocq c` of ValueDriverEager.v: 17.1 s, 1.31 GB max
RSS; the `Require`s alone: 9.7 s, 1.21 GB. The application itself is
about 7.4 s and 0.1 GB. The v6.10 module-subtyping blow-up in
`Subtyping.check_inductive` does not come back.

Full `make -j8` of lazy/ (fresh worktree, MetaRocq .vo from
../Rocq4All-v2 read-only via `lazy/metarocq-config`): 6:57 wall,
2.0 GB max RSS, exit 0.
