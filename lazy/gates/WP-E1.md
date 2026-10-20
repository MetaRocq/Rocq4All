# WP-E1 packet: the direct Template driver on the lazy engine

Branch `lp-E1` (from `lazy-port` @ d726a9b37, then `lazy-port` @ 82817146c
merged after M2 closed). The engine is `LazyEngineImpl.LazyEngineM`.
Deviations are listed in LAZY_PORT_PLAN.md, "WP-E1 notes". E2 (extraction)
is not part of this work.

## Files

The engine-parameterised block stays in safechecker (C1 review): `reduce`
is a Section variable. The engine's proofs and the instantiation are in lazy/.

| file | content |
|---|---|
| `safechecker/theories/TemplateConversionLevel.v` | the old block's inline sort and neutral steps as functions (`template_sort_step`, `template_compare_neutral_level`), with `reflexivity` equations for the old block |
| `safechecker/theories/TemplateConversionLevelSpec.v` | the level clauses (`level_heads`, `level_strong_heads`, `level_readers`, …) for arbitrary operations |
| `safechecker/theories/TemplateConversionEngine.v` | **the new block**: `engine_whnf/infer/sort/compare_worker/compare_neutral`, the wrapper `engine_whnf_step`, `engine_focus`, `engine_driver_step`, `isconv_template_direct_engine` |
| `safechecker/theories/TemplateConversionLevelReaders.v`, `…LevelNeutral.v`, `…LevelAgreement.v`, `…LevelWorker.v` | the old step proofs (reader, sort, neutral positive, head agreement, worker on types) with the smaller-budget operations abstracted |
| `safechecker/theories/TemplateConversionEngineHeads.v` | the driver step at a typed head: a singleton reduct, a rejected or non-singleton guard (neutral), a cofixpoint under a projection |
| `safechecker/theories/TemplateConversionEngineVerdict.v` | the positive and complete inductions for the new block, and the three verdict theorems, from the two wrapper facts (Section hypotheses) |
| `lazy/theories/EngineDriver.v` | Part 1: the spine of `whne_s` and `engine_focus`. Part 2: the functor `EngineDriver (L : LAZY_ENGINE)`, with `engine_heads_step`, `engine_strong_step` from L1, and the verdict theorems |
| `lazy/theories/EngineDriverM.v` | `Module EngineDriverM := EngineDriver LazyEngineImpl.LazyEngineM` |
| `lazy/theories/EngineDriverTests.v` | `vm_compute` runs of the new block with `LazyEngine.reduce`, against the old block |

No existing file is modified. The only changes are entries appended to
`safechecker/_RocqProject.in` and `lazy/_RocqProject.in`
(`git diff --name-status d726a9b37 HEAD -- safechecker` lists only `A`
lines, plus `M _RocqProject.in`). `EngineSpec.v` is unchanged.

## The new block (TemplateConversionEngine.v)

```coq
Definition engine_whnf_step (n : nat) whnf compare Γ t : option T.term :=
 match t with
 | T.tSort _ => Some t
 | _ =>
   let* t' := reduce n Σ Γ t in
   if template_head_readyb t' then
     match engine_focus Σ t' with
     | None => Some t'
     | Some (h, K) =>
       match engine_driver_step Σ compare Γ h with
       | Some (Some h') => whnf Γ (engine_plug K h')
       | Some None => Some t'
       | None => None
       end
     end
   else None
 end.
(* engine_whnf (S n) = engine_whnf_step n (engine_whnf n) (template_compare_with n (engine_compare_worker n));
   engine_infer (S n) = template_infer_step Σ (engine_whnf n) (engine_sort n) (engine_infer n);
   engine_sort (S n) = template_sort_step (engine_whnf n) (engine_infer n);
   engine_compare_worker (S n) = template_compare_step Σ universes (engine_whnf n) (…) (engine_compare_neutral n);
   engine_compare_neutral (S n) = template_compare_neutral_level Σ universes n (engine_whnf n) … *)
```

- The engine replaces every reduction. No rule of `template_whnf` runs.
- The driver keeps the two driver heads:
  - `engine_focus` finds the head at the bottom of the answer's neutral
    spine. The spine follows `whne_s`: the application head, the relevant
    recursive argument of a fixpoint, the scrutinee of a relevant case, and
    the record of a projection.
  - `engine_driver_step` is `template_case_step`'s `Irrelevant` branch, with
    the reduct returned rather than reduced, or `template_whnf`'s
    cofix-under-projection rule.
  - The stepped head is plugged back, and the whole term goes back to the
    engine at budget `n`.

## Statements

```coq
(* lazy/theories/EngineDriver.v, inside Module EngineDriver (L : EngineSpec.LAZY_ENGINE),
   Section Verdicts: Context {cf} {Σ} (wfΣ : wf Σ) (hInj : Property1 Σ)
   (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
   (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
   (compatible : annotation_recursive_compatibility (Σ := Σ))
   {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
   universes := template_constraint_universes Σ. *)
Theorem template_direct_verdict_engine fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct_engine L.reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.

Theorem template_direct_certified_agreement_engine fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : isconv_template_direct_engine L.reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted).

Corollary template_direct_fuel_consistent_engine fuel other_fuel {Γ A s t u answer other_answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct_engine L.reduce declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer)
 (other_computed : isconv_template_direct_engine L.reduce declarations universes other_fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some other_answer) : answer = other_answer.
```

These are the statements and Section context of
`TemplateConversionCompleteness.template_direct_verdict`,
`template_direct_certified_agreement` and
`template_direct_fuel_consistent`. The only change is
`isconv_template_direct declarations universes` →
`isconv_template_direct_engine L.reduce declarations universes`.
The instances are `EngineDriverM.template_direct_*_engine`, with
`L.reduce = LazyEngineImpl.LazyEngineM.reduce`.

The two wrapper facts (lazy/theories/EngineDriver.v, Section Steps; the
context is wfΣ, hInj, hNorm, hComparison, translated):

```coq
Theorem engine_heads_step n :
 level_heads Σ (ewhnf n) -> level_terms Σ (ecompare n) -> level_heads Σ (ewhnf (S n)).
Theorem engine_strong_step n :
 level_terms Σ (ecompare n) -> level_complete Σ (ecompare n) ->
 level_strong_heads Σ (ewhnf n) -> level_strong_heads Σ (ewhnf (S n)).
```

They use only `L.reduce_origin` (L1). They do not use L2 (`reduce_mono`)
or L3 (`reduce_total`).

## Print Assumptions

`Print Assumptions EngineDriverM.template_direct_verdict_engine` lists
exactly the same 36 axioms as `Print Assumptions template_direct_verdict`
(checked by a set comparison of the two outputs; the script is in the
scratchpad, `EngineDriverAssumptions.v`):

- the primitive-type axioms (PrimInt63, PrimFloat, PrimString, with
  Uint63Axioms, FloatAxioms, PrimStringAxioms);
- `ProofIrrelevance.proof_irrelevance`;
- `PCUICCumulativitySpec.guard_checking`;
- `PCUICGuardCondition.guard_checking_correct`.

The same holds for `…certified_agreement_engine` and
`…fuel_consistent_engine`. There is no functional extensionality and no new
axiom. `LazyEngineM`'s `reduce_origin` assumes only the driver set (M2).

## Normalization assumptions

These are the same as the old theorems:

- `DeepNormalizationIn Σ` (`hNorm`) is an explicit argument, used for
  completeness. The plan's Q4 keeps it.
- `SN` is not assumed. The verdict theorems need only L1. SN enters only
  through L3, the engine's totality, which no verdict theorem uses.
  Termination of the driver is not part of this WP (Q7).

## Acceptance

| criterion | evidence |
|---|---|
| the three theorems, with the old statements, for the engine-driven block | `EngineDriverM.template_direct_verdict_engine`, `…certified_agreement_engine`, `…fuel_consistent_engine`, statements above |
| the old block is untouched | no existing file modified (diff above) |
| no Admitted/admit/Axiom | `grep -n "Admitted\|admit\.\|^Axiom\|^Parameter"` over the new files returns nothing |
| Print Assumptions ⊆ the driver set | equal to `template_direct_verdict`'s (above) |
| build | `make -j8 safechecker lazy` green; `make -C lazy clean && make -j8 lazy` green |
| depends on the spec only | `EngineDriver` is a functor over `EngineSpec.LAZY_ENGINE`; only `EngineDriverM.v` names `LazyEngineM` |

## First task of the run: what the generic proofs needed

The plan expected that the positive and complete proofs use only `heads`,
`head_ready` and fuel monotonicity. That holds for the generic sections
(`TemplateConversionPositive`, `…TermPositive`, `…TermAgreement`,
`…Agreement`'s typed agreement). It does not hold for the inductions
themselves: `template_conversion_positive_sound` and
`template_conversion_complete_on_return` call about 80 lemmas stated for the
old block's level-n constants, found with a glob-file dependency closure.
Some of these also relied on computing `template_whnf`:
- on products and lets, when reading a telescope
  (`TemplateConversionTelescope`);
- on `tSort`, in the worker on types.

These were factored as new generic copies (`TemplateConversionLevel*.v`).
The old files are left as they are.

## Overlap with WP-B2

WP-B2's prototype engine block (`lp-B2`, same file name, definitions only,
unmerged) has the same design. The block in this branch is the verified
one and should be the single engine block. The differences, and the
universe-instance point (covered by L1 / `Property1` on typed input), are
in WP-E1 notes, item 10.
