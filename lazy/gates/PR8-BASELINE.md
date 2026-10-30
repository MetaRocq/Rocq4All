# PR #8 baseline (lv-lazy-urp on tabareau/Rocq4All PR #8, ported to fully-annotated-syntax)

Recorded 2026-10-26 in worktree `Rocq4All-urp-pr8`, branch `lv-lazy-pr8`
(the rebase of lv-lazy-urp onto `origin/roundtrip-strong` b54b18003, the head of PR #8 "Candle-style
import/export theorem"), Rocq dev (opam switch `plazy-dev`). Ported 2026-10-29 to
`origin/fully-annotated-syntax` 1e4238dd2 (branch `pr8-lazy-fas`); the re-baseline is recorded in
"Port to fully-annotated-syntax" below.

## Statements

PR #8's final statements, at `old_engine`. These are the names upstream's `TemplateExportPipeline.v`
and `TemplateDirectKernel*.v` give them, and on this branch they are literally the old-engine
instances of the `_with` statements:

| statement | what changed upstream since URP-BASELINE |
|---|---|
| `unified_main_sound` | same shape; `exported_check` lost the run-time validation (`CheckUnvalidated` is gone) |
| `unified_main_accepted` | **new**: acceptance depends on the checker alone, in either dialect |
| `unified_roundtrip` | **new shape**: (R1) `Σt = kernel_env_view raw`; under `admitted d f`: (R2) read-back = normal form, plus uniqueness up to `back_equiv_d`; (R4) `equiv_d f (norm_d f)`; (R3) `decls_in_d` and `decls_cover_d` |
| `unified_roundtrip_rocq` / `unified_roundtrip_lean` | **new shape**: the instances of `unified_roundtrip`, clause for clause, and for rocq4all the extras `env_erased`, `kernel_name_env` and `rocq_decl_verbatim` |
| `check_template_kernel_environment_sound` | unchanged |
| `check_template_kernel_environment_complete` | gains the class `TemplateGuardObligations` (PR #8: `type_Fix` obligations) |
| `direct_kernel_environment_certificate` | its constructor gains `{tgob : TemplateGuardObligations}` |

The engine versions are each upstream statement with `check_template_kernel_environment_with engine`
and `unified_main_with engine` in place of the old-engine names. In TemplateExportPipeline.v they are
`unified_main_with_sound`, `unified_main_with_accepted`, `unified_roundtrip_with`,
`unified_roundtrip_with_rocq` and `unified_roundtrip_with_lean`, quantified over every engine. In
pipeline/Driver.v the same statements at the two engines are `unified_main_{lazy,eager}_sound`,
`unified_main_{lazy,eager}_accepted`, `unified_roundtrip_{lazy,eager}`,
`unified_roundtrip_rocq_{lazy,eager}` and `unified_roundtrip_lean_{lazy,eager}`. The probe checks
them as `lazy_main_sound`, `lazy_roundtrip` and so on, at `ValueEngines.lazy_engine` and
`eager_engine`.

The upstream lemmas these statements use are generalised over the engine in the same way. Each
`_with` lemma has the upstream proof, and the upstream name becomes its `old_engine` instance:
- in TemplateKernelView.v: `check_template_kernel_environment_with_view`, and the inversion lemmas
  over any model and staged model;
- in TemplateRocqRoundtrip.v: `rocq_*_with`;
- in TemplateLeanRoundtrip.v: `lean_roundtrip_proved_with`.

The reason this works is that the environment the checker returns, `kernel_env_view raw`, does not
depend on the conversion engine.

## Assumptions

**All 18 `Print Assumptions` are the same 34 axioms, and they are the 34 of URP-BASELINE.md.** These
are the primitive int, float and string axioms plus `ProofIrrelevance.proof_irrelevance`; the set
difference with URP-BASELINE.md's list is empty. The 18 are:
- the 7 old-engine statements above;
- the 9 lazy and eager versions;
- `certify_lazy_engine` and `certify_eager_engine`.

## Difference from URP-BASELINE.md

1. **Upstream's statements changed** (table above). The new ones are `unified_main_accepted` and the
   strong round trip, and the certificate gained `TemplateGuardObligations`. Both the old-engine and
   the engine versions follow the new statements.

2. **The engine certificate gains one hypothesis: the guard's stability under reduction (case (a)).**
   - *Before.* On lv-lazy-urp, `guard_red1_condition` was a field of upstream's
     `GuardCheckerCorrect`, which the user accepted on 2026-10-23.
   - *Why it had to move.* PR #8 proves `GuardCheckerCorrect` for concrete guards:
     `structural_guard_checker_correct` in safechecker/theories/GuardChecker/PCUICStructuralGuardCorrect.v,
     and `accept_all_guard_correct`. A new field would therefore have to be proved for those guards.
   - *What it is now.* `pcuic/theories/PCUICRed1Guard.v` states `guard_red1_stable` and the class
     `GuardRed1Stable`. pcuic/PCUICGuardSpecification.v is back to upstream. Because PR #8's
     `type_Fix` and `cumul_Fix` ask for the obligations, the stability now also covers them: one
     `red1_guard` step inside a guarded block gives a guarded block, and for a fixpoint the typed
     obligations of the original give the typed obligations of the reduct.
   - *Where it surfaces.* It is part of the engines' assumptions:
     `ValueTreeRoot.lazy_engine_assumptions = sn_k_assumptions Σ /\ ∥GuardRed1Stable∥`, and
     `certify_{lazy,eager}_engine` takes `(stable : guard_resources)` next to `sn_resources`.
   - *Old engine.* Its statements do not mention the stability; their assumptions are exactly
     upstream's.
   - *Executable guard.* The pipeline instantiates `accept_all_guard`, and there the stability is
     **proved**: `ValueEngines.accept_all_guard_red1_stable` and `accept_all_guard_resources`. No
     block's guard fails and there are no obligations.
   - *Structural guard.* `GuardChecker/PCUICStructuralGuard.v` is **open**. A proof would have to
     show two things for every `red1_guard` rule applied inside a body, under the binders of the
     block:
     - that the skeleton check (`structural_guard_spec`) survives each such step: β, ζ, δ, ι, the
       fix unfolding, the congruences, and in particular steps that substitute into recursive-call
       arguments;
     - that the recursor-minor-premise obligations of the reduct stay typed (subject reduction for
       `red1_guard` under the obligation shapes).

     Estimate: a packet of 1–2k lines in safechecker/theories/GuardChecker, with the risk that some
     rule is not stable for the structural checker as written (β-substitution or ι-reduction can
     move a recursive call onto an argument whose subterm status the skeleton check does not
     track). If so, either the stability is restricted to the steps the engines actually take inside
     blocks, or `red1a`'s block congruences are restricted.

3. **The engines' internal hypotheses** are not part of the review surface. In particular
   `LazyHeads` (DeclarativeNeutralInjectivity) is derived from `DeclarativeComparisonInjectivity`,
   which the certificate already has. `LazyQuotFree` is gone: Q4 removed it, see "Quotients" below.

4. **No hand-written fuel in the proofs (packet F, `F-PLAN.md`, F1–F4).** The statements and their
   assumptions are unchanged. Internally the fuelled machine (`il2/ILLazyMachine.v`, `M.run`) and the
   fuelled driver block (`ValueDriverBlock.v`, `DrFuel`) are definitions over the derived interpreter
   `PartialLazyFuel.f_depth_ext` of the engines' bodies, sealed, used only through `X_0`/`X_S`; the
   dispatcher `ILLazyTree.kev_fuelled` is deleted (F4). The extracted code is byte-identical
   (`nofuel-grep.sh` ok; `pr8/pr8_probe` output unchanged).

## Quotients

PR #8's rebase introduced a decline: `ValueDirectModel.quot_declining` answered `None` in a quotient
environment, justified by `quot_free_sound`. Both were removed by Q4 (8f398a846, 7245965cb).

- The Complete side excludes quotient eliminator spines (`quot_head`) without `LazyQuotFree`.
- Q5 adds domain rows for quotients (`row_quot`).
- Q7 treats stuck quotient spines as neutrals up to their stuck nodes, so the decline counts are 0
  (WP-urp-q7.md).
- `pr8/wp_u8staged_probe.v` was restated accordingly on prfinal: its staged Examples now go through
  `ValueDirectEntries.staged_view_entries`, and the `quot_free_sound` line is gone. Its other 14
  Print Assumptions are unchanged.

## Final gates (prfinal, 2026-10-29)

The gates were run on urp-prfinal: 418eb55d0 plus the prfinal edits (README, BenchAll sanity checks,
wp probe restatement). Switch plazy-dev. Builds were memory-capped at 20G with `-j3`, tests at 12G,
and the probes at 24G.

| gate | result |
|---|---|
| `make all` (configure local), `make -C lazy`, `make -C pipeline` | rc 0 |
| `pr8/pr8_probe.v` | byte-identical to `pr8/pr8_probe.out` (670 lines, 34 axioms; 488 s, peak 16.1 GB, OOM under 12G) |
| `pr8/wp_u8staged_probe.v` | compiles. Its 14 Print Assumptions are byte-identical to the previous record; the restated staged Examples hold by `reflexivity` (see Quotients). 235 s, 13.4 GB |
| `nofuel-grep.sh` | exit 0 (40 engine modules, 229 let-rec allowlisted) |
| `f/f3_grep_gate.sh`, `f/f3_seal_probe.sh` | ok, ok ("rows sealed") |
| `R4A_ENGINE={old,lazy,eager} make -C pipeline test` | failures 0 on all three engines |
| `lim910/count_requests.sh` | 184 rows, body identical to `request-counts.tsv`; 0 fallbacks, every verdict equals the uninstrumented checker's |
| `make -C lazy/bench unary` | rc 0, peak 6.4 GB. The three `run_vb` row_mul30 Examples, which needed more than 20G in vm_compute, are replaced by `beta_8_vb{,_eager}` |
| bench sanity (`run.sh`, 18 rows, 1 rep, 120 s, 12G) | vlazy/veager decide every row as expected. `cofix_observations_16` declines (`none`) since C0 deleted the cofix encoding. `old` times out on fold200/rev1000, and kchain20k old/fuelold run out of the cap or time |

## Port to fully-annotated-syntax (2026-10-29)

The six commits were re-applied onto `origin/fully-annotated-syntax` 1e4238dd2, which adds primitive
support to PCUIC typing and the Template checkers (`type_Prim`, `retroknowledge_wellformed_env`,
`template_universes`). Same switch, builds `-j6` capped at 32G, tests 12G, probes 24G.

| gate | result |
|---|---|
| `make vendor pcuic export safechecker`, `make -C lazy`, `make -C pipeline all runtime_tests.exe legacy_checker.exe` | rc 0; no `Admitted`/`admit` in lazy/ or safechecker/theories/Template* |
| `pr8/pr8_probe.v` | re-baselined: one line differs, the statement of upstream's `check_template_kernel_environment_complete`, which gains upstream's `(hretro : retroknowledge_wellformed_env Σ)`. Every other statement and all 34 axioms are byte-identical; `certify_lazy_engine`/`certify_eager_engine` are unchanged. 596 s, 17.0 GB |
| `pr8/wp_u8staged_probe.v` | re-baselined: blocks 1–10 (the engines, `certify_*`, the root verdict lemmas) byte-identical. `agree_staged_verdicts` and `lazy_agree_verdicts` now also list 21 of Rocq's primitive-integer/float/string axioms (`Uint63Axioms.*`, `FloatAxioms.*`, `PrimStringAxioms.*`), pulled in by upstream's primitive conversion. Each set is a subset of `certify_lazy_engine`'s axioms. 254 s, 14.8 GB |
| `nofuel-grep.sh`, `f/f3_grep_gate.sh`, `f/f3_seal_probe.sh` | ok, ok, ok |
| `R4A_ENGINE={old,lazy,eager} make -C pipeline test` | failures 0 on all three; upstream's `test_streaming.py` passes (263 cases). With `R4A_ENGINE` it now runs `checker.exe --engine=…` against `legacy_checker.exe` (old engine), so lazy and eager are compared exactly against the reference |
| `lim910/count_requests.sh` | 184 rows, body identical to `request-counts.tsv`; 0 fallbacks, verdicts equal the reference. `instrument.py` copies upstream's new `byte_string.ml` |
| `make -C lazy/bench unary` | rc 0, 234 s, peak 6.4 GB |
| generated paths | none added in the history; tracked `.ml/.mli`: 51 upstream + 4 ours (bench harness, loadperf) |
| per-commit builds (scratch clone, commits 2, 4 and 6) | safechecker commit: `make all` rc 0. pipeline commit: `all`, `-C lazy`, `-C pipeline` rc 0. Tip: all three rc 0 |
| bench sanity (`run.sh`, 18 rows, 1 rep, 120 s, 14G) | every verdict matches the pre-port run. `old` times out on fold200 and rev1000, and kchain20k runs out of memory (`old`) or time (`fuelold`). The machine was loaded (load average 5–14), so all columns are about 30% slower, the split step included |


Bench sanity times on the port (ms, 1 rep, machine loaded):

| row | old | fuelold | vlazy | veager |
|---|---|---|---|---|
| mul100 | 137 | 127 | 7.9 | 9.4 |
| A1_fin_proofs | 99 | 105 | 8.9 | 8.6 |
| E2_tauto | 167 | 148 | 0.53 | 0.57 |
| church_mul | 242 | 238 | 9.7 | 9.3 |
| fact8_neq | 4176 | 3996 | 53 | 54 |
| fold200 | timeout | timeout | 387 | 386 |
| rev1000 | timeout | timeout | 302 | 302 |
| kchain20k | oom | timeout | 12 | 14 |

## Port to the nested-inductive upstream (2026-10-30)

The series was rebased onto `origin/fully-annotated-syntax` 58ff68607, which adds nested inductives
and nested positivity (TemplateNested*, PCUICNestedPositivity*), a `positivity_criterion` argument of
PCUIC's `wf`, and a partial nested pipeline (`run_template_nested_kernel_environment`,
`run_unified_main`). The engine is threaded through the nested chain the same way as through the direct
checker (`*_with engine`, and every upstream name is its `old_engine` instance). Nested positivity, like
the arities, stays on the split step. NF-PERF D (the nested deep step in the lazy unfolder) is
included. Same switch; builds `-j3` capped at 32G with `ulimit -s unlimited`
(upstream's TemplateNestedPositivityNativeTraces.v overflows an 8 MB stack), tests at 12G, probes at 24G.

| gate | result |
|---|---|
| `make all`, `make -C lazy`, `make -C pipeline all runtime_tests.exe legacy_checker.exe` | rc 0 |
| `pr8/pr8_probe.v` | re-baselined: two lines differ, both upstream's own statement changes. Line 12, `check_template_kernel_environment_sound`: `@wf cf gc Σ` becomes `@wf (@pcuic_positivity_criterion cf gc) cf gc Σ`. Line 14, `_complete`: the same, plus upstream's new hypothesis `(_ : direct_environment_ordinary_positivity Σ)`. Every other statement and all 34 axioms are byte-identical. 665 s, 17.1 GB |
| `pr8/wp_u8staged_probe.v` | byte-identical. 300 s |
| `nofuel-grep.sh` | exit 0 after two allowlist entries: `VGUnfold1.vdnorm` (NF-PERF D, structural on `tvalue`) and upstream's `LeanTranslate.close_nested_rec` (the Lean importer's nested eliminators, fuel = 1 + number of recursors; it is upstream code and runs under every engine) |
| `f/f3_grep_gate.sh`, `f/f3_seal_probe.sh` | ok, ok |
| `R4A_ENGINE={old,lazy,eager} make -C pipeline test` | failures 0 on all three, 60 rows each, upstream's nested rows included; `test_streaming.py` passes (273 cases) |
| `lim910/count_requests.sh` | 199 rows (was 184). The 183 rows already present are byte-identical. `crafted_nested` changes from DECLINED to REJECT on both engines because upstream now decides nested inductives. The new rows are `lean_NestedPipeline` and `nested_{container,ill_typed,mutual,negative,repeated,sprop}`. Verdicts equal the uninstrumented checker's. Fallbacks: 0 everywhere except `lean_NestedPipeline`, with 2 (lazy) and 6 (eager) |
| checktodos | no admitted proofs |
| `make -C lazy/bench unary` | rc 0 |

**The `lean_NestedPipeline` fallbacks.** They are type comparisons at a sort involving Lean's
`Nat.below` (a `Nat.rec` with motive `λ _, Sort`). An example is `PProd (m n) (Nat.below m n) =?= Nat.below m (Nat.succ n)`,
together with its Π-wrapped forms and, on eager, a stuck fixpoint on a variable. The engines return
`None` (the declared non-plain-view/stuck restriction), and the split step decides. The verdict is
ACCEPT on all three engines. This is the restriction PR-NF addresses. It is not a soundness issue,
because the fallback is the proved split step.

fold_Nadd with NF-PERF D (ms, median of 5, 12G, `ulimit -s unlimited`, load average about 8):

| row | old | vlazy | veager |
|---|---|---|---|
| fold_Nadd_250 | 18.0 | 0.34 | 0.28 |
| fold_Nadd_500 | 62.9 | 0.53 | 0.46 |
| fold_Nadd_1000 | 437.9 | 0.92 | 0.81 |

The full `fold_Nadd` row was not run.
