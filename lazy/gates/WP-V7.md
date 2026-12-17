# WP-V7 packet: the verified value engines extracted, and used as the checker's conversion (status 2026-10-22)

Branch `lv-V7` (worktree `../Rocq4All-v7`, from the plan commit ce630b750 on
`lv-final-rebased2` @ da5059c16).  Switch `plazy-dev`.  Executor: Opus.  Plan:
`lazy/gates/WP-V7-plan.md`.  Nothing is pushed.

**Status.**  Steps 1, 1b, 2, 3, 3b, 4, 5 and 6 are done and committed.
**Step 7 (binary `gidx` indices) is NOT done**: il2 is converted and builds,
lazy/theories is half converted; the partial work is the local branch
`lv-V7-gidx-wip` (7f2414056, does not build, not merged into `lv-V7`).  §8 has
what remains, and the measurements that bear on it.

**Rebase point for WP-V6a: step 1 = 81eb9b25c** (VALUE_OPS split +
ValueDriverBlock).  Step 2 (b2c9d93c9) also touches ValueLazy.v/ValueEager.v
(the operations as modules of their own, §1.2); V6a should rebase onto b2c9d93c9
if it touches those files.

## 1. Commits

| step | commit | what |
|---|---|---|
| 1 | 81eb9b25c | `ValueSpec.v` split (`VALUE_OPS` ⊂ `VALUE_ENGINE`, spec v6.13-split, clauses byte-identical); `ValueDriverBlock.v` (Part 2 + `value_compare` of `ValueDriverSound.v`, verbatim, as `Module ValueDriverBlock (L : VALUE_OPS)`, `Include`d back); `BL`/`BE`, `value_compare_block_{lazy,eager}` (reflexivity), `template_direct_verdict_block_{lazy,eager}` |
| 1b | 59a621a90 | `front_bound` removed: `LazyFront.closure_iter` runs one `closure_bound` (2^30) chunk per `S` of the fuel (same budget 2^30·(n+1), fuel consumed by matching only); front-end lemmas re-proved locally |
| 2 | b2c9d93c9 | extraction probe; fix: `LazyValueOperations`/`EagerValueOperations` (deviation, §1.2) |
| 3 | f5452425a | the elaborator's conversion slot `compare_annotated`, `conversion_verdict`, the comparator in the resources (`res_compare`/`env_compare`), completeness/stability files generalised to any engine |
| 4 | 7c1bc4e2a | `lazy/theories/ValueElaboration.v`: `lazy_comparator`/`eager_comparator`, `lazy_resources`/`eager_resources`, transfer lemmas |
| 3b | 0dfdf38a5 | the Template translation threaded through the walk (`checked_declarations` carries it; extended per declaration) |
| 5 | bfb10786b | pipeline: `checker.exe --engine=old|lazy|eager` (default `old`), Thunk directives, header |
| 6 | (this commit) | bench sides `vlazy`/`veager`, unary build, results |

(Step 3b was committed after step 4 because step 4's file does not depend on the
walk; the order of the commits is 1, 1b, 2, 3, 4, 3b, 5, 6.)

## 2. Statements and assumptions

- `unified_main_bounded_sound` (TemplateExportPipeline.v:175-181): **byte-identical**
  (`git diff ce630b750..HEAD -- safechecker/theories/TemplateExportPipeline.v` is empty).
- `template_direct_verdict_lazy`/`_eager` (ValueDriverLazy/Eager.v) and the term-level
  `template_direct_verdict`: statements unchanged (the diffs of those files only add).
- Print Assumptions (probe `Assum3.v`, the plan's ProbeAssum.v extended; sorted name
  lists diffed against the baseline taken from ../Rocq4All-final-rb2 = the branch point):
  - `unified_main_bounded (resources_without_fuel quoted_resources)`: 40, **identical** to the baseline;
    `quoted_prop_resources`: 40, identical.
  - `unified_main_bounded_sound`, `check_template_environment_bounded_sound`: 36, identical.
  - `template_direct_verdict_lazy/_eager`: 36, identical; `template_direct_verdict_block_lazy/_eager`: 36, the same set.
  - `unified_main_bounded (resources_without_fuel (lazy_resources fuel quoted_resources))` and
    `… (eager_resources fuel quoted_prop_resources)`: 40, the same set as the old checker.
  - `lazy_comparator_answer`/`eager_comparator_answer`: 36 (⊆ the 36 above).
  - Driver.v: `run_checker_{sprop,prop}_{lazy,eager}` = `run_checker_{sprop,prop}`: the 40 + `infinite_fuel` (41), identical sets.
  - The 36: `FloatAxioms.SF2Prim_Prim2SF PCUICCumulativitySpec.guard_checking PCUICGuardCondition.guard_checking_correct PrimFloat.abs PrimFloat.div PrimFloat.eqb PrimFloat.float PrimFloat.frshiftexp PrimFloat.ldshiftexp PrimFloat.ltb PrimFloat.normfr_mantissa PrimFloat.of_uint63 PrimFloat.opp PrimInt63.compare PrimInt63.eqb PrimInt63.int PrimInt63.land PrimInt63.lor PrimInt63.lsl PrimInt63.lsr PrimInt63.ltb PrimInt63.sub PrimString.cat PrimString.compare PrimString.get PrimString.length PrimString.make PrimString.string PrimStringAxioms.compare_spec PrimStringAxioms.of_to_list ProofIrrelevance.proof_irrelevance Uint63Axioms.compare_def_spec Uint63Axioms.eqb_correct Uint63Axioms.eqb_refl Uint63Axioms.ltb_spec Uint63Axioms.of_to_Z `
  - The 40 = the 36 + `assumed_injectivity assumed_normalization assumed_comparison_injectivity assumed_guarded`
    (the prop variant: their `assumed_prop_*` versions).
- No `Admitted`/`admit`, no new `Axiom`/`Parameter` (grep on lazy/theories, safechecker/theories, pipeline).

## 3. Design as built (and deviations from the plan, with reasons)

1. **Verdict and slot as planned**: `conversion_verdict` (`ConvAccepted P | ConvRejected (P -> False)`),
   field `compare_annotated` of `annotated_head_exposure`, `check_inferred` calls it, `principal_head_exposure`
   fills it with `verdict_of (isconv_term_view …)`.  D4: the engine's `Some false` is a final `ConvRejected`;
   only `None` (and a missing translation) falls back.
2. **Deviation: the resources carry a comparator, not the whole engine record, and no fuel.**
   `res_compare : environment_comparator` (= `forall Σ, ∥wf Σ∥ -> forall declsT, ∥translation_of Σ declsT∥ ->
   annotated_comparator Σ`); `res_exposure res Σ wfΣ declsT htrans := head_exposure_with … (res_compare res …)`
   (the old head exposure and cache reduction).  The engine's fuel is bound when the resources are built
   (`lazy_resources fuel res`), and Driver.v passes `infinite_fuel`, the same value the elaborator runs at
   (D5 holds: one cyclic fuel, matched only).  Why: with a fuel-indexed engine, `check_constant` at two fuels
   would run two different comparators, and the fuel-stability theorems (`check_constant_prefix_stable`, used by
   the fuel search's completeness) would need a new congruence over the whole elaborator; with the comparator
   fuel-free they go through unchanged.  Why a comparator only: the head exposure stays the old reducer (plan §1.5).
3. **Deviation (more files than the plan said)**: the plan expected "no other site changes".  The completeness
   and stability theorems quantify over generic resources, and their lemmas were stated for the principal engine;
   they are now generic in the engine (`normalize` a Section variable), which is a strengthening.  Statements that
   mention `check_constructor(s)`/`check_inductive_at` now take the translation `(declsT, htrans)`.  Every
   comparator answers the same (`verdict_answer_unique`: a verdict carries the relation or its refutation), so the
   completeness proofs only destructed `compare_annotated` instead of `isconv_term_view`.  The plan's transfer
   lemma is therefore one line (`lazy_comparator_answer`, not via V5's agreement theorem).
4. **Deviation (step 2)**: `Separate Extraction` of `BL` failed with F3's Prop-instance error: an OCaml
   functor's argument is extracted whole and `LazyValueM` also holds `case_of`/`frames_of`.  The operations
   are now modules of their own (`LazyValueOperations`/`EagerValueOperations`, verbatim), included by
   `LazyValueM`/`EagerValueM`; `BL`/`BE` are applied to them.
5. **Step 3b** as planned; the inductive checker extends the walk's translation by the block's arities for the
   constructors (`arities_translation`, `translation_of_extend`), so the constructors' conversions also run on
   the engine.
6. Thunk: il2's four directives verbatim (constructor `Lazy.from_fun`); in the pipeline `Thunk.ml` is
   `type 'x thunk = 'x Lazy.t` and `delay`/`force` are inlined into `ILLazyMachine.ml` (8 sites), so the
   plan's grep "`Lazy.force` in Thunk.ml" finds 0 by construction.  `Obj.magic`: none in Thunk.ml or
   ILLazyMachine.ml; ValueDriverBlock.ml (506), VGInstance.ml, VGInject.ml have the usual MetaRocq casts of
   Template environment records (`declarations`, `md`, `id`, monad dictionaries), as every extracted
   Template-side module (PCUICSafeConversionView.ml: 246).  Not a sealing problem.
7. Trusted-base delta: exactly the Thunk paragraph (pipeline/Driver.v header); `kernel_oracle` is a Rocq definition.

## 4. Pipeline (step 5) and make test

`make -C pipeline test`: **0 failures** with `R4A_ENGINE=` (old), `lazy`, `eager` (~14 s each); the
verdict columns of the three runs are identical (diff of the printed tables with timings stripped: empty).
No module-name clash in `pipeline/extracted`.  Builds (this machine, -j8, shared): safechecker from scratch
≈ 16 min, lazy ≈ 3.5 min, pipeline extraction+compile ≈ 1.7 min, bench extraction+harness ≈ 6 min.

## 5. Pipeline timings (step 6a, medians of 3, interleaved per input; checker before step 7)

| input | verdict | old s | lazy s | eager s | old MB | lazy MB | eager MB |
|---|---|---|---|---|---|---|---|
| synthetic_500 | ACCEPT | 0.35 | 0.36 | 0.36 | 95 | 95 | 95 |
| synthetic_2000 | ACCEPT | 2.18 | 2.19 | 2.14 | 324 | 323 | 323 |
| stdlib_nat | REJECT | 0.73 | 0.46 | 0.45 | 41 | 41 | 40 |
| le_trans | ACCEPT | 0.00 | 0.00 | 0.00 | 10 | 10 | 10 |
| logic | ACCEPT | 0.01 | 0.00 | 0.01 | 11 | 11 | 11 |
| DirectImport | ACCEPT | 0.03 | 0.03 | 0.02 | 13 | 13 | 13 |
| QuotImport | ACCEPT | 0.03 | 0.03 | 0.03 | 14 | 14 | 14 |

Engine counts (a diagnostic build counting the comparator's answers; not committed):
synthetic_500/2000: accepted 2, None 0; le_trans 5/0; logic 8/0; stdlib_nat lazy 18 accepted + 4 None
(eager 16 + 6), fallback time 0.06 s; DirectImport 18 + 7 None; QuotImport 79 + 9 None; no rejections,
no missing translation.  The tests convert rarely (most `check_inferred` calls hit the syntactic fast path),
so the engine changes little end to end; stdlib_nat is faster with the engine (0.46 vs 0.73 s) **under the
manifest's `--prop` flags** (prop_checker_flags; the review's 0.19–0.20 s for all three engines was a run under
the default `--sprop`, where the old path is as fast: re-measured on the merged lv-V67 at a2c959385, 3 runs
each, OCaml's default GC (the checker sets none), load ≈ 8: `--prop` old 0.73/0.73/0.74 s, lazy 0.40/0.41/0.40,
eager 0.38/0.41/0.40, 41–43 MB; `--sprop` old 0.20, lazy 0.19; §13.2).
3b's yardstick: synthetic_2000/synthetic_500 = 6.1 (lazy) vs 6.2 (old): no super-linear term added (the
plan's "≤ 5" is below the old path's own ratio).

## 6. Bench (steps 6b/6c): vlazy/veager vs old and the prototype

**Both runs were killed by the coordinator (user decision) before the end; the TSVs are partial.**
(Review N3: the TSVs of this section record "commit bfb10786b 161/165 dirty": they were run on the uncommitted
step-6 sources, committed afterwards as 99e07194f/e4335b10f; the clean-tree numbers of the merged branch are §12/§13.)
`lazy/bench/results/v7-verified.tsv` (int numerals, sides old vlazy veager evalue evalue-eager, 36 rows) and
`results/v7-unary.tsv` (no numeral directives = the pipeline's numerals, cyclic fuel, sides vlazy veager,
33 rows).  **The two runs ran concurrently from 13:20 on** (single-threaded each, 32 cores, 1-min load 2.6–7.4,
logged per row).  "old" here is `template_compare` (the bench's baseline), not the pipeline's `isconv_term_view`.
ms = median of 7 (fewer for long rows, see the TSV), load/cmp = the split.

| row | old ms | vlazy ms (load/cmp) | veager ms (load/cmp) | vlazy unary ms (load/cmp) | veager unary ms | evalue ms | evalue-eager ms | verdicts old/vlazy/veager/evalue |
|---|---|---|---|---|---|---|---|---|
| applications_8 | 0.003 | 0.002 (0.000/0.000) | 0.003 (0.000/0.000) | 0.002 (0.000/0.000) | 0.002 | 0.003 | 0.002 | true/true/true/true |
| applications_16 | 0.002 | 0.003 (0.000/0.000) | 0.002 (0.000/0.000) | 0.002 (0.000/0.000) | 0.002 | 0.002 | 0.001 | true/true/true/true |
| applications_32 | 0.002 | 0.002 (0.000/0.000) | 0.001 (0.000/0.000) | 0.003 (0.000/0.000) | 0.002 | 0.002 | 0.001 | true/true/true/true |
| applications_64 | 0.002 | 0.002 (0.000/0.000) | 0.004 (0.000/0.000) | 0.003 (0.000/0.000) | 0.004 | 0.002 | 0.002 | true/true/true/true |
| product_refutation_16 | 0.018 | 0.047 (0.016/0.029) | 0.060 (0.019/0.035) | 0.051 (0.017/0.030) | 0.048 | 0.032 | 0.032 | false/false/false/none |
| product_refutation_32 | 0.091 | 0.095 (0.019/0.068) | 0.094 (0.018/0.068) | 0.099 (0.020/0.070) | 0.100 | 0.045 | 0.045 | false/false/false/none |
| product_refutation_64 | 0.612 | 0.289 (0.027/0.233) | 0.287 (0.027/0.233) | 0.315 (0.031/0.256) | 0.302 | 0.084 | 0.083 | false/false/false/none |
| guarded_fix_8 | 0.015 | 0.053 (0.030/0.022) | 0.040 (0.026/0.014) | 0.053 (0.035/0.017) | 0.055 | 0.043 | 0.045 | true/none/none/none |
| guarded_fix_16 | 0.009 | 0.048 (0.033/0.015) | 0.049 (0.033/0.015) | 0.058 (0.038/0.019) | 0.057 | 0.047 | 0.046 | true/none/none/none |
| guarded_fix_32 | 0.010 | 0.066 (0.046/0.019) | 0.068 (0.048/0.020) | 0.076 (0.053/0.022) | 0.076 | 0.055 | 0.055 | true/none/none/none |
| cofix_observations_8 | 0.005 | 0.039 (0.024/0.016) | 0.039 (0.022/0.016) | 0.045 (0.026/0.019) | 0.046 | 0.037 | 0.037 | true/true/true/none |
| cofix_observations_16 | 0.006 | 0.050 (0.025/0.026) | 0.047 (0.025/0.023) | 0.053 (0.028/0.025) | 0.056 | 0.037 | 0.038 | true/true/true/none |
| cofix_observations_32 | 0.007 | 0.062 (0.025/0.037) | 0.062 (0.024/0.036) | 0.089 (0.037/0.049) | 0.075 | 0.037 | 0.040 | true/true/true/none |
| beta_8 | 0.002 | 0.002 (0.000/0.000) | 0.002 (0.000/0.000) | 0.002 (0.000/0.000) | 0.009 | 0.002 | 0.002 | true/true/true/true |
| beta_16 | 0.004 | 0.004 (0.000/0.000) | 0.004 (0.000/0.000) | 0.005 (0.000/0.000) | 0.005 | 0.004 | 0.004 | true/true/true/true |
| beta_32 | 0.011 | 0.011 (0.000/0.000) | 0.014 (0.000/0.000) | 0.012 (0.000/0.000) | 0.011 | 0.011 | 0.010 | true/true/true/true |
| beta_64 | 0.041 | 0.043 (0.000/0.000) | 0.043 (0.000/0.000) | 0.048 (0.000/0.000) | 0.043 | 0.041 | 0.043 | true/true/true/true |
| mul30 | 8.864 | 22.891 (3.542/19.348) | 22.625 (3.625/19.000) | 23.283 (3.692/19.589) | 22.982 | 1.936 | 1.769 | true/true/true/true |
| mul100 | 292.452 | 3489.163 (1037.274/2442.256) | 3558.864 (1071.336/2460.241) | 3522.486 (1057.554/2442.205) | 3512.996 | 24.599 | 24.768 | true/true/true/true |
| fold200 | timeout | timeout | timeout | timeout | timeout | 765.743 | 798.944 | timeout/timeout/timeout/true |
| rev1000 | timeout | timeout | timeout | timeout | timeout | 413.265 | 347.597 | timeout/timeout/timeout/true |
| map200 | 13.072 | 152.192 (150.061/1.889) | 152.413 (150.351/2.128) | 155.040 (152.761/2.170) | 147.369 | 30.224 | 30.340 | true/none/none/true |
| fold10_delta | 0.509 | 3.161 (0.137/3.007) | 2.340 (0.136/2.204) | 3.506 (0.149/3.356) | 2.682 | 0.194 | 0.197 | true/true/true/true |
| open_mul | 0.114 | 0.225 (0.167/0.055) | 0.204 (0.160/0.041) | 0.246 (0.181/0.067) | 0.224 | 0.143 | 0.135 | true/none/none/none |
| A1_fin_proofs | 160.816 | 25.668 (23.960/1.705) | 25.027 (23.709/1.354) | 28.308 (25.687/2.640) | 27.328 | 26.631 | 26.376 | true/none/none/true |
| A2_fin_proj | 1659.310 | 5.449 (4.656/0.801) | 5.124 (4.482/0.646) | 5.740 (4.759/0.980) | 5.450 | 6.961 | 7.346 | true/none/none/true |
| A3_fin_free | 1682.984 | 4.900 (3.856/1.044) | 4.291 (3.731/0.546) | 5.209 (4.038/1.168) | 4.548 | 5.785 | 5.979 | true/none/none/true |
| B1_search_proofs | 25.684 | 18.279 (16.865/1.401) | 18.532 (17.096/1.434) | 17.668 (16.301/1.361) | 17.755 | 12.668 | 10.016 | true/none/none/true |
| B3_search_free | timeout | 3.608 (0.621/2.985) | 0.760 (0.660/0.100) | 1.139 (0.750/0.390) | 0.885 | error | 6.523 | timeout/none/none/error |
| C1_gcd_wf | 443.290 | timeout | timeout | timeout | timeout | 16.536 | 14.969 | true/timeout/timeout/true |
| C2_vrev | 59.788 | timeout | timeout | timeout | timeout | 21.242 | 3.896 | true/timeout/timeout/true |
| D_pfilter | 657.412 | timeout | timeout | timeout | timeout | 3298.059 | 6.883 | true/timeout/timeout/true |
| E2_tauto | 210.147 | timeout | 0.601 (0.195/0.406) | – | – | 84.059 | 0.653 | true/timeout/true/true |
| kchain20k | timeout | 7451.024 (7416.249/34.771) | 7527.647 (7494.895/32.832) | – | – | 41.495 | 41.892 | timeout/true/true/true |
| kchain100k | timeout | timeout | timeout | – | – | 215.689 | 216.715 | timeout/timeout/timeout/true |
| fold_Nadd | timeout | timeout | – | – | – | – | – | timeout/timeout/–/– |

**Unary vs int**: within noise on every row both runs reached (e.g. vlazy int/unary: mul30 22.9/23.3 ms, mul100 3489/3522 ms,
beta_64 0.043/0.048 ms); numerals are not where the time goes (below).

### 6.1 Why vlazy/veager are 10–180x slower than evalue (root causes, measured)

perf (`--call-graph dwarf`) on single runs of the extracted harness, then two controlled experiments.

1. **Load: the verified front end's leaves walk is quadratic.**  `LazyEngine.reduce_front` alone: mul100
   1130 ms, kchain20k 7848 ms; the prototype's load on the same rows: 13 ms, 25 ms.  96% of the samples are
   `Datatypes.app` under the front end: `LazyFront.leaves_at` builds `app (lv f) (concat (map lv args))`
   at every application node, copying the child list at every level: O(depth²) on deep spines (quoted
   numerals, constant chains).  This is B2's "bottleneck 2"; the prototype already uses the accumulator
   `ValueEngine.leaves_acc` (ValueEngine.v:55-57 cites V3's lemma `leaves_at … = leaves_acc … []`).
2. **Run: a weak-head readback after every `whnf` and `unfold1`.**  `VGWhnf.vstep` (in `vloop`, every
   `whnf`) computes `LazyReadback.trbw w` (a readback of the forced value to an IL term, by `dsubst` =
   `isubst ∘ strip`) only to ask `ValueCofix.credex` whether a cofixpoint sits under a projection, and
   `VGUnfold1.vunfold1` computes `trbw w'` only to test that it is `Some`.  perf: `IL.isubst` + `IL.strip`
   = 68% of mul100 (the term-boundary O(n²) pattern, (b) of the coordinator's list).  Experiment (diagnostic
   build, both readbacks skipped; same verdicts on these rows, which have no cofixpoint): cmp mul100 2486 → 21 ms
   (evalue 15.6), mul30 20.2 → 1.6 (evalue 1.3), fold10_delta 3.0 → 0.12 (evalue 0.07).  So the readbacks are
   ≈99% of the run phase.
3. Not the cause here: (a) the per-operation `vlink` rebuild (V6a review N6) is real
   (`vthunk`/`vapply`/`vunfold1`/`vwhnfc` each call `tlink`, i.e. a fresh table with fresh slot thunks: no
   sharing of global values across operations), but `tlink`/`pt_set` are <1% on these rows and with the
   readbacks removed the run is within 1.5x of the prototype; it should still be fixed (store the table in
   `vprog` once per load, as V6a's `vp_Gon`), and it will matter on δ-heavy rows once 1 and 2 are gone.
   (c) memoisation: `Thunk` is `Lazy.t` on this path (`CamlinternalLazy.force_lazy_block` in the profile).
   (d) unary arithmetic: unary = int within noise.  (e) the load is once per comparison problem, as the prototype.
   veager ≈ vlazy because both causes are in the shared front end and readback, not in the δ strategy.

**Proposed fixes and their proof impact.**
- (1) `closure`/`closure_step` use an accumulator `leaves_acc` (the prototype's); one lemma
  `leaves_at lvl Σ d t = leaves_acc lvl Σ d t []` (V3 proved it for the prototype) and a rewrite where the
  front-end proofs unfold `closure_step` (LazyFrontFacts/Total/Ok).  Small, local.
- (2) `vstep`: test the forced value cheaply first (an accumulator `TAproj` whose scrutinee's head is a
  cofixpoint atom, the prototype's `is_cofix_value`) and read back only then; proof: a lemma that `credex` of
  the readback of any other weak head is `None` (VGWhnf, and ValueWhnf for eager).  `vunfold1`: drop the
  `trbw` test, proving it always succeeds on the held (well-formed, non-⊥) value from the existing soundness
  (`whnf_sound` gives a decoding).  Medium, in VGWhnf/VGUnfold1 (+ eager copies), no spec change.
- (3) store the δ-off link table in `vprog` at load (V6a's `vp_Gon` pattern); proofs switch `f_vlink P Er n`
  to the stored table's invariant at `vp_fuel`.  Overlaps V6a's files: coordinate (V6a first, or this on lv-V7 in
  the same style).

### 6.2 None where evalue decides (A1, A2, A3, map200; B1 likely the same)

Engine traces (diagnostic program over the extracted operations): on these rows goal 1's δ steps are
`HConst [FApp]` → `HConst [FApp; FFix]` → `HConstruct [FApp]`: after one `unfold1` the verified engine
exposes a fixpoint stuck on a constant recursive argument (an `FFix` frame); the prototype's `vunfold1`
(`TAfix` case) unfolds the recursive argument and re-runs the fixpoint in the same step, so it never shows the
frame.  A view with an `FFix` frame is a LIMIT of the driver (FINAL.md §6), hence `None` (cmp ≈1 ms,
`bot=1` in the TSV).  Inferred from the code and the traces, not from a trace inside the block.  Fix options:
make the verified `unfold1` step under `TAfix` as the prototype (engine + VGUnfold1 proofs), or lift the
`FFix` LIMIT in the driver.

## 7. LIMITs and fallback

At the checker's fuel a `None` is a LIMIT, never fuel (§0 F4).  Fallback counts in §5; rows answering `none`
in §6 (guarded_fix_*: the FFix LIMIT as in V1; A*/B1/map200: §6.2).  The checker accepts there (fallback),
`make test` identical.

## 8. Step 7 (binary indices): not done; recommendation

Stopped by the coordinator's instruction after §6.1 (unary = int within noise; the profile shows no numeral
cost).  Partial work on local branch **`lv-V7-gidx-wip` (7f2414056, does not build)**: il2 fully converted and
building on its own (`il2/GIdx.v`; `Iatom`/`TAid`/`Aid`/thunk tags, `f_delta`, `glob`/`gcode`, `gget/gset`
keyed directly, `tlink` over `gidx_seq`, `iscoped`'s bound; the linker termination proof adapted);
lazy/theories: LazyIndex (`gindex`/`garr`), LazyFront (atom tables, `lp_ngi`, `lazy_checks`), LazyReadback,
LazyFrontFacts/Total, LazyEngineProofs, ValueDepth (`tb_at` over `gidx`), ValueCofix, ValueOrigin, and the
V1 prototype build in a scratch copy.  Remaining: the engines VG*/Value* (Instance, View(Holds), Steps,
Whnf, Inject, Unfold, LoadTotal, …), ctor/ind/inst/proj tables (still `nat`), bench and pipeline.
**Recommendation**: do fixes (1)–(3) first; re-measure unary vs int; run step 7 only if a gap remains.

## 9. Files

lazy/theories: ValueSpec.v, ValueDriverBlock.v (new), ValueDriverSound.v, ValueDriverLazy.v, ValueDriverEager.v,
ValueLazy.v, ValueEager.v, ValueElaboration.v (new), LazyFront.v, LazyFrontFacts.v, LazyFrontTotal.v,
LazyFrontOk.v, LazyFrontEnv.v, LazyEngine.v, LazyEngineProofs.v, EngineDriverM.v, ValueEngine.v; lazy/_RocqProject.in.
safechecker/theories: TemplateAnnotationSearch, TemplateEnvWalk, TemplateEnvCheck, TemplateIndCheck,
TemplateUnboundedChecker, TemplateQuoteCheck, two test files, and 20 completeness/stability files.
pipeline: Driver.v, Inputs.v, main.ml, run_tests.sh, Makefile; top Makefile.  lazy/bench: BenchAll.v,
BenchExtract.v, gen_unary.py (new), harness.ml, build_harness.sh, run.sh, Makefile, results/v7-*.tsv.
lazy/il2: unchanged on lv-V7 (`git diff ce630b750..HEAD -- lazy/il2` empty).

## 10. lv-V67 (coordinator's follow-up, 2026-10-22 afternoon)

- Branch `lv-V67` = lv-V7 (e4335b10f) + `git merge lv-V6a` (3576a436a): merge commit **30cd1a3ba**.
  Conflicts: ValueSpec.v header (now "v6.14-split"), bench/harness.ml sides (both sets), BenchRows.ml (theirs).
  lazy/ and pipeline rebuild; Print Assumptions identical to lv-V7 (checker 40, theorem 36, run_checker_*
  41 = 40 + infinite_fuel, all sets equal); `make test` 0 failures for old/lazy/eager, identical verdicts.
- Refined attribution (diagnostic build, mul30/mul100 vlazy, cmp column):
  skipping only `VGWhnf.vstep`'s readback: mul100 2459 → 23 ms, mul30 20.0 → 1.7 ms;
  skipping only `VGUnfold1`'s `trbw w' = Some _` test: no change (2459 / 20.0 ms).
  So the run-phase cost is entirely the readback in `vstep` (every `whnf`); the `vunfold1` test and
  the per-operation `vlink` are not measurable on these rows.
- **Fixes 2 and 3: done, see §11** (66f10a116, e63c9fcb9).  The plan as it was written (kept for the record):
  `vstep P w := if vcofix_possible P w then <current body> else Some None`, with `vcofix_possible` a
  value-level walk mirroring `ValueCofix.credex` (through `TAfix` recursive arguments, `TAswitch`
  scrutinees, `TAproj` scrutinees; true at a cofixpoint encoding atom, and conservatively true at any
  thunk/closure it cannot inspect).  Proof obligation, VGWhnf (and ValueWhnf for eager): `vcofix_possible P w
  = false -> trbw w = Some x -> credex … x = None`, by induction on the accumulator nest following
  `trbws`'s cases; nothing else changes (vstep's spec lemmas only use the `credex = None` branch).  Fix 3 as
  the coordinator described (vp_G stored, `f_vlink` at `vp_fuel`, mono via `gtle` reflexivity), lower priority.

### 10.1 Fix 1 (§6.1 cause 1): the linear leaves walk (branch `lv-V7-front`, 7c09b9a9b and 2592fbeb6; merged into `lv-V67` after fixes 2/3/2b, see §12)

**Change.**  `LazyFront.closure` and `closure_step` run `leaves_acc` (the prototype's accumulator walk, moved
from ValueEngine.v into LazyFront.v; ValueEngine uses it from there) through `body_leaves`; `leaves_at` stays the
specification everywhere else.  The prototype's copy was *not* `leaves_at` with an accumulator: its cofixpoint
case dropped the `ACofix j` leaves (`j < #|mfix|`) that `leaves_at` emits (the "V3 lemma" cited in ValueEngine's
header did not hold for it).  `leaves_acc` now emits them (`map … (seq 0 n) ++ …`, linear), so the prototype's
`vload` also gets those atoms (they were missing from its tables; evalue on cofix rows not re-measured).
**Proofs** (LazyFrontFacts.v): `leaves_acc_app : leaves_acc lvl Σ d t acc = leaves_at lvl Σ d t ++ acc`
(induction on the level, then `ast_ind`; per-constructor unfolding lemmas `la_app/la_fix/la_cofix/la_case`),
`leaves_acc_nil`, `body_leaves_eq`, and `closure_step0` (the old `closure_step`, with `leaves_at`) with
`closure_step_eq : closure_step Σ Γ lvl s = closure_step0 Σ Γ lvl s`.  The front-end proofs that unfolded
`closure_step` (LazyFrontFacts/Total: 12 sites) now `rewrite closure_step_eq; unfold closure_step0`; those that
unfolded `closure` (Facts/Total/Ok: 4 sites) add `rewrite leaves_acc_nil`.  No other file changes; no
statement change outside these internal lemmas; fuel and search bound untouched.

**Assumptions** (Print Assumptions probe over this branch's lazy build and pipeline/Driver.v, sorted
names compared with §2's list): `template_direct_verdict_lazy/_eager`, `template_direct_verdict_block_lazy/_eager`,
`lazy_comparator_answer`/`eager_comparator_answer`: 36 each, exactly §2's 36; `run_checker_sprop_lazy/_eager` =
`run_checker_sprop`, `run_checker_prop_lazy/_eager`: 41 each (§2's 40 + `infinite_fuel`), unchanged.  No
`Admitted`/axiom added.  Build: MetaRocq `.vo` read-only from ../Rocq4All-v7 (absolute `-R`, WP-V6a §9 recipe);
clean `lazy/` build 3:09 before, full rebuild after exit 0.

**Measurements** (single runs, `harness run ROW SIDE 1`, machine shared with another executor's benchmark,
load average ≈7; ms; load = `reduce_front`, the prototype's for evalue):

| row | side | load before | load after | total before | total after |
|---|---|---|---|---|---|
| mul100 | vlazy | 1071.6 | 9.7 | 3607.0 | 2465.2 |
| kchain20k | vlazy | 8348.1 | 15.7 | 8389.7 | 48.2 |
| mul100 | veager | (1071, §6) | 10.2 | – | 2469.2 |
| kchain20k | veager | (7495, §6) | 15.0 | – | 42.7 |
| mul100 | evalue | – | 10.0 | – | 26.6 |
| kchain20k | evalue | – | 14.9 | – | 44.8 |

The verified load is now the prototype's (mul100 9.7 vs 10.0, kchain20k 15.7 vs 14.9); kchain20k's total is
within 10% of evalue; mul100's remaining time is the run phase (§6.1 cause 2, the readbacks).  perf
(`harness prof kchain20k vlazy 20`, dwarf-less `-g`): `Datatypes.app` no longer appears; the front end's
remaining symbols (`LazyFront.map`, `st_leaf`, `tr`, `lv`) are ≈1% each, no other quadratic list pattern in the
load path (the samples are GC and the run's `IL.isubst`/`IL.strip`).  The bench extraction (`extracted/`) and
`_build/` (harness) were regenerated on this branch.

## 11. Fixes 2 and 3 (lv-V67, executor, 2026-10-22 evening)

Commits on `lv-V67`: **66f10a116** (fix 2), **e63c9fcb9** (fix 3), **20d8ae3ea** (bench extraction and
harness regenerated; `lazy/bench/results/v7-fix23-{before,fix2,after}.tsv`), **4394f4fff** (fix 2b, §11.3),
and the commit of this packet (bench regenerated at 4394f4fff, `results/v7-fix23-after2b.tsv`).
**Not merged at the time of this section: `lv-V7-front` (fix 1, §10.1; merged afterwards, §12).**  The coordinator asked for the merge before the after-measurements;
`git merge lv-V7-front` was refused by this session's permission layer (it treats another executor's branch
as a shared resource), so the after-numbers below have fix 1 absent (load still quadratic).  The merge should
be clean on the Rocq side: fix 1 touches LazyFront*.v and ValueEngine.v, fixes 2/3 touch neither; conflicts
expected only in this file (both add a §10/§11: keep both, renumber) and in the generated bench files (take a
regeneration).  A `git stash` entry ("generated bench artifacts of the pre-fix lv-V67 build") holds the
before-build's generated files; it can be dropped.

### 11.1 Fix 2: `vstep` reads back only when a projected cofixpoint is possible

`ValueWhnf.v` section B0 (shared by the eager and the lazy instance; VGWhnf uses it qualified):
`vcofix_possible Tc ng : tvalue -> bool`, a structural walk over the value along the positions `credex`
descends: a stuck projection (`Taccu (TAproj p c) _`) answers `vhead_cofix c || vcofix_possible c`
(`vhead_cofix`: may `c`'s readback have a cofixpoint-encoding atom at its head; for a global atom it looks the
atom up, `g < ng` and `tb_atom_of Tc g = ACofix _ _`); a stuck match (`TAswitch`) recurses into the scrutinee;
a stuck fixpoint (`TAfix r fp`) recurses into the recursive argument `r` when `fp` is the fixpoint (or its pap)
whose arguments stop exactly before it (`vrarg_at`), else `true`; `false` at the value-level weak heads whose
readback `credex` cannot enter (λ-closure, pap of a λ-closure, fixpoint, block, product, global thunk, stuck
application of an atom or constructor, `Tbot`); conservatively `true` elsewhere (a local thunk's code, a
closure whose code is not a λ, `TAclos`/`TAlet`/`TAapp`).  No fuel, no bound.  `vstep P w := if
vcofix_possible … w then vstep_rb P w else Some None` (`vstep_rb` = the old body).

Proof: `vcofix_possible_none : vcofix_possible Tc ng v = false -> trbw v = Some x -> credex Tc ng x = None`
(structural fixpoint on `v`, case by case on `trbw`'s equations; helpers `vcp_credex_nonfix` (an application
spine whose head is neither an application nor a fixpoint keeps `credex = None`), `vcp_credex_fix` (a fixpoint
spine whose recursive argument has `credex = None`), `vhead_cofix_none` (`cofix_unfold = None`),
`vcp_dsubst_fix`, `vcp_drop_lams_lam`).  Hence `vstep_eq : vstep P w = vstep_rb P w` (both instances), and
every proof that unfolded `vstep` now does `rewrite vstep_eq; unfold vstep_rb` (VGWhnf/ValueWhnf,
VG/ValueHeadFixed, VG/ValueLoadTotal, VG/ValueIdem, VGUnfold1, VGViewHolds: 15 sites).  No statement changed.

Kernel/il2 check: the kernel never reads a term back to find a cofixpoint; `knr` sees the `FCoFix` head with
the `Zproj`/`ZcaseT` frame on the stack (`cClosure.ml`).  The walk is that decision made on the value (its head
and stuck spine), the readback being kept only for the rare case where it answers `true` (the step itself still
re-evaluates from the code, the departure ValueCofix documents).  Deciding from the head alone (`true` only at a
stuck projection/match of a cofixpoint atom) would need a stronger invariant (that a stuck projection's
scrutinee is itself a weak head), which the instance's `twf` does not give for thunks; the conservative walk
needs none.

### 11.2 Fix 3: the δ-off (machine-flags) link table stored in `vprog`

`VGInstance.vprog` gets `vp_G` and `vp_G_eq : vp_G = vlink (if vp_delta then lp_F else nodelta lp_F) vp_fuel
vp_P` (erased); `mkvprog` is a notation filling it (`vp_G_vF : vp_G P = vlink (vF P) (vp_fuel P) (vp_P P)`).
The eager `ValueInstance.vprog` likewise (`vp_G = vlink vp_fuel vp_P`; the record is now `mkvprog'`, `mkvprog`
a notation).  On `vp_G`: the goals' suspensions (`vsthunk`, in `vload`), `inject`'s suspensions (`vsusp`),
`vapply`, `vplug`'s frames (VG/ValueSteps), the cofixpoint step's thunk (`vthunkc`); `vunfold1` already ran
on `vp_Gon` (V6a) plus `vwhnfc`.  So a constant's δ-off slot is forced once per program, across operations.
Proofs: `f_vG` / `G_link_ok` (`gtab_ok` of the stored table, from `f_vlink`/`link_ok` at `vp_fuel` by
`vp_G_eq`), `gtle_G` (the mono clauses: the same table at both fuels), `vsthunk_eq`, `vload_eq`,
`vthunkc_eq` (equations to the old forms, so `vload_inv`, load/totality statements and their proofs are
unchanged; `vload_eq` holds by computation).  20 files, no statement change.  Note: an operation at fuel `n`
now forces slots at the load fuel `vp_fuel P` (as the goals' suspensions always did); the spec's
`load_total` is stated at the load fuel, so nothing is lost.

### 11.3 Fix 2b: `vunfold1`'s exit test without the readback

`VGUnfold1.vul` tested its answer with `match trbw w' with Some _ => …` (the DEPARTURE kept from v6: the
spec's `unfold1_mono` has no hypothesis on `v`, and a declined value carries over to a `tle`-bigger one only
with a defined readback).  Diagnosis (OCaml-instrumented copy of the harness, not committed): on D_pfilter and
church_exp (vlazy) the FIRST exit test never finished (> 15 s in one `trbw`; perf: `IL.strip` + `IL.isubst`
+ `trbw` 83 %).  Change: `vdef : tvalue -> bool`, a walk mirroring `trbw`'s success conditions without
building a term, `vdef_iff : vdef v = odef (trbw v)` (structural mutual fixpoint; `trbw_pap_def`,
`forallb_trbws`), `vdef_trbw`; exit `if vdef w' then Some w' else None`; the four proof sites
(`vul_trbw`, `vul_holds`, `vul_decline_trbw`, `vul_mono`) use `vdef_trbw`/`vdef_iff`.  No statement
change.  Effect: fold10_delta vlazy cmp 0.224 → 0.093 ms (= evalue-on 0.082); **D_pfilter and church_exp
(vlazy) still time out**: the instrumented copy shows the first `vdef` walk does not finish either (perf:
`vdef` 79 %, `forallb` 21 %).  So the value's TREE (thunks' ghost environments, shared as a DAG in memory)
is itself exponential: any whole-value test is infeasible there.  **Next step (not done)**: the exit test
must look only at what `unf_none_tle`/`vwhnfc_tle` need (the spine positions `vunf` inspects), or
`unfold1_mono` gets a `holds` premise (spec change: user decision), after which `trbw_total` gives the
readback without a test (the §6.1 plan).  The same exponential tree would hit `vstep_rb` whenever
`vcofix_possible` answers `true` on such a value (not observed on these rows: 0 calls), and `decode`.

### 11.4 Acceptance

- **Print Assumptions** (probe over the build at e63c9fcb9 and again at 4394f4fff, identical: lazy/ + pipeline/Driver.v rebuilt): `unified_main_bounded_sound`
  36, `template_direct_verdict_lazy`/`_eager` 36 (the three sets equal, = §2's 36 by name);
  `unified_main_bounded (resources_without_fuel quoted_resources)` 40 = with `lazy_resources 0` (same set);
  `quoted_prop_resources` 40 = with `eager_resources 0` (same set); `run_checker_sprop` =
  `run_checker_sprop_lazy` = `run_checker_sprop_eager` 41, `run_checker_prop_lazy` = `_eager` 41 (§2's 40 +
  `Driver.infinite_fuel`).  No `Admitted`/`admit`/new axiom.
- **`make -C pipeline test`** (at e63c9fcb9 and at 4394f4fff): 0 failures with `R4A_ENGINE=` (old), `lazy`, `eager`; the three outputs with
  timings stripped are identical.
- **Pipeline fixtures** (at e63c9fcb9; single runs, s / max RSS MB, old · lazy · eager): synthetic_500 0.37/97 · 0.37/98 ·
  0.40/98; synthetic_2000 2.20/331 · 2.20/333 · 2.22/331; stdlib_nat (REJECT, `--prop` as in the manifest; under `--sprop` all three take ≈ 0.20 s, §13.2) 0.74/43 · 0.46/42 · 0.45/42;
  le_trans, logic 0.00/11 each; DirectImport 0.02/15 · 0.02/14 · 0.02/14; QuotImport 0.02/15 · 0.02/15 ·
  0.03/15.  Same verdicts; within noise of §5 (the tests convert rarely).

### 11.5 Bench (single runs, `harness run ROW SIDE 1`, timeout 60 s, machine shared, load ≈ 7)

ms; vlazy/veager: total (load/cmp); before = lv-V67 5753db07d, after = 4394f4fff (fixes 2+3+2b, **no fix 1**;
`v7-fix23-after.tsv` has e63c9fcb9 = fixes 2+3, same within noise except fold10_delta vlazy cmp 0.224);
evalue-on is the prototype (unchanged code: its two columns are the noise).

| row | old before / after | vlazy before | vlazy after | veager before | veager after | evalue-on before / after |
|---|---|---|---|---|---|---|
| mul30 | 14.1 / 15.2 | 23.4 (3.67/19.8) | 5.74 (4.48/1.25) | 23.3 (3.77/19.6) | 5.82 (4.61/1.21) | 9.80 / 9.96 |
| mul100 | 299 / 300 | 3529 (1053/2476) | 1211 (1188/22.5) | 3560 (1055/2505) | 1125 (1107/18.1) | 24.5 / 25.1 |
| kchain20k | timeout / timeout | 7996 (7956/39.5) | 8266 (8233/32.9) | 7507 (7476/30.7) | 8176 (8139/37.2) | 41.8 / 45.4 |
| fold10_delta | 0.498 / 0.595 | 11.1 (0.137/11.0) | 0.239 (0.146/0.093) | 13.3 (0.139/13.1) | 0.219 (0.141/0.076) | 0.195 / 0.224 |
| D_pfilter | 650 / 688 | timeout | timeout | timeout | 14.2 (0.439/13.8) **none** | 13.5 / 13.7 |
| E2_tauto | 212 / 226 | 0.621 (0.208/0.412) | 0.673 (0.229/0.442) | 0.621 (0.213/0.406) | 0.672 (0.240/0.429) | 0.661 / 0.708 |
| fact8 | 4736 / 4904 | timeout | timeout | timeout | timeout | 116 / 117 |
| church_exp | 3014 / 3120 | timeout | timeout | timeout | 4348 (4297/50.9) | 62.0 / 60.2 |
| shared_let | 1013 / 1029 | 21415 (7735/13680) | 7971 (7924/47.1) | 21058 (7716/13342) | 8109 (8071/38.1) | 56.1 / 54.0 |

Fix 2 alone (66f10a116, `v7-fix23-fix2.tsv`) gives the same cmp column as fixes 2+3 within noise (mul100
vlazy 18.3, mul30 1.37, fold10_delta 0.231, shared_let 50.0 ms): fix 3 is not measurable on these rows, as
expected; fix 2b moves fold10_delta vlazy (0.224 → 0.093).
Verdicts: unchanged where both answered; D_pfilter veager went from timeout to `none` (a LIMIT: the
answer is a fallback, not a wrong verdict).

**Reading.**  The run phase is now at the prototype's level: cmp mul100 18–23 vs evalue-on 16, mul30 1.2 vs 9.3,
fold10_delta 0.08–0.09 vs 0.08, kchain20k 33–37 vs 30, shared_let 38–47 vs 37, church_exp (veager) 51 vs 46,
E2_tauto equal.  What remains is the load (fix 1, §10.1, measured separately on
`lv-V7-front`: mul100 1072 → 9.7 ms, kchain20k 8348 → 15.7 ms), which dominates every row above that is not
sub-millisecond.  Open rows: D_pfilter, fact8, church_exp on vlazy, fact8 on veager (timeouts at 60 s, see
§11.6).

### 11.6 Remaining timeouts

- D_pfilter, church_exp (vlazy): the exit test of `vunfold1` (§11.3), > 300 s before fix 2b.
- fact8 (veager, 300 s run at e63c9fcb9): 64.8 s, load 64.7 s, cmp 111 ms (evalue-on: 76 ms): fix 1.
- fact8 (vlazy): not separated (load as veager's, plus the §11.3 test).

## 12. lv-V67 final: fix 1 merged, fix 2c, measurements (executor, 2026-10-22 night)

### 12.1 Merge of `lv-V7-front` (fix 1, §10.1) into `lv-V67`

Conflicts: this file only (both sides added a §10; fix 1's section is now §10.1, §11 unchanged) and the
generated `lazy/bench/_build/harness{,.ml}` (taken from `lv-V67`, then regenerated).  No source conflict.
After the merge: `lazy/` clean rebuild (`make mrproper`, Makefile.rocq regenerated, `-j8`, 2:51) and
`pipeline` (`make all`) exit 0.  **Print Assumptions** (probe = the §11.4 one over lazy/ + pipeline/Driver.v):
output byte-identical to the §11.4 run at 4394f4fff (`unified_main_bounded_sound`,
`template_direct_verdict_lazy/_eager` 36; checker old/lazy (sprop) and old/eager (prop) 40, same sets;
`run_checker_*` 41).  **`make -C pipeline test`**: 0 failures for old, lazy, eager; outputs with timings
stripped identical.  Bench extraction (`make -C lazy/bench coq`) and harness regenerated: `extracted/` equals
the merge's (fix 1's) files, only the harness binary changed.  Smoke run (single, load ≈ 6, ms total
(load/cmp)): mul100 vlazy 26.9 (9.4/17.5), veager 27.8, evalue-on 26.4; kchain20k vlazy 43.4 (14.8/28.6),
veager 43.0, evalue-on 44.7.

### 12.2 Fix 2c (option A of §11.3): `vunfold1`'s exit test reads only the spine

Commits **191317c22** (VGUnfold1.v) and **3c777b046** (bench regenerated).  No spec change: ValueSpec.v,
the clauses' statements (`unfold1c_holds/_rigid/_progress/_mono`) and every file but VGUnfold1.v untouched.

**What the exit test has to establish.**  The test exists only for `vul_mono` (the clause `unfold1c_mono`:
no hypothesis on `v`): a declined intermediate value `a` and the answer `w'` must carry their behaviour over to
a `tle`-bigger value.  The readback is used there for exactly three things: (i) `unf_none_tle` (a decline of
`vunf` survives `tle`) reads only that no `Tbot` sits at the positions `vunf` descends (a stuck
projection's/match's scrutinee, a stuck fixpoint's recursive argument and the fixpoint itself); (ii)
`vloop_tle'` (the instance's `whnf` from a `tle`-bigger start) needs the first `vstep` to agree, which
`vstep_eq` gives from the readback when `vcofix_possible` answers `true`, and which, when it answers `false`,
follows from the same spine condition (`vcofix_possible` reads only the spine and the heads there);
(iii) the answer's decoding is preserved, which needs only `trbw_mono` under the hypothesis that the
decoding exists (`unfold1c_mono`'s conclusion is an implication from `vdec … v' = Some u`).

**Change.**  `vexit_ok P w := vspine_ok w && (if vcofix_possible … w then vdef w else true)` replaces
`vdef w'`.  `vspine_ok`: `false` at `Tbot`, recursion into `TAproj`/`TAswitch` scrutinees and the `TAfix`
recursive argument (`false` if the fixpoint is `Tbot`), `true` elsewhere: the spine's length, never an
environment, argument list or thunk's ghost environment.  `vdef` runs only where `vstep` has just read the
same value back (its last step answered "stuck" after a readback), so it costs no more than that step.
Kernel: `cClosure`'s `knr`/`whd_stack` decide from the head and the stack; this is the same information.

**Proofs** (VGUnfold1.v, section Spine): `trbw_spine` (a value with a readback passes `vspine_ok`),
`vspine_tle`, `vhead_cofix_tle`, `vcp_tle` (`vcofix_possible = false` survives `tle` on a `Tbot`-free spine),
`vexit_tle`, `vexit_ok_iff`, `trbw_exit` (every value with a readback, hence every held value by
`trbw_total`, passes: no answer is lost w.r.t. the old test), `unf_none_spine` (`unf_none_tle` with the
spine for the readback).  `vloop_tle'`/`vwhnfc_tle` take `vexit P a` instead of `trbw a = Some x`;
`vul_decline_trbw` became `vul_decline_exit`; `vul_mono`'s conclusion is now `forall y, trbw v' = Some y ->
trbw v'' = Some y`; `unfold1c_mono`'s last line destructs the decoding.  `vul_trbw` (unused) removed.

**Acceptance.**  `lazy/` builds (`-j8`), `pipeline` rebuilt; **Print Assumptions** (the §11.4 probe):
byte-identical output to §12.1 / §11.4 (36 / 36 / 36; checker 40, same sets; `run_checker_*` 41).
No `Admitted`/`admit`/axiom/fixed bound; the loop's fuel is the driver's, only peeled.
**`make -C pipeline test`**: 0 failures for old, lazy, eager; outputs with timings stripped identical to each
other and to §12.1's.  First single runs (vlazy): D_pfilter 13.4 ms (`none`, bot = 1: the §6.2/§7 LIMIT, as
veager), church_exp 78.7 ms (`true`), fact8 146 ms (`true`); all three timed out (> 60 s) before.

### 12.3 Bench (single runs, `harness run ROW SIDE 1` = one warm-up + one timed run, timeout 60 s)

At 3c777b046 (fixes 1, 2, 3, 2b, 2c), one run per GC setting, run sequentially (default first, then
`ROCQGC=1`, Rocq's policy: 32 Mword minor heap, space_overhead 120).  Machine shared: 1-min load 8–11 during
the default run, 10–20 during the ROCQGC run (logged per row in the TSVs).  ms, total (load/cmp); "old" is
`template_compare` (the bench's baseline); evalue-on is the prototype (lazy δ, δ-on `unfold1`).

**default GC** (`results/v67-final-default.tsv`)

| row | old | vlazy (load/cmp) | veager (load/cmp) | evalue-on (load/cmp) | verdicts old/vlazy/veager/evalue-on |
|---|---|---|---|---|---|
| mul30 | 15.6 | 10.2 (0.696/9.49) | 9.26 (0.667/8.59) | 9.19 (0.784/8.41) | true/true/true/true |
| mul100 | 311 | 28.2 (9.7/18.5) | 30.7 (9.98/20.7) | 24.9 (9.67/15.2) | true/true/true/true |
| kchain20k | timeout | 43.4 (14.5/28.8) | 42.9 (14.8/28.1) | 45.5 (15.8/29.6) | timeout/true/true/true |
| fold10_delta | 0.483 | 0.333 (0.189/0.142) | 0.205 (0.125/0.078) | 0.201 (0.129/0.07) | true/true/true/true |
| D_pfilter | 668 | 14.2 (0.36/13.9) | 13.1 (0.356/12.7) | 13.3 (0.414/12.9) | true/none/none/true |
| E2_tauto | 218 | 0.62 (0.213/0.406) | 0.609 (0.206/0.403) | 0.674 (0.259/0.414) | true/true/true/true |
| fact8 | 5050 | 149 (47/102) | 145 (47.9/97.3) | 120 (44/76.4) | true/true/true/true |
| church_exp | 3277 | 75.9 (17.4/58.6) | 67.3 (18.6/48.7) | 61.9 (15.7/46.2) | true/true/true/true |
| shared_let | 1100 | 63.3 (20.2/43.1) | 56.7 (20.4/36.2) | 57.7 (19.9/37.7) | true/true/true/true |
| B3_search_free | timeout | 0.375 (0.356/0.018) | 0.374 (0.358/0.015) | 8.96 (0.36/8.6) | timeout/none/none/true |
| fold200 | timeout | 836 (21.9/814) | 894 (19.4/875) | 818 (18.3/799) | timeout/true/true/true |
| rev1000 | timeout | 369 (0.941/368) | 394 (0.939/393) | 377 (1.16/376) | timeout/true/true/true |
| A1_fin_proofs | 166 | 16.5 (16.5/0.042) | 18 (18/0.019) | 27.3 (9.43/17.9) | true/none/none/true |
| A2_fin_proj | 1668 | 1.36 (1.34/0.02) | 1.37 (1.35/0.018) | 13.4 (1.28/12.2) | true/none/none/true |
| C1_gcd_wf | 458 | 20 (17.3/2.71) | 21.6 (18.8/2.8) | 21.2 (17.5/3.73) | true/true/true/true |
| C2_vrev | 62.7 | 11.3 (1.4/9.85) | 11.1 (1.36/9.72) | 10.9 (1.07/9.85) | true/none/none/true |
| mr_string_of_nat | 203 | 2.02 (0.68/1.33) | 2.04 (0.647/1.39) | 10.2 (1.53/8.64) | true/none/none/true |
| open_add | 392 | 17.1 (7.1/9.95) | 11.4 (11.4/0.019) | 12.8 (4/8.78) | true/true/none/true |
| share_beta | 90.9 | 12.9 (1.2/11.7) | 11 (1.18/9.85) | 12.2 (0.996/11.2) | true/true/true/true |

**ROCQGC=1** (`results/v67-final-rocqgc.tsv`)

| row | old | vlazy (load/cmp) | veager (load/cmp) | evalue-on (load/cmp) | verdicts old/vlazy/veager/evalue-on |
|---|---|---|---|---|---|
| mul30 | 3.63 | 1.45 (0.68/0.763) | 1.42 (0.677/0.741) | 1.39 (0.692/0.694) | true/true/true/true |
| mul100 | 184 | 16.5 (7.4/9.1) | 16.7 (7.4/9.31) | 14 (6.42/7.62) | true/true/true/true |
| kchain20k | timeout | 21.3 (10.9/10.4) | 20.5 (10.1/10.3) | 22 (10.8/11.1) | timeout/true/true/true |
| fold10_delta | 0.412 | 0.23 (0.133/0.095) | 0.346 (0.201/0.143) | 0.389 (0.228/0.158) | true/true/true/true |
| D_pfilter | 455 | 5.46 (0.418/5.04) | 4.82 (0.368/4.45) | 6.07 (0.417/5.65) | true/none/none/true |
| E2_tauto | 198 | 0.672 (0.249/0.42) | 0.637 (0.221/0.415) | 0.7 (0.274/0.422) | true/true/true/true |
| fact8 | 4309 | 77.7 (32.2/45.5) | 77.5 (33.1/44.4) | 60.7 (28.5/32.2) | true/true/true/true |
| church_exp | 2642 | 41.8 (13.4/28.3) | 38.5 (13.9/24.6) | 31.9 (11.4/20.5) | true/true/true/true |
| shared_let | 786 | 37 (15.9/21.1) | 35.9 (14.5/21.4) | 31.2 (14.1/17.1) | true/true/true/true |
| B3_search_free | timeout | 0.481 (0.442/0.035) | 0.418 (0.395/0.019) | 11.4 (0.656/10.7) | timeout/none/none/true |
| fold200 | timeout | 564 (24.6/539) | 519 (16.4/502) | 505 (13.3/491) | timeout/true/true/true |
| rev1000 | timeout | 304 (0.94/304) | 305 (0.945/305) | 311 (1.23/309) | timeout/true/true/true |
| A1_fin_proofs | 109 | 4.99 (4.96/0.022) | 4.97 (4.94/0.032) | 14.3 (5.05/9.28) | true/none/none/true |
| A2_fin_proj | 733 | 1.27 (1.25/0.023) | 1.26 (1.23/0.026) | 3.66 (1.17/2.49) | true/none/none/true |
| C1_gcd_wf | 288 | 10.5 (8.47/2.04) | 10.8 (8.82/1.99) | 11.4 (9.6/1.78) | true/true/true/true |
| C2_vrev | 41.4 | 1.63 (1.09/0.542) | 1.68 (1.13/0.546) | 2.98 (1.08/1.9) | true/none/none/true |
| mr_string_of_nat | 157 | 0.845 (0.443/0.401) | 0.859 (0.443/0.415) | 1.76 (1.29/0.47) | true/none/none/true |
| open_add | 400 | 8.27 (3.71/4.55) | 3.86 (3.84/0.012) | 7.34 (3.41/3.93) | true/true/none/true |
| share_beta | 77.5 | 2.54 (1.11/1.43) | 2.49 (1.06/1.43) | 2.33 (1.03/1.29) | true/true/true/true |

**Reading.**
- No timeout left on the verified sides (vlazy/veager), with either GC; before fix 1 and fix 2c, D_pfilter,
  fact8, church_exp (vlazy) and fact8 (veager) timed out (§11.5/§11.6), and fold200, rev1000, C1_gcd_wf
  timed out on every verified side (§6).
- Where the verified block answers, it is at the prototype's level: total vlazy/evalue-on, ROCQGC=1:
  mul100 1.18, kchain20k 0.97, fact8 1.28, church_exp 1.31, shared_let 1.18, fold200 1.12, rev1000 0.98,
  C1_gcd_wf 0.92, share_beta 1.09, mul30 1.04 (default GC: 0.94–1.24; mul30's 10 ms under the default GC is the
  minor GC, 1.4 ms under ROCQGC on all three).  Load = the prototype's (fix 1); the remaining cmp gap is
  ≤ 1.4x (fact8 45 vs 32 ms, church_exp 28 vs 20 ms, ROCQGC).
- Against old (ROCQGC=1, rows where both answer): 7–300x faster (share_beta 78 → 2.5 ms, mul100 184 → 17,
  fact8 4309 → 78, church_exp 2642 → 42, E2_tauto 198 → 0.67), and old times out on kchain20k, B3, fold200, rev1000.
- Verdicts: never contradictory.  The verified block answers `none` (a LIMIT: the checker falls back, §7)
  on D_pfilter, B3_search_free, A1_fin_proofs, A2_fin_proj, C2_vrev, mr_string_of_nat (both sides), and
  open_add (veager only), where old and evalue-on answer `true`.  A1/A2 are §6.2's FFix-frame LIMIT;
  the others are not diagnosed here (same `none` on vlazy and veager: a driver/view LIMIT, not the δ
  strategy; open_add's veager `none` is presumably the eager instance's always-declining `unfold1` (WP-V6a N4 saw
  the same `none`); not re-diagnosed).

**Pipeline fixtures** (at 191317c22's pipeline build; single runs, s / max RSS MB, old · lazy · eager):
synthetic_500 0.37/96 · 0.36/97 · 0.37/98 (ACCEPT); synthetic_2000 2.15/331 · 2.20/332 · 2.26/331 (ACCEPT);
stdlib_nat 0.76/41 · 0.46/42 · 0.46/42 (REJECT); le_trans, logic 0.00/10–11 each (REJECT, as in §11.4);
DirectImport 0.02/13 each, QuotImport 0.02/14–15 each (ACCEPT).  Same verdicts across engines and as §11.4.

### 12.4 Open

- The `none` rows above (LIMITs, correct but falling back): §6.2's fix options (verified `unfold1` stepping
  under `TAfix` as the prototype, or lifting the driver's `FFix` LIMIT) and a diagnosis of D_pfilter, B3,
  C2, mr_string_of_nat.
- `vstep_rb` and `decode` still read back the whole value; on shared values like D_pfilter's they would be
  exponential when `vcofix_possible` answers `true` (not observed on these rows); the same spine idea
  (decide `credex` on the value) would remove the last readback from the run phase.
- Step 7 (binary indices, §8): not needed for these rows (load = the prototype's).

## 13. Merged base: lv-V67 + WP-FFix (executor, 2026-10-22 evening)

Base: b246fed96 = merge of `lv-V7-decl` (WP-FFix: the front-end closure loads the declared types) into
lv-V67 (V7 + V6a + fixes 1, 2, 2b, 2c, 3).  Commits on top: dfde28ae5 (harness rebuilt), 89c8271f8 +
a2c959385 (WP-FFix review cherry-picked, its doc changes), 6eaa7acdf + 59f66305b (WP-V7 review cherry-picked,
S1/S3/N3/N4/N8 and the response in WP-V7-review.md §5), this section.

### 13.1 Build, assumptions, tests

- `lazy/` clean rebuild (WP-V6a §9: `make clean`, `make mrproper`, `_RocqProject`/`Makefile.rocq`
  regenerated, `-j8`): **exit 0, 3:26 wall, 2.78 GB**, load ≈ 12.  `pipeline` (`make clean all`): exit 0, 1:05.
- **Print Assumptions** (the §11.4 probe: `unified_main_bounded_sound`, `template_direct_verdict_lazy/_eager`,
  the old/lazy/eager/prop checkers, `run_checker_*`): output **byte-identical** to bea20823b's (§12.2's run):
  36 / 36 / 36; 40 ×4 (same sets); 41 ×5.  Re-run after 59f66305b (comment edits in `il2/Thunk.v` and
  `pipeline/Driver.v`, `lazy/` and `pipeline` rebuilt): byte-identical again.
- **`make -C pipeline test`**: 0 failures with `R4A_ENGINE=` (old), `lazy`, `eager`; the three outputs with
  timings stripped are identical; same after 59f66305b.
- Bench: `make -C lazy/bench coq` + `build_harness.sh`: `extracted/` and `_build/*.ml` unchanged w.r.t. the
  merge (the merge already carried WP-FFix's re-extraction, and lv-V67's own sources were already extracted);
  only the harness binary changed (dfde28ae5).

### 13.2 Bench (single runs, `harness run ROW SIDE 1`, timeout 60 s, ROCQGC=1)

`results/v67-decl-rocqgc.tsv` (the 19 rows of §12.3) and `results/v67-decl-extra-rocqgc.tsv` (WP-FFix's rows
A3, B1, map200, guarded_fix_*).  The harness has no Rocq-GC mode of its own beyond `ROCQGC=1` (32 Mword
minor heap, space_overhead 120: Rocq's policy), so that is the setting.  Load average 7.5–10.2 (logged per
row).  ms, total (load/cmp); the last column is §12.3's ROCQGC=1 verdict and total.

| row | old | vlazy (load/cmp) | veager (load/cmp) | evalue-on (load/cmp) | verdicts old/vlazy/veager/evalue-on | §12.3 vlazy / veager |
|---|---|---|---|---|---|---|
| mul30 | 5.24 | 1.59 (0.814/0.78) | 1.68 (0.82/0.856) | 1.27 (0.606/0.664) | true/true/true/true | true 1.45 / true 1.42 |
| mul100 | 180 | 18.2 (8.54/9.62) | 17.7 (8.41/9.29) | 14.3 (6.88/7.38) | true/true/true/true | true 16.5 / true 16.7 |
| kchain20k | timeout | 22 (11.7/10.3) | 22.2 (12/10.2) | 18.9 (9.43/9.47) | timeout/true/true/true | true 21.3 / true 20.5 |
| fold10_delta | 0.402 | 0.239 (0.144/0.093) | 0.223 (0.144/0.078) | 0.211 (0.134/0.075) | true/true/true/true | true 0.23 / true 0.346 |
| D_pfilter | 413 | 5.63 (0.429/5.2) | 5.39 (0.457/4.94) | 5.78 (0.535/5.25) | true/**true/true**/true | none 5.46 / none 4.82 |
| E2_tauto | 190 | 0.703 (0.276/0.426) | 0.691 (0.27/0.42) | 0.67 (0.24/0.429) | true/true/true/true | true 0.672 / true 0.637 |
| fact8 | 4220 | 84.5 (32.5/52) | 81.1 (35.8/45.3) | 56 (24.6/31.5) | true/true/true/true | true 77.7 / true 77.5 |
| church_exp | 2530 | 40.8 (13.2/27.5) | 37.4 (14.3/23.1) | 29.9 (9.86/20) | true/true/true/true | true 41.8 / true 38.5 |
| shared_let | 765 | 41.8 (17.6/24.3) | 41.6 (18.8/22.8) | 29.7 (12.9/16.7) | true/true/true/true | true 37 / true 35.9 |
| B3_search_free | timeout | 6.52 (0.43/6.08) | 6.39 (0.454/5.93) | 5.76 (0.333/5.42) | timeout/**true/true**/true | none 0.481 / none 0.418 |
| fold200 | timeout | 528 (17.3/511) | 535 (17.7/517) | 500 (12.8/487) | timeout/true/true/true | true 564 / true 519 |
| rev1000 | timeout | 317 (1.34/316) | 332 (1.39/330) | 362 (1.61/361) | timeout/true/true/true | true 304 / true 305 |
| A1_fin_proofs | 109 | 21.2 (5.91/15.3) | 20.1 (5.87/14.2) | 13.8 (4.7/9.1) | true/**true/true**/true | none 4.99 / none 4.97 |
| A2_fin_proj | 725 | 5.29 (1.49/3.8) | 5.23 (1.46/3.77) | 3.71 (1.19/2.52) | true/**true/true**/true | none 1.27 / none 1.26 |
| C1_gcd_wf | 282 | 12 (9.95/2.09) | 12.4 (10.2/2.12) | 12.4 (10.5/1.89) | true/true/true/true | true 10.5 / true 10.8 |
| C2_vrev | 40.6 | 4.75 (1.31/3.44) | 4.53 (1.27/3.25) | 2.91 (0.989/1.92) | true/**true/true**/true | none 1.63 / none 1.68 |
| mr_string_of_nat | 162 | 1.87 (1.35/0.512) | 1.83 (1.33/0.505) | 1.78 (1.24/0.535) | true/**true/true**/true | none 0.845 / none 0.859 |
| open_add | 406 | 9.3 (4.41/4.89) | 4.18 (4.17/0.013) | 7.31 (3.29/4.02) | true/true/**none**/true | true 8.27 / none 3.86 |
| share_beta | 78.3 | 2.75 (1.24/1.5) | 2.55 (1.22/1.32) | 2.23 (0.991/1.23) | true/true/true/true | true 2.54 / true 2.49 |
| guarded_fix_8 | 0.021 | 0.06 (0.04/0.018) | 0.057 (0.038/0.018) | 0.048 (0.036/0.011) | true/true/true/none | (none/none at v7) |
| guarded_fix_16 | 0.012 | 0.071 (0.049/0.021) | 0.067 (0.046/0.02) | 0.054 (0.041/0.011) | true/true/true/none | (none/none) |
| guarded_fix_32 | 0.023 | 0.079 (0.054/0.024) | 0.078 (0.055/0.023) | 0.058 (0.043/0.014) | true/true/true/none | (none/none) |
| map200 | 11.9 | 21.1 (7.41/13.7) | 20.2 (7.42/12.8) | 17.7 (5.33/12.4) | true/true/true/true | (none/none) |
| A3_fin_free | 684 | 4.58 (1.27/3.3) | 4.57 (1.3/3.27) | 3.2 (0.997/2.2) | true/true/true/true | (none/none) |
| B1_search_proofs | 18 | 16.9 (5.11/11.8) | 16.2 (5.06/11.2) | 6.03 (3.75/2.27) | true/true/true/true | (none/none) |

**Reading.**
- WP-FFix + fix 2 together: **A1, A2, A3, B1, map200, guarded_fix_8/16/32 answer `true` on vlazy and veager
  with the committed code (readbacks in place, no diagnostic build)** and fast (map200 21 ms total, was
  43 s at WP-FFix with readbacks; A1 21 ms, A2 5.3 ms, A3 4.6 ms, B1 17 ms).  This settles the WP-FFix
  review's point that A1/A2/A3/B1 `true` could not be reproduced with the readback build: on the merged
  base they need no diagnostic build.  So do D_pfilter, B3_search_free, C2_vrev, mr_string_of_nat (§12.3's
  undiagnosed `none`s): their cause was the same declared-types LIMIT (§13.3).
- **fold10_delta**: cmp 0.093 ms (vlazy), 0.078 (veager): the "3.0 → 11.3 ms" seen on lv-V7-decl (which the
  review re-attributed to the pre-fix-3 base, WP-FFix.md §5) is gone with fix 3 + fixes 2/2b.
- The only verified `none` left on these rows is **open_add on veager** (§13.3 (b)).  No timeout on the
  verified sides; no contradictory verdict.
- Ratio to the prototype (total vlazy / evalue-on): 0.9–1.5 on the rows both decide (mul100 1.27, kchain20k
  1.16, fact8 1.51, church_exp 1.36, shared_let 1.41, fold200 1.06, rev1000 0.88, A1 1.54, A2 1.43, C2 1.63,
  map200 1.19, A3 1.43; B1 2.8: cmp 11.8 vs 2.3 ms).  The rows that newly decide pay a little load for the
  declared types (A1 5.0 → 5.9 ms, A2 1.25 → 1.5 ms; WP-FFix.md §5's corrected load comparison).

### 13.3 Diagnosis of the remaining `None`s

Method: the extracted `ValueDriverBlock.ml` (bench `_build/`, and `pipeline/extracted/`) with the twelve
mutually recursive driver functions wrapped (entry: the views of their value arguments; exit: `None`), and
the functor's `L` wrapped to report `whnf`/`apply`/`unfold1`/`inject`/`plug`/`load` answering `None`
(an `apply` decline also dumps the applied machine value); `ValueElaboration.ml` instrumented to count the
comparator's answers and fallbacks.  Diagnostic copies in the scratchpad, nothing committed; the code run is
unchanged.

**(a) The four undiagnosed bench rows of §12.3 (D_pfilter, B3_search_free, C2_vrev, mr_string_of_nat).**
Traced on bea20823b's extraction (pre-merge): all four end in `vneutral` on two constructor values
(`Ctor list#0/1 [App3]` resp. `Ctor t#0/1 [App4]`), `vtelescope`'s first declaration, `L.inject` → `None`
(`ValueDriverBlock.v:468`, the constructor telescope's parameter type `A : Type@{u}`): WP-FFix's
declared-types LIMIT.  Lifted by the merge; all four answer `true` now (§13.2).

**(b) open_add on veager — the `FFix` frame LIMIT (design item).**
open_add compares `fun y => y + fact 7` with `fun y => y + 5040` at `nat -> nat`.  After η (`vcompare`'s
`HProd` case) the eager instance's weak head of `y + fact 7` is `add`'s fixpoint stuck on its recursive
argument, the fresh `y`: view `Lvl 0 [FIX; App1]` on both sides.  `veqwhnf` → `vneutral` (two levels) →
`vframes` with `K1 = FFix _ :: …`: the last clause (`ValueDriverBlock.v:695–697`) answers `None` on an
`FFix` frame (`vplain_frame (FFix _) = false`, FINAL.md §6's `FFix`-frame LIMIT: the type of the spine at
the hole needs the type of `fixapp`'s own spine).  vlazy decides because lazy δ keeps `add y (fact 7)` and
`add y 5040` folded (`Const add [App2]` both sides, same key: `vneutral` compares the arguments, `fact 7`
against `5040` by evaluation) — the kernel's order too.  Eager δ unfolds before comparing heads, so any
comparison of two open fixpoint applications stuck on a variable reaches this LIMIT on veager.  Fix: a typed
walk of `FFix` frames in `vframes` — the frame's `fixapp` is `tApp (tFix mfix i) args` with `args` before the
recursive argument; `vblock` the two blocks, walk `args` with `vargs` from `dtype` of `mfix[i]`, then the
hole (the spine so far, `cur`) at the domain reached, and continue with the codomain at `cur`.  New
soundness/completeness cases for `FFix` in `vframes` (`ValueDriverSoundF`/`CompleteC*`), the spec's
`frames_of` for `FFix` (it does not tie the hole to the recursive argument today, `vplain_frame`'s comment),
so a **design item** (spec clause + proofs), not local.  It concerns the eager instance only on the bench rows;
the pipeline's fixtures do not hit it.

**(c) Every pipeline fallback (lazy and eager alike) — one driver site, a local bug.**
Counts with the instrumented checker on the merged base (`R4A_ENGINE` lazy and eager identical):
DirectImport 20 accepted + **5** fallbacks, QuotImport 86 + **2**, and two the WP-FFix count did not list:
`tests/function_eta` 1 + **1**, `tests/record_eta` 0 + **1**; every other manifest input 0 fallbacks
(stdlib_nat 22 + 0, synthetic_500/2000 2 + 0, le_trans 5 + 0, logic 8 + 0, …); no `declsT = None`, no load
decline, no rejection.  All nine have the same origin:

```
> vneutral Lvl 1 [App1] | Lvl 1 [App1]                     a level head (a binder entered by the comparison) with an App frame
 > vframes Lvl 1 [App1] | ty | cur | K1 | K1
  > vargs ty | cur | [x] | [y]                             vcompare dom x y = Some true, then
  !! L.apply None on Thunk(@g | env 0) (whnf: None)        cur2 := L.apply n P cur [x]   (ValueDriverBlock.v:727)
```

`cur` is built at `ValueDriverBlock.v:574`: `L.inject P #|Γv| [] (tRel (#|Γv| - 1 - l))`.  For a level
`l >= #|vp_ctx P|` (a binder introduced during the comparison — `vcompare`'s η on a product, `vrigid`'s
product codomains, `vblock`'s bodies — not a hypothesis of the goal's context), `trans_at` at the shifted
tables (`vtbd P d`, `ValueDepth.tb_at`) translates the Rel to the fresh atom `Iatom (ng + j)`, but the link
table `vp_G` has slots `0 .. ng-1` only (`ILLazyMachine.tlink`), so the suspension's `eval (Iatom g)` finds
no slot (`ILLazyMachine.v:290`) and is `Tbot`: `inject` answers `Some ⊥` (spec-permitted: ⊥ only makes later
steps decline), and the first operation on `cur` — `vargs`'s `apply`, or an `FProj` frame's projection —
declines.  Every comparison of two applications headed by such a bound variable thus falls back (DirectImport:
`fun (f : …) => f True.intro`-style bodies; function_eta: η-expanded functions; record_eta: a projection
of a bound record).  Hypotheses of the goal's context (`l < #|vp_ctx P|`, `AHyp` atoms `< ng`) and the
other `inject` sites (closed declared types, or Rels bound in the passed environment, e.g. `vsingleton`'s
`vfresh_env`) are not affected.  The 47 + 39 other such ⊥-`cur`s in these runs were harmless (empty frames).

Probe (diagnostic OCaml, not committed): `cur` := the fresh level's value (`L.fresh P l`) when the injected
one is ⊥ → **all nine fallbacks become `ConvAccepted`** (DirectImport 25 + 0, QuotImport 88 + 0,
function_eta 2 + 0, record_eta 1 + 0; lazy and eager): the pipeline then runs with **zero** fallbacks.

Fix, **local** (driver only, no spec change): in `vneutral`'s `HLevel` case take `cur := L.head P w1`, as the
`HFix`/`HCoFix` case already does (`ValueDriverBlock.v:611`), instead of the `inject` of a Rel (kernel:
`convert_stacks` never rebuilds the head from a de Bruijn index; il2 has the head value at hand).  Proof
impact: the four sites that destruct that `inject` — `ValueDriverSoundC.v:633` (the level case's
`holds P Γ cur (tRel …)` then comes from `head_of`/`view_holds`, ValueSpec.v:994, as `ValueDriverSoundB.v:950`
does for fixpoints), `ValueDriverCompleteB.v:227/666`, `ValueDriverVerdict.v:116` (the `destruct … eqn:icur`
disappears).  Estimate: a few dozen lines; the final statements and assumptions unchanged.  Alternative,
engine-side: link fresh atoms (`eval (Iatom g)` for `g >= ng` as `Taccu (TAid g) []`, or `vinject` passing
the fresh values in the environment as `vsingleton` does) — touches il2's machine or VGInject/ValueInject and
their proofs; the driver fix is smaller and closer to the kernel.  Not applied here (report first).

### 13.4 The whole-value readbacks (`vstep_rb`, `decode`)

Counted on every row of §13.2's main table, vlazy and veager (instrumented copy of the bench extraction):
`vcofix_possible` answers `true` **0 times** out of 6 – 241 929 `vstep` calls per row (so `vstep_rb` never
runs), `vexit_ok`'s `vdef` branch 0 times (1 – 8192 exits), `decode` (`VGInstance.vdec`) 0 calls.  None of the
`none` or slow rows (fold200 0.5 s, rev1000 0.3 s: the run phase, as the prototype) reaches a readback; the
exponential case stays a latent cost for values where a cofixpoint can sit under a projection/case (WP-V7 §12.4).

### 13.5 Open

- (c)'s local fix (driver, `vneutral`'s level case): recommended next; removes every pipeline fallback.
- (b)'s typed `FFix` frame walk: a design item (spec clause for `FFix` frames).
- WP-FFix review: load above the plan's 15 % on A2/kchain20k (four `lz_inductive` lookups per inductive
  visit, WP-FFix.md §5); `Lproj` junk atoms (WP-FFix.md §7).

## 14. §13.3(c) applied: `vneutral`'s level head (executor, 2026-10-22 evening)

Commit 8419276e2 on bf8396555 (this section on top).

### 14.1 The change

`vneutral`'s `HLevel` case passes the head value `L.head P w1` to `vframes` as the spine so far, as the
`HFix`/`HCoFix` case does, instead of `L.inject P #|Γv| [] (tRel (#|Γv| - 1 - l))` (§13.3(c): for a level bound
during the comparison that Rel is an unlinked fresh atom, ⊥).  No spec change; no new hypothesis, axiom or
`Admitted`; the fuel is untouched.  Proofs:
- `vneutral_level_sound` (ValueDriverSoundC.v): `holds P Γ (L.head P w1) (tRel i)` from the view
  (`view_holds`' `view_of … (head P v)`, its `vo_head` with `ho_level`: new lemma `view_of_level_held`), the
  witness `c := tRel i` with `cumul_Refl` for the hole's conversion; the `inject_holds` step goes.
- `lc_level_walk` (ValueDriverCompleteB.v): the `cur`/inject hypothesis goes, `vframes … (L.head P w1)`;
  its use in `vneutral`'s completeness loses the `destruct … eqn:icur`.
- `level_walk` (ValueDriverCompleteC3.v): `pair_setup`'s `holds P Γ (L.head P w1) x1` (already there) with
  `cumul_Refl`.
- ValueDriverVerdict.v: the `destruct … eqn:icur` goes.
- `lazy/bench/extracted/ValueDriverBlock.ml`, `_build/ValueDriverBlock.ml`, `_build/harness` regenerated.

Exact hunks (for the merge with lv-KP-B, which edits the same files; `git diff bf8396555 8419276e2 -- lazy/theories`):

```diff
diff --git a/lazy/theories/ValueDriverBlock.v b/lazy/theories/ValueDriverBlock.v
--- a/lazy/theories/ValueDriverBlock.v
+++ b/lazy/theories/ValueDriverBlock.v
@@ -572,6 +572,5 @@ with vneutral (fuel : nat) (Γv : list L.value) (w1 w2 : L.value) {struct fuel}
       if Nat.eqb l l' then
         let* ty := level_type Γv l in
-        let* cur := L.inject P #|Γv| [] (Ast.tRel (#|Γv| - 1 - l)) in
-        vframes n Γv n w1 [] K1 ty cur (vnorm K1) (vnorm K2)
+        vframes n Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2)
       else Some false
     | (HConst c u, K1), (HConst c' u', K2) =>
diff --git a/lazy/theories/ValueDriverCompleteB.v b/lazy/theories/ValueDriverCompleteB.v
--- a/lazy/theories/ValueDriverCompleteB.v
+++ b/lazy/theories/ValueDriverCompleteB.v
@@ -223,8 +223,8 @@ Definition neutral_pair (n : nat) (Γ : context) (Γv : list L.value) (T t u : t
 
 Definition lc_level_walk (n : nat) : Prop :=
-  forall Γ Γv T t u w1 w2 l K1 K2 ty cur answer, neutral_pair n Γ Γv T t u w1 w2 ->
+  forall Γ Γv T t u w1 w2 l K1 K2 ty answer, neutral_pair n Γ Γv T t u w1 w2 ->
   L.view P w1 = (HLevel l, K1) -> L.view P w2 = (HLevel l, K2) ->
-  level_type Γv l = Some ty -> L.inject P #|Γv| [] (Ast.tRel (#|Γv| - 1 - l)) = Some cur ->
-  vframes declarations universes oracle P n Γv n w1 [] K1 ty cur (vnorm K1) (vnorm K2) = Some answer ->
+  level_type Γv l = Some ty ->
+  vframes declarations universes oracle P n Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) = Some answer ->
   answer = true.
 
@@ -664,6 +664,5 @@ Proof.
     subst l0. cbn -[template_constructor template_inductive template_lookup vframes vtelescope vblock vsplit_args vnorm level_type L.inject] in inner. rw Nat.eqb_refl in inner.
     destruct (level_type Γv l) as [ty|] eqn:lt; [|discriminate].
-    destruct (L.inject P #|Γv| [] (Ast.tRel (#|Γv| - 1 - l))) as [cur|] eqn:icur; [|discriminate].
-    discriminate (lw_level _ walks _ _ _ _ _ _ _ _ _ _ _ _ _ pair view1 view2 lt icur inner).
+    discriminate (lw_level _ walks _ _ _ _ _ _ _ _ _ _ _ _ pair view1 view2 lt inner).
   - (* constants *)
     destruct agree as [<- inst]. cbn -[template_constructor template_inductive template_lookup vframes vtelescope vblock vsplit_args vnorm level_type L.inject] in inner.
diff --git a/lazy/theories/ValueDriverCompleteC3.v b/lazy/theories/ValueDriverCompleteC3.v
--- a/lazy/theories/ValueDriverCompleteC3.v
+++ b/lazy/theories/ValueDriverCompleteC3.v
@@ -540,9 +540,8 @@ Theorem level_walk n : @C.lc_frames cf Σ declarations oracle P n ->
   @B.lc_level_walk cf Σ declarations oracle P n.
 Proof.
-  intros frames Γ Γv T t u w1 w2 l K1 K2 ty cur answer pair view1 view2 lt inj computed.
+  intros frames Γ Γv T t u w1 w2 l K1 K2 ty answer pair view1 view2 lt computed.
   destruct (pair_setup n Γ Γv T t u w1 w2 _ _ _ _ pair view1 view2 I I) as [[x1 [x2 [B1 [ho1 [ho2 [tx1 [hx1 [fa bottoms]]]]]]]]].
   destruct pair as [ok [_ [_ [mt [mu [_ [_ [fixed1 [_ [_ [_ conv]]]]]]]]]]].
   destruct (SC.head_level_inv P ho1) as [-> bound]. destruct (SC.head_level_inv P ho2) as [-> _].
-  rw (proj1 (proj2 ok)) in inj.
   set (i := (#|Γ| - 1 - l)%nat) in *.
   destruct (nth_error Γ i) as [decl|] eqn:entry; [|apply nth_error_None in entry; lia].
@@ -551,11 +550,7 @@ Proof.
   pose proof (tT := B.conv_left wfΣ conv). pose proof (uU := B.conv_right wfΣ conv).
   pose proof (fF := type_Rel Σ Γ i decl (typing_wf_local tT) entry).
-  change (Ast.tRel i) with (trans (tRel i)) in inj.
-  destruct (L.inject_holds env P Γ [] [] [] _ _ cur (proj1 ok) (env_holds_of_Forall2 _ _ _ _ _ (Forall2_nil _))
-    (env_lets_nil P _ _) (emptyslet _ _) fF inj) as [[c [mcur ccur]]].
-  rw !subst_empty in ccur.
-  exact (C.lc_frames_at_origin wfΣ oracle P n frames Γ Γv n w1 [] K1 ty cur (vnorm K1) (vnorm K2) (tRel i) (tRel i)
-    _ _ _ c t u T T answer ok (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty Fconv
-    (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) mcur ccur (sq fa) tT uU computed).
+  exact (C.lc_frames_at_origin wfΣ oracle P n frames Γ Γv n w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tRel i) (tRel i)
+    _ _ _ (tRel i) t u T T answer ok (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty Fconv
+    (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) hx1 (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) (sq fa) tT uU computed).
 Qed.
 
diff --git a/lazy/theories/ValueDriverSoundC.v b/lazy/theories/ValueDriverSoundC.v
--- a/lazy/theories/ValueDriverSoundC.v
+++ b/lazy/theories/ValueDriverSoundC.v
@@ -242,4 +242,12 @@ Lemma head_const_inv {Γ x c u} : head_of Γ x (HConst c u) -> x = tConst c u.
 Proof. intro ho. now inversion ho. Qed.
 
+(** The head value of a level view holds the variable. *)
+Lemma view_of_level_held {Γ t l K hv} : view_of Γ t (HLevel l) K hv -> holds P Γ hv (tRel (#|Γ| - 1 - l)).
+Proof.
+  intro vo. remember (HLevel l) as h eqn:eh.
+  destruct vo as [x B h K hv ho tx hx fo| | |]; try discriminate eh. subst h.
+  destruct (head_level_inv ho) as [-> _]. exact hx.
+Qed.
+
 Theorem lv_args_step n :
   @lv_reduce cf Σ declarations oracle P n ->
@@ -625,5 +633,5 @@ Qed.
 Theorem vneutral_level_sound n :
   lv_frames n ->
-  forall Γ Γv t u T U m1 w1 w2 l K1 K2 ty cur,
+  forall Γ Γv t u T U m1 w1 w2 l K1 K2 ty,
   vctx_ok P Γv Γ -> L.whnf m1 P w1 = Some w1 -> whnfd P w2 ->
   typing Σ Γ t T -> typing Σ Γ u U ->
@@ -631,16 +639,15 @@ Theorem vneutral_level_sound n :
   L.view P w1 = (HLevel l, K1) -> L.view P w2 = (HLevel l, K2) ->
   level_type Γv l = Some ty ->
-  L.inject P #|Γv| [] (Ast.tRel (#|Γv| - 1 - l)) = Some cur ->
-  vframes declarations universes oracle P n Γv m1 w1 [] K1 ty cur (vnorm K1) (vnorm K2) = Some true ->
+  vframes declarations universes oracle P n Γv m1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
 Proof.
-  intros frames Γ Γv t u T U m1 w1 w2 l K1 K2 ty cur ok fixed1 [m2 fixed2] tT uU mt mu view1 view2 lt
-    inj computed.
+  intros frames Γ Γv t u T U m1 w1 w2 l K1 K2 ty ok fixed1 [m2 fixed2] tT uU mt mu view1 view2 lt
+    computed.
   destruct (L.view_holds env m1 P Γ w1 t _ _ mt fixed1 view1) as [[vo1] _].
   destruct (L.view_holds env m2 P Γ w2 u _ _ mu fixed2 view2) as [[vo2] _].
   destruct (view_of_rigid (h := HLevel l) I vo1) as [x1 [B1 [ho1 [tx1 fo1]]]].
   destruct (view_of_rigid (h := HLevel l) I vo2) as [x2 [B2 [ho2 [tx2 fo2]]]].
+  pose proof (mcur := view_of_level_held vo1).
   destruct (head_level_inv ho1) as [-> bound]. destruct (head_level_inv ho2) as [-> _].
-  rw (proj1 (proj2 ok)) in inj.
   set (i := (#|Γ| - 1 - l)%nat) in *.
   destruct (nth_error Γ i) as [decl|] eqn:entry; [|apply nth_error_None in entry; lia].
@@ -648,10 +655,7 @@ Proof.
   destruct (proj2 (proj2 ok) _ _ _ lt entry) as [[Fl [sl [mty Fconv]]]].
   pose proof (fF := type_Rel Σ Γ i decl (typing_wf_local tT) entry).
-  change (Ast.tRel i) with (trans (tRel i)) in inj.
-  destruct (L.inject_holds env P Γ [] [] [] _ _ cur (proj1 ok) (env_holds_of_Forall2 _ _ _ _ _ (Forall2_nil _))
-    (env_lets_nil P _ _) (emptyslet _ _) fF inj) as [[c [mcur ccur]]].
-  rw !subst_empty in ccur.
-  exact (frames_at_origin n frames Γ Γv m1 w1 [] K1 ty cur (vnorm K1) (vnorm K2) (tRel i) (tRel i) _ _ _ c t u T U ok
-    computed (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty Fconv (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) mcur ccur
+  exact (frames_at_origin n frames Γ Γv m1 w1 [] K1 ty (L.head P w1) (vnorm K1) (vnorm K2) (tRel i) (tRel i) _ _ _
+    (tRel i) t u T U ok computed (vwalk_start _ _ _ _ _ _ _ _ fixed1 mt view1 I) eq_refl fF mty Fconv
+    (cumul_Refl typing Σ Γ Conv (tRel i) _ fF) mcur (cumul_Refl typing Σ Γ Conv (tRel i) _ fF)
     (sq (frames_vnorm fo1)) (sq (frames_vnorm fo2)) tT uU).
 Qed.
diff --git a/lazy/theories/ValueDriverVerdict.v b/lazy/theories/ValueDriverVerdict.v
--- a/lazy/theories/ValueDriverVerdict.v
+++ b/lazy/theories/ValueDriverVerdict.v
@@ -114,7 +114,6 @@ Proof.
     destruct (Nat.eqb l l0) eqn:same; [|discriminate]. apply Nat.eqb_eq in same. subst l0.
     destruct (level_type Γv l) as [ty|] eqn:lt; [|discriminate].
-    destruct (L.inject P #|Γv| [] (Ast.tRel (#|Γv| - 1 - l))) as [cur|] eqn:icur; [|discriminate].
-    exact (C.vneutral_level_sound wfΣ hInj translated oracle P n frames _ _ _ _ _ _ _ _ _ _ _ _ _ _
-      ok fixed1 f2 left right m1 m2 view1 view2 lt icur computed).
+    exact (C.vneutral_level_sound wfΣ hInj translated oracle P n frames _ _ _ _ _ _ _ _ _ _ _ _ _
+      ok fixed1 f2 left right m1 m2 view1 view2 lt computed).
   - (* constants *)
     destruct (eqb c c0) eqn:same; [|discriminate]. apply ReflectEq.eqb_eq in same. subst c0.
```

### 14.2 Acceptance

- `lazy/` (`-j8`) exit 0; `pipeline` (`make clean all`) exit 0.
- **Print Assumptions** (probe = the §11.4 prints: `probe_checker`, `probe_checker_prop`,
  `unified_main_bounded_sound`, `check_template_environment_bounded_sound`, `template_direct_verdict_lazy/_eager`,
  `probe_lazy`, `probe_eager_prop`, `lazy/eager_comparator_answer`, `template_direct_verdict_block_lazy/_eager`,
  `run_checker_{sprop,prop}{,_lazy,_eager}`): the raw output is **byte-identical** to the same probe on
  bf8396555 (lazy/ and Driver.v rebuilt at bf8396555 for the baseline, then at 8419276e2): 36 ×8 (the
  six theorems and the two `*_comparator_answer`), 40 ×4 (the checkers), 41 ×6 (`run_checker_*`, + `Driver.infinite_fuel`).
- **`make -C pipeline test`**: 0 failures with `R4A_ENGINE=` (old), `lazy`, `eager`; the three outputs with
  timings stripped identical (run twice, after the final rebuild too).
- **Fallbacks** (the §13.3 counting probe: `pipeline/extracted/ValueElaboration.ml` with counters on the
  comparator's answers, outside the tree): **0 fallbacks, 0 `declsT = None`, 0 rejections on every input**
  (the 28 manifest inputs, fixtures/lean's 3 and crafted/'s 32), lazy and eager identical: 161 accepted in total
  each; DirectImport 25 + 0 (was 20 + 5), QuotImport 88 + 0 (86 + 2), function_eta 2 + 0 (1 + 1), record_eta
  1 + 0 (0 + 1); stdlib_nat 22, synthetic_500/2000 2 each, as before.  Exactly §13.3's probe prediction.
- **Bench** (`results/v67-headlevel-rocqgc.tsv`; `make -C lazy/bench coq` + `build_harness.sh`; single runs,
  ROCQGC=1, timeout 60 s, vlazy and veager — the change is in the verified drivers only; load ≈ 6.7): verdicts
  **unchanged** on the 19 rows + the 6 extra rows: all `true` but open_add on veager (`none`, §13.3(b), the
  `FFix` frame LIMIT).  Totals within noise of §13.2 (ms, vlazy / veager: mul100 18.4 / 18.5, kchain20k 21.7 /
  22.9, fact8 89.0 / 80.4, church_exp 41.1 / 37.5, fold200 520 / 519, rev1000 316 / 289, A1 20.4 / 20.4,
  map200 19.8 / 19.4, B1 16.0 / 16.3).  The bench rows do not reach the level case with frames on a fresh level
  (they decided before), so no speed change is expected.

### 14.3 Open

- §13.3(b)'s typed `FFix` frame walk (design item), §13.5's WP-FFix review points: unchanged.
