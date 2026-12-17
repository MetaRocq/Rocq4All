# December Mathlib on the certified LN pipeline

The full export translated successfully at `f1a5748ed`. The 60-second
per-declaration watchdog stopped the replay on declaration **59,567**,
`BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt` at mask 0.
The process exited 124 without a kernel verdict. The run did not skip or
retry that declaration.

| Phase | Result | Time |
|---|---|---:|
| Parse | 818,738 source declarations | 302.292 s |
| Setup and translation | 854,416 declarations to check | 1,425.525 s |
| Check through 59,566 | All preceding declarations passed | 1,089.229 s |
| Check 59,567 | Timed out | 60 s limit |
| Wall time including termination | Incomplete | 47m59.19s |

The checking interval runs from the translated checkpoint to the last
successful event. Peak RSS was 38,043,148 KiB. The progress audit paired
each start with its checked event by qualified name and position, verified
all 59,566 durations below the limit, and matched the one outstanding
start to the watchdog report. The slowest completed declaration was
`Field.finSepDegree_eq_finrank_of_isSeparable` at position 27,260
(40.711 s). The 110 completed checks taking at least a second accounted
for 348.239 s of 1,087.684 s of summed declaration times.

## Input and procedure

The input uses downstream-lean4 `36ef0862d5c831bbd4039c756c931572e86b1fb6`
and Lean `nightly-2026-12-12` (`0acf497e4fecf84b7e81e51426d26973450ffa52`).
In `Mathlib/Tactic/Widget/Conv.lean`, the result of
`PrettyPrinter.Delaborator.getParamKinds expr acc.toArray` needed
`.2.map (·.bInfo)` in place of `.map (·.bInfo)` to compile with this
nightly. This was the only downstream source change. The incremental
`lake build +Mathlib:olean` took 34m42s and `lake env leanexport Mathlib`
took 5m01s. Both are excluded from replay time. The export stayed
unchanged across all attempts. The [earlier native benchmark](../mathlib-guard-20261215/)
used a different input with 763,613 translated declarations.

The full run used one worker pinned to CPU 26 with unlimited stack,
`OCAMLRUNPARAM=o=120`, compact matching, carried index, native indices and
the default slice comparisons. LN head and inner memo, oracle memo and
declaration lookup statistics were enabled. The watchdog read the
`ROCQ4ALL_PROGRESS_FILE` JSONL stream from
`checker.exe --lean --template-first Mathlib.ndjson`. A start event set
the deadline from its wall-clock timestamp. The next completion cleared it.

| Artifact | SHA-256 |
|---|---|
| Mathlib export, 6,725,853,547 bytes | `62489568bf57843271e7eb9ce8cd92337fffe8840310b5e2e615080ecf153771` |
| Certified checker | `4a75cefc7c453ba10e924a5e08a7951200296450e1e9ab2228b76bd4d0bf9722` |

## Earlier attempts on this input

- The [CSLib checker](../cslib-compact-full/PROOF-HANDOFF.md) at
  `55c53ed07` stopped during import after 4m21s. Lean omitted the proof
  rules of the mutual Prop predicates `Lists.Equiv` and `Lists'.Subset`
  and their generated `.below` family. Commit `0e577e899` reconstructs
  these equations and retains the recursor inventory checks.
- That build parsed the export and stopped after 9m25s on the short
  telescope of `CategoryTheory.Presieve.ofArrows` at source position
  133,787. Commit `f1a5748ed` ports arity exposure from `5a9d7fcd1`
  into Rocq. It also checks the original arity in a separate identity
  declaration so reduction cannot erase an ill-typed argument. The
  [format notes](../../../export/FORMAT.md) describe the scope of the
  importer and the ordinary read-back theorem.

## Reproducing the timeout on a smaller input

The first 7,464,688 lines of this export end at the theorem record for
Lean name ID 362386. This prefix parses as 56,995 sources and translates
to 59,567 declarations.

```sh
head -n 7464688 Mathlib.ndjson > prefix.ndjson
sha256sum prefix.ndjson
```

The prefix SHA-256 is
`6b1233799e80fe1d139582798509185fa63952076d99d4f800fac0b9fe927f4e`.
Run the same command and watchdog on this file. For the comparison use
the [fast build](../../../prototype/fast-checker/README.md#optimized-native-replay)
at the same revision, with mixed guard enforcement and constant logging.
The fast binary SHA-256 was
`2e7e725f3c469e46bcd9b774e013b465c06ae75f797f88f295235ffc263c967d`.

| Position | Declaration | Certified prefix (s) | Fast prefix (s) |
|---:|---|---:|---:|
| 27,260 | `Field.finSepDegree_eq_finrank_of_isSeparable` | 43.375943 | 0.047212 |
| 55,749 | `Real.map_matrix_volume_pi_eq_smul_volume_pi` | 25.557495 | 0.013915 |
| 59,567 | `BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt` | Timeout at 60 | 0.044232 |

The runs overlapped on separate cores. The certified checker on CPU 26
timed out after 20m12s wall time with peak RSS 2,246,492 KiB. The fast
checker on CPU 28 accepted this prefix in 2m36.22s, including 86.874 s
of checking. Its constant log confirms the fast worker handled the theorem.
This comparison covers the prefix only. The fast worker is experimental.

A separate certified prefix replay on CPU 30 using the
[10 ms CPU sampler](../cslib-compact-full/sample.c) reached the same timeout.
All 59,567 ordered start names matched across the full run and all three
prefix runs. The SHA-256 of their UTF-8 `qualified_declaration` values
with a newline after each is
`d6e947116367b6e4085ffd2fb8e377dbdd385d477d01703ae6fd70d0e2c05ad8`.

The two most frequent leaf symbols in each of these three checks were
`Hashtbl.find_opt` and `caml_page_table_lookup`. On the timed-out theorem
they accounted for 555 and 539 of 5,996 samples respectively. The samples
do not identify the calling cache or establish the cause of the gap.

## Certified replay after the diameter fix

With the checker change in `802c480a5`, the certified replay on CPU 26
accepted all 59,567 declarations in the same prefix in **19m15.11s**.
The order matched the start-name digest above. Declaration 59,567 took
**1.581060 s**. The slowest completed check was 47.699 s at position
27,260. The same 60-second watchdog applied throughout. This result
covers the prefix only. The full December export has 854,416 declarations.

An isolated trace of the original checker stalled comparing two
inequalities over `ENNReal`. Expanding the matching `Metric.ediam`
calls exposed a supremum over pairs of points in the same set. The trace
recorded more than 112,000 comparisons of two `Membership.mem` calls.
Disabling speculative arithmetic comparisons still hit the timeout.

The fast worker tries argument comparison before unfolding ordinary
matching constant applications in `lazy_delta` (see `62961b9e5` on
`work/cslib-fast-checker`). The Rocq change applies this strategy to
matching `Metric.ediam` calls through the existing checked congruence
procedure. The selector cannot establish equality by itself. The usual
context and operand checks still apply. The conversion regression suite
covers matching calls, a different head and a missing application on
either side. The pipeline and worker-equation tests passed.

The tested checker SHA-256 was
`f65c1a913cf10e43f548d09fa649010965d5ceee93f5719e8a3c23eee1a011d1`.

## Generalizing the diameter fix

In `97abde778` the certified checker recognizes a definition by its body.
Both calls must have the same constant and argument count. After skipping
casts and consuming one leading lambda per argument, the body must call
a constant with a lambda as its final argument. Partial applications and
abbreviations do not qualify. This schedules the existing checked argument
comparison before unfolding. It requires no list of theorem names.

The CPU 28 replay accepted the same 59,567 declarations in the same order
with the 60-second limit. The pipeline and worker-equation tests passed.
The table gives wall times in seconds for individual declarations.

| Position | Declaration | Diameter rule, CPU 26 | General rule, CPU 28 |
| ---: | --- | ---: | ---: |
| 27,260 | `Field.finSepDegree_eq_finrank_of_isSeparable` | 47.699 | 41.042 |
| 55,749 | `Real.map_matrix_volume_pi_eq_smul_volume_pi` | 25.344 | 1.394 |
| 59,567 | `BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt` | 1.581 | 1.025 |

Total prefix wall time increased from 19m15.11s to 21m35.60s.
These runs on different cores establish no overall speedup.
The generalized checker SHA-256 was
`8d978f713fca8069fef866a7c71712f8917e7af1cd2d356c20499022989ee31e`.

## Local functions in the Fourier proof

The full replay with `543787bcb` checked 62,084 declarations in order
and reached the 60-second limit on `Real.fourierCoeff_tsum_comp_add`.
The earlier divergence theorem at position 59,876 took 0.707 s.
Tracing the Fourier proof showed that an arithmetic comparison of two
additions succeeded, then the checker spent the remaining budget
validating a local context containing a function definition. Disabling
all arithmetic shortcuts also timed out.

In `8fa613bc5`, the LN typing rule compares the inferred and expected
types while their typing premises are available. When a local definition
has a lambda body and a product type, the checker tries bounded
congruence under binders. It can expose beta redexes with constants
folded. The soundness proof uses the resulting conversion at sorts to
justify a raise. An inconclusive comparison leaves the ordinary
cumulativity check in place.

The prefix ending at line 7,919,099 of the same export contains 59,463
source declarations. Both workers accepted all 62,085 translated
declarations in the same order as the full replay, under the same
60-second limit. Wall times include parsing and translation.

| Worker | Wall time | Field, 27,260 | BoxIntegral, 59,567 | Divergence, 59,876 | Fourier, 62,085 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fast, CPU 28 | 3m09.96s | 0.091 s | 0.080 s | 0.038 s | 0.055 s |
| Certified, CPU 26 | 23m53.03s | 58.009 s | 2.031 s | 0.520 s | 0.571 s |

These are single runs with different concurrent workloads. The certified
run spent 19.412 s parsing and 63.888 s translating. The slowest check
was `Field.finSepDegree_eq_finrank_of_isSeparable`. The conversion
tests, pipeline tests and verified worker equations passed.

| SHA-256 | Digest |
| --- | --- |
| Prefix input | `b3537c724ed2b971989515c2d709d29c05fea6320679dcc31129cb880084d2cc` |
| Ordered qualified names | `0bdff7b347d2c41051fccb452129133ed3e3cdffd076d100202b27e77177878a` |
| Certified executable | `1a2a96f0eb687b7ffc1831d70b7dc76dbcd4dc22a495bec11bed136ba9158d6c` |

## Relations in algebraic contexts

The full run with `8fa613bc5` reached the 60-second limit on
`Field.finSepDegree_eq_finrank_of_isSeparable` at 27,260. The preceding
prefix run left less than two seconds of headroom on this declaration.
In `0987791cd` the checker tries bounded congruence at the LN typing
boundary when both types apply the same inductive to three arguments
in an algebraic context.

| Input | Parse | Setup and translation | Checking through last success | Field | Fourier | Total wall time |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 62,085 prefix, CPU 26 | 20.017 s | 71.560 s | 1,272.875 s | 18.196 s | 0.355 s | 22m44.62s |
| Full export, CPU 28 | 331.727 s | 1,687.317 s | 1,307.133 s | 27.845 s | 0.318 s | 56m28.87s |

The prefix passed. The full run accepted the same ordered prefix and
continued through 63,961. Its wall time includes the 60-second timeout
on `norm_cauchyPowerSeries_le` at 63,962 and process teardown.
The slowest completed check was `Orientation.measure_eq_volume` at
60,387 (31.190 s). The certified executable SHA-256 was
`47320f53d904783ef84d55ec9c901ad63cc979db73d208033abe382035e6fa47`.

## Conversion at constant heads and projections

At 63,962 the costly comparison related two applications of `LE.le`.
Their operands involved `circleIntegral` and `intervalIntegral`. The
fast checker tries comparing arguments before unfolding ordinary
definitions. The LN typing rule now also tries its bounded congruence
check for constant applications with matching names and arities in an
algebraic context. A matching head only schedules the check. The
existing soundness argument still requires a successful comparison.

A separate scan of later declarations found repeated validation of
local morphisms and bundled modules. For contexts containing a
`Quiver.Hom` application or an applied `ModuleCat` inductive, the
arithmetic shortcut now defers to ordinary LN conversion under the
same conditions as for other projection-heavy contexts. This preserves
the higher-order exceptions and the checks required for accepting a
shortcut.

The extracted LN declaration worker checked the following cases with
a prepared environment and a 60-second limit per declaration. Each
result matched the expected declaration view. The isolated timings
exclude preparing the environment and cannot establish acceptance of
the prefix.

| Position | Declaration | Isolated check |
| ---: | --- | ---: |
| 63,962 | `norm_cauchyPowerSeries_le` | 0.553 s |
| 71,636 | `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft._proof_3` | 2.851 s |
| 71,641 | `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft._proof_4` | 1.985 s |
| 97,896 | `MatrixModCat.unitIso._proof_2` | 2.738 s |
| 97,921 | `ModuleCat.matrixEquivalence._proof_3` | 4.722 s |

The fast checker accepted the ordered 63,962 prefix in 120.679 s of
checking, including 0.044 s on the final declaration. All qualified
names agreed with the starts in the full replay of `0987791cd`.

## Shared cast checks and bounded type comparisons

The ordered prefix of 63,962 declarations passed in 1,450.31 s of checking
with `3ccf02f6d` and 1,244.97 s with `887b4d220`, which reuses the closed
context already available to inference. These are individual runs on a
shared machine. The checking times exclude parsing and translation.

Commit `3341d84c9` preserves that context reuse. It compares exposed beta
applications before unfolding and shares the cast-free check across
physically identical subterms within one traversal. `CastCheck.visit_exact`
proves equality to `TemplateContract.cast_free`. The OCaml table stores
completed results and checks node identity on lookup.

The following diagnostic runs used a prefix of the same export containing
150,002 source records and 156,601 translated declarations. Each check
started with a prepared environment and had to reproduce the expected
declaration view within 60 seconds. The last three rows were sampled at
10 ms intervals on CPUs 9, 10 and 11 respectively. The first three ran
on CPU 24 without sampling. Times are seconds for individual checks.
Ordered replay remains necessary to validate the full prefix.

| Position | Declaration | `887b4d220` | `3341d84c9` | With follow-up |
|---:|---|---:|---:|---:|
| 106,527 | `bernoulli'.eq_def` | — | 0.41 | 0.42 |
| 107,289 | `AddCircle.fourierCoeffOn.congr_simp` | — | 0.35 | 0.40 |
| 119,055 | `IsEvenlyCovered.toTrivialization_apply` | — | 6.69 | 7.22 |
| 107,577 | `cfcₙ_integral'` | timeout | timeout | 37.21 |
| 133,282 | `Polynomial.discr_of_degree_eq_two` | 25.62 | 28.18 | 4.94 |
| 154,610 | `PrimeSpectrum.preimageOrderIsoFiber` | timeout | timeout | 1.35 |

The follow-up addresses three distinct sources of work.

* The functional calculus proof repeatedly validated membership and
  measurability under increasingly large contexts. With a local
  `NonUnitalContinuousFunctionalCalculus` instance, these predicates now
  use ordinary LN comparison directly.
* The discriminant proof repeatedly validated arithmetic candidates
  while traversing matrix and finite-index expressions. Polynomial
  contexts now use the same deferral rule as other contexts with
  expensive projections.
* The spectrum proof compared two `Equiv` applications involving different
  proofs of primality, then compared `RelIso` with `OrderIso` under six
  products. The checker tries bounded comparison on matching binary
  families in algebraic contexts. For closed products ending in an
  inductive application and a constant application of equal arity,
  the budget allows a step per binder plus three steps at the result,
  up to twelve binders. The scheduling tests cannot accept a comparison
  on their own.

The follow-up executable SHA-256 was
`3ce948ed825867ed4efa298fbbc79eca9d6720df6b6ccb2847a5624f8e8cecc6`.

## Restricting shortcut deferral

Two scheduling rules turned out to be too broad. On the full export,
`887b4d220` checked 68,195 declarations in 1,699.09 s after translation
and reached the limit on `CategoryTheory.GrothendieckTopology.plusMap_toPlus`.
On the 63,962 prefix, `3341d84c9` passed and `7ed0b55c7` timed out at
23,969. Both timeouts reproduced in isolation on `7ed0b55c7`.

The revised polynomial rule looks for a local equality whose left side
is an application of `Polynomial.degree`. The morphism rule now requires
the first argument of `Quiver.Hom` to be a bare inductive. This preserves
shortcut attempts for ordinary polynomial variables, abstract categories
and applied types such as opposite categories.

| Position | Isolated declaration | Time after narrowing |
|---:|---|---:|
| 23,969 | `Polynomial.not_isUnit_X_add_C._proof_1_1` | 0.087 s |
| 68,196 | `CategoryTheory.GrothendieckTopology.plusMap_toPlus` | 2.712 s |
| 71,636 | `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft._proof_3` | 2.459 s |
| 71,641 | `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft._proof_4` | 1.530 s |
| 133,282 | `Polynomial.discr_of_degree_eq_two` | 3.555 s |

These are prepared-environment worker checks. Each returned the
expected declaration view under the same 60-second limit.

## Scheduling from term structure

The full run at `7ea28d875` parsed 818,738 source declarations in
331.391 s and spent 1,968.107 s on setup and translation. Checking the
first 115,231 declarations took 3,443.224 s from the first check start.
The next declaration,
`AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_apply`,
reached the 60 s limit. The fast checker accepted the matching 115,232
prefix in 229.226 s of checking. The prefix input SHA-256 is
`634ef29f26b7848977a29f370f380e600afebe4e6fb6eadf73f3d5041fca82fd`.

The revised scheduler uses application structure and local types in
place of the mathematical names in the previous section. For example,
a constant applied to a bare inductive, an instance and two local
endpoints can describe a morphism or an order relation. The scheduler
checks the declared result after four binders and only uses this rule
for a non-propositional sort. Deferring arithmetic for inequalities
had made some short integer proofs time out.

For a family `F A inst`, the scheduler checks that `inst` has type `G A`
for the same local `A`. This rule also requires a local element of
another type variable. In a context containing a family on two local
carriers with two computed arguments, the checker usually defers
speculative arithmetic validation. If a family with a fixed first
carrier and fixed first instance also occurs, the checker can compare
the instances directly. With just the fixed form, it can compare calls
to distinct constants or calls whose left operand starts with a bare
inductive argument.

The scheduler preserves comparisons of higher-order arguments and
can compare projections while a constructor's first argument remains
folded. An exposed beta step keeps its recursive comparison budget even
when heads match. These changes select which comparison to try. The
existing certified comparisons still determine success.

The extracted worker reproduced the expected declaration views under
the 60 s limit for all 375 declarations that took over 1 s in the
previous full replay and for the timeout at 115,232. These checks used
the prepared prefix ending at 115,232, with expected views inserted for
skipped declarations. Additional cases used prepared prefixes ending at
68,196, 104,236 and 156,601. Times below exclude environment preparation.
Workers ran concurrently and timings vary with CPU load. Ordered replay
is a separate test.

| Position | Declaration | Check |
|---:|---|---:|
| 23,969 | `Polynomial.not_isUnit_X_add_C._proof_1_1` | 0.114 s |
| 51,406 | `instIsAddHaarMeasureVolume` | 0.056 s |
| 54,528 | `FormalMultilinearSeries.nnNorm_changeOrigin_le` | 19.040 s |
| 60,387 | `Orientation.measure_eq_volume` | 8.962 s |
| 64,820 | `ContinuousLinearMap.integral_apply` | 0.756 s |
| 64,896 | `HasStrictFDerivAt.cpow` | 0.626 s |
| 68,196 | `CategoryTheory.GrothendieckTopology.plusMap_toPlus` | 2.236 s |
| 71,636 | `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft._proof_3` | 3.511 s |
| 77,190 | `isDedekindDomain_iff_isDedekindDomainInv` | 45.211 s |
| 84,491 | `Std.DTreeMap.Internal.Impl.BalancedAtRoot.erase_left._proof_1_1` | 0.837 s |
| 88,210 | `BitVec.extractLsb'_append_eq_ite._proof_1_6` | 0.857 s |
| 89,614 | `Lean.containsSortedName.go._unary._proof_5` | 0.796 s |
| 97,921 | `ModuleCat.matrixEquivalence._proof_3` | 2.395 s |
| 107,577 | `cfcₙ_integral'` | 0.367 s |
| 109,828 | `Field.primitive_element_inf_aux` | 12.052 s |
| 111,469 | `ExistsContDiffBumpBase.w_def` | 0.053 s |
| 111,480 | `ExistsContDiffBumpBase.y_le_one` | 2.215 s |
| 111,500 | `ExistsContDiffBumpBase.y_eq_zero_of_notMem_ball` | 0.358 s |
| 111,656 | `ExistsContDiffBumpBase.y_eq_one_of_mem_closedBall` | 0.496 s |
| 114,157 | `hasFTaylorSeriesUpToOn_integral_of_le_bound` | 6.246 s |
| 115,232 | `AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_apply` | 15.902 s |
| 133,282 | `Polynomial.discr_of_degree_eq_two` | 3.630 s |
| 154,610 | `PrimeSpectrum.preimageOrderIsoFiber` | 0.768 s |

We reran the previous checker on the same prepared inputs with the
same worker harness and CPU assignments. Of the 375 previously slow
declarations, both workers completed 374. Position 77,190 timed out
on the previous worker in this comparison, although it had passed in
the original ordered run. Summed checking times for the 374 common
successes fell from 1,444.268 s to 1,215.088 s (15.9%). Of those, 201
were faster. For example, position 114,157 went from 41.873 s to
6.246 s. Some checks slowed down, including position 54,528
(9.201 s to 19.040 s) and `ChartedSpace.locallyRingedSpaceMap` at
72,036 (1.424 s to 13.110 s). The sample was selected by previous
runtime and cannot establish a speedup for Mathlib as a whole.

The executable SHA-256 was
`afa6f210721c456f04bddec142844b7be8992c5d8bda8ab02e05252245358fc1`.

## Scheduling comparisons from projection types and operand shapes

The ordered prefix with `0e3810f2a` accepted 58,139 declarations and timed
out at `MeasureTheory.integrableOn_Ici_iff_integrableAtFilter_atTop`.
Parsing took 39.543 s, translation and setup took 149.036 s, and checking
took 1,024.511 s before the timed-out attempt. The previous full run had
spent only 0.013 s on that declaration, so the sample selected by
previous runtime missed the regression.

The instance test for `F A inst` also matched measures and predicates.
For this branch the scheduler now looks up the inductive body and
requires its first projection to have a non-propositional sort as its
type. Missing metadata, a missing projection or an out-of-range body
index makes this test fail. This only changes when the checker tries
speculative validation.

A parallel check of the prepared prefix exposed another source of
timeouts. In contexts with a fixed carrier, the checker could defer
validation of a reflected decision even when comparing a bare
constructor on the left with a constant application on the right.
The scheduler now lets this shape try the existing validator first.
The test does not apply to a constructor with arguments, a local
function call or the reverse comparison. Neither change uses a
mathematical declaration name or changes the acceptance criteria.

The intermediate checker still hit the limit at 77,190 under load.
It repeatedly compared relation operands after exposing beta redexes.
The bounded comparison now has two recursive levels for this case,
one for the relation and one for the operand. A beta redex at the head
can expose a whole type and retains the deeper search. Binder congruence and
the usual kernel comparison remain available.

The extracted worker checked the following declarations on the prepared
prefix ending at 115,232. For each gap the harness inserted the expected
views into the index. It verified the returned view for each checked
declaration under the same 60 s wall-clock limit.

| Position | Declaration suffix | Checking (s) |
| ---: | --- | ---: |
| 58,140 | `integrableOn_Ici_iff_integrableAtFilter_atTop` | 0.193 |
| 62,085 | `Real.fourierCoeff_tsum_comp_add` | 0.466 |
| 65,623 | `WeakFEPair.Λ_residue_k._proof_1_2` | 1.274 |
| 65,747 | `WeakFEPair.f_modif_aux2._proof_1_7` | 1.449 |
| 72,990 | `isIdempotentElem_iff_quasispectrum_subset._proof_1_5` | 0.189 |
| 77,190 | `isDedekindDomain_iff_isDedekindDomainInv` | 4.534 |
| 97,921 | `ModuleCat.matrixEquivalence._proof_3` | 4.173 |

A separate sweep checked every position from 1 through 115,232 in
28 contiguous batches, with six workers. All returned the expected
views. The longest check took 36.031 s at position 34,537.
Position 115,232 took 19.285 s. Each batch started from the
expected views of its predecessors, so these results cover the worker
and leave ordered replay to be measured separately.

The executable SHA-256 was
`b54bfc2e26d8ca77cedcfb20b00bd3832c59368ca478eb354d97bac882285283`.

On the larger prepared export, the worker checked positions 115,233
through 156,601 in 12 batches. It accepted 41,357 of 41,369 and hit the
60 s limit at 12 positions. The first was `IsSeparable.of_equiv_equiv`
at 127,549. Workers resumed after each timeout using the expected view.
These batches do not certify an uninterrupted prefix past a timeout.

## Delaying context length computation in extracted head reduction

Sampling the integer arithmetic proof at 142,964 found repeated list
traversals from `contract_root` and `contract_redex`. Inlining
`contract_global` and `contract_case` during extraction moves
`length locals` inside the constant-body and case branches.
Both continue to use the existing `head_size` observation for replay.

The resulting executable had SHA-256
`339518df12d52d9efbdae50a0c8cbec93c7e57e25f1a18c11d370ba21dd55df8`. The eight prepared checks
at 58,140, 62,085, 65,623, 65,747, 72,990, 77,190, 97,921 and 115,232
returned the expected views. The slowest took 24.065 s.
Among the additional isolated checks, 142,946 passed under the limit.
Positions 127,549 and 142,964 still timed out. These timings include
concurrent jobs and do not establish an overall speedup.

## Shared indices and relations over indexed families

The full ordered run at `2c26724ea` checked 127,548 of 854,416
declarations before the 60 s watchdog stopped
`IsSeparable.of_equiv_equiv`. Parsing took 333.716 s, translation and
setup 1,794.716 s, and successful checking 3,563.877 s.
The fast checker accepted the same prefix including the next declaration
in 253.497 s of checking, spending 0.007426 s on that declaration.

The scheduler now prefers ordinary reduction if two computed parameters
of a local family have the same syntactic index, or if a local relation
compares calls with the same constant head over a family indexed by two
local carriers with computed instances. Bare constructor results still
get the first chance at validation. Extending deferral to all indexed
families caused timeouts at 59,911 and 93,166 in an experimental build.
The narrower tests preserve the previous behaviour on unrelated families.
The existing relevance and validation checks still apply.

The following runs used prepared views for earlier declarations, verified
each returned view, and kept the 60 s wall limit. The export ended at
115,232 for earlier cases, 127,549 for the failing declaration and
156,601 for later cases. Concurrent execution can affect wall times.

| Position | Worker result | Checking (s) |
| ---: | --- | ---: |
| 22,536 | OK | 16.851 |
| 58,140 | OK | 0.151 |
| 59,911 | OK | 0.161 |
| 65,623 | OK | 0.820 |
| 65,747 | OK | 0.929 |
| 72,125 | OK | 41.555 |
| 72,990 | OK | 0.280 |
| 77,190 | OK | 5.270 |
| 93,166 | OK | 0.244 |
| 109,828 | OK | 15.694 |
| 115,232 | OK | 25.164 |
| 127,549 | OK | 13.702 |
| 137,761 | TIMEOUT | 60.007 |
| 137,861 | TIMEOUT | 60.001 |
| 142,222 | OK | 10.541 |
| 142,946 | OK | 42.878 |
| 142,964 | TIMEOUT | 60.001 |
| 154,787 | TIMEOUT | 60.005 |
| 154,791 | OK | 56.712 |
| 155,197 | TIMEOUT | 60.009 |
| 155,344 | TIMEOUT | 60.007 |
| 156,301 | TIMEOUT | 60.007 |
| 156,340 | TIMEOUT | 60.002 |

Executable SHA-256 `54c33116600bfdc31a3f8cd9b3bdd6514c8aa4a2f4c7d1773e5dadc15d9109e2`.

The eight earlier timeouts introduced by broader deferral all passed
isolated checks with this scheduler. On a separate historical export,
`Algebra.tensorQuotientTensorEquiv` (454,002) exceeded 60 s twice.
This historical case uses a different declaration order from Mathlib.

## Carrier and function parameters

For indexed families, prefer reduction when a local object's declared
family has the same carrier as its instance, or when an inductive
application takes multiple lambda parameters. In fixed-carrier contexts
without a local indexed family, try validation first for a lambda parameter.

The extracted worker returned the expected views for positions 1 through
115,232 in 28 prepared batches. In 30 isolated checks it passed 26,
including 127,549 in 9.595 s and 137,761 in 35.470 s. Positions 142,964,
155,197, 156,301 and 156,340 exceeded 60 s. A separate historical export
also timed out at its position 150,279 on an isolated retry. The batches
use prepared predecessor views and do not establish an ordered verdict.

Executable SHA-256
`e967ebf050fecd4524450c01e8b194f18d93df1fc82068480981d53557dc78c1`.
