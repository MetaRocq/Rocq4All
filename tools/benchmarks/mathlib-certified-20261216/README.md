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
