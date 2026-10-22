# Verified lazy and eager value-level conversion for the extracted checker

Merges `lv-lazy-pr` into `unified-import` (base e4636bf62).  Draft; facts are from the files
named, numbers from `lazy/bench/results/final-pr.tsv` and `final-pr-pipeline.tsv` (measured at
803b8c95b, 2026-10-22/23) unless marked otherwise.

## Summary

The PR adds two verified conversion engines, a lazy one and an eager one, derived from il2's
abstract machine (`lazy/il2`, `lazy/theories`), and wires them in as the conversion of the
extracted checker: `pipeline/checker.exe --engine=old|lazy|eager`, default `old` (the certified
comparator, unchanged).  Why: performance, and the structure of Rocq's kernel conversion (an
abstract machine with sharing of suspended computations and lazy δ-unfolding, compared on weak-head
values).  On the bench rows that compute (§Performance) the lazy engine is 10x (A1) to 310x (E2)
faster than the old comparator, about equal on map200, and it decides 5 of the 6 rows on which the
old comparator times out at 60 s (eager: all 6).  The end-to-end theorem
and its assumptions are unchanged (§Review surface).

## Review surface

- **`unified_main_bounded_sound`**: `safechecker/theories/TemplateExportPipeline.v` is not touched
  by the PR (`git diff origin/unified-import...lv-lazy-pr -- …TemplateExportPipeline.v` is empty);
  the `Check` output under `Set Printing All` was byte-identical to upstream's own build
  (`lazy/gates/REBASE.md` §4).  It is generic in `environment_resources`, which gains one field,
  `env_compare : environment_comparator` (`TemplateUnboundedChecker.v`); the elaborator's
  `elaboration_resources` gains `res_compare` likewise.
- **`Print Assumptions`** (18-print probe, `REBASE.md` §4; byte-identical before and after the
  rebase):
  - the checker, `unified_main_bounded (resources_without_fuel quoted_resources)` and its prop
    variant: 40 each, and with the lazy/eager resources the same 40;
  - `Driver.run_checker_{sprop,prop}` and their `_lazy`/`_eager` variants: 41 each (the 40 plus
    `Driver.infinite_fuel`), the six sets identical;
  - `unified_main_bounded_sound`, `template_direct_verdict_lazy/_eager` and the other value
    verdict theorems: 36 each (primitive integers/floats/strings, `proof_irrelevance`,
    `guard_checking`, `guard_checking_correct`).
  - Compared with upstream: the 40 are the 36 plus upstream's own `assumed_injectivity`,
    `assumed_normalization`, `assumed_comparison_injectivity`, `assumed_guarded` (resp. the
    `assumed_prop_*` three).  The PR adds no `Axiom`, `Parameter` or `Admitted` outside
    `Module Type`s (`git diff` over `*.v`).  **Not re-probed on upstream's build in this draft**: the
    name sets were compared against the branch point (`WP-V7-review.md`), not against an
    `unified-import` build.
  - **One change in the content of an existing axiom**: `PCUICGuardCondition.GuardCheckerCorrect`
    (the class of the axiom `guard_checking_correct`) gains the field `guard_red1`: the guard is
    preserved by one reduction step inside a fix/cofix block, stated with the new self-contained
    relation `red1_guard` (`pcuic/theories/PCUICRed1Guard.v`).  It restores upstream MetaRocq's
    `guard_red1`, which this fork had dropped with `red1`.  Used by `lazy/theories/OriginTyped.v`.
    Maintainers: please confirm this is acceptable.
- **Trusted-base delta (extraction)**: exactly `Thunk` extracted as OCaml `Lazy.t`, used only under
  `--engine=lazy|eager`.  From `pipeline/Driver.v`'s header:

  > for [--engine=lazy|eager]: [Thunk] (il2's sealed suspensions, [lazy/il2/Thunk.v]) realized as
  > OCaml's [Lazy.t] (the four directives below, il2's [extract/Extract.v]): the carrier
  > [Thunk.Thunk.thunk_] as ['a Lazy.t], [delay] as [lazy (f ())], [force] as [Lazy.force], [pure]
  > as [Lazy.from_val].  The Rocq model is call by name ([force (delay f) = f tt]); [Lazy] computes
  > the same function with memoisation; [#[private(matching)]] seals the carrier, so no term
  > outside Thunk.v matches on it, the extracted types agree and no [Obj.magic] bridges them;
  > [Lazy.Undefined] is unreachable (no cyclic value is built: the global slots are filled by
  > dependency prefix).  The default engine does not use it;

- **GC policy**: `pipeline/main.ml` sets Rocq's own policy (`Coqinit.set_gc_policy`: 32 Mword
  minor heap, `space_overhead` 120) for every engine, skipped when `OCAMLRUNPARAM` is set.  Runtime
  only; no extracted value depends on it.
- **Rejection is final**: the comparator slot returns a payload-free `conversion_verdict`
  (`ConvAccepted` with the squashed cumulativity, or `ConvRejected` with its negation).  The engine
  answers `Some true`/`Some false`/`None`; only `None` (a LIMIT, below) falls back to the old
  comparator; an engine rejection is not retried.
- **Fuel**: consumed only by matching (`infinite_fuel` = the cyclic `let rec f = S f in f`, as
  upstream); no fuel search, no fixed fuel constant or literal bound in the engines
  (`WP-V6a.md` §7).
- **No OCaml `int`**: table indices are binary `positive`s with their proofs (`lazy/il2/GIdx.v`,
  WP-GIDX); no new extraction directive besides the four `Thunk` ones.

## Changes outside `lazy/`

- `safechecker/`: the comparator slot `compare_annotated` in `annotated_head_exposure`
  (`TemplateAnnotationSearch.v`: `conversion_verdict`, `annotated_comparator`,
  `principal_comparator`, `head_exposure_with`); `res_compare`/`env_compare` and
  `principal_resources` (`TemplateEnvCheck.v`, `TemplateUnboundedChecker.v`,
  `TemplateQuoteCheck.v` now builds its resources with `principal_resources`); the walk threads
  the Template translation of the checked prefix (`declsT`, `translation_of`,
  `TemplateEnvWalk.v`), and the completeness/stability files are adapted to it; new
  `TemplateConversionLevel*.v` and `TemplateConversionEngine*.v` (the level view and the
  term-level engine driver the value engines are proved against).
- `pcuic/`: `PCUICRed1Guard.v` (new) and `guard_red1` in `PCUICGuardCondition.v` (above).
- `pipeline/`: `--engine` flag and the GC policy (`main.ml`), `run_checker_*_{lazy,eager}` and the
  header paragraph (`Driver.v`), `Inputs.v`, `Makefile`, `run_tests.sh` (`R4A_ENGINE`).
- Build: `Makefile` (`lazy` in `all`, `.PHONY`, install/clean/vos/mrproper/.merlin),
  `configure.sh`, `.gitignore`.
- Rebase fix-up (`REBASE.md` §3): `lazy/theories/EnvMap.v` (moved verbatim from
  `common/theories/EnvMap.v`, which upstream deleted as unimported, 2efc5f7be) and
  `lazy/theories/PCUICRetainedLemmas.v` (four lemmas upstream deleted as unused, d112c5c3c:
  `lift_mkApps`, `subst_context_comm`, `closedn_smash_context`,
  `declared_inductive_closed_params_inst`).  **Question to maintainers**: restore them upstream
  instead?

## Performance

Bench (`lazy/bench/run.sh results/final-pr.tsv 7 60 "old vlazy veager evalue-on"`): one process per
(row, side), Rocq's GC policy, `Gc.full_major` before each run, a warm-up, median of 7 (3 if a run
takes > 5 s, 1 if > 30 s), timeout 60 s; 1-min load average 2.6–4.3 (shared machine).  ms, total
(load / run).  vlazy/veager: the verified engines; prototype: lv-V1's `evalue-on` (not verified).
Rocq kernel: **not re-measured**; mul100, fact8, church_exp, shared_let, A1 are kernel conversion
(CONV − REFL) from `lazy/gates/perf/REPORT-rocq-kernel.md` §2, the others are the "Rocq lazy" column
of `lazy/bench/RESULTS-value.md` (`eval lazy`, a different measurement).

| row | old | lazy | eager | prototype | Rocq kernel (ref.) |
|---|---|---|---|---|---|
| mul100 | 185 | 8.49 (2.61 / 5.91) | 8.19 (2.69 / 5.47) | 10.4 (3.26 / 7.09) | 4 |
| fact8 | 4411 | 38.7 (10.7 / 27.9) | 35.9 (10.3 / 25.7) | 43.8 (12.7 / 30.7) | 20 |
| church_exp | 2630 | 23.3 (4.35 / 19.0) | 20.6 (4.43 / 16.1) | 24.5 (5.14 / 19.4) | 18 |
| shared_let | 779 | 19.0 (5.25 / 13.8) | 18.2 (5.09 / 13.1) | 21.9 (6.17 / 15.8) | 8 |
| A1_fin_proofs | 109 | 10.5 (2.98 / 7.50) | 9.88 (2.96 / 6.93) | 12.3 (3.28 / 8.98) | 5 |
| A2_fin_proj | 747 | 2.96 (0.85 / 2.13) | 2.87 (0.80 / 2.04) | 3.12 (0.88 / 2.24) | 1 (eval lazy) |
| D_pfilter | 392 | 5.06 (0.34 / 4.71) | 4.76 (0.35 / 4.41) | 4.90 (0.33 / 4.57) | 6 (eval lazy) |
| kchain20k | timeout | 13.2 (4.79 / 8.52) | 13.0 (4.71 / 8.28) | 13.4 (5.17 / 8.25) | 28 (eval lazy) |
| fold200 | timeout | 430 (5.19 / 425) | 442 (5.51 / 437) | 448 (6.35 / 442) | 660 (eval lazy) |
| rev1000 | timeout | 288 (0.54 / 287) | 288 (0.55 / 287) | 287 (0.58 / 287) | 293 (eval lazy) |
| map200 | 10.0 | 10.5 (3.48 / 6.97) | 9.62 (3.24 / 6.38) | 15.0 (3.73 / 11.3) | 1 (eval lazy) |
| E2_tauto | 191 | 0.61 (0.22 / 0.39) | 0.61 (0.22 / 0.38) | 0.60 (0.21 / 0.39) | <1 (eval lazy) |

Verdicts over all 53 rows: old 40 true / 5 false / 2 none / 6 timeout; lazy 44 / 5 / 3 / 1 timeout
(fold_Nadd); eager 44 / 5 / 4 / 0; prototype 38 / 2 / 12 / 1.  No contradictory verdict.  The `none`s
of the verified engines: `undecided_var`, `undecided_fuel` (expected `none`), `open_mul` (an open
term, `WP-FFix.md` §5 table), and on eager `open_add` (LIMIT below).

Pipeline (`checker.exe --engine=E FLAG INPUT`, wall s and max RSS MB from `/usr/bin/time`, 3 runs
interleaved, medians; same verdict for the three engines):

| input | verdict | old | lazy | eager | max RSS old / lazy / eager |
|---|---|---|---|---|---|
| stdlib_nat `--prop` | REJECT (expected) | 0.78 | 0.40 | 0.41 | 265 / 199 / 199 |
| stdlib_nat `--sprop` | REJECT (not a manifest case) | 0.17 | 0.17 | 0.18 | 157 / 157 / 157 |
| synthetic_500 | ACCEPT | 0.38 | 0.37 | 0.37 | 309 / 309 / 309 |
| synthetic_2000 | ACCEPT | 2.27 | 2.27 | 2.28 | 589 / 589 / 589 |
| DirectImport (Lean) | ACCEPT | 0.03 | 0.03 | 0.03 | 38 / 34 / 34 |
| QuotImport (Lean) | ACCEPT | 0.03 | 0.03 | 0.03 | 44 / 40 / 40 |

Where the gap to Rocq's kernel is (`WP-KP.md`, "Attribution" and "Acceptance status"; mul100,
perf): (1) the **load**, which the kernel does not have: translation of the goal to il, the δ closure
and the tables (2.2–2.5 ms of mul100's ~8), half of it kernel-name equality on strings (no
hash-consing); (2) the **comparison layer**: the type-directed driver (declaration lookups,
telescopes, injection, about 1.1 ms) plus view/spine plumbing (about 2.0 ms) against the kernel's
untyped compare loop (0.7 ms); (3) the **machine** itself is about 1.2x CClosure (2.9 vs 2.4 ms).
WP-KP measured run 0.9–1.6x and total 1.1–2.2x of the kernel on the five reference rows; this
session's lazy totals are 1.3x (church_exp) to 2.4x (shared_let) at a load average of 2.6–4.3
(WP-KP's session: 2.9–3.8).

## Remaining LIMITs (sound: the engine answers `None`, the old comparator decides)

From `lazy/gates/FINAL.md` §6 and the WP packets:
- **`FFix` frames on eager**: `open_add` (`veager` `none`): eager δ unfolds `add` to its fixpoint
  stuck on the η-variable and `vframes` declines on an `FFix` frame; lazy decides it
  (`WP-V7.md` §13.3(b)).  Fix: a typed walk of `FFix` frames (spec clause and proofs).
- **The update seen by other sharers of a thunk** (the kernel's `Zupdate` into shared cells) is not
  built (`WP-V6a.md` §6).  Visible as `fold_Nadd` timing out on lazy (eager: 22 ms).  `WP-V6a.md`
  attributes this row to δ at use rather than to sharing; that is an inference, the hypothesis S7
  would test.
- **Declared types**: an inductive's own block referenced at another universe instance, and
  hypothesis atoms (or declined leaves) inside a declared type, are not loaded, so `inject` declines
  there (`FINAL.md` §6, WP-FFix).  No bench row is known to hit them.
- The other `None`s of `FINAL.md` §6 (C4 lets, `pinvert = None`, `HCase` heads, D3/D5) are unchanged.
- Fallbacks to the old comparator on the pipeline inputs: **0** (manifest inputs and Lean
  fixtures, lazy and eager: 161 accepted / 0 rejected / 0 fallback, plus 20 / 0 / 0 on upstream's
  three new tests; `REBASE.md` §4, instrumented build; not re-counted for this draft).

## Follow-ups (not in this PR)

- `vproj`: a spec v6.16 operation for a projection's value (`vprojs`, `FProj`; `WP-KP.md` branch B,
  open item 3).
- KP-L (lazy translation) and KP-S (a session across problems) for the load.
- The `FFix` typed walk in `vframes` (lifts `open_add` on eager).
- δ at use for applied atoms (S7, `WP-V6a-plan.md`).
- Flip the default engine to `lazy`.

## Review history (`lazy/gates/`)

| WP | plan | packet | review | verdict |
|---|---|---|---|---|
| V6a (kernel flex-vs-rigid step in `unfold1`) | `WP-V6a-plan.md` | `WP-V6a.md` | `WP-V6a-review.md` | accept with changes; applied |
| V7 (extraction, `--engine`) | `WP-V7-plan.md` | `WP-V7.md` | `WP-V7-review.md` | accept with changes; applied |
| FFix (declared types in the closure) | `WP-FFix-plan.md` | `WP-FFix.md` | `WP-FFix-review.md` | accept with changes (documentation); applied |
| KP (kernel parity) | `WP-KP-plan.md` | `WP-KP.md` | `WP-KP-review.md` | accept with changes; applied; residual accepted as is (`WP-KP.md` "Acceptance status") |
| GIDX (binary indices) | `WP-GIDX-plan.md` | `WP-GIDX.md`, `WP-GIDX-E2.md` | `WP-GIDX-review.md` | accept; S1 and nits applied (`REBASE.md` §5) |

Earlier packets (lazy port A1–E1, V1–V5, Mb, INT): `lazy/gates/WP-*.md`, `FINAL.md`; the rebase:
`REBASE.md`.

## How to build and test

```sh
./configure.sh local
make -j8 safechecker          # MetaRocq incl. export (~24 min)
make -j8 lazy                 # lazy/ (~3 min)
make -C pipeline              # checker.exe
make -C pipeline test                         # old engine
R4A_ENGINE=lazy  make -C pipeline test        # failures: 0 expected
R4A_ENGINE=eager make -C pipeline test
# bench (optional, separate sub-project):
cd lazy/bench && make harness && ./run.sh results/out.tsv 7 60 "old vlazy veager"
```

## Size

`git diff --stat origin/unified-import...lv-lazy-pr | tail -1`:
`576 files changed, 441051 insertions(+), 272 deletions(-)`

Most of it is generated or historical:

| path | files | + / − |
|---|---|---|
| `lazy/bench/extracted/` (generated extraction, tracked) | 270 | +337489 / −0 |
| `lazy/bench/results/` (measurements) | 61 | +6433 / −0 |
| `lazy/bench/` other (harness, rows, scripts, RESULTS-value.md) | 26 | +3306 / −0 |
| `lazy/theories/` (engines, specs, proofs) | 107 | +63679 / −0 |
| `lazy/il2/` (il2 machine and proofs) | 19 | +11611 / −0 |
| `lazy/gates/` (plans, packets, reviews) | 41 | +11304 / −0 |
| `lazy/` other (Makefile, _RocqProject.in) | 2 | +173 / −0 |
| `LAZY_PORT_PLAN.md`, `VALUE_PLAN.md` (design history) | 2 | +3075 / −0 |
| `safechecker/` | 37 | +3675 / −236 |
| `pcuic/` | 3 | +140 / −5 |
| `pipeline/` | 5 | +146 / −28 |
| build files (`Makefile`, `configure.sh`, `.gitignore`) | 3 | +20 / −3 |

🤖 Generated with [Claude Code](https://claude.com/claude-code)
