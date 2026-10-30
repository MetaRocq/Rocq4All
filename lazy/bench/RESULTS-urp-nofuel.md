# RESULTS-urp-nofuel: the fuel-free engines on the bench (WP-U7i, with WP-U5)

Branch `urp-u7i` (worktree `Rocq4All-urp-u7i`, off `lv-lazy-urp` 0fc9c50d9 = U7g merged).  Plan:
LAZY_URP_NOFUEL §3 WP-U7i, §1.4.  **Result: bad.**  The fuel-free engines give the same verdicts as the
fuelled ones (except where fuel was the reason for `none`), but they are **2–16x slower** than the fuelled
code on every row that computes, and up to 16x slower than the lv-lazy-pr numbers.  Following the standing
rule, benchmarking stopped at one full pass and the cause was profiled; §Cause gives it with
measurements, §Fix the proposed remedy (the §1.4 follow-up, now necessary, plus a tail-call node).

## Sides

- `old`: the checker's conversion on this base, `isconv_template_split` (the split step under
  `computational_pfix`), as in RESULTS-urp.md.
- `vlazy` / `veager` (NEW meaning): `ValueTreeEngine.value_compare_p_lazy` / `_eager`, the comparators of
  `ValueEngines.lazy_engine` / `eager_engine` that `pipeline/checker.exe --engine=lazy|eager` runs:
  `computational_pfix ValueTreeEngine.ebody` (no fuel; values taken with the erased definedness proof).
  Timed in three stages exactly as `value_compare_pw`'s body (`BenchAll.vt_pre`, `vt_load` = the `Cload`
  run, `vt_run` = the `Cdr … Dcompare` run); `vlazy0`/`veager0` call `BenchAll.run_vt` uninstrumented.
  The extracted modules are the checker's (`extracted-unary/{PartialLazy,ILLazyTree,VGTree,
  ValueDriverTree,ValueTreeEngine}.ml` = `pipeline/extracted/*.ml` up to module renaming by the
  extraction blacklist; `PartialLazy.ml` byte-identical).
- `vlazy_fuel` / `veager_fuel`: the fuelled verified blocks (`ValueDriverLazy.BL` / `ValueDriverEager.BE`,
  the sides called `vlazy`/`veager` before this file), on the cyclic infinite fuel of the unary build;
  **bench-only, for comparison** (not on the checker's extracted path).
- `ref lazy (final-pr)`: lv-lazy-pr's `vlazy` (`results/final-pr.tsv`, int build, 2026-10-22).

## Setup and commands

- Machine: `zbook`, AMD Ryzen AI Max+ PRO 395 (16 cores / 32 threads), 94 GB, Linux 7.2.6-arch2-1; OCaml
  4.14.2 + flambda (`-O3`), opam switch `plazy-dev`.  Shared machine: 1-min load average 2.4–4.5 during
  `urp-nofuel.tsv` (other agents' builds; a `rocqworker` at 100% throughout).
- Build (in this worktree only; artefacts copied from `Rocq4All-urp-u7g`, mtimes aligned, `make -n` empty for
  safechecker/lazy/pipeline): `make -C lazy/bench unary` (5.5 min: `make coq` + `BenchExtractUnary.v` +
  `UNARY=1 ./build_harness.sh`).
- Run: `./run.sh results/urp-nofuel.tsv 5 60 "old vlazy veager vlazy_fuel veager_fuel"` (unary build =
  the checker's numerals, Rocq's GC policy = 32 Mword minor heap, `space_overhead` 120, as `checker.exe`;
  `Gc.full_major` before each run, warm-up, median of 5 (3 if > 5 s), timeout 60 s).  `fuelold` not re-run
  (unchanged code; see `urp.tsv`).
- Tables: `python3 compare_nofuel.py results/urp-nofuel.tsv results/final-pr.tsv`.
- Diagnosis: `results/urp-nofuel-nogc.tsv` (`ROCQGC=0 OCAMLRUNPARAM=s=512M,o=120`: no minor GC inside a
  run), `results/urp-nofuel-variants.tsv` (the hand-patched variants of `nofuel_variants.sh`, §Cause),
  `perf record -F 2000 ./_build-unary/harness prof ROW SIDE N`, call counts from an instrumented copy of
  `PartialLazy.ml` (scratch, not committed).

## Verdicts (53 rows)

- old: false 5, none 1, timeout 6, true 41
- vlazy: false 5, none 5, timeout 1, true 42
- veager: false 5, none 6, true 42
- vlazy_fuel: false 5, none 6, timeout 1, true 41
- veager_fuel: false 5, none 7, true 41
- VERDICT CHANGE undecided_fuel vlazy: fuel-free true / fuelled none
- VERDICT CHANGE undecided_fuel veager: fuel-free true / fuelled none

- No contradiction (true vs false) across sides; no verdict against a row's expectation.
- Fuel-free vs fuelled: identical on every row except `undecided_fuel` (the row with `pb_fuel = Some 50`,
  whose `none` IS fuel exhaustion; the fuel-free engines have no fuel and answer `true`, as `old` does).
- `fold_Nadd`: timeout (60 s) for both lazy sides, `true` for both eager sides (as on lv-lazy-pr).
- `open_add`: eager `none` on both eager sides (as on lv-lazy-pr).
- **`guarded_fix_8/16/32`: `none` on all four engine sides**, fuelled included (on `urp.tsv`/`final-pr.tsv`
  the fuelled blocks answered `true`): the singleton-step restriction D5 (LAZY_URP_NOFUEL §2.6,
  `match` under an `FFix` frame) is in the shared driver text, which the fuelled block follows by literal
  equality.  Expected; §2.12 drops D5 with the `SN_k` change in progress — re-run these three rows then
  (`ROWS='guarded_fix_.*' ./run.sh …`).  **Re-run after the D5 drop (urp-u8d5, `results/urp-u8d5-guarded.tsv`): `true` on all four engine sides
  (and `old`).**  Those rows put the singleton under `FFix` frames; under a LET-BEARING case frame the step
  still declined there (`vframe_lets_ok`, D5′).  D5′ dropped in urp-u8fix: new row `singleton_letframe` (the
  singleton under a case on an inductive with a let-bound constructor field), `results/urp-u8fix-letframe.tsv`
  — see `lazy/gates/WP-urp-u8fix.md`.  With both, the singleton fires under any evaluation context the view
  produces, as the kernel.
- `beta_8/16/32/64`: same verdict, but the fuel-free shortcut `template_syntax_equal_s` takes no surface
  (β) step (WP-U7c, by design), so these rows go through load + run (0.05–0.1 ms) where the fuelled
  shortcut answered at once (0.003–0.05 ms).  Negligible in absolute terms.

## Per row (ms, median; engines: total (load / run); ratios = fuel-free / fuelled)

| row | verdict (old/vlazy/veager/vlazy_fuel/veager_fuel) | old | vlazy | veager | vlazy_fuel | veager_fuel | ref lazy (final-pr) | lazy/lazyF | load | run | eager/eagerF |
|---|---|---|---|---|---|---|---|---|---|---|---|
| applications_8 | t/t/t/t/t | 0.002 | 0.003 (0 / 0) | 0.003 (0 / 0) | 0.002 (0 / 0) | 0.001 (0 / 0) | 0.001 (0 / 0) | 1.50 | - | - | 3.00 |
| applications_16 | t/t/t/t/t | 0.002 | 0.005 (0 / 0) | 0.002 (0 / 0) | 0.004 (0 / 0) | 0.002 (0 / 0) | 0.001 (0 / 0) | 1.25 | - | - | 1.00 |
| applications_32 | t/t/t/t/t | 0.003 | 0.003 (0 / 0) | 0.002 (0 / 0) | 0.003 (0 / 0) | 0.002 (0 / 0) | 0.002 (0 / 0) | 1.00 | - | - | 1.00 |
| applications_64 | t/t/t/t/t | 0.004 | 0.003 (0 / 0) | 0.008 (0 / 0) | 0.004 (0 / 0) | 0.004 (0 / 0) | 0.002 (0 / 0) | 0.75 | - | - | 2.00 |
| product_refutation_16 | f/f/f/f/f | 0.021 | 0.08 (0.04 / 0.035) | 0.07 (0.036 / 0.03) | 0.057 (0.036 / 0.017) | 0.061 (0.035 / 0.016) | 0.041 (0.025 / 0.013) | 1.40 | 1.11 | 2.06 | 1.15 |
| product_refutation_32 | f/f/f/f/f | 0.098 | 0.096 (0.04 / 0.047) | 0.105 (0.045 / 0.051) | 0.07 (0.037 / 0.023) | 0.077 (0.043 / 0.024) | 0.055 (0.028 / 0.018) | 1.37 | 1.08 | 2.04 | 1.36 |
| product_refutation_64 | f/f/f/f/f | 0.605 | 0.169 (0.052 / 0.091) | 0.17 (0.051 / 0.093) | 0.116 (0.043 / 0.045) | 0.117 (0.044 / 0.044) | 0.088 (0.033 / 0.03) | 1.46 | 1.21 | 2.02 | 1.45 |
| guarded_fix_8 | t/n/n/n/n | 0.018 | 0.079 (0.058 / 0.02) (none) | 0.094 (0.064 / 0.027) (none) | 0.068 (0.056 / 0.012) (none) | 0.068 (0.055 / 0.012) (none) | 0.062 (0.04 / 0.021) | 1.16 | 1.04 | 1.67 | 1.38 |
| guarded_fix_16 | t/n/n/n/n | 0.018 | 0.08 (0.06 / 0.02) (none) | 0.075 (0.055 / 0.02) (none) | 0.085 (0.063 / 0.02) (none) | 0.072 (0.058 / 0.013) (none) | 0.07 (0.046 / 0.023) | 0.94 | 0.95 | 1.00 | 1.04 |
| guarded_fix_32 | t/n/n/n/n | 0.033 | 0.128 (0.087 / 0.038) (none) | 0.098 (0.071 / 0.027) (none) | 0.083 (0.066 / 0.017) (none) | 0.108 (0.08 / 0.025) (none) | 0.077 (0.052 / 0.025) | 1.54 | 1.32 | 2.24 | 0.91 |
| cofix_observations_8 | t/t/t/t/t | 0.011 | 0.091 (0.053 / 0.037) | 0.091 (0.054 / 0.037) | 0.073 (0.047 / 0.025) | 0.076 (0.048 / 0.025) | 0.05 (0.036 / 0.014) | 1.25 | 1.13 | 1.48 | 1.20 |
| cofix_observations_16 | t/t/t/t/t | 0.013 | 0.113 (0.051 / 0.062) | 0.142 (0.067 / 0.072) | 0.081 (0.047 / 0.034) | 0.089 (0.051 / 0.037) | 0.063 (0.04 / 0.022) | 1.40 | 1.09 | 1.82 | 1.60 |
| cofix_observations_32 | t/t/t/t/t | 0.017 | 0.171 (0.055 / 0.115) | 0.189 (0.061 / 0.13) | 0.126 (0.055 / 0.071) | 0.144 (0.061 / 0.082) | 0.081 (0.041 / 0.039) | 1.36 | 1.00 | 1.62 | 1.31 |
| beta_8 | t/t/t/t/t | 0.013 | 0.082 (0.049 / 0.028) | 0.05 (0.033 / 0.016) | 0.003 (0 / 0) | 0.004 (0 / 0) | 0.002 (0 / 0) | 27.33 | - | - | 12.50 |
| beta_16 | t/t/t/t/t | 0.017 | 0.096 (0.056 / 0.035) | 0.058 (0.035 / 0.02) | 0.005 (0 / 0) | 0.006 (0 / 0) | 0.004 (0 / 0) | 19.20 | - | - | 9.67 |
| beta_32 | t/t/t/t/t | 0.018 | 0.056 (0.034 / 0.019) | 0.065 (0.04 / 0.022) | 0.012 (0 / 0) | 0.012 (0 / 0) | 0.01 (0 / 0) | 4.67 | - | - | 5.42 |
| beta_64 | t/t/t/t/t | 0.066 | 0.073 (0.041 / 0.029) | 0.081 (0.045 / 0.031) | 0.05 (0 / 0) | 0.047 (0 / 0) | 0.044 (0 / 0) | 1.46 | - | - | 1.72 |
| mul30 | t/t/t/t/t | 4.46 | 2.04 (0.32 / 1.72) | 2.12 (0.306 / 1.82) | 1.02 (0.322 / 0.705) | 1.05 (0.32 / 0.683) | 0.82 (0.29 / 0.528) | 2.00 | 0.99 | 2.44 | 2.03 |
| mul100 | t/t/t/t/t | 207 | 25 (2.89 / 22.1) | 23 (3.04 / 20) | 10.7 (2.87 / 7.83) | 10.6 (2.88 / 7.7) | 8.49 (2.61 / 5.91) | 2.34 | 1.01 | 2.82 | 2.17 |
| fold200 | ti/t/t/t/t | timeout | 2.69e+03 (5.99 / 2.68e+03) | 2.63e+03 (6.46 / 2.62e+03) | 493 (6.04 / 487) | 506 (5.94 / 500) | 430 (5.19 / 425) | 5.45 | 0.99 | 5.51 | 5.19 |
| rev1000 | ti/t/t/t/t | timeout | 979 (0.608 / 979) | 973 (0.594 / 973) | 263 (0.587 / 263) | 269 (0.59 / 268) | 288 (0.535 / 287) | 3.72 | 1.04 | 3.72 | 3.62 |
| map200 | t/t/t/t/t | 10.7 | 37.4 (4.32 / 33.1) | 24.5 (4.41 / 20) | 12 (3.85 / 8.24) | 11.7 (3.9 / 7.75) | 10.5 (3.48 / 6.97) | 3.11 | 1.12 | 4.02 | 2.10 |
| fold10_delta | t/t/t/t/t | 0.497 | 0.337 (0.117 / 0.219) | 0.318 (0.112 / 0.203) | 0.2 (0.108 / 0.091) | 0.193 (0.112 / 0.079) | 0.158 (0.087 / 0.072) | 1.69 | 1.08 | 2.41 | 1.65 |
| open_mul | t/n/n/n/n | 0.159 | 0.201 (0.158 / 0.041) (none) | 0.188 (0.156 / 0.029) (none) | 0.163 (0.139 / 0.022) (none) | 0.156 (0.135 / 0.017) (none) | 0.127 (0.11 / 0.015) (none) | 1.23 | 1.14 | 1.86 | 1.21 |
| A1_fin_proofs | t/t/t/t/t | 121 | 35.5 (3.48 / 31.9) | 47.5 (3.56 / 43.9) | 12.4 (3.23 / 8.79) | 12.1 (3.85 / 8.24) | 10.5 (2.98 / 7.5) | 2.86 | 1.08 | 3.63 | 3.92 |
| A2_fin_proj | t/t/t/t/t | 806 | 8.27 (0.992 / 7.21) | 8.17 (0.987 / 7.19) | 3.38 (0.943 / 2.44) | 3.35 (0.946 / 2.38) | 2.96 (0.848 / 2.13) | 2.45 | 1.05 | 2.95 | 2.44 |
| A3_fin_free | t/t/t/t/t | 737 | 7.66 (0.885 / 6.77) | 7.5 (0.859 / 6.66) | 3.08 (0.803 / 2.28) | 3.07 (0.789 / 2.27) | 2.7 (0.695 / 2.01) | 2.48 | 1.10 | 2.98 | 2.44 |
| B1_search_proofs | t/t/t/t/t | 21.7 | 19.1 (2.95 / 16.3) | 19.4 (3.17 / 16.2) | 9.03 (2.53 / 6.51) | 8.91 (2.54 / 6.36) | 7.69 (2.33 / 5.35) | 2.12 | 1.16 | 2.50 | 2.17 |
| B3_search_free | ti/t/t/t/t | timeout | 19.6 (0.321 / 19.3) | 19.8 (0.32 / 19.5) | 6.19 (0.299 / 5.88) | 6.66 (0.295 / 6.31) | 5.85 (0.234 / 5.62) | 3.17 | 1.07 | 3.28 | 2.97 |
| C1_gcd_wf | t/t/t/t/t | 303 | 15.3 (11.1 / 4.14) | 15.3 (11.1 / 4.24) | 11.6 (10.3 / 1.19) | 12.1 (10.9 / 1.23) | 9.94 (8.89 / 1.07) | 1.32 | 1.07 | 3.47 | 1.27 |
| C2_vrev | t/t/t/t/t | 47.4 | 6.96 (0.874 / 6.06) | 7 (0.899 / 6.1) | 2.8 (0.84 / 1.96) | 2.73 (0.827 / 1.91) | 2.48 (0.702 / 1.77) | 2.49 | 1.04 | 3.10 | 2.56 |
| D_pfilter | t/t/t/t/t | 544 | 17 (0.473 / 16.6) | 16.6 (0.466 / 16.1) | 5.62 (0.421 / 5.21) | 5.05 (0.442 / 4.62) | 5.06 (0.345 / 4.71) | 3.03 | 1.12 | 3.19 | 3.28 |
| E2_tauto | t/t/t/t/t | 222 | 1.88 (0.353 / 1.52) | 1.74 (0.296 / 1.44) | 0.747 (0.302 / 0.428) | 0.733 (0.297 / 0.435) | 0.609 (0.219 / 0.39) | 2.51 | 1.17 | 3.56 | 2.37 |
| kchain20k | ti/t/t/t/t | timeout | 221 (5.7 / 215) | 216 (5.57 / 210) | 13.7 (5.11 / 8.43) | 14.6 (5.46 / 8.99) | 13.2 (4.79 / 8.52) | 16.16 | 1.12 | 25.54 | 14.72 |
| kchain100k | ti/t/t/t/t | timeout | 1.26e+03 (28.9 / 1.23e+03) | 1.28e+03 (30 / 1.25e+03) | 76.5 (28 / 48.4) | 78.1 (28.7 / 49.4) | 72.7 (27.1 / 46) | 16.46 | 1.03 | 25.39 | 16.39 |
| fold_Nadd | ti/ti/t/ti/t | timeout | timeout | 240 (5.43 / 234) | timeout | 25.7 (5.23 / 20.5) | timeout | - | - | - | 9.34 |
| church_mul | t/t/t/t/t | 322 | 24.1 (3.1 / 21.1) | 24.3 (3.11 / 20.8) | 10.6 (2.81 / 7.74) | 10.6 (2.96 / 7.65) | 8.55 (2.65 / 5.9) | 2.29 | 1.10 | 2.72 | 2.29 |
| church_exp | t/t/t/t/t | 3.08e+03 | 217 (5.04 / 212) | 198 (4.83 / 194) | 26.2 (4.78 / 21.4) | 24.5 (4.56 / 19.9) | 23.3 (4.35 / 19) | 8.28 | 1.05 | 9.91 | 8.11 |
| dead_arg | t/t/t/t/t | 0.009 | 0.091 (0.072 / 0.019) | 0.092 (0.073 / 0.018) | 0.08 (0.066 / 0.013) | 0.077 (0.065 / 0.011) | 0.061 (0.05 / 0.01) | 1.14 | 1.09 | 1.46 | 1.19 |
| shared_let | t/t/t/t/t | 921 | 145 (5.92 / 139) | 127 (5.67 / 122) | 23.3 (5.88 / 17.7) | 21.3 (5.72 / 15.6) | 19 (5.25 / 13.8) | 6.21 | 1.01 | 7.86 | 5.97 |
| open_add | t/t/n/t/n | 486 | 12.1 (1.49 / 10.6) | 1.55 (1.53 / 0.021) (none) | 5.54 (1.49 / 4.02) | 1.5 (1.48 / 0.013) (none) | 4.61 (1.39 / 3.22) | 2.19 | 1.00 | 2.64 | 1.04 |
| mr_string_of_kername | t/t/t/t/t | 0.303 | 8.53 (8.3 / 0.211) | 8.3 (8.13 / 0.167) | 7.95 (7.85 / 0.099) | 7.99 (7.9 / 0.083) | 0.904 (0.827 / 0.076) | 1.07 | 1.06 | 2.13 | 1.04 |
| mr_string_of_nat | t/t/t/t/t | 298 | 8.29 (5.79 / 2.5) | 8.32 (5.8 / 2.48) | 6 (5.57 / 0.419) | 6.03 (5.58 / 0.454) | 1.19 (0.785 / 0.406) | 1.38 | 1.04 | 5.97 | 1.38 |
| add200 | t/t/t/t/t | 4.39 | 1.05 (0.236 / 0.81) | 0.998 (0.232 / 0.766) | 0.533 (0.232 / 0.299) | 0.533 (0.228 / 0.293) | 0.415 (0.197 / 0.217) | 1.96 | 1.02 | 2.71 | 1.87 |
| rev10 | t/t/t/t/t | 0.283 | 0.358 (0.148 / 0.205) | 0.293 (0.12 / 0.172) | 0.197 (0.115 / 0.081) | 0.178 (0.105 / 0.069) | 0.148 (0.087 / 0.059) | 1.82 | 1.29 | 2.53 | 1.65 |
| fact8 | t/t/t/t/t | 4.94e+03 | 276 (11.5 / 264) | 288 (11.5 / 277) | 48.6 (11.1 / 36.3) | 46.8 (11.6 / 35.3) | 38.7 (10.7 / 27.9) | 5.68 | 1.03 | 7.29 | 6.15 |
| zmul | t/t/t/t/t | 1.48 | 0.251 (0.126 / 0.128) | 0.246 (0.12 / 0.125) | 0.189 (0.127 / 0.061) | 0.167 (0.11 / 0.056) | 0.141 (0.091 / 0.05) | 1.33 | 0.99 | 2.10 | 1.47 |
| ack23 | t/t/t/t/t | 0.153 | 0.12 (0.061 / 0.058) | 0.12 (0.063 / 0.057) | 0.094 (0.059 / 0.034) | 0.088 (0.058 / 0.029) | 0.069 (0.043 / 0.025) | 1.28 | 1.03 | 1.71 | 1.36 |
| share_beta | t/t/t/t/t | 105 | 3.9 (0.461 / 3.44) | 3.75 (0.467 / 3.28) | 1.73 (0.452 / 1.27) | 1.49 (0.453 / 1.03) | 1.45 (0.406 / 1.04) | 2.26 | 1.02 | 2.70 | 2.52 |
| mul30_neq | f/f/f/f/f | 4.25 | 2.14 (0.315 / 1.83) | 2.08 (0.311 / 1.77) | 1.04 (0.301 / 0.738) | 1.01 (0.299 / 0.714) | 0.844 (0.276 / 0.567) | 2.06 | 1.05 | 2.47 | 2.06 |
| fact8_neq | f/f/f/f/f | 4.89e+03 | 288 (11.4 / 276) | 295 (11.4 / 283) | 51.1 (11.2 / 39.9) | 50.6 (11.1 / 39.1) | 40.3 (10.3 / 30) | 5.63 | 1.02 | 6.92 | 5.83 |
| undecided_var | n/n/n/n/n | 0.005 (none) | 0.025 (0.024 / 0) (none) | 0.027 (0.025 / 0) (none) | 0.025 (0.024 / 0) (none) | 0.025 (0.024 / 0) (none) | 0.018 (0.017 / 0) (none) | 1.00 | 1.00 | - | 1.08 |
| undecided_fuel | t/t/t/n/n | 214 | 22.7 (2.95 / 19.7) | 23.4 (2.84 / 20.7) | 2.92 (2.9 / 0.022) (none) | 2.95 (2.93 / 0.017) (none) | 2.72 (2.71 / 0.016) (none) | 7.75 | 1.02 | 895.86 | 7.93 |

`lazy/lazyF`, `load`, `run`: vlazy over vlazy_fuel (total, load column, run column); `eager/eagerF`:
totals.  `-` where a side has no load/run (shortcut answer) or timed out.

## Reading

- **Load is unchanged** (ratio 0.95–1.3, mostly 1.0–1.1): the load is a handful of `Cload`/`Cclosure` calls
  around direct-style front-end code.
- **Run is 2–25x slower** on every row that computes.  Significant rows (> 5 ms): mul100 2.3x, A1 2.9x,
  A2 2.5x, B1 2.1x, C2 2.5x, D_pfilter 3.0x, E2 2.5x (1.9 ms), map200 3.1x, rev1000 3.7x, fold200 5.5x,
  shared_let 6.2x, fact8 5.7x, church_exp 8.3x, kchain20k 16x, kchain100k 16x; eager the same.
- Against lv-lazy-pr (`final-pr.tsv`, int build): mul100 25 vs 8.5 ms, church_exp 217 vs 23, shared_let 145
  vs 19, fact8 276 vs 39, kchain100k 1260 vs 73, fold200 2690 vs 430.  (The fuelled sides here are within
  10–25% of final-pr; that part is unary numerals plus machine load, as in RESULTS-urp.md.)
- Against `old` the fuel-free engines still win where the old comparator is slow (A2 806 vs 8.3 ms, fact8
  4940 vs 276, church_exp 3080 vs 217) and still decide the 5 rows on which `old` times out, but they lose
  on map200 (37 vs 11) and are no longer 100x ahead on the δ/arithmetic rows.
- The pipeline (`checker.exe`, WP-urp-u7g gate 1) does not show it: its inputs make ≤ 58k comparator
  calls, all answered by cheap runs; the conversion is not on its critical path.

## Cause

1. **Every machine transition is a heap-allocated call node** (the §1.4 cost model, "one node + one
   closure per call"), and the evaluator issues 65–90% of all calls.  Call counts (instrumented
   `fix_F`): church_exp 2.45M calls, of which 2.0M `Cev` (evaluator: `Eeval` 770k, `Eapply` 557k,
   `Ebind_nest` 393k, `Egrab` 131k, …), `Cdr` 221k, `Cwhnf` 156k; mul100 530k (345k `Cev`); kchain20k
   1.40M (1.38M `Cev`).  Per call the extracted code allocates the `Cev (f, mr, E… (…))` record (≈ 9
   words), the `Rocq_o_rec` node (3), the continuation closure (3–8), the `computational_pfix` sigma pair
   `(y, __)` (3), plus the interpretation frame of `orec_inst`: **≈ 34 words per call** (church_exp: 80M
   words for the run vs 12.7M for the fuelled run, 6.3x; kchain20k 6.4x).  The fuelled machine
   (`ILLazyMachine.eval0`/`apply0`, flambda) passes these in registers and allocates only values.
   Without any GC (4 GB minor heap, `urp-nofuel-nogc.tsv`) the fuel-free run is still **2.0–9.3x** the
   fuelled one (fold200 9.3x, rev1000 7.6x, kchain20k 5.0x, D_pfilter 3.1x, church_exp 2.9x, mul100
   2.4x): the overhead is in the mutator, not only in the GC.
2. **Tail calls become non-tail calls.**  The tree bodies end a tail call with `o_rec x (fun x => o_ret x)`
   (`ILLazyTree.ev_body`: 29 such sites, `VGTree` 4, `ValueDriverTree` 2), and `orec_inst` interprets it
   as `orec_inst f a (k (r x)) r`, so the OCaml stack grows by one `orec_inst` frame (holding `k` and the
   caller's call record `a`) per machine step of an evaluation loop.  Max nesting of `orec_inst` as
   extracted / with identity continuations run as tail calls: mul100 60k / 20k, church_exp 107k / 41k,
   shared_let 120k / 40k, fact8 242k / 81k (2.6–3x deeper; fact8's native stack grows 12.5 → 15 MB, the
   fuelled run's not at all).  The retained frames keep caller records alive (more promotion, below).
3. **GC amplifies it**: under Rocq's policy (32 Mword = 256 MB minor heap) most fuelled runs allocate less
   than the minor heap (mul100 38 MB, church_exp 97 MB) and never collect inside a run; the fuel-free runs
   allocate 4.5–6.5x more (177 MB, 613 MB) and do, and each minor
   collection promotes the run's live young data: `perf` on church_exp: `caml_oldify_one` 39%,
   `caml_oldify_mopup` 10%, marking/sweeping/free-list 15% — ≈ 2/3 of the time; promoted 3.4M words per
   run vs 0 for the fuelled run.  With the 4 GB minor heap church_exp's run drops 213 → 73 ms (fuelled 22).

Ruled out: re-wrapping by `orec_bind` (0.1–0.2 re-wraps per call), the load (unchanged), the §2.5 mask and
the §2.7 cache change (would show in specific rows, not uniformly; the direct-style substitute below, which
keeps both, removes the overhead), algorithmic differences (verdicts and the direct-style substitute's
timings match the fuelled block).

### Attribution by substitution (`nofuel_variants.sh`, `results/urp-nofuel-variants.tsv`; vlazy, ms)

Hand-patched copies of the extracted code (diagnosis only):
`tail` = `orec_inst` runs a call with the identity continuation as an OCaml tail call;
`hyb` = the evaluator calls (`Cev` `Eeval`/`Eapply`/`Emkthunk`/`Emkthunks`) answered by the fuelled
direct-style machine (`ILLazyMachine.eval`/`apply`/…, literally equal to the tree evaluator, U7b) — a
stand-in for a direct-style evaluator; driver and ops stay `lorec`; `hybt` = both.

| row | fuel-free | tail | hyb | hybt | fuelled |
|---|---|---|---|---|---|
| mul100 | 23.0 | 16.8 | 19.4 | 12.8 | 10.6 |
| fold200 | 2755 | 2401 | 587 | 548 | 484 |
| rev1000 | 983 | 959 | 166 | 167 | 262 |
| map200 | 36.3 | 22.9 | 21.9 | 20.2 | 12.2 |
| A1_fin_proofs | 35.4 | 33.2 | 21.3 | 20.4 | 12.4 |
| D_pfilter | 17.6 | 15.0 | 6.1 | 6.3 | 5.5 |
| B3_search_free | 19.9 | 16.0 | 6.5 | 6.8 | 6.3 |
| kchain20k | 221 | 128 | 13.8 | 13.5 | 14.8 |
| kchain100k | 1263 | 726 | 258 | 246 | 82 |
| church_exp | 218 | 177 | 151 | 113 | 26.0 |
| shared_let | 147 | 112 | 40.2 | 28.2 | 23.7 |
| fact8 | 278 | 203 | 200 | 141 | 48.0 |

- A direct-style evaluator alone brings the evaluator-bound rows back to the fuelled times (kchain20k,
  D_pfilter, B3, rev1000 — faster than fuelled —, fold200 +13%, shared_let +19% with `tail`).
- kchain100k `hybt` allocates 259 MB vs the fuelled 247 MB: just over the 256 MB minor heap, so it pays one
  minor GC promoting the whole live set (246 vs 82 ms) — the GC cliff of item 3, not code.
- What remains (church_exp 113 vs 26, fact8 141 vs 48, map200/A1 1.6x) is the driver/ops layer
  (church_exp: 400k `Cdr`/`Cwhnf`/… calls, ≈ 170 MB of the remaining extra allocation).

## Overhead of the partial-fixpoint encoding (answer to WP-U7i)

Run phase, fuel-free / fuelled, Rocq's GC policy: **2–3x on typical rows, 5–8x on long evaluations
(fold200, shared_let, fact8, church_exp), 16x on kchain**; without GC 2–9x.  Load: none.  Totals on the
row set: 2.0–3.1x for 1–40 ms rows, 3.7–16x for the 100 ms–3 s rows.  This exceeds the plan's expectation
(§1.4: "upstream's split step pays the same") because upstream's split step makes one call per
*conversion step* of a term-level reducer, while the il2 machine makes several calls per *machine
transition*, and a machine transition is ~10 ns in the fuelled code.

## Fix (proposal) and the §1.4 decision

**Recommendation: do the §1.4 follow-up now, before the fuel-free engines are the checker's default, in
two parts.**

1. **Direct-style evaluator** (the planned Bove–Capretta evaluator for the eleven-function block
   `eval/evargs/evfields/mkthunk(s)/bind_ctx/apply/grab/bind_nest/enter_fix/grabrec`): a hand-written
   graph, `Fix_F` on `Acc` (or a structural fixpoint on a domain proof), results in `sig`; called from the
   ops/driver as ONE `Cev` node per entry (as `hyb` does).  The domain predicate is the existing tree
   domain restricted to `Cev` (U7f2's `eval_domain` gives it under `SN Σ`; to be re-checked against the
   new graph), and the literal
   equality to `ILLazyMachine` (U7b) gives the verdict transfer unchanged.  Expected (by `hyb`): the
   evaluator-bound rows return to the fuelled times (kchain20k 221 → 14 ms, D_pfilter 17.6 → 6.1, rev1000
   983 → 166, fold200 2755 → 587).  Cost: the plan's estimate (§1.4) plus the extraction check that the
   `Acc`/`sig` arguments are erased (`Extraction Implicit`/`__`), so the extracted loop is `eval0`-shaped.
2. **Tail-call node in `lorec`**: `o_tail x` (result = the call's result, `C = B x`) interpreted by
   `orec_inst` as `r x` in tail position (graph/fuel clauses = those of `o_rec x o_ret`; the 35 identity
   continuations become `o_tail`).  Small library change (PartialLazy + the three bodies' literal
   equalities re-checked by `cbn`); −20–40% alone (kchain20k 221 → 128, shared_let 147 → 112), and with
   (1) church_exp 151 → 113, fact8 200 → 141.  It also restores constant stack on driver loops.
3. Then re-measure; if church_exp/fact8 (driver/ops-bound, still 3–4x) matter, the next target is the
   `Cwhnf/Cloop/Cunfold1` chain (the same direct-style treatment for `whnf`/`loop`), and dropping the
   `(y, __)` pair of `computational_pfix` (3 words per call; an extraction-level `Fix` without `sigma`).

Not a fix: enlarging the minor heap (it hides item 3 on some rows but changes the checker's GC policy and
leaves the 2–9x mutator overhead).

## Reproduce

```
make -C lazy/bench unary                       # extracted-unary/ + _build-unary/harness
cd lazy/bench && ./run.sh results/urp-nofuel.tsv 5 60 "old vlazy veager vlazy_fuel veager_fuel"
python3 compare_nofuel.py results/urp-nofuel.tsv results/final-pr.tsv
./nofuel_variants.sh /tmp/variants             # tail / hyb / hybt harnesses (diagnosis only)
```
