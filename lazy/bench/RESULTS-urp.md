# RESULTS-urp: the conversion bench on unified-roundtrip-port (WP-U5)

Branch `urp-u5` (off `lv-lazy-urp` abd010c62; harness commit bb58daf9e).  Sides:
`old` = the checker's conversion on this base, `isconv_template_split` (split step under
`computational_pfix`, partial, no fuel); `fuelold` = the fuelled Template block of lv-lazy-pr's base
(`MetaRocq.LazyLegacy.TemplateConversionFuel.template_compare`, = side `old` of `final-pr.tsv`);
`vlazy` / `veager` = the verified value-engine blocks (`ValueDriverLazy.BL`, `ValueDriverEager.BE`),
total ms (load / run).  Rocq's GC policy, `Gc.full_major` before each run, warm-up, median of 7
(3 if > 5 s, 1 if > 30 s), timeout 60 s.  Shared machine (other agents building): 1-min load
average 3.8–5.8 during `urp.tsv`, 3.1–8.0 during `urp-int.tsv`; **re-run when the machine is quiet
before quoting these numbers as final**.

- `results/urp.tsv`: `./run.sh results/urp.tsv 7 60 "old fuelold vlazy veager"` on the **unary build**
  (`make harness`; numerals as Rocq's inductives, the cyclic infinite fuel, as `pipeline/checker.exe`).
- `results/urp-int.tsv`: the same on the int-numeral build (`HARNESS=./_build/harness`, fuel `max_int`),
  the build of `final-pr.tsv`; for the like-for-like comparison only.

## Verdicts (53 rows; identical on both builds)

- old: false 5, none 1, timeout 6, true 41
- fuelold: false 5, none 2, timeout 6, true 40
- vlazy: false 5, none 3, timeout 1, true 44
- veager: false 5, none 4, true 44

No contradictory verdict across the four sides; no verdict against a row's expectation.  The engines'
counts are those of `final-pr.tsv` (lazy 44/5/3/1 timeout = fold_Nadd; eager 44/5/4/0).  `old` (split)
decides `undecided_fuel` (`true`, 206 ms: it has no fuel; the row's expectation `none` is for fuelled
sides), so it has one `none` (`undecided_var`) against `fuelold`'s two.  Timeouts of both old sides:
fold200, rev1000, B3_search_free, kchain20k, kchain100k, fold_Nadd (as `final-pr.tsv`'s old).

## The PR-description rows, int build, against final-pr.tsv (ref = final-pr: old = fuelled block)

| row | old (split) | fuelold | lazy | eager | ref old | ref lazy | ref eager |
|---|---|---|---|---|---|---|---|
| mul100 | 197 | 184 | 8.5 (2.77 / 5.75) | 8.07 (2.69 / 5.38) | 185 | 8.49 (2.61 / 5.91) | 8.19 (2.69 / 5.47) |
| fold200 | timeout | timeout | 444 (5.34 / 438) | 455 (5.27 / 450) | timeout | 430 (5.19 / 425) | 442 (5.51 / 437) |
| rev1000 | timeout | timeout | 293 (0.557 / 292) | 299 (0.558 / 298) | timeout | 288 (0.535 / 287) | 288 (0.545 / 287) |
| map200 | 10.2 | 9.74 | 10.2 (3.59 / 6.69) | 10.1 (3.73 / 6.37) | 10 | 10.5 (3.48 / 6.97) | 9.62 (3.24 / 6.38) |
| A1_fin_proofs | 109 | 105 | 10.8 (3.56 / 7.3) | 10.6 (3.42 / 7.08) | 109 | 10.5 (2.98 / 7.5) | 9.88 (2.96 / 6.93) |
| A2_fin_proj | 732 | 722 | 2.93 (0.798 / 2.12) | 2.91 (0.793 / 2.12) | 747 | 2.96 (0.848 / 2.13) | 2.87 (0.803 / 2.04) |
| D_pfilter | 503 | 386 | 5.11 (0.352 / 4.76) | 4.83 (0.349 / 4.48) | 392 | 5.06 (0.345 / 4.71) | 4.76 (0.346 / 4.41) |
| E2_tauto | 197 | 183 | 0.633 (0.227 / 0.402) | 0.619 (0.225 / 0.394) | 191 | 0.609 (0.219 / 0.39) | 0.606 (0.222 / 0.383) |
| kchain20k | timeout | timeout | 12.9 (4.84 / 8.12) | 13.4 (4.82 / 8.62) | timeout | 13.2 (4.79 / 8.52) | 13 (4.71 / 8.28) |
| church_exp | 2.67e+03 | 2.6e+03 | 22.5 (4.33 / 18.1) | 21.9 (4.48 / 17.4) | 2.63e+03 | 23.3 (4.35 / 19) | 20.6 (4.43 / 16.1) |
| shared_let | 785 | 768 | 19 (5.19 / 13.7) | 18.7 (5.24 / 13.4) | 779 | 19 (5.25 / 13.8) | 18.2 (5.09 / 13.1) |
| mr_string_of_kername | 0.249 | 0.218 | 0.966 (0.866 / 0.095) | 0.923 (0.853 / 0.068) | 0.217 | 0.904 (0.827 / 0.076) | 0.898 (0.828 / 0.068) |
| mr_string_of_nat | 272 | 162 | 1.18 (0.772 / 0.409) | 1.2 (0.782 / 0.415) | 163 | 1.19 (0.785 / 0.406) | 1.2 (0.797 / 0.401) |
| fact8 | 4.47e+03 | 4.5e+03 | 40.8 (12.1 / 28.1) | 41 (13.9 / 26.8) | 4.41e+03 | 38.7 (10.7 / 27.9) | 35.9 (10.3 / 25.7) |

## The same rows, unary build (the checker's setting)

| row | old (split) | fuelold | lazy | eager |
|---|---|---|---|---|
| mul100 | 204 | 198 | 8.39 (2.7 / 5.66) | 8.34 (2.8 / 5.54) |
| fold200 | timeout | timeout | 463 (5.63 / 457) | 457 (5.52 / 451) |
| rev1000 | timeout | timeout | 310 (0.571 / 309) | 293 (0.577 / 292) |
| map200 | 10.9 | 9.68 | 10.5 (3.89 / 6.54) | 10.2 (3.58 / 6.39) |
| A1_fin_proofs | 119 | 109 | 10.9 (3.75 / 7.22) | 10.8 (3.81 / 6.98) |
| A2_fin_proj | 767 | 733 | 3.06 (0.915 / 2.15) | 3.11 (0.912 / 2.2) |
| D_pfilter | 513 | 410 | 5.39 (0.402 / 4.98) | 4.85 (0.415 / 4.44) |
| E2_tauto | 207 | 197 | 0.693 (0.275 / 0.418) | 0.707 (0.278 / 0.427) |
| kchain20k | timeout | timeout | 13.7 (5.15 / 8.73) | 13.6 (5.15 / 8.33) |
| church_exp | 2.89e+03 | 2.8e+03 | 23.2 (4.71 / 18.5) | 21.2 (4.84 / 16.4) |
| shared_let | 883 | 766 | 19.9 (5.85 / 14) | 18.6 (5.7 / 12.9) |
| mr_string_of_kername | 0.277 | 0.242 | 8.03 (7.94 / 0.086) | 8.04 (7.96 / 0.075) |
| mr_string_of_nat | 279 | 162 | 5.97 (5.56 / 0.419) | 6 (5.58 / 0.412) |
| fact8 | 4.66e+03 | 4.51e+03 | 37.6 (11.2 / 26.4) | 36.8 (11.2 / 25.9) |

## Reading

- **Engines unchanged by the base**: on the int build vlazy/veager are within noise of `final-pr.tsv`
  on every row (mul100 8.50 vs 8.49, church_exp 22.5 vs 23.3, shared_let 19.0 vs 19.0, fact8 40.8 vs
  38.7 at a higher load).  Expected: the lazy/ code is lv-lazy-pr's.
- **old (split) vs fuelold**: the checker's split step is 0–10% slower than the fuelled block on most
  rows and markedly slower on two: D_pfilter (503 vs 386 ms, int) and mr_string_of_nat (272 vs 162 ms);
  it is 50–700x slower than the engines on the arithmetic/δ rows, as the fuelled block was.
- **Unary vs int**: the engines' totals are within noise except the two `mr_string_*` rows, whose
  **load** is 7–10x slower unary (mr_string_of_kername 7.9 vs 0.83 ms, mr_string_of_nat 5.6 vs 0.77 ms;
  re-checked by hand, `_build` vs `_build-unary`): the goal's translation of byte-string/numeral-heavy
  terms costs unary arithmetic (`Byte`/`N`/`positive` as Rocq inductives).  This is the checker's
  setting, so it is a real cost of checker.exe on such terms, not a bench artefact.
- `fuelold`'s `undecided_fuel` (fuel 50) answers `none` in 0.46 ms; that row is the only finite fuel.

## Pipeline (checker.exe --engine)

`run_pipeline.sh` / `summarize_pipeline.py`.  `results/urp-pipeline-phase1.tsv`: WP-U4 phase 1's
`checker.exe` (Rocq4All-urp-u4 b860e8dbc, same pipeline/ as lv-lazy-urp 08901f019), 3 runs interleaved,
**lazy/eager are the PLACEHOLDER old_engine** (the header's linkage lines), load 10–14:

| input | verdict | old | lazy | eager | max RSS MB old / lazy / eager |
|---|---|---|---|---|---|
| stdlib_nat `--prop` | REJECT | 0.17 | 0.17 | 0.17 | 169 / 168 / 168 |
| stdlib_nat `--sprop` | REJECT | 0.11 | 0.10 | 0.10 | 153 / 152 / 152 |
| synthetic_500 `--sprop` | ACCEPT | 0.86 | 0.87 | 0.87 | 375 / 375 / 375 |
| synthetic_2000 `--sprop` | ACCEPT | 7.10 | 6.99 | 7.07 | 845 / 844 / 844 |
| DirectImport `--sprop` | ACCEPT | 0.07 | 0.07 | 0.07 | 60 / 60 / 60 |
| QuotImport `--sprop` | DECLINED | 0.00 | 0.00 | 0.00 | 13 / 14 / 12 |
| QuotNoSound `--sprop` | ACCEPT | 0.05 | 0.06 | 0.05 | 66 / 66 / 66 |

Only the `old` column is meaningful.  Against `final-pr-pipeline.tsv` (lv-lazy-pr's old checker):
stdlib_nat `--prop` 0.17 vs 0.78 s, synthetic_500 0.86 vs 0.38 s, **synthetic_2000 7.1 vs 2.27 s**
(also 6.9 s at load 5 in a smoke run), RSS 845 vs 589 MB: the urp base's checker is ~3x slower on
the synthetic environments, independently of the conversion engine (WP-U3/U4 cannot change it).
QuotImport is DECLINED on this base (it declares `Quot.sound`; pipeline/run_tests.sh expects that);
QuotNoSound added as the accepted Lean quotient input.
