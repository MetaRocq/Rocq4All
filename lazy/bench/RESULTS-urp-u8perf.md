# RESULTS-urp-u8perf: the fuel-free engines after the tail-call node and the direct-style evaluator

Branch `urp-u8perf` (worktree `Rocq4All-urp-u8perf`, on lv-lazy-urp 359b51f81 = D5 drop merged).  Plan:
RESULTS-urp-nofuel.md §Fix items 1–3, LAZY_URP_NOFUEL §1.4; gate record `lazy/gates/WP-urp-u8perf.md`.
**Result: the 2–16x overhead is gone on the evaluator-bound rows (fuel-free = fuelled within ±10%, rev1000
faster); the rows bound by the driver/ops layer are 1.4–1.8x the fuelled code (fact8 3.2x), down from 2–8x.**

## What changed (vs urp-nofuel)

1. `o_tail` (tail call) in `lorec`, interpreted in tail position (`Rocq_o_tail x -> r x __ __`); the
   evaluator's, VGTree's and `callR`'s identity continuations converted.
2. `computational_image` on Stdlib's `sig` (no `(y, __)` pair, no `Fix_F` closure per call).
3. `ValueTreeEval`: the evaluator block in direct style (Bove–Capretta on the erased `Acc` of the call's
   domain), one `ev_d` call per evaluator entry from the driver/ops (`computational_pfix_fast`).

## Setup and commands

As RESULTS-urp-nofuel.md (same machine `zbook`, OCaml 4.14.2 + flambda `-O3`, unary build, Rocq's GC
policy, median of 5 (3 if > 5 s), timeout 60 s).  Shared machine: 1-min load average 2.6–7.3 during the run.
`make -C lazy/bench unary`; `./run.sh results/urp-u8perf.tsv 5 60 "old vlazy veager vlazy_fuel veager_fuel"`;
`python3 compare_u8perf.py results/urp-u8perf.tsv results/urp-nofuel.tsv` (the table below).
`vlazy_fuel`/`veager_fuel`: the fuelled blocks measured in the same run (bench-only).

## Verdicts

- No contradiction; fuel-free = fuelled verdicts except `undecided_fuel` (fuel exhaustion, as before).
- `guarded_fix_8/16/32`: now `true` on all engine sides (D5 drop, lv-lazy-urp 359b51f81), as `old`.
- `fold_Nadd`: lazy timeout (60 s), eager true (as before); `open_add`: eager none (as before).

## Speedups (vlazy, ms, total; run phase in parentheses)

| row | urp-nofuel | u8perf | fuelled | nofuel/new | new/fuelled |
|---|---|---|---|---|---|
| kchain20k | 221 | 14.2 | 15.2 | 15.6 (run 22.9) | 0.94 |
| kchain100k | 1260 | 74 | 78.7 | 17.0 (run 25.7) | 0.94 |
| rev1000 | 979 | 160 | 260 | 6.1 | 0.61 |
| church_exp | 217 | 38.5 | 24.7 | 5.6 | 1.56 |
| fold200 | 2690 | 523 | 468 | 5.2 | 1.12 |
| shared_let | 145 | 31.7 | 21.7 | 4.6 | 1.46 |
| B3_search_free | 19.6 | 6.66 | 6.58 | 2.9 | 1.01 |
| D_pfilter | 17 | 6.1 | 5.63 | 2.8 | 1.08 |
| E2_tauto | 1.88 | 0.756 | 0.787 | 2.5 | 0.96 |
| fact8 | 276 | 142 | 43.9 | 1.9 | 3.23 |
| mul100 | 25 | 14 | 10.2 | 1.8 | 1.38 |
| map200 | 37.4 | 21.8 | 11.9 | 1.7 | 1.84 |
| A1_fin_proofs | 35.5 | 21.3 | 11.9 | 1.7 | 1.78 |
| church_mul | 24.1 | 14.4 | 10 | 1.7 | 1.43 |
| A2_fin_proj | 8.27 | 5.18 | 3.69 | 1.6 | 1.40 |
| C2_vrev | 6.96 | 4.59 | 2.83 | 1.5 | 1.62 |
| B1_search_proofs | 19.1 | 16.2 | 9.21 | 1.2 | 1.76 |

Eager: the same picture (kchain20k 15.6x, church_exp 6.0x, fold200 5.7x; new/fuelled 0.6–1.8, fact8 3.2).
Sub-millisecond rows: unchanged within noise (0.6–1.7x either way; guarded_fix_* now compute instead of
answering `none` early, hence slower than in urp-nofuel).  Load phase: unchanged (0.9–1.1).

## Reading

- Evaluator-bound rows (kchain, rev1000, D_pfilter, B3, E2, C1, mr_string_of_nat): at or below the fuelled
  times — the direct-style block is the fuelled machine's code without the fuel argument.  This is the
  `hyb`/`hybt` prediction of RESULTS-urp-nofuel.md (kchain100k now 74 ms: the GC cliff of the `hybt`
  variant is gone too, the run allocates less than the minor heap).
- What remains (fact8 3.2x, map200/A1/B1 1.8x, church_exp/shared_let 1.5x) is the driver/ops layer
  (`Cdr`/`Cwhnf`/`Cloop`/`Cunfold1` calls through `orec_inst`), as predicted by §Fix item 3 of
  RESULTS-urp-nofuel.md; the next step would be the same direct-style treatment for `whnf`/`loop`/`unfold1`.
- Against `old`: the fuel-free engines now win on every row above 1 ms except map200 (21.8 vs
  10.4 ms; urp-nofuel: 37.4); `old` stays faster on the sub-millisecond rows (load cost).

## Per row (all sides)

- old: false 5, none 1, timeout 6, true 41
- vlazy: false 5, none 2, timeout 1, true 45
- veager: false 5, none 3, true 45
- vlazy_fuel: false 5, none 3, timeout 1, true 44
- veager_fuel: false 5, none 4, true 44
- VERDICT CHANGE vs urp-nofuel guarded_fix_8 vlazy: none -> true
- VERDICT CHANGE vs urp-nofuel guarded_fix_8 veager: none -> true
- VERDICT CHANGE vs urp-nofuel guarded_fix_16 vlazy: none -> true
- VERDICT CHANGE vs urp-nofuel guarded_fix_16 veager: none -> true
- VERDICT CHANGE vs urp-nofuel guarded_fix_32 vlazy: none -> true
- VERDICT CHANGE vs urp-nofuel guarded_fix_32 veager: none -> true
- fuel-free vs fuelled undecided_fuel vlazy: true / none
- fuel-free vs fuelled undecided_fuel veager: true / none

| row | verdict (old/vlazy/veager/vlazy_fuel/veager_fuel) | old | vlazy | veager | vlazy (nofuel) | veager (nofuel) | vlazy_fuel | veager_fuel | lazy: nofuel/new | run: nofuel/new | lazy: new/fuel | run: new/fuel | eager: nofuel/new | eager: new/fuel |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| applications_8 | t/t/t/t/t | 0.003 | 0.004 (0 / 0) | 0.003 (0 / 0) | 0.003 (0 / 0) | 0.003 (0 / 0) | 0.003 (0 / 0) | 0.003 (0 / 0) | 0.75 | - | 1.33 | - | 1.00 | 1.00 |
| applications_16 | t/t/t/t/t | 0.005 | 0.003 (0 / 0) | 0.002 (0 / 0) | 0.005 (0 / 0) | 0.002 (0 / 0) | 0.002 (0 / 0) | 0.002 (0 / 0) | 1.67 | - | 1.50 | - | 1.00 | 1.00 |
| applications_32 | t/t/t/t/t | 0.003 | 0.003 (0 / 0) | 0.003 (0 / 0) | 0.003 (0 / 0) | 0.002 (0 / 0) | 0.002 (0 / 0) | 0.006 (0 / 0) | 1.00 | - | 1.50 | - | 0.67 | 0.50 |
| applications_64 | t/t/t/t/t | 0.002 | 0.005 (0 / 0) | 0.002 (0 / 0) | 0.003 (0 / 0) | 0.008 (0 / 0) | 0.003 (0 / 0) | 0.003 (0 / 0) | 0.60 | - | 1.67 | - | 4.00 | 0.67 |
| product_refutation_16 | f/f/f/f/f | 0.023 | 0.086 (0.045 / 0.035) | 0.069 (0.035 / 0.03) | 0.08 (0.04 / 0.035) | 0.07 (0.036 / 0.03) | 0.07 (0.041 / 0.021) | 0.066 (0.04 / 0.021) | 0.93 | 1.00 | 1.23 | 1.67 | 1.01 | 1.05 |
| product_refutation_32 | f/f/f/f/f | 0.097 | 0.104 (0.042 / 0.049) | 0.093 (0.039 / 0.045) | 0.096 (0.04 / 0.047) | 0.105 (0.045 / 0.051) | 0.094 (0.049 / 0.032) | 0.082 (0.044 / 0.029) | 0.92 | 0.96 | 1.11 | 1.53 | 1.13 | 1.13 |
| product_refutation_64 | f/f/f/f/f | 0.614 | 0.153 (0.047 / 0.079) | 0.153 (0.046 / 0.078) | 0.169 (0.052 / 0.091) | 0.17 (0.051 / 0.093) | 0.115 (0.044 / 0.044) | 0.121 (0.044 / 0.048) | 1.10 | 1.15 | 1.33 | 1.80 | 1.11 | 1.26 |
| guarded_fix_8 | t/t/t/t/t | 0.019 | 0.127 (0.071 / 0.052) | 0.097 (0.057 / 0.043) | 0.079 (0.058 / 0.02) (none) | 0.094 (0.064 / 0.027) (none) | 0.11 (0.067 / 0.04) | 0.088 (0.056 / 0.029) | 0.62 | 0.38 | 1.15 | 1.30 | 0.97 | 1.10 |
| guarded_fix_16 | t/t/t/t/t | 0.019 | 0.12 (0.072 / 0.046) | 0.101 (0.06 / 0.04) | 0.08 (0.06 / 0.02) (none) | 0.075 (0.055 / 0.02) (none) | 0.091 (0.061 / 0.029) | 0.081 (0.053 / 0.027) | 0.67 | 0.43 | 1.32 | 1.59 | 0.74 | 1.25 |
| guarded_fix_32 | t/t/t/t/t | 0.02 | 0.141 (0.081 / 0.056) | 0.147 (0.086 / 0.057) | 0.128 (0.087 / 0.038) (none) | 0.098 (0.071 / 0.027) (none) | 0.129 (0.083 / 0.045) | 0.113 (0.07 / 0.039) | 0.91 | 0.68 | 1.09 | 1.24 | 0.67 | 1.30 |
| cofix_observations_8 | t/t/t/t/t | 0.024 | 0.085 (0.055 / 0.03) | 0.082 (0.052 / 0.029) | 0.091 (0.053 / 0.037) | 0.091 (0.054 / 0.037) | 0.077 (0.052 / 0.024) | 0.073 (0.048 / 0.025) | 1.07 | 1.23 | 1.10 | 1.25 | 1.11 | 1.12 |
| cofix_observations_16 | t/t/t/t/t | 0.016 | 0.136 (0.076 / 0.056) | 0.103 (0.059 / 0.043) | 0.113 (0.051 / 0.062) | 0.142 (0.067 / 0.072) | 0.094 (0.052 / 0.04) | 0.084 (0.048 / 0.035) | 0.83 | 1.11 | 1.45 | 1.40 | 1.38 | 1.23 |
| cofix_observations_32 | t/t/t/t/t | 0.014 | 0.131 (0.055 / 0.076) | 0.144 (0.061 / 0.082) | 0.171 (0.055 / 0.115) | 0.189 (0.061 / 0.13) | 0.153 (0.07 / 0.08) | 0.126 (0.056 / 0.07) | 1.31 | 1.51 | 0.86 | 0.95 | 1.31 | 1.14 |
| beta_8 | t/t/t/t/t | 0.018 | 0.049 (0.034 / 0.014) | 0.051 (0.034 / 0.015) | 0.082 (0.049 / 0.028) | 0.05 (0.033 / 0.016) | 0.007 (0 / 0) | 0.008 (0 / 0) | 1.67 | 2.00 | 7.00 | - | 0.98 | 6.37 |
| beta_16 | t/t/t/t/t | 0.009 | 0.057 (0.037 / 0.018) | 0.055 (0.035 / 0.017) | 0.096 (0.056 / 0.035) | 0.058 (0.035 / 0.02) | 0.007 (0 / 0) | 0.006 (0 / 0) | 1.68 | 1.94 | 8.14 | - | 1.05 | 9.17 |
| beta_32 | t/t/t/t/t | 0.021 | 0.056 (0.038 / 0.015) | 0.058 (0.038 / 0.017) | 0.056 (0.034 / 0.019) | 0.065 (0.04 / 0.022) | 0.012 (0 / 0) | 0.016 (0 / 0) | 1.00 | 1.27 | 4.67 | - | 1.12 | 3.62 |
| beta_64 | t/t/t/t/t | 0.053 | 0.094 (0.059 / 0.025) | 0.071 (0.045 / 0.02) | 0.073 (0.041 / 0.029) | 0.081 (0.045 / 0.031) | 0.05 (0 / 0) | 0.046 (0 / 0) | 0.78 | 1.16 | 1.88 | - | 1.14 | 1.54 |
| mul30 | t/t/t/t/t | 4.45 | 1.3 (0.287 / 1) | 1.24 (0.289 / 0.944) | 2.04 (0.32 / 1.72) | 2.12 (0.306 / 1.82) | 0.979 (0.286 / 0.691) | 0.939 (0.3 / 0.638) | 1.57 | 1.72 | 1.33 | 1.45 | 1.72 | 1.32 |
| mul100 | t/t/t/t/t | 207 | 14 (2.55 / 11.5) | 14.9 (2.57 / 12.3) | 25 (2.89 / 22.1) | 23 (3.04 / 20) | 10.2 (2.93 / 7.21) | 10 (2.66 / 7.37) | 1.78 | 1.91 | 1.38 | 1.60 | 1.54 | 1.49 |
| fold200 | ti/t/t/t/t | timeout | 523 (4.92 / 518) | 465 (4.96 / 459) | 2.69e+03 (5.99 / 2.68e+03) | 2.63e+03 (6.46 / 2.62e+03) | 468 (5.41 / 463) | 480 (5.37 / 473) | 5.15 | 5.18 | 1.12 | 1.12 | 5.66 | 0.97 |
| rev1000 | ti/t/t/t/t | timeout | 160 (0.533 / 159) | 161 (0.55 / 160) | 979 (0.608 / 979) | 973 (0.594 / 973) | 260 (0.582 / 259) | 259 (0.585 / 259) | 6.13 | 6.15 | 0.61 | 0.61 | 6.05 | 0.62 |
| map200 | t/t/t/t/t | 10.4 | 21.8 (3.56 / 18.2) | 21.9 (3.59 / 18.3) | 37.4 (4.32 / 33.1) | 24.5 (4.41 / 20) | 11.9 (3.61 / 8.26) | 12 (3.6 / 8.35) | 1.72 | 1.82 | 1.84 | 2.20 | 1.12 | 1.82 |
| fold10_delta | t/t/t/t/t | 0.519 | 0.22 (0.103 / 0.115) | 0.205 (0.105 / 0.098) | 0.337 (0.117 / 0.219) | 0.318 (0.112 / 0.203) | 0.299 (0.147 / 0.129) | 0.201 (0.112 / 0.086) | 1.53 | 1.90 | 0.74 | 0.89 | 1.55 | 1.02 |
| open_mul | t/n/n/n/n | 0.146 | 0.208 (0.155 / 0.049) (none) | 0.195 (0.152 / 0.038) (none) | 0.201 (0.158 / 0.041) (none) | 0.188 (0.156 / 0.029) (none) | 0.172 (0.141 / 0.027) (none) | 0.158 (0.135 / 0.02) (none) | 0.97 | 0.84 | 1.21 | 1.81 | 0.96 | 1.23 |
| A1_fin_proofs | t/t/t/t/t | 123 | 21.3 (3.22 / 18) | 20.9 (3.32 / 17.6) | 35.5 (3.48 / 31.9) | 47.5 (3.56 / 43.9) | 11.9 (3.17 / 8.79) | 12.3 (3.46 / 8.99) | 1.67 | 1.77 | 1.78 | 2.05 | 2.27 | 1.70 |
| A2_fin_proj | t/t/t/t/t | 796 | 5.18 (0.892 / 4.29) | 5.19 (0.941 / 4.25) | 8.27 (0.992 / 7.21) | 8.17 (0.987 / 7.19) | 3.69 (1.17 / 2.52) | 3.35 (0.88 / 2.46) | 1.60 | 1.68 | 1.40 | 1.70 | 1.57 | 1.55 |
| A3_fin_free | t/t/t/t/t | 711 | 4.96 (0.783 / 4.17) | 4.97 (0.795 / 4.17) | 7.66 (0.885 / 6.77) | 7.5 (0.859 / 6.66) | 3.11 (0.779 / 2.33) | 3.14 (0.803 / 2.34) | 1.54 | 1.63 | 1.60 | 1.79 | 1.51 | 1.58 |
| B1_search_proofs | t/t/t/t/t | 21.6 | 16.2 (2.6 / 13.5) | 16.7 (2.56 / 13.7) | 19.1 (2.95 / 16.3) | 19.4 (3.17 / 16.2) | 9.21 (2.6 / 6.57) | 9.33 (2.76 / 6.51) | 1.18 | 1.21 | 1.76 | 2.05 | 1.16 | 1.79 |
| B3_search_free | ti/t/t/t/t | timeout | 6.66 (0.288 / 6.37) | 6.47 (0.292 / 6.19) | 19.6 (0.321 / 19.3) | 19.8 (0.32 / 19.5) | 6.58 (0.294 / 6.28) | 6.36 (0.282 / 6.08) | 2.95 | 3.03 | 1.01 | 1.02 | 3.06 | 1.02 |
| C1_gcd_wf | t/t/t/t/t | 303 | 11.5 (10.3 / 1.24) | 11.4 (10.2 / 1.23) | 15.3 (11.1 / 4.14) | 15.3 (11.1 / 4.24) | 11.3 (10 / 1.24) | 11.8 (10.6 / 1.24) | 1.33 | 3.34 | 1.02 | 1.00 | 1.34 | 0.97 |
| C2_vrev | t/t/t/t/t | 47 | 4.59 (0.818 / 3.79) | 4.65 (0.855 / 3.79) | 6.96 (0.874 / 6.06) | 7 (0.899 / 6.1) | 2.83 (0.832 / 2.01) | 2.79 (0.789 / 2.01) | 1.52 | 1.60 | 1.62 | 1.88 | 1.51 | 1.67 |
| D_pfilter | t/t/t/t/t | 535 | 6.1 (0.422 / 5.68) | 5.15 (0.458 / 4.69) | 17 (0.473 / 16.6) | 16.6 (0.466 / 16.1) | 5.63 (0.458 / 5.19) | 4.97 (0.434 / 4.55) | 2.79 | 2.92 | 1.08 | 1.09 | 3.22 | 1.04 |
| E2_tauto | t/t/t/t/t | 212 | 0.756 (0.319 / 0.435) | 0.75 (0.304 / 0.435) | 1.88 (0.353 / 1.52) | 1.74 (0.296 / 1.44) | 0.787 (0.316 / 0.457) | 0.712 (0.293 / 0.418) | 2.48 | 3.51 | 0.96 | 0.95 | 2.32 | 1.05 |
| kchain20k | ti/t/t/t/t | timeout | 14.2 (4.78 / 9.4) | 13.9 (4.67 / 9.23) | 221 (5.7 / 215) | 216 (5.57 / 210) | 15.2 (4.89 / 10.1) | 14.4 (5.01 / 9.34) | 15.58 | 22.90 | 0.94 | 0.93 | 15.55 | 0.97 |
| kchain100k | ti/t/t/t/t | timeout | 74 (26.1 / 47.8) | 74.4 (26.5 / 47.4) | 1.26e+03 (28.9 / 1.23e+03) | 1.28e+03 (30 / 1.25e+03) | 78.7 (28.5 / 49.5) | 76.5 (27.6 / 48.9) | 17.02 | 25.72 | 0.94 | 0.97 | 17.21 | 0.97 |
| fold_Nadd | ti/ti/t/ti/t | timeout | timeout | 23.8 (4.6 / 19.2) | timeout | 240 (5.43 / 234) | timeout | 25.4 (4.96 / 20) | - | - | - | - | 10.08 | 0.94 |
| church_mul | t/t/t/t/t | 307 | 14.4 (2.59 / 11.5) | 13.8 (2.73 / 10.9) | 24.1 (3.1 / 21.1) | 24.3 (3.11 / 20.8) | 10 (2.62 / 7.38) | 10.5 (2.85 / 7.52) | 1.68 | 1.84 | 1.43 | 1.55 | 1.76 | 1.32 |
| church_exp | t/t/t/t/t | 2.88e+03 | 38.5 (4 / 34.5) | 32.9 (4.23 / 28.5) | 217 (5.04 / 212) | 198 (4.83 / 194) | 24.7 (4.4 / 20.3) | 22.3 (4.36 / 18) | 5.63 | 6.14 | 1.56 | 1.70 | 6.03 | 1.47 |
| dead_arg | t/t/t/t/t | 0.016 | 0.126 (0.091 / 0.032) | 0.116 (0.089 / 0.024) | 0.091 (0.072 / 0.019) | 0.092 (0.073 / 0.018) | 0.112 (0.086 / 0.023) | 0.072 (0.061 / 0.011) | 0.72 | 0.59 | 1.12 | 1.39 | 0.79 | 1.61 |
| shared_let | t/t/t/t/t | 884 | 31.7 (4.94 / 26.9) | 29.4 (5.11 / 24.3) | 145 (5.92 / 139) | 127 (5.67 / 122) | 21.7 (5.28 / 16.4) | 19.7 (5.45 / 14.3) | 4.56 | 5.16 | 1.46 | 1.64 | 4.32 | 1.49 |
| open_add | t/t/n/t/n | 441 | 7.11 (1.32 / 5.86) | 1.32 (1.3 / 0.02) (none) | 12.1 (1.49 / 10.6) | 1.55 (1.53 / 0.021) (none) | 5.14 (1.41 / 3.65) | 1.39 (1.38 / 0.014) (none) | 1.71 | 1.81 | 1.38 | 1.60 | 1.18 | 0.95 |
| mr_string_of_kername | t/t/t/t/t | 0.29 | 8.42 (8.25 / 0.16) | 8.32 (8.19 / 0.131) | 8.53 (8.3 / 0.211) | 8.3 (8.13 / 0.167) | 8.04 (7.95 / 0.098) | 8.02 (7.93 / 0.083) | 1.01 | 1.32 | 1.05 | 1.63 | 1.00 | 1.04 |
| mr_string_of_nat | t/t/t/t/t | 283 | 6.29 (5.85 / 0.446) | 6.26 (5.82 / 0.433) | 8.29 (5.79 / 2.5) | 8.32 (5.8 / 2.48) | 6.06 (5.6 / 0.444) | 6.05 (5.62 / 0.42) | 1.32 | 5.61 | 1.04 | 1.00 | 1.33 | 1.03 |
| add200 | t/t/t/t/t | 4.26 | 0.668 (0.205 / 0.454) | 0.649 (0.21 / 0.44) | 1.05 (0.236 / 0.81) | 0.998 (0.232 / 0.766) | 0.475 (0.219 / 0.254) | 0.469 (0.219 / 0.248) | 1.57 | 1.78 | 1.41 | 1.79 | 1.54 | 1.38 |
| rev10 | t/t/t/t/t | 0.294 | 0.268 (0.119 / 0.147) | 0.228 (0.109 / 0.121) | 0.358 (0.148 / 0.205) | 0.293 (0.12 / 0.172) | 0.176 (0.105 / 0.069) | 0.175 (0.104 / 0.068) | 1.34 | 1.39 | 1.52 | 2.13 | 1.29 | 1.30 |
| fact8 | t/t/t/t/t | 4.62e+03 | 142 (10.3 / 131) | 138 (9.66 / 128) | 276 (11.5 / 264) | 288 (11.5 / 277) | 43.9 (10.4 / 33.6) | 43.6 (10.4 / 33.3) | 1.95 | 2.01 | 3.23 | 3.91 | 2.09 | 3.16 |
| zmul | t/t/t/t/t | 1.4 | 0.176 (0.105 / 0.069) | 0.226 (0.137 / 0.086) | 0.251 (0.126 / 0.128) | 0.246 (0.12 / 0.125) | 0.19 (0.118 / 0.063) | 0.161 (0.105 / 0.051) | 1.43 | 1.86 | 0.93 | 1.10 | 1.09 | 1.40 |
| ack23 | t/t/t/t/t | 0.135 | 0.09 (0.052 / 0.037) | 0.095 (0.058 / 0.036) | 0.12 (0.061 / 0.058) | 0.12 (0.063 / 0.057) | 0.083 (0.053 / 0.029) | 0.077 (0.051 / 0.025) | 1.33 | 1.57 | 1.08 | 1.28 | 1.26 | 1.23 |
| share_beta | t/t/t/t/t | 97.9 | 2.31 (0.407 / 1.9) | 2.18 (0.414 / 1.76) | 3.9 (0.461 / 3.44) | 3.75 (0.467 / 3.28) | 1.69 (0.424 / 1.27) | 1.43 (0.414 / 1.01) | 1.69 | 1.81 | 1.36 | 1.50 | 1.72 | 1.52 |
| mul30_neq | f/f/f/f/f | 4.41 | 1.35 (0.288 / 1.05) | 1.41 (0.281 / 1.13) | 2.14 (0.315 / 1.83) | 2.08 (0.311 / 1.77) | 0.916 (0.283 / 0.635) | 0.95 (0.312 / 0.634) | 1.59 | 1.73 | 1.47 | 1.66 | 1.48 | 1.48 |
| fact8_neq | f/f/f/f/f | 4.71e+03 | 152 (10.7 / 141) | 145 (10.4 / 135) | 288 (11.4 / 276) | 295 (11.4 / 283) | 49.6 (10.6 / 38.5) | 49.7 (10.6 / 39) | 1.89 | 1.96 | 3.07 | 3.66 | 2.03 | 2.92 |
| undecided_var | n/n/n/n/n | 0.009 (none) | 0.025 (0.023 / 0) (none) | 0.042 (0.039 / 0) (none) | 0.025 (0.024 / 0) (none) | 0.027 (0.025 / 0) (none) | 0.022 (0.021 / 0) (none) | 0.024 (0.023 / 0) (none) | 1.00 | - | 1.14 | - | 0.64 | 1.75 |
| undecided_fuel | t/t/t/n/n | 207 | 14.3 (2.56 / 11.8) | 13.9 (2.45 / 11.4) | 22.7 (2.95 / 19.7) | 23.4 (2.84 / 20.7) | 2.57 (2.54 / 0.034) (none) | 2.67 (2.64 / 0.027) (none) | 1.58 | 1.67 | 5.56 | 346.65 | 1.69 | 5.19 |
