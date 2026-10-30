# RESULTS-urp-u8drv: the fuel-free engines with the direct-style driver and ops

Branch `urp-u8drv` (worktree `Rocq4All-urp-u8drv`, on lv-lazy-urp a512d5726 = u8fix merged).  Plan:
RESULTS-urp-u8perf.md §Reading / WP-urp-u8perf §Open (the driver/ops layer); gate record
`lazy/gates/WP-urp-u8drv.md`.  **Result: the driver/ops-bound rows are at the fuelled times (fact8 142 → 39.3 ms,
fuelled 43.5; map200 21.8 → 11.6 (11.4); A1 21.3 → 11.8 (11.7); shared_let 31.7 → 22.0 (22.5); mul100 14 → 9.07
(9.76)), church_exp 38.5 → 27.5 (24.8, 1.11; eager 1.02); the evaluator rows are unchanged except rev1000, whose
total under Rocq's 32 Mword minor heap went 160 → 250 ms (fuelled 248) — a minor-GC cost, not mutator time
(§rev1000).**

## What changed (vs u8perf)

1. Profile first (`perf`, call counts of `fast_image` per call kind, OCaml `Gc.Memprof` by call site; scratch
   harnesses, not committed).  fact8, per compared constructor level: 8 `Cwhnf`, 3 `Dreduce`, 2 `Dsingleton`, 2
   `Dtelescope`, one each of `Dcompare`/`Deqappr`/`Deqwhnf`/`Drigid`/`Dneutral` — every call an interpreted tree
   (`orec_inst`), ≈ 7.5 kB allocated per level more than the fuelled block (452 vs 156 MB for the run), which
   pushes the run over the 256 MB minor heap: 60–70 % of fact8's time was minor-GC promotion (`caml_oldify_*`).
   A direct `whnf` alone (hand-patched) saved 8 % of the allocation and no time: the driver itself had to go
   direct.  The same profile showed the evaluator block's per-entry closure allocation (item 4).
2. `ValueDriverDirect.dr_d`: the driver as ONE Bove–Capretta function (structural on the erased `Acc` of the
   call's domain, answer with its graph), the hot clauses written out in `drbody`'s text, the cold clauses and
   branches running `drbody`'s own tree through `PartialDirect.run_t`.  Direct ops `whnf_d`/`loop_d`, `apply_d`,
   `closure_d` (the load's δ-closure search), fragments `bare_d`/`leaf_d`/`inj_d`, and the table's view and
   declared injection in direct style (`ValueTreeEngine.pview_d`/`pdinject_d`).
3. `ValueTreeEngine.ev_fast` answers `Cdr` with `dr_d` and the ops with `ops_fast`: same `computational_pfix_fast`,
   same graph lemmas, no downstream proof touched.
4. `ValueTreeEval`: the flags/readings are parameters of the block instead of section variables, so the
   extracted block is a top-level `let rec` (before: a local `let rec` under `fun f mr`, i.e. 11 closures
   allocated on every entry — every forced suspension).

## Setup and commands

As RESULTS-urp-u8perf.md (machine `zbook`, OCaml 4.14.2 + flambda `-O3`, unary build, Rocq's GC policy, median
of 5 (3 if > 5 s), timeout 60 s).  Shared machine: 1-min load average 2.3–5.9 during the run.
`make -C lazy/bench unary`; `./run.sh results/urp-u8drv.tsv 5 60 "old vlazy veager vlazy_fuel veager_fuel"`;
`python3 compare_u8drv.py results/urp-u8drv.tsv results/urp-u8perf.tsv` (the tables below).
`vlazy_fuel`/`veager_fuel`: the fuelled blocks measured in the same run (bench-only).

## Verdicts

- No contradiction; no verdict change against u8perf on any engine side; fuel-free = fuelled verdicts except
  `undecided_fuel` (fuel exhaustion, as before).  New row since u8perf: `singleton_letframe` (u8fix), `true` on
  all sides.  `fold_Nadd`: lazy timeout (60 s), eager true; `open_add`: eager none (both as before).

## The target rows (ms, total; before = u8perf, fuelled = this run's `*_fuel`)

| row | vlazy before | vlazy after (load / run) | vlazy fuelled | after/fuelled | veager before | veager after | veager fuelled | after/fuelled |
|---|---|---|---|---|---|---|---|---|
| church_exp | 38.5 | 27.5 (4.24 / 23.1) | 24.8 | 1.11 | 32.9 | 23.4 | 22.9 | 1.02 |
| shared_let | 31.7 | 22.0 (4.96 / 16.8) | 22.5 | 0.98 | 29.4 | 20.0 | 19.6 | 1.02 |
| fact8 | 142 | 39.3 (10.6 / 29.0) | 43.5 | 0.90 | 138 | 42.4 | 42.5 | 1.00 |
| fact8_neq | 152 | 43.7 (11.0 / 31.1) | 46.6 | 0.94 | 145 | 45.4 | 47.9 | 0.95 |
| map200 | 21.8 | 11.6 (3.52 / 8.12) | 11.4 | 1.02 | 21.9 | 11.5 | 11.4 | 1.01 |
| A1_fin_proofs | 21.3 | 11.8 (3.13 / 8.71) | 11.7 | 1.02 | 20.9 | 11.7 | 11.5 | 1.01 |
| mul100 | 14 | 9.07 (2.53 / 6.54) | 9.76 | 0.93 | 14.9 | 10.0 | 9.57 | 1.05 |
| church_mul | 14.4 | 9.42 (2.58 / 6.72) | 9.65 | 0.98 | 13.8 | 8.73 | 9.58 | 0.91 |
| B1_search_proofs | 16.2 | 8.97 (2.55 / 6.44) | 8.95 | 1.00 | 16.7 | 8.74 | 8.89 | 0.98 |
| A2_fin_proj | 5.18 | 3.31 (0.853 / 2.45) | 3.26 | 1.01 | 5.19 | 3.26 | 3.31 | 0.98 |
| C2_vrev | 4.59 | 2.80 (0.804 / 2.01) | 2.72 | 1.03 | 4.65 | 2.79 | 2.80 | 0.99 |

Evaluator-bound rows: kchain20k 14.2 → 13.1 (fuelled 13.8), kchain100k 74 → 75 (78.9), fold200 523 → 488 (455),
D_pfilter 6.1 → 5.76 (5.36), B3 6.66 → 6.28 (6.19), E2 0.756 → 0.697 (0.691), C1 11.5 → 10.3 (10.6): unchanged
or better; **rev1000 160 → 250 (fuelled 248)**, see below.  Sub-millisecond rows: 0.55–1.1x of u8perf, mostly faster (the load
of the δ-closure search is direct now), within noise of the fuelled code except `beta_*` (the fuel-free
shortcut takes no β step, by design, as before) and `undecided_fuel` (the fuelled side stops at its fuel).

## rev1000

The mutator time is unchanged or better; the run's ≈ 51 Mword of allocation crosses the 32 Mword minor heap,
and what the minor collections cost depends on what is live at that moment.  Total ms, `ROCQGC=0
OCAMLRUNPARAM=s=N,o=120` (u8perf: the u8perf code, an instrumented copy counting calls; new: this branch):

| minor heap | u8perf | new |
|---|---|---|
| 4 Mword | 270 | 275 |
| 16 Mword | 189 | 250 |
| 32 Mword (Rocq's) | 164 | 271 |
| 64 Mword (no collection in the run) | 97.3 | 93.6 |

Same number of minor/major collections and the same promoted words as u8perf (79.1M vs 79.1M, `v=0x400`), more
time in `caml_oldify_one`.  Bisect (hand-patched extracted code): with `Dtelescope` interpreted (`run_t`) and
everything else direct, rev1000 is 166 ms — but map200 +17 % and church_exp +13 %, so the clause stays direct.
Not the declared-injection fragment (interpreting `pdinject_d` alone: 304 ms), not the size of `dr_d`'s
stack frame (moving the `Dtelescope` branch into its own OCaml function: 272 ms; every clause into its own
function, `dr_d` a dispatcher tail-calling them: 295 ms, and fact8 slower).  Cause not found; the fuelled
block pays the same cost here (248 ms).

## Reproduce

```
make -C lazy/bench unary
cd lazy/bench && ./run.sh results/urp-u8drv.tsv 5 60 "old vlazy veager vlazy_fuel veager_fuel"
python3 compare_u8drv.py results/urp-u8drv.tsv results/urp-u8perf.tsv
for s in 4M 16M 32M 64M; do ROCQGC=0 OCAMLRUNPARAM=s=$s,o=120 ./_build-unary/harness run rev1000 vlazy 3; done
```

## Per row (all sides; `compare_u8drv.py`)

- old: false 5, none 1, timeout 6, true 42
- vlazy: false 5, none 2, timeout 1, true 46
- veager: false 5, none 3, true 46
- vlazy_fuel: false 5, none 3, timeout 1, true 45
- veager_fuel: false 5, none 4, true 45
- fuel-free vs fuelled undecided_fuel vlazy: true / none
- fuel-free vs fuelled undecided_fuel veager: true / none

| row | verdict (old/vlazy/veager/vlazy_fuel/veager_fuel) | vlazy before | vlazy after (load / run) | vlazy fuelled | after/before | after/fuelled | veager before | veager after | veager fuelled | after/before | after/fuelled |
|---|---|---|---|---|---|---|---|---|---|---|---|
| applications_8 | t/t/t/t/t | 0.004 | 0.001 (0 / 0) | 0.006 | 0.25 | 0.17 | 0.003 | 0.005 | 0.004 | 1.67 | 1.25 |
| applications_16 | t/t/t/t/t | 0.003 | 0.002 (0 / 0) | 0.001 | 0.67 | 2.00 | 0.002 | 0.002 | 0.001 | 1.00 | 2.00 |
| applications_32 | t/t/t/t/t | 0.003 | 0.002 (0 / 0) | 0.002 | 0.67 | 1.00 | 0.003 | 0.002 | 0.003 | 0.67 | 0.67 |
| applications_64 | t/t/t/t/t | 0.005 | 0.003 (0 / 0) | 0.003 | 0.60 | 1.00 | 0.002 | 0.003 | 0.004 | 1.50 | 0.75 |
| product_refutation_16 | f/f/f/f/f | 0.086 | 0.048 (0.03 / 0.015) | 0.049 | 0.56 | 0.98 | 0.069 | 0.047 | 0.045 | 0.68 | 1.04 |
| product_refutation_32 | f/f/f/f/f | 0.104 | 0.098 (0.051 / 0.034) | 0.074 | 0.94 | 1.32 | 0.093 | 0.063 | 0.062 | 0.68 | 1.02 |
| product_refutation_64 | f/f/f/f/f | 0.153 | 0.107 (0.04 / 0.039) | 0.108 | 0.70 | 0.99 | 0.153 | 0.108 | 0.106 | 0.71 | 1.02 |
| guarded_fix_8 | t/t/t/t/t | 0.127 | 0.081 (0.051 / 0.03) | 0.071 | 0.64 | 1.14 | 0.097 | 0.079 | 0.07 | 0.81 | 1.13 |
| guarded_fix_16 | t/t/t/t/t | 0.12 | 0.084 (0.054 / 0.031) | 0.079 | 0.70 | 1.06 | 0.101 | 0.085 | 0.079 | 0.84 | 1.08 |
| guarded_fix_32 | t/t/t/t/t | 0.141 | 0.118 (0.073 / 0.044) | 0.101 | 0.84 | 1.17 | 0.147 | 0.098 | 0.099 | 0.67 | 0.99 |
| cofix_observations_8 | t/t/t/t/t | 0.085 | 0.092 (0.058 / 0.032) | 0.069 | 1.08 | 1.33 | 0.082 | 0.071 | 0.073 | 0.87 | 0.97 |
| cofix_observations_16 | t/t/t/t/t | 0.136 | 0.08 (0.046 / 0.034) | 0.104 | 0.59 | 0.77 | 0.103 | 0.08 | 0.084 | 0.78 | 0.95 |
| cofix_observations_32 | t/t/t/t/t | 0.131 | 0.115 (0.047 / 0.067) | 0.12 | 0.88 | 0.96 | 0.144 | 0.121 | 0.138 | 0.84 | 0.88 |
| beta_8 | t/t/t/t/t | 0.049 | 0.039 (0.028 / 0.009) | 0.007 | 0.80 | 5.57 | 0.051 | 0.04 | 0.003 | 0.78 | 13.33 |
| beta_16 | t/t/t/t/t | 0.057 | 0.043 (0.029 / 0.01) | 0.005 | 0.75 | 8.60 | 0.055 | 0.05 | 0.004 | 0.91 | 12.50 |
| beta_32 | t/t/t/t/t | 0.056 | 0.046 (0.032 / 0.011) | 0.011 | 0.82 | 4.18 | 0.058 | 0.047 | 0.011 | 0.81 | 4.27 |
| beta_64 | t/t/t/t/t | 0.094 | 0.052 (0.037 / 0.011) | 0.046 | 0.55 | 1.13 | 0.071 | 0.084 | 0.046 | 1.18 | 1.83 |
| singleton_letframe | t/t/t/t/t | - | 0.085 (0.054 / 0.03) | 0.074 | - | 1.15 | - | 0.087 | 0.071 | - | 1.23 |
| mul30 | t/t/t/t/t | 1.3 | 0.853 (0.277 / 0.574) | 0.919 | 0.66 | 0.93 | 1.24 | 0.83 | 0.905 | 0.67 | 0.92 |
| mul100 | t/t/t/t/t | 14 | 9.07 (2.53 / 6.54) | 9.76 | 0.65 | 0.93 | 14.9 | 10 | 9.57 | 0.67 | 1.05 |
| fold200 | ti/t/t/t/t | 523 | 488 (5.08 / 483) | 455 | 0.93 | 1.07 | 465 | 462 | 464 | 0.99 | 1.00 |
| rev1000 | ti/t/t/t/t | 160 | 250 (0.533 / 249) | 248 | 1.56 | 1.01 | 161 | 247 | 253 | 1.54 | 0.98 |
| map200 | t/t/t/t/t | 21.8 | 11.6 (3.52 / 8.12) | 11.4 | 0.53 | 1.02 | 21.9 | 11.5 | 11.4 | 0.52 | 1.01 |
| fold10_delta | t/t/t/t/t | 0.22 | 0.189 (0.098 / 0.089) | 0.182 | 0.86 | 1.04 | 0.205 | 0.176 | 0.178 | 0.86 | 0.99 |
| open_mul | t/n/n/n/n | 0.208 | 0.151 (0.123 / 0.026) | 0.181 | 0.73 | 0.83 | 0.195 | 0.145 | 0.18 | 0.74 | 0.81 |
| A1_fin_proofs | t/t/t/t/t | 21.3 | 11.8 (3.13 / 8.71) | 11.7 | 0.56 | 1.02 | 20.9 | 11.7 | 11.5 | 0.56 | 1.01 |
| A2_fin_proj | t/t/t/t/t | 5.18 | 3.31 (0.853 / 2.45) | 3.26 | 0.64 | 1.01 | 5.19 | 3.26 | 3.31 | 0.63 | 0.98 |
| A3_fin_free | t/t/t/t/t | 4.96 | 3.11 (0.779 / 2.33) | 3.02 | 0.63 | 1.03 | 4.97 | 3.05 | 2.98 | 0.61 | 1.02 |
| B1_search_proofs | t/t/t/t/t | 16.2 | 8.97 (2.55 / 6.44) | 8.95 | 0.55 | 1.00 | 16.7 | 8.74 | 8.89 | 0.52 | 0.98 |
| B3_search_free | ti/t/t/t/t | 6.66 | 6.28 (0.269 / 6.01) | 6.19 | 0.94 | 1.01 | 6.47 | 6.31 | 6.41 | 0.97 | 0.98 |
| C1_gcd_wf | t/t/t/t/t | 11.5 | 10.3 (9.13 / 1.19) | 10.6 | 0.90 | 0.97 | 11.4 | 11 | 11.4 | 0.96 | 0.97 |
| C2_vrev | t/t/t/t/t | 4.59 | 2.8 (0.804 / 2.01) | 2.72 | 0.61 | 1.03 | 4.65 | 2.79 | 2.8 | 0.60 | 0.99 |
| D_pfilter | t/t/t/t/t | 6.1 | 5.76 (0.385 / 5.37) | 5.36 | 0.94 | 1.07 | 5.15 | 5.01 | 5.18 | 0.97 | 0.97 |
| E2_tauto | t/t/t/t/t | 0.756 | 0.697 (0.276 / 0.42) | 0.691 | 0.92 | 1.01 | 0.75 | 0.697 | 0.71 | 0.93 | 0.98 |
| kchain20k | ti/t/t/t/t | 14.2 | 13.1 (4.87 / 8.19) | 13.8 | 0.92 | 0.94 | 13.9 | 12.9 | 14.8 | 0.93 | 0.87 |
| kchain100k | ti/t/t/t/t | 74 | 75 (27 / 48.1) | 78.9 | 1.01 | 0.95 | 74.4 | 75.5 | 80 | 1.02 | 0.94 |
| fold_Nadd | ti/ti/t/ti/t | timeout | timeout | timeout | - | - | 23.8 | 24.2 | 25.3 | 1.02 | 0.95 |
| church_mul | t/t/t/t/t | 14.4 | 9.42 (2.58 / 6.72) | 9.65 | 0.66 | 0.98 | 13.8 | 8.73 | 9.58 | 0.63 | 0.91 |
| church_exp | t/t/t/t/t | 38.5 | 27.5 (4.24 / 23.1) | 24.8 | 0.71 | 1.11 | 32.9 | 23.4 | 22.9 | 0.71 | 1.02 |
| dead_arg | t/t/t/t/t | 0.126 | 0.078 (0.06 / 0.016) | 0.075 | 0.62 | 1.04 | 0.116 | 0.072 | 0.106 | 0.62 | 0.68 |
| shared_let | t/t/t/t/t | 31.7 | 22 (4.96 / 16.8) | 22.5 | 0.69 | 0.98 | 29.4 | 20 | 19.6 | 0.68 | 1.02 |
| open_add | t/t/n/t/n | 7.11 | 4.9 (1.29 / 3.6) | 4.89 | 0.69 | 1.00 | 1.32 | 1.35 | 1.45 | 1.02 | 0.93 |
| mr_string_of_kername | t/t/t/t/t | 8.42 | 8.24 (8.12 / 0.111) | 8.01 | 0.98 | 1.03 | 8.32 | 8.26 | 7.96 | 0.99 | 1.04 |
| mr_string_of_nat | t/t/t/t/t | 6.29 | 6.18 (5.75 / 0.419) | 5.96 | 0.98 | 1.04 | 6.26 | 6.19 | 5.93 | 0.99 | 1.04 |
| add200 | t/t/t/t/t | 0.668 | 0.451 (0.208 / 0.241) | 0.454 | 0.68 | 0.99 | 0.649 | 0.446 | 0.439 | 0.69 | 1.02 |
| rev10 | t/t/t/t/t | 0.268 | 0.2 (0.108 / 0.091) | 0.191 | 0.75 | 1.05 | 0.228 | 0.2 | 0.174 | 0.88 | 1.15 |
| fact8 | t/t/t/t/t | 142 | 39.3 (10.6 / 29) | 43.5 | 0.28 | 0.90 | 138 | 42.4 | 42.5 | 0.31 | 1.00 |
| zmul | t/t/t/t/t | 0.176 | 0.171 (0.108 / 0.062) | 0.158 | 0.97 | 1.08 | 0.226 | 0.152 | 0.148 | 0.67 | 1.03 |
| ack23 | t/t/t/t/t | 0.09 | 0.091 (0.054 / 0.035) | 0.079 | 1.01 | 1.15 | 0.095 | 0.089 | 0.076 | 0.94 | 1.17 |
| share_beta | t/t/t/t/t | 2.31 | 1.62 (0.419 / 1.2) | 1.77 | 0.70 | 0.91 | 2.18 | 1.4 | 1.32 | 0.64 | 1.06 |
| mul30_neq | f/f/f/f/f | 1.35 | 0.865 (0.286 / 0.573) | 0.945 | 0.64 | 0.92 | 1.41 | 0.837 | 0.944 | 0.59 | 0.89 |
| fact8_neq | f/f/f/f/f | 152 | 43.7 (11 / 31.1) | 46.6 | 0.29 | 0.94 | 145 | 45.4 | 47.9 | 0.31 | 0.95 |
| undecided_var | n/n/n/n/n | 0.025 | 0.02 (0.02 / 0) | 0.022 | 0.80 | 0.91 | 0.042 | 0.022 | 0.023 | 0.52 | 0.96 |
| undecided_fuel | t/t/t/n/n | 14.3 | 9.2 (2.63 / 6.57) | 2.88 | 0.64 | 3.19 | 13.9 | 9.8 | 2.88 | 0.71 | 3.40 |
