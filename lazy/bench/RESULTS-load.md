# RESULTS-load: where the engine's load phase goes, and design E (kernel-style environment)

Branch `urp-loadperf` (worktree `Rocq4All-urp-loadperf`, = lv-lazy-pr8 b08ed3b82).  Measurement and profiling
only: no proof and no extracted file changed.  Machine `zbook`, 2026-10-26 22:30–23:00, 1-min load average
0.6–3.9 of 32 cores; switch `plazy-dev` (Rocq 9.4+alpha, OCaml 4.14.2 + flambda).  Redirected mid-study by the
coordinator (IDEAL-DESIGN item **E**, branch `urp-ideal-plan`): the per-call DFS/translation is **not** to be
micro-optimised; this file gives the measured baseline and sizes design E against it (§6–§8).

## Summary, in plain words

1. **The load is per conversion call, from scratch.**  Every call that passes the engine's syntactic shortcut
   (`Cload`, `VGTree.load_body`) walks the goal and, depth-first, every constant and inductive reachable from it
   **through bodies and through types** (`LazyFront.closure_step`, `atom_type_leaves`), numbers them, builds the
   tables, translates *every* reached body (`trans_at`), re-checks the translated code (`lazy_checks`: scoping,
   fixpoints, post-order), links one slot per atom (twice in lazy mode) and builds the declaration cache.
   Nothing is kept between calls.
2. **Three regimes** (Table 1):
   - *goal-heavy rows* (unary literals, long lists in the goal: fact8, map200, fold200, kchain, mul100, church_*,
     shared_let, A1, B1): few atoms (4–18) but 10k–100k DFS steps, one per constructor *occurrence* of the goal
     (each occurrence re-tests "seen?" by kername string comparison; `Bytestring.eq` is 28 % of fact8's load).
     Split (of the plain load): translating the goal 30–40 %, checks 7–10 %, the DFS the rest (~55 %).
   - *environment-heavy rows* (C1_gcd_wf: 280 atoms reached, **25 used** by the run): DFS ~50 % (of which 816
     linear environment lookups, ~9 %), translating all 280 bodies ~20 %, checks ~18 % (instrumented shares).  The run uses 9 % of what the load
     translated.
   - *big inductives under unary numerals* (mr_string_of_kername, mr_string_of_nat: `Byte`, 256 constructors):
     the constructor set is a list per inductive compared with unary `Nat.eqb` — quadratic; `PeanoNat.eqb` is 78 %
     of the load.  The int-numeral build loads these 6–8x faster (0.93 vs 7.5 ms); on all other rows int saves
     0–15 %.
3. **It scales linearly with the environment** (Table 3): 6 µs per extra declaration for C1 (each of its 816
   lookups scans the list), 0.1 µs for the tiniest rows (`length` and similar passes).  With 16 000 declarations
   in front, C1's load is 107 ms (kernel: 1.76 ms for the whole conversion), beta_8's 1.7 ms (kernel < 1 µs).  The
   run phase grows too (mr_string_of_kername 0.1 → 5.5 ms: lookups in the declaration cache).
4. **In the real checker the engine is a small part today** (Table 4): of 16–177 712 engine entries per input,
   at most 27 reach the load (the rest answer by the syntactic or head-shape shortcut); load + run is ≤ 12 % of
   the process time (Lean fixtures 9–11 %, small test environments 1–11 %, stdlib_nat 1 %, synthetic 0 %);
   load is 2–4x run.  The inputs have small checked
   environments (mean 1–27 declarations per call); the scaling of point 3 is what a real development would hit.
5. **Design E removes almost all of it** (Table 2): with atoms indexed by position and each slot translating its
   declaration on first force, the load becomes "translate the goal" and each unfolded constant costs one
   translation.  C1: load 9.2 → ≤ 0.26 ms, total 10.3 → 1.6 ms (kernel 1.76).  Goal-heavy rows keep the goal's
   translation (35–60 % of today's load; fact8 9.3 → 3.5–5.4 ms); removing that too needs lazy injection of the
   goal (E4, not proposed now).  Three findings refine E: universe instances (atoms are `(constant, instance)`
   pairs), the per-call cost of any table over all of Σ (0.8 ms per 16k declarations just to allocate lazy
   slots), and the name→position index — together they make the cross-call memo (E3) necessary for large
   environments, not optional.
6. **Plan**: E in four packets, ~2.5 weeks (§8); the touched proofs are the `LazyFront*` family (~5.8k lines,
   the closure half deleted), the load rows (`VGTree` load, `VGInstance`/`ValueInstance` vload,
   `ValueLoadDomain`, `ValueTableSN`, `ValueDeclCache`, the `*LoadTotal` files) and il2's global-thunk header.

## 1. Method

- **Harness rows** (`lazy/bench`, `make unary` and `./build_harness.sh`, rebuilt here from the copied
  artefacts): `_build-unary/harness run ROW vlazy 7` (unary numerals = checker.exe's; median of 7 after
  `Gc.full_major`; columns load = `vt_load`, run = `vt_run`) and the same on `_build/harness` (int numerals).
- **Stage timers**: `loadperf/build_instr_harness.sh` builds an instrumented copy of the harness into the
  top-level `_build/lp/harness-{u,i}` (git-ignored): the extracted sources plus `lp_h.ml`, with text
  substitutions that wrap the stages in timers (semantics unchanged): `closure_step` (in `ValueDriverDirect`'s
  direct loop), its parts `atom_body`/`atom_leaves`/`atom_kids`/`st_fold`/`aset_mem`/`aset_add`, the environment
  lookups (`lz_lookup`/`lz_inductive` = `tred_lookup`), `mk_lazy_prog_of` and its parts (tables, readings,
  translation of the bodies, of the goal, mreadings, checks, lindex).  `harness profload ROW vlazy N` prints
  ms per load per stage (N chosen for ~0.3 s).  The timers cost ~50 ns per call: on rows with 10k+ DFS steps the
  instrumented total is 10–30 % above the plain load; Table 1's plain columns are uninstrumented, the stage
  columns are instrumented (read them as shares).  `perf record` (flat, no instrumentation) confirms the hot
  spots (§2).
- **E sizing** (`harness eslot ROW vlazy 5`): per-slot translation time in closure order, and the set of slots
  whose δ thunk the run forces (a mark in `link_slot_t`'s suspension), so "translation of the forced slots" is
  measured, not estimated.  `loadperf/eslot_all.sh` → `results/load-eslot.tsv`.
- **Environment scaling** (`harness padload ROW vlazy K head|tail 7`): the row's environment with K copies of its
  first declaration under fresh names before (head: the most recent declarations, as when checking late in a
  large development) or after it (tail).  `loadperf/pad_scale.sh` → `results/load-pad.tsv`.
- **Real checker**: `loadperf/build_instr_checker.sh` builds an instrumented `checker.exe` into
  `_build/lp/pipe` (the pipeline's extracted sources plus `lp_instr.ml`; the engine entry points'
  `computational_pfix_fast` wrapped to time the `Cload` run (load) and the `Cdr` run (run) of every call; entry
  counters on `value_compare_pw`/`value_types_pw`/`value_head_pw`).  `loadperf/pipe_split.sh` runs it on the
  pipeline inputs, the Lean fixtures and every `tests/*.ndjson` (`--engine=lazy`, the manifest's flag), one line
  per call in `_build/lp/pipe-split/*.calls.tsv` (git-ignored scratch; `pipe_split.sh OUTDIR`) and the totals in
  `results/load-pipeline.txt`.  The
  crafted Lean fixtures were run too (`natVal_100000`/`_huge` excluded: 33 GB, minutes — the direct kernel
  checker's known quadratic case, unrelated to the engine); their loads are as small (≤ 8 per file, ≤ 0.42 ms).
- **Kernel column**: RESULTS-kernel.md's `kernel lazy` (`results/kernel.tsv` on lv-lazy-urp), same machine,
  earlier session.

## 2. Where the load goes (per row)

**Table 1** (ms per load; unary build = checker.exe's numerals; `env` = declarations in the row's environment, `ng` = atoms the DFS reaches, `forced` = slots the run unfolds).  Plain harness: `load`/`run` (median of 7).  Instrumented harness (timers on, ~10-30% overhead on rows with many closure steps): closure DFS (steps), of which lookups; mk_prog = translation of all closure bodies + goal + tables + checks.  `int load` = the int-numeral build's plain load.

| row | env | load | run | int load | closure (steps) | lookups (n) | trans bodies | trans goal | checks | tables+lindex | ng | forced | trans forced |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| applications_8 | 3 | <0.001 | <0.001 | <0.001 | - | - | - | - | - | - | - | - | - |
| applications_16 | 3 | <0.001 | <0.001 | <0.001 | - | - | - | - | - | - | - | - | - |
| applications_32 | 3 | <0.001 | <0.001 | <0.001 | - | - | - | - | - | - | - | - | - |
| applications_64 | 3 | <0.001 | <0.001 | <0.001 | - | - | - | - | - | - | - | - | - |
| product_refutation_16 | 3 | 0.034 | 0.017 | 0.027 | 0.0073 (41) | <0.001 (5) | <0.001 | 0.001 | <0.001 | <0.001 | 2 | 0 | <0.001 |
| product_refutation_32 | 3 | 0.033 | 0.019 | 0.03 | 0.0128 (73) | <0.001 (5) | <0.001 | 0.0019 | 0.0014 | <0.001 | 2 | 0 | <0.001 |
| product_refutation_64 | 3 | 0.046 | 0.038 | 0.03 | 0.022 (137) | <0.001 (5) | <0.001 | 0.0036 | 0.0028 | <0.001 | 2 | 0 | <0.001 |
| guarded_fix_8 | 5 | 0.049 | 0.024 | 0.027 | 0.0115 (49) | 0.001 (11) | <0.001 | 0.0018 | 0.0012 | 0.0023 | 5 | 0 | <0.001 |
| guarded_fix_16 | 5 | 0.066 | 0.039 | 0.034 | 0.0156 (81) | 0.001 (11) | <0.001 | 0.0031 | 0.0018 | 0.0027 | 5 | 0 | <0.001 |
| guarded_fix_32 | 5 | 0.061 | 0.029 | 0.054 | 0.0256 (145) | 0.001 (11) | <0.001 | 0.0054 | 0.0038 | 0.0023 | 5 | 0 | <0.001 |
| cofix_observations_8 | 4 | 0.047 | 0.022 | 0.039 | 0.0085 (30) | <0.001 (9) | <0.001 | <0.001 | <0.001 | 0.002 | 5 | 0 | <0.001 |
| cofix_observations_16 | 4 | 0.06 | 0.045 | 0.035 | 0.0099 (38) | <0.001 (9) | <0.001 | <0.001 | <0.001 | 0.0021 | 5 | 0 | <0.001 |
| cofix_observations_32 | 4 | 0.051 | 0.064 | 0.062 | 0.0125 (54) | <0.001 (9) | <0.001 | 0.001 | <0.001 | 0.002 | 5 | 0 | <0.001 |
| beta_8 | 3 | 0.029 | 0.01 | 0.026 | 0.0034 (16) | <0.001 (5) | <0.001 | <0.001 | <0.001 | <0.001 | 2 | 0 | <0.001 |
| beta_16 | 3 | 0.042 | 0.014 | 0.022 | 0.0046 (24) | <0.001 (5) | <0.001 | <0.001 | <0.001 | <0.001 | 2 | 0 | <0.001 |
| beta_32 | 3 | 0.033 | 0.01 | 0.029 | 0.007 (40) | <0.001 (5) | <0.001 | 0.0016 | 0.0012 | <0.001 | 2 | 0 | <0.001 |
| beta_64 | 3 | 0.036 | 0.011 | 0.021 | 0.0121 (72) | <0.001 (5) | <0.001 | 0.0034 | 0.0024 | <0.001 | 2 | 0 | <0.001 |
| singleton_letframe | 6 | 0.052 | 0.024 | 0.027 | 0.009 (27) | 0.0014 (17) | <0.001 | <0.001 | <0.001 | 0.0031 | 6 | 0 | <0.001 |
| mul30 | 3 | 0.259 | 0.615 | 0.253 | 0.178 (995) | <0.001 (13) | 0.0015 | 0.0728 | 0.0149 | 0.0011 | 4 | 2 | <0.001 |
| mul100 | 3 | 2.52 | 6.52 | 2.37 | 1.81 (10235) | <0.001 (13) | 0.0025 | 0.815 | 0.154 | 0.0017 | 4 | 2 | <0.001 |
| fold200 | 5 | 5 | 448 | 4.54 | 3.55 (20166) | 0.0015 (22) | 0.0066 | 1.62 | 0.321 | 0.0071 | 10 | 3 | <0.001 |
| rev1000 | 6 | 0.5 | 304 | 0.475 | 0.378 (2085) | 0.0024 (26) | 0.0049 | 0.105 | 0.0319 | 0.0038 | 12 | 4 | <0.001 |
| map200 | 5 | 3.46 | 6.59 | 2.93 | 3.23 (20974) | 0.0017 (22) | 0.005 | 1.09 | 0.348 | 0.0046 | 10 | 3 | <0.001 |
| fold10_delta | 4 | 0.096 | 0.08 | 0.083 | 0.0377 (186) | 0.001 (18) | 0.0017 | 0.0083 | 0.0034 | 0.0023 | 9 | 2 | <0.001 |
| open_mul | 3 | 0.123 | 0.025 | 0.109 | 0.0759 (462) | 0.0047 (93) | 0.0013 | 0.0311 | 0.0138 | 0.0011 | 4 | 2 | <0.001 |
| A1_fin_proofs | 11 | 3.22 | 7.29 | 2.68 | 2.85 (18402) | 0.0053 (48) | 0.0156 | 0.895 | 0.36 | 0.0104 | 18 | 6 | <0.001 |
| A2_fin_proj | 12 | 0.811 | 2.08 | 0.724 | 0.723 (4426) | 0.0057 (52) | 0.0141 | 0.225 | 0.0818 | 0.0094 | 20 | 4 | <0.001 |
| A3_fin_free | 6 | 0.706 | 1.96 | 0.624 | 0.65 (4185) | 0.0019 (27) | 0.005 | 0.2 | 0.0717 | 0.004 | 11 | 3 | <0.001 |
| B1_search_proofs | 10 | 2.52 | 5.34 | 2.2 | 2.21 (14181) | 0.0049 (50) | 0.0118 | 0.696 | 0.276 | 0.0096 | 17 | 5 | <0.001 |
| B3_search_free | 8 | 0.27 | 5.45 | 0.23 | 0.197 (1112) | 0.0033 (39) | 0.0054 | 0.0503 | 0.0203 | 0.0043 | 13 | 5 | <0.001 |
| C1_gcd_wf | 230 | 9.21 | 1.13 | 8.48 | 5.71 (15612) | 1.02 (816) | 2.17 | 0.02 | 1.94 | 0.4 | 280 | 25 | 0.218 |
| C2_vrev | 10 | 0.73 | 1.65 | 0.644 | 0.651 (4081) | 0.0041 (40) | 0.0114 | 0.202 | 0.0765 | 0.0063 | 20 | 6 | <0.001 |
| D_pfilter | 25 | 0.39 | 5.24 | 0.346 | 0.231 (908) | 0.0187 (104) | 0.0323 | 0.0317 | 0.037 | 0.0174 | 40 | 12 | 0.0091 |
| E2_tauto | 24 | 0.268 | 0.392 | 0.212 | 0.13 (396) | 0.0204 (110) | 0.0262 | 0.0031 | 0.0182 | 0.0153 | 37 | 19 | 0.0138 |
| kchain20k | 4 | 4.51 | 7.46 | 4.25 | 3.51 (20055) | 0.0014 (18) | 0.0036 | 1.12 | 0.314 | 0.0041 | 9 | 2 | 0.001 |
| kchain100k | 4 | 25.6 | 47 | 24.1 | 17.8 (100055) | 0.0078 (18) | 0.0215 | 9.02 | 1.93 | 0.0225 | 9 | 2 | <0.001 |
| fold_Nadd |  | - | - | - | 3.76 (20153) | 0.0051 (57) | 0.014 | 1.35 | 0.318 | 0.0095 | - | - | - |
| church_mul | 7 | 2.57 | 6.32 | 2.24 | 1.79 (10263) | 0.0016 (19) | 0.0027 | 0.77 | 0.158 | 0.0033 | 12 | 5 | 0.001 |
| church_exp | 7 | 4.29 | 20.5 | 3.9 | 3 (16463) | 0.0018 (19) | 0.0036 | 1.31 | 0.252 | 0.0039 | 12 | 5 | 0.001 |
| dead_arg | 5 | 0.059 | 0.013 | 0.053 | 0.0162 (63) | 0.0012 (19) | 0.0023 | <0.001 | 0.0014 | 0.0017 | 6 | 1 | 0.001 |
| shared_let | 3 | 5.01 | 14.9 | 4.71 | 3.57 (20237) | <0.001 (13) | 0.0025 | 1.61 | 0.343 | 0.0026 | 4 | 2 | <0.001 |
| open_add | 5 | 1.24 | 3.18 | 1.14 | 0.903 (5098) | 0.0013 (17) | 0.0025 | 0.396 | 0.0768 | 0.002 | 5 | 3 | 0.001 |
| mr_string_of_kername | 27 | 7.5 | 0.112 | 0.927 | 5.1 (417) | 0.0701 (362) | 0.894 | 0.694 | 0.0166 | 0.413 | 37 | 10 | 0.0222 |
| mr_string_of_nat | 11 | 5.29 | 0.402 | 0.882 | 4.43 (1364) | 0.0276 (305) | 0.176 | 0.148 | 0.023 | 0.344 | 12 | 7 | 0.177 |
| add200 | 2 | 0.192 | 0.221 | 0.177 | 0.137 (822) | <0.001 (9) | <0.001 | 0.0501 | 0.0119 | <0.001 | 3 | 1 | <0.001 |
| rev10 | 4 | 0.108 | 0.082 | 0.058 | 0.0424 (222) | 0.0011 (18) | 0.0023 | 0.0075 | 0.0047 | 0.0021 | 9 | 2 | <0.001 |
| fact8 | 4 | 9.29 | 27.1 | 9.09 | 7.26 (40374) | 0.0017 (17) | 0.0087 | 3.52 | 0.651 | 0.0089 | 5 | 3 | 0.001 |
| zmul | 6 | 0.098 | 0.056 | 0.071 | 0.0441 (176) | 0.0031 (46) | 0.0088 | 0.0031 | 0.0047 | 0.0029 | 7 | 4 | 0.001 |
| ack23 | 2 | 0.051 | 0.03 | 0.04 | 0.0101 (43) | <0.001 (11) | 0.0014 | 0.001 | 0.001 | <0.001 | 3 | 1 | <0.001 |
| share_beta | 4 | 0.373 | 1.04 | 0.363 | 0.265 (1494) | 0.001 (17) | 0.0023 | 0.109 | 0.0225 | 0.0016 | 5 | 3 | 0.001 |
| mul30_neq | 3 | 0.27 | 0.537 | 0.211 | 0.174 (996) | <0.001 (13) | 0.0015 | 0.069 | 0.0148 | 0.0013 | 4 | 2 | <0.001 |
| fact8_neq | 4 | 9.63 | 34.2 | 9.41 | 7.27 (40375) | 0.0014 (17) | 0.0083 | 3.47 | 0.684 | 0.0087 | 5 | 3 | 0.001 |
| undecided_var | 3 | 0.021 | <0.001 | 0.018 | 0.002 (6) | <0.001 (5) | <0.001 | <0.001 | <0.001 | <0.001 | 2 | 0 | <0.001 |
| undecided_fuel | 3 | 2.4 | 5.83 | 2.27 | 1.82 (10235) | <0.001 (13) | 0.0025 | 0.82 | 0.156 | 0.0022 | 4 | 2 | <0.001 |


Reading the table:

- **Goal-heavy rows.**  `ng` (atoms reached) is 4–18, but the DFS takes one step per *occurrence*: `leaf_kids`
  returns every `Latom` leaf and an `AInd` per constructor occurrence (`leaf_inds`), and each step tests
  membership in the seen-set (`aset_mem`: an `IdentMap` keyed by the identifier's bytestring, then `existsb
  eqb_latom` over the bucket, comparing full kernames).  fact8's goal has 40 320 `S`: 40 374 steps.  perf
  (flat, plain harness): `Bytestring.eq` 28 %, `LazyFront.map` 7 %, `tr` (translation) 7 %, `eqb_dirpath` 5 %,
  `lv` 4 %, `flat_map` 3.5 %, `atoms_of` 3.3 %, `leaf_inds` 3.1 %.
- **C1_gcd_wf.**  280 atoms (the δ-closure through *types*: the well-founded recursion's `Acc`, lemmas, their
  inductives), 15 612 steps, 816 lookups (each a linear scan of the 230-declaration list with kername
  comparisons), 280 bodies translated (2.2 ms) and checked (1.9 ms: `iclosed`, `ifix_ok`, two `atoms_of` list
  builds per body, `gidx_ltb`).  perf: `Bytestring.cmp` 10 %, `app` 7 % (the `atoms_of` lists), `atoms_of`
  6 %, `Kernames.compare` 4 %, `BinPos.compare_cont` 4 %, `subst_instance_constr` 3 %, `tr` 3 %,
  `eqb_latom` 3 %, `iclosed` 3 %, `tred_lookup` 2.5 %.  The run forces **25** of the 280 slots; their translation
  is 0.22 ms of the 2.2.
- **mr_string_of_kername / mr_string_of_nat** (unary).  `st_fold` is 5.0 / 4.2 ms of 7.5 / 5.3: the inductive
  `Byte`'s 256 constructors enter the constructor set (`ind_marks`), a list per inductive (`ckey` =
  inductive name), each insertion `existsb eq_ctor` with unary `Nat.eqb k k'` first: O(256² · k).  perf:
  `PeanoNat.eqb` 78 %.  Int build: `st_fold` 0.15 ms, load 0.93 ms.  The goal's translation also pays
  (0.69 ms unary: `tb_ctor`'s bucket search over 256 constructors).
- **Tiny rows** (beta_n, product_refutation, guarded_fix, …): 0.03–0.06 ms cold (after `Gc.full_major`), 8 µs in
  a warm loop; the DFS and translation are a few µs; the rest is fixed set-up (tables, link, declaration cache,
  the orec trampoline) and cache misses.
- **GC**: 3–8 % of the load (perf, steady state: fact8 7.7 %, C1 5.0 %, mr_string_of_kername 2.9 %).
- **Per call, not per declaration**: the load runs once per engine call that reaches it (`value_compare_pw`,
  `value_types_pw`, `value_head_pw` after their shortcuts), with the environment the checker passes for that
  call; no state survives the call.

## 3. Scaling with the environment

**Table 3**: load / run in ms (median of 7) with K extra declarations before (head) or after (tail) the row's environment:

| row (own env) | build | +0 | +1000 head | +4000 head | +16000 head | +16000 tail | load slope (head) |
|---|---|---|---|---|---|---|---|
| beta_8 (3) | u | 0.0322 / 0.01 | 0.146 / 0.0432 | 0.39 / 0.151 | 1.69 / 0.602 | 0.136 / 0.0141 | 0.10 µs/decl |
| beta_8 (3) | i | 0.0119 / 0.005 | 0.078 / 0.0381 | 0.294 / 0.149 | 1.38 / 0.651 | 0.0951 / 0.0088 | 0.09 µs/decl |
| add200 (2) | u | 0.196 / 0.26 | 0.289 / 0.292 | 0.57 / 0.418 | 1.72 / 0.96 | 0.273 / 0.216 | 0.10 µs/decl |
| add200 (2) | i | 0.158 / 0.176 | 0.232 / 0.227 | 0.488 / 0.383 | 1.54 / 0.954 | 0.25 / 0.202 | 0.09 µs/decl |
| map200 (5) | u | 3.23 / 6.7 | 3.45 / 6.81 | 3.97 / 7.18 | 6.19 / 8.28 | 3.42 / 6.93 | 0.18 µs/decl |
| map200 (5) | i | 3.04 / 6.5 | 3.19 / 6.48 | 3.71 / 7.03 | 5.93 / 8.44 | 3.09 / 6.58 | 0.18 µs/decl |
| C1_gcd_wf (230) | u | 9.09 / 1.11 | 13.9 / 1.15 | 30.6 / 1.3 | 107 / 2.1 | 9.19 / 1.13 | 6.12 µs/decl |
| C1_gcd_wf (230) | i | 7.25 / 0.983 | 12.4 / 1.06 | 30.4 / 1.23 | 108 / 2.08 | 8.26 / 1.05 | 6.28 µs/decl |
| mr_string_of_kername (27) | u | 7.37 / 0.114 | 10.1 / 0.416 | 18.5 / 1.38 | 55.2 / 5.48 | 7.46 / 0.199 | 2.99 µs/decl |
| mr_string_of_kername (27) | i | 0.921 / 0.078 | 3.78 / 0.394 | 12.4 / 1.37 | 51.3 / 5.83 | 1.05 / 0.164 | 3.15 µs/decl |

- Head padding is linear: every environment lookup scans past the new declarations (`tred_lookup`: list, kername
  equality), so the slope is (number of lookups) × ~7.5 ns: C1's 816 lookups → 6.1 µs per declaration;
  mr_string_of_kername (362) → 3 µs; the rows with ~10 lookups → 0.1–0.2 µs, plus `front_level` (`S (length Σ)`,
  a unary nat of length |Σ| in the checker's build) and similar passes.
- Tail padding costs only those whole-list passes (beta_8 +0.1 ms at +16k).
- The run grows as well (mr_string_of_kername 0.08 → 5.8 ms, beta_8 0.01 → 0.6 ms): the declaration cache and
  readback look declarations up by name (`template_lookup`, linear) and `dc_mk_t` recomputes `front_level`.
- For reference: Rocq's kernel pays O(1) per constant (hash-consed persistent maps built once per declaration).

## 4. The real checker: load vs run

**Table 4**: `checker.exe --engine=lazy` (instrumented copy; process time from inside the process; inputs with at least one
load; the other 21 of the 39 inputs never reach the load):

| input | verdict | time ms | entries | loads | load ms (closure / mk_prog) | run ms | engine share | mean env / ng |
|---|---|---|---|---|---|---|---|---|
| stdlib_nat `--prop` (lazy) | REJECT | 201.9 | 645 | 26 | 1.29 (0.59 / 0.43) | 0.65 | 1.0% | 10 / 5.7 |
| synthetic_500 `--sprop` (lazy) | ACCEPT | 629.0 | 44212 | 3 | 0.12 (0.04 / 0.03) | 0.02 | 0.0% | 1 / 2.3 |
| synthetic_2000 `--sprop` (lazy) | ACCEPT | 6009.5 | 177712 | 3 | 0.11 (0.04 / 0.03) | 0.02 | 0.0% | 1 / 2.3 |
| DirectImport `--sprop` (lazy) | ACCEPT | 27.8 | 1701 | 27 | 1.98 (0.83 / 0.71) | 0.50 | 8.9% | 18 / 6.2 |
| QuotImport `--sprop` (lazy) | ACCEPT | 34.9 | 2250 | 25 | 2.36 (1.27 / 0.77) | 0.69 | 8.7% | 27 / 7.4 |
| QuotNoSound `--sprop` (lazy) | ACCEPT | 26.7 | 2010 | 25 | 2.29 (1.27 / 0.71) | 0.67 | 11.1% | 27 / 7.4 |
| add `--sprop` (lazy) | ACCEPT | 2.9 | 36 | 3 | 0.09 (0.03 / 0.03) | 0.02 | 3.8% | 1 / 2.3 |
| function_eta `--sprop` (lazy) | ACCEPT | 2.3 | 40 | 1 | 0.03 (0.00 / 0.01) | 0.03 | 2.3% | 0 / 2.0 |
| inverted `--sprop` (lazy) | ACCEPT | 3.0 | 50 | 2 | 0.11 (0.04 / 0.04) | 0.03 | 4.8% | 2 / 4.5 |
| le_trans `--prop` (lazy) | ACCEPT | 4.4 | 244 | 7 | 0.42 (0.17 / 0.12) | 0.08 | 11.4% | 3 / 6.9 |
| logic `--prop` (lazy) | ACCEPT | 9.5 | 356 | 13 | 0.40 (0.17 / 0.14) | 0.12 | 5.5% | 7 / 4.3 |
| nested_positivity_cache `--sprop` (lazy) | ACCEPT | 2.8 | 36 | 2 | 0.06 (0.02 / 0.03) | 0.00 | 2.3% | 0 / 4.0 |
| point `--sprop` (lazy) | ACCEPT | 3.1 | 43 | 3 | 0.14 (0.05 / 0.04) | 0.04 | 5.9% | 2 / 2.3 |
| positivity_cache `--sprop` (lazy) | ACCEPT | 3.3 | 26 | 2 | 0.08 (0.02 / 0.03) | 0.01 | 2.7% | 0 / 4.0 |
| record_eta `--sprop` (lazy) | ACCEPT | 2.5 | 37 | 1 | 0.06 (0.03 / 0.02) | 0.05 | 4.4% | 2 / 4.0 |
| sprop_transport `--sprop` (lazy) | ACCEPT | 2.9 | 73 | 2 | 0.11 (0.03 / 0.03) | 0.04 | 5.3% | 1 / 5.5 |
| staged_delta `--sprop` (lazy) | ACCEPT | 2.2 | 16 | 2 | 0.07 (0.03 / 0.02) | 0.02 | 4.0% | 2 / 3.0 |
| unplain_type `--sprop` (lazy) | ACCEPT | 2.4 | 36 | 1 | 0.07 (0.03 / 0.02) | 0.03 | 4.0% | 3 / 4.0 |

- `entries` counts the three engine entry points including their shortcuts; `loads` the calls that reach the
  load.  synthetic_2000: 177 712 entries, 3 loads.
- Engine share = (load + run) / process time: ≤ 12 %; load is 2–4x run.  The process time is dominated by the
  checker itself (synthetic_2000, perf: `PosDef.compare_cont` 31 %, `ByteCompare.to_N` 8 %,
  `Bytestring.compare` 7 %, `Kernames.compare` 6 %, `TemplateConversion.template_lookup` 5 %: name comparisons
  in linear lookups — the checker has the same O(|Σ|)-per-lookup cost as the engine, outside this study).
- `--engine=old` vs `lazy` vs `eager` (plain checker.exe, 3 runs on synthetic_2000): 5.32–5.40 / 5.23–5.40 /
  5.31–5.43 s: no difference.

## 5. Numerals

Table 1's `int load`: 0–15 % below the unary load on every row except the `Byte` rows (6–8x, §2).  Under E the
`Byte` effect disappears with the constructor tables (§6), so the numerals stop mattering for the load; for the
run they remain (fact8 run 31.6 → 27.6 ms int, map200 unchanged).  Switching checker.exe to int numerals is an
extraction-policy decision (trusted base: `ExtrOcamlNatInt`'s overflow), no proof change; not recommended for
the load alone.

## 6. Design E (kernel-style environment), sized by the measurements

IDEAL-DESIGN A.3: **E1** atoms indexed by their declaration's position in `decls` (no DFS, no order check:
`wf Σ` gives backward references); **E2** a slot's suspension translates its declaration on first force (the
kernel's `Table.lookup` → `value_of`); **E3** (optional there) an extracted memo of a declaration's translation
across calls.  The measurements add four points:

1. **Positions from the bottom.**  Number declarations from the oldest (position 1 = last element of `decls`), so
   a position is stable when the checker extends the environment; E3 then reuses a slot's translation for every
   later call.  The fact E1 needs — a body refers only below its declaration — is already proved:
   `LazyFrontRaw.below` and its discharge from `wf Σ` in `LazyFrontWf` (`env_raw`).
2. **Universe instances.**  Today an atom is `(constant, instance)` (`AConst (c, u)`, `AInd (i, u)`), and
   `atom_body` substitutes the instance before translating.  Monomorphic environments (instance `[]`, Rocq's
   stdlib) are keyed by position alone; universe-polymorphic ones (every Lean constant) need slots keyed by
   `(position, instance)`.  Kernel-faithful: translate the body once per position, instance-generic, and
   instantiate at unfold (the kernel's `constant_value_in` does `subst_instance` at δ); the per-call table is
   then keyed by `(position, instance)` and filled on demand (the kernel's `create_tab` is exactly this,
   per conversion problem).
3. **No table over all of Σ per call.**  Today's `link_t` allocates a slot per reached atom (≤ 280 here).  Under
   E a per-call table over every position is itself O(|Σ|): allocating 16 000 lazy slots takes 0.76 ms
   (native OCaml micro-benchmark, `_build/lp/micro`), building a name→position map of 16 000 names 3.3 ms with
   native strings (the extracted bytestring/kername comparisons are 5–10x slower).  Both exceed the kernel's
   whole conversion on most rows.  So the global table must be a *function* filled on demand (touched slots
   only), and the name→position index must outlive the call — i.e. **E3 is required** once environments reach
   thousands of declarations: an index and slot-translation memo keyed on the (physically shared) tails of
   `decls`, extended by the new declarations only.
4. **The global thunk's header.**  `link_slot_t` builds `Tthunk ((Some g, gcode g, []), …)`: the header's code is
   evaluated eagerly in OCaml (the pipeline extraction keeps the header: readback reads it), so moving the
   translation into the suspension (E2) is defeated unless a global thunk's header no longer holds the
   translated code.  Proposed: header code `Iatom g` for global thunks (readback already answers `Iatom g`
   for them, `LazyReadback`), the slot's denotation recovered through `gcode g` in the proofs.  This touches
   the il2 lemmas that read the header of a global slot (`ILLazyMachine` `tlink`, `ILLazyTermInst`, `ILLazyGext`,
   `ILLazyTerm`, `ILLazyTree`, `ILLazyDecode`, `LazyReadback(Facts)`, `ValueEngine`; the `ILK*` copies unless M
   lands first).
5. **Constructors and inductives by position.**  Constructor `k` of the inductive at position `p` is `(p, k)`;
   the per-call constructor/inductive tables, their quadratic set (`st_fold`, §2) and `tb_ctor`'s bucket search
   go.  The instance/projection tables (`Linst`, `Lproj`) remain per call for the goal (or become inline).
6. **Checks.**  The post-order check goes (E1); the scoping/fixpoint check of a slot's code is done on force
   (cost ∝ forced slots) or proved once (`LazyFrontTotal.code_ok` proves scoping of the translation from the
   input's leaf conditions).  The goal's own check stays (O(goal)).

### Expected gains (bounded by the measurements)

**Table 2** (unary build, ms; bounds from Table 1).  E-load low = translation of the goal; E-load high = + interning the goal's constructor/inductive leaves (today's st_fold, which also folds the closure's bodies: an over-estimate).  E-run extra = translation of the slots the run forced (today paid in the load).  `load+run` today vs `E total` = E-load high + run + E-run extra.  k = kernel lazy (RESULTS-kernel).

| row | env | ng / forced | load today | E-load low | E-load high | E-run extra | load+run today | E total | k |
|---|---|---|---|---|---|---|---|---|---|
| product_refutation_16 | 3 | 2 / 0 | 0.034 | 0.001 | 0.0013 | <0.001 | 0.051 | 0.0183 | 0.0039 |
| product_refutation_32 | 3 | 2 / 0 | 0.033 | 0.0019 | 0.0024 | <0.001 | 0.052 | 0.0214 | 0.0098 |
| product_refutation_64 | 3 | 2 / 0 | 0.046 | 0.0036 | 0.0042 | <0.001 | 0.084 | 0.0422 | 0.0272 |
| guarded_fix_8 | 5 | 5 / 0 | 0.049 | 0.0018 | 0.003 | <0.001 | 0.073 | 0.027 | - |
| guarded_fix_16 | 5 | 5 / 0 | 0.066 | 0.0031 | 0.0043 | <0.001 | 0.105 | 0.0433 | - |
| guarded_fix_32 | 5 | 5 / 0 | 0.061 | 0.0054 | 0.0071 | <0.001 | 0.09 | 0.0361 | - |
| cofix_observations_8 | 4 | 5 / 0 | 0.047 | <0.001 | 0.0021 | <0.001 | 0.069 | 0.0241 | - |
| cofix_observations_16 | 4 | 5 / 0 | 0.06 | <0.001 | 0.0023 | <0.001 | 0.105 | 0.0473 | - |
| cofix_observations_32 | 4 | 5 / 0 | 0.051 | 0.001 | 0.0029 | <0.001 | 0.115 | 0.0669 | - |
| beta_8 | 3 | 2 / 0 | 0.029 | <0.001 | <0.001 | <0.001 | 0.039 | 0.0109 | <0.001 |
| beta_16 | 3 | 2 / 0 | 0.042 | <0.001 | 0.0011 | <0.001 | 0.056 | 0.0151 | 0.0012 |
| beta_32 | 3 | 2 / 0 | 0.033 | 0.0016 | 0.0021 | <0.001 | 0.043 | 0.0121 | 0.0019 |
| beta_64 | 3 | 2 / 0 | 0.036 | 0.0034 | 0.0039 | <0.001 | 0.047 | 0.0149 | 0.0034 |
| singleton_letframe | 6 | 6 / 0 | 0.052 | <0.001 | 0.0023 | <0.001 | 0.076 | 0.0263 | - |
| mul30 | 3 | 4 / 2 | 0.259 | 0.0728 | 0.117 | <0.001 | 0.874 | 0.732 | 0.434 |
| mul100 | 3 | 4 / 2 | 2.52 | 0.815 | 1.28 | <0.001 | 9.04 | 7.8 | 4.2 |
| fold200 | 5 | 10 / 3 | 5 | 1.62 | 2.54 | <0.001 | 453 | 450 | 691 |
| rev1000 | 6 | 12 / 4 | 0.5 | 0.105 | 0.2 | <0.001 | 304 | 304 | 338 |
| map200 | 5 | 10 / 3 | 3.46 | 1.09 | 1.76 | <0.001 | 10.1 | 8.35 | 3.2 |
| fold10_delta | 4 | 9 / 2 | 0.096 | 0.0083 | 0.0151 | <0.001 | 0.176 | 0.0951 | 0.0487 |
| open_mul | 3 | 4 / 2 | 0.123 | 0.0311 | 0.0383 | <0.001 | 0.148 | 0.0633 | 0.0484 |
| A1_fin_proofs | 11 | 18 / 6 | 3.22 | 0.895 | 1.48 | <0.001 | 10.5 | 8.77 | 4.47 |
| A2_fin_proj | 12 | 20 / 4 | 0.811 | 0.225 | 0.353 | <0.001 | 2.9 | 2.44 | 2.35 |
| A3_fin_free | 6 | 11 / 3 | 0.706 | 0.2 | 0.342 | <0.001 | 2.66 | 2.3 | 2.36 |
| B1_search_proofs | 10 | 17 / 5 | 2.52 | 0.696 | 1.14 | <0.001 | 7.87 | 6.49 | 2.99 |
| B3_search_free | 8 | 13 / 5 | 0.27 | 0.0503 | 0.082 | <0.001 | 5.72 | 5.53 | 9.54 |
| C1_gcd_wf | 230 | 280 / 25 | 9.21 | 0.02 | 0.259 | 0.218 | 10.3 | 1.61 | 1.76 |
| C2_vrev | 10 | 20 / 6 | 0.73 | 0.202 | 0.315 | <0.001 | 2.38 | 1.96 | 1.44 |
| D_pfilter | 25 | 40 / 12 | 0.39 | 0.0317 | 0.0531 | 0.0091 | 5.63 | 5.3 | 6.8 |
| E2_tauto | 24 | 37 / 19 | 0.268 | 0.0031 | 0.0119 | 0.0138 | 0.66 | 0.418 | 0.739 |
| kchain20k | 4 | 9 / 2 | 4.51 | 1.12 | 2.03 | 0.001 | 12 | 9.5 | 13.2 |
| kchain100k | 4 | 9 / 2 | 25.6 | 9.02 | 13.6 | <0.001 | 72.6 | 60.5 | 695 |
| church_mul | 7 | 12 / 5 | 2.57 | 0.77 | 1.22 | 0.001 | 8.89 | 7.54 | 4.16 |
| church_exp | 7 | 12 / 5 | 4.29 | 1.31 | 2.06 | 0.001 | 24.8 | 22.5 | 17.9 |
| dead_arg | 5 | 6 / 1 | 0.059 | <0.001 | 0.002 | 0.001 | 0.072 | 0.016 | <0.001 |
| shared_let | 3 | 4 / 2 | 5.01 | 1.61 | 2.54 | <0.001 | 19.9 | 17.4 | 8.8 |
| open_add | 5 | 5 / 3 | 1.24 | 0.396 | 0.629 | 0.001 | 4.42 | 3.81 | 2.33 |
| mr_string_of_kername | 27 | 37 / 10 | 7.5 | 0.694 | 5.66 | 0.0222 | 7.61 | 5.79 | 0.0269 |
| mr_string_of_nat | 11 | 12 / 7 | 5.29 | 0.148 | 4.35 | 0.177 | 5.7 | 4.93 | 0.53 |
| add200 | 2 | 3 / 1 | 0.192 | 0.0501 | 0.0795 | <0.001 | 0.413 | 0.3 | 0.0789 |
| rev10 | 4 | 9 / 2 | 0.108 | 0.0075 | 0.0151 | <0.001 | 0.19 | 0.0971 | 0.0209 |
| fact8 | 4 | 5 / 3 | 9.29 | 3.52 | 5.39 | 0.001 | 36.4 | 32.5 | 18 |
| zmul | 6 | 7 / 4 | 0.098 | 0.0031 | 0.009 | 0.001 | 0.154 | 0.066 | 0.0301 |
| ack23 | 2 | 3 / 1 | 0.051 | 0.001 | 0.0024 | <0.001 | 0.081 | 0.0324 | 0.0108 |
| share_beta | 4 | 5 / 3 | 0.373 | 0.109 | 0.176 | 0.001 | 1.42 | 1.22 | 0.717 |
| mul30_neq | 3 | 4 / 2 | 0.27 | 0.069 | 0.111 | <0.001 | 0.807 | 0.648 | 0.416 |
| fact8_neq | 4 | 5 / 3 | 9.63 | 3.47 | 5.26 | 0.001 | 43.8 | 39.4 | 18.1 |
| undecided_var | 3 | 2 / 0 | 0.021 | <0.001 | <0.001 | <0.001 | 0.021 | <0.001 | - |
| undecided_fuel | 3 | 4 / 2 | 2.4 | 0.82 | 1.27 | <0.001 | 8.23 | 7.1 | - |

- **Environment-heavy rows** gain the most: C1 load 9.2 → 0.02–0.26 ms, total 10.3 → 1.6 ms (kernel 1.76);
  E2_tauto 0.66 → 0.42 (kernel 0.74); D_pfilter's load 0.39 → ≤ 0.05.  The mr_* rows' "high" bound is inflated
  by `Byte`'s 256 constructor marks, which point 5 removes: their E load is the "low" column (0.69 / 0.15 ms
  unary; the goal's translation, itself mostly the 256-constructor search, so lower still).
- **Goal-heavy rows** keep the goal's translation and interning: load falls to 35–60 % (fact8 9.3 → 3.5–5.4,
  map200 3.5 → 1.1–1.8, kchain100k 25.6 → 9–14 ms); totals fall 10–20 % and these rows stay 1.5–2x the kernel —
  the rest is the run (ARCH packets).  Removing the goal's translation needs the machine to start from the term
  lazily (inject subterms on demand, as the kernel's `mk_clos`/`FCLOS`): call it E4, bounded by the `E-load low`
  column; not proposed now.
- **Large environments** (Table 3): today O(lookups × |Σ|) per call (C1 at +16k: 107 ms).  E1+E2 alone keep an
  O(|Σ|) floor per call (§6.3) and linear name resolution for every forced slot's references (C1: 1 287
  reference occurrences in its 25 forced slots, against 11 691 in all 280; a linear lookup costs ~7.5 ns per
  declaration scanned).  With E3 the per-call cost no longer depends on |Σ|: each declaration is indexed and translated at
  most once per checking run.
- **Real checker** (Table 4): the engine's load is ≤ 9 % of process time today (Lean fixtures 7–9 %); E makes it
  negligible there.  The checker's own O(|Σ|) name lookups (§4) are then the larger problem on big inputs —
  outside E.
- **Tiny rows**: the fixed set-up remains (tables for the goal, the declaration cache handles, the trampoline);
  expect 0.01–0.03 ms against the kernel's 1–3 µs.

## 7. Proof files E touches (estimate)

| area | files (lines today) | change |
|---|---|---|
| front definitions | `LazyFront.v` (935), `LazyIndex.v` (295) | closure/`cstate`/`closure_step`/post-order removed; `trans_at` resolves names to positions; ctor/ind addressed by position; tables for the goal only |
| front proofs | `LazyFrontFacts` (1104), `LazyFrontOk` (472), `LazyFrontTotal` (835), `LazyFrontEnv` (885), `LazyFrontWf` (795), `LazyFrontRaw` (620), `LazyFrontLevel` (205) — 4.9k | closure invariants, `closure_cost`/`closure_bound`, rank, post-order: deleted (~half); `front_input`'s set R becomes "all positions" with rank = position (`below` reused); per-slot facts restated for a slot translated on force |
| load and linking | `VGTree.v` load part (~300 of 1117), `VGInstance.v` (817), `ValueInstance.v` (611), `ValueEngine.v`/`LazyEngine*.v` (vload, tlink) | no `Cclosure`; `link_t` → table as on-demand function keyed by (position, instance); `dc_build_t` per position |
| load domain / totality | `ValueLoadDomain.v` (519), `ValueTableSN.v` (336), `VGLoadTotal.v` (258), `ValueLoadTotal.v` (243), `ValueTreeOpsDomain.v` | domain of the load without the DFS (shorter); `table_sn` over the forced positions from `wf Σ` (each body SN in its own universe context, as decision (A') today) |
| declaration cache | `ValueDeclCache.v` (353), `ValueTreeGoodInject.v` | entries per position; `memb0` table-membership check → `position < n` |
| il2 global thunk header | `ILLazyMachine`, `ILLazyTermInst`, `ILLazyGext`, `ILLazyTerm`, `ILLazyTree`, `ILLazyDecode`, `LazyReadback(Facts)` (+ `ILK*` copies before M) | header code of a global slot `Iatom g` instead of `gcode g` |
| E3 | `pipeline/Driver.v` / extraction directives, `lazy/il2/extract` | memo of slot translation and name index on physical `decls` tails; semantically the identity (as `Thunk` → `Lazy.t`) |

`gcode`-parametric machine lemmas (655 occurrences in 65 files) are unaffected as long as `gcode g` stays a pure
function of `(decls, g)`; the final theorem and the 34 axioms are unchanged (E needs `wf Σ`, already in the
certificate).

## 8. Packet plan

| packet | content | estimate | gain (this file) |
|---|---|---|---|
| E0 | bench guard: the padded-environment rows (`padload`) and the E sizing (`eslot`) as harness modes in `harness.ml`, so every later packet reports load/run vs |Σ| | 0.5 d | baseline for the gates |
| E1 | position index (from the bottom), names → positions, ctors/inds by position, no DFS / post-order; slots still built eagerly for the positions the goal reaches transitively (an intermediate: drops the order check and the ctor quadratic) | 4–5 d | mr_* rows 6–8x (unary); C1 checks −20 % |
| E2 | translation inside the slot suspension; global header `Iatom g`; table as on-demand function keyed by (position, instance); `table_sn` per forced position | 4–6 d | C1 9.2 → ≤ 0.26 ms load; goal-heavy loads to 35–60 % |
| E3 | cross-call memo of slot translation and name index (extraction directive on physical `decls` tails), incremental as the checker extends Σ | 2–3 d | per-call cost independent of |Σ| (C1 at +16k: 107 ms → ~0.3 ms) |
| (E4) | lazy injection of the goal (the kernel's `mk_clos`), not proposed now | 1–2 w | at most the `E-load low` column |

Total E0–E3: ~2–2.5 weeks (IDEAL-DESIGN: E1+E2 1.5–2 weeks, E3 ~2 days; the il2 header change is cheaper after
M deletes the `ILK*` copies).  Order: after M if possible; independent of W otherwise (W touches the typing of
closures, not the front).

**Not pursued (redirect):** cheaper per-call fixes inside today's DFS — dedupe the kids of a step (one entry per
distinct atom instead of per occurrence: fact8's 40 374 steps → ~10), key the constructor set by `(inductive,
k)` (the `Byte` quadratic), fuse `lazy_checks` into one pass without `atoms_of` lists, and a per-call name index
— each is local (one or two `LazyFront*` proof files) and would cut today's load by 30–70 %, but E deletes the
code they would touch.

## 9. Caveats

- Shared machine, one session; medians of 7 (plain) / 5 (eslot); timers inflate the stage columns on rows with
  many DFS steps (§1).
- The padded environments repeat one declaration under new names: lookups scan them like real declarations; real
  environments also add the cost of their bodies to whatever is reached (here nothing new is reached).
- `trans forced` counts the slots whose δ thunk the run forces (both tables in lazy mode); the declaration cache's
  lazily translated types/telescopes (`dc_mk_t`) are already on demand today and stay in the run.
- The E bounds assume E's per-slot translation costs what today's `trans_at` costs for that body; name resolution
  without E3 adds the linear lookups of §6.3.

## 10. Files

`loadperf/`: `lp_h.ml`, `lp_scale.ml`, `build_instr_harness.sh` (instrumented harness: `profload`, `eslot`,
`padload`), `lp_instr.ml`, `build_instr_checker.sh`, `pipe_split.sh` (instrumented checker), `load_table.sh`,
`eslot_all.sh`, `pad_scale.sh`, `summarize_load.py` (Tables 1–2; `KERNEL=` RESULTS-kernel's `kernel.tsv`),
`summarize_pad.py` (Table 3), `summarize_pipe.py` (Table 4).  `results/load-stages.tsv`, `results/load-eslot.tsv`,
`results/load-pad.tsv`, `results/load-pipeline.txt` (raw).  Builds and per-call logs under the top-level
`_build/lp/` (git-ignored).
