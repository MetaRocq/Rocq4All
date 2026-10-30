# lazy/bench: prototype benchmarks (WP-B2, WP-V1)

This directory is a separate sub-project (`lazy/bench/Makefile`,
`_RocqProject.in`); it is **not** part of the default build (`make lazy`
does not enter it).

- The harness, the generated block `BenchV4Block.v` and the results
  (`results/`, `RESULTS-value.md`) are **prototypes against old spec
  versions** (v5 to v6.3 of `lazy/theories/ValueSpec.v`, lv-V1): the
  measured value engine is lv-V1's `ValueEngine.v`/`ValueDriver.v`, not the
  verified `EagerValueM`/`LazyValueM` and not `ValueDriverComplete`.
- Status on `lv-final` (spec v6.13, 2026-10-21): the Rocq files
  `BenchProblems`, `BenchDefs`, `BenchFamilies`, `BenchRows`,
  `BenchV4Block` and `BenchAll` compile (`rocq c`, switch `plazy-dev`;
  `BenchRows` needs the template-rocq plugin on `OCAMLPATH`, as the
  Makefile sets it).  `BenchExtract.v` (the extraction into `extracted/`,
  up to tens of GB) and the OCaml harness were **not** re-run, so
  `extracted/` and `results/` are lv-V1's.
- WP-V6a S0 (`lv-V6a`, 2026-10-22): `BenchExtract.v` and the harness were
  re-run on this branch (sides `evalue-onloop`, `evalue-offloop`,
  `evalue-offz` added; `extracted/` regenerated).  With another worktree's
  built MetaRocq: a git-ignored `metarocq-config` (absolute `-R` lines,
  replacing the relative MetaRocq lines of `_RocqProject.in`) and
  `make coq OCAMLPATH=<that tree>/template-rocq:$OCAMLPATH` (the command
  line overrides the Makefile's prepend of `../../template-rocq`, whose
  META would otherwise shadow the built plugin).
- Extraction of the verified driver is WP-V7 (not done).
- Building (2026-10-22, from the PR branch on): `extracted/` is tracked (the
  extracted OCaml, text, reviewable and reproducible); the build directories
  `_build/` and `_build-unary/` (the harness binary and copies of the
  extracted files) are **not** tracked (git-ignored).  After
  `make safechecker lazy` at the top:
  `cd lazy/bench && rm -rf extracted _build && make coq && ./build_harness.sh`
  (`make coq` extracts into `extracted/` and shares its literals,
  ~5 min; `./build_harness.sh` builds `_build/harness`; `make harness` does
  both).  The unary build: `make unary` (into `extracted-unary/`,
  `_build-unary/`).  `share_literals.py` is idempotent (it leaves an
  already-shared file unchanged), so `make unary` re-running `coq`'s recipe
  no longer writes self-aliases `let bs_N = bs_N` (WP-GIDX review S1).
- GC policy (WP-KP item 0, 2026-10-22): the harness now runs under Rocq's
  own GC policy by default (`sysinit/coqinit.ml` `set_gc_policy`: a 32
  Mword minor heap, `space_overhead` 120), the setting of Rocq's kernel
  conversion and of `pipeline/checker.exe` (whose shell `pipeline/main.ml`
  sets the same policy).  `ROCQGC=0` opts out (OCaml's defaults, 256 KB
  minor heap); `ROCQGC=1`, WP-V1's opt-in, is now a no-op.  **Every number
  in `results/` and `RESULTS-value.md` written before WP-KP is under
  OCaml's default GC** unless its section says `ROCQGC=1`; `run.sh` logs
  the policy in each TSV header from WP-KP on.
- WP-U5 (`urp-u5`, on unified-roundtrip-port, 2026-10-23): side `old` is now
  the checker's conversion on this base, `isconv_template_split` (the split
  step under `computational_pfix`; partial, no fuel); the fuelled Template
  block of lv-lazy-pr's base (`MetaRocq.LazyLegacy.TemplateConversionFuel.
  template_compare`) is side `fuelold`, the side called `old` in every
  results file before `urp.tsv`.  `ValueElaboration` is retired (WP-U1): the
  oracle `kernel_oracle` is defined in `BenchAll.v`; `beta_chain`'s
  environment (from the removed `PCUICNormalizationTests.v`) is copied into
  `BenchFamilies.v`.  Fuel: `make harness` is now the unary build
  (`extracted-unary/`, tracked; numerals as Rocq's inductives, the cyclic
  infinite fuel, as `pipeline/checker.exe`), and `run.sh` uses it by default
  with sides `old fuelold vlazy veager`; the int-numeral build is
  `make harness-int` (`HARNESS=./_build/harness`), whose fuel is `max_int`
  (no 2^30 bound any more).  The only row with a finite fuel is
  `undecided_fuel` (`pb_fuel = Some 50`, a test that the fuelled sides
  answer `none` on exhaustion).  The pipeline table: `run_pipeline.sh` and
  `summarize_pipeline.py` (`checker.exe --engine=old|lazy|eager`).
- WP-U7i (`urp-u7i`, 2026-10-25): sides `vlazy` / `veager` are now the
  fuel-free engines of the checker (`ValueTreeEngine.value_compare_p_lazy` /
  `_eager`, `computational_pfix`, no fuel; `BenchAll.run_vt`, split timing
  `vt_pre`/`vt_load`/`vt_run`); the fuelled blocks are `vlazy_fuel` /
  `veager_fuel` (the sides called `vlazy`/`veager` in every earlier results
  file).  Results and the profile of the overhead: `RESULTS-urp-nofuel.md`
  (`compare_nofuel.py`; diagnosis variants `nofuel_variants.sh`).  `harness
  prof` prints the native stack's high-water mark when `STK` is set.
- Load phase (`urp-loadperf`, 2026-10-26): `RESULTS-load.md` — where the per-call load goes (stage timers,
  perf), its scaling with the environment, the load/run split inside `pipeline/checker.exe`, and design E
  (kernel-style, position-indexed, lazily translated environment) sized against it.  Scripts in `loadperf/`
  (instrumented copies of the harness and the checker, built into the top-level `_build/lp/`).
