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
- Extraction of the verified driver is WP-V7 (not done).
