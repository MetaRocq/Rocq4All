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
