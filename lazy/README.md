# lazy/ — verified fuel-free lazy and eager conversion engines

This directory adds two conversion engines for the direct checker,
`lazy_engine` and `eager_engine` (`theories/ValueEngines.v`), selected in the
extracted checker by `checker.exe --engine=old|lazy|eager` (default `old`, the
split step, unchanged).  Both are partial fixpoints (`computational_pfix`, as
upstream's partial checker): no fuel anywhere in the extracted engine code.

## Layout

| path | what |
|---|---|
| `il2/` | the abstract machine `ILLazyMachine`: the kernel's `CClosure` shape (closures with suspended arguments, δ-unfolding of constants through indexed slots filled in dependency order, the kernel's case inversion and Lean's quotient transitions as machine steps, two outward hooks); its heap, decoding, soundness and typing.  `Thunk.v` is the sealed suspension that extraction realises as OCaml `Lazy.t`. |
| `theories/` | the value-level conversion over the machine: the typed driver answering the checker's three requests (comparison at a type, agreement of inferred types, weak-head reduction to a product/inductive/sort); the closure typing (a closure is typed code plus a typed environment); the reflection of machine steps to PCUIC reduction (`red1a`, the kernel relation `red1a_k`, `SN_k`); the two engines as `conversion_engine`s and their certificates `certify_lazy_engine` / `certify_eager_engine`. |
| `legacy/` | the fuelled level engine the value engines are proved against. |
| `bench/` | benchmarks: Rocq-side (`BenchAll.v`, `make unary`), the OCaml harness (`make harness`, `run.sh`), pipeline timings (`run_pipeline.sh`); results and their write-ups in `results/` and `RESULTS-*.md`. |
| `gates/` | the reproducible checks below and their reference outputs. |

## The theorem and its hypotheses

Nothing upstream proves changes: the statements of `TemplateExportPipeline.v`
(`unified_main_sound`, `unified_roundtrip*`, …) keep their text and their 34
axioms.  The engines plug into `direct_kernel_environment_certificate_with`
through

```
certify_lazy_engine :
  forall gc tgc cf, GuardCheckerCorrect -> TemplateGuardCoincide -> TemplateGuardObligations ->
  forall sprop, sprop = use_sprop -> direct_kernel_assumptions -> sn_resources -> guard_resources ->
  direct_kernel_environment_certificate_with gc tgc lazy_engine sprop
```

and the same for `certify_eager_engine`.  `direct_kernel_assumptions` is
upstream's.  The engines add two hypotheses (certificate premises, not axioms):

- `sn_resources := forall Σ, wf Σ.1 -> ∥ SN_k Σ ∥` — every well-typed term is
  strongly normalising for `red1a_k` (`theories/Red1aK.v`): PCUIC's one-step
  reduction plus the kernel's singleton-match inversion and Lean's quotient
  rules.  Not implied by upstream's `DeepNormalizationIn`.
- `guard_resources := ∥ GuardRed1Stable ∥` (`pcuic/theories/PCUICRed1Guard.v`)
  — one reduction step inside a guarded (co)fixpoint block yields a guarded
  block whose obligations stay typed.  Not proved upstream (MetaRocq had it as
  a field of `GuardCheckerCorrect`); proved here for `accept_all_guard`
  (`ValueEngines.accept_all_guard_resources`), open for the structural guard.
  It is needed because some internal typing proofs still type reducts through
  one-step `red1`.  Its removal is a follow-up (case-frame plug in the
  kernel's `ZcaseT` form, `canon_acc` onto `canon_acc_nb`, the measure's
  `typed_red` onto `red1a_kn`, then deletion of the `red1a`-typing chain and
  of the hypothesis).

Trusted beyond Rocq, for `--engine=lazy|eager` only: il2's `Thunk` realised by
four `Extract` directives as OCaml `Lazy.t` (header of `pipeline/Driver.v`).

## Build and test

```sh
./configure.sh local && make -j8 all     # includes lazy/
make -C pipeline                          # checker.exe
R4A_ENGINE=lazy  make -C pipeline test    # also eager, old
```

## Gates (`gates/`)

- `pr8/pr8_probe.v` → `pr8_probe.out`: `Set Printing All` text and
  `Print Assumptions` of the upstream theorems and the nine engine blocks;
  compile it with `lazy/_RocqProject`'s flags and diff.  Likewise
  `pr8/wp_u8staged_probe.v` (staged environments).
- `nofuel-grep.sh` (+ `nofuel-letrec.txt`): exits 0 iff the extracted engine
  modules contain no fuel.
- `f/f3_grep_gate.sh`, `f/f3_seal_probe.sh`: the driver block's rows are
  sealed (reached only through their `_0`/`_S` equations, never unfolded).
- `lim910/count_requests.sh`: builds an instrumented `checker.exe` in a
  scratch directory and counts the engine's requests and fallbacks to the
  split step over the pipeline tests and Lean fixtures; reference
  `lim910/request-counts.tsv` (0 fallbacks).
- `PR8-BASELINE.md`: the reference results of all of the above.

## Limitations

The engine answers nothing on a few shapes and the driver then falls back to
the split step (sound by construction; 0 such calls on every test and fixture
measured).  Performance numbers, the remaining restrictions and the follow-ups
are in the PR description and `bench/RESULTS-*.md`.

## History

This branch is six logical commits built from the final tree; the
development history (≈800 commits, ≈130 reviewed work packets with their
gates), the plans and design studies are on the archive branch
`lv-lazy-pr8-archive`.  Code comments citing `WP-*.md`, `LAZY_URP_NOFUEL.md`
or other `lazy/gates/…` files refer to that branch.  To start with:
`lazy/gates/W-PLAN.md` §1 (closure typing), `lazy/gates/ARCH-PLAN.md` §1
(machine architecture), `lazy/gates/IDEAL-DESIGN.md` §Summary,
`LAZY_URP_NOFUEL.md` §1–2 (removing fuel), `lazy/gates/FINAL.md` §6 (what was left out).
