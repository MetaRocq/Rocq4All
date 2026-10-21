# WP-V1 packet: the value-level engine, the driver block on it, measured (M1')

PROTOTYPE, definitions only, unverified. Branch `lv-V1` (worktree
`../Rocq4All-v1`), from `lazy-value` e26151911; merged lazy-value 8cca364bb
(spec v6.3) and lv-V4 b26f00ae1.
Builds with `make -j8 lazy` under `plazy-dev`; bench with
`lazy/bench/Makefile` + `build_harness.sh` + `run.sh`.

## 1. Files

| file | content |
|---|---|
| `lazy/theories/ValueEngine.v` | the engine: `vload` (goal list, linear `leaves_acc`, δ+type closure, lazy/eager mode), `vinject`, `vfresh`, `vapply`, `vwhnf`, `vunfold1` (δ-off step), `vunfold_on` (δ-on full weak head), `vview`/`vspine`, `vplug`, `vfast_eq`, `vdecode`; spec-shaped `load/inject/fresh/whnf/apply/unfold1/plug/decode` |
| `lazy/theories/ValueEngineView.v` | the v6 shapes: `view` (case frames with `pnames`), `head`, `unfold1 : option (option value)` (δ / cofix under projection / rigid), `plug`, `fast`; `Module Type VALUE_OPS`; `LazyValueOps`, `EagerValueOps`, `LazyOnValueOps` |
| `lazy/theories/ValueDriver.v` | WP-V1's prototype driver (bench `evproto*`): V4's block + prototype extensions |
| `lazy/theories/ValueDriverTests.v` | `vm_compute` tests, lazy/eager/old agree |
| `lazy/bench/gen_v4block.py`, `BenchV4Block.v` | lv-V4's block (ValueDriverSound.v Part 2), verbatim, in a functor over `VALUE_OPS`, applied to the three ops modules (bench `evalue`, `evalue-eager`, `evalue-on`); a copy because a `VALUE_ENGINE` module with axiom clauses does not extract |
| `lazy/bench/BenchValueRocq.v`, `results/mr-rocq.log` | the 2000-declaration rows inside Rocq (`vm_compute`) |
| `lazy/bench/BenchAll.v`, `BenchExtract.v`, `harness.ml` | E1's `engine_compare reduce Σ …`, `old_engine := fun n Σ => template_whnf Σ universes n`; sides `evalue`, `evalue-eager`, `evproto`, `evproto-eager`; `ROCQGC=1`; `prof` mode for perf |
| `lazy/bench/summarize_value.py`, `results/value-*.tsv`, `RESULTS-value.md` | the numbers |

No `Admitted`/`admit`; no `Axiom`/`Parameter` in theory files outside
`ValueSpec.v`/`EngineSpec.v` and V4's `VALUE_ENGINE_GAPS` (merged as is);
`ValueEngineView.VALUE_OPS` is a module type of parameters only (no clauses).
`ValueSpec.v`, `EngineSpec.v`, `lazy/il2` unchanged; `LazyFront.v` unchanged
(`leaves_acc` is a new function; `leaves_at = leaves_acc … []` is V3's lemma).

## 2. Checks

- `grep -c "trbw\|il_to_tterm" extracted/ValueEngine.ml extracted/ValueDriver.ml extracted/BenchV4Block.ml`: 0 / 0 / 0 (no readback in the measured path; `vdecode` is not extracted).
- Same extracted code on all sides (one `Separate Extraction`).
- Oracle default: the kernel's (`dep_order` at `l2r = false`).
- Undecided pairs: `None` on every value side (RESULTS-value.md).
- Verdicts: no row with two decided sides that disagree (3 passes, all rows, all sides).
- `make lazy`: WP-V1's files build; `ValueDriverVerdict.v` (V4's WIP at b26f00ae1) does not.

## 3. Results, deviations, fact8

RESULTS-value.md (tables, answers to plan §6, misses) and VALUE_PLAN.md
`## WP-V1 notes` (deviations 1–9, the fact8 finding).
