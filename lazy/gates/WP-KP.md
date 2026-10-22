# WP-KP — kernel parity for the verified value engine (packet)

Plan: `WP-KP-plan.md` (1d52a545c).  Branches `lv-KP-A`, `lv-KP-B`, `lv-KP-C`;
each executor writes its own section here, branch B integrates (item 7).

## Branch A, part 1: item 0 (GC policy)

Branch `lv-KP-A` (from `lv-KP` 1d52a545c), worktree `../Rocq4All-kpA`,
switch `plazy-dev`, 2026-10-22.

### Change (D1)

- `pipeline/main.ml`: `set_gc_policy ()`, the first statement of the main
  `let () =`: `Gc.set { (Gc.get ()) with minor_heap_size = 32*1024*1024;
  space_overhead = 120 }`, verbatim Rocq's `Coqinit.set_gc_policy`
  (`/home/yannick/research/coq/sysinit/coqinit.ml:21-25`), skipped when
  `OCAMLRUNPARAM` is set (Rocq's `init_gc`, coqinit.ml:33-36: the user's
  runtime parameters win).  Same for every engine; header comment says so.
  OCaml shell only: no extracted code, no extraction directive.
- `pipeline/Driver.v`: header paragraph only (comment): the shell sets the
  GC policy; runtime only, no value of the extracted code depends on it,
  nothing added to the trusted base.  (The plan said "Driver.v untouched";
  the coordinator asked for the note.  No Rocq text changed.)
- `lazy/bench/harness.ml`: Rocq's policy is the default; `ROCQGC=0` gives
  OCaml's defaults; `ROCQGC=1` (WP-V1's opt-in) is a no-op now.
  `run.sh` logs the policy in each TSV header; `README.md` and
  `RESULTS-value.md` note that every number before WP-KP is default-GC
  unless marked `ROCQGC=1`.  `_build/harness{,.ml}` rebuilt
  (`./build_harness.sh`, from the committed `extracted/`, 93 s).
- grep: `Gc.set` occurs only in `pipeline/main.ml` and
  `lazy/bench/harness.ml` (the harness's other `Gc.` uses are its
  measurement: `full_major`, `allocated_bytes`).

### Build used for the check

No `Makefile.conf`/safechecker build in this worktree.  `lazy/` built
against `../Rocq4All-v7`'s built MetaRocq theories, read-only (WP-V6a §9
recipe, with its warning: switch selected for the shell, `Makefile.rocq`
regenerated): git-ignored `lazy/metarocq-config` with absolute `-R` lines
to `../Rocq4All-v7/{utils,common,pcuic,template-rocq,template-pcuic,export,
safechecker}/theories`, `_RocqProject` = that + `_RocqProject.in` without
its relative MetaRocq lines; `make -f Makefile.rocq -j8`: 3:49 wall, 2.78 GB
max RSS, exit 0.  (v7's MetaRocq sources equal this branch's; only
`lazy/theories` differ — v7 is at fix 1, 564610c4d, this branch is not.)
Pipeline: `make -C pipeline RFLAGS="<the same -R lines, plus
-R $PWD/lazy/theories MetaRocq.Lazy -R $PWD/lazy/il2 IL2>"
OCAMLPATH=../Rocq4All-v7/template-rocq:$OCAMLPATH`: extraction + compile
65 s, 2.26 GB max RSS.

### Acceptance

`make -C pipeline test` (= `sh run_tests.sh` on the built pipeline):
**0 failures** for `R4A_ENGINE=` (old, 12.1 s), `lazy` (11.9 s), `eager`
(13.0 s); the three outputs with timings/RSS stripped are identical.

Timings (`checker.exe --engine=E`, wall s and max RSS MB by
`/usr/bin/time`, median of 5, the 30 runs interleaved per rep; "before" =
the same binary with `OCAMLRUNPARAM=` set, i.e. OCaml's defaults, exactly
the pre-KP shell; load average 10.6–11.3 on 32 threads):

| input | flags | old before / after | lazy before / after | eager before / after | max RSS MB before / after |
|---|---|---|---|---|---|
| synthetic_2000 | --sprop, ACCEPT | 2.35 / 2.13 | 2.30 / 2.12 | 2.29 / 2.12 | 324 / 592 |
| stdlib_nat | --prop, REJECT | 0.78 / 0.70 | 0.47 / 0.41 | 0.47 / 0.41 | 40–41 / 211–266 |

So 7–13 % faster end to end; the cost is the 256 MB nursery in RSS (the
pages the run touches), as in Rocq itself.  The pipeline's tests convert
rarely (WP-V7 §5), so the gain is mostly the import/check, not the engine.

Bench smoke check (`harness run mul100 SIDE 9`, this branch, i.e. without
fix 1's linear closure, so the load is still quadratic): total / load / run
ms, ROCQGC=0 vs default:
vlazy 1127 / 1110 / 17.7 → 339 / 327 / 10.9; veager 1123 / 1107 / 17.2 →
341 / 331 / 10.6.  The run phase moves as the report predicts (§5.1:
16.1 → 7.9 on the int build with fix 1).  The KP baseline under the new
default is step 0b, on the merged base (not done here).

### Not done (waits for the merged base: fix 1 + decl closure)

Step 0b (baseline + unary ratio) and item 1 (names at load).
