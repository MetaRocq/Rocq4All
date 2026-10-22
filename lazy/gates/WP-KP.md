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

## Branch A, step 0: merge of the base

`git merge lv-V67` (b246fed96: V7 + V6a + fixes 1, 2, 2b, 2c, 3 + lv-V7-decl's
declared-types closure) into `lv-KP-A`: merge commit 914ea8446.  Only
conflict: the generated `lazy/bench/_build/harness` (taken from lv-V67,
then regenerated).  `lazy/` rebuilt (incremental, 3:16, 2.77 GB), pipeline
rebuilt; `make -C pipeline test`: 0 failures for old, lazy, eager, verdicts
identical (timings stripped).  `Print Assumptions` (probe over lazy/ +
pipeline/Driver.v): `unified_main_bounded_sound`,
`template_direct_verdict_lazy`, `_eager`: 36 each, the WP-V7 §2 list by
name; `run_checker_{sprop,prop}{,_lazy,_eager}`: 41 each (the 40 +
`Driver.infinite_fuel`).  Bench: `make -C lazy/bench coq` (metarocq-config
→ ../Rocq4All-v7's MetaRocq, 4:29): `extracted/` byte-identical to
lv-V67's; harness rebuilt (6bdaeca89: only the binary changed, item 0's
GC default).

## Branch A, step 0b: baseline on the merged base, and the unary question

Rows: the report's five + mul30, fold10_delta, map200, A2_fin_proj,
E2_tauto, D_pfilter; sides vlazy, veager; ROCQGC default (Rocq's policy).
Int = `_build/harness` at 6bdaeca89; unary = `make -C lazy/bench unary`
(`BenchExtractUnary.v`, the pipeline's representation of nat/positive/N/Z,
cyclic fuel), the same tree.  Single runs (`./run.sh … 1 300 "vlazy
veager"`): `lazy/bench/results/kp-0b-int.tsv`, `kp-0b-unary.tsv` (the
header's "8 dirty" are item 1 sources being edited, not in the binaries,
which were copied before);
load average 7.3–9.4 (32 threads, shared).  ms, total / load / run:

| row | side | int | unary | run unary/int |
|---|---|---|---|---|
| mul100 | vlazy | 17.4 / 7.9 / 9.5 | 21.3 / 10.9 / 10.5 | 1.10 |
| mul100 | veager | 17.2 / 8.1 / 9.1 | 17.5 / 8.3 / 9.2 | 1.01 |
| fact8 | vlazy | 82.7 / 35.7 / 47.0 | 85.4 / 37.3 / 48.1 | 1.02 |
| fact8 | veager | 78.0 / 34.2 / 43.7 | 95.3 / 45.4 / 49.9 | 1.14 |
| church_exp | vlazy | 54.7 / 20.1 / 34.6 | 46.8 / 16.1 / 30.6 | 0.89 |
| church_exp | veager | 35.7 / 13.8 / 21.9 | 42.4 / 16.3 / 26.1 | 1.20 |
| shared_let | vlazy | 42.9 / 19.8 / 23.1 | 41.7 / 18.8 / 22.9 | 0.99 |
| shared_let | veager | 38.2 / 16.7 / 21.4 | 41.9 / 18.8 / 23.1 | 1.08 |
| A1_fin_proofs | vlazy | 22.0 / 7.2 / 14.8 | 27.9 / 7.1 / 20.9 | 1.41 |
| A1_fin_proofs | veager | 20.7 / 7.0 / 13.7 | 28.0 / 6.8 / 21.1 | 1.54 |
| mul30 | vlazy | 1.61 / 0.79 / 0.82 | 1.70 / 0.85 / 0.86 | 1.04 |
| mul30 | veager | 1.61 / 0.79 / 0.82 | 1.74 / 0.87 / 0.86 | 1.06 |
| fold10_delta | vlazy | 0.25 / 0.15 / 0.09 | 0.43 / 0.24 / 0.18 | 1.92 |
| fold10_delta | veager | 0.23 / 0.15 / 0.08 | 0.30 / 0.19 / 0.11 | 1.33 |
| map200 | vlazy | 19.9 / 7.1 / 12.8 | 22.9 / 7.1 / 15.8 | 1.23 |
| map200 | veager | 19.7 / 7.3 / 12.4 | 22.3 / 7.1 / 15.2 | 1.23 |
| A2_fin_proj | vlazy | 5.47 / 1.56 / 3.91 | 7.24 / 1.64 / 5.60 | 1.43 |
| A2_fin_proj | veager | 8.44 / 2.43 / 6.01 | 7.11 / 1.57 / 5.54 | 0.92 (noise, see below) |
| E2_tauto | vlazy | 0.69 / 0.27 / 0.42 | 1.11 / 0.32 / 0.78 | 1.87 |
| E2_tauto | veager | 0.66 / 0.25 / 0.41 | 1.15 / 0.34 / 0.80 | 1.97 |
| D_pfilter | vlazy | 5.73 / 0.46 / 5.27 | 11.6 / 0.71 / 10.9 | 2.07 |
| D_pfilter | veager | 5.12 / 0.48 / 4.65 | 10.4 / 0.51 / 9.90 | 2.13 |

The rows over 1.3x confirmed by medians of 7 (`results/kp-0b-confirm7.txt`),
run phase int → unary: D_pfilter 5.20 → 10.95 (2.11x) / 4.80 → 10.31
(2.15x); E2_tauto 0.435 → 0.790 (1.82x) / 0.425 → 0.785 (1.85x);
A2_fin_proj 3.88 → 5.80 (1.50x) / 3.76 → 5.64 (1.50x); A1_fin_proofs
15.2 → 20.8 (1.36x) / 13.9 → 21.6 (1.56x); fold10_delta ≈1.0x / 1.28x
(sub-ms).  The load is unary-insensitive (within noise).  The numeral rows
(mul, fact8, church_exp, shared_let) are 1.0–1.2x.

**Verdict on item 6:** the trigger (≥ 1.3x on a row) is met, on the
type-heavy rows (A1, A2, D_pfilter, E2_tauto): the pipeline's unary `nat`
(F5: `Nat.leb ng g` in `atom_view`/`vhead_val`, `Pos.of_succ_nat` per
`gget`/`arr_get`) costs up to 2.1x of the run there.  **Coordinator's
decision (2026-10-22):** binary indices (WP-V7 step 7, `lv-V7-gidx-wip`)
will run as its own WP AFTER KP's integration (item 7): it touches
LazyIndex/LazyFront's tables (item 1) and C's instance/il2 edits, so doing
it now would conflict three ways.  KP's yardstick stays the int bench.

## Branch A, item 1: kernel names at load

Commits **bbbeaa4df** (sources), **edfd16746** (bench regenerated, harness
`profload`), and this section with `results/kp-item1-*`.

### Design as built (and deviations from the plan)

The plan's diagnosis (F3) holds, but the order change alone did not move
the load: ident-first `kername` order (the plan's 1a as written: an
`OrderedType` `compare_cont (ident) (modpath)`, built and measured first)
gave load 0.94–1.23x of base (`perf`: the cost is not the tree descent
but the SUCCESSFUL equality tests at the end of each lookup, which walk
the whole name, two to three times per lookup: the tree's last compare,
then `Kername.eqb` = `compare = Eq` in the bucket, through
`reflect_prod`/`compare_cont`).  What was built instead:

- **1a′ (LazyIndex.v)**: `index`/`aset` are `IdentMap` trees (Kernames'
  `FMapAVL` over `StringOT`) keyed by the IDENT of the key hint
  (`snd (key x)`); the module path is left to the bucket's full
  equality, which walks it anyway.  Collisions (`VectorDef.t`/`Fin.t`)
  only lengthen a bucket (the key was already a hint).
  `idx_empty`/`aset_empty` replace `EnvMap.empty` (LazyFront.v ×2,
  LazyFrontFacts.v, ValueEngine.v).  Lemma statements unchanged except
  `bucket_add`/`bucket_fill`/`bfind_filter`, which now speak of
  `snd (key _)` (internal); new: `imap_find_add`, `aset_mem_empty`.
  Deviation: "ident-first ORDER" → "ident KEY"; justified by the
  measurement above.
- **1a″ (LazyFront.v §2, §5)**: direct name equalities `eqb_dirpath`,
  `eqb_modpath`, `eqb_kn` (ident first, then the module path string by
  string with `String.eqb`), `eqb_ind` (index first), used by
  `eqb_latom` (AConst, AInd), `eq_ctor` (constructor index first),
  `eq_ind` (flag first), `eq_proj` (arg, npars, then `eqb_ind`).  Same
  functions extensionally; `_iff` lemmas in LazyFrontFacts.v
  (`string_eqb_iff`, `eqb_dirpath_iff`, `eqb_modpath_iff`, `eqb_kn_iff`,
  `eqb_ind_iff`; `eqb_latom_iff`, `eq_ctor_iff`, `eq_ind_iff`,
  `eq_proj_iff` re-proved, statements unchanged).  Not in the plan; the
  pure analogue of the kernel's `KerName.equal` testing the cheap part
  first.
- **1b (LazyFront.v §5)**: `st_leaves`/`st_fold`, `fold_left st_leaf` with
  a one-entry memo per kind (last constructor, last inductive): a leaf
  equal to the memo is skipped (`st_leaf` of a member is the identity).
  `LazyFrontFacts.st_fold_eq : st_fold ls S = fold_left st_leaf ls S`
  (via `st_leaves_eq` under `memo_ok`: the memo entries are members, kept
  by `st_leaf`'s monotonicity); `closure_step`/`closure` use `st_fold`;
  proofs: `closure_step_eq` and the four `unfold closure` sites (Facts,
  Ok, Total ×2) add `rewrite st_fold_eq`.  The plan's (i) (skip `Lind`
  after a `Lctor` hit) was not done: it needs a pairing invariant over
  `leaves_acc` (a term induction); the memo catches the same runs
  (`Lctor S; Lind nat; Lctor S; …`) without it.
- **1c (LazyFront.v §5, §8; VGInject.v, ValueInject.v)**: `lindex` (the
  five indexes of the lists), `lindex_of`, `ix_has`; `lazy_prog` gains
  `lp_ix : lindex` and `lp_ix_eq : lp_ix = lindex_of lp_lists` (erased;
  `eq_refl` in `mk_lazy_prog` and `LazyFrontFacts.prog_of`, as
  `vp_G_eq` in vprog).  `memb_at P0 k l` tests through `lp_ix P0`
  (takes the program, was the lists); `memb_at_lists` is the old scan;
  `memb_at_eq : memb_at P0 k l = memb_at_lists (lp_lists P0) k l`;
  `memb_at_sound P0 k l : memb_at P0 k l = true -> L_at (tbl_mem
  (lp_lists P0)) k l` (same conclusion as before at `Ls := lp_lists P0`);
  `vinject` calls `memb_at (vp_P P)`; `vinject_inv` unchanged.
  Deviation: indexes rather than the lstate's sets (the sets would need
  the closure invariant at every use; the indexes are pinned by
  `lp_ix_eq` and `LazyFrontFacts.ix_has_of : ix_has key eqa (idx_of key l)
  x = existsb (eqa x) l`).  Cost: one more `idx_of` per list at load
  (the tables build their own; sharing them would change `lazy_tables`'
  unfolding in the proofs; not measurable on the rows).

For the integrator (branch C, per the coordinator's note): C's `memb0_at`
(VGDecl.v, ValueDecl.v) can stay on the lists or use the same pattern:
`LazyFront.ix_has` + `LazyFrontFacts.ix_has_of` (above) + `memb_at_eq`
(VGInject.v/ValueInject.v).  C's cache name map (EnvMap in
ValueDeclCache.v) can move to `LazyIndex.index`/`aset` (IdentMap-keyed)
with `LazyIndex.idx_find_of` (`idx_find key eqa (idx_of key l) x = if
existsb (eqa x) l then Some (index_of eqa x l) else None`),
`aset_mem_add`, `imap_find_add`.  C's one-word change at
LazyFrontFacts.v (`mr_shape` in a `cbn` list, fo_mr_shape) is in a part
this branch did not edit.  `lazy_prog`'s two new fields are appended
after `lp_ok` (no positional change for the others).

### Acceptance

- `make lazy` (all of lazy/, -j8): exit 0; no `Admitted`/axiom added.
- `Print Assumptions` (probe over lazy/ + pipeline/Driver.v): byte-identical
  to the merged base: `unified_main_bounded_sound`,
  `template_direct_verdict_lazy/_eager` 36 (WP-V7 §2's list);
  `run_checker_{sprop,prop}{,_lazy,_eager}` 41.
- `make -C pipeline test`: 0 failures for old, lazy, eager; outputs with
  timings stripped identical to each other and to the merged base's.
- Verdicts: every row × {vlazy, veager} (106 pairs, single runs, timeout
  120 s; `results/kp-item1-allrows-{base,after}.tsv`): identical (88 true,
  10 false, 7 none, 1 timeout on both sides).  `ffix.tsv`'s rows included.
- Load (medians of 9, interleaved per row, load average 5.4–5.9;
  `results/kp-item1-ab.tsv`), ms, base (6bdaeca89) → item 1:

| row | vlazy load | veager load | ratio | plan target | vlazy run | veager run |
|---|---|---|---|---|---|---|
| mul100 | 8.54 → 3.50 | 8.49 → 3.49 | 0.41 | ≤ 4 ✓ | 9.71 → 8.63 | 8.73 → 8.64 |
| fact8 | 35.2 → 14.8 | 36.4 → 15.0 | 0.41–0.42 | ≤ 16 ✓ | 43.9 → 43.0 | 42.6 → 40.4 |
| church_exp | 13.3 → 5.80 | 14.0 → 5.85 | 0.42–0.44 | ≤ 7.5 ✓ | 26.4 → 25.8 | 22.2 → 22.4 |
| shared_let | 16.7 → 7.77 | 16.7 → 7.17 | 0.43–0.47 | ≤ 8 ✓ | 21.9 → 20.4 | 20.9 → 19.8 |
| A1_fin_proofs | 5.93 → 4.37 | 5.95 → 3.88 | 0.65–0.74 | ≤ 3 ✗ | 15.1 → 14.0 | 14.1 → 14.0 |
| mul30 | 0.83 → 0.36 | 0.77 → 0.35 | 0.43–0.45 | | 0.77 → 0.80 | 0.75 → 0.80 |
| map200 | 6.93 → 4.60 | 7.00 → 4.62 | 0.66 | | 12.6 → 11.0 | 12.4 → 11.2 |
| A2_fin_proj | 1.49 → 1.03 | 1.52 → 1.02 | 0.67–0.69 | | 3.83 → 3.68 | 3.67 → 3.64 |
| E2_tauto | 0.244 → 0.238 | 0.251 → 0.227 | 0.90–0.98 | | 0.41 → 0.42 | 0.42 → 0.43 |
| D_pfilter | 0.456 → 0.374 | 0.433 → 0.352 | 0.81–0.82 | | 5.23 → 5.18 | 4.71 → 4.81 |
| fold10_delta | 0.138 → 0.088 | 0.135 → 0.091 | 0.64–0.67 | | 0.086 → 0.083 | 0.079 → 0.082 |

  Steps (vlazy load, mul100 / fact8 / A1): base 8.5 / 35.2 / 5.9;
  ident-first order + 1c 9.4 / 39.5 / 6.0 (no gain, see above); ident key
  4.6 / 19.7 / 4.3; + direct equalities 3.9 / 16.4 / 4.3; + memo 3.5 /
  14.8 / 4.4 (`ab_i1ac`/`ab_i1b`/`ab_i1d` runs, same protocol, not
  committed; the last two are columns of kp-item1-ab.tsv).
- Load-phase profile after item 1 (`harness profload ROW vlazy N`,
  perf, self): name equality (`Bytestring.eq`/`cmp`, `eqb_dirpath`,
  `eq_ctor`, `Kernames.*`) 50 % (fact8), 48 % (mul100), 36 % (A1): the
  plan's "≤ 25 %" is NOT met.  What remains is one successful full-name
  walk per lookup (strings are Rocq bytestrings; the kernel's names are
  hash-consed and compared by `==`, unavailable here without a
  directive).  Per `S` of a numeral the load still does four lookups:
  the memoised fold's test, the closure's seen-test of the `AInd nat`
  kid (`leaf_inds`), and `tb_ctor` in the translation TWICE.
- **Finding for B/C (not this branch's files): the goal is translated
  twice at load.**  `VGInstance.vload` builds the program with
  `reduce_front` (whose `mk_lazy_prog` translates the goal into
  `lp_code`, lazy policy, used by `lazy_checks`' `iscoped` and the
  term-level engine) and then translates each side again (`vcode`, for
  the value thunks).  `LazyFront.tr` is 41 % of fact8's and A1's load
  inclusive, `tb_ctor` 26–28 %.  Translating once (e.g. `lazy_checks`
  on the value path's codes, or `vcode` reusing `lp_code`'s subterms)
  would remove about a quarter of the load; A1's ≤ 3 ms likely needs it.
