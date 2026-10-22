# WP-KP packet (kernel parity of the verified value engine)

Plan: `WP-KP-plan.md` (1d52a545c).  Sections per branch; item 7
(integration) adds the global table, the attribution and FINAL.md.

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
- **Finding for B/C (not this branch's files; done on lv-INT by 7bca02285,
  integration part 1): the goal is translated
  twice at load.**  `VGInstance.vload` builds the program with
  `reduce_front` (whose `mk_lazy_prog` translates the goal into
  `lp_code`, lazy policy, used by `lazy_checks`' `iscoped` and the
  term-level engine) and then translates each side again (`vcode`, for
  the value thunks).  `LazyFront.tr` is 41 % of fact8's and A1's load
  inclusive, `tb_ctor` 26–28 %.  Translating once (e.g. `lazy_checks`
  on the value path's codes, or `vcode` reusing `lp_code`'s subterms)
  would remove about a quarter of the load; A1's ≤ 3 ms likely needs it.

## Branch B (`lv-KP-B`): item 2 (spec v6.15, driver, proofs), item 3b

Executor: Opus, 2026-10-22.  Base: lv-KP @ 1d52a545c (= lv-V67 @
20d8ae3ea + plan).  **This is not the plan's merged base**: fix 1 (lv-V7-front),
fix 2b/2c and lv-V7-decl are not in it.  C's instance (lv-KP-C 92e593051 step 1,
297494558 step 2) is merged in, so the branch builds end to end.

### Commits

| commit | content |
|---|---|
| 596392e61 | ValueSpec v6.15: the `dref` type (Part A), `lookup`/`decl_of`/`tele`/`dinject` (VALUE_OPS), nine clauses (VALUE_ENGINE), prose (header v6.15, Part C 13) |
| a81cfa0af | driver (ValueDriverBlock) on the declaration views; proofs (Sound, SoundA/B/C/E/F, Verdict, CompleteB/C/C2/C3) |
| acbca53ad, 5a8594b51 | merges of C's instance (step 1, step 2) |
| b482c8ee8 | item 3b: the views computed once in `veqwhnf` and passed to `vrigid`/`vneutral`/`vreject`; `vcompare` views `A'` once |
| 506ed788d | open item 1: cold callers read the inductive through `L.lookup` (`vinductive`) |
| 3d1e57bc9 | open item 2: `HConst` neutral starts the frame walk at `L.head P w1` |
| 49a191c9e | bench: `BenchAll.vb_run_lazy/eager` follow the block's signature |

### Spec v6.15 as built (ValueSpec.v; equations only, `holds`/`decode` untouched)

- Part A (outside the module types, so instances do not redeclare it):
  `dref value := DCtor w | DInd w | DRec w | DConstTy w | DProjTy w p`,
  `head_name`, `hkey := KConst c | KInd i | KCtor i k`, `vhead_key`,
  `decl_term` (a let's body, otherwise the assumption's type).
- VALUE_OPS, after `head`: `lookup : prog -> kername -> option global_decl`,
  `decl_of : prog -> value -> option (nat * global_decl)`,
  `tele : prog -> dref value -> option context`,
  `dinject : prog -> dref value -> nat -> nat -> list value -> option value`.
- VALUE_ENGINE clauses: `lookup_eq`, `decl_of_eq`, `decl_handle`,
  `tele_ctor`, `tele_ind`, `tele_rec`, `dinject_tele`, `dinject_const`,
  `dinject_proj`.

Where it differs from the plan text (decided here, all in the
instance's favour, none weaker for the driver):
1. `tele_*` are equations (`tele P (DInd w) = option_map … (template_inductive declarations i)`),
   not iffs: they are easier to rewrite with and to prove.
2. `dinject_const`/`dinject_proj` take `ctx_ok P Γ` (without it, `declarations`
   is not tied to `P`).
3. `decl_handle` concludes that the keys are equal (`vhead_key h = Some k -> vhead_key h' = Some k' -> k = k'`),
   with `hkey` holding only the name and constructor index, not the universe
   instance.  The driver still compares instances separately (as `convert_instances`
   after `eq_ind`), so the clause needs nothing more.

### Driver as built (ValueDriverBlock.v)

- `vtelescope … tel inj j xs ys`: `inj j d env` replaces the two
  `L.inject` calls; `j` is the entry's index in the telescope the walk
  started from.  `inj_of tel` (= `inject` of `decl_term (nth tel j)`)
  is the cold callers' injector (`vcase_step`/`vcase_frame`, whose `tel`
  parameter now also takes the injector and the start index).
- Hot callers: `vneutral` `HInd` → `L.tele P (DInd w1)` + `L.dinject P (DInd w1)`;
  `HConstruct` → `DCtor w1`; `vcompare` record η → `vdecl_ind A' i`
  (decl_of) + `L.tele/dinject (DRec A')`; `vneutral` `HConst` →
  `L.decl_of P w1` + `L.dinject (DConstTy w1)`; `vframes` `FProj` →
  `vdecl_ind ty' i` + `L.dinject (DProjTy ty' p.(proj_arg))`.
- Head equality by handle first: `vsame w1 w2` (equal handles) short-cuts
  `eqb c c'`, `eqb i i'`, `eqb i i' && k =? k'` and, for two constants,
  `veqwhnf`'s key test (`vkey_same`); on unequal or missing handles the old
  name test decides.  Written as `if vsame … then true else <old test>`, so
  the name comparison is not evaluated on a hit (no strict `orb` in the extraction).
- 3b: `veqwhnf` binds `hK1 := L.view P w1`, `hK2` and passes them;
  `vrigid`/`vneutral` take `(hK1 hK2)` and match on them; `vneutral`
  still re-takes `L.whnf n P w1` (the plug clauses need it), and that weak head
  is `w1` itself by `whnf_fix`; `vreject` takes views.  Per constructor
  layer the views fall from about 10 to about 5 (`vcompare` 1, `vsingleton` 1
  per side, `veqwhnf` 2).
- Proofs: `inj_ok P tel inj j` (the injector agrees with `inject` on the
  entries from `j` on), `inj_of_ok`, `inj_ok_tail/head`, `dinject_ok`
  (by `dinject_tele`), `vsame_key`/`vsame_or`/`vkey_same_eq` (by
  `decl_handle`), `vdecl_ind_eq` (by `decl_of_eq`), `if_true_true`.
  `lv_telescope`, `lc_telescope` and the ind/construct/record soundness
  and completeness lemmas quantify over injectors satisfying `inj_ok`.
  `lv_views`, `lc_neutral` and `lc_rigid` state the comparison at
  `(L.view P w1) (L.view P w2)`.

### Review surface

- `git diff 1d52a545c -- lazy/theories/ValueDriverLazy.v lazy/theories/ValueDriverEager.v safechecker/ pipeline/`
  is empty, so the statements of `template_direct_verdict_lazy/_eager` and
  `unified_main_bounded_sound` are unchanged.
- `gates/repro/v6a_pa.v`: 36 / 36 / 36 axioms; the output is byte-identical to
  the base's (diff empty).  `gates/repro/v6a_run.v` passes, with byte-identical output.
- No `Admitted` and no new `Axiom` outside ValueSpec.v's module type.  No
  extraction directive changed.  Fuel is unchanged: the new functions consume
  none.
- Not checked here: checker 40 and `run_checker_*` 41 (pipeline/), and
  `make -C pipeline test`.  The pipeline needs its own MetaRocq build, and
  B changed no safechecker or pipeline file.  Item 7 runs both.

### Measurements (int bench, `ROCQGC=1`, `harness run ROW SIDE 5`, medians, single session, load average 8–12)

**Superseded** (historical only): this branch lacked fix 1 / fix 2b / lv-V7-decl and A's item 1, so
its load column (e.g. fact8 ≈ 5300 ms) is the old front end's.  The current numbers are integration
part 2's §4 table (below) and the review section at the end of this file.

The base has neither fix 1 nor fix 2b, so the load column is the old front
end (around 330 ms on mul100); only the run column measures B.  church_exp
`vlazy` times out (more than 60–120 s) both before and after; this is pre-existing.

| row | side | run before (1d52a545c) | run after item 2 (+C step 2) | run after 3b | load (all) | MB/run before → after 3b |
|---|---|---|---|---|---|---|
| mul100 | vlazy | 11.8 | 9.6 | 10.5 | 330–340 | 2335 → 2323 |
| mul100 | veager | 10.9 | 9.3 | 11.5* | 330–364 | 2334 → 2323 |
| fact8 | vlazy | 51.1 | 36.2 | 30.6 | ~5300 | 37396 → 37348 |
| fact8 | veager | 47.8 | 31.5 | 29.1 | ~5200 | 37392 → 37347 |
| church_exp | veager | 23.1 | 17.2 | 17.3 | ~880 | 6238 → 6221 |
| shared_let | vlazy | 39.5 | 17.4 | 17.1 | ~1270 | 9253 → 9229 |
| shared_let | veager | 39.5 | 17.5 | 16.3 | ~1300 | 9245 → 9223 |
| A1_fin_proofs | vlazy | 0.06 (verdict none) | 0.07 (none) | 0.06 (none) | 11.5 | 38.7 |

`*` noise.  Three interleaved runs of mul100 vlazy (9 reps each), run column:
before 12.7 / 11.5 / 12.1, after item 2 10.4 / 10.3 / 10.4, after 3b
11.1 / 10.3 / 11.3.  So 3b is not measurable on mul100 at this load; on
fact8 it gives 36 → 31.  Verdicts are unchanged on every row (A1 answers
`none` before and after).  The plan's absolute targets (§4) are not
comparable on this base: re-measure in item 7 after fixes 1/2b.

### Open items, second pass (2026-10-22, Opus)

1. **Done (506ed788d).** `vinductive P i := let* d := L.lookup P (inductive_mind i) in …`
   (the body of `template_inductive` over `L.lookup`) replaces
   `template_inductive declarations` in `vcase_step`, `vcase_frame`,
   `vsingleton`, `vplain_frame` and `vframe_lets_ok`.  The last two (and
   `vplain`) now take the lookup as an argument `ind`; the proofs' term-level
   predicates are the same functions at `template_inductive declarations`
   (a mechanical rename), and the driver's ones are rewritten to them where
   the computation is unfolded (`vplain_ind`, `vframes_lets_ok_ind`,
   `vinductive_eq` by `lookup_eq`; SoundA/D/E/F, CompleteB/C2).
   Consequence: the block no longer uses the section's `declarations`, so
   `vreduce … vargs`, `vcase_step`, `vcase_frame` lost that argument
   (`vcompare universes oracle P …`; `vreject P …`).  `value_compare`'s
   signature is unchanged, so are ValueDriverLazy/Eager (diff empty).
   `lazy/bench/BenchAll.v` calls `BL.vcompare`/`BE.vcompare` directly and
   follows (49a191c9e).
2. **Done (3d1e57bc9), differently from the request.** `dinject_const`
   gives the constant's TYPE (already used for `ty`); no v6.15 clause
   gives a cached value of `tConst c u` itself.  The current value is now
   the view's head value `L.head P w1`, as for fixpoints and cofixpoints
   (kernel: the `FFlex (ConstKey _)` fconstr itself).  No spec change:
   `view_holds` holds `head P w1` at the hole term, which is `tConst c u`
   by `head_of`'s `ho_const` (new `view_of_rigid_held`, SoundC).  The
   earlier note ("needs a head clause for constants") was wrong.
   Instance cost: `vhead_val` of a constant atom is `Taccu (TAid g) []`.
3. **Not done: needs a spec change (stopped, per the rules).**
   `dinject_proj` likewise gives a projection's TYPE (used in `vframes`
   `FProj` for `pty`).  `vprojs` (record η) and `vframes`' `cur'` need the
   projection's VALUE, `inject P d [v] (tProj p (tRel 0))`; no v6.15
   operation yields it (`plug` needs the frames of a view, `apply` a
   function value).  What it would take: a v6.16 operation, e.g.
   `vproj : prog -> projection -> value -> option value` with
   `vproj_eq : ctx_ok P Γ -> vproj P p v = inject P d [v] (tProj p (tRel 0))`
   for every `d` (the instance: the projection's code cached per atom,
   depth-irrelevant by `icode_depth_irrel`; kernel: `eta_expand_ind_stack`
   / `Zproj` build the projection on the fconstr without translation).
   Driver side then: `vprojs` and `FProj`'s `cur'` call it; proofs rewrite
   `vproj_eq` where they now destruct `L.inject … (tProj …)`.

Checks: full `lazy/` build green; `gates/repro/v6a_pa.v` 36 / 36 / 36,
output identical after each commit (and the three lists identical to each
other); `gates/repro/v6a_run.v` passes; no `Admitted`, no new `Axiom`; fuel
unchanged; no extraction directive changed.

Measurements (int bench, `harness run ROW SIDE 5`, run column, medians,
ms; one interleaved session, load average 5–6; before = 5888cff79 re-extracted,
after = 3d1e57bc9):

| row | side | ROCQGC unset before → after | ROCQGC=1 before → after |
|---|---|---|---|
| mul100 | vlazy | 16.9 → 17.7 | 9.19 → 9.33 |
| mul100 | veager | 17.2 → 17.7 | 9.24 → 9.45 |
| fact8 | vlazy | 107.4 → 95.7 | 30.2 → 29.1 |
| fact8 | veager | 103.4 → 98.8 | 26.5 → 27.4 |
| church_exp | veager | 47.0 → 52.5 | 16.5 → 16.7 |
| shared_let | vlazy | 48.2 → 47.2 | 15.5 → 15.1 |
| shared_let | veager | 39.3 → 40.3 | 14.6 → 14.7 |
| A1_fin_proofs | vlazy | 0.063 → 0.081 (none) | 0.061 → 0.059 (none) |
| A1_fin_proofs | veager | 0.024 → 0.022 (none) | 0.020 → 0.022 (none) |
| A2_fin_proj | vlazy | 0.096 → 0.092 (none) | 0.094 → 0.091 (none) |
| A2_fin_proj | veager | 0.021 → 0.027 (none) | 0.023 → 0.020 (none) |

Within noise everywhere (as expected: cold paths, and one `inject` per
constant neutral); verdicts unchanged (church_exp `vlazy` still times out,
not run).  A1/A2 answer `none` on both sides before and after, so their
run column measures no comparison.

### Open items for B, first pass (superseded where marked above)

1. Cold callers (`vcase_step`, `vcase_frame`, `vsingleton`, `vplain_frame`,
   `vframe_lets_ok`) still read `template_inductive declarations` and do not
   use `vinductive` via `L.lookup`.  They run only on case frames, irrelevant
   case heads and singleton steps.  The switch would touch SoundD/E/F and
   CompleteC2/C3 (`case_view` and friends) for little run-time gain.  `lookup`
   stays in the spec, where C implements it, and the switch can follow if a
   profile shows `template_lookup` from these sites.
2. `vneutral` `HConst` still builds `cur := L.inject P #|Γv| [] (tConst c u)`.
   Plan F2 counts it; `L.head P w1` would avoid it but needs a head clause
   for constants (`head_holds`-like); not planned.
3. `vprojs` (record η) still injects `tProj p (tRel 0)` once per projection
   and side.
4. Item 7 (integration) is not B's step yet.  To do: rebase/merge onto the
   assembled base (fix 1, fix 2b/2c, lv-V7-decl), re-extract
   (`make -C lazy/bench coq`; `./build_harness.sh`; `make -C pipeline`), run
   the §4 table, checker 40 / `run_checker_*` 41, and `make -C pipeline test`.
   Expected conflicts: none in B's files (A and C own the others).

### Build notes

`lazy/metarocq-config` (git-ignored) points at `../Rocq4All-v7`'s built
MetaRocq with absolute `-R` lines; `_RocqProject` = that plus
`_RocqProject.in` without its relative lines.  A full `lazy/` build takes 2:15
(-j8).  Bench: `lazy/bench/metarocq-config` is the same file; `make coq
OCAMLPATH=…/Rocq4All-v7/template-rocq:$OCAMLPATH` (3–4.5 min), then
`./build_harness.sh`, then `ulimit -s unlimited` before running the harness.
Watch out: `git checkout -- lazy/bench` resets the tracked `_RocqProject`;
`touch metarocq-config` before the next `make coq`.  The regenerated
`extracted/` and `_build/` were not committed: item 7 regenerates them on the
final base.

## Branch C (lv-KP-C): item 2 instance side, 3a, 4, 5 (measured only)

Executor: Opus, 2026-10-22.  Branch `lv-KP-C`, from lv-KP (1d52a545c), fast-forwarded to
B's spec commit 596392e61 (ValueSpec v6.15).  Switch plazy-dev; MetaRocq `.vo` read-only from
`../Rocq4All-v7` (git-ignored `lazy/metarocq-config`, WP-V6a §9 recipe).  Nothing pushed.

### Commits

| commit | content |
|---|---|
| 92e593051 | item 2 instance, step 1: `VGDecl.v`/`ValueDecl.v` (handles, the four operations computed on demand, the nine clauses); `LazyValueM`/`EagerValueM` export them; both ascriptions check (sent to B at once: B's build was blocked on it) |
| 297494558 | item 2 instance, step 2: `ValueDeclCache.v` (the cache built at load), `vp_dc`/`vp_dc_eq` in both `vprog`s, VGDecl/ValueDecl read the cache |
| d1e9249ed | item 3a: `tblock_pars` without a spine walk at `np = 0` (il2) |
| aea5db3b7 | item 4: `mreadings.mr_shape` (il2), threshold measured after item 2 |
| (this) | packet section, results `kp-c*.tsv` |

### Design as built (item 2, instance side)

- **Handle** (`VGDecl.vhandle`): the table entry a value's head was built from, read along
  `VGView.vspine`'s own path (through `TAclos`/`TAapp`/`TAproj`/relevant `TAswitch`/`TAfix`, the same
  `fix_rel_ok`/`frozen` tests): `HdCtor r` for `Tblock r` / `Taccu (TActor r)`, `HdAtom g` for
  `Taccu (TAid g)` with `g < ng` a constant or inductive atom.  `vhandle_spine`: the view's head is
  `hhead` of the handle (`HConstruct (tb_ctor_of T r)`, `HConst`/`HInd` of `tb_atom_of T g`), and a
  value without a handle has a head without a name.  Number exported by `decl_of`: `2r` / `2g+1`
  (`hnum_inj`).  `decl_handle` follows: equal numbers, equal handles, equal heads, equal keys.
  Kernel: the key inside the `fconstr`; il2: `Tblock r`, `TAid g`.
- **Cache** (`ValueDeclCache.v`, shared by both instances): `dc_build decls P0 susp` = per
  constructor entry (`seq 0 #|l_ctors|`) and per atom (`seq 0 ng`) one `Thunk.delay` of
  `mk_entry` (arrays `arr_of`), plus an `EnvMap` from the loaded names (constants, inductives of
  `l_atoms`/`l_inds`) to a `Thunk.delay` of `template_lookup`.  Nothing is forced at load (cost
  O(#ctors + ng) allocations + O(k log k) name inserts).  An entry: the declaration
  (`template_lookup` of the head's name), the constructor / inductive telescope and the record
  telescope (first constructor) each with the codes of its positions, a constant's type code, the
  projection types' codes.  Kernel: `Table.lookup` memoised per environment; declared types are
  `mk_clos`ed from the stored `constr`.
- **Codes** (`dc_mk`): position `j` of a telescope is translated once, at tables depth 0, at `k = j`
  environment entries, if every leaf is a loaded entry and none is a hypothesis (`memb0`), and
  the code is `iclosed k`, `ifix_ok` — the checks `vinject` runs at every call; the suspension
  of the code in the empty environment is built with the entry and SHARED (`dc_use`: `env = []`
  returns it; forced once per program: the declared type of a constant / the first telescope
  entry).  Otherwise (`#|env| <> k`, or a check failed) `dc_use` runs `vinject` itself.
  `dc_use_mk`: in every case `dc_use P (dc_mk … k t) d env = vinject P d env t`, by
  **`tr_nohyp_agree`** (new, ValueDeclCache §1): a translation whose leaves have no hypothesis
  atom is the same with any two tables that agree off the hypotheses (`tb_at T ng k` for all
  `k`, `ValueDepth.tb_at_agree2`).  It is `ValueDepth.tr_closed_agree` with the leaf premise in
  place of `closedn` + `env_ok` (the spec's `dinject_tele` has no `ctx_ok`, so no `env_ok`
  is available; branch-context let bodies are covered because `leaves_at` lists their leaves).
- **Pinning**: `vprog` gains `vp_dc : dcache` and the erased `vp_dc_eq : vp_dc = dc_build
  vp_decls vp_P (vsusp0 <machine flags> (lp_mr vp_P) vp_fuel vp_G)` (the `vp_Gon` pattern;
  `mkvprog` builds it, `eq_refl`).  `dentry_of_eq`: the read entry is `mk_entry`;
  `dc_lookup_build`: the name map answers `template_lookup`.
- **Operations**: `lookup` = `dc_lookup` (name map, else `template_lookup`); `decl_of` = handle +
  entry's declaration; `tele` (DCtor/DInd/DRec; `None` for DConstTy/DProjTy, unconstrained by the
  spec); `dinject` = `dc_use` of the selected code (`vdcode`: telescope position `j`, or at `j = 0`
  the constant's type / the `p`-th projection type, translated at `k = S ind_npars`, the length
  of the driver's `cur :: pars`).
- **Clauses** (statements = B's ValueSpec v6.15 text, copied into `ValueLazy`/`ValueEager`):
  `lookup_eq`, `decl_of_eq`, `decl_handle`, `tele_ctor`, `tele_ind`, `tele_rec`, `dinject_tele`,
  `dinject_const`, `dinject_proj`; proofs in `VGDecl.v` (`ValueDecl.v` is its copy over the
  eager `Value*` modules, generated by renaming the three module names).

### Item 3a

`ILLazyMachine.tblock_pars np t := match np with 0 => [] | _ => firstn np (snd (spine t)) end`;
`tblock_pars_eq` (the old definition) rewritten at the 6 sites that unfolded it (ILLazySound 4,
ILLazyTerm 2); every other site goes through unchanged.  Kernel: `FConstruct` arguments are an array.

### Item 4 (threshold met; done)

Measured after item 2 (scratch merge of lv-KP-C 297494558 + 3a with lv-KP-B a81cfa0af/5a8594b51,
mul100 vlazy, ROCQGC=1, `perf record --call-graph dwarf`, samples with a `ValueDriverBlock` frame):
`FMapPositive.find` under the `mr_npars`/`mr_arity` closures 4.4 % + the closures' own frames
3.1 % (threshold 4 %).  `ILMachine.mreadings`: `mr_shape : nat -> nat * nat` replaces the two
fields; `mr_npars mr r`/`mr_arity mr r` are notations for its components, so no proof text
changed in il2 except ILLazyMono's counterexample record literal; `eval`'s constructor-spine row
and `Ictor` row read the shape once (`let`).  `lazy_mreadings` (LazyFront.v:384-386) builds it from
the same array.  After: 1.7 % of the run under the shape read (13/748 samples).  Not done:
`iota_br`'s `cr_ind`/`cr_c` (ILRed `readings`, used by the calculus; 1.1 % here).

### Item 5 (measured only; stays deferred)

Same profile after 2+3a+4: `ILLazyMachine.mkthunk*` 1.2 % of the run (self = inclusive within 3
frames); threshold 5 %: not done.

### Measurements (single runs, ROCQGC=1, `ulimit -s unlimited`, machine shared, load 8–11)

Base of this branch is lv-V67 WITHOUT fix 1 (the load columns are the old ones, 0.3–1.3 s); the
run column is the object.  Files: `lazy/bench/results/kp-c.tsv` (C alone: driver unchanged),
`kp-c-post2.tsv` (C 297494558-era + B's driver), `kp-c-post24.tsv` (C aea5db3b7 + B's driver).
Run phase, ms:

| row | C alone (driver old) lazy / eager | + B driver (item 2) | + 3a + 4 |
|---|---|---|---|
| mul30 | 0.83 / 0.80 | 0.61 / 0.57 | 0.61 / 0.53 |
| mul100 | 11.1 / 11.3 | 9.8 / 9.8 | 8.4 / 7.5 |
| shared_let | 40.1 / 37.5 | 43.4 / 40.0 | 40.8 / 37.7 |
| fold10_delta | 0.21 / 0.07 | 0.22 / 0.07 | 0.21 / 0.06 |
| A1_fin_proofs | 0.06 / 0.02 (verdict none, as on lv-V67) | 0.08 / 0.04 | 0.07 / 0.02 |

Verdicts unchanged on all rows.  Run-phase attribution after 2+3a+4 (mul100 vlazy, 748 samples):
`template_lookup`, `template_*_telescope`, `vinject`, `leaves_at`, `trans_at`,
`Kernames.compare`/`eqb`, `Bytestring.cmp`: 0.1 % together (item 2's acceptance ≤ 2 %; before:
28–43 % + names).  The declaration views themselves (`VGDecl.*` inclusive: handle walks, entry reads)
cost 11.8 %; `VGView.vspine` 16.2 % inclusive (B's 3b).

### Assumptions, checks

- `lazy/gates/repro/v6a_pa.v` after each commit: 36 / 36 / 36, output identical before/after
  (byte-identical file).  The checker's 40 and `run_checker_*`'s 41 need the pipeline build
  (not available in this worktree): for B's integration (item 7).
- No `Admitted`, no `Axiom`/`Parameter`; no extraction directive added (`Thunk.delay` is the
  existing `Lazy.t` realisation); no fuel touched.
- il2 diff: `ILLazyMachine.v` (3a + 4), `ILLazySound.v`/`ILLazyTerm.v` (3a proof sites),
  `ILMachine.v`/`ILLazyMono.v` (4).
- Outside C's file list: `LazyFrontFacts.v:749` (one word in a `cbn` list, item 4 ripple: A's
  file, A must keep `mr_shape` there when merging).
- Bench extraction was regenerated only in scratch for the measurements and reverted (B
  re-extracts at integration, item 7).

### Reconciliation notes

- B's spec landed before the instance (596392e61); no placeholder spec was needed.
- Item 1c (A: `memb_at` over sets): `VGDecl.memb0_at` relates the cache's load-time `memb0`
  (lists) to `memb_at`; if A changes `memb_at`'s representation, `memb0_at` (and its
  `ValueDecl` copy) must be re-proved from A's `memb_at`/`aset_mem` lemma (or `memb0` switched to
  A's sets).  The cache's name map is an `EnvMap`; A's `IMap` (item 1a) can replace it with
  the same lemma (`dc_names_of_spec`).
- On B's merge of C: `vprog`'s two new fields only appear through `mkvprog`; the driver files
  are untouched by C.

### Open

- Item 4's `cr_shape` for `iota_br` (ILRed readings) not done (1.1 %).
- The declaration views' own cost (11.8 % of mul100's run): `vsame` reads `decl_of` on both sides
  at each head comparison (an entry read each); a handle-only operation would save the entry
  reads but is a spec change; not proposed.

## Integration, part 1 (`lv-INT`): C and B on lv-V67 (item 7)

Executor: Opus, 2026-10-22.  Worktree `../Rocq4All-v7`, switch plazy-dev, `-j8`.  Nothing pushed.

### Commits

| commit | content |
|---|---|
| efcf52bcc | merge of lv-KP-C (b2a4a9669) into lv-V67 (ac36bf976): no textual conflict; `LazyFrontFacts.v`'s `cbn` list keeps C's `mr_shape` on top of the declared-types closure |
| 3f4572774 | merge of lv-KP-B (0eb42513a): conflicts in `ValueDriverCompleteB.v` (`lc_level_walk`) and `ValueDriverSoundC.v` (`vneutral_level_sound`): lv-V67's HLevel fix (frame walk from `L.head P w1`, no `cur`/inject hypothesis, WP-V7 §14) kept, with B's `vframes` signature (no `declarations` argument); `WP-KP.md` add/add (B's section, then C's).  `ValueDriverBlock.v`, `CompleteC3`, `Verdict` merged cleanly (B's `HConst` and lv-V67's `HLevel` both start at `L.head P w1`; `view_of_level_held` and B's `view_of_rigid_held` coexist).  ValueSpec.v: B's v6.15 (lv-V67 had not touched it since the common base) |
| 330d31f91 | bench extraction and harness regenerated (new: `VGDecl`, `ValueDecl`, `ValueDeclCache`) |
| 2496f3f05 | `results/kp-int-rocqgc.tsv` (table below) |
| 7bca02285 | `vload` reads the goals' codes off `lp_code` (below); bench re-extracted; `results/kp-int-vload-ab.tsv` |

C's `memb0_at` (VGDecl/ValueDecl) needed no change: lv-V67's `memb_at` is unchanged by the declared-types
closure (the closure changes the leaf SETS loaded, not `memb_at`'s definition), and the whole of `lazy/` builds.

### `vload`: one translation per goal

`mk_lazy_prog` already translates the packed goal `goal_of ts = tApp (tSort type0) ts` into `lp_code`;
`vload` translated each goal again (`vcode`).  Now `goal_codes ts (lp_code P0)` reads the arguments off
`lp_code`'s application spine (`il_spine`) and undoes `LazyFront.delay` by the policy (`undelay`);
`goal_codes_eq : reduce_front n d Γ (goal_of ts) = Some P0 -> goal_codes ts (lp_code P0) = map (vcode P0 d) ts`
(by `il_spine_mkIApps` and the `tApp` equation of `trans_at` at `S #|d|`, which holds by conversion).  `vload_eq`
and `vload_inv` keep their statements, so nothing downstream changed.  Kernel: one `mk_clos` per goal.
Both instances (VGInstance, ValueInstance).

Load, interleaved A/B, ROCQGC=1, `harness run ROW SIDE 9` ×3 (ms, medians of the three medians):

| row | vlazy before → after | veager before → after | run (unchanged) |
|---|---|---|---|
| mul100 | 8.25 → 6.29 | 8.12 → 6.24 | 5.6 / 5.4 |
| fact8 | 33.2 → 25.2 | 33.2 → 25.4 | 26–27 / 25–26 |
| A1_fin_proofs | 5.98 → 4.69 | 5.91 → 4.73 | 7.3 / 6.9 |

−21 to −24 %, not the 41 % estimated; A1's load is 4.7 ms, above the plan's 3 ms (the rest of the load
is the front end's closure, item 1's object, on branch A, not merged here).

### Acceptance (lv-INT at 3f4572774/330d31f91, re-checked at 7bca02285)

- `lazy/` full build (`-j8`) exit 0; `make -C pipeline clean all` exit 0.
- No `Admitted`; the new `Axiom`/`Parameter`s are the v6.15 operations and clauses inside ValueSpec.v's module
  type only.  No extraction directive changed; no fuel added (no new fuel argument; the matching on fuel is
  the drivers' existing one).
- **Print Assumptions** (the WP-V7 §11.4/§14 probe: checkers, theorems, `*_comparator_answer`,
  `template_direct_verdict_block_*`, `run_checker_*`): raw output **byte-identical** to ac36bf976's
  (36 ×8, 40 ×4, 41 ×6), at 3f4572774 and again at 7bca02285.
- **`make -C pipeline test`**: 0 failures with `R4A_ENGINE=` (old), `lazy`, `eager`; outputs with timings stripped
  identical across engines and to ac36bf976's; three runs at 330d31f91, three at 7bca02285.
- **Fallbacks** (WP-V7 §13.3's instrumented `ValueElaboration.ml`, outside the tree, all 28 manifest inputs,
  fixtures/lean's 3, crafted/'s 32): lazy and eager **161 accepted, 0 rejected, 0 fallbacks, 0 `declsT = None`**;
  per-input counts identical to ac36bf976's (both before and after the `vload` change).
- `lazy/il2` diff against lv-V67: C's 3a + 4 only (ILLazyMachine, ILLazyMono, ILLazySound, ILLazyTerm, ILMachine).

### Bench (`results/kp-int-rocqgc.tsv`, at 330d31f91, i.e. before the `vload` change; single runs, ROCQGC=1, timeout 60 s, load average 3.2–3.7)

ms; total = load + run (+ readback 0); "kernel" = REPORT-rocq-kernel.md §2 (CONV−REFL); targets of the plan §4.
Every verdict `true` and as on lv-V67 (`v67-headlevel-rocqgc.tsv`); `old` times out on fold200, kchain20k.

| row | old total | vlazy load / run / total | veager load / run / total | evalue-on load / run / total | kernel | run ≤ | total ≤ | load ≤ |
|---|---|---|---|---|---|---|---|---|
| mul100 | 180 | 8.5 / 5.4 / 13.9 | 8.2 / 5.6 / 13.8 | 7.0 / 7.2 / 14.2 | 4 | 6 ✓ | 8 ✗ | 4 ✗ |
| fact8 | 4135 | 32.1 / 25.3 / 57.5 | 33.9 / 25.7 / 59.6 | 24.5 / 31.4 / 55.9 | 20 | 30 ✓ | 40 ✗ | 16 ✗ |
| church_exp | 2595 | 13.5 / 17.7 / 31.2 | 13.0 / 15.7 / 28.7 | 10.4 / 20.2 / 30.7 | 18 | 27 ✓ | 36 ✓ | 7.5 ✗ |
| shared_let | 763 | 16.7 / 13.0 / 29.7 | 16.4 / 13.3 / 29.7 | 12.1 / 16.2 / 28.4 | 8 | 12 ✗ (13.0) | 16 ✗ | 8 ✗ |
| A1_fin_proofs | 104 | 5.9 / 7.2 / 13.1 | 5.9 / 7.0 / 12.9 | 4.6 / 9.0 / 13.7 | 5 | 7.5 ✓ | 10 ✗ | 3 ✗ |
| D_pfilter | 394 | 0.47 / 4.6 / 5.1 | 0.43 / 4.2 / 4.7 | 0.38 / 4.7 / 5.0 | | | | |
| E2_tauto | 199 | 0.26 / 0.39 / 0.64 | 0.25 / 0.38 / 0.63 | 0.24 / 0.39 / 0.63 | | | | |
| kchain20k | timeout | 10.9 / 8.1 / 19.0 | 10.8 / 7.9 / 18.8 | 9.0 / 8.1 / 17.1 | | | | |
| A2_fin_proj | 747 | 1.5 / 2.1 / 3.6 | 1.5 / 2.0 / 3.6 | 1.2 / 2.3 / 3.5 | | | | |
| B1_search_proofs | 17.7 | 4.8 / 5.2 / 10.0 | 4.8 / 5.1 / 9.9 | 3.7 / 2.0 / 5.7 | | | | |
| map200 | 9.8 | 7.0 / 6.5 / 13.5 | 7.0 / 6.3 / 13.3 | 5.3 / 12.3 / 17.6 | | | | |
| fold200 | timeout | 15.7 / 464 / 480 | 15.3 / 415 / 431 | 11.6 / 440 / 452 | | | | |

Against lv-V67 (`v67-headlevel-rocqgc.tsv`, same settings, load average ≈ 6.7) the run phase drops on
every row (vlazy: mul100 9.8 → 5.4, fact8 50.4 → 25.3, church_exp 27.1 → 17.7, shared_let 22.2 → 13.0,
A1 14.2 → 7.2, A2 3.7 → 2.1, map200 12.5 → 6.5, B1 11.2 → 5.2, kchain20k 9.6 → 8.1, fold200 504 → 464);
the load is unchanged (item 1, branch A).  Run targets: met on mul100, fact8, church_exp, A1; shared_let
13.0 vs 12.  Load and total targets: not met anywhere but church_exp's total; the load is the front end
(item 1) plus, before 7bca02285, the double goal translation (−21–24 % of the load, above).

### Not done here (done in part 2 below)

- **lv-KP-A not merged.**  The coordinator asked (mid-task) to merge lv-KP-A (5f2097b4d) after C and B;
  the `git merge` was refused by the session's permission check (the original task said not to merge A),
  so nothing of A is on lv-INT.  Remaining steps: `git merge --no-ff lv-KP-A` on lv-INT; expected
  conflicts: `lazy/gates/WP-KP.md` (concatenate A's sections), `lazy/bench/{extracted,_build}` (take
  either side, then regenerate), `LazyFrontFacts.v` (A left C's `mr_shape` word alone: keep it);
  re-prove C's `memb0_at` (VGDecl.v, ValueDecl.v) from A's `memb_at P …` via `LazyFront.ix_has`,
  `LazyFrontFacts.ix_has_of`, `memb_at_eq`; then the acceptance above again (probe, tests ×3, counts,
  bench with A's GC default) and the plan's table with medians.
- The §4 attribution redo (type-directed overhead, names ≤ 3 %): after A (part 2).

## Integration, part 2 (`lv-INT`): A merged (item 7)

Executor: Opus, 2026-10-22.  Worktree `../Rocq4All-v7`, switch plazy-dev, `-j8`.  Nothing pushed.

### Acceptance status (plan §4; the one place; coordinator decision 2026-10-22)

Against the plan's §4 targets (medians of part 2's table below, kernel = REPORT-rocq-kernel.md §2):

- **Met.**  Load ≤ 0.55x baseline on all five rows (mul100 2.5 ≤ 4, fact8 9.9 ≤ 16, church_exp 4.0 ≤ 7.5,
  shared_let 4.9 ≤ 8, A1 2.94 ≤ 3).  Run ≤ 1.5x kernel on mul100, fact8, church_exp, A1.  Total ≤ 2x kernel on
  fact8 and church_exp.  Names ≤ 3 % of the RUN (0.0 % mul100, 0.1 % A1).  Verdicts, `Print Assumptions`
  (36 / 40 / 41), `make test`, fallback counts, `lazy/il2` diff, no `Admitted`, no new directive.
- **At the bound.**  mul100 total 7.96 ≤ 8 and A1 total 9.95 ≤ 10 (A1 load 2.94 ≤ 3) in part 2's session
  (load average 2.9–3.8); the reviewer measured just over at a higher machine load (8.25 / 10.05 at 6.4),
  and so did the review-fix session below (≈ 8.0–8.6 / 10.0–10.7 at 5–7).
- **Not met.**  shared_let: run 12.6 (1.58x the kernel's 8; bound 1.5x = 12), total 17.7 (2.2x; bound 2x = 16).
  Type-directed overhead on mul100 1.08 ms (plan ≤ 0.3).  Names in the LOAD 48–59 % of the load samples
  (item 1's target ≤ 25 %).

**Decision (coordinator): accepted as is.**  The residual is carried forward, not fixed in WP-KP:
- WP-GIDX (binary/int indices): the positive-map reads (`FMapPositive.find` in `tb_*_of`, `mr_shape`,
  `gget`, the declaration cache) in the load, the machine and the comparison layer;
- named follow-ups: KP-L (lazy translation, the load) and KP-S (a session across problems); `vproj`, the
  v6.16 spec operation of B's open item 3 (the projections' re-injection in `vprojs`/`FProj`);
- hash-consed names (the names' share of the load) would need an extraction directive: out of scope.
- Nothing is planned yet for the comparison layer's driver cost (2.0 ms vs the kernel's 0.7 ms loop on mul100).

### Commits

| commit | content |
|---|---|
| 2fc6f18d0 | merge of lv-KP-A (5f2097b4d): conflicts only in this file (add/add; order now A, B, C, integration) and the generated `_build/harness` (A's, regenerated in 3fc854ee0).  Auto-merged and checked: `LazyFront.v` (A's `lindex`/`lp_ix`/`st_fold`/`eqb_*` on top of the declared-types closure; `lp_ix`, `lp_ix_eq` appended after `lp_ok`, so `mk_lazy_prog` and the `vload` change's `goal_codes … (lp_code P0)` are untouched), `LazyFrontFacts.v` (C's `mr_shape` in the `cbn` list of `fo_mr_shape`'s proof kept), `VGInject.v`/`ValueInject.v` (A's `memb_at P0`), `pipeline/{Driver.v,main.ml}` (A's GC policy) |
| f5a63bbcf | C's `memb0_at` (VGDecl.v, ValueDecl.v) against A's `memb_at`: now `memb0 (lp_lists P0) l = true -> memb_at P0 k l = true`, proved by `rewrite memb_at_eq` and the old case split on `memb_at_lists`.  Its one use (`dc_use_mk`) unchanged.  Nothing else broke |
| 3fc854ee0 | bench extraction and harness regenerated (`EnvMap` extracted again: C's `ValueDeclCache` uses it; A had dropped it) |
| this commit | this section; `bench/results/kp-int2-*`; `perf/tools/kp_int2_buckets.py` |

C's cache name map (`EnvMap` in ValueDeclCache.v) was left as is (A's note: it could move to `LazyIndex.index`);
it is built once per program and does not show in the profiles below.

### Acceptance (at f5a63bbcf; bench at 3fc854ee0)

- `lazy/` clean build (`make clean; make mrproper`, regenerated `_RocqProject`/`Makefile.rocq`, `make -j8`):
  exit 0, 3:08 wall, 3.09 GB max RSS.  `make -C pipeline clean all`: exit 0.
- No `Admitted`; `Axiom`/`Parameter` added since lv-V67: ValueSpec.v's v6.15 module-type fields only.
  No extraction directive changed; no fuel added.  `lazy/il2` diff against lv-V67: C's 3a + 4 only
  (ILLazyMachine, ILLazyMono, ILLazySound, ILLazyTerm, ILMachine; 33+/17−).
- **Print Assumptions** (the int probe, part 1's): raw output **byte-identical** to part 1's (36 ×8, 40 ×4, 41 ×6).
- **`make -C pipeline test`**: 0 failures for old, lazy, eager, three runs each; all nine outputs (timings
  stripped) identical to each other and to part 1's.
- **Fallbacks** (instrumented `ValueElaboration.ml`, as part 1, all 63 inputs): lazy and eager 161 accepted,
  0 rejected, 0 fallbacks, 0 `declsT = None`; per-input counts identical to part 1's.
- **Verdicts**: every bench row × {vlazy, veager} (106 pairs, single runs, timeout 60 s;
  `results/kp-int2-allrows-{int1,after}.tsv`): identical before (1270a34b4) and after (88 true, 10 false,
  7 none, 1 timeout; = A's item-1 sweep).  Every verdict of the tables below `true` on all three binaries.

### Bench (`results/kp-int2-main.tsv`, `kp-int2-extra.tsv`)

Protocol (`results/kp-int2-bench.sh`): one process per measurement (`harness run ROW SIDE 1`: a warm-up
run, then one timed run after `Gc.full_major`), interleaved per row over repetition × binary × side;
binaries: lv-V67 (ac36bf976's committed harness), part 1 (1270a34b4's), part 2 (3fc854ee0); GC Rocq's
policy for all three (A's default; `ROCQGC=1` for the two older ones).  Five rows: medians of 5; the
others: single runs.  1-min load average 2.9–3.8 (32 threads, shared).  ms, load / run / total.

Plan §4 targets (kernel = REPORT-rocq-kernel.md §2, CONV−REFL):

| row | kernel | vlazy | veager | evalue-on | run ≤ | total ≤ | load ≤ |
|---|---|---|---|---|---|---|---|
| mul100 | 4 | 2.49 / 5.47 / 7.96 | 2.48 / 5.35 / 7.83 | 2.96 / 6.94 / 9.91 | 6 ✓ | 8 ✓ (just) | 4 ✓ |
| fact8 | 20 | 9.86 / 25.0 / 34.7 | 9.93 / 24.8 / 34.9 | 11.5 / 30.4 / 42.1 | 30 ✓ | 40 ✓ | 16 ✓ |
| church_exp | 18 | 4.01 / 17.9 / 22.1 | 4.07 / 15.8 / 19.9 | 4.88 / 19.2 / 24.1 | 27 ✓ | 36 ✓ | 7.5 ✓ |
| shared_let | 8 | 4.92 / 12.6 / 17.7 | 4.89 / 12.8 / 17.7 | 5.89 / 15.6 / 21.5 | 12 ✗ (12.6–12.8) | 16 ✗ (17.7) | 8 ✓ |
| A1_fin_proofs | 5 | 2.94 / 7.02 / 9.95 | 2.92 / 6.83 / 9.77 | 3.31 / 8.65 / 11.9 | 7.5 ✓ | 10 ✓ (just) | 3 ✓ (just) |

Against the kernel (vlazy / veager): run 1.37 / 1.34x (mul100), 1.25 / 1.24x (fact8), 0.99 / 0.88x
(church_exp), 1.58 / 1.60x (shared_let), 1.40 / 1.37x (A1); total 2.0, 1.7, 1.2 / 1.1, 2.2, 2.0x.
Load targets: met everywhere (A's item 1 + the `vload` single translation).  Run targets: met but
shared_let (5–7 % over).  Total targets: met but shared_let; mul100 and A1 within 0.5 % of the bound.

Against lv-V67 and part 1 (vlazy, same session; veager alike):

| row | lv-V67 | part 1 (C + B + vload) | part 2 (+ A) | total part 2 / lv-V67 |
|---|---|---|---|---|
| mul100 | 8.04 / 8.82 / 16.9 | 6.33 / 5.78 / 12.0 | 2.49 / 5.47 / 7.96 | 0.47 |
| fact8 | 32.4 / 42.8 / 74.6 | 25.0 / 27.0 / 52.5 | 9.86 / 25.0 / 34.7 | 0.46 |
| church_exp | 13.5 / 25.0 / 38.4 | 10.5 / 18.6 / 29.3 | 4.01 / 17.9 / 22.1 | 0.57 |
| shared_let | 16.3 / 20.1 / 36.6 | 12.7 / 13.4 / 26.3 | 4.92 / 12.6 / 17.7 | 0.48 |
| A1_fin_proofs | 5.92 / 14.2 / 20.1 | 4.71 / 7.25 / 12.0 | 2.94 / 7.02 / 9.95 | 0.50 |
| D_pfilter | 0.43 / 5.14 / 5.57 | 0.40 / 4.68 / 5.08 | 0.39 / 4.73 / 5.12 | 0.92 |
| E2_tauto | 0.24 / 0.42 / 0.66 | 0.30 / 0.43 / 0.73 | 0.22 / 0.38 / 0.60 | 0.91 |
| kchain20k | 11.4 / 8.78 / 20.2 | 8.96 / 8.20 / 17.2 | 4.51 / 7.93 / 12.4 | 0.62 |
| A2_fin_proj | 1.47 / 3.70 / 5.17 | 1.17 / 2.13 / 3.30 | 0.78 / 2.16 / 2.95 | 0.57 |
| B1_search_proofs | 4.75 / 11.5 / 16.2 | 3.77 / 5.33 / 9.10 | 2.27 / 5.20 / 7.47 | 0.46 |
| map200 | 6.87 / 12.2 / 19.1 | 5.37 / 6.67 / 12.0 | 3.20 / 6.80 / 10.0 | 0.52 |
| fold200 | 15.3 / 485 / 500 | 11.7 / 429 / 440 | 5.17 / 428 / 434 | 0.87 |

A's merge moves the load only (−55 to −62 % on the numeral rows, −38 % on A1), as expected: item 1 is a
load-side change, and the run is within noise of part 1.  evalue-on (the prototype) is now slower than
vlazy/veager on every main row (its load does not have the single goal translation; its run lacks B/C).

### Attribution (§4 redone; perf on `harness prof ROW vlazy 100`, ROCQGC default)

`perf record -F 4000 --call-graph dwarf,65528`; samples bucketed by `perf/tools/kp_int2_buckets.py`:
the nearest frame from the leaf that belongs to a bucket decides (load: `vload`/`LazyFront`/`LazyIndex`
proper, not the tables' closures called at run time; decl: `VGDecl`/`ValueDecl*`/`VGInject`/`vdecl_ind`/
`vtele`; machine: `VGWhnf`/`ValueOrigin.vwhnf`/`IL*`/unfolding; driver: the rest of `ValueDriverBlock`
and `VGView`); GC = leaf in the OCaml runtime's collector.  The driver recursion is deeper than the
dwarf window, so a frame-based load/run split is not possible; the bucket split recovers the load
(2.3 ms on mul100 vs 2.5 measured).  `prof` runs the iterations back to back without `Gc.full_major`,
so its GC share (and its run, 7.7 vs 5.5 ms) is higher than the bench's.  ms per iteration:

| row | load | machine | driver (view/spine, compare loop) | type-directed (decl, telescope, inject) | GC | other |
|---|---|---|---|---|---|---|
| mul100 | 2.23 | 2.87 | 1.96 | 1.08 | 1.43 | 0.43 |
| A1_fin_proofs | 2.50 | 3.77 | 2.45 | 1.87 | 1.15 | 0.50 |

Report §4 (lv-V7f1, mul100): machine 3.5 vs CClosure 2.4; type-directed 2.7; rest of driver 1.7 vs the
kernel's loop 0.7.  Now on mul100: machine 2.9 (1.2x CClosure), type-directed 1.1 (plan: ≤ 0.3 ✗),
driver 2.0 (2.8x the kernel's loop).  Names: name-equality leaves are 0.0 % of the run on mul100 and
0.1 % on A1 (plan ≤ 3 % ✓); in the load they are still 59 % (mul100: `Bytestring.eq` 26 %,
`eqb_dirpath` 7 %, `eq_ctor` 5 %, …) and 36 % (A1).

Where the remaining gap to the kernel is (mul100 total 7.96 vs 4; A1 9.95 vs 5):
1. **The load** (2.5 / 2.9 ms; the kernel has none): name equalities (one full-name walk per successful
   lookup; strings, no hash-consing), the closure (`st_leaves`, `iter_until`, `closure_step`,
   `leaf_inds`), translation (`tr`, `lv`, `map`), and on A1 `FMapPositive.find` (23 % of A1's load:
   the positive-trie tables `tb_*_of`/`mr_shape` read by the translation).
2. **The comparison layer**: driver 2.0 + type-directed 1.1 ms on mul100 vs the kernel's 0.7 ms loop
   (`VGView.vspine` is the top driver leaf, 4–5 % of the run; `VGDecl.dentry_of` 2–4 %, itself mostly
   `FMapPositive.find` on A1: the declaration cache is a positive map).
3. **The machine** (2.9 / 3.8 ms vs CClosure's 2.4 / 2.7): `ILLazyMachine.eval0` 8–9 % self; positive-map
   reads (`mr_shape`, `tb_*_of`, `gget`) on every constructor/case/δ.  The binary-index WP (A's step 0b
   decision) and int-indexed tables address the positive-map reads in all three.

## Review applied (`WP-KP-review.md`, Fable, accept with changes) — `lv-INT`

Executor: Opus, 2026-10-22.  Worktree `../Rocq4All-v7`, switch plazy-dev, `-j8`.  Nothing pushed.

### Commits

| commit | content |
|---|---|
| 85f2da533 | cherry-pick of the review (lv-KP-review bea2e7868) |
| 7aa971db2 | 3.1 (one link table per program), 3.4 (per-field entries, first version), nits 4.2/4.3; extraction, harness |
| 752b8a315 | 3.4 refined: `de_decl` a plain field; extraction, harness; `bench/results/kp-rev-*` |
| this commit | 3.2/3.3 and nit 4.4: FINAL.md, VALUE_PLAN.md, RESULTS-value.md, this section, the acceptance status above, B's table marked superseded |

### Changes

- **3.1** `VGInstance.v`/`ValueInstance.v` `mkvprog` (a notation): `let G := vlink … in mkvprog' … G eq_refl
  (dc_build … (vsusp0 … G)) eq_refl`.  The extracted `vload` links the table at the machine flags once and
  passes it to both `vp_G` and the cache (checked in `extracted/VGInstance.ml`), so the declared types'
  suspensions unfold constants in `vp_G`'s δ memo (one table per program).  The `eq_refl`s hold by ζ;
  `vload_eq`, `vp_G_vF`, `vp_dc_eq` unchanged.  Ripple: `VGLoadTotal.v`/`ValueLoadTotal.v` `step_total`, where
  `cbn [vp_P]` now ζ-reduces the goal but not the hypotheses `Ec`, `H2`, `Ecode`: `cbv zeta in …` (3 lines each).
- **3.4** `ValueDeclCache.v`: `dentry`'s telescope and declared-type fields are one `Thunk` each (`de_tel_t`,
  `de_rec_t`, `de_ty_t`, `de_projs_t`; readers `de_tel` … `de_projs` force them); the entry stays one thunk
  per handle in `dc_build`.  **Deviation**: `de_decl` stays a plain field (computed when the entry is
  forced): every use of an entry reads it (`vdecl_of`, the handle test, needs it to be `Some`), so a thunk
  of its own only adds a force per read; measured, it was about half of the first version's extra
  instructions (`kp-rev-perf.txt`).  `dentry_of_eq`, `dc_entry_build`, `de_tel_codes`, `de_rec_codes`
  unchanged in statement; the five clause proofs of `VGDecl.v`/`ValueDecl.v` use `de_simpl` (a `cbn`
  through the readers and `Thunk.force`/`delay`) in place of `cbn [de_tel]` etc.  No spec change.
- **Nits.**  4.3: ValueSpec.v header ("equations plus one implication, `decl_handle`").  4.2: comment at
  `vspine` (VGView.v, ValueView.v) that `vhandle`/`vhandle_spine` mirror it.  4.4: B's table marked
  superseded.  4.1 (`dc_names_of` as `EnvMap`) and 4.5 (`CAMLRUNPARAM`) left as the review allows.

### Acceptance (at 752b8a315)

- `lazy/` build (`make -f Makefile.rocq -j8`): exit 0 (2:08 incremental, 3.09 GB max RSS);
  `make -C pipeline clean all`: exit 0.  No `Admitted`; no `Axiom`/`Parameter`/`Extract` added (grep of the
  diff); no fuel added (no new function takes or consumes fuel).
- **Print Assumptions** (the int probe): raw output **byte-identical** to part 1's/part 2's (36 ×8, 40 ×4, 41 ×6).
- **`make -C pipeline test`** ×3 for old, lazy, eager: 0 failures ×9; the nine outputs (timings stripped)
  identical to each other and to part 2's.
- **Fallbacks** (instrumented `ValueElaboration.ml`, all 63 inputs): lazy and eager 161 accepted, 0 rejected,
  0 fallbacks, 0 `declsT = None`; per-input counts identical to part 2's.
- **Verdicts**: all rows × {vlazy, veager} (`results/kp-rev-allrows-after.tsv`): (row, side, verdict) identical
  to `kp-int2-allrows-after.tsv` (88 true, 10 false, 7 none, 1 timeout).

### Load before / after (`results/kp-rev-load5.tsv`, `kp-rev-load21.tsv`; `kp-rev-bench.sh`: one process per measurement, interleaved, harness default GC, load average 5–7)

before = 3fc854ee0's committed harness (= 3be80e92f's sources); after = 752b8a315.  ms, medians.

| row | side | load, n = 5: before → after | load, n = 21: before → after |
|---|---|---|---|
| mul100 | vlazy | 2.54 → 2.61 | 2.51 → 2.61 |
| mul100 | veager | 2.61 → 2.75 | 2.52 → 2.56 |
| fact8 | vlazy | 9.91 → 10.31 | 10.37 → 10.44 |
| fact8 | veager | 10.03 → 10.27 | 10.29 → 10.44 |
| A1_fin_proofs | vlazy | 2.96 → 3.09 | 3.02 → 3.39 |
| A1_fin_proofs | veager | 2.91 → 3.01 | 2.97 → 3.08 |

The load is **unchanged**: counted per load (`harness profload ROW vlazy`, (N=201 − N=1)/200, `perf stat`),
before → after: mul100 27.07M → 27.10M instructions (cycles 6.98M → 6.90M), fact8 110.11M → 110.12M
(29.26M → 29.15M), A1 29.82M → 29.77M (8.57M → 8.58M).  The saved `tlink` is O(ng) lazy slots, below the
resolution; the wall-clock differences above are the binaries' layout (next paragraph).

**Run phase, and layout.**  The committed harness's run is 2–13 % slower than before's in the same session
(e.g. fact8 vlazy 25.8 → 29.2 ms, n = 21), but its instruction count is +0.13 % on the whole process (fact8
vlazy, 61 iterations: 36032M → 36080M; mul100 +0.06 %), and its `L1-icache-load-misses` are 24.0M against
3.4–6.3M for every other build (`kp-rev-perf.txt`): an instruction-cache layout effect of this binary.  A
build with the same semantics and another layout (`dplain`: the first version's extraction hand-edited to
the final `de_decl`) runs 1.4–2.6 ms faster on fact8 than the committed one; the 3.1-only build (`fix1`,
identical instruction count to before) is itself about 2 % more cycles than before, and before plus an unused
function (`bpad`) 1–3.5 % fewer: the spread between builds is ±5 % with nothing changed on the hot path
(`kp-rev-builds15.tsv`).  The real cost of 3.4 is the per-field forces: +0.2–0.4M instructions per
iteration on mul100/shared_let (≈ 1 % of the run).  It buys that a head comparison on an entry whose
telescopes are never read does not translate them, which no measured row exercises; kept as the review
asked.  Comparisons of the run phase across harness builds should be read with this spread in mind
(cycles or instructions, not single-session wall clock).

### The exact hunks (for merging lv-INT into the WP-GIDX branches)

Code files only (`git diff -U1 3be80e92f..752b8a315`); the comment-only hunks are ValueSpec.v:233, VGView.v:258,
ValueView.v:254.  The bench `extracted/` and `_build/` are generated: regenerate after merging.

```diff
diff --git a/lazy/theories/VGDecl.v b/lazy/theories/VGDecl.v
index 55e4b723b..3813a7957 100644
--- a/lazy/theories/VGDecl.v
+++ b/lazy/theories/VGDecl.v
@@ -293,3 +293,3 @@ Proof.
   intros Hc E. decls. destruct (handle_ctor P w i k u K E) as (r & Ehd & Er).
-  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Er. cbn [de_tel].
+  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Er. de_simpl.
   destruct (TemplateConversion.template_constructor _ i k) as [[md cd]|]; reflexivity.
@@ -302,3 +302,3 @@ Proof.
   intros Hc E. decls. atom_case E.
-  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_tel].
+  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. de_simpl.
   destruct (TemplateConversion.template_inductive _ i) as [[md id]|]; reflexivity.
@@ -315,3 +315,3 @@ Proof.
   intros Hc E. decls. atom_case E.
-  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_rec].
+  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. de_simpl.
   destruct (TemplateConversion.template_inductive _ i) as [[md id]|]; [|reflexivity].
@@ -341,3 +341,3 @@ Proof.
   intros Hc E El. decls. atom_case E.
-  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_ty].
+  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. de_simpl.
   rewrite El. apply dc_use_mk.
@@ -351,3 +351,3 @@ Proof.
   intros Hc E Ei Ep. decls. atom_case E.
-  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_projs].
+  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. de_simpl.
   rewrite Ei, nth_error_map, Ep. cbn. apply dc_use_mk.
diff --git a/lazy/theories/VGInstance.v b/lazy/theories/VGInstance.v
index c818dd509..41e0aea55 100644
--- a/lazy/theories/VGInstance.v
+++ b/lazy/theories/VGInstance.v
@@ -91,7 +91,10 @@ Record vprog : Type := mkvprog' {
     [vp_G_eq] (erased) pins it ([vp_G_vF]). *)
-Notation mkvprog P0 d Γ n g delta := (mkvprog' P0 d Γ n g delta (vlink (LazyFront.lp_F P0) n P0) eq_refl
-  (vlink (if delta then LazyFront.lp_F P0 else ValueOrigin.nodelta (LazyFront.lp_F P0)) n P0) eq_refl
+(** WP-KP review 3.1: the table at the machine flags is linked once ([let G])
+    and shared by [vp_G] and the declaration cache's suspensions, so the
+    cache's declared types unfold constants in [vp_G]'s δ memo (one table
+    per program, the kernel's one [Table]); the [eq_refl]s hold by ζ. *)
+Notation mkvprog P0 d Γ n g delta := (let G := vlink (if delta then LazyFront.lp_F P0 else ValueOrigin.nodelta (LazyFront.lp_F P0)) n P0 in
+  mkvprog' P0 d Γ n g delta (vlink (LazyFront.lp_F P0) n P0) eq_refl G eq_refl
   (ValueDeclCache.dc_build d P0
-     (vsusp0 (if delta then LazyFront.lp_F P0 else ValueOrigin.nodelta (LazyFront.lp_F P0)) (LazyFront.lp_mr P0) n
-        (vlink (if delta then LazyFront.lp_F P0 else ValueOrigin.nodelta (LazyFront.lp_F P0)) n P0))) eq_refl).
+     (vsusp0 (if delta then LazyFront.lp_F P0 else ValueOrigin.nodelta (LazyFront.lp_F P0)) (LazyFront.lp_mr P0) n G)) eq_refl).
 
diff --git a/lazy/theories/VGLoadTotal.v b/lazy/theories/VGLoadTotal.v
index fe2f9326e..a4afbc204 100644
--- a/lazy/theories/VGLoadTotal.v
+++ b/lazy/theories/VGLoadTotal.v
@@ -173,9 +173,9 @@ Proof.
     exists (S (Nat.max h2 n1)). intros n k w Hn Hk Hx. destruct k as [|k]; [lia|].
-    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. rewrite (Ec n ltac:(lia)). cbn [option_map].
+    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. cbv zeta in Ec, H2 |- *. rewrite (Ec n ltac:(lia)). cbn [option_map].
     assert (Ecode : LazyFront.trans_at declarations (vtbd (Pn n1) #|Γ|) lvl LazyFront.strict_policy 0 T1 = cn u1)
       by (rewrite <- Eu1; reflexivity).
-    rewrite Ecode. destruct (H2 n ltac:(lia)) as [Hb Hl].
+    cbv zeta in Ecode. rewrite Ecode. destruct (H2 n ltac:(lia)) as [Hb Hl].
     cbv zeta. rewrite Hb. apply Hl. lia.
   - exists (S n1). intros n k w Hn Hk Hx. destruct k as [|k]; [lia|].
-    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. rewrite (Ec n ltac:(lia)). cbn [option_map]. discriminate.
+    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. cbv zeta in Ec |- *. rewrite (Ec n ltac:(lia)). cbn [option_map]. discriminate.
 Qed.
diff --git a/lazy/theories/ValueDecl.v b/lazy/theories/ValueDecl.v
index 7bff755a4..6f3d6ce41 100644
--- a/lazy/theories/ValueDecl.v
+++ b/lazy/theories/ValueDecl.v
@@ -293,3 +293,3 @@ Proof.
   intros Hc E. decls. destruct (handle_ctor P w i k u K E) as (r & Ehd & Er).
-  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Er. cbn [de_tel].
+  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Er. de_simpl.
   destruct (TemplateConversion.template_constructor _ i k) as [[md cd]|]; reflexivity.
@@ -302,3 +302,3 @@ Proof.
   intros Hc E. decls. atom_case E.
-  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_tel].
+  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. de_simpl.
   destruct (TemplateConversion.template_inductive _ i) as [[md id]|]; reflexivity.
@@ -315,3 +315,3 @@ Proof.
   intros Hc E. decls. atom_case E.
-  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_rec].
+  cbn [vtele]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. de_simpl.
   destruct (TemplateConversion.template_inductive _ i) as [[md id]|]; [|reflexivity].
@@ -341,3 +341,3 @@ Proof.
   intros Hc E El. decls. atom_case E.
-  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_ty].
+  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. de_simpl.
   rewrite El. apply dc_use_mk.
@@ -351,3 +351,3 @@ Proof.
   intros Hc E Ei Ep. decls. atom_case E.
-  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. cbn [de_projs].
+  unfold vdinject. cbn [vdcode]. rewrite Ehd, dentry_of_eq. cbn [mk_entry]. rewrite Ea. de_simpl.
   rewrite Ei, nth_error_map, Ep. cbn. apply dc_use_mk.
diff --git a/lazy/theories/ValueDeclCache.v b/lazy/theories/ValueDeclCache.v
index 0b1efb019..f60884c6a 100644
--- a/lazy/theories/ValueDeclCache.v
+++ b/lazy/theories/ValueDeclCache.v
@@ -13,3 +13,6 @@
     ([Thunk.delay], the existing [Lazy.t] realisation, no new directive),
-    forced on the entry's first use.  The program pins the cache to
+    forced on the entry's first use, and inside an entry one suspension
+    per telescope and declared-type field, so a handle test reads the
+    declaration without translating the telescopes
+    (WP-KP review 3.4).  The program pins the cache to
     [dc_build] by an erased equation ([vp_dc_eq], the [vp_Gon] pattern),
@@ -174,11 +177,31 @@ Definition dc_tel (decls : E.global_declarations) (P0 : lazy_prog) (susp : il ->
 
+(** WP-KP review 3.4: one suspension per telescope / declared-type
+    FIELD (forced on the field's first read), so a head comparison, which
+    reads [de_decl] only, does not compute the telescopes nor translate
+    their positions.  [de_decl] itself stays a plain field: every use of
+    an entry reads it (the handle test [vdecl_of] needs it to be [Some]),
+    so its own suspension would only add a force per read (measured:
+    about half of the per-field version's extra instructions on mul100
+    and shared_let).  The readers [de_tel] … [de_projs] force the field;
+    they are the old fields' values by conversion ([de_simpl]). *)
 Record dentry : Type := mkdentry {
-  de_decl  : option E.global_decl;             (** the declaration the head names *)
-  de_tel   : option (E.context * list dcode);  (** constructor / inductive telescope *)
-  de_rec   : option (E.context * list dcode);  (** the first constructor's telescope (record η) *)
-  de_ty    : option dcode;                     (** a constant's declared type *)
-  de_projs : list dcode                        (** a record's projection types *)
+  de_decl    : option E.global_decl;                                 (** the declaration the head names *)
+  de_tel_t   : Thunk.Thunk.thunk (option (E.context * list dcode));  (** constructor / inductive telescope *)
+  de_rec_t   : Thunk.Thunk.thunk (option (E.context * list dcode));  (** the first constructor's telescope (record η) *)
+  de_ty_t    : Thunk.Thunk.thunk (option dcode);                     (** a constant's declared type *)
+  de_projs_t : Thunk.Thunk.thunk (list dcode)                        (** a record's projection types *)
 }.
 
-Definition de_empty : dentry := mkdentry None None None None [].
+Definition de_tel (e : dentry) := Thunk.Thunk.force (de_tel_t e).
+Definition de_rec (e : dentry) := Thunk.Thunk.force (de_rec_t e).
+Definition de_ty (e : dentry) := Thunk.Thunk.force (de_ty_t e).
+Definition de_projs (e : dentry) := Thunk.Thunk.force (de_projs_t e).
+
+(** Reduces the readers of a constructed entry to the fields' values
+    (under binders too: the per-field suspensions nest). *)
+Ltac de_simpl := cbn [de_tel de_rec de_ty de_projs de_tel_t de_rec_t de_ty_t de_projs_t
+  Thunk.Thunk.force Thunk.Thunk.delay Thunk.Thunk.pure].
+
+Definition de_empty : dentry :=
+  mkdentry None (Thunk.Thunk.pure None) (Thunk.Thunk.pure None) (Thunk.Thunk.pure None) (Thunk.Thunk.pure []).
 
@@ -191,5 +214,6 @@ Definition mk_entry (decls : E.global_declarations) (P0 : lazy_prog) (susp : il
       mkdentry (TemplateConversion.template_lookup decls (inductive_mind i))
-        (option_map (fun '(md, cd) => tel_of (TemplateConversion.template_constructor_telescope i u md cd))
-           (TemplateConversion.template_constructor decls i k))
-        None None []
+        (Thunk.Thunk.delay (fun _ =>
+           option_map (fun '(md, cd) => tel_of (TemplateConversion.template_constructor_telescope i u md cd))
+             (TemplateConversion.template_constructor decls i k)))
+        (Thunk.Thunk.pure None) (Thunk.Thunk.pure None) (Thunk.Thunk.pure [])
   | HdAtom g =>
@@ -198,22 +222,27 @@ Definition mk_entry (decls : E.global_declarations) (P0 : lazy_prog) (susp : il
           let D := TemplateConversion.template_lookup decls c in
-          mkdentry D None None
-            (match D with
-             | Some (E.ConstantDecl cb) => Some (dc_mk decls P0 susp 0 (subst_instance u cb.(E.cst_type)))
-             | _ => None
-             end) []
+          mkdentry D (Thunk.Thunk.pure None) (Thunk.Thunk.pure None)
+            (Thunk.Thunk.delay (fun _ =>
+               match D with
+               | Some (E.ConstantDecl cb) => Some (dc_mk decls P0 susp 0 (subst_instance u cb.(E.cst_type)))
+               | _ => None
+               end)) (Thunk.Thunk.pure [])
       | AInd i u =>
-          let oi := TemplateConversion.template_inductive decls i in
+          let oi := Thunk.Thunk.delay (fun _ => TemplateConversion.template_inductive decls i) in
           mkdentry (TemplateConversion.template_lookup decls (inductive_mind i))
-            (option_map (fun '(md, id) => tel_of (TemplateConversion.template_inductive_telescope u md id)) oi)
-            (match oi with
-             | Some (md, id) => option_map (fun cd => tel_of (TemplateConversion.template_constructor_telescope i u md cd))
-                                  (nth_error id.(E.ind_ctors) 0)
-             | None => None
-             end)
-            None
-            (match oi with
-             | Some (md, id) => map (fun pd => dc_mk decls P0 susp (S md.(E.ind_npars)) (subst_instance u pd.(E.proj_type)))
-                                  id.(E.ind_projs)
-             | None => []
-             end)
+            (Thunk.Thunk.delay (fun _ =>
+               option_map (fun '(md, id) => tel_of (TemplateConversion.template_inductive_telescope u md id))
+                 (Thunk.Thunk.force oi)))
+            (Thunk.Thunk.delay (fun _ =>
+               match Thunk.Thunk.force oi with
+               | Some (md, id) => option_map (fun cd => tel_of (TemplateConversion.template_constructor_telescope i u md cd))
+                                    (nth_error id.(E.ind_ctors) 0)
+               | None => None
+               end))
+            (Thunk.Thunk.pure None)
+            (Thunk.Thunk.delay (fun _ =>
+               match Thunk.Thunk.force oi with
+               | Some (md, id) => map (fun pd => dc_mk decls P0 susp (S md.(E.ind_npars)) (subst_instance u pd.(E.proj_type)))
+                                    id.(E.ind_projs)
+               | None => []
+               end))
       | _ => de_empty
diff --git a/lazy/theories/ValueInstance.v b/lazy/theories/ValueInstance.v
index 884b82034..7c056f3f0 100644
--- a/lazy/theories/ValueInstance.v
+++ b/lazy/theories/ValueInstance.v
@@ -80,4 +80,7 @@ Record vprog : Type := mkvprog' {
 
-Notation mkvprog P0 d Γ n g := (mkvprog' P0 d Γ n g (vlink n P0) eq_refl
-  (ValueDeclCache.dc_build d P0 (vsusp0 (LazyFront.lp_F P0) (LazyFront.lp_mr P0) n (vlink n P0))) eq_refl).
+(** WP-KP review 3.1: the table is linked once ([let G]) and shared by
+    [vp_G] and the declaration cache's suspensions (one δ memo per
+    program); the [eq_refl]s hold by ζ. *)
+Notation mkvprog P0 d Γ n g := (let G := vlink n P0 in mkvprog' P0 d Γ n g G eq_refl
+  (ValueDeclCache.dc_build d P0 (vsusp0 (LazyFront.lp_F P0) (LazyFront.lp_mr P0) n G)) eq_refl).
 
diff --git a/lazy/theories/ValueLoadTotal.v b/lazy/theories/ValueLoadTotal.v
index c3d527d7a..5bcbfeabc 100644
--- a/lazy/theories/ValueLoadTotal.v
+++ b/lazy/theories/ValueLoadTotal.v
@@ -160,9 +160,9 @@ Proof.
     exists (S (Nat.max h2 n1)). intros n k w Hn Hk Hx. destruct k as [|k]; [lia|].
-    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. rewrite (Ec n ltac:(lia)). cbn [option_map].
+    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. cbv zeta in Ec, H2 |- *. rewrite (Ec n ltac:(lia)). cbn [option_map].
     assert (Ecode : LazyFront.trans_at declarations (vtbd (Pn n1) #|Γ|) lvl LazyFront.strict_policy 0 T1 = cn u1)
       by (rewrite <- Eu1; reflexivity).
-    rewrite Ecode. destruct (H2 n ltac:(lia)) as [Hb Hl].
+    cbv zeta in Ecode. rewrite Ecode. destruct (H2 n ltac:(lia)) as [Hb Hl].
     cbv zeta. rewrite Hb. apply Hl. lia.
   - exists (S n1). intros n k w Hn Hk Hx. destruct k as [|k]; [lia|].
-    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. rewrite (Ec n ltac:(lia)). cbn [option_map]. discriminate.
+    cbn [vloop]. rewrite vstep_eq. unfold vstep_rb. rewrite Hx. cbn [vp_P]. cbv zeta in Ec |- *. rewrite (Ec n ltac:(lia)). cbn [option_map]. discriminate.
 Qed.
```
