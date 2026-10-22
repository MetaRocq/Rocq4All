# WP-GIDX: binary table indices in the verified value engine (packet, E1)

Executor E1 (Opus), 2026-10-22.  Plan: `lazy/gates/WP-GIDX-plan.md` (e81b0829e).  E2's packet:
`lazy/gates/WP-GIDX-E2.md`.  Branch `lv-GIDX` (worktree `Rocq4All-gidx`), base lv-INT 3be80e92f, lv-INT
352752add (the KP review fixes) merged at 198a60b1c.  Switch plazy-dev; MetaRocq `.vo` read-only from
`../Rocq4All-v7`.  Nothing pushed.

## 1. Commits

| commit | who | what |
|---|---|---|
| 945b3411f | E1 | step 1: `il2/GIdx.v` (the WIP's file + `gidx_eqb_refl/eq/neq`, `gidx_ltb_of_nat`, `gidx_seq_length`, `In_gidx_seq`); il2 definitions (IL, ILRed, ILMachine, ILLazyMachine) on `gidx` for all five tables |
| facd80e32 | E2 | step 2: the il2 proof files |
| f1ee1c003 | E1 | step 3a: LazyIndex (`arr`/`index` in place), LazyFront, LazyFrontFacts/Total/Ok |
| e2ad67f74, 7710a9f91 | E2 | LazyReflect/LazyReadback*; the V1 prototype |
| 0fe880cc0 | E1 | step 3b: ValueDepth, ValueOrigin/Cofix/Rep/Unfold, ValueDeclCache, LazyEngineFrag/Proofs; the ValueSpec line; `vsame` |
| be7a6fd01, d9ff0c2d6, f2afa7d0a | E2 | Value* mirror, ValueDecl, ValueEager; E2's packet |
| 7bc68ab55 | E1 | step 4: VG*, VGDecl, ValueLazy |
| 53f8fb579, 4396ae651 | E1 | merges of lv-GIDX-E2 |
| daad0577e | E1 | step 5: bench `extracted/`, `_build/` regenerated |
| 198a60b1c | E1 | merge of lv-INT 352752add (KP review fixes; conflict only in the generated `_build/harness`) |
| 6fa564123 | E1 | step 6: the machine's arity tests without building numbers |
| (packet commit) | E1 | this file, `lazy/bench/results/gidx-*`, bench regenerated after step 6 |

## 2. Design as built (deviations from the plan, with reasons)

As the plan's §2: one `gidx := positive` for atoms, constructors, inductives, instances, projections and the
handle; `lp_ng : nat` kept, `lp_ngi : gidx` + erased `lp_ngi_eq : lp_ngi = gidx_of_nat lp_ng` (appended at the
END of `lazy_prog`, after A's `lp_ix_eq`, so positional uses stay); `arr`/`index` converted in place; ranges
stated through `gidx_to_nat`.  Deviations:

- **ValueLazy.v / ValueEager.v** each carry a copy of the spec's `decl_of` type
  (`Definition decl_of : prog -> value -> option (nat * ...) := ...`); both changed `nat` -> `positive` (one line
  each).  The plan expected 0 hits there.  ValueSpec.v itself: exactly the one `Parameter decl_of` line (section 5).
- **ValueDriverSound.v** `vsame_key`: `Nat.eqb_eq` -> `Pos.eqb_eq` (one proof line, forced by `vsame`'s
  `Pos.eqb`).  ValueDriverBlock.v `vsame`: `Pos.eqb r r'`.
- `fo_scoped`/`fo_gcode_ok` and the il2 linker lemmas state the bound as `gidx_of_nat (lp_ng P)` (as the WIP),
  not `lp_ngi P`; consumers relate the two by `lp_ngi_eq` (`vngi_nat`, `f_body_add` in Value/VGInstance).
- Step 6 (plan step 6): `spine_len_is t np ar` (eval's constructor-spine row) and `ctor_n_is sc a b` (iota_br's
  arity test; `len_is`/`len_sum_is`/`sum_len_is`, structural on the numbers) with `spine_len_is_spec`,
  `ctor_n_is_spec`; proofs rewrite with them (`eval_app_S`/`ueval_app_S` by `spine_len_is_spec`; every
  `unfold iota_br` became `rewrite iota_br_eq`, the old form as a lemma).  `iassum` is still computed (one small
  count per fired branch); the `Ictor` row's `fst sh + snd sh =? 0` is untouched.
- `ValueOrigin.tbd` (a section-local definition used in statements) builds `tb_at ... (gidx_of_nat (lp_ng P))`;
  `ValueEngine.v` (V1 prototype) converts once per load (`vp_ngi`).  Neither is on the verified engines' path.

## 3. Files

`git diff --stat lv-INT -- lazy/il2`: GIdx.v (new), IL, ILDecode, ILInv, ILLazyDecode, ILLazyInv,
ILLazyMachine, ILLazyMono, ILLazyOrd, ILLazySound, ILLazyTerm, ILLazyTermBase, ILLazyTermInst, ILMachine, ILRed,
ILStepCalc, ILStepLemmas (ILHeap, Thunk untouched).
lazy/theories (vs lv-INT): LazyIndex, LazyFront, LazyFrontFacts, LazyFrontTotal, LazyFrontOk, LazyReadback,
LazyReadbackFacts, LazyReadbackWhnf, LazyReflect, LazyEngineFrag, LazyEngineProofs, ValueDepth, ValueOrigin,
ValueCofix, ValueRep, ValueUnfold, ValueDeclCache, VG{ClosHolds, Decl, Frozen, HeadFixed, Idem, Instance,
LoadTotal, NbRed, Ops, PlugHolds, Steps, Unfold1, View, ViewHolds, Whnf}, Value{ClosHolds, Decl, Frozen,
HeadFixed, Idem, Instance, LoadTotal, Ops, PlugHolds, Steps, View, ViewHolds, Whnf}, ValueLazy, ValueEager,
ValueSpec (1 line), ValueDriverBlock (1 line), ValueDriverSound (1 line), ValueEngine, ValueEngineView,
ValueDriver.  `lazy/_RocqProject.in`: `il2/GIdx.v`.  Not touched: safechecker/, pipeline/, every extraction
directive, ValueElaboration, the other driver files.

## 4. Greps (plan steps 1/3/4)

`grep -n "Pos.of_succ_nat\|Pos.to_nat\|N.of_nat\|gidx_of_nat\|gidx_to_nat"`:
- il2/ILLazyMachine.v, IL.v, ILRed.v: only `ILRed.v:504` (`glob_below`, a `Prop` statement).
- theories/LazyFront.v, LazyIndex.v: `lazy_tables`' `n := gidx_of_nat (length (l_atoms Ls))`, `mk_lazy_prog`'s
  `ngi := gidx_of_nat ng`, the field `lp_ngi_eq`, comments; LazyIndex only in lemmas.
- VG*/Value* definitions: `ValueEngine.v` (prototype, per load) and `ValueOrigin.tbd` (statements); none in the
  VG*/Value* engine definitions.  `dc_build` uses `gidx_seq` (no conversion).
- `Admitted`: none in lazy/il2, lazy/theories.

## 5. Spec delta (for the reviewer)

```
-Parameter decl_of : prog -> value -> option (nat * Ast.Env.global_decl).
+Parameter decl_of : prog -> value -> option (positive * Ast.Env.global_decl).
```
(`git diff lv-INT -- lazy/theories/ValueSpec.v`: this line only; comment unchanged.)  `hnum : hdl -> positive :=
HdCtor r => xO r | HdAtom g => xI g`, `hnum_inj` by `congruence` (VGDecl, ValueDecl).

## 6. Acceptance (at 6fa564123)

- `lazy/` full build (`make -f Makefile.rocq -j8`): exit 0.  `make -C pipeline clean all`: exit 0.
- **Print Assumptions** (the int probe `Probe.v`: checkers, theorems, `*_comparator_answer`,
  `template_direct_verdict_block_*`, `run_checker_*`): raw output **byte-identical** to lv-INT's `probe.raw`
  (36 x8, 40 x4, 41 x6); also at 4396ae651 (before the lv-INT merge and step 6).
- **`make -C pipeline test`**: 0 failures for `R4A_ENGINE=` (old), `lazy`, `eager`, three runs each; all nine
  outputs (timings stripped) identical to each other and to lv-INT's (baseline built from the lv-INT tree).
- **Fallbacks** (instrumented `ValueElaboration.ml`, outside the tree; 28 manifest inputs + fixtures/lean 3 +
  crafted 32): lazy and eager **161 accepted / 0 rejected / 0 fallbacks / 0 `declsT = None`**, per-input counts
  identical to lv-INT's.
- No new extraction directive; no OCaml `int`/zarith directive; fuel untouched.

## 7. Measurements

`results/gidx-before-{int,unary}.tsv` (lv-INT 3be80e92f: int = committed `extracted/`, unary = `make unary` on the
lv-INT tree), `results/gidx-after4-*.tsv` (steps 1-4, before the lv-INT merge), `results/gidx-after-*.tsv`
(final, 6fa564123).  `harness run ROW SIDE 9`, int/unary interleaved, 3 rounds (`gidx-bench.sh`,
`gidx-summ.py`); run phase ms, median of the three medians-of-9; load 2-8 on 32 threads.

| row | side | lv-INT int run | lv-INT unary run | ratio | step 4: int / unary / ratio | step 6 (final): int / unary / ratio |
|---|---|---|---|---|---|---|
| D_pfilter | vlazy | 4.754 | 9.119 | 1.92 | 4.658 / 5.231 / 1.12 | 4.711 / 5.156 / **1.09** |
| D_pfilter | veager | 4.362 | 10.066 | 2.31 | 4.285 / 4.698 / 1.10 | 4.297 / 4.494 / **1.05** |
| E2_tauto | vlazy | 0.391 | 0.738 | 1.89 | 0.397 / 0.464 / 1.17 | 0.389 / 0.437 / **1.12** |
| E2_tauto | veager | 0.390 | 0.810 | 2.08 | 0.391 / 0.443 / 1.13 | 0.395 / 0.425 / **1.08** |
| A2_fin_proj | vlazy | 2.077 | 3.788 | 1.82 | 2.112 / 2.303 / 1.09 | 2.196 / 2.197 / **1.00** |
| A2_fin_proj | veager | 2.028 | 3.935 | 1.94 | 2.019 / 2.258 / 1.12 | 2.048 / 2.125 / **1.04** |
| A1_fin_proofs | vlazy | 7.142 | 14.312 | 2.00 | 7.083 / 7.591 / 1.07 | 7.461 / 7.335 / **0.98** |
| A1_fin_proofs | veager | 6.801 | 13.988 | 2.06 | 6.832 / 7.270 / 1.06 | 6.824 / 7.188 / **1.05** |
| fold10_delta | vlazy | 0.070 | 0.089 | 1.27 | 0.072 / 0.083 / 1.15 | 0.075 / 0.077 / **1.03** |
| fold10_delta | veager | 0.067 | 0.079 | 1.18 | 0.063 / 0.071 / 1.13 | 0.067 / 0.072 / **1.07** |
| map200 | vlazy | 6.397 | 10.588 | 1.66 | 6.620 / 6.739 / 1.02 | 6.804 / 6.744 / **0.99** |
| map200 | veager | 6.009 | 10.076 | 1.68 | 6.328 / 6.488 / 1.03 | 6.004 / 6.627 / **1.10** |
| mul100 | vlazy | 5.684 | 6.900 | 1.21 | 5.572 / 6.144 / 1.10 | 6.117 / 5.901 / **0.96** |
| mul100 | veager | 5.341 | 6.370 | 1.19 | 5.473 / 5.812 / 1.06 | 5.381 / 5.674 / **1.05** |
| fact8 | vlazy | 27.363 | 31.289 | 1.14 | 26.783 / 28.809 / 1.08 | 28.943 / 27.460 / **0.95** |
| fact8 | veager | 26.972 | 29.852 | 1.11 | 25.489 / 27.442 / 1.08 | 25.482 / 25.983 / **1.02** |
| church_exp | vlazy | 19.386 | 24.303 | 1.25 | 18.074 / 19.134 / 1.06 | 18.633 / 19.128 / **1.03** |
| church_exp | veager | 16.972 | 21.180 | 1.25 | 16.220 / 17.113 / 1.06 | 15.852 / 16.102 / **1.02** |
| shared_let | vlazy | 14.419 | 16.921 | 1.17 | 13.856 / 15.075 / 1.09 | 14.889 / 14.535 / **0.98** |
| shared_let | veager | 15.456 | 15.967 | 1.03 | 13.012 / 14.134 / 1.09 | 13.082 / 13.391 / **1.02** |
| mul30 | vlazy | 0.499 | 0.613 | 1.23 | 0.503 / 0.553 / 1.10 | 0.547 / 0.539 / **0.99** |
| mul30 | veager | 0.480 | 0.573 | 1.19 | 0.489 / 0.530 / 1.08 | 0.476 / 0.496 / **1.04** |
| kchain20k | vlazy | 8.559 | 10.002 | 1.17 | 8.576 / 9.495 / 1.11 | 8.485 / 8.971 / **1.06** |
| kchain20k | veager | 8.776 | 9.709 | 1.11 | 8.214 / 9.232 / 1.12 | 8.317 / 8.756 / **1.05** |
| B1_search_proofs | vlazy | 5.153 | 12.134 | 2.35 | 5.065 / 5.294 / 1.05 | 5.392 / 5.388 / **1.00** |
| B1_search_proofs | veager | 5.025 | 11.795 | 2.35 | 5.042 / 5.210 / 1.03 | 5.113 / 5.264 / **1.03** |

**Gate (run unary/int <= 1.10 on D_pfilter, E2_tauto, A2, A1, both engines):** met on 7 of 8;
**E2_tauto vlazy 1.12** (per round 1.16/1.13/1.07; 0.048 ms on a 0.39 ms run; veager 1.08).  In the 1.10-1.15
band after step 6, so no stop (step 7 applies above 1.15).  Cross-check by instructions (`perf stat -e
instructions:u`, `prof N=40` minus `N=10`, per load+run; `results/gidx-perfstat-perrun.txt`): unary/int
D_pfilter 1.08/1.08, **E2_tauto 1.03/1.03**, A2 0.99/0.98, A1 1.08/1.11; E2's wall residual is GC/layout (its
profile is about 25 % GC).  Int yardstick vs lv-INT (instructions per run, vlazy,
`results/gidx-perfstat-int.txt`): mul100 1.008, fact8 1.004, A1 1.005, A2 1.007, D_pfilter 1.011 - within
noise; the few-% wall moves of some vlazy int rows after the lv-INT merge are layout effects.

**Perf criterion** (no `BinPos.*`/`BinNat.*`/`PeanoNat.*`/`Nat.*` >= 1 % in the unary profiles; `perf record -e
cpu-clock`, `prof ROW vlazy 200`, whole process incl. load; `results/gidx-perf-*.txt`): **not met strictly**:
`BinPos.eqb` 3.4 % (D_pfilter), 1.5 % (E2), 1.05 % (A2) - the `gidx_eqb` of `iota_br`/`proj_fires`, i.e. the
binary comparison itself (O(log); before: `PeanoNat.eqb` 6.9 % + `of_succ_nat`/`succ` 31 % on D_pfilter);
`Nat0.add` 1.3 % (E2), `PeanoNat.eqb` 1.25 % (A1), 0.99 % (A2): AST numbers, depths and level views, no
table index (F4, not changed here): the callers are `eq_ctor` (constructor number), `eqb_ind`
(`inductive_ind`), `st_leaves`/`st_leaf`, `dc_use` (depth), and `Pos.to_nat` in `gidx_diff` (level views) and
`leaves_acc` (review N3).  `BinPos.succ`/`of_succ_nat` are gone from every profile.  Tops: D_pfilter `eval0` 19.5 %,
`FMapPositive.find` 8.1 %, `inth` 6.8 %, `itele_binder` 3.9 %, `iota_br` 3.8 %, `apply0` 3.6 %, `BinPos.eqb`
3.4 %, `length` 3.4 %; E2 `eval0` 12.5 %, GC ~25 %; A1 `FMapPositive.find` 9.5 %, `vspine` 3.7 %; A2 `eval0`
7.1 %, `find` 6.8 %.

Pipeline timings (`checker.exe --engine=E`, wall s, median of 3, interleaved; lv-INT vs final;
`results/gidx-pipeline-times.tsv`):

| input | old before / after | lazy before / after | eager before / after | lazy max MB |
|---|---|---|---|---|
| synthetic_500 | 0.28 / 0.28 | 0.28 / 0.27 | 0.29 / 0.27 | 311 / 312 |
| synthetic_2000 | 2.03 / 1.98 | 2.02 / 1.97 | 2.02 / 1.97 | 593 / 592 |
| stdlib_nat | 0.69 / 0.68 | 0.34 / 0.34 | 0.34 / 0.34 | 200 / 201 |
| le_trans | 0.00 / 0.00 | 0.00 / 0.00 | 0.00 / 0.00 | 14 / 14 |
| logic | 0.00 / 0.00 | 0.01 / 0.01 | 0.01 / 0.01 | 17 / 16 |
| DirectImport | 0.02 / 0.02 | 0.02 / 0.02 | 0.02 / 0.02 | 34 / 35 |
| QuotImport | 0.02 / 0.02 | 0.03 / 0.02 | 0.03 / 0.02 | 42 / 42 |

## 8. Notes

- Build recipe: `lazy/metarocq-config` = absolute `-R` lines to `../Rocq4All-v7` (copied from
  `../Rocq4All-kpA`; v7's own file is relative), `_RocqProject` = that + `_RocqProject.in` minus its `-R ../`
  lines; bench the same (`lazy/bench/_RocqProject` is tracked: kept `--skip-worktree` locally).  Pipeline:
  `make RFLAGS="<v7 MetaRocq -R lines> -R $PWD/lazy/theories MetaRocq.Lazy -R $PWD/lazy/il2 IL2"
  OCAMLPATH=../Rocq4All-v7/template-rocq:$OCAMLPATH`; the probe needs the same `OCAMLPATH`.
- E1 and E2 overlapped only in E1 resolving the WIP's 13 conflict hunks in five il2 proof files at step 1 (E2
  completed them); E1 transplanted E2's Value* mirror diffs onto the VG twins with `patch`, rejects by hand.
- Residual after this WP: `inth`/`Nat.*` on de Bruijn levels and the GC; the `Pos.eqb` of the iota/projection
  tests is the cost of the binary type itself (no `int`).
