# WP-GIDX review (Fable, 2026-10-22)

Reviewed: `lv-GIDX` at e95968328 (= lv-INT 3be80e92f + plan + steps 1–6 + E2's branch + lv-INT
352752add merged), checked out as `lv-GIDX-review` in the worktree `Rocq4All-gidxrev`.  Base for
every diff: lv-INT 352752add.  Packets: `WP-GIDX.md` (E1), `WP-GIDX-E2.md` (E2); plan
`WP-GIDX-plan.md`.  Switch plazy-dev; MetaRocq `.vo` from `../Rocq4All-v7` (read-only); nothing
pushed; this file is the only commit on `lv-GIDX-review`.  Everything in §2 was rebuilt and rerun
here, not read off the packet.

## 1. Verdict

**Accept.**  No blocking finding.  One should-fix (a generated bench artifact, §3.2), five nits.
The gate: run-phase unary/int ≤ 1.10 on D_pfilter, E2_tauto, A2_fin_proj, A1_fin_proofs is met by
instructions on 7 of 8 (A1 veager 1.109) and by the packet's wall medians on 7 of 8 (E2 vlazy 1.12);
both residuals are accepted (§2.6: E2's wall residual is GC/layout on a 0.4 ms run, its instruction
ratio is 1.02; A1 veager's extra instructions are the `nat` de Bruijn / length / allocation work of
F4, not a table index — no index symbol is in its profile).  The plan's stop rule (> 1.15 after
step 6) is hit nowhere.  The user rules hold: `gidx := positive` is a proved binary type
(`il2/GIdx.v`, §2.3), no OCaml `int`/zarith/bignum, no new extraction directive (`git diff
352752add --stat -- '*Extract*'` and `grep Extract lazy --include=*.v` outside the bench: only
`Thunk.v`/`BenchExtract.v`, unchanged), fuel untouched, no fixed bound, the final statements and
assumption counts byte-identical (§2.2), the spec delta exactly the `decl_of` handle type line
(§2.2), no `Admitted`, no hypothesis added (§2.4).

## 2. Verified myself

### 2.1 Build, tests, fallbacks

- `lazy/` clean full build (`make -f Makefile.rocq -j8`, plazy-dev, v7's MetaRocq): **exit 0, 3:02
  wall, 3.09 GB max RSS**, 124 `.v`.  (WP-V6a §9: 3:00 on its base; WP-KP's "2:15" is 2 min 15 s —
  the plan's F7 misread it as "2 h 15".)  `make -C pipeline` (RFLAGS to v7 + this tree's
  `lazy/`, `OCAMLPATH=../Rocq4All-v7/template-rocq`): exit 0, 1:00.
- `make -C pipeline test` with `R4A_ENGINE=` (old), `lazy`, `eager`, **three runs each: 9 × exit 0,
  0 failures**; the nine outputs with timings stripped are identical to each other and to the
  lv-INT baselines in the int scratchpad (`A_s_old1.txt`, `s_old6.txt`).
- Fallbacks: `pipeline/_build` copied to the scratchpad, WP-V7 §13.3's `instr.diff` applied to
  `ValueElaboration.ml`, recompiled; 28 manifest inputs (exported to the scratchpad, not the
  pipeline's `tests/`) + 35 Lean fixtures/crafted, `--engine=lazy` and `eager`: **161 accepted / 0
  rejected / 0 fallbacks / 0 `declsT = None`** each, the 126 per-input lines byte-identical to
  lv-INT's `counts.txt`.

### 2.2 Assumptions and the spec delta

- The int probe (`Probe.v`: checkers, theorems, `*_comparator_answer`,
  `template_direct_verdict_block_*`, `run_checker_*`; 18 `Print Assumptions`) compiled against this
  tree's `lazy/` + `pipeline/`: raw output **byte-identical to lv-INT's `probe.raw`** (`cmp`); per
  block **36 ×8, 40 ×4, 41 ×6**.
- `git diff 352752add -- lazy/theories/ValueSpec.v`: exactly
  `-Parameter decl_of : prog -> value -> option (nat * Ast.Env.global_decl).` →
  `option (positive * ...)`; the comment unchanged.  The two instance copies: `ValueLazy.v:86`,
  `ValueEager.v:112` (one line each, as the packet says).  Driver: `ValueDriverBlock.v:115`
  `Pos.eqb r r'`; `ValueDriverSound.v:293` `vsame_key` by `Pos.eqb_eq` (one line) — read, correct.
  `hnum : hdl -> positive := HdCtor r => xO r | HdAtom g => xI g`, `hnum_inj` by `congruence`
  (VGDecl.v:45, ValueDecl.v:45): injective, O(1), no conversion.

### 2.3 `GIdx.v` and the greps

- `il2/GIdx.v` read in full: `gidx := positive`; `gidx_eqb/ltb/leb = Pos.*`; `gidx_of_nat =
  Pos.of_succ_nat`, `gidx_to_nat = pred ∘ Pos.to_nat`; `gidx_seq_from/gidx_seq` by `gidx_succ`
  (no conversion); `gidx_add_nat` walks `k`; `gidx_diff` = `N.to_nat (N.sub (Npos g) (Npos h))`.
  Lemmas `gidx_to_of`, `gidx_of_to`, `gidx_to_nat_inj/succ/first`, `gidx_eqb/ltb/leb_spec` (as
  `Nat.*` on `gidx_to_nat`), `gidx_eqb_refl/eq/neq`, `gidx_ltb_of_nat`, `gidx_seq(_from)_spec`
  (= `map gidx_of_nat (seq k n)`), `gidx_to_nat_add`, `gidx_diff_spec` (= truncated `nat`
  subtraction, matching `N.sub`), `gidx_seq_length`, `In_gidx_seq`: statements and proofs sound
  (Pos2Nat / SuccNat2Pos facts + lia).  D6 holds: ranges stated in `nat` through `gidx_to_nat`.
- Conversions in definitions (`grep gidx_of_nat|gidx_to_nat|of_succ_nat|Pos.to_nat|N.of_nat` over
  il2 + the engine files, proof scripts filtered out): `LazyFront.v:501` (`lazy_tables`' off-table
  atom, once per load), `:925` (`mk_lazy_prog`'s `ngi`), `:887` (the erased `lp_ngi_eq`),
  `ValueEngine.v:222,:311` (prototype, once per load), `ValueOrigin.v:547` (`tbd`, a
  section-local definition used only in statements), `ILMachine.v:566` (the heap machine's
  `OPgetglobal`, proof-only, not extracted — §3 N2), `ILRed.v:504` (`glob_below`, a `Prop`).
  Everything else is in lemma statements/proofs.
- The extracted OCaml, pipeline (the deployment, no numeral directive): `gidx_of_nat` only at
  `LazyFront.ml:655` and `:1159` (the two load-time sites); `Pos.to_nat`/`of_succ_nat`/`succ`
  nowhere in `ILLazyMachine/IL/ILRed/LazyIndex/LazyReadback/VG*/Value*`; `istep_opt` not extracted;
  `hnum` extracts to `Rocq_xO r`/`Rocq_xI g`, `vsame` to `Pos.eqb r r'`.  The bench's
  `extracted-unary/` (regenerated here): the same two sites + `GIdx.ml` itself; `gidx_succ` users
  are `LazyIndex` (`arr_fill`/`idx_fill`/`enum`), `LazyFront` (`lazy_checks`), `ValueEngine`
  (prototype).  `gget/gset` key the trie by the `gidx` itself (`ILLazyMachine.v:284-285`).

### 2.4 il2 and the engines (the diffs read, lv-INT → e95968328)

- `IL.v`: `Iatom/Ictor/Iproj : gidx`, `ci_ind_i/ci_inst_i : gidx` (`ci_npar_i : nat` stays),
  `atoms_of : list gidx`, `iscoped (ng : gidx)` by `gidx_ltb`, the induction principle's three
  hypotheses retyped.  `ILRed.v`: `readings`' `cr_ind/pr_ind : gidx -> gidx`, `cr_c/pr_npars/
  pr_arg : gidx -> nat`, `f_delta/f_proj : gidx -> bool`, `redex_head`'s two tests `gidx_eqb`,
  `glob_below` through `gidx_to_nat`.  `ILMachine.v`: `Aid/Actor/Aproj/Othunk/Oblock/OPgetglobal/
  OPctor/OPmakeblock/OPproj`, `mr_shape : gidx -> nat * nat`, `ctor_view : option (gidx * nat)`,
  the two `istep_opt` tests `gidx_eqb`.  `ILLazyMachine.v`: `Tthunk`'s ghost `option gidx`,
  `Tblock`, `TAid/TActor/TAproj`, `tctor_r` (default `gidx_first`), `tctor_view`, `ctor_head`,
  `iota_br`/`proj_fires` by `gidx_eqb` (+ `Nat.eqb (cr_c ..) 0`: a constructor NUMBER, correct),
  `tlink_slot (gcode : gidx -> il) (g : gidx)`, `tlink` over `gidx_seq ng` (`ng : nat` a count).
  No arithmetic on an index remains in the machine (`grep "Nat\.\|+ "`: only arities, de Bruijn,
  `np`/`npar`, fixpoint `rarg` — D5).
- Step 6, exact equations, no semantic change: `len_is`, `len_sum_is`, `sum_len_is`, `ctor_n_is`
  (ILLazyMachine.v:124-144) with `len_is_spec`, `len_sum_is_spec`, `sum_len_is_spec`,
  `ctor_n_is_spec : ctor_n_is v a b = Nat.eqb (tctor_n v) (a + b)` (:149-170); `spine_len_is`
  (:211-220) with `spine_len_is_spec : spine_len_is t np ar = Nat.eqb (spine_len t) (np + ar)`;
  `iota_br` (:343-349) uses `ctor_n_is sc (ci_npar_i ci) (iassum (fst br))`, `iota_br_eq`
  (:353-363) is the old body verbatim and is what every proof rewrites with (`ILLazySound
  iota_br_some`, `ILLazyMono/ILLazyTerm iota_br_tle`, `ILLazyTermBase iota_step`,
  `LazyReadbackFacts`); `eval`'s `Ictor` spine row (:406) `spine_len_is t np ar`, `eval_app_S`/
  `ueval_app_S` by `spine_len_is_spec`.  `iassum` still computed, the `Ictor` row's
  `fst sh + snd sh =? 0` untouched, as the packet says.
- Linker and `Gk`: `tlink_S` (ILLazyTermBase.v:239) via `gidx_seq_spec, seq_S, map_app`;
  `gget_tlink` (:245-253) states the prefix as `tlink (gidx_to_nat g)`, proof by `gget_gset`
  (`gidx_eqb_spec`) + `gidx_to_of/of_to`; `gget_tlink_lt/some/prefix` through `gidx_to_nat`;
  `tlink_slot_ok`/`tlink_ok` (ILLazySound.v:1716-1757) with the bound `iscoped (gidx_of_nat ng)`,
  the fold induction on `In g (gidx_seq ng)` via `gidx_seq_spec`/`in_map_iff`; ILLazyTerm's
  `gtab_ok_Gk` (`gidx_ltb_of_nat`), `gthunk_force`/`hh_slot`/`slot_ok` at `Gk (gidx_to_nat g)`,
  `eval_halts`/`halts_env` with `Forall (fun g => gidx_to_nat g < k)`; `ILLazyTermInst` the same.
  `bind_ctx_dec F mr …` called with its actual parameters (the WIP's fix).  All mechanical, no
  proof weakened.
- Front end: `LazyIndex` `arr`/`index` IN PLACE (`arr_fill (i : gidx)` with `PositiveMap.add i`,
  `arr_get = PositiveMap.find g`, `arr_get_of : … = nth_error l (gidx_to_nat g)`; `index`'s
  IdentMap buckets `list (A * gidx)`, `idx_fill`/`bfind`/`idx_find`/`enum` retyped, `bfind_enum`/
  `idx_find_of` restated with `gidx_of_nat (index_of …)`; `aset`/`ladd`/`linv`/`msort` and A's
  `ix_has`/`memb_at` untouched).  `LazyFront`: `tables` on `gidx`, `lazy_tables` (defaults
  `gidx_first`, the off-table atom `gidx_of_nat (length l_atoms)`), `lazy_readings/mreadings`,
  `trans_at`'s declined leaf `Iatom gidx_first`, `lazy_prog` with `lp_ngi : gidx` and the erased
  `lp_ngi_eq : lp_ngi = gidx_of_nat lp_ng` APPENDED after `lp_ix_eq` (positional uses intact:
  `mk_lazy_prog`, `prog_of` both fill `ngi eq_refl`), `lazy_flags (body : gidx -> …)`,
  `lazy_checks (ng : gidx)` walking `gidx_first`/`gidx_succ`.  `LazyFrontFacts`: `find_or_in`,
  `tb_atom_mem/lt/notmem`, `tb_*_of_nth`, `checks_go`/`checks_go_nth`, `front_facts` (`fo_body`,
  `fo_scoped`, `fo_gcode_ok`, `fo_atom_lt/of`, `fo_delta_out`), `po_*`, `po_atom_idx`,
  `po_gcode_ok`; `LazyFrontTotal` (`A : gidx -> Prop`, `checks_go_intro`, `an_code`,
  `an_checks`); `LazyFrontOk` (signatures).  Consumers relate `lp_ngi` and `lp_ng` by
  `lp_ngi_eq` only (`vngi_nat`, `Engi`, `f_body_add`, `vtbd_eq`, VGWhnf `tables_facts`).
- Engines: `vtbd`/`vfresh` (`gidx_add_nat (lp_ngi P0) (d - nctx)`), `atom_view` (`gidx_leb ngi g`,
  `HLevel (nctx + gidx_diff g ngi)`), `vhead_val`, `vhandle`, `vatom_cofix`/`credex`/
  `vcofix_possible` at `lp_ngi`, `tb_at (ng : gidx)` with `tb_at_level/binder/hyp` (ValueDepth),
  `fcodes` over `gidx_add_nat`, `dc_build` over `gidx_seq` with `nth_error_gidx_seq`,
  `dc_entry_build`.  The VG* and Value* edits have the same shape (spot-checked View, Instance,
  Steps, Whnf, Decl, ClosHolds, ViewHolds, LoadTotal; the `Engi`/`vngi_nat` pattern in both).
- No hypothesis added: the diff's `+Hypothesis/Axiom/Parameter` lines are 16, the `-` lines 16, all
  retypings of the same names (`Hng`, `Hbody`, `gcode_ok`, `Hgcode`, `Hscoped`, `HA2`, the IL
  induction principle's `Hatom/Hctor/Hproj`, the spec's `decl_of`).  `Admitted`: none in
  `lazy/il2`, `lazy/theories`.

### 2.5 The lv-INT merge (198a60b1c)

`git merge-tree --write-tree daad0577e 352752add` = `c9f28c720…`; `git diff c9f28c720 198a60b1c`
is **empty**: the merge commit is exactly the clean three-way merge of its parents (the only
conflict, the binary `_build/harness`, was resolved by the regeneration in the next commit, as the
message says).  The KP review fixes (3.1/3.4, 4.2/4.3, 3.2/3.3/4.4 docs) are therefore in
unchanged; VGDecl/ValueDecl/VGInstance/ValueInstance/ValueDeclCache carry both sides.

### 2.6 Measurements (recomputed; single runs, load average 4.2–4.4 on 32 threads)

- The gate from `results/gidx-after-*.tsv` with `gidx-summ.py` (medians of the three medians-of-9):
  D_pfilter 1.09 / 1.05, E2_tauto **1.12** / 1.08, A2 1.00 / 1.04, A1 0.98 / 1.05 (vlazy / veager)
  — the packet's table reproduced; E2 vlazy per round 1.16 / 1.13 / 1.07.  Before (step 0):
  1.92–2.35 on these rows; after step 4: 1.07–1.17.
- Instructions per run (`perf stat -e instructions:u`, `prof N=40` minus `N=10`, over 30, my
  harness builds from the committed `extracted/` and a fresh `extracted-unary/`), unary/int:
  **D_pfilter 1.080 / 1.076, E2_tauto 1.023 / 1.016, A2 0.986 / 0.982, A1 1.079 / 1.109**
  (vlazy / veager).  So by instructions E2 is at 1.02 (its wall 1.12 is GC/layout on a 0.39 ms
  run: `do_some_marking` 12 %, `sweep_slice` 7 %, `oldify` 3.5 % of its profile) and the one row
  above 1.10 is A1 veager at 1.109 (wall 1.05).
- Perf criterion (`perf record -e cpu-clock --call-graph dwarf`, `prof ROW vlazy 200`, unary;
  callers attributed by `perf script`):
  - `BinPos.eqb`: D_pfilter 3.4 %, E2 1.3 %, A2 ~1 % — **100 % from `ILLazyMachine.iota_br`**
    (`gidx_eqb (cr_ind …) (ci_ind_i ci)`): the binary comparison itself, the cost of the type.
  - `PeanoNat.eqb`: A1 1.17 % (veager 1.12 %), A2 0.8 % — callers `LazyFront.eq_ctor` 35 % (the
    constructor NUMBER `k` of `(i, k, u)`), `LazyFront.st_leaves` 24 %, `LazyFront.eqb_ind` 18 %
    (`inductive_ind`), `VGDecl.dc_use` 16 % (the cached code's depth), `st_leaf`, `leaves_acc`:
    AST numbers and depths, **no table index**.
  - `Nat0.add`: E2 0.78 % in my run (1.3 % in the packet's): callers `PosDef.iter_op` (= `Pos.to_nat`
    inside `gidx_diff`, the level views, O(depth) as the plan's §9 says; before it was the unary
    `g - ng`) and `LazyFront.leaves_acc` (`length pparams + length indices`, load time).
    `Nat0.tail_add` 0.9 %: `Nat.of_num_uint` of the row literals (load), not the engine.
  - `BinPos.succ`/`of_succ_nat`/`Pos.to_nat`: absent from every profile.  A1 veager int vs unary
    tops: the same symbols in the same order (`find`, `oldify`, `eval0`, `vspine`, `dentry_of`,
    …); the extra instructions are spread over the `nat` work and the GC (`sweep_slice`,
    `page_table_lookup` appear) — F4's residual, nothing to convert.
- The regenerated `lazy/bench/extracted/` (`make coq`, v7's plugin) is byte-identical to the
  committed one (`git status` clean) — the committed extraction reproduces from the sources.

## 3. Findings

### 3.1 Blocking

None.

### 3.2 Should-fix

- **S1 (generated artifact, low).**  `lazy/bench/extracted/BenchRows.ml` has carried 1669 self-alias
  lines `let bs_N = bs_N` since daad0577e (step 5); lv-INT's has none, and the committed
  `lazy/bench/_build/BenchRows.ml` has none either, so the committed `_build/` was not copied from
  the committed `extracted/`.  Cause: `lazy/bench/Makefile`'s `unary` target depends on `coq`,
  whose recipe re-runs `share_literals.py extracted/BenchRows.ml` on the already-shared file
  (`make coq && ./build_harness.sh && make unary` does it; I reproduced it).  Harmless for OCaml
  (a rebinding to itself) and for the numbers, but the two committed trees should agree.  Fix: in
  the Makefile guard the sharing pass by a stamp (or make `share_literals.py` idempotent), then
  `rm -rf extracted _build && make coq && ./build_harness.sh` and commit both.

### 3.3 Nits

- **N1** `vngi_nat` (VGInstance.v:227, ValueInstance.v) and `Engi` (VGView.v:617, ValueView.v,
  section-local) are four copies of `gidx_to_nat (lp_ngi P0) = lp_ng P0`; one lemma
  `lp_ngi_nat` next to `lp_ngi_eq`'s consumers in LazyFrontFacts.v would serve all (E2 flagged
  it; keeping the mirrors independent is a reason, not a necessity).
- **N2** `ILMachine.v:566` `OPgetglobal g => inth (gidx_to_nat g) (ic_globals c)`: a `gidx_to_nat`
  in a definition (the heap machine, proof-only, not extracted — verified in both extractions).
  Consistent with the plan ("ILMachine: proofs and `mr_rd` readings only") but against D6's
  letter; a one-line comment there ("proof-only machine; the list of globals is positional")
  keeps the grep of step 1 honest.
- **N3** Packet §7's "Nat0.add / PeanoNat.eqb: de Bruijn/level arithmetic" is the right class but
  imprecise: the callers are `eq_ctor` (constructor number), `eqb_ind` (`inductive_ind`),
  `st_leaves`/`st_leaf`, `dc_use` (depth), `Pos.to_nat` in `gidx_diff` (level views) and
  `leaves_acc` (§2.6).  Worth one sentence in the packet so the next reader need not re-profile.
- **N4** `GIdx.v`'s `forallb_ext` is a general list lemma living in the index library (used by
  ILStepLemmas' `cwf_split`); it belongs in a list-facts file or next to its use.
- **N5** Plan F7 (mine) says the full `lazy/` build is "2 h 15"; WP-KP's "2:15" is minutes.  The
  build here is 3:02 at load ~4.  No action for the executors; corrected for the record.

## 4. Notes for the merge

- Merge `lv-GIDX` e95968328 as is; S1 can be fixed on top (bench artifacts only) or at the next
  bench regeneration.  N1/N2/N4 are optional polish.
- What the next WP inherits (not findings): the residual unary/int on the type-heavy rows is now
  `BinPos.eqb` in `iota_br` (1–3.4 %, the binary comparison) and `nat` de Bruijn / length /
  allocation (F4; A1 veager 1.11 by instructions, below the 1.15 stop rule).  Reopening F4 is the
  coordinator's call, not suggested by these numbers.
- Review mechanics for reproducibility: `lazy/metarocq-config` and `lazy/bench/metarocq-config`
  copied from `../Rocq4All-gidx` (absolute v7 `-R` lines); `lazy/_RocqProject` generated from it
  minus the relative lines; bench with `make coq OCAMLPATH=…/Rocq4All-v7/template-rocq:$OCAMLPATH`
  (the Makefile prepends the unbuilt local `template-rocq` otherwise — the packet's §8 says so);
  the tracked `lazy/bench/_RocqProject` restored with `git checkout` before this commit; the
  instrumented checker, the exported tests, the perf data and the counts are in the session
  scratchpad (`…/scratchpad/gidxrev/`: `probe.raw`, `counts.txt`, `t_*`/`s_*`, `perfstat.txt`,
  `perf-*-flat.txt`, `perf-*-cg.txt`).
