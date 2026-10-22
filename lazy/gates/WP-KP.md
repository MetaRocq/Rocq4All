# WP-KP packet (kernel parity of the verified value engine)

Plan: `WP-KP-plan.md` (1d52a545c).  Sections per branch; item 7
(integration) adds the global table, the attribution and FINAL.md.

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

### Not done here

- **lv-KP-A not merged.**  The coordinator asked (mid-task) to merge lv-KP-A (5f2097b4d) after C and B;
  the `git merge` was refused by the session's permission check (the original task said not to merge A),
  so nothing of A is on lv-INT.  Remaining steps: `git merge --no-ff lv-KP-A` on lv-INT; expected
  conflicts: `lazy/gates/WP-KP.md` (concatenate A's sections), `lazy/bench/{extracted,_build}` (take
  either side, then regenerate), `LazyFrontFacts.v` (A left C's `mr_shape` word alone: keep it);
  re-prove C's `memb0_at` (VGDecl.v, ValueDecl.v) from A's `memb_at P …` via `LazyFront.ix_has`,
  `LazyFrontFacts.ix_has_of`, `memb_at_eq`; then the acceptance above again (probe, tests ×3, counts,
  bench with A's GC default) and the plan's table with medians.
- The §4 attribution redo (type-directed overhead, names ≤ 3 %): after A.
