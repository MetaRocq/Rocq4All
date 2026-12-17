# WP-GIDX — executor E2's part (for the packet `WP-GIDX.md`)

Executor E2 (Opus), branch `lv-GIDX-E2`, worktree `../Rocq4All-gidx2`; base lv-INT 3be80e92f,
merged lv-GIDX at 945b3411f (step 1), f1ee1c003 (step 3 part 1), 0fe880cc0 (step 3 part 2).
Switch plazy-dev; MetaRocq `.vo` read-only from `../Rocq4All-v7` (absolute `metarocq-config`).

## Commits

| commit | content |
|---|---|
| facd80e32 | step 2: the il2 proof files on gidx (merged by E1) |
| e2ad67f74 | LazyReflect, LazyReadback, LazyReadbackFacts/Trans/Whnf (merged by E1) |
| 7710a9f91 | the V1 prototype: ValueEngine, ValueEngineView, ValueDriver |
| be7a6fd01 | Value* mirror up to ValueViewHolds |
| d9ff0c2d6 | Value* mirror complete: ValueLoadTotal, ValueDecl, ValueEager |
| (this one) | this file |

## Step 2: il2 proofs (`git diff --stat 945b3411f facd80e32 -- lazy/il2`)

ILDecode 8, ILInv 8, ILLazyDecode 4, ILLazyInv 2, ILLazyMono 2, ILLazySound 8, ILLazyTerm 18,
ILLazyTermBase 8, ILStepCalc 2, ILStepLemmas 8 (10 files, +34/−34; on top of the WIP hunks E1
carried in step 1).  Edits: the switch placeholders `Ictor 0` → `Ictor gidx_first`; the table-index
comparisons of `iota_br`/`proj_fires` through `gidx_eqb_eq` (ILLazySound `iota_br_some`,
`proj_fires_spec`; ILLazyTermBase; ILLazyTerm `iota_br_in`); ILLazyMono's counterexample readings
at `gidx_first`; auto-named `TActor` arguments named explicitly; `bind_ctx_dec F mr` called with its
actual parameters (the WIP's fix).  All of `lazy/il2` builds; no `Admitted`.

## Front files (LazyReflect, LazyReadback*)

The WIP's hunks, LazyReadbackFacts' conflicts resolved as lv-INT's G-mix section variables with
`dA`/`glob` on gidx; `gidx_eqb` in the proj/iota readback facts; `gidx_eqb_refl` in LazyReflect's
`is_frozen`/projection reflection; LazyReadbackWhnf's `tele_img` leaves the ctor index anonymous.

## Step 4, E2's side: the Value* mirror, ValueDecl, ValueEager, the prototype

As E1's VG* edits (same names, same shape):
- `vtbd` at `lp_ngi`; `vfresh P d := Taccu (TAid (gidx_add_nat (lp_ngi P0) (d - #|vp_ctx P|))) []`.
- `atom_view`: `gidx_leb ngi g` / `HLevel (nctx + gidx_diff g ngi)`; `vhead_val`, `vhandle`
  (ValueDecl), ValuePlugHolds/ValueHeadFixed's case splits: `gidx_leb`.
- ValueWhnf's cofix test (`vatom_cofix`, section `ng : gidx`), `credex`/`vcofix_possible` at
  `lp_ngi`; ValueIdem's credex section on gidx; ValueHeadFixed at `lp_ngi`.
- `hnum : hdl -> positive := HdCtor r => xO r | HdAtom g => xI g` (`hnum_inj` by `congruence`),
  `vdecl_of : … option (positive * global_decl)`; ValueEager's `decl_of` at the spec's positive.
- Statements: ranges through `gidx_to_nat` (`f_ng`, `f_body`, `atom_loaded`, `atom_lt`, `Hng`,
  `tables_facts`, `canon_atoms`); scoping as `iscoped (gidx_of_nat (lp_ng P0))` (= `fo_scoped`).
- New helper lemmas (ValueInstance): `vngi_nat P0 : gidx_to_nat (lp_ngi P0) = lp_ng P0`,
  `f_body_add : lp_body P0 (gidx_add_nat (lp_ngi P0) k) = None`; ValueView: `Engi` (section-local).
- ValueClosHolds' `fcodes` over `gidx_add_nat ng (D + i)` (`ng : gidx`), at `lp_ngi`.
- Prototype: the WIP's hunks with `garr`/`gget_or` replaced by LazyIndex's `arr`/`get_or`, and the
  four other kinds: `ZProj`, `VCtor`, `VProjCoFix`, `VFProj`, `ctor_of`, `vcofix_step`,
  `vproj_type`, `vcofix_unfold` on gidx; `il_eqb`/`vfast_eq`/`vframes` compare ctor/ind/inst/proj
  indices with `gidx_eqb`.  `vchecks`/`vload` compute `gidx_of_nat ng` once per load.

Builds (`.vo`, -j≤8): the whole Value* chain through ValueDriverEager (incl. ValueDriverSound*/
Complete*/Verdict as E1 left them), ValueEngine/EngineView/Driver/DriverTests, EngineDriver*,
LazyEngine*Tests.  No `Admitted` in any file touched.  Step-4 grep over the mirror: `gidx_of_nat`/
`gidx_to_nat` only in statements and proofs; `gidx_of_nat` in definitions only in the prototype's
`vload`/`vchecks` (once per load).

Assumptions (partial probe, eager side only, against `scratchpad/int/probe_A.raw` = lv-INT):
`template_direct_verdict_eager` and `template_direct_verdict_block_eager` byte-identical (36 each).
The full probe needs E1's VG*/ValueLazy/ValueDriverLazy/ValueElaboration and the pipeline.

## For E1's merge

- File ownership respected: no VG*, ValueLazy, ValueDriverBlock/Lazy, ValueSpec, LazyFront*,
  ValueDepth/Origin/Cofix/Unfold/DeclCache edits on this branch since 0fe880cc0.
- `vngi_nat` (ValueInstance) is generic in the program; VG* may want the same lemma in VGInstance
  (or one in LazyFrontFacts) — not shared to keep the mirrors independent.
