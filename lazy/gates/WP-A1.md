# WP-A1 — core move (packet)

Source: `proof-lazy-vm-compute/il2/theories` at `726cc743` (read only).
Target: `lazy/il2/`, logical name `IL2` (`-R il2 IL2` in
`lazy/_RocqProject.in`).

## What was done

- 25 of the 27 A1 files copied **byte-identical**: `IL ILAcyc ILAcycBase
  ILDecode ILGlobals ILHeap ILInv ILLazyDecode ILLazyInv ILLazyMachine
  ILLazyOrd ILLazySound ILLazyTerm ILLazyTermBase ILLazyTermInst ILMachine
  ILRed ILRunEnd ILSim ILSimRows ILStepCalc ILStepHeap ILStepLemmas ILStrong
  Thunk`.
- `ILReadback`, `ILLazyReadback` dropped: no moved file imports them once
  `ILLazyMono` is split (checked on the `From IL2 Require` graph).
- `ILLazyMono.v` split: the core half (il2's §1-7, §10, §11: `tle`,
  `eval_mono` … `tlink_mono`, `tle_tdec*`, `eval_mono_loose_false`) is in
  `lazy/il2/ILLazyMono.v` (703 lines); il2's §8 (`trb_mono` and friends,
  over the force-mode readback, class A2-defer) and §9
  (`plazy_lazy_tree_mono`, `plazy_lazy_mono_tree`, the pipeline, WP-B1)
  are not carried.  Imports `MetaRocq.Utils.utils`, `MetaRocq.PCUIC.PCUICAst`,
  `ILLazyReadback`, `TransSyntax TransRed TransTables TransPcuicFast
  TransPipeLazy TransPipe` removed; a 4-line comment records the split.
- `.gitignore`: `/lazy/_RocqProject` (generated, was missing).
- 26 files, 17,134 lines.

## Checks

- `opam exec --switch=plazy-dev -- make -C lazy clean; opam exec
  --switch=plazy-dev -- make -j8 lazy`: rc 0, 27 files compiled
  (26 il2 + `EngineSpec`), 44 s wall; warnings only (deprecated
  `Notation` abbreviations, `register-all`, nested-scheme notices; il2's
  dune flags silenced the last two families).
- `diff -r -x '*.vo*' -x '*.glob' -x '.*' il2/theories lazy/il2`: only
  `ILLazyMono.v` differs (the comment, the import lines, §8-§9 deleted),
  plus `Only in il2/theories` for the files not moved.
- `grep -n "Admitted\|admit\." lazy/il2/*.v lazy/theories/*.v`: empty.
  `Parameter`/`Axiom` occur only inside `Module Type IL_HEAP`
  (`ILHeap.v:38-55`) and `Module Type THUNK` (`Thunk.v:35-42`).
- `Print Assumptions` (scratch file, `rocq c -R il2 IL2 -R ../utils/theories
  MetaRocq.Utils -R ../common/theories MetaRocq.Common`):
  `ILLazySound.whnf_sound`, `ILLazyTerm.eval_halts`,
  `ILLazyMono.eval_mono`, `ILLazyMono.whnf_mono`, `ILLazyMono.tlink_mono`,
  `ILLazyTermInst.eval_halts_c`, `ILLazyTermInst.halts_env_c`: each
  `Closed under the global context`.

## Statements (verbatim, unchanged from il2)

```
Theorem whnf_sound : forall n G t env, gtab_ok G -> Forall twf env ->
  iclosed (length env) t = true -> ifix_ok t = true ->
  whnf F mr n G t env <> Tbot ->
  twf (whnf F mr n G t env) /\ (forall og th, whnf F mr n G t env <> Tthunk og th) /\
  forall es, tdecs env es -> exists u, tdec (whnf F mr n G t env) u /\ ired rd glob F (dsubst es 0 t) u.

Theorem eval_halts : forall T, Acc (fun u v => cred (mr_rd mr) glob F v u) T ->
  forall k t, dsubst [] 0 t = T -> iclosed 0 t = true -> ifix_ok t = true -> Forall (fun g => g < k) (atoms_of t) ->
  exists h, forall M n, h <= M -> h <= n ->
    whnf F mr n (tlink F mr gcode k M) t [] <> Tbot /\
    hh (tlink F mr gcode k M) k (whnf F mr n (tlink F mr gcode k M) t []).

Theorem eval_mono : forall n n' G G' t env env' args args', n <= n' -> gtle G G' -> tles env env' -> tles args args' ->
  tle (eval F mr n G t env args) (eval F mr n' G' t env' args').
```

## Not carried

- il2's dune-era checks `heapseal` (every proof file recompiled against an
  opaquely sealed `ILHeap`) and `thunkseal` (`Thunk.v`'s carrier private,
  named nowhere else, realised as `Lazy.t`, no `Obj.magic`) are dune
  rules (`il2/theories/dune`) with shell scripts; there is no dune here,
  so they are not run.  `Thunk.v` (the `THUNK` module type and its
  sealed realisation) is byte-identical to il2's.
- il2's compile flags `-w -register-all -w -notation-overridden` are not
  set (warnings only).
