# WP-V6 (a) plan: δ write-back for the verified lazy value engine

Planner: Fable, 2026-10-22.  Branch `lv-V6a` (worktree `../Rocq4All-v6a`,
from `lv-final-rebased2` @ da5059c16).  Executor: Opus.  Reviewer: Fable.
Never touch `../Rocq4All` (shared), never push.  Switch `plazy-dev`.

## 0. Summary and the decisions the user confirms

What the rows measured (`lazy/bench/RESULTS-value.md`, main table and
"Answers" §1–2) actually lose on is **not** lost sharing but the
**driver-level δ loop**: the verified lazy engine's `unfold1` is ONE δ-off
step (`VGUnfold1.vunfold1`, :48–58: `ValueUnfold.unf` at `vF P = nodelta
lp_F`, then `vwhnfc`, then a readback test), and the driver iterates it
(`ValueDriverSound.v:539–553` `vreduce`, `:710–740` `veqwhnf`).  Every δ
redex of a computation costs a walk down the accumulator nest, a re-run
of its frames, a `whnf` with a readback (`VGWhnf.vstep` :162 reads
`trbw`), a second readback (`vunfold1`'s test), two `view`s and the flex
classification.  The prototype side `evalue-on` (`ValueEngine.vunfold_on`
:451–477: the δ-ON weak head from the blocking atom) recovers the eager
numbers on every losing row but `fold_Nadd` (D_pfilter 2904 → 8.1 ms,
E2_tauto 84.5 → 0.62, fact8 576 → 113, B3_search_free timeout → 7.0,
mr_string_of_nat 89.8 → 6.4, open_add 47.9 → 11.7).  That mechanism is
exactly the kernel's `conversion.ml:584–591` ("Conversion check to rigid
terms eventually implies full weak-head reduction, so instead of
repeatedly performing small-step unfoldings, we perform reduction with
all flags on": `unfold_ref_with_args` then `whd_stack … all`) and il2's
`unfold_full` (`il2proto.ml:1647–1663`), i.e. the part of the kernel's
Zupdate/il2 `unfold_in` design that the write-back feeds.

The write-back proper (il2 `unfold_in` :991–1006 and `upd` :1539–1542;
the kernel's `Zupdate` marks, `cClosure.ml:207, 277–282, 2198–2210`)
has three parts, and in the tree machine with sealed thunks they fall
apart as follows (§2):

| il2/kernel part | here | status |
|---|---|---|
| (i) `unfold_full` / `whd_stack all` after the δ step | `unfold1` = full weak head from the blocking atom (δ on, looped) | **built** (steps S1–S5) |
| (ii) the table write-back (`ref_value_cache` + its `Zupdate`; il2 `g_val`) | the δ-on link table `vlink lp_F` (thunks memoised by `Lazy.t`) used by `unfold1`; a δ-off body table for the δ-off variant | **built**, free (same step) |
| (iii) `upd t1 v1'`: the compared side's cell updated | the driver already continues with `unfold1`'s result (functional threading; "conv state-passes the cells it updated") | already there |
| (iv) `th.t_val <- v'` seen by OTHER sharers of the thunk (`unfold_in`, `force`'s `t_dnorm` re-normalisation) | needs an identity per thunk ⇒ a store threaded through `ILLazyMachine.eval` (the M1/M2 heap machine) | **not built**; LIMIT with its measured ceiling (§2.3); design recorded (§3.6) |

**Decisions for the user (defaults in bold):**

- D1. **Scope = (i)+(ii)+(iii), pure, no store.**  (iv) is not available
  purely in the tree machine (§2.2: identities), and the il2-planned
  "silent" `CELL` (functional model, OCaml in-place write) is unsound for
  this driver (§2.2, the stale-accumulator wrong-verdict scenario), so
  it is recorded as the LIMIT whose value is the gap `evalue-on` vs
  `evalue-eager` on B2's rows (today: `fold_Nadd` only, timeout vs 76 ms).
- D2. **Which variant of (i)**, decided by the prototype ablation S0
  (§4.1): (α) a δ-OFF loop inside `unfold1` with an explicit frame
  zipper (no change to `lazy/il2`, invariant unchanged) or (β) the δ-ON
  run (the kernel's and il2's letter; needs the mixed-flags invariant
  G-mix in `lazy/il2`, §3.3).  **Default: (β) if S0 shows (α) more than
  2x slower than `evalue-on` on any of D_pfilter, E2_tauto, fact8,
  B3_search_free; else (α).**  Either way the loop and the tables are
  built first (S2), since (β) contains (α).
- D3. **The engine interface `VALUE_ENGINE` and the driver do not
  change** (no store argument): the verdict theorems' statements and
  their 36 assumptions are untouched by construction; only the instance
  module `LazyValueM` and the files under it change.  `ValueSpec.v`
  changes in Part C's prose only (departures 7 and 9), bumped to v6.14.
- D4. **Ordering with V7**: S0–S5 now on `lv-V6a`; then rebase onto
  `lv-V7` when it lands (coordinator's call) and run S6 (the extracted
  verified engine, before/after).  The pure design needs nothing of V7's
  extraction layer beyond `Thunk` as `Lazy.t` (§3.5); no trusted-base
  addition.

## 1. Where, toolchain, build

- Worktree `/home/yannick/research/computation/Rocq4All-v6a`, branch
  `lv-V6a`.  No MetaRocq build here.  Use the built `.vo` of
  `/home/yannick/research/computation/Rocq4All-final-rb2` (same base
  `lv-final-rebased2`, only `lazy/` differs; read-only): write the
  git-ignored `lazy/metarocq-config` as final-rb2's
  (`cat ../Rocq4All-final-rb2/lazy/metarocq-config`) with every `../X`
  replaced by `/home/yannick/research/computation/Rocq4All-final-rb2/X`,
  then `make -C lazy` (generates `_RocqProject`, `Makefile.rocq`; builds
  `lazy/il2` and `lazy/theories` locally).  Check first:
  `make -C lazy -f Makefile.rocq theories/ValueSpec.vo` (after
  `make -C lazy _RocqProject Makefile.rocq`).  Full `make -C lazy -j8`:
  ~3 min wall after a warm MetaRocq (FINAL.md §4), 2.8 GB.
- Bench (S0, S6): `lazy/bench` is a separate sub-project.  Add to
  `lazy/bench/Makefile` the same prepend as `lazy/Makefile` (a
  git-ignored `metarocq-config` with the absolute `-R` lines, first in
  `_RocqProject`), and run with
  `OCAMLPATH=/home/yannick/research/computation/Rocq4All-final-rb2/template-rocq:$OCAMLPATH`
  (the `BenchRows` quoting needs the template-rocq plugin; the
  Makefile's own prepend of `../../template-rocq` is empty here and
  harmless).  `make -C lazy/bench coq` re-extracts (`BenchExtract.v`,
  `ulimit -v 16000000`, tens of minutes, `extracted/` is tracked), then
  `make -C lazy/bench harness`, then `./run.sh OUT.tsv 7 60 "<sides>"`
  from `lazy/bench`; `ROWS='a|b'` filters rows; tables by
  `summarize_value.py`.  OCaml's default GC (B2's setting) for S0; both
  GC settings (`ROCQGC=1` too) for S6.
- If the rebase onto `lv-V7` brings safechecker/export changes, the
  shared `.vo` no longer match: then `./configure.sh local && make -j8
  safechecker` in the worktree (27 min, 6.7 GB) and point
  `metarocq-config` back at the local tree (relative paths, as
  `configure.sh` writes them).

## 2. Findings (read before coding)

### 2.1 What the kernel and il2 do, line by line

- Kernel, flex vs rigid (`conversion.ml:584–591`, symmetric :606–611):
  `unfold_ref_with_args` (one δ at the head) then `whd_stack` with
  `all` flags: the whole head chain is reduced by the machine.  Flex vs
  flex (:440–481): stacks compared first, then ONE side unfolded by the
  oracle and `whd_stack` at `betaiotazeta`.  Sharing: `knh` pushes a
  `Zupdate m` mark when it enters an `FCLOS` (`cClosure.ml:1370`,
  `zupdate` :277–282 locks the cell), and `whd_stack` (:2198–2210, "to
  unlock Zupdates!") runs `zip`, whose `Zupdate` case writes the weak head
  into every cell on the path (`update` :119).  The constant table
  (`ref_value_cache`) caches the body's fconstr, so its whnf is computed
  once per constant and instance.
- il2 prototype (`rocq-conv/kernel/il2proto.ml`): `eqwhnf` :1565–1618
  (flex/flex by the oracle with `upd t1 v1'`, flex/rigid by
  `unfold_rigid` = `unfold_full` :1647 unless `ROCQ_IL2_STEPWISE`);
  `unfold` :970–989 (one δ step at the blocking position, frames re-run
  by the machine at the CURRENT flags: `whnf st (case …)`), `unfold_in`
  :991–1006 (the step written into the thunk, `t_dnorm`), `force`
  :887–900 (a thunk forced at δ off and met at δ on is re-normalised,
  `delta_loop`, and written back), `refresh`/`refresh_val` :906–932
  (stale neutrals re-run: the accumulator's own structure says "blocked"
  while its thunk's content moved; `Stale` in `flex_key_st`), `upd`
  :1539–1542.  The C0 ablation (DESIGN.md :4942–4953, C291): without the
  conversion-level `upd` (NOUPD=1) stdlib's `Uint63.v` does not finish;
  with no write after the first force (NOUPD=2, "the sealed THUNK of
  today's evaluator") the rest of stdlib costs 2.79x; on MetaRocq NOUPD=1
  costs nothing.  il2's VERIFIED write-back (C291) is a plan item
  (`il2/plans/PLAN-verify-conversion.md:142`, +10–15 days), not
  implemented: "a sealed `CELL` (`get`/`set` whose model is the value,
  laws as `IL_HEAP`'s in `ILHeap.v`; `conv` state-passes the cells it
  updated, soundness of an update = the written value is a `red_F`
  reduct of the cell's decoding — the M1/M2 'silent thunk update'
  argument)".  Nothing in `il2/theories` implements a cell.
- Here: `ValueUnfold.unf` (:60–85; generic over source flags `F` and
  machine flags `F'`) replaces the blocking bodied atom by
  `apply F' (whnf F' (gcode g) []) args` — the body's code is re-evaluated
  at every unfolding (no table write-back) — and re-runs the frames at
  `F'`.  `VGUnfold1.vunfold1` instantiates `F' := vF P = nodelta lp_F`.
  `ILLazyMachine.apply` on an accumulator is `Taccu a (old ++ args)`
  (:464): δ is decided at a thunk's CREATION (the slot table `G`), never
  at use — so a δ-off value applied inside a δ-on run stays blocked
  (`fold_Nadd`: `N.add` is a δ-off argument of `fold_left`; the kernel
  decides δ at reduction time, il2proto in `whnf`/`delta_loop` :901–904).

### 2.2 Why there is no cross-sharer cell in V6a

- A Rocq cell needs an identity.  The thunks that are shared across
  consumers (environment entries of β/ζ: `shared_let`, `share_beta`,
  `dead_arg`, the accumulators' scrutinees) are created by
  `ILLazyMachine.mkthunk` (:413–416) inside `eval`; the ghost
  `option nat * il * list tvalue` carries an identity only for linker
  thunks (`Some g`).  A fresh-name supply through `eval` is a change of
  `ILLazyMachine`'s signatures and every proof over it (ILLazySound 1741
  lines, ILLazyMono 703, ILLazyTerm 2715): the M1/M2 heap machine.  Keys
  by ghost (code + environment) are not decidable (environments hold
  `unit -> tvalue`).
- il2's planned "silent" `CELL` (functional model `set c v = pure v`,
  OCaml writes in place; sound by the invariant alone) is **unsound for
  this driver**: the Rocq program's two reads of one expression are
  equal by reflexivity in every proof (`whnf_fix`, `view` determinism,
  v6.10, are what V5's completeness uses), while the OCaml program's two
  reads differ after an in-place write.  Concrete: `w2' = Taccu (TAswitch
  … th_x …)` whose scrutinee thunk `th_x` was stepped in place by the
  other side's `unfold1`; `view w2'` now reads a constructor head under
  an `FCase` frame on a relevant inductive — a plain view — against a
  constructor without frames: `vframes` answers `Some false` on
  convertible inputs.  il2proto needs `refresh`/`Stale` for exactly this,
  which a Rocq model cannot see.  So mutable state must be explicit
  (store passing) — and explicit store passing with the machine reading
  the store IS the heap machine.  Hence D1.

### 2.3 The ceiling of what (iv) would add

`evalue-eager` (every thunk memoises its δ-on weak head: the perfect
write-back) against `evalue-on` on B2's rows (RESULTS main table): within
noise everywhere except `fold_Nadd` (76 ms vs timeout), which is the
"δ at use" effect of §2.1 last item, not sharing.  S0 re-measures this
pair; the gap after S5 is the LIMIT's recorded value.

## 3. Design

### 3.1 `unfold1` = unfold_ref_with_args + whd_stack all (both variants)

Spec clause unchanged: `ValueSpec.v:795` (`unfold1_holds`, VL1c), `:811`
(`unfold1_rigid`), `:828` (`unfold1_progress`), `:1044` (`unfold1_mono`).
`unfold1 n P v = Some (Some v')`: `v'` holds a convertible term and is
`head_exposed` (a weak head modulo δ, or δ-blocked at the bottom).  The
new `vunfold1` returns, as the kernel does, the value after the δ step
AND the weak head at all flags from there, stopping only at a rigid head
or at a thunk built at δ off that the run met (variant β) / at the next
δ atom after a bounded number of internal steps (variant α never stops
early: it loops until rigid or fuel).  The driver's loop (`vreduce`,
`veqwhnf`) is unchanged in text; it iterates fewer times.

Common structure (new `VGUnfold1.vunfold1`, replacing :48–58):

```
vunfold1 n P v :=
  loop n v where
  loop 0 _ := None
  loop (S k) v :=
    match unf_step k P v with            (* α: unf at (lp_F, vF P); β: unf at (lp_F, lp_F) with Gon P *)
    | None => (* bottom atom has no body at lp_F: rigid *)
        match vwhnfc k P v with           (* cofix-under-projection steps, as today *)
        | Some w => if w == v (same structure test: is_same_head) then
                      (match trbw w with Some _ => Some (Some w) | None => None)
                    else loop k w
        | None => None end
    | Some w => if is_bot w then None else loop k (force_val w)
    end
```

Exact shape to settle at S2 so that `unfold1c_mono` goes through:
keep today's exit test (`trbw` defined) and today's `vwhnfc` at the exit
only (one readback per call, not per step).  The distinction
"stepped / rigid" (`Some (Some _)` / `Some None`) is: `Some None` iff the
FIRST `unf_step` declines and `vwhnfc` is the identity (today's
`vunfold1_none`); otherwise `Some (Some w)`.

Variant α (δ-OFF loop with a frame zipper): `unf_step` is a zipper-based
`ValueUnfold.unfz`: descend the accumulator nest ONCE pushing the frames
(`TAswitch`'s stored `ci pars pr brs env` + args, `TAproj p` + args,
`TAfix`'s `Tpap fn pre true` + args) onto an explicit list; step the
bottom atom (`apply F' (force_val (gget bodies g)) args`, see 3.2); if
the result is again a bodied-atom neutral, step again WITHOUT re-running
frames; when the bottom is no longer a δ-atom neutral (constructor,
rigid, a nest), re-run the innermost frame only (the three re-run
expressions of `unf`, :68–82) and continue with the frames above as the
new nest's zipper.  Per δ step O(1) amortised, like the kernel's stack.
Invariant unchanged (`twf (vF P)`), no `lazy/il2` edit; the proofs are
`unf_sound`'s per-frame lemmas (`rerun_force` :244, `dsubst_switch_snoc`,
the `TAproj`/`TAfix` re-run cases of `unf_sound_mr` :253–335) composed
along the zipper.

Variant β (δ-ON run, the kernel's/il2's letter): `unf_step` is
`ValueUnfold.unf (lp_F) (lp_F) mr gcode k (Gon P)`: the bottom atom's
δ-ON slot (`vlink lp_F`'s memoised thunk, `tlink_slot` :558–561) applied
to the args and the frames re-run at δ ON by the machine; the result's
thunks force at δ on.  Values become MIXED (δ-off atoms and δ-on
thunks): §3.3.

### 3.2 The tables (part (ii), both variants)

`VGInstance.vprog` (:48–55) gets, for the lazy instance, the δ-on link
table `vp_Gon : gtab := vlink lp_F n (vp_P P)` (β) and/or the δ-off body
table `vp_bodies : gtab` (α) whose slot `g` (for `f_delta lp_F g`) is the
LOCAL thunk `Tthunk (None, gcode g, []) (delay (fun _ => whnf (vF P) mr n
(vlink (vF P) n P0) (gcode g) []))` — a `tw_thunk` with `og = None`
(closed code, `iclosed 0 (gcode g)` from `fo_gcode_ok`), so it is `twf
(vF P)` and `unf` may embed its forced content.  `unf`'s `TAid` case
becomes `apply F' (force_val (gget T g)) args` with `T` the table; by
`Thunk.force_delay` this is today's expression, so `unf_sound` :336
changes by one rewrite.  Build the tables in `vload` (:92–98; the
`mkvprog` call), lazily (nothing is forced at load).  Kernel:
`ref_value_cache`; il2: `g_val` (:255).

### 3.3 The mixed-flags invariant G-mix (variant β only)

`ILLazyInv.twf` (`lazy/il2/ILLazyInv.v:58–135`) depends on the flags `F`
in: `twa_id` (:97, `f_delta F g = false`: a blocked atom is not δ at F),
`tw_thunk` (:75 `Some g → f_delta F g = true`; :79–80 the content decodes
to an `ired F` reduct of the payload), and the non-δ components
(`pap_ok`, `twa_clos`, `twa_let`, `twa_fix`, `twa_proj`, `twa_switch`:
β/ζ/fix/ι/proj, identical for `F` and `nodelta F`).  A δ-off value is
not `twf lp_F` (its blocked atoms) and a δ-on value is not `twf (nodelta
lp_F)` (its thunks).  `ILLazySound.v` uses `f_delta` only in the table
lemmas (:1702, :1724, `tlink_ok` :1723): the soundness proofs never use
`twa_id`'s condition; it is consumed by the normal-form lemma
`LazyReadbackFacts.trbw_hnf` (:869, via `ihn_atom` :630), which the lazy
instance already consumes at `nodelta` through
`ValueOrigin.ihnf_nodelta_split` (:693).

Generalise, in place (the "edits listed" of the reviewer checklist):

- `ILLazyInv.v` Section `Inv`: `Variables (F : flags) (dA : nat -> bool)
  (Ft : flags) (mr) (glob)`.  `twa_id : dA g = false -> …`; `tw_thunk`:
  `Some g => f_delta Ft g = true` and `ired (mr_rd mr) glob Ft T u`;
  everything else at `F`.  `gtab_ok` likewise.  Old = `twf F (f_delta F)
  F`.  New lemmas (in `ValueOrigin.v` Part 1, next to `ired_mono_flags`
  :93, where `flags_le` :68 and `nodelta` :102 live): `twf_mono_Ft`
  (`flags_le Ft Ft' → twf F dA Ft v → twf F dA Ft' v`), `twf_mono_dA`
  (`(∀g, dA' g = true → dA g = true) → twf F dA Ft v → twf F dA' Ft v`),
  `twf_delta_irrel` (`twf (nodelta F) dA Ft v ↔ twf F dA Ft v`: no clause
  reads `f_delta F`).  Consequences: a δ-off value (`twf (nodelta F)
  (fun _ => false) (nodelta F)`, today's) is `twf F (fun _ => false) F`;
  a δ-on value (`twf F (f_delta F) F`) is `twf F (fun _ => false) F`.
  The lazy instance's invariant is **`twf lp_F (fun _ => false) lp_F`**
  ("any atom may be blocked, every thunk's content is a reduct at lp_F");
  the eager instance keeps `twf lp_F (f_delta lp_F) lp_F`.
- `ILLazySound.v` sections (`Basic` :174, `Unfold` :319, …, the mutual
  `*_spec` definitions and `all_spec_all` :1630): machine at `F`, invariant
  `twf F dA Ft`, two hypotheses: `HdA : ∀g, f_delta F g = false → dA g =
  false` (an atom the machine builds is an atom of the invariant) and
  `HFt : (∀g, f_delta F g = true → f_delta Ft g = true) ∧ (∀t u, ired … F
  t u → ired … Ft t u)` (a thunk the machine builds, and every reduction
  it performs, is at `Ft`).  Every conclusion `ired … F` becomes
  `ired … Ft` (the relation `R` of the specs).  `eval_sound` :1643,
  `apply_sound` :1651, `force_val_sound` :1657, `whnf_sound` :1665 keep
  their shapes.  `tlink_ok` :1723: the table at `F` is `gtab_ok F dA Ft`
  under `HdA`/`HFt`.  Instantiations used downstream: old `(F, f_delta F,
  F)` with trivial hypotheses; lazy δ-off runs `(nodelta lp_F, fun _ =>
  false, lp_F)` (`HdA` trivial, `HFt` = `nodelta_le` + `ired_nodelta`);
  the δ-on run `(lp_F, fun _ => false, lp_F)` (both trivial).  With
  `twf_delta_irrel` the two lazy instantiations share one invariant.
- `ILLazyMono.v`: no `twf` (0 occurrences): untouched.  `ILLazyTerm*.v`
  (halting, 126 occurrences): arity port only, old instantiation.
- `LazyReadbackFacts.v`: `trbw_sound` :606 (`ired Ft`), `trbw_hnf` :869
  concludes `ihnf (mr_rd mr) (flags_of dA F) u` — state it as: `ihnf` at
  the flags `F` with `f_delta := dA` (define `with_delta F dA` next to
  `nodelta`; `nodelta F = with_delta F (fun _ => false)`), so the lazy
  instance gets `ihnf (nodelta lp_F)` directly and `ihnf_nodelta_split`
  applies as today; the eager instance gets `ihnf lp_F` as today.
  `trbw_head_normal`, `trbw_not_ctor` :872–880 likewise.
- `ValueUnfold.v`: Section `Unf` takes `(F F' : flags)`; now also `dA Ft`
  for the invariant with `F' ≤δ Ft` and `HdA`; `unf_sound` :336 concludes
  `ired rd glob F X U` already (the source flags) — keep, it is `Ft =
  lp_F`.  `unf_decline` :382 / `unf_progress` :462 use `twa_id` through
  `iflex`: re-prove with `dA = fun _ => false` (a decline is on an atom
  with no body at `F` = `lp_F`, tested by `unf` itself, :65).
- `ValueOrigin.v` (`vrep_at` :236–241, `vrep_twf` :366, `vflags delta`),
  `VGInstance.v` (`vholds` :172–176: `twf (vF P) …` → `twf lp_F (vdA P)
  lp_F` with `vdA P := if vp_delta P then f_delta lp_F else fun _ =>
  false`; the `if b then F else nodelta F` lemmas :321, :342), and the
  reading environment: `renvb (vp_delta P)` (:132–146) reads the witness
  chain at δ off for the lazy instance; a δ-on reduct inside a thunk needs
  the δ-on reading, so the lazy `vholds` uses `renvb true` (the δ-off
  chain is included: `reds_renv_incl`, used at `VGUnfold1.v:107`).  Then
  the VG* files (33 files name `twf`; counts in §4 S3) are ported: the
  machine lemmas they call are the generalised ones at the instantiation
  of the run they describe.
- Port recipe for the arity: every `ILLazyInv.twf X mr glob` →
  `ILLazyInv.twf X (ILRed.f_delta X) X mr glob` (eager/old) or the
  instance's triple; `Local Notation`/`Abbreviation` lines
  (`ValueUnfold.v:235, 365`, `LazyReadbackFacts.v:427, 746`) absorb most
  uses.  Mechanical; do it file by file in `_RocqProject.in` order.

### 3.4 How the engine, `unfold1` and the driver thread it

Nothing is threaded: there is no store.  `prog` carries the tables
(3.2), built at `load`; `unfold1 n P v` reads them.  `VALUE_ENGINE`
(`ValueSpec.v`) keeps every signature; `ValueDriverSound*.v`,
`ValueDriverComplete*.v`, `ValueDriverLazy.v`, `ValueDriverEager.v` are
not edited.  `LazyValueM` (`ValueLazy.v:60–80`) keeps `unfold1 :=
VGUnfold1.vunfold1`; its three theorems (:405 `unfold1_holds`, :417
`unfold1_rigid`, :699 `unfold1_mono`) keep their proofs' shape over the
new `unfold1c_*`.  `EagerValueM` (`ValueEager.v`) is untouched except
the arity port (β).

Lemmas that change (β): the `unfold1c_*` of `VGUnfold1.v`; the
`whnf_*`/`apply_*`/`plug_*`/`view_*` instance proofs only through the
invariant's name (same machine lemmas, generalised).  Lemmas that stay:
every driver lemma; `ValueSpec` clauses; `whnf_fix`/`whnf_idem` (force
and the cofix loop are unchanged); `fast_decode` (`vfast = false`,
`VGOps.v:349`); `load_*` (loaded values are today's δ-off values, lifted
by `twf_mono_*`); `load_total` (VL3) through the old instantiation.

### 3.5 Extraction (V7) and the store

The design is pure: the only "cells" are `Thunk.thunk` suspensions
(`lazy/il2/Thunk.v`: the sealed carrier, `Extract Inductive thunk_ =>
"Lazy.t" …`), which V7 already realises; the tables are `gtab` tries of
thunks.  No `ref`, no persistent array, no trusted-base addition; V7's
`TRUSTED.md` is unchanged by V6a.  The ghost `Tthunk [1]` stays (as V7
keeps it for the fast test).  If (iv) is ever built (§3.6) its store
would be `ILHeap.IL_HEAP` (`lazy/il2/ILHeap.v`: `TreeHeap`, a pure
positive trie, no trusted base; or il2's persistent array
`il2/src/extracted/rt/il2_heap.ml` as a trusted-base addition for O(1)).

### 3.6 The cell, for the record (not built)

Data: `Tthunk (loc, code, env) th` with `loc : positive` allocated by
`mkthunk` from a counter threaded through `eval`; store `S : heap tvalue`
threaded through `eval`/`apply`/`force_val` (reads: `get S loc` before
`Thunk.force`); `unfold1` writes `set S loc v'` at the blocking thunk and
at every thunk on the path (the kernel's `Zupdate` marks), and the
driver's `upd` at the side's thunk.  Law (il2's): the written value is
`twf` and decodes to an `ired Ft`-reduct of the location's payload
decoding — `tw_thunk`'s own clause, so the invariant is closed under the
write (the "silent thunk update" argument, made explicit).  Stale
accumulators are impossible in Rocq since every read goes through `S`.
Estimate 3–4 weeks (ILLazyMachine/Sound/Mono/Term + the VG port);
acceptance would be `fold_Nadd` and any new row where `evalue-eager`
beats the lazy side by more than noise.

## 4. Steps

### S0 — prototype ablation (0.5–1 day; decides D2)

1. `lazy/theories/ValueEngine.v`: add `vunfold_off_loop` (α without
   zipper: `vunfold_all`'s shape :483–491 over `vunfold1` :417) and
   `vunfold_offz` (α with the zipper, ~60 lines, same cases as
   `vunfold1`, frames as an explicit list, the three re-run expressions
   verbatim); keep `vunfold_on` and add `vunfold_on_loop` (= `vunfold_all`
   over `vunfold_on`).
2. `lazy/theories/ValueEngineView.v`: modules `LazyOffLoopValueOps`,
   `LazyOffZValueOps`, `LazyOnLoopValueOps` (copies of `LazyOnValueOps`
   :219–233 with `unfold1 := unfold1_with <step>`).
   `lazy/bench/BenchV4Block.v:383–385`: `Module VOL := Block
   LazyOffLoopValueOps` etc.; `BenchAll.v:49–58`: modes 3, 4, 5;
   `harness.ml:156–158`: sides `evalue-offloop`, `evalue-offz`,
   `evalue-onloop`.
3. Build per §1 (re-extraction), run `ROWS='D_pfilter|E2_tauto|fact8|B3_search_free|mr_string_of_nat|open_add|fold_Nadd|C2_vrev|share_beta|shared_let|dead_arg|A1_fin_proofs|mul100|church_exp|map200'
   ./run.sh results/v6a-s0.tsv 7 60 "old evalue evalue-eager evalue-on evalue-onloop evalue-offloop evalue-offz"`.
4. Acceptance: a table in `lazy/bench/RESULTS-value.md` (new section
   "V6a S0"), verdict column identical across sides; the D2 rule
   applied and written down (which variant; the four rows' ratios).
   Also record `evalue-onloop` vs `evalue-on` (the internal loop's
   worth) and `evalue-eager` vs the best lazy side (the (iv) ceiling).

### S1 — G-mix in `lazy/il2` and the readback (β only; 2–3 days)

`ILLazyInv.v`, `ILLazySound.v`, `ILLazyTerm*.v` (arity), `LazyReadbackFacts.v`,
`LazyReadbackWhnf.v`, `LazyEngineProofs.v`, `ValueOrigin.v` (the three
`twf_mono_*`/`twf_delta_irrel`, `with_delta`), `ValueUnfold.v` as in
§3.3.  Acceptance: `make -C lazy -j8` through `ValueUnfold.vo` with the
OLD instantiation everywhere downstream (nothing else changed yet);
`grep -n "Admitted\|admit\." lazy/il2/*.v lazy/theories/*.v` empty; the
new lemmas stated as in §3.3; `git diff --stat lazy/il2` listed in the
packet.

### S2 — tables and the loop (both variants; 1–2 days)

`VGInstance.v` (`vprog` fields, `vload`), `ValueUnfold.v` (`unf` reads the
table; α: `unfz` and its lemmas `unfz_sound`/`unfz_decline`/`unfz_mono`,
`unfz_none_iff` mirroring :336/:382/:480/:530), `VGUnfold1.v` (the loop
of §3.1, `vunfold1_some`/`vunfold1_none` restated).  Acceptance: the
file builds; `ValueDriverTests.v` (lazy/eager/old agree) passes
unchanged.

### S3 — the instance port and the clauses (α: 1 day; β: 3–4 days)

β: `VGInstance.v` (`vholds` at `(lp_F, fun _ => false, lp_F)`, `renvb
true`), then in `_RocqProject.in` order the files naming `twf`:
VGOps 6, VGWhnf 6, VGInject 7, VGView 2, VGSteps 7, VGClosHolds 16,
VGPlugHolds 5, VGViewHolds 37, VGHeadFixed 10, VGIdem 6, VGFrozen 1,
VGLoadTotal, VGFlex, VGUnfold1 2 (the `Value*` twins of the eager side:
arity only).  Then `VGUnfold1.unfold1c_holds`/`_rigid`/`_progress`/
`_mono` for the loop (induction on the fuel: `cumul_Trans` as at :134,
the last step's decline for `_rigid`, `vloop_tle`'s pattern :166 for
`_mono`).  Acceptance: `make -C lazy -j8` green; `ValueLazy.v`'s
`LazyValueM_check` ascription (:744) unchanged.

### S4 — the review surface (0.5 day)

- `lazy/gates/repro/v6a_pa.v`: `Print Assumptions` of
  `ValueDriverLazy.template_direct_verdict_lazy`,
  `ValueDriverEager.template_direct_verdict_eager` and the term-level
  `template_direct_verdict` (FINAL.md §3/§4's names); sorted lists diffed
  against FINAL.md's 36 (identical, no `L.*`, no new axiom).  Run with
  `rocq c -R … ` as `_RocqProject` gives (or `make -C lazy -f
  Makefile.rocq gates/repro/v6a_pa.vo` after adding it to
  `_RocqProject.in` temporarily).
- `grep -n "^Axiom\|^Parameter" lazy/theories/*.v lazy/il2/*.v` outside
  `EngineSpec.v`/`ValueSpec.v` empty; `Admitted` empty.
- `lazy/theories/ValueDriverTests.v`: unchanged tests pass.

### S5 — documentation (0.5 day)

`ValueSpec.v` header: v6.14 note (the clause texts of `unfold1`
:363–372 and VL1c's "Instance" sentence: the full weak head; Part C
departures 7 (:1127) and 9 (:1136) rewritten per §0's table).
`VALUE_PLAN.md` §WP-V6 (:928–940): (a) done as this plan, the LIMIT (iv)
with its number; "No δ write-back" at :1374 item 3 rewritten.
`lazy/gates/WP-V6a.md` (the packet, WP-V5.md's shape): what changed, the
`git diff --stat lazy/il2` list, the measured tables, Print Assumptions,
LIMITs.  `FINAL.md`: a short "V6a" paragraph.  Commit.

### S6 — the verified engine measured (after the rebase onto `lv-V7`; 1 day)

Rebase `lv-V6a` onto `lv-V7` (`git rebase lv-V7`; conflicts expected in
`lazy/_RocqProject.in`, `VALUE_PLAN.md`, possibly `ValueLazy.v` if V7
adds extraction directives there: keep both).  Rebuild (§1 last item if
needed).  With V7's harness side for the extracted `LazyValueM`
("evalue-verified" or whatever V7 names it): run B2's rows BEFORE
(V7's own numbers at its tip, or `git stash` of S2–S3 is not possible
after the rebase — use V7's recorded table) and AFTER (this branch), 7
reps, both GC settings; plus the prototype sides of S0 for reference.
Acceptance (VALUE_PLAN WP-V6): on D_pfilter, E2_tauto, fact8,
B3_search_free, mr_string_of_nat, open_add the verified lazy side is
within 2x of the verified eager side (if V7 extracts both) or of
`evalue-eager`; no row regresses by more than noise (5 %, medians);
verdicts identical across sides; `fold_Nadd` recorded as the LIMIT
(iv)/(δ at use).  Tables into `RESULTS-value.md` and `WP-V6a.md`.

### S7 — follow-up, not in V6a: δ at use for applied atoms

`ILLazyMachine.apply`'s `Taccu (TAid g) old` arm consults `G`: if the slot
is a thunk (δ on at this run's flags) apply its forced value instead of
extending the accumulator (the kernel's `knr` on `FFlex` at the current
flags; il2proto `delta_loop`).  Changes `apply_sound`/`apply` mono and
the VG lemmas on `vapply`; fits G-mix (`(lp_F, fun _ => false, lp_F)`).
2–3 days.  Acceptance: `fold_Nadd` decided within 2x of eager.  Without
(iv) the re-normalisation is recomputed per force (il2's NOUPD=2 regime);
measure before adopting.

## 5. Deviations from the kernel and il2, with reasons

1. **No cross-sharer write-back** (kernel `Zupdate` into shared `FCLOS`
   cells; il2 `unfold_in`/`t_dnorm`): identities need the heap machine;
   the silent cell is unsound here (§2.2).  Thread-level (`upd`) and
   table-level write-back are kept, functionally.
2. **Flags at creation** (kept from v6): a δ-off thunk met by the δ-on
   run stays blocked and is stepped by the next `unfold1` (variant β) —
   the kernel re-decides δ at each `knr`; il2proto re-normalises in
   `force`.  Cost: one `unfold1` call per such thunk, quadratic on deep
   nests of δ-off arguments (`fold_Nadd`).  S7 is the kernel-faithful
   repair for applied atoms.
3. **Variant α runs the full weak head at δ OFF** (if chosen): not the
   kernel's `all`; chosen only if the numbers say the driver round trip,
   not the flags, was the cost.  The loop is il2's `unfold_full` loop;
   the zipper replaces il2proto's re-descent per step (`unfold` :970
   recurses from the top each time) by the kernel's stack discipline.
4. **The internal loop's exit test reads back once** (today's DEPARTURE
   in `VGUnfold1.v:12–24`, kept for `unfold1_mono`).
5. **One mixed invariant instead of per-run flags** (β): il2's `twf` is
   at one flag set; here atoms, thunks and the machine run get separate
   flags because the lazy instance mixes δ-off and δ-on values in one
   program.  Justified by the proof that ILLazySound never uses the
   atom's non-δ-ness (§3.3).

## 6. Risks

- G-mix's arity port touches 38 files; mechanical but wide.  Mitigation:
  `Local Notation` per file, build file by file; S1 first with the old
  instantiation so that the generalisation is validated before any
  instance changes.  Fallback if `ILLazySound` resists (a proof that
  really uses `twa_id`'s condition): variant α.
- `unfold1c_mono` for the loop: the loop's exit depends on `unf`'s
  decline (fuel-independent, `unf_none_iff`) and on `vwhnfc`'s cofix test
  (readback-based: the `tle` argument of `vloop_tle`).  If an
  intermediate value's readback is undefined at the smaller fuel, use
  today's exit test shape (test `trbw` at the exit only).
- `renvb true` for the lazy `vholds`: the `holds_conv_ctx`/`holds_lift`
  proofs read the chain through `rep_k`; check `VGInstance.v:300–345`
  (the `if b` lemmas) before changing.
- Bench re-extraction time/memory (tens of GB virtual): run with the
  Makefile's `ulimit`; if BIG_ENV rows fail, extract the S0 rows only
  (`gen_rows.py` has the row list).
- V7 conflicts at the rebase (`ValueLazy.v`, `_RocqProject.in`): keep
  V7's extraction lines; V6a's changes are in VG*/il2 files V7 does not
  edit.

## 7. Estimate

S0 0.5–1 d; α path: S2 1.5 d + S3 1 d + S4/S5 1 d = 4–5 d total;
β path: S1 2–3 d + S2 1–2 d + S3 3–4 d + S4/S5 1 d = 8–11 d total; S6 1 d
after V7.  Review at: after S0 (the D2 decision), after S3 (the proofs),
after S6 (the numbers).

## 8. Reviewer checklist (every step)

- `grep -n "Admitted\|admit\." lazy/theories/*.v lazy/il2/*.v` empty;
  `grep -n "^Axiom\|^Parameter"` outside `EngineSpec.v`/`ValueSpec.v`
  empty.
- `EngineSpec.v` unchanged; `ValueSpec.v` changed in prose only (diff
  shows comments and the version note; no `Axiom`/`Definition` line).
- `Print Assumptions`: 36, identical to FINAL.md's lists, for the three
  theorems of S4.
- `lazy/il2`: diff limited to the files of §3.3 (β) or empty (α).
- Driver files (`ValueDriver*.v`) unchanged.
- Numbers: medians of 7, both GC settings at S6, verdict column complete
  and identical across sides, the LIMIT (iv) row(s) named.
