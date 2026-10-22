# Final rebase of lv-GIDX onto unified-import e4636bf62 (branch `lv-lazy-pr`)

Record of the real rebase, following the trial (`lv-rebase-trial`,
`lazy/gates/REBASE-TRIAL.md` there, fix-up bbef0bc6a).  Worktree
`../Rocq4All-pr`, from lv-GIDX e95968328 (saved as `lv-lazy-pr-orig`), onto
`origin/unified-import` e4636bf62 (unchanged since the trial), old base
b3da157c7.  Switch `plazy-dev`, -j8.  Never pushed.

## 1. Commands

```sh
export GIT_CONFIG_COUNT=2 GIT_CONFIG_KEY_0=rerere.enabled GIT_CONFIG_VALUE_0=true \
       GIT_CONFIG_KEY_1=rerere.autoupdate GIT_CONFIG_VALUE_1=true   # never .git/config
sh /usr/share/git/rerere-train.sh b3da157c7..HEAD
git rebase --rebase-merges --onto origin/unified-import b3da157c7   # 663 todo steps
```

then the trial's helper loop at every stop, with two changes: (a) an unmerged
file that upstream did not change since b3da157c7 takes the original merge's
blob (generalises the `lazy/bench/_build/*` case: for such a file the rebased
tree must equal the original one); (b) at a stopped `merge` it concludes with
`git commit -C <orig>` before `git rebase --continue` (after a resolution by
`git checkout <orig> -- f`, `rebase --continue` refused with "you have staged
changes" and the first loop spun; the loop now also stops when `done` does not
advance).

## 2. Conflicts

All 76 merges kept, 532 commits (`origin/unified-import..` before the fix-up),
as on lv-GIDX (`b3da157c7..e95968328`).  Stops, all at merges:

| merge (original) | files | resolution |
|---|---|---|
| f568f9e09 (fully-annotated-syntax into lazy-port) | `.gitignore`, `Makefile`, `configure.sh`, `PCUICGuardCondition.v`, `safechecker/_RocqProject.in` | rerere (the trial's hand resolution) |
| 6712ca97d (lv-V2 into lv-Mb) | `lazy/_RocqProject.in` | rerere |
| 3d459cff5 (lv-Mb into lv-V2) | `lazy/_RocqProject.in` | no rerere record: the original merge's blob (upstream does not touch `lazy/`) |
| 02c607cf6, 1a4b62b0a, aeb72eed0 | `VALUE_PLAN.md` | rerere |
| 25f6d33fe, 809b75918, 86843916b | `lazy/_RocqProject.in` | rerere |
| 30cd1a3ba (lv-V6a) | `bench/extracted/BenchRows.ml`, `bench/harness.ml`, `ValueSpec.v` | rerere |
| 564610c4d (lv-V7-front) | `_build/harness.ml`, `WP-V7.md`; `_build/harness` | rerere; binary: original merge's blob |
| b246fed96 lv-V7-decl, 914ea8446 lv-V67→KP-A, 198a60b1c lv-INT→GIDX | `lazy/bench/_build/harness` (binary) | original merge's blob (rerere cannot record binaries) |
| 3f4572774 (lv-KP-B) | `WP-KP.md`, `ValueDriverCompleteB.v`, `ValueDriverSoundC.v` | rerere |
| 2fc6f18d0 (lv-KP-A into lv-INT) | `WP-KP.md`; `_build/harness` | rerere; binary: original merge's blob |

The five binary conflicts are the trial's four plus the new lv-INT→GIDX merge.
At every stop each staged file equals the original merge's version or is a
file upstream changed (the loop's check printed nothing).

**Per-file equivalence** (rebased tip 0270e3f1b before the fix-up): for every
file, if upstream did not change it (b3da157c7..e4636bf62) it equals
e95968328's; if we did not change it (b3da157c7..e95968328) it equals
e4636bf62's; the 7 files both changed (`.gitignore`, `Makefile`,
`pcuic/_RocqProject.in`, `pipeline/run_tests.sh`, `safechecker/_RocqProject.in`,
`TemplateAnnotationSearch.v`, `TemplateIndCheck.v`) have the same sorted
+/- lines in `diff(e95968328, tip)` as in `diff(b3da157c7, e4636bf62)`, except
the `Makefile` `.PHONY` line (+`lazy`), as in the trial.
`git diff --stat origin/unified-import tip` = 844 files, +779495 −272 = the
numbers of `b3da157c7..e95968328`.

## 3. Fix-up (aad1a563e, one commit)

bbef0bc6a cherry-picked unchanged (auto-merged in `_RocqProject.in`,
LazyFront*, ValueDeclCache, ValueEngine): `PCUICNormalSyntax.*` renames
(EngineDriver, EngineSpec, Red1aMeta, ValueDriverCompleteA/A2/C3,
TemplateConversionEngineHeads), `common/theories/EnvMap.v` moved verbatim to
`lazy/theories/EnvMap.v` with its 8 importers, the four removed PCUIC lemmas in
`lazy/theories/PCUICRetainedLemmas.v`.  **No extension was needed**: the
KP-review and WP-GIDX code (il2, LazyFront*, Value*, VG*, LazyIndex) uses none
of the renamed or removed names beyond those (grep, then the full build:
safechecker, the 126 `lazy/` files, pipeline, no error).

## 4. Acceptance (at the fix-up, re-checked at the final tip)

- **Assumptions**: lv-INT's `Probe.v` (18 `Print Assumptions`), output
  byte-identical to lv-INT's and to the WP-GIDX review's `probe.raw` (1142
  lines; 36×8, 40×4, 41×6).
- `unified_main_bounded_sound`, `unified_main_sound` (`Check`, `Set Printing
  All`), `Print unified_main_bounded`: byte-identical to upstream's own build
  (worktree `unified-import`, its `.vo` read only; also identical to the
  trial's record).
- No `Admitted`/`admit` added (`git diff origin/unified-import` over `*.v`).
- `make -C pipeline test`, `R4A_ENGINE` empty/`lazy`/`eager`: `failures: 0`
  each, 113 verdict lines each, identical verdicts across the engines, and
  equal to the lv-GIDX review's run plus upstream's new tests
  (`record_dep_proj`, `ctor_param_conv`, `ctor_param_type1`) and step 8
  (lean4export's reader, Lean 4.33.1).
- **Fallback counts** (instrumented `ValueElaboration.ml`, int/count.sh on
  this tree): on the manifest inputs and Lean fixtures of lv-INT's count,
  lazy 161/0/0 and eager 161/0/0 (accepted/rejected/fallback), every line
  identical; upstream's three new tests add 20 accepted, 0 fallback per engine.
- Bench: `extracted/` regenerated from scratch on the rebased tree
  (44925d6d7, see §5); harness builds and runs (53 rows; old/elazy/evalue/
  vlazy/veager on `applications_8` agree).

## 5. Commits on top of the fix-up (coordinator, after acceptance)

- 41c24f60a: WP-GIDX review (cherry-pick of 877fc93fb, accept).
- 2792d0b8b: review nits N2 (comment at `ILMachine.v` `OPgetglobal`: proof-only
  machine), N3 (`WP-GIDX.md` §7: the `Nat0.add`/`PeanoNat.eqb` callers), N5
  (plan F7: 2 min 15 s).
- 44925d6d7: S1, `share_literals.py` idempotent (marker line; an
  already-shared file is left unchanged), `extracted/` regenerated
  (`rm -rf extracted _build && make coq && ./build_harness.sh`): no
  self-aliases; upstream's removed lemmas no longer extracted.
- 81cbd595d: `lazy/bench/_build/` no longer tracked (git-ignored, with
  `_build-unary/`); `extracted/` stays tracked; README build instructions.
- After these: `make -C lazy`, `make -C pipeline` and the three test runs
  again: `failures: 0`, verdicts unchanged; the probe again byte-identical.

## 6. Timing

Rebase: seconds per segment, ~10 min wall in all (incl. the stuck first loop).
Build: `make -j8 safechecker` 24:06, `make -j8 lazy` 3:12, `make -C pipeline`
0:48, probe 6:59, bench `make coq && ./build_harness.sh` 5:02, tests ~1 min
per engine.
