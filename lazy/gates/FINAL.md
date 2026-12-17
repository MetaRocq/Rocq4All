# FINAL: the value-level conversion work, consolidated

Branch `lv-final` (worktree `../Rocq4All-final`, from `lazy-value`
7671a07cc), 2026-10-21; rebased as `lv-final-rebased` (below).  Switch
`plazy-dev`.  Nothing pushed.

## 1. Branches merged (first-parent history of lv-final)

| merge | branch @ tip | content |
|---|---|---|
| 67a0bb2a2 | `lv-V2` @ 15753958a | engine instances: `EagerValueM <: VALUE_ENGINE`, LazyValueM partial (VG*), lv-Mb; spec v6.13 |
| 780d1b0af | `lv-V5` @ 30ef0b938 | driver soundness (V4) + completeness (V5, no hypotheses left) |
| 522ebcc2c | `lv-int` @ 3d4972fd3 | lv-V4 + lv-V2@bb7a5062d + `ValueDriverEager.v` + `WP-INT.md` |
| 50a35c8f1 | `lv-V1` @ 887debb1a | benchmarks, prototype harness, `RESULTS-value.md` |
| b22d6b465 | `lv-V3L` @ 027b95b5b | LazyValueM finished: `LazyValueM_check : VALUE_ENGINE` |

`lazy-value` itself contains `lazy-port`.  Conflict resolutions:
- `ValueSpec.v` = **v6.13** (no conflict: every side is an ancestor state).
- `lazy/_RocqProject.in`: the union, in dependency order (…, `ValueDriverVerdict`,
  `ValueDriverComplete*`, `ValueDriverEager`, `ValueDriverLazy`, then lv-V1's
  `ValueEngine`/`ValueDriver`/`ValueDriverTests`/`ValueEngineView`).
- `VALUE_PLAN.md`: all sections kept (the WP-V2, WP-M-b and WP-V4 notes; lv-int's
  copy of the WP-V4 notes was identical to lv-V5's and is kept once).
- lv-V1's bench files are kept; they compile on lv-final, but stay outside the
  default build (separate sub-project); see `lazy/bench/README.md`.

New commits on top: 0495a7c48 (ValueDriverEager extended), 2cfaa61c2
(`ValueDriverLazy.v`), 1946b62b9 (bench README), and this file.

## 2. Concrete theorems (no `L.*` parameter left)

`lazy/theories/ValueDriverEager.v` (`VDC := ValueDriverComplete EagerValueM`,
`VDE := VDC.V`, one functor application) and `lazy/theories/ValueDriverLazy.v`
(the same with `LazyValueM`: `VDCL`, `VDL := VDCL.V`):

| eager | lazy | statement |
|---|---|---|
| `VDE.template_direct_acceptance_sound_value` | `VDL.…` | `Some true` ⇒ `∥ t ≡ u : A ∥` (V4) |
| `VDE.template_direct_verdict_value` | `VDL.…` | the verdict, with the `rejections` premise |
| `VDC.template_direct_rejection_sound_value` | `VDCL.…` | `Some false` ⇒ not convertible (V5) |
| `VDC.template_direct_certified_agreement_value` | `VDCL.…` | every answer is the certified one (E1's statement) |
| `VDC.template_direct_fuel_consistent_value` | `VDCL.…` | answers at two fuels agree |
| `template_direct_verdict_eager` | `template_direct_verdict_lazy` | **the verdict without `rejections`**: `template_verdict Σ Γ A t u answer` |

Section context of all of them: `wfΣ`, `hInj : Property1 Σ`,
`hNorm : DeepNormalizationIn Σ`, `hComparison`, `guards`, `compatible`,
`translated` — exactly `TemplateConversionCompleteness.template_direct_verdict`'s.

Build (lv-final, lazy/ only, MetaRocq .vo read-only from `../Rocq4All-v5` via
the git-ignored `lazy/metarocq-config`, `make -C lazy -f Makefile.rocq -j8`):
full build 8:31 wall, 2.6 GB max RSS, exit 0; `ValueDriverEager.v` and
`ValueDriverLazy.v` (98 s, 2.6 GB) are in the default build.

## 3. Assumptions (lv-final)

`Print Assumptions` of the 12 theorems above and of the term-level
`TemplateConversionCompleteness.template_direct_verdict`: **36 axioms each,
the 13 sorted name lists identical** (no `L.*`, no instance field, no
`DeepNormalizationIn` axiom: it is the Section argument `hNorm`, as in E1):

- `PCUICCumulativitySpec.guard_checking`, `PCUICGuardCondition.guard_checking_correct`;
- `ProofIrrelevance.proof_irrelevance`;
- `PrimInt63.*` (9), `Uint63Axioms.*` (5), `PrimFloat.*` (10),
  `FloatAxioms.SF2Prim_Prim2SF`, `PrimString.*` (6), `PrimStringAxioms.*` (2).

## 4. Rebase onto unified-import (`lv-final-rebased`, worktree `../Rocq4All-final-rb`)

- Base: unified-import **203f5fd71** (its tip when the rebase started; it was
  d3e345513 at planning time, and has since moved on to 9269d55a1: WP5–WP9 of
  the export/JSON pipeline, not included).  Merge base with lazy-value:
  e137ac7a5.
- rerere was enabled for these commands only (environment config, not the
  shared `.git/config`) and trained with `rerere-train.sh e137ac7a5..lv-final`
  (20 resolutions learned); then
  `git rebase --rebase-merges --onto 203f5fd71 e137ac7a5`: all 524 todo
  steps, all 63 merges kept, no squash.  lazy-port forked from 5e363ba56 (an
  ancestor of both bases), so its first commits keep their parent, and its
  merge of e137ac7a5 (a00e62a5e) becomes the merge of unified-import: the only
  new conflicts were there.  Resolved by hand: `.gitignore`, `Makefile`,
  `configure.sh` (union; `export` before `safechecker`, `lazy` after it;
  `LAZY_DEPS` gets `MetaRocq.Export`), `PCUICGuardCondition.v` (both imports:
  `PCUICAnnotationSkeleton` and `PCUICRed1Guard`), `safechecker/_RocqProject.in`
  (unified-import's list plus lazy-value's Level/Engine block).  Every later
  merge conflict (lazy/_RocqProject.in, VALUE_PLAN.md) was replayed by rerere.
  Check: `git diff lv-final lv-final-rebased -- lazy VALUE_PLAN.md` is the
  fix-up and port below only.
- The intermediate commits do **not** build against the new base (old file
  names); the last three commits make it build:
  - 49d58ad20: a VALUE_PLAN separator that rerere replayed from before an amend;
  - e476bfdca, the **import fix-up** (mapping below);
  - d35131c9d, a **port to unified-import's API** (not anticipated): (a)
    e75a09764 makes singleton reduction require
    `constructor_fields_are_proofs cd` (`template_case_step` checks it), so the
    same check is added to `TemplateConversionEngine.engine_driver_step` and
    `ValueDriverSound.vsingleton` (otherwise the case stays as it is), with the
    proofs updated (EngineHeads, ValueDriverSoundD); (b) the Section argument
    `compatible` of the verdict theorems is now
    `@PCUICGuardCondition.GuardCheckerCorrect cf`; (c) `cumul_mfixpoint`'s tail
    is a Prop conjunction (ValueDriverSoundB).  V5's completeness files needed
    no change.
- Build (switch plazy-dev, in the worktree): `./configure.sh local`,
  `make -j8 safechecker` (MetaRocq incl. export), about 27 min wall, 6.7 GB max RSS;
  then a clean `make -C lazy -j8`: 2:55 wall, 2.8 GB, exit 0 (118 files).
  The bench files compile as well.
- **Assumptions on the new base**: unified-import's own
  `TemplateConversionVerdicts.TemplateConversionCompleteness.template_direct_verdict`
  has the same 36 as on lv-final, and so do all 12 concrete theorems (13 sorted lists
  identical, and identical to lv-final's).  No difference.

## 5. Import mapping (fix-up e476bfdca)

Each consolidated file X is a module inside its group file G.
`From MetaRocq.SafeChecker Require [Import|Export] … X …` becomes
`From MetaRocq.SafeChecker Require … G …` followed by `[Import|Export] … G.X …`
(the same modules in the same order), and a qualified reference `X.foo`
becomes `G.X.foo` (a module of a library that is only Required is not
visible by its short name).  lazy-value's own safechecker files
(TemplateConversionLevel*, TemplateConversionEngine*) are remapped the same
way and stay separate files: they are not consolidated
(`tools/consolidate_template_conversion.py` would fold them in if re-run).
Members used, by group:

- `TemplateConversionAgreements`: `TemplateConversionAgreement`, `TemplateConversionArgumentTypes`, `TemplateConversionCaseAgreement`, `TemplateConversionCasePositive`, `TemplateConversionCaseSimulation`, `TemplateConversionCaseTelescope`, `TemplateConversionGlobalAgreement`, `TemplateConversionGlobalPositive`, `TemplateConversionHeadAgreement`, `TemplateConversionNeutralAgreement`, `TemplateConversionNeutralPositive`, `TemplateConversionPositive`, `TemplateConversionRecordTelescope`, `TemplateConversionRecursiveAgreement`, `TemplateConversionRecursivePositive`, `TemplateConversionSingleton`
- `TemplateConversionFoundations`: `TemplateConversionBlock`, `TemplateConversionCase`, `TemplateConversionComparison`, `TemplateConversionContexts`, `TemplateConversionCorrectness`, `TemplateConversionEnvironment`, `TemplateConversionHeadReduction`, `TemplateConversionInference`, `TemplateConversionInferenceSoundness`, `TemplateConversionTranslation`, `TemplateConversionVariables`
- `TemplateConversionSimulations`: `TemplateConversionCoherence`, `TemplateConversionGlobalSoundness`, `TemplateConversionProjection`, `TemplateConversionReadiness`, `TemplateConversionSimulation`, `TemplateConversionSpine`, `TemplateConversionSyntactic`, `TemplateConversionTelescope`
- `TemplateConversionVerdicts`: `TemplateConversionPositiveHeadAgreement`, `TemplateConversionProjectionRelevance`, `TemplateConversionSingletonPreparation`, `TemplateConversionTermAgreement`, `TemplateConversionTermPositive`, `TemplateConversionWhnfApplication`, `TemplateConversionWhnfCaseGuard`, `TemplateConversionWhnfCaseShape`, `TemplateConversionWhnfSimulation`, `TemplateConversionWhnfSingleton`, `TemplateConversionWorkerPositive`

## 6. Not included

- **V7**: extraction of the verified value driver (lv-V1's bench measures the
  prototype `ValueEngine`/`ValueDriver`, not `EagerValueM`/`LazyValueM`).
- **The LIMITs** (`None`: sound and incomplete, never a rejection; WP-V4 §5,
  WP-V5 §2): `FFix` frames; C4 lets (let-bound params, indices or fields in
  the singleton step, the case heads and the case frames; let-bearing case
  views and plugged `FCase` frames); `pinvert = None`; no rejection on a view
  with an `HCase` head or an `FFix`/`FCase None` frame (D3); `vcompare` at a
  type whose δ-on weak head has a non-plain view (D5).  On the rebased branch
  the singleton step also answers "stuck" on a non-proof field, as the base does.
- **The LIMIT this list missed: `inject` on an unloaded leaf** (WP-FFix,
  2026-10-22).  `inject` answers `None` on a term with a leaf outside the
  program's tables (`ValueSpec.v` VL0b, the run-time check, spec-permitted),
  and the verified front end's closure loaded the goal's leaves and the δ
  bodies only, not the DECLARED TYPES the driver injects (the constructor
  telescope of `vneutral`, constants' types, fields, indices, predicate
  contexts, projection types).  That was the `None` of map200, A1, A2, A3,
  B1, guarded_fix_* (attributed to the `FFix` LIMIT since V1) and B3 (veager),
  and of 13 of the lazy engine's 20 pipeline fallbacks (WP-FFix.md §6:
  stdlib_nat 4 → 0, DirectImport 7 → 5, QuotImport 9 → 2); the
  remaining 7 (DirectImport 5, QuotImport 2) are NOT of this class and were
  uninvestigated there (diagnosis: WP-V7.md §13).  **Lifted** on `lv-V7-decl`
  (WP-FFix.md): `LazyFront.closure` loads the declared types of every atom
  it reaches, as the prototype's `vclosure`.  What remains of it: hypothesis
  atoms and declined leaves inside a declared type are not loaded (a
  declared type is closed; a declined construct makes that type's `inject`
  decline, as before), nor an inductive's own block at another universe
  instance; no bench row is known to hit either.  "Lifted" means the declared
  types are loaded: `inject` can still answer `None` on a leaf the closure
  does not reach by a path it can see, today exactly these cases.
- unified-import after 203f5fd71 (9269d55a1 and its ancestors).
- LazyValueM is complete (lv-V3L), so nothing of it is missing.

## Re-rebase onto unified-import b3da157c7 (branch `lv-final-rebased2`)

`unified-import` moved 12 commits after the first rebase (export/JSON
pipeline, WP5–WP10: export/, pipeline/, tools/lean-template-import,
safechecker TemplateExport*).  `lv-final-rebased` was rebased again with
`--rebase-merges --onto b3da157c7 203f5fd71`; rerere replayed every earlier
resolution, no new conflict, all 63 merges kept.  Check: the diff
`lv-final-rebased..lv-final-rebased2` touches exactly the files of
`203f5fd71..b3da157c7` with the same added/removed lines.  Rebuilt from
scratch (`./configure.sh local`, `make -j8 all`, 29 min, exit 0).
`Print Assumptions` of `TemplateConversionCompleteness.template_direct_verdict`,
`template_direct_verdict_eager` and `template_direct_verdict_lazy`: 36 each,
identical sets (non-primitive: guard_checking, guard_checking_correct,
proof_irrelevance).

## V6a (branch `lv-V6a`, packet `WP-V6a.md`)

LazyValueM's `unfold1` is now the kernel's flex-vs-rigid step at all
flags (`unfold_ref_with_args` + `whd_stack all`, il2's `unfold_full`):
the blocking atom's memoised δ-on weak head (a δ-on link table in the
program, built at `load`), the frames re-run at δ on, looped; chosen
(variant β) by the S0 ablation.  `lazy/il2`: `ILLazyInv.twf F dA Ft`
(G-mix) and `ILLazySound` generalised in place.  The three verdict
theorems keep their statements and their 36 assumptions (identical
lists).  The update seen by other sharers of a thunk is not built (a
LIMIT); the verified engine's numbers wait for V7's extraction (S6).

## WP-KP (kernel parity of the verified value engine; packet `WP-KP.md`, branch `lv-INT`)

The verified engine's extraction (V7) brought to 0.9–1.6x of Rocq's
kernel on the run and 1.1–2.2x on load + run, on the plan's five rows: GC
policy (item 0), kernel names at load (item 1: ident-keyed indices, direct
equalities, a memo in the closure), declaration views (item 2: spec
**v6.15**, `lookup`/`decl_of`/`tele`/`dinject` with nine clauses in
`VALUE_ENGINE`, equations and one implication `decl_handle`; the instances'
handles and per-program declaration cache `ValueDeclCache`), the views
computed once (3a/3b), machine metadata read once (4), one goal translation
at `load`, and one link table per program shared by the cache (review 3.1).
Medians (`bench/RESULTS-value.md`, WP-KP section): total against lv-V67
0.46–0.57x on the five rows; against the kernel, run 0.88x (church_exp, veager)
to 1.58x (shared_let), total 1.1x to 2.2x.  The plan's §4 is met except
shared_let's run and total bounds, the type-directed overhead (1.08 ms on
mul100, plan 0.3) and the names' share of the load (48–59 %, plan 25 %);
mul100 and A1 sit at their total bound.  Accepted as is by the coordinator
(WP-KP.md, "Acceptance status").  **Assumptions unchanged**: the final
statements are byte-identical and `Print Assumptions` is byte-identical to
lv-V67's (36 for the theorems, 40 for the checkers, 41 for `run_checker_*`);
no new directive, no fuel.  **GC policy**: `pipeline/main.ml` sets Rocq's
own (`Coqinit.set_gc_policy`: 32 Mword minor heap, `space_overhead` 120)
unless `OCAMLRUNPARAM` is set; the bench harness uses it by default
(`ROCQGC=0` opts out); runtime only, nothing in the extracted code depends
on it.  **What remains**: the LIMITs of §6 are unchanged by WP-KP, among
them the `FFix` frame, whose visible case is open_add on veager (`none`:
eager δ unfolds `add` to its fixpoint stuck on the η variable, and
`vframes` declines on an `FFix` frame; vlazy decides it, WP-V7.md
§13.3(b)), and V6a's update not seen by other sharers of a thunk.  Named
follow-ups: `vproj`, a v6.16 spec operation for the projection's value
(`vprojs`, `FProj`'s `cur'` still inject `tProj p (tRel 0)`; WP-KP.md
branch B, open item 3); WP-GIDX, int indices for the positive-map reads
(load, machine, cache); KP-L (lazy translation) and KP-S (a session across
problems) for the load; hash-consed names would need a directive (out).

