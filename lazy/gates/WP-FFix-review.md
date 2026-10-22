# WP-FFix review (Fable, 2026-10-22)

Reviewed: `lv-V7-decl` at 207bf2706 (3ecd6c509 step 1, 1b37b5652 step 2,
207bf2706 bench/packet) against the base `lv-V7-front` 2592fbeb6, the plan
`WP-FFix-plan.md` (e18566324 = e032dbe64, cherry-pick identical) and the
packet `WP-FFix.md`.  Worktree `../Rocq4All-v7decl`, switch `plazy-dev`,
MetaRocq `.vo` read-only from `../Rocq4All-v7` (its MetaRocq sources are
identical to this branch's: `git diff lv-V67 HEAD -- utils common pcuic
template-rocq template-pcuic export safechecker` empty).  Nothing pushed.

## Verdict: ACCEPT WITH CHANGES (documentation only; no blocking finding)

The closure extension is the right fix, built as the plan's option (c), the
proofs are complete (clean rebuild green, no `Admitted`/axiom, the final
statements and assumption sets unchanged, every new environment condition
proved from `on_global_env`), and the verdict claims reproduce.  The changes
asked for are to the packet's bench section (one mis-attributed regression,
one load comparison against the wrong base) and two sentences in the LIMIT
text; one nit in the code.

## 1. What I verified myself

- **Clean rebuild of `lazy/`** (`make mrproper`, `_RocqProject` regenerated
  without the relative MetaRocq lines, `rocq makefile`, `make -f Makefile.rocq
  clean`, `-j8`): exit 0, 3:32 wall, 2.78 GB max RSS, load average ~10 (V6a's
  3:00 and fix 1's 3:09 were on a quieter machine).  `ValueDriverTests.v`'s
  `Example … = (Some true, …)` lines are checked by that build.
- **Print Assumptions** (own probe over the rebuilt `lazy/` and a recompiled
  `pipeline/Driver.v`): `template_direct_verdict_lazy`/`_eager`,
  `template_direct_verdict_block_lazy`/`_eager`, `lazy_comparator_answer`,
  `eager_comparator_answer`: **36 each, exactly WP-V7 §2's set**;
  `run_checker_{sprop,prop}_{,lazy,eager}`: **41 each**, the 36 +
  `assumed_{injectivity,normalization,comparison_injectivity,guarded}`
  (prop: the `assumed_prop_*` three + `assumed_guarded`) + `infinite_fuel`,
  the lazy/eager sets identical to the old checker's.
- **Diff-empty claims**: `git diff e4335b10f HEAD -- ValueDriverLazy.v
  ValueDriverEager.v ValueSpec.v ValueDriverBlock.v TemplateExportPipeline.v
  pipeline/Driver.v` is empty.  `LazyEngineImpl.v`, `LazyEngineProofs.v`,
  `VGInstance.v`, `ValueInstance.v`: untouched (statements of
  `reduce_front_facts`, `vload_inv` unchanged by construction).
- **No admits/axioms/bounds**: grep of the diff's added lines: only the two
  Section hypotheses `HRrank`/`HRstrict` in `LazyFrontTotal.Search`
  (discharged by `fi_rank`/`fi_strict`, themselves proved in
  `front_input_syn` from `env_ok`); no `Admitted`, no `Axiom`/`Parameter`,
  no numeric depth (the prototype's `ctx_depth = 64` is not ported: every
  term is read at its exact depth, `ctx_dterms`), fuel untouched.
- **Bench re-extraction**: `make -C lazy/bench coq` on the rebuilt `lazy/`
  (my own `_RocqProject` with absolute MetaRocq paths; the tracked
  `lazy/bench/_RocqProject` restored afterwards) gives `extracted/*.ml{,i}`
  **byte-identical** to the committed ones, and the committed `_build/*.ml`
  equal `extracted/`.  A harness built from it in the scratchpad (same size
  as the committed binary, 14417488 bytes) answers guarded_fix_8/16 `true`
  on both sides.
- **Verdicts, single runs, committed harness, with readbacks** (ms, load /
  cmp): guarded_fix_8 vlazy `true` 0.053/0.042, veager `true` 0.052/0.040;
  guarded_fix_32 vlazy `true`; map200 vlazy **`true`** 42.9/44167; B3_search_free
  veager **`true`** 0.43/46551 (was `none`); E2_tauto veager `true`; fold10_delta,
  mul30 `true` both sides.  **A3_fin_free vlazy**: no answer within a 120 s
  timeout, where the base harness answers `none` in 8 ms — consistent with
  the row now passing the `vtelescope` inject and running into the readback
  cost (WP-V7 §6.1(2)); the executor's `true` for A1/A2/A3/B1 comes from a
  diagnostic build with the two readbacks skipped that is not committed, so
  **I could not reproduce those four `true`s**; I accept them on the strength
  of (i) the plan's trace (the `None` site is the first declaration of the
  constructor telescope, now loaded), (ii) map200/B3/guarded_fix_* answering
  `true` with readbacks on the same cause, (iii) the executor's run log
  (`ffix-run2.tsv`), and (iv) lv-V67's fix 2/2b/2c removing the readbacks,
  after which the merged branch can re-measure them normally.
- **Base harness for comparison** (`git show 2592fbeb6:lazy/bench/_build/harness`,
  run from the scratchpad): guarded_fix_8 `none` 0.026/0.016; A3 `none`
  1.18/7.25; fold10_delta `true` 0.134/**11.42**; mul30 0.72/19.6; map200
  `none` load 18.7; A1 `none` load 19.1; A2 `none` 1.48; B1 `none` 21.9;
  kchain20k `true` 15.0/31.5.
- **Pipeline** (`make -C pipeline all` + `run_tests.sh` for `R4A_ENGINE=`,
  `lazy`, `eager` against the rebuilt `lazy/`): **0 failures for each** (14 s each), and the three printed tables with the timing columns stripped are **identical** (24 verdict lines).  The pipeline's own engine `None` counts (packet §6) come from an uncommitted counting build and were not re-counted (§5 below).

## 2. Design review (packet §2, the three deviations)

**Deviation 1 (per-body visits, block siblings as children, weakened rank).**
Sound and, I think, necessary: the atom table is `cs_out` (emitted at pop),
so a sibling that is not a child is never emitted, and the telescopes
substitute the whole block (`template_inductive_subst`), so every sibling at
`u` must be in the table.  The ranking is correct as proved
(`front_rank_kids`: strictly smaller, or a sibling of an inductive, which has
no δ body; `sibs_sibs`: siblings share rank and sibling set; `ilev_inj` for
"equal rank ⇒ same block"), and `reach` closes the levels under `sibs`, so
`front_reach` stays finite — which is exactly why same-mind atoms at OTHER
instances must be dropped from the kids (`atom_kids`'s `same_mind` filter): a
same-rank non-sibling child would break the finiteness of `reach`.  Readers
of the post-order: `lazy_checks`' order check reads δ codes only
(`Some c :: l'` case), `front_facts` has no order fact beyond
`fo_glob_below` (δ codes), the readings/tables are order-independent, and
`vlink`/`vp_Gon` take the numbering as given; so `j_sorted` for δ atoms only is
sufficient.  The DFS termination is by fuel as before (`closure_cost` adapted,
`closure_done` through `fi_strict`); no fixed bound.

**Deviation 2 (hypothesis atoms and `Lbad` filtered out of declared types,
`type_leaf`).**  Acceptable and honestly documented (packet §7(a), FINAL.md
§6).  It keeps no LIMIT that matters: a declared type at its exact depth is
closed, so `AHyp` leaves never arise on a well-formed environment; a declined
construct in a declared type only makes that type's `inject` answer `None` at
run time, which is the pre-existing behaviour and is spec-permitted (VL0b).
It also means a primitive in a TYPE no longer declines the whole load, which
is an improvement over the plan's `fi_type_leaves`.  The depths in
`ind_dterms` (arity 0, params 0, indices `#params`, ctor type `#bodies`,
fields `#bodies + #params`, ctor indices `+ #fields`, projection `S npars`)
match MetaRocq's typing contexts (`ind_arity_eq`, `cstr_eq`, `on_proj_type`);
a wrong depth could only lose leaves (a run-time `None`), never a wrong verdict.

**Deviation 3 (`refs` instead of extending `below`; `front_rank` on all
constants and inductives).**  Right: `below` is the branch-context bound used
by `syn_clean` and should not change meaning; `refs Σ nc ni` with the block's
`(ilev, S ilev)` is the precise statement, and ranking opaque constants/axioms
(their types are loaded too: `vneutral` injects an opaque constant's type,
`ValueDriverBlock.v:583`) is needed.  `AHyp` ranks stay above every
declaration (`front_rank_glob`), so hypothesis let-bodies mentioning
inductives are fine.

**Inject sites vs. the loaded leaves** (plan §3.2's check, done
independently over `ValueDriverBlock.v`): :84/:686 `tProj p (tRel 0)` — the
`Lproj; Lind false` marks of the record's visit; :148 field types and :464/:468
the constructor telescope — `ctx_dterms` of params/`cstr_args` (types AND let
bodies) with the block substituted (`sib_atoms` at `u`); :177/:378 ctor
indices — `cstr_indices` at `u`; :180/:381 `tConstruct … u` — `Lctor; Lind`
marks; :232 `tInd … u` applied — the visited atom/its sibling; `vpred_types` —
`ind_indices` dterms and `Lind`/`Linst u None`; :397 `template_make_projections`
cases — `Lind` (both frozen flags) and `Linst u (Some #indices)` (= `ninv` of
`pinvert := Some (vrels ninv 1)`); :574 a `tRel` (no leaf); :583/:584
`cst_type` at `u` and the constant; :684 `proj_type` at `u` of a value whose
head atom `AInd i u` is a table member, hence visited.  Complete.

**Kernel/il2 correspondence**: the kernel reads declared types on demand;
the verified instance fixes its atom numbering at load, so pre-loading is the
only option without a store (V6a D1); the deviation is the prototype's and
is stated in `LazyFront.v`'s §7 header.  Fine.

## 3. Metatheory (LazyFrontWf.v) — proved from `wf`, no new hypothesis

`typing_mentions`' `mnode` extended to `tInd`/`tConstruct`/`tProj` (from
`declared_inductive`/`declared_constructor`/`declared_projection`); the new
`mentions_refs` (a prefix-typed term's references are older, with the
`(x = kn ∧ ilev kn < ni)` disjunct for the arities environment) is general
and clean; `er_crefs_trans` from `on_constant_decl` via `lift_mentions`;
`er_irefs_trans` from `onArity` + `ind_arity_eq` (params, indices),
`onConstructors`' `on_ctype` + `cstr_eq` (fields, conclusion's indices via
`htest_mkApps_inv`), `refs_abs` for the block abstraction, and
`onProjections`' `on_proj_type` through `smash_context_terms` and
`trans_subst`/`trans_lift`.  `eo_vrefs` (branch let bodies of the case view)
is derived in `LazyFrontRaw.raw_view_refs` from `er_irefs`, not assumed.
The Section's `HR1`/`HR1a` are the pre-existing ones (unchanged lines).  The
`ENV_RAW` signature is discharged by `env_raw_trans` with the two new fields.
Good.

## 4. Findings

### Blocking
None.

### Should-fix (packet/FINAL text; no code change required)

1. **`WP-FFix.md` §5 (line 161–163), "One regression to watch: fold10_delta's
   run phase 3.0 → 11.3 ms … a larger table per `vlink`"** is mis-attributed.
   The BASE harness (lv-V7-front 2592fbeb6, fix 1, with readbacks) runs
   fold10_delta's cmp at **11.42 ms** on today's machine (vlazy; veager
   14.3), the same as the new one (11.28/14.6); mul30 19.6 vs 19.7 likewise.
   The 3.0 ms is `v7-verified.tsv`'s (bfb10786b, 12:24, load average 2.7,
   median of 7), and lv-V67's §11 table already shows fold10_delta at 11.1 ms
   "before" on the same line.  So nothing here is caused by this WP; what fix
   3 on lv-V67 (e63c9fcb9, `vp_G` stored once per load) addresses is the
   per-operation `vlink`, and fix 2/2b bring fold10_delta to 0.09 ms.  Replace
   the sentence by the base comparison.
2. **`WP-FFix.md` §5 (line 160) "Load: map200 41 ms (v7 150 ms before fix 1;
   the probe's 172)"** compares against the pre-fix-1 quadratic load; the plan's
   acceptance "load within 1.2x of v7-verified.tsv" (plan §5.4) is met
   trivially for the same reason.  Against the actual base (fix 1, same
   machine, same hour): map200 18.7 → 42.9 ms (a COLD number: the harness
   reports the warm-up run itself when it exceeds 30 s; the warm no-readback
   build reports 13.3), A2 1.48 → 1.86 (+25 %), kchain20k 15.0 → 18.8
   (+25 %), mul30 0.72 → 0.78 (+8 %), fold10_delta 0.134 → 0.148 (+10 %),
   guarded_fix_8 0.026 → 0.053.  That is reasonable for a closure that now
   visits every inductive block and constant type reached (and kchain20k's
   18.8 is 1.26x the prototype's 14.9, which loads the same types), but it
   is above the plan's "≤ 15 %" on two rows and the packet should say so.
   A cheap part of the difference to look at (nit 1 below): four linear
   `lz_inductive Σ i` lookups per inductive visit where the prototype does one.
   Since A1/A2/A3/B1 cannot be timed with readbacks, a load-only timing
   mode in the harness (or lv-V67's post-fix-2c harness) would make the
   load comparison measurable on the rows that matter.
3. **FINAL.md §6 (line 139–153) and `WP-FFix.md` §7**: the remaining-LIMIT
   text is correct; add one clause so a reader does not over-read "lifted":
   `inject` can still answer `None` on a leaf the closure did not reach by a
   path it cannot see — today that is (a)/(b) as listed — and the Lean
   pipeline's DirectImport 5 / QuotImport 2 fallbacks are NOT claimed to be
   of this class (§6 says so; FINAL.md's "likely of the pipeline's fallbacks"
   should become "of 24 of the 32 pipeline fallbacks (§6); the remaining 7 are
   uninvestigated").

### Nits (code; optional)

1. `LazyFront.v:656,671,706` (`atom_dterms`, `atom_marks`, `atom_kids`) and
   `sibs` each call `lz_inductive Σ i` (a linear scan of `Σ`) for the same
   atom; `closure_step` could look the declaration up once and pass
   `(md, id)` down (the prototype does one lookup).  Proof impact: the
   `_eq`/`_ext` lemmas only.  Measure before doing it (should-fix 2).
2. `LazyFront.v:693` `Lproj p ↦ AInd p.(proj_ind) []` (the prototype's
   monomorphic choice): for a universe-polymorphic record this visits the
   block at the EMPTY instance, loading junk atoms (`subst_instance []`
   defaults the level variables), while the projection step (:684) reads the
   record's declaration at the instance of the projected value's type, whose
   head atom is a table member and therefore already visited with its
   projection types at that instance.  So this kid is redundant and, for
   polymorphic records, wasteful — not a LIMIT (no `None`: the readings are
   instance-independent and `lazy_checks` has no instance check), so keeping
   it for prototype fidelity is fine; a one-line comment would help.
3. `LazyFrontEnv.v` `refs_mono` is unused (`lref_mono` is the one used).
4. `type_leaves_lref`'s two `in_concat`/`mapi` bullets are the same proof
   twice; and `front_rank_kids`' constant case repeats the
   `lz_lookup`/`cst_body` destruct three times — a small `atom_body_const_inv`
   lemma would shorten LazyFrontEnv by ~20 lines.  Style only.
5. `WP-FFix.md` §1 table: the third row's "(this commit)" is 207bf2706.

## 5. Item (7): the remaining engine `None`s (DirectImport 5, QuotImport 2)

Not identified: the executor's counting build is not committed and
`checker.exe` has no per-comparison diagnostic, so finding the cause class
means instrumenting the extracted `lazy_comparator` (the plan §1's wrapper
technique), which is not cheap.  The fixtures are small universe-polymorphic
Lean exports (DirectImport: 9 inductives, 7 defs, 6 thms, 1 opaque;
QuotImport: 4 inductives, 4 `quot` decls, 7 defs, 9 thms, 1 axiom); the
candidates are FINAL.md §6's other LIMITs (an `HCase` head, an `FFix`/`FCase
None` frame, a non-plain δ-on view at `vcompare`'s type).  Suggest the merged
lv-V67 re-run the count with the trace wrapper on those two files (minutes).

## 6. Proof quality and build time

The new proofs follow the files' existing patterns (`er_params_trans`/
`er_args_trans` for the Wf side; `front_rank_kids` for Env), are commented
at the top of each block, and keep `leaves_at` as the specification with
`leaves_acc` only in the executed code (`atom_type_leaves_ext`,
`atom_leaves_eq`).  `er_irefs_trans` (130 lines) is the one long proof; it
is linear in structure (arity, params, indices, constructors, projections)
and I would not split it.  Clean build 3:32 on a loaded machine; the
assumptions probe 292 s.  Fine.
