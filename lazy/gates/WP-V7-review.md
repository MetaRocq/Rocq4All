# WP-V7 review (Fable, 2026-10-22): the verified value engines extracted and used as the checker's conversion; WP-V6a merged; fixes 1, 2, 2b, 3

Reviewed: branch `lv-V7-review` at **d861d42b5** (= lv-V67: lv-V7 steps 1–6 + merge of
lv-V6a 3576a436a + fixes 2/3/2b), against the branch point **da5059c16**; fix 1 on
`lv-V7-front` (7c09b9a9b, 2592fbeb6) from git and as a `merge-tree` onto d861d42b5.
Plan `lazy/gates/WP-V7-plan.md` (ce630b750), packet `lazy/gates/WP-V7.md` §1–§11.
Worktree `../Rocq4All-v7rev`, switch `plazy-dev` (Rocq 9.4+alpha), own build from
scratch (`./configure.sh local; make -j8 safechecker; make -j8 lazy; make -j8 pipeline`).
The machine was shared (load 9–18 throughout): every timing below is under that load.
WP-V6a was reviewed separately (`WP-V6a-review.md`); its merge is checked here only for
what it touches in V7's surface (`lazy/il2`'s diff on HEAD is exactly V6a's:
`git diff 3576a436a..HEAD -- lazy/il2` empty, `git diff da5059c16..e4335b10f -- lazy/il2` empty).

## 0. Verdict

**Accept with changes.**  The end-to-end theorem is byte-identical at identical
assumptions (36 / 40 / 41, sorted sets equal to a fresh probe of the branch point);
the engine's rejection is final and carried by V5's refutation; no arithmetic on a
fuel survives on the extracted path; the elaborator refactor is a strengthening
everywhere it changes a statement; the three performance fixes are exact (each is an
unconditional equation to the old definition, proved); `make test` is green three
times with identical verdicts; fix 1 merges and builds on top of HEAD with the same
assumptions and tests.  The changes: one inaccuracy in the trusted header (S1), the
fix-1 merge the packet leaves to the coordinator, which must be a real merge (S2), one
packet claim I do not reproduce (S3).  The open performance item (S4) is the packet's
own and is not a condition.  **No blocking finding.**

## 1. Verified myself

| check | result |
|---|---|
| Build from scratch, `-j8`, shared machine | safechecker **1716.5 s (28:37), 6.69 GB, exit 0**; lazy **194.5 s, 2.78 GB, exit 0**; pipeline (Driver.v + Inputs.v extraction, ocamlopt) **66.9 s, 2.26 GB, exit 0**.  Packet §4 says 16 / 3.5 / 1.7 min on a quieter machine; the ratio is the load. |
| `Print Assumptions`, baseline | A read-only probe against `../Rocq4All-final-rb2` (= da5059c16, clean before and after): `unified_main_bounded_sound` **36**; `unified_main_bounded (resources_without_fuel quoted_resources)` **40**, prop variant **40**; `template_direct_verdict_lazy`/`_eager` **36**, the three 36-sets equal. |
| `Print Assumptions`, branch (probe 433 s over the own build, sorted name sets diffed against the baseline) | `unified_main_bounded_sound` 36 **identical**; the old checker sprop/prop 40/40 **identical** (= 36 + `assumed_{injectivity,normalization,comparison_injectivity,guarded}`, resp. the `assumed_prop_*` three + `assumed_guarded`); `template_direct_verdict_lazy/_eager` 36 identical; `template_direct_verdict_block_lazy/_eager` 36 identical; `unified_main_bounded (resources_without_fuel (lazy_resources 0 quoted_resources))` and `eager_resources` 40 **identical to the old checker's**, prop likewise; `lazy_comparator_answer`/`eager_comparator_answer` 36 identical; `Driver.run_checker_{sprop,prop}` and their `_lazy`/`_eager` 41 each, the six sets pairwise **identical**, = 40 + `Driver.infinite_fuel`.  The 36 by name are the packet §2's list. |
| Statements | `git diff da5059c16..HEAD -- safechecker/theories/TemplateExportPipeline.v` **empty**; `EngineSpec.v`, `ValueDriverVerdict.v`, `ValueDriverComplete*.v` **empty**; `ValueDriverLazy.v`/`ValueDriverEager.v`: `template_direct_verdict_*` statements unchanged (additions: `BL`/`BE`, the reflexivity lemma, the `_block_` theorem). |
| `ValueSpec.v` | comment-stripped diff against da5059c16 is **exactly** the split: `Module Type VALUE_OPS` … `End VALUE_OPS. Module Type VALUE_ENGINE. Include VALUE_OPS.` with the three `Prop` parameters (`ctx_ok`, `holds`, `holds_clos`) moved after the decode definitions; **no clause touched**. |
| Block move | Part 2 (`ValueDriverSound.v` da5059c16 lines 270–954) + `value_compare` (1030–1037) vs `ValueDriverBlock.v` at 81eb9b25c: `diff -w -B` shows only the `End ValueDriverBlock.` trailer — **verbatim**; `ValueDriverBlock.v` untouched since (`git diff 81eb9b25c..HEAD` empty); `ValueDriverSound.v` does `Include ValueDriverBlock L.` at the old place. |
| `Admitted`/`admit.` in lazy/theories, lazy/il2, safechecker/theories, pipeline | **none**.  New `Axiom`/`Parameter`: none (the three `Parameter`s in the diff are `ValueSpec.v`'s moved ones; the `Hypothesis` lines are V6a's section variables). |
| `make -C pipeline test` with `R4A_ENGINE=` / `lazy` / `eager` | **0 failures each** (14.9 / 14.6 / 14.3 s); the three outputs with timings stripped are **identical** line for line (the only diff is my own `make test` timing line). |
| Extracted OCaml (`pipeline/extracted`) | no duplicate module names (the pipeline links); `Thunk.ml` is `type 'x thunk = 'x Lazy.t` (so the plan's "`Lazy.force` in Thunk.ml" is 0 by inlining, as the packet §3.6 says), 8 `Lazy.force`/`lazy (` sites in `ILLazyMachine.ml`; `Obj.magic` **0** in `Thunk.ml`, `ILLazyMachine.ml`, `VGWhnf/VGUnfold1/VGOps/VGView/VGSteps.ml`, `ValueWhnf/ValueUnfold/ValueOps.ml`; the hits in `ValueDriverBlock.ml` (506), `VGInstance.ml` (3), `VGInject.ml` (4), `ValueElaboration.ml` (4), `LazyFront.ml` (22), `LazyEngine.ml` (1), `Driver.ml` (2) are casts of Template `term`/declaration records and monad dictionaries (`Obj.magic trans a`, `Obj.magic d`, `Obj.magic option_monad`, `Obj.magic md`), never the thunk carrier.  `trans_global_decls` occurs only in `PCUICToTemplate.ml`; `TemplateEnvWalk/EnvCheck/IndCheck.ml` use `trans_global_decl` (3b's acceptance). |
| Fuel on the extracted engine path | `LazyFront.ml`'s `closure_iter` and `VGWhnf.ml`/`ValueWhnf.ml`'s `vloop` match on the fuel; every `Nat.{eqb,ltb,leb,add,sub,mul,div}` / `Pos.of_succ_nat` hit in the engine modules is on a level, index, arity, length or global number (`ILLazyMachine.ml:147/152` `Pos.of_succ_nat g0`, the known F5 index cost; `Driver.ml:120–122` is `bisect`'s declaration-count arithmetic), **none on a fuel variable**; `Driver.ml` has one `let infinite_fuel = let rec f = Datatypes.S f in f`, passed to `lazy_resources`/`eager_resources` and to `unified_main_bounded`.  In the sources: `front_bound` has **0** occurrences; no `of_succ_nat`/`+`/`-` on a fuel variable (the one `of_succ_nat n` is `LazyIndex.arr_get`'s array index). |
| `ValueElaboration.ml` | `lazy_comparator`: `Some true → ConvAccepted`, `Some false → ConvRejected`, `None → fallback`, `declsT = None → fallback` — the design as built, nothing else runs. |
| `kernel_oracle` vs the kernel | `Conv_oracle.dep_order` at `l2r = false` (`kernel/conv_oracle.ml:116–128`): Var-before-Const only; `kernel_oracle (inr _) (inl _) = true`, else `false` — the same at the checker's strategy (`Expand`/`Expand`); the verdict theorems are quantified over the oracle. |
| Extraction directives | `grep Extract pipeline/*.v`: the five `ExtrOcaml*` requires, `infinite_fuel`, the four Thunk lines; nothing else. |
| Bench spot checks (committed `lazy/bench/_build/harness`, last touched by d861d42b5; single runs, `ulimit -s unlimited`, load ≈ 17) | mul30: old 23.4 ms, vlazy 8.5 (load 6.7 / cmp 1.9), veager 7.7, evalue-on 10.5; fold10_delta: vlazy 0.41 (0.24/0.17), old 0.58; E2_tauto: vlazy 0.71 (0.27/0.44), old 233.  Packet §11.5: 15.2 / 5.74 (4.48/1.25) / 5.82 / 9.96; 0.239 / 0.595; 0.673 / 226.  Same verdicts, same ratios (mine are inflated by the concurrent safechecker build).  Packet §6's rows mul30, A2_fin_proj, product_refutation_64, map200 match `results/v7-verified.tsv` and `v7-unary.tsv` to the digit. |
| Pipeline spot checks (single runs) | synthetic_2000: old 2.28 s / 332 MB, lazy 2.25 / 332, eager 2.30 / 332 (packet §5: 2.18 / 2.19 / 2.14, 324 MB); QuotImport 0.03 / 0.04 / 0.03 s; **stdlib_nat 0.19–0.20 s with all three engines** (3 runs each) — see S3. |
| Fix 1 (`lv-V7-front`) | `git merge-tree --write-tree HEAD lv-V7-front`: conflicts only in `lazy/bench/_build/harness`, `_build/harness.ml`, `lazy/gates/WP-V7.md`; the five Rocq files auto-merge.  With the merged tree's five files in place: `make -C lazy` **exit 0 (176.7 s)**, pipeline re-extracts (63.5 s), `R4A_ENGINE=lazy make -C pipeline test` **0 failures, verdicts identical** to the old engine's, `template_direct_verdict_block_lazy/_eager` **36, identical** to the baseline.  Restored to HEAD afterwards (worktree clean).  A plain copy of fix 1's `ValueEngine.v` does **not** build on HEAD (`vunfold_off_loop` not found: V6a's prototype ablation lives in that file) — the merge must be a real three-way merge, see S2. |
| Baseline worktree | `../Rocq4All-final-rb2`: `git status --porcelain` empty after my read-only probe. |

Taken from the packet, not re-run: the engine counts of §5 (a diagnostic build that is
not committed), the unary-vs-int conclusion of §6 beyond the four rows above, the perf
attributions of §6.1/§10, fix 1's own numbers (mul100 load 1072 → 9.7 ms, kchain20k
8348 → 15.7 ms, measured on `lv-V7-front`), the before/after table of §11.5 beyond my
three rows, and the D_pfilter/church_exp diagnosis of §11.3.

## 2. Design and proofs, by the checklist

**(3) The safechecker refactor.**  `annotated_head_exposure` gains
`compare_annotated : … -> conversion_verdict (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)`
(`TemplateAnnotationSearch.v:189–228`), the payload-free verdict of D4.  Because the
field's *type* carries the cumulativity or its refutation, every instance is sound by
typing: `check_inferred` (`:926–948`) builds `type_Cumul` from `ConvAccepted conv` and
declines (`None`) on `ConvRejected` — the final rejection path needs no further
argument than that `None` is a decline.  The completeness proofs that destructed
`isconv_term_view … as [conv|error no]` now destruct `compare_annotated normalize …
as [conv|no]` and close the second case with `no` (e.g.
`TemplateAnnotationCompleteness.v:291–296`): they hold for every instance.  The ~20
completeness/stability files replace `Local Definition normalize := principal_head_exposure …`
by `Context (normalize : annotated_head_exposure Σ)` and add `declsT htrans` to the
statements that mention `check_constructor(s)`/`check_inductive_at`/`check_declaration`:
universally quantified over what was a constant — strengthenings, no hypothesis added
(checked statement by statement in the diff: `TemplateConstantStability.v`,
`TemplateConstructorCheckingCompleteness.v`, `TemplateEnvCompleteness.v`,
`TemplateGlobalApplicationCompleteness.v`, `TemplateAnnotationCompleteness.v`, and the
`Context`/`Lemma` lines of the rest).  The seven remaining `isconv_term_view_iff` uses
in those files (`TemplateElaborationCompleteness.v:1236/1321`, `TemplateCaseIntegration.v:861`,
`TemplateRecursiveIntegration.v:245`, `TemplateGlobalApplicationCompleteness.v:796`,
`TemplateBidirectional.v:252/430`) are about `annotation_derivation`'s `annotate_check`
constructor, a spec-level relation stated with the certified comparator's answer, not
about the checker's computation — correct to leave.  `res_compare : environment_comparator`
(`TemplateEnvCheck.v:236–281`), fuel-free, with the justification in packet §3.2 (the
fuel-stability theorems would otherwise need a congruence over the elaborator): a
sound deviation from the plan's fuel-indexed field; in the executable the comparator's
fuel is the same cyclic `infinite_fuel` (`Driver.ml`).  `res_exposure` binds the engine
once per declaration (`template_constant_checker`'s `let`, `TemplateIndCheck.v:432`'s
abbreviation; `check_inductive_at` passes it to `check_arities`, the constructors get the
block's arities translation).  **3b**: `checked_declarations` carries
`∑ declsT, ∥ decls_translation decls declsT ∥` with
`decls_translation decls declsT := forall ds, declsT = Some ds -> trans_global_decls decls = Some ds`;
`extend_translation` is one `trans_global_decl` per accepted declaration and
`decls_translation_extend` is proved from `trans_global_decls`'s `map_option_out`;
`check_global_env` drops the accumulator, so `checked_global_env`, `export_checked` and
the theorem are untouched (diff empty).  The engine is handed `tr decls eq_refl :
trans_global_decls Σ.1.(declarations) = Some decls`, exactly `template_direct_verdict_block_lazy`'s
`translated` premise.  Inductive blocks extend it by `InductiveDecl (arities_decl mar)`
(`arities_translation_ok`, by `translation_of_extend` at `eq_refl`).

**(4) Extraction.**  `BL := ValueDriverBlock LazyValueOperations` where
`LazyValueOperations` is the operations part of `LazyValueM` split out verbatim
(`ValueLazy.v:69–155`, `LazyValueM` includes it; same for eager): the deviation of
packet §3.4 is the right fix for F3 (a functor argument is extracted whole).
`value_compare_block_lazy : BL.value_compare = VDL.D.value_compare` by `reflexivity`
ties the extracted instance to the proved one, and `template_direct_verdict_block_lazy`
is one rewrite away from `template_direct_verdict_lazy`.  `lazy_comparator`
(`ValueElaboration.v:66–84`) discharges every premise of the block theorem from the
resources (`inj`/`norm`/`cmp` at `sq w`, `guard_dec Σ`, `@guard_checking_correct cf`,
`tr decls eq_refl`) and the squashed typings; the `Some false` branch is
`discriminate (proj2 (template_verdict …) conv)` with `template_verdict … answer :=
answer = true <-> ∥cumul∥` (`TemplateConversionFoundations.v:2963`): V5's refutation,
as D4 asks.  The transfer lemma is `verdict_answer_unique` (two verdicts of one `P`
agree, else `P` and `P -> False`) — simpler than the plan's V5 route and equally
valid.  Driver.v's header: the Thunk paragraph is accurate (the `Extract Inductive`
realises the carrier as `Lazy.t`, the only `match` on it is `force` inside Thunk.v,
itself realised as `Lazy.force`, `#[private(matching)]` seals it; `Lazy.Undefined`:
`vp_G`'s slots are linked over the prefix `< g` and the goal suspensions are not in the
table, so no thunk forces itself); the fuel sentence extends to the engine and the
inventory above confirms it; the `infinite_fuel` argument holds for the engine path
(every consumer matches; the stored `vp_fuel` is only passed on).  One inaccuracy: S1.

**(5) 1b and fix 1.**  `closure_iter done f n s` runs one `iter_until … closure_bound`
chunk, then matches `n` (`LazyFront.v:572–575`): budget `2^30 · (n+1)` as before, no
arithmetic on `n`.  `closure_iter_le` (≤ `closure_bound · S n` iterations),
`closure_iter_done` (done within the budget), `closure_mono`/`lazy_front_mono`/`reduce_front_mono`
restated on `n <= n'`, `reduce_front_total` from `closure_cost <= closure_bound · S n0`
with `nia` — all local to the front files, the exported statements keep their shape
(their users unchanged).  Fix 1: `leaves_acc` moved into `LazyFront.v` with
**`leaves_acc_app : leaves_acc lvl Σ d t acc = leaves_at lvl Σ d t ++ acc`** (the full
accumulator equation, proved by `ast_ind` with one `lazymatch` per constructor; the
`tCoFix` case now emits the `ACofix j` leaves the prototype's copy omitted — the
executor noticed and made it exactly `leaves_at`), `closure_step_eq` to the old
`closure_step0`, and `closure` rewritten by `leaves_acc_nil`; the Inv/Inv2/meas proofs
only `rewrite closure_step_eq`.  Clean.

**(6) Fixes 2, 2b, 3.**  Fix 2: `vcofix_possible` (`ValueWhnf.v:160–201`) walks the
positions `credex` descends on the value and answers `false` only at value-level weak
heads whose readback `credex` cannot enter (λ-closure, its pap, fixpoint, block,
product, global thunk, stuck atom/constructor application, `Tbot`), `true` elsewhere;
**`vcofix_possible_none : vcofix_possible Tc ng v = false -> trbw v = Some x -> credex Tc ng x = None`**
(structural on `v` through `trbw`'s equations) gives **`vstep_eq : vstep P w = vstep_rb P w`**
unconditionally in both instances — the fix is semantically a no-op, the conservativeness
is the lemma, and the 15 proof sites only rewrite.  Kernel: `knr` decides from the
`FCoFix` head under a `Zproj`/`ZcaseT` frame; this is that decision on the value, with
the readback kept for the `true` cases.  Fix 2b: **`vdef_iff : vdef v = odef (trbw v)`**
(mutual structural with `vdef_atom_iff`) — exact; the exit `if vdef w'` replaces
`match trbw w'`, four proof sites use `vdef_trbw`/`vdef_iff`.  Fix 3: `vprog` gains
`vp_G` and the erased `vp_G_eq : vp_G = vlink (if vp_delta then lp_F else nodelta lp_F) vp_fuel vp_P`
(eager: `vp_G = vlink vp_fuel vp_P`); `mkvprog` is a notation filling both with `eq_refl`,
so `vload_eq` holds by computation and `vload_inv`, `vsthunk_eq`, `vthunkc_eq` give
the old forms; `f_vG`/`G_link_ok` are `f_vlink`/`link_ok` at `vp_fuel`, `gtle_G` is
reflexivity.  Semantics: an operation at fuel `n` now forces a constant's slot at the
*load* fuel `vp_fuel P` instead of `n`; in Rocq these differ, but no clause names the
slot fuel (the statements are unchanged and re-proved), and in the executable both are
the one cyclic fuel.  This is the kernel's `ref_value_cache`: one table per environment
(= per `load`), shared by every operation.  No spec change in any of the three.

**(7) Bench methodology.**  Split timing is `value_timed_with` (`harness.ml:134–154`):
`value_pre` untimed, `load` and `vcompare` timed apart, the same extracted functions as
`value_compare`'s body; the unary build (`gen_unary.py`, `build_harness.sh UNARY=1`)
drops exactly the numeral directives and realises the fuel as the pipeline's cyclic one
— a fair yardstick for F5.  Medians of 7 with per-row `uptime` lines; the §11 table is
single runs under load ≈ 7 and says so.  Two caveats: N3 (dirty-tree runs) and S3.

**(8) Proof quality, build time.**  The new proofs are direct and local; the heavy ones
(`leaves_acc_app`, `vcofix_possible_none`, `vdef_iff`) are case analyses with
explicit equations, no `admit`, no axiom, no fragile automation.  Build: no regression
visible beyond the load (lazy 194 s here vs V6a's 187 s on a quiet machine).

## 3. Findings

### Blocking

None.

### Should-fix

**S1. Trusted header names the unverified prototype modules.**  `pipeline/Driver.v:20`:
"the value-level driver `[ValueDriverBlock]` on `[LazyValueOps]`/`[EagerValueOps]`".
`LazyValueOps`/`EagerValueOps` are the *prototype*'s modules
(`lazy/theories/ValueEngineView.v:179`, `:200`, unverified, bench-only); what is extracted
and proved is `ValueLazy.LazyValueOperations` / `ValueEager.EagerValueOperations`
(`ValueDriverLazy.v:46`, `ValueDriverEager.v`).  The header is the trusted list; fix the
two names (and `ValueElaboration.v`'s header, which is right, needs nothing).

**S2. Fix 1 is not merged, and the merge must be a real merge.**  Packet §11: the
executor could not run `git merge lv-V7-front`.  Verified: the merge-tree conflicts
only in `lazy/bench/_build/harness`, `lazy/bench/_build/harness.ml` and
`lazy/gates/WP-V7.md` (take a regeneration and keep both §10/§11, renumbered); the five
Rocq files auto-merge; the merged lazy/ builds, the pipeline re-extracts, `make test`
(lazy) is green with identical verdicts, the block theorems keep the 36.  **Do not
copy the five files from `lv-V7-front`**: fix 1's `ValueEngine.v` predates V6a's
prototype ablation (`vunfold_off_loop` etc.) and that copy does not build on HEAD; the
three-way merge keeps both.  After the merge: regenerate `lazy/bench/{extracted,_build}`
and the pipeline, re-run the assumption probe and `make test` ×3 (expected: unchanged),
and re-measure §11.5's rows once with fix 1 in (the load column should drop as
`lv-V7-front`'s own numbers say).

**S3. A timing claim I do not reproduce.**  Packet §5 and §11.4: "stdlib_nat is faster
with the engine (0.46 vs 0.73 s)".  Here, three runs each on the own build:
old 0.19–0.20 s, lazy 0.20 s, eager 0.20 s, 42 MB (REJECT in all cases, as the manifest
says).  The 0.73/0.46 pair may be a load artefact or an older `tests/` build; either
re-measure or drop the sentence (the §5 table's other rows I spot-checked agree).

**S4. Open performance item, recorded (the packet's own, §11.3/§11.6).**  `vunfold1`'s
exit test is now a whole-value walk (`vdef`); on D_pfilter/church_exp (vlazy) and fact8
the value tree is exponential in the DAG, so vlazy still times out there, veager
answers `none` on D_pfilter.  The packet's next step needs either a narrower test (only
the spine positions `unf_none_tle`/`vwhnfc_tle` inspect) or a `holds` premise on
`unfold1_mono` — the latter is a spec change and a user decision.  Not a condition of
this WP; it is what decides whether the lazy instance is usable on those rows.

### Nits

- **N1.** `lazy_comparator`/`eager_comparator` (`ValueElaboration.v:66–104`) are tactic
  scripts ending in `Defined`, and copies of each other.  The extracted body is right
  (checked), but a `Definition` with an explicit `match … as r return _ = r -> _` would
  make the executable term readable at the source, and one definition over an abstract
  `value_compare` + verdict theorem would halve it.
- **N2.** `principal_head_exposure` (`TemplateAnnotationSearch.v:415–419`) restates
  `principal_comparator`'s body instead of being `head_exposure_with principal_comparator`
  (`principal_head_exposure_with` then proves the equation by reflexivity).  One
  definition would do unless `cbn` at the 8 proof sites needs the literal record.
- **N3.** `results/v7-verified.tsv` and `v7-unary.tsv` record "commit bfb10786b 161 dirty"
  / "165 dirty": the main table of §6 was run on uncommitted step-6 sources (committed as
  99e07194f/e4335b10f).  Say so in §6 or re-run on a clean tree when fix 1 lands.
- **N4.** The plan asked for a "verified build (V7)" section in `lazy/bench/RESULTS-value.md`;
  the table lives in `WP-V7.md` §6 only.  Fine, but RESULTS-value.md should point there.
- **N5.** Packet §2 says the diffs of `ValueDriverLazy/Eager.v` "only add"; `ValueDriverEager.v`
  also drops one comment line and rewrites its `Require` line.  No statement touched.
- **N6.** `vdef`'s `Tprod` case (`VGUnfold1.v:93–95`) asks `tlam vB`, i.e. a readback of
  the codomain, when it is not a λ-closure — exact (`vdef_iff`) and documented as
  unreachable on machine-built values; a value-level test of the codomain's head would
  close the last readback on that path.
- **N7.** 3b's invariant is one-directional; that the real checker's `declsT` is never
  `None` is not proved (the plan made it optional).  Soundness does not need it; it only
  means the engine path can silently fall back to the old comparator for the rest of a
  walk after one untranslatable declaration (packet: none observed).
- **N8.** `lazy/il2/Thunk.v:25–28`'s header quotes the constructor directive as
  `(fun f -> lazy (f ()))`; `Driver.v:108` uses `Lazy.from_fun` (the same function).
  Align the comment.

## 4. Summary

Everything load-bearing holds and was checked against a fresh probe of the branch
point: theorem byte-identical, 36/40/41 identical sets, no admit/axiom, no fuel
arithmetic, rejection final by V5, three green test runs with identical verdicts, the
block moved verbatim and the spec's clauses untouched, the three fixes exact, fix 1
merging cleanly with the same assumptions and tests.  Accept with S1–S3 applied; S4 and
the nits are for the follow-up.

## 5. Response (executor, lv-V67, 2026-10-22)

- **S1** done: `pipeline/Driver.v`'s header names `ValueLazy.LazyValueOperations` /
  `ValueEager.EagerValueOperations` (comment only).  Driver.v recompiles with the pipeline, so the
  assumption probe was re-run afterwards (WP-V7.md §13.1).
- **S2** done before this review landed: fix 1 was merged into lv-V67 by a real three-way merge
  (564610c4d; conflicts only in WP-V7.md and the generated harness, as predicted), rebuilt, probed,
  tested ×3 (WP-V7.md §12.1).
- **S3** resolved: the 0.73 / 0.46 s pair is the manifest's `--prop` run (prop_checker_flags), which is
  how `run_tests.sh` checks stdlib_nat; the review's 0.19–0.20 s is the default `--sprop`.  Both
  reproduce on the merged base (3 runs each, OCaml default GC, load ≈ 8): `--prop` old 0.73–0.74 s,
  lazy 0.40–0.41, eager 0.38–0.41; `--sprop` ≈ 0.20 for all.  §5 and §11.4 now name the flags.
- **S4** done on lv-V67 as fix 2c (191317c22): `vunfold1`'s exit test reads only the spine
  (`vspine_ok`), `vdef` only where `vstep` has just read the value back (WP-V7.md §12.2).  What remains
  (`vstep_rb`/`decode` reading back the whole value when `vcofix_possible` says `true`) is §13.4.
- **N3** noted in WP-V7.md §6 (dirty-tree runs at bfb10786b); clean-tree numbers are §12/§13.
  **N4**: `lazy/bench/RESULTS-value.md` points to WP-V7.md for the verified build.  **N8**:
  `Thunk.v`'s header now quotes `Lazy.from_fun`, as Driver.v.  **N5** acknowledged (the eager file also
  drops a comment line and rewrites its `Require`; no statement touched).  N1, N2, N6, N7 (proof/code
  refactors, an optional invariant) left for the follow-up.
