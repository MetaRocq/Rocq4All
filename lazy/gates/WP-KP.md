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
