# WP-FFix packet: the verified closure loads the declared types (status 2026-10-22)

Branch `lv-V7-decl` (worktree `../Rocq4All-v7decl`, from `lv-V7-front` = lv-V7 +
WP-V7 fix 1, with the plan `WP-FFix-plan.md` (option (c)) on top).  Switch
`plazy-dev`.  Executor: Opus.  Nothing pushed.  To be merged into lv-V67.

**Summary.**  The verified driver's `None` on map200, A1, A2, A3, B1 (and
guarded_fix_*, B3 on veager) was `inject` declining a declared type whose leaves
were never loaded (plan §1).  `LazyFront.closure` now loads the leaves of the
DECLARED TYPES of every atom it reaches, as the prototype's `vclosure`.  All
these rows now answer `true` on vlazy and veager (B3: veager `true`), no other
verdict changed, `make lazy` is green, the assumption lists are identical, and
the pipeline's engine `None`s dropped (stdlib_nat 4 → 0, DirectImport 7 → 5,
QuotImport 9 → 2).

## 1. Commits

| commit | what |
|---|---|
| 3ecd6c509 | step 1: the closure over the declared types (constants' types; arity, parameters, indices, constructors' types/fields/indices; the driver-built leaves), proofs in LazyFront{Facts,Total,Env,Ok,Raw,Wf} |
| 1b37b5652 | step 2: projection types too (LazyFrontWf: `on_proj_type` through `smash_context`) |
| 207bf2706 | bench re-extraction and harness, results/ffix.tsv, FINAL.md §6, this packet |

## 2. Design as built (and deviations from the plan, with reasons)

`LazyFront.v` §7 (new definitions next to `closure_step`):

- `ctx_dterms np ctx`: a context's terms with their EXACT depth (a declaration
  under the declarations after it in the list, above `np`); `ind_dterms md id`:
  the arity (0), the block's parameters (0), the indices (`#params`), per
  constructor its type (`#bodies`), fields (`#bodies + #params`) and indices
  (`#bodies + #params + #fields`), per projection its type (`S ind_npars`).
  No fixed depth (the prototype's `ctx_depth = 64` is not ported).
- `atom_dterms Σ a`: `AConst c u` ↦ `subst_instance u cst_type` (body or not);
  `AInd i u` ↦ `ind_dterms` of `i`'s body at `u`; others none.
  `atom_marks`: for `AInd i u` the leaves the driver builds from the declaration
  (plan §3.2): `Lind i false`, `Lind i true`, `Linst u None`,
  `Linst u (Some #indices)`, per constructor `Lctor i k u; Lind i false`, per
  projection `Lproj (mkProjection i npars k); Lind i false`.
- `atom_type_leaves f Σ a := filter type_leaf (marks ++ leaves of the dterms)`,
  `leaf_inds` (the prototype's `extra_inds`), `leaf_kids := leaf_atoms ++ leaf_inds`,
  `atom_kids Σ a ls` (below), `atom_leaves` (body leaves accumulated onto the type
  leaves, linear walk).  `closure_step` pushes `(Some (c, b), atom_kids Σ c ls)` and
  folds `st_leaf` over `ls`; `closure`'s root: `leaf_kids` of the goal's leaves.
  `lazy_checks`, `mk_lazy_prog`, `lazy_front`, both `vload`s: unchanged.

Deviations:

1. **An inductive is visited per body, its block's inductives are its children**
   (the prototype's way), not "the whole block per visit, same-mind atoms
   excluded" (plan §3.3).  Reason: the atom table is `cs_out` (the emitted
   atoms); a visit that excluded the sibling atoms from the children would not
   emit them, and the telescopes substitute them (`template_inductive_subst`).
   `atom_kids` for `AInd i u` = the block's inductives at `u` (`sib_atoms`) ++ the
   leaf children of OTHER blocks (same-mind atoms dropped: a leftover `tInd kn u'`
   at another instance in a constructor type would otherwise make the closure
   chase instances of the block; not loaded, see §6).  Ranking: the siblings have
   equal rank, so the search's invariant (`LazyFrontTotal.Inv2`) asks a rank that
   does not increase along children and DEcreases below an atom with a δ body
   (`HRrank`/`HRstrict`, `fi_rank`/`fi_strict`), the stack's ranks are
   non-increasing (`j_chain`), and the post-order (`j_sorted`) is stated for δ
   atoms only — the only ones `lazy_checks`' order check reads.  `front_reach`
   closes every level under blocks (`sibs`) and keeps the children of lower rank.
2. **Hypothesis atoms and declined leaves of declared types are dropped**
   (`type_leaf`), instead of proving them absent (closedness and `tsyn` of every
   declared type).  A declared type is closed (the goal's context is not its
   context; exact depths make this a no-op on a well-formed environment) and is
   never translated to code (a declined construct only makes that type's
   `inject` decline at run time, as before; `st_bad` keeps guarding the goal and
   the bodies).  So the only new environment condition is `refs` (below), and
   `front_input` needs no `fi_type_leaves`.
3. **A new predicate `refs Σ nc ni`** (LazyFrontEnv) rather than extending
   `below`: every `tConst` below `nc`, every `tInd`/`tConstruct`/`tCase`/`tProj`
   (by block) below `ni`.  `below` stays what it was (the level bound of the
   branch contexts in `syn_clean`, transparent constants and cases only).  A
   constant's terms are `refs (ilev c) (ilev c)`, a block's `refs (ilev kn)
   (S (ilev kn))` (a block mentions itself).  `front_rank`: `AConst c ↦ S (ilev c)`,
   `AInd i ↦ S (ilev (inductive_mind i))` (every constant and inductive now has
   children, not only transparent constants), hypotheses as before.
4. `LazyEngineImpl.v`: no textual change (the `ENV_RAW` signature names
   `LazyFrontRaw.env_raw`, whose new fields are discharged in `LazyFrontWf`).

## 3. Proofs (statements of the final theorems, `front_facts` and the drivers unchanged)

- `LazyFrontFacts.v`: `aleaves`/`akids` (an atom's leaves: δ body then declared
  types; its children); `Pall` over all expanded atoms' leaves; `po_pall` for the
  non-atom leaves; `fo_mem_goal`/`fo_mem_body` unchanged (`body_kids_in`: an atom
  with a body is not an inductive); `atom_type_leaves_ext`, `type_leaves_nobad`,
  `type_leaves_nohyp`, `closure_step_eq` via `atom_leaves_eq`.
- `LazyFrontTotal.v`: §2.1 above; `an_nobad` (a declined leaf is the goal's or a
  body's), `an_checks` through `body_kids_in`.
- `LazyFrontEnv.v`: `env_ok` + `eo_crefs`, `eo_irefs`, `eo_vrefs`; `lref`,
  `leaves_refs` (the leaves of a `refs` term, nested branch contexts included);
  `front_rank`, `sibs`, `sibs_sibs`, `ilev_pos`/`ilev_inj`, `in_leaf_inds`,
  `kids_kref`, `type_leaves_lref`, `front_rank_kids` (strict, or a sibling of an
  inductive), `reach`/`reach_closed`, `front_input_syn` (+ `fi_strict`).
- `LazyFrontOk.v`/`LazyFrontRaw.v`: `ef_*refs`, `er_crefs`/`er_irefs`, `refs_*`
  (lift, subst, subst_instance), `ctx_dterms_pos`, `raw_view_refs`.
- `LazyFrontWf.v` (the new metatheory, from `on_global_env`, no new hypothesis):
  `mnode` also asks `tInd`/`tConstruct`/`tProj` to name a declared inductive
  (`typing_mentions` extended); `mentions_refs`; `lift_mentions`; `htest_it_mkProd`
  (a telescope's declarations are subterms), `htest_mkApps_inv`, `refs_abs`;
  `er_crefs_trans` (type and body in the prefix); `er_irefs_trans`: the arity in
  the prefix and its telescope (`ind_arity_eq`) for the parameters and indices,
  the constructor's type in the arities environment and its telescope and
  conclusion (`cstr_eq`, `cstr_concl`) for the fields and indices, the block
  abstraction; projections by `on_proj_type` (`smash_context_terms`, `in_projs`,
  `trans_subst`/`trans_lift` of TemplateConversionFoundations).
- No `Admitted`/`admit`, no `Axiom`/`Parameter` added (grep).  Fuel and search
  bound untouched.

## 4. Assumptions

Probes over this branch's lazy build (MetaRocq `.vo` read-only from ../Rocq4All-v7)
and over pipeline/Driver.v built against it; sorted name lists compared with
WP-V7 §2's baseline lists:

- `template_direct_verdict_lazy`, `_eager`, `template_direct_verdict_block_lazy`,
  `_eager`, `lazy_comparator_answer`, `eager_comparator_answer`: **36 each,
  identical** to WP-V7 §2's 36.
- `run_checker_sprop`, `run_checker_sprop_lazy`, `_eager`, `run_checker_prop`,
  `run_checker_prop_lazy`, `_eager`: **41 each, identical** (the 40 + `infinite_fuel`).
- `git diff e4335b10f -- lazy/theories/ValueDriverLazy.v lazy/theories/ValueDriverEager.v
  lazy/theories/ValueSpec.v safechecker/theories/TemplateExportPipeline.v
  pipeline/Driver.v lazy/theories/ValueDriverBlock.v`: empty.

## 5. Bench (single runs; harness re-extracted; machine shared)

`lazy/bench/results/ffix.tsv` (plan rows; the A1/A2 lines are the 600 s timeouts of
the first run, killed at A2 veager), `ffix-run2.tsv` (B3/E2 at 300 s; the four A/B
rows, map200 and B3 in a DIAGNOSTIC build with the two readbacks of `vstep`/`vunfold1`
skipped, as the plan's probe and WP-V7 §6.1(2): the same experiment, not committed
code), `ffix2.tsv` (the remaining rows of v7-verified.tsv that finished there).  `harness
run ROW SIDE 1`, ms, load = `reduce_front`/`vload`, cmp = the run; load average 6–20.

| row | v7 vlazy/veager | vlazy (load/cmp) | veager (load/cmp) |
|---|---|---|---|
| map200 | none/none | **true** 43290 (41/43248) | **true** 42828 (44/42784) |
| map200, no readback | – | true 37.3 (13.3/24.0) | true 36.3 (13.3/22.9) |
| A1_fin_proofs | none/none | > 600 s (readbacks) ; no readback: **true** 47.5 (11.6/35.9) | > 600 s ; no readback: **true** 42.2 (11.8/30.4) |
| A2_fin_proj | none/none | > 600 s ; no readback: **true** 12.6 (1.9/10.7) | no readback: **true** 12.4 (1.8/10.6) |
| A3_fin_free | none/none | no readback: **true** 9.6 (1.4/8.2) | no readback: **true** 9.1 (1.4/7.7) |
| B1_search_proofs | none/none | no readback: **true** 41.7 (9.8/31.9) | no readback: **true** 29.5 (9.0/20.5) |
| guarded_fix_8/16/32 | none/none | **true** 0.074/0.070/0.091 | **true** 0.063/0.104/0.090 |
| B3_search_free | none/none | timeout (300 s; also without readbacks: δ-off lazy, as the prototype, WP-V6a §2) | **true** 53.9 (0.47/53.4); no readback 7.9 |
| E2_tauto | timeout/true | timeout | true 0.72 |
| mul30 | true/true | true 20.1 (0.80/19.3) | true 20.2 |
| mul100 | true/true | true 2478 (11.7/2467) | true 2491 |
| fold10_delta | true/true | true 11.4 (0.15/11.3) | true 14.2 |
| product_refutation_16/32/64 | false | false | false |
| cofix_observations_8/16/32 | true | true | true |
| beta_8..64, applications_8..64 | true | true | true |
| open_mul | none/none | none (open term) | none |
| kchain20k | true/true | true 51.8 (18.8/33.0) | true 47.3 |

Not re-run (300 s timeouts in v7-verified.tsv for both sides, readback-bound):
fold200, rev1000, C1_gcd_wf, C2_vrev, D_pfilter, kchain100k, fold_Nadd.
**No verdict changed** other than the `none` → `true` rows.  The seconds of map200
and A1/A2 are WP-V7 §6.1(2) (the readbacks: 43 s → 37 ms on map200 without them),
for lv-V67's readback fix.

**Load (corrected after review, WP-FFix-review.md §4 should-fix 2).**  Against
the actual base (lv-V7-front 2592fbeb6, fix 1, same machine, same hour; the
reviewer's single runs): map200 18.7 → 42.9 ms (cold: the harness reports the
warm-up itself above 30 s; the warm no-readback build gives 13.3), A2 1.48 →
1.86 (+25 %), kchain20k 15.0 → 18.8 (+25 %), mul30 0.72 → 0.78 (+8 %),
fold10_delta 0.134 → 0.148 (+10 %), guarded_fix_8 0.026 → 0.053.  This is
**above the plan's "≤ 15 %" on two rows** (A2, kchain20k).  The comparison with
v7's 150 ms (map200, before fix 1) was against the pre-fix-1 quadratic load and
said nothing.  Likely cause: four linear `lz_inductive Σ i` lookups per
inductive visit (`LazyFront.v` `atom_dterms`/`atom_marks`/`atom_kids`, lines
656/671/706, and `sibs`) where the prototype does one; a KP item-1 candidate,
not fixed here (proof impact: the `_eq`/`_ext` lemmas only; measure first).
kchain20k's 18.8 ms is 1.26x the prototype's 14.9, which loads the same types.

**fold10_delta (corrected after review, should-fix 1).**  The earlier sentence
"fold10_delta's run phase 3.0 → 11.3 ms, a regression" was mis-attributed: the
base harness (fix 1, before this WP) already runs fold10_delta's cmp at
11.4 ms on the same machine (mul30 19.6 vs 19.7 likewise); the 3.0 ms was
v7-verified.tsv's quieter pre-fix-1 median.  Nothing here is caused by
WP-FFix.  (On lv-V67, fix 3 stores the δ-off table once per load and fixes
2/2b remove the readbacks; see WP-V7.md §13 for the merged numbers.)

## 6. Pipeline

`make -C pipeline test` (built against this lazy, RFLAGS pointing at
../Rocq4All-v7's MetaRocq): **0 failures** with `R4A_ENGINE=` (old), `lazy`,
`eager`; the three printed tables with timings stripped are identical.  Engine
counts (diagnostic copy of the extracted checker counting `lazy_comparator`'s /
`eager_comparator`'s answers; not committed), lazy = eager:

| input | accepted | None (fallback) | WP-V7 §5 (lazy) |
|---|---|---|---|
| synthetic_500 | 2 | 0 | 2 / 0 |
| stdlib_nat | 22 | 0 | 18 / 4 (eager 16 / 6) |
| le_trans | 5 | 0 | 5 / 0 |
| logic | 8 | 0 | 8 / 0 |
| DirectImport | 20 | 5 | 18 / 7 |
| QuotImport | 86 | 2 | 79 / 9 |

No rejection, no missing translation.  The remaining `None`s (DirectImport 5,
QuotImport 2) were not investigated here and are **not claimed to be of the
declared-types class**; their diagnosis on the merged lv-V67 is WP-V7.md §13.

## 7. What remains of the LIMIT (FINAL.md §6 amended)

`inject` still declines a declared type with (a) a hypothesis atom or a declined
construct (impossible / a run-time decline as before), or (b) a reference to its
own block at another universe instance (a leftover `tInd kn u'` of the block
abstraction; such atoms are not loaded).  No bench row is known to hit either.
"Lifted" means: the declared types are loaded; `inject` can still answer `None`
on a leaf the closure does not reach by a path it can see, which today is (a)/(b).
The remaining pipeline fallbacks (§6) are not claimed to be of this class (see
WP-V7.md §13).

Note (review nit 2): `atom_kids` maps a `Lproj p` leaf to `AInd p.(proj_ind) []`
(`LazyFront.v:693`, the prototype's monomorphic choice).  For a
universe-polymorphic record this visits the block at the EMPTY instance and
loads junk atoms; the projection step reads the record at the instance of the
projected value's type, whose atom is already visited.  Redundant, not a LIMIT
(no `None`); kept for prototype fidelity.
