# WP-FFix plan: the verified driver's `None` on map200 / A1 / A2 / A3 / B1 (2026-10-22)

Branch `lv-V7-ffix` (worktree `../Rocq4All-v7ffix`, from `lv-V7` e4335b10f).
Planner: Fable.  Executor: Opus.  Switch `plazy-dev`.  Nothing pushed.

**Summary.**  WP-V7 §6.2's hypothesis (an `FFix` frame LIMIT) is refuted: on
all five rows the `FFix` frame is stepped through by `unfold1`, and the `None`
comes later, in `vneutral`'s constructor telescope, from `inject` declining a
declared type whose SORT atom was never loaded.  The verified front end's δ
closure loads the goals' leaves and the δ bodies only; the prototype's closure
also loads the DECLARED TYPES (ValueEngine.v §2), which is why `evalue`
decides.  Fix: port that extension to `LazyFront.closure`.  Probe (OCaml,
extracted side): the five rows then answer `true` on vlazy and veager, and so
do `guarded_fix_8/16/32` (V1's "FFix LIMIT" rows: same cause) and B3 on veager.

## 1. Root cause (traced inside the extracted block)

Probe: a copy of the committed extraction (`lazy/bench/extracted` @ e4335b10f) with
the twelve mutually recursive functions of `ValueDriverBlock` wrapped to print
their views on entry and their `None` exits (no change to the code they run).
All five rows, int build, fuel 2^30, `vlazy` (veager identical):

```
> vcompare → vreduce δ (type) → veqappr
  > veqwhnf  Const map [App4] | Ctor list#0/1 [App3]         map200 (A*: Const map [App5] | Ctor t#0/1 [App4])
   > veqwhnf Const seq [App2; FIX] | Ctor list#0/1 [App3]    one unfold1: the fix stuck on the constant argument
    > veqwhnf Ctor list#0/1 [App3] | Ctor list#0/1 [App3]    one more unfold1: seq unfolded UNDER the FIX frame, map re-run
     > vrigid → vneutral (two Ctor) → vtelescope 3           NONE, before any vcompare call
```
(B1: `Const manyB [App2]` → `Const map [App4]` → `Const seq [App2; FIX]` → the same.)

- The `FFix` frame is NOT the cause: `ValueUnfold.unf`'s `TAfix` case
  (`lazy/theories/ValueUnfold.v:76-80`) steps the recursive argument and
  re-applies the fixpoint, exactly as the prototype's `vunfold1`
  (`ValueEngine.v:435-438`); the trace shows `[App; FIX]` → `Ctor [App]` in one
  `unfold1`.  No `vframes`/`vreject` with an `FFix` frame is ever reached.
- The `None` is `vtelescope`'s first step (`ValueDriverBlock.v:468`):
  `L.inject P #|Γv| [] (decl_type d)` on the first declaration of
  `template_constructor_telescope` (`safechecker/theories/TemplateConversion.v:364`)
  of `cons` (resp. `Vector.cons`): `A : Type@{list.u0}`.  (No `vcompare` entry
  under `vtelescope`, so neither `template_and` nor a let body is involved.)
- `inject` = `VGInject.vinject` (`VGInject.v:76-81`; eager twin `ValueInject.v`):
  `None` iff a leaf of the term is not in the program's tables (`memb_at`), or
  the code is unscoped.  `leaves_at (tSort s) = [Latom (ASort s)]`
  (`LazyFront.v:244`).  The sort atom `Type@{list.u0}` is a leaf of `list`'s
  DECLARATION (its parameter's type), which no goal mentions, and
  `LazyFront.closure_step` (`LazyFront.v:531-548`) chases only the goals'
  leaves and the δ bodies (`atom_body`, `:502-511`) of the atoms reached: a
  declaration's types (constant types, arities, parameters, indices,
  constructor types/arguments, projection types) are never loaded.
- Why mul30/fold10_delta decide: `S`'s telescope is `[n : nat]`, whose only leaf
  `AInd nat` the goals mention.  Every row whose comparison reaches a
  constructor of a parametrised inductive (`cons`, `Vector.cons`, `exist`) hits
  this; the pipeline's `None`s (WP-V7 §5: stdlib_nat 4, DirectImport 7,
  QuotImport 9) are likely the same cause (to be measured, §5).
- This LIMIT is not in FINAL.md §6's list.  It is WP-V2 §(VL0b) "run-time
  check" (`ValueSpec.v:349-358`: `inject` may answer `None` on an unknown
  leaf) — spec-permitted, never listed as a loss.  VALUE_PLAN.md:1328 lists the
  prototype's "δ closure extended by declared types" as a prototype feature;
  it was not ported to the verified front end.
- Prototype: `ValueEngine.v:147-243` (`decl_terms`, `ind_type_terms`,
  `atom_type_terms`, `extra_inds`, `child_atoms`, `atom_children`,
  `vclosure_step`, `vclosure`): an atom's children are the leaves of its δ body
  AND of its declared types; a constructor/case/projection leaf adds its
  inductive (`AInd i u`) as an atom.  Header `ValueEngine.v:48-54` states the
  purpose ("so that `vinject` finds its leaves in the tables").

**Confirmation of the fix (probe, OCaml only, no Rocq change).**  The
prototype's closure ported into the extracted `LazyFront.closure_step`/`closure`
(children `child_atoms`, leaves of the declared types added to the state; the
drivers, `vinject`, `memb_at` untouched):

| row | vlazy | veager | vlazy, readbacks skipped (§6.1(2) experiment, lazy only) | evalue (v7-verified.tsv) |
|---|---|---|---|---|
| map200 | true, 43.3 s (load 172 ms, cmp 43.1 s) | true, 43.8 s | true, 251 ms (load 146, cmp 104) | true, 30 ms |
| A1_fin_proofs | true (> 120 s) | true (> 120 s) | true, 133 ms (27 / 106) | true, 27 ms |
| A2_fin_proj | true (> 120 s) | (same) | true, 33 ms (5 / 28) | true, 7 ms |
| A3_fin_free | true (> 120 s) | (same) | true, 27 ms (5 / 23) | true, 6 ms |
| B1_search_proofs | true (> 120 s) | (same) | true, 106 ms (18 / 89) | true, 13 ms |
| guarded_fix_8/16/32 (were none/none, WP-V7 §7 "the FFix LIMIT as in V1") | true | true | – | none |
| B3_search_free (was none/none) | > 60 s (δ-off lazy: the prototype's `evalue` also times out, WP-V6a §2; V6a's row) | true, 54 ms | > 120 s | error |
| E2_tauto | > 60 s (as v7-verified.tsv) | true, 1.0 ms | true, 217 ms | 84 ms |
| mul30 (regression) | true, 30 ms (v7: 22.9; the larger table in `vlink` per op) | true, 28 ms | true, 9.7 ms | 1.9 ms |
| fold10_delta, product_refutation_16, cofix_observations_8/32, beta_8, applications_8, open_mul | verdicts as v7-verified.tsv (open_mul stays `none`: an open term) | same | – | – |

The seconds are WP-V7 §6.1 cause (2) (a readback per `whnf`/`unfold1`; with the
two readbacks skipped the run phase is 23–106 ms).  The remaining 4–5x over the
prototype is §6.1(3) (`vlink` per operation, now over a larger table) plus
§6.1(1); both are WP-V7's follow-ups, not this WP's.  Load grows ≤ 15 %
(map200 150 → 172 ms, A1 24 → 27 ms).

## 2. Interaction with V6a

lv-V6a (3576a436a) changes `vunfold1` (δ-on loop, `vp_Gon` table), `ValueUnfold.unf`'s
body table, the `twf` invariant and the VG/Value arity ports (WP-V6a §4); it does
not touch `LazyFront.closure`, `VGInject`/`ValueInject`, `memb_at` or the driver.
The `None` arises after the δ steps, in `vneutral`'s telescope, so it SURVIVES
V6a unchanged (prediction for lv-V67: the five rows still `none`; the executor
confirms with one run of `ROWS='map200|A2_fin_proj'`).  V6a's `vp_Gon` is built at
load from `lp_*`; a larger atom table is fine for it.  No conflict: this WP edits
`LazyFront*.v`, `LazyEngineImpl.v`'s `ENV_RAW` signature and the `env_raw`
discharge; V6a does not.

## 3. Design: extend the verified closure by the declared types (option (c))

Not (a) (lift the `FFix` LIMIT: a typed walk of `fixapp`'s spine, WP-V4 §2; it
would not change these verdicts) and not (b) (reduce the stuck argument: the
engine already does, `unf`'s `TAfix` case).  Both would be wasted.  The
`guarded_fix_*` rows' `none`, attributed to the `FFix` LIMIT since V1 (WP-V7
§7), have the SAME cause: with the probe's closure they answer `true` (§1).  No
bench row is known to hit the `FFix` LIMIT; `open_mul`'s `none` is the open
term (unchanged).

Kernel/il2 correspondence: the kernel's `mk_clos (usubs_consv env e) t` reads a
declared type from the environment on demand; il2proto's `intern`
(`rocq-conv/kernel/il2proto.ml:311-318`) allocates atoms on demand in a mutable
table.  The verified instance's atom numbering is fixed at `load` (pure
`tables`, `lp_ng`; no store, V6a's D1), so everything the driver may `inject`
must be in the tables before the run: the prototype's deviation (ValueEngine.v:48-54),
kept.  Spec unchanged (VL0b still allows `None`; fewer cases).

In `lazy/theories/LazyFront.v` (next to `closure_step`, `:531`):

1. `decl_leaves Σ lvl np ctx : list leaf`: the leaves of every declaration's
   TYPE and body of a context, each read at the depth of its position
   (`#|post| + np`), as `ctx_leaves` (`:230-236`) reads let bodies.  NOT the
   prototype's `ctx_depth = 64` (`ValueEngine.v:163`): a fixed depth creates
   `AHyp` leaves past 64 binders and is not provably closed.
2. `atom_type_leaves Σ lvl a : list leaf` (the prototype's `atom_type_terms`
   as leaves; closed terms through `leaves_at lvl Σ k`):
   - `AConst c u`: leaves of `subst_instance u cst_type` at depth 0, body or
     not (`vneutral` injects the type of an opaque constant too,
     `ValueDriverBlock.v:583`);
   - `AInd i u`, for the WHOLE block `md` of `inductive_mind i` (visiting one
     body loads the block): for each body `k`: `Latom (AInd (mkInd mind k) u)`
     (the telescopes substitute the block, `template_inductive_subst`),
     `Lind (mkInd mind k) false`, `Lind … true`, `Linst u None`,
     `Linst u (Some #|ind_indices|)` (the singleton step's projection cases,
     `ValueDriverBlock.v:393-397`, and the case frames' predicates), leaves of
     `subst_instance u ind_type` (depth 0), `decl_leaves` of the params (np 0)
     and of the indices (np `#|params|`); for each constructor `j`:
     `Lctor (mkInd mind k) j u`, leaves of `subst_instance u cstr_type` at depth
     `#|ind_bodies|`, `decl_leaves` of `cstr_args` (np `#|ind_bodies| + #|params|`),
     leaves of each `cstr_indices` term at depth `#|ind_bodies| + #|params| + #|cstr_args|`;
     for each projection `p`: `Lproj (mkProjection (mkInd mind k) npars p)`,
     `Lind … false`, leaves of `subst_instance u proj_type` at depth `S #|params|`;
   - other atoms: `[]`.
   Check against every `L.inject` site of `ValueDriverBlock.v` (:84, :148, :177,
   :180, :232, :378, :381, :397, :464, :468, :574, :583, :584, :684, :686): each
   injected term's leaves are the goal's, the view's values' (already loaded),
   or in this list.
3. `extra_inds ls`: as the prototype (`ValueEngine.v:197-205`): `Lctor i _ u`,
   `Lind i _ :: Linst u _`, `Lproj p` ↦ `AInd i u` (monomorphic for `Lproj`).
   `child_atoms ls := leaf_atoms ls ++ extra_inds ls`, MINUS, for a visit of
   `AInd i u`, the atoms of the same `inductive_mind` (loaded by this visit;
   needed for the ranking, §4.3).
4. `closure_step`: on a new atom `c`, `ls := body leaves ++ atom_type_leaves c`,
   push `(Some (c, b), child_atoms ls)`, fold `st_leaf` over `ls`;
   `closure`'s root: `child_atoms (leaves_at … t)`.  `lazy_checks`, `mk_lazy_prog`,
   `lazy_front`, `reduce_front`, both `vload`s: unchanged (the order check still
   decides the post-order at run time).

Bench side (`lazy/bench`): no change but re-extraction.

## 4. Proof impact (statements of the final theorems and `VALUE_ENGINE` unchanged)

1. `LazyFrontFacts.v` (821 l.): `kids_of`/`rootkids`/`fkids` (`:313-316`) over
   `child_atoms` of the extended leaves; `Pall` (`:327`) gains "a declared-type
   leaf of a pushed atom"; `Inv` (`:331-340`), `Inv_step` (`:359-451`), `clo_st`
   (`:505`) re-proved.  `front_facts` (`fo_mem_goal`, `fo_mem_body`, …): statements
   UNCHANGED (all are ⊇ facts; the driver's proofs read only `fo_*`, and
   membership is a run-time check).  Do not add an `fo_mem_type` fact: no theorem
   needs it.
2. `LazyFrontTotal.v` (824 l.): `front_input` (`:712-720`) gets
   `fi_type_leaves` (no `Lbad` in `atom_type_leaves` of an atom of `R`) and
   `fi_closed`/`fi_rank` over the extended kids; `closure_cost` (`:658`),
   `closure_done` (`:670`), `an_nobad` (`:740`), `lazy_front_some` (`:813`).
3. `LazyFrontEnv.v` (603 l.): `env_ok` (`:149`) + fields "declared types are
   `tsyn`, closed at their depth, `below` their declaration" (`cst_type` below
   `ilev Σ c`; an inductive's types below `ilev Σ mind` — `below` (`:125-132`)
   counts transparent constants and cases only, so a block's self-references
   via `tInd`/`tConstruct` are not ranked: hence the same-block exclusion of
   §3.3); `front_rank` (`:515`): `AInd i u ↦ S (ilev Σ (inductive_mind i))`;
   `reach`/`front_small` (`:551`, `:573`); `front_input_syn` (`:585`).
4. `LazyFrontOk.v`: `env_front` (+ fields), `env_front_env_ok`;
   `LazyFrontRaw.v`: `env_raw` (`:286`) + fields `er_types` (constant types,
   arities, params/indices/ctor types/args/indices/proj types: `pfrag`, closed,
   `below`), `env_raw_front` (`:513`); `LazyEngineImpl.v`: `ENV_RAW` (`:131-134`)
   signature follows.
5. `LazyFrontWf.v` (`env_raw_trans`, `:409-535`): the new fields from
   `on_global_env` (`onConstantType`/`on_type`, `onArity`, `onParams`,
   `onConstructors`' `on_ctype`/`on_cargs`/`on_cindices`, `onProjections`),
   closedness from typing (`PCUICClosedTyp`), `below` from `typing_mentions`
   (`:279`) / `mentions_below` (`:339`), `pfrag` from `HR1` (typed ⇒ `pfrag`) and
   an `HR1a`-style hypothesis for the constructors' types (typed in `arities_env`);
   pattern = `er_params_trans`/`er_args_trans` (`:447-520`), which already do this
   for the let bodies of the same contexts.  `LazyEngineTyped.pfrag_typed`
   discharges `HR1`.  This is the one piece of new metatheory.
6. `LazyEngineProofs.v` (`reduce_front_facts`, `reduce_front_ok`),
   `VGInstance.v`/`ValueInstance.v` (`vload_inv`): re-check, statements unchanged.
   `ValueEngine.v` (prototype): untouched.

Estimate: §3 defs 0.5 d; 4.1–4.3 1.5–2 d; 4.4–4.5 1–1.5 d; bench + pipeline +
packet 0.5 d: **3.5–4.5 executor days**.

## 5. Executor steps and acceptance

0. Build as WP-V6a §9 (switch for the whole shell, `make mrproper`, regenerate
   `Makefile.rocq`; MetaRocq `.vo` read-only from `../Rocq4All-final-rb2`).
   Record the baseline: `Print Assumptions` lists (repro `lazy/gates/repro/v6a_pa.v`)
   and `ValueDriverTests.v`, `v6a_run.v`.
1. `LazyFront.v`: §3.1–3.4.  Then `make lazy` to see what breaks (expected: the
   files of §4).
2. §4.1–4.3, then 4.4–4.5, then 4.6.  No `Admitted`, no new `Axiom`/`Parameter`
   (the `ENV_RAW` module type is a signature, discharged by `EnvRawWf.env_raw_of`).
3. Acceptance, proofs: `make lazy` green; `Print Assumptions` of
   `template_direct_verdict_lazy`/`_eager`: the 36, identical lists;
   `unified_main_bounded (resources_without_fuel (lazy_resources …))`: the 40;
   `git diff e4335b10f -- lazy/theories/ValueDriverLazy.v lazy/theories/ValueDriverEager.v
   lazy/theories/ValueSpec.v safechecker/theories/TemplateExportPipeline.v`: empty
   (ValueSpec.v: at most comments); `ValueDriverTests.v` and `v6a_run.v`: same answers.
4. Acceptance, bench: re-extract (`make -C lazy/bench coq`, `./build_harness.sh`),
   `ROWS='map200|A1_fin_proofs|A2_fin_proj|A3_fin_free|B1_search_proofs|mul30|mul100|fold10_delta|product_refutation_16|cofix_observations_8|guarded_fix_8|guarded_fix_16|guarded_fix_32|open_mul|beta_8|E2_tauto|B3_search_free'
   ./run.sh results/ffix.tsv 3 300 "old vlazy veager evalue"`:
   - the five rows: `true` on vlazy and veager (within the 300 s timeout they
     may still be slow: §1's seconds are §6.1(2); if a row times out, re-run it
     with 600 s or, as the probe, with the two readbacks skipped in a
     diagnostic build, and say so);
   - `guarded_fix_8/16/32`: `true` on both; `B3_search_free`: `true` on veager;
     every other row's verdict = `v7-verified.tsv`'s (open_mul stays `none`,
     product_refutation stays `false`);
   - load within 1.2x of `v7-verified.tsv`.
5. Acceptance, pipeline: `make -C pipeline test` 0 failures for `R4A_ENGINE=`,
   `lazy`, `eager`, verdict columns identical; the engine-count diagnostic of
   WP-V7 §5 re-run: report the `None` counts (expected to drop from 4/7/9).
6. Packet `lazy/gates/WP-FFix.md`: the trace (one row), the numbers, the
   `Print Assumptions` diff, FINAL.md §6 amended ("inject on an unloaded leaf"
   listed as the LIMIT that remains for atoms outside the closure: none known).

Order with the other WPs: this first (verdicts), then WP-V7 §6.1 (1)–(3) for
the speed; V6a's rebase (lv-V67) is independent of the files here.

## 6. Risks

1. Ranking/termination of the extended closure (`fi_rank`): a block's types
   mention the block itself; handled by loading the block per visit and
   excluding same-mind atoms from the kids (§3.3).  If a declared type mentions
   a transparent constant YOUNGER than the declaration (impossible in a wf Σ:
   `typing_mentions`), the run-time `lazy_checks` declines the load (`None`),
   never a wrong answer.
2. `Lbad` in a reachable declared type (a primitive/array in a type): the
   load declines, as today for bodies; `fi_type_leaves` is discharged as
   `fi_body_leaves` (the translation `trans_global_decls` already excludes them).
3. Load time: more atoms and `leaves_at`'s quadratic walk (§6.1(1)) on large
   declarations; measured ≤ 15 % on these rows.  `vlink` per operation (§6.1(3))
   grows with the table — WP-V7's follow-up.
4. Unforeseen `inject` sites: if a row still answers `None`, the trace wrapper of
   §1 (OCaml, on the extracted copy; kept in the executor's scratch) finds the
   site in minutes.
5. `Linst`/`Lind true` leaves for the singleton step: verified by
   `ValueDriverTests.v`'s singleton problem; if its leaves differ from §3.2, add
   what the trace shows.
