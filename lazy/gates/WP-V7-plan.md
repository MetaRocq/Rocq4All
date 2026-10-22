# WP-V7 plan: extraction of the verified value driver; the value engine as the checker's conversion

Branch `lv-V7` (worktree `../Rocq4All-v7`, from `lv-final-rebased2` @ da5059c16,
unified-import b3da157c7).  Switch `plazy-dev`.  Planner: Fable, 2026-10-22.
Executor: Opus; reviewer: Fable.  Nothing is pushed.

Goals (user): (1) extract the verified driver (`LazyValueM`, `EagerValueM`) and
re-measure B2's rows against `old`; (2) `checker.exe` checks with the verified
value engine as its conversion, same end-to-end statement
(`unified_main_bounded_sound`), same `Print Assumptions`; (3) `make test` with
the engine, timings old/lazy/eager on the tests and the Lean fixtures.

## 0. Findings the plan rests on (probed 2026-10-22 against ../Rocq4All-final-rb2's .vo)

F1. **Where the checker converts.**  Exactly one call site:
`check_inferred`, safechecker/theories/TemplateAnnotationSearch.v:869-893, line 886:
`isconv_term_view wfΣ hInj hNorm hComparison hIA expected (sort_of_sort expected)`
(PCUICSafeConversionComplete.v:35, the certified PCUIC comparator; result type
`conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)`, PCUICSafeConversion.v:117-124:
`ConvSuccess : P -> _ | ConvError : conversion_error -> (P -> False) -> _`, so
soundness AND refutation are carried by the result).  Everything else the
elaborator computes with is already a parameter: the record
`annotated_head_exposure Σ` (TemplateAnnotationSearch.v:192-198, two fields:
`expose_annotated_head`, `reduce_cache_head`), threaded as `normalize` through
every search function and instantiated once, by `principal_head_exposure`
(TemplateAnnotationSearch.v:366), in `TemplateEnvCheck.v:48` (constants) and
`TemplateIndCheck.v:428` (constructors).  The elaborator is NOT parametric in
conversion; it is parametric in head exposure.  The checker's `template_compare`
(TemplateConversion.v:823) is not on the pipeline's path at all (it is the direct
driver of lazy/ and the bench's `old` side).

F2. **Assumptions.**  `Print Assumptions` of
`unified_main_bounded (resources_without_fuel quoted_resources)` (= what
`run_checker_sprop` runs, Driver.v:72): **40** = the engine theorems' 36
(`template_direct_verdict_lazy`/`_eager`, FINAL.md §3) + `assumed_injectivity`,
`assumed_normalization`, `assumed_comparison_injectivity`, `assumed_guarded`
(TemplateQuoteCheck.v:36-41).  The `prop` variant: 40 likewise.
`unified_main_bounded_sound`: 36.  So the engine theorems add NO axiom to the
checker (`guard_checking_correct`, `proof_irrelevance` are already there).

F3. **Extraction of the engine works; extraction of the driver functor does not.**
`Separate Extraction` of `LazyValueM.load/whnf/unfold1/view/plug/fast/decode/inject`
and `EagerValueM.load` (ValueLazy.v:64, ValueEager.v:90): exit 0, ~140 files each.
Any application of the driver functor (`ValueDriverSound LazyValueM`,
`ValueDriverVerdict LazyValueM`, `ValueDriverLazy.VDL.D.value_compare`) fails with
"The informative inductive type prod has a Prop instance" (and so does
`Extraction Library ValueSpec`).  Cause: a functor application is extracted as an
OCaml functor, so its parameter signature `VALUE_ENGINE` is extracted whole,
including the spec part; `case_of` (ValueSpec.v:867-880) is `Type@{value_u}`-annotated
but a `×`-chain of five Props (`holds`/`holds_clos` are `Prop`, ValueSpec.v:426-429),
which is the Prop instance of `prod` extraction refuses (retyping.ml:155,
`template_sort ~forbid_polyprop`); the spec's `frames_of`/`head_of`/`view_of`
(ValueSpec.v:882-960) are informative inductives over `typing` and would be
extracted as OCaml types next.  This is exactly why lv-V1 benchmarked a *generated
copy* of the block over `VALUE_OPS` (lazy/bench/gen_v4block.py:7-13,
BenchV4Block.v).  The fix below keeps the proved block and extracts it: the block
becomes a functor over the OPERATIONS signature only.

F4. **Fuel.**  The pipeline's fuel is the cyclic `let rec f = S f in f`
(Driver.v:69-70) and `nat` is unary (no numeral directive).  The engine's front end
converts its fuel: `front_bound n := closure_bound * Pos.of_succ_nat n`
(LazyFront.v:565-567, used by LazyEngine.v:30 / `VGInstance.vload`), which
diverges on the cyclic fuel and costs O(n) per `load` on a finite unary one.
The driver's own fuel is depth fuel consumed by matching only (ValueDriverSound.v:539,
624; ILLazyMachine.v:283-535 `match fuel with`), so a finite unary `engine_fuel`
works; the engine's `None` (fuel out, LIMITs) must fall back to the old
comparator, which the `conversion_result` type enforces anyway (a `ConvError`
needs a refutation; there is none for `None`).

F5. **Unary-`nat` hot spots** the int realisation would remove: `ILLazyMachine.gget/gset`
(ILLazyMachine.v:201-202, `Pos.of_succ_nat g` per global lookup) and `front_bound`.
Measured, not assumed (step 6).

## 1. Design

### 1.1 The engine as the checker's conversion (goal 2)

The kernel's shape: `Typeops` asks one conversion function; here that slot is the
elaborator's record.  Add one field to `annotated_head_exposure`
(TemplateAnnotationSearch.v:192):

```
compare_annotated : forall Γ t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
  ∥ typing Σ Γ A (tSort s) ∥ -> conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)
```
(the type of `isconv_term_view wfΣ hInj hNorm hComparison`).  `check_inferred` calls
`normalize.(compare_annotated)`; `principal_head_exposure` fills it with
`isconv_term_view` — the old checker is this instance, every old theorem keeps its
statement.  No completeness field: `ConvError` carries `P -> False`, so the
completeness proofs (TemplateAnnotationCompleteness.v:291-296 pattern
`[conv|error no] … exfalso; exact (no …)`) go through for every instance.
Keep the record's name (70 Context mentions); its doc comment says it is the
elaborator's reduction-and-conversion engine (the kernel's `whd`+`conv`).

The engine instance (new file `lazy/theories/ValueElaboration.v`, a functor-free
pair of definitions, one per engine), at a fixed `Σ` with the resources' squashed
hypotheses:
```
compare_annotated Γ t u A s ht hu hAs :=
  match trans_global_decls Σ.1.(declarations) (computed ONCE per record, see 1.3) with
  | None => isconv_term_view …                             (* unreachable on checked Σ *)
  | Some decls =>
    match BL.value_compare decls (template_constraint_universes Σ) kernel_oracle engine_fuel
            (trans_local Γ) (trans A) s (trans t) (trans u) as r return _ = r -> _ with
    | Some true => fun e => ConvSuccess (… template_direct_verdict_lazy … e : the Prop goal
                   destructs ∥wf Σ∥, ∥Property1 Σ∥, ∥DeepNormalizationIn Σ∥, ∥DCI∥, the typings …)
    | _ => fun _ => isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs      (* None: LIMIT/fuel; Some false: see below *)
    end eq_refl
  end
```
`Some false` also falls back: a rejection is terminal and rare, the old comparator
produces the `conversion_error` record the old code produces, and V5's
`template_direct_certified_agreement_value` (ValueDriverComplete.v:78-82) is what
guarantees the engine never contradicts the old (stated as a lemma, 2.4).  The
engine decides acceptances only (V4's soundness); nothing else is used in the
checker's proof.  `compatible` is discharged by the axiom
`PCUICGuardCondition.guard_checking_correct` (already in the 40, F2).
`kernel_oracle k1 k2 := match k1, k2 with inr _, inl _ => true | _, _ => false end`
(`Conv_oracle.dep_order` at `l2r = false`, as lazy/bench/BenchV4Block.v:390; the
theorems hold for every oracle).  `engine_fuel : nat := N.to_nat 65536` (unary; a
Rocq definition, no directive; the theorem holds at every fuel; F4; revisit in
step 6).

The resources carry the choice: `elaboration_resources` (TemplateEnvCheck.v:232)
and `environment_resources` (TemplateUnboundedChecker.v:23) get a field
`res_exposure / env_exposure : forall Σ : global_env_ext, ∥ wf Σ ∥ -> annotated_head_exposure Σ`;
`resources_at_fuel`/`resources_without_fuel` copy it; a smart constructor
`principal_resources inj norm cmp guard fuel` fills it with
`principal_head_exposure`, and `quoted_resources`/`quoted_prop_resources`
(TemplateQuoteCheck.v:44-49, 63-68) and the two test records
(TemplateEtaSPropTests.v:250, TemplateSortReaderTests.v:22) use it.
`lazy_resources res` / `eager_resources res` (ValueElaboration.v) replace only that
field, reading `res_inj/res_norm/res_comparison_injectivity/res_guard` of `res`.
`check_constant` (TemplateEnvCheck.v:189) takes `normalize` as a Section variable
instead of the `Local Definition` at :48, and `template_constant_checker` (:244)
binds it ONCE: `let normalize := res_exposure res Σ wfΣ in …` (so
`trans_global_decls` runs once per declaration, not once per use);
TemplateIndCheck.v:428 `normalize'` likewise (once per block).  No other site
changes: the 10 other `principal_head_exposure` users (completeness and test files)
stay the old instance.

Pipeline: Driver.v adds `executable_{sprop,prop}_resources_{lazy,eager}`
(`resources_without_fuel (lazy_resources quoted_resources)` etc.),
`run_checker_{sprop,prop}_{lazy,eager}`, `bisect_*_{lazy,eager}`, the Thunk
directive (1.4); main.ml gets `--engine=old|lazy|eager`.  **Default `old`** in this
WP (recommendation: flip to `lazy` in a one-line follow-up once step 6's numbers
and V6a are in; the completeness theorems are about the old instance, and the
transfer lemma of 2.4 is what justifies the flip; USER DECIDES, see §6).

Statement check: `unified_main_bounded_sound` (TemplateExportPipeline.v:175-181) is
generic in `res`; it is not touched.  Its `Print Assumptions` stays 36; those of
`run_checker_sprop_lazy` must equal those of `run_checker_sprop` (40, F2).

### 1.2 Making the proved block extractable (goal 1, prerequisite of goal 2)

ValueSpec.v: split `VALUE_ENGINE` (:323) as
```
Module Type VALUE_OPS.   (* :329-421 verbatim (prog, value, load … fast, decode) then :431-517 (decodes … fresh_args) *)
End VALUE_OPS.
Module Type VALUE_ENGINE. Include VALUE_OPS. (* :425-429 (ctx_ok, holds, holds_clos: Prop-valued, moved after the decode definitions they do not use) then :519-1030 (Section Spec, the clauses) *) End VALUE_ENGINE.
```
No clause changes (spec stays v6.13; the executor records it as v6.13-split in the
file header).  `LazyValueM_check : VALUE_ENGINE` (ValueLazy.v:740) and
`EagerValueM_check` are unaffected.  (lv-V1's `ValueEngineView.VALUE_OPS` is the
prototype's; leave it.)

ValueDriverSound.v: Part 2 (:258-954, `Abbreviation vview` to `End Driver`) and
`value_compare` (:1030-1037) move verbatim into a new
`lazy/theories/ValueDriverBlock.v` as `Module ValueDriverBlock (L : VALUE_OPS)`
(the block uses only `L.value/prog/apply/inject/view/fresh/whnf/unfold1/head/plug/fast/decode/decodes/decode_frame(s)`:
all in VALUE_OPS).  `ValueDriverSound (L : VALUE_ENGINE)` does
`Include ValueDriverBlock L.` at the old place of Part 2 (the `vnorm_*` lemmas
:956-1028 and Part 3 follow it unchanged), so every `D.vcompare`, `D.value_compare`,
`D.value_goals` reference in ValueDriverSound{A..F}, Verdict, Complete* resolves as
before.  If `Include` of a functor application is refused by this Rocq, fall back
to `Module B := ValueDriverBlock L. Include B.`

Extraction-facing instances (ValueDriverLazy.v, ValueDriverEager.v, after `VDL`/`VDE`):
```
Module BL := ValueDriverBlock LazyValueM.      (* LazyValueM <: VALUE_OPS by subtyping *)
Lemma value_compare_block_lazy : BL.value_compare = VDL.D.value_compare.  Proof. reflexivity. Qed.
Theorem template_direct_verdict_block_lazy … (computed : BL.value_compare … = Some answer) : template_verdict …
  := template_direct_verdict_lazy … (eq_ind … value_compare_block_lazy … computed).
```
(same for `BE`/`VDE`).  Reflexivity compares two textually identical functor
bodies; if it is slow, `Qed` it once (it is a lemma, not a definition).  Everything
extracted names `BL`/`BE`, `LazyValueM`, `EagerValueM` only: no `VALUE_ENGINE`
signature is ever extracted.  The same is what makes V6a's re-extraction cheap (§7).

### 1.3 Costs to measure, not to design around (yet)

- `trans_global_decls Σ` per declaration (1.1): O(|Σ|) per declaration, O(n²)
  total.  Measured on `synthetic_2000` and the Lean fixtures (step 6).  If it
  shows: thread the Template translation through `check_declarations`
  (TemplateEnvWalk.v:285-310) as an accumulator with invariant
  `trans_global_decls Σ.decls = Some declsT` (optional step 7a).
- `engine_fuel` 65536 and `front_bound`'s `Pos.of_succ_nat` (F4): the per-`load`
  cost and the fallback rate.  If it shows: make `closure` consume the `nat` fuel
  by matching (`closure_bound` steps per unit, LazyFront.v:569; proofs
  LazyFrontOk.v:369, LazyFrontTotal.v:426-441, 662-673 adapt) — optional step 7b.
- unary numerals (F5): the `EXTRACT_INT=1` build variant of step 6 quantifies it.

### 1.4 Trusted base delta (pipeline/Driver.v header, Driver.v:1-60)

Default build, exactly one addition:
- **`Thunk` as OCaml `Lazy.t`** (lazy/il2/Thunk.v:31-40; the directives of
  il2/extract/Extract.v:235-260 = lazy/bench/BenchExtract.v:108-143, copied verbatim,
  ghost kept — there is no `Extraction Implicit`): the carrier `Thunk.Thunk.thunk_`
  realised as `Lazy.t`, `delay` as `lazy (f ())`, `force` as `Lazy.force`, `pure`
  as `Lazy.from_val`.  Argument (il2 TRUSTED.md (iv), Thunk.v header): the Rocq
  model is call by name, `force (delay f) = f tt`; OCaml's `Lazy` computes the same
  function with memoisation; `#[private(matching)]` seals the carrier so no term
  outside Thunk.v matches on it; the extracted types agree, no `Obj.magic`;
  `Lazy.Undefined` is unreachable (no cyclic value is built: the global slots are
  filled by dependency prefix).  Without it the lazy engine is extracted strict
  (correct, not lazy).
- Not added: numerals as `int` (il2 TRUSTED (ii)); `engine_fuel` is a Rocq
  definition; `kernel_oracle` is a Rocq definition; the `assumed_*` axioms and
  `infinite_fuel` are unchanged (the engine never sees `infinite_fuel`).
- Measured only, behind `make EXTRACT_INT=1` (step 6): il2's numeral directives
  (BenchExtract.v:36-106) + `infinite_fuel` realised as `max_int` (the cyclic
  value is ill-typed at `int`; the theorem then applies at the literal fuel
  `max_int`, with the il2 range argument + an audit that no checker code adds to
  the fuel).  Reported in the packet with its own trusted list; **adopted only if
  the user says so**.

### 1.5 Deviations from the kernel / il2 / E2, with reasons

- Fallback to the old comparator on `None`/`Some false` (the kernel has none):
  the verified driver's LIMITs (FINAL.md §6) are an incompleteness the kernel does
  not have; the `conversion_result` type requires a refutation for a rejection;
  keeps the accepted set and the completeness theorems' content intact.
- Engine fuel finite and separate from `infinite_fuel` (F4).
- The block over `VALUE_OPS` instead of the whole `VALUE_ENGINE` (F3): the proved
  functor is kept and `Include`d; only the extraction instance is a second
  application, tied by a reflexivity lemma.
- No `lazy/extract/` + `TRUSTED.md` (E2's plan, LAZY_PORT_PLAN.md:617): there is one
  extraction site now (pipeline/), whose Driver.v header IS the trusted list; the
  bench keeps its own throwaway extraction (BenchExtract.v) with il2's directives.
- Head exposure (`expose_annotated_head`, the kernel's `whd_all` for sorts and
  products) stays the old reducer: the value engine offers no term-level head
  exposure; out of scope.

## 2. Executor steps (each with acceptance)

Build setup (once): `cd ../Rocq4All-v7 && opam switch plazy-dev && ./configure.sh local && (export OCAMLPATH=$PWD/template-rocq:$OCAMLPATH; make -j8 safechecker)`
(~27 min, 6.7 GB; FINAL.md §4), then `make -j8 lazy` (~3 min).  Own build is
required (safechecker files change in step 3); do steps 1-2's EDITS while it runs,
compile them after.  The pipeline's OCaml deps: `ocamlfind`, `rocq-runtime.kernel`
(pipeline/Makefile:1-4).  Never touch ../Rocq4All, ../Rocq4All-final-rb2,
../Rocq4All-v6a.

**Step 1 — VALUE_OPS split and ValueDriverBlock (lazy/ only).**
Edits: ValueSpec.v (1.2), new ValueDriverBlock.v, ValueDriverSound.v (`Include`),
lazy/_RocqProject.in (`ValueDriverBlock` before `ValueDriverSound`),
ValueDriverLazy.v / ValueDriverEager.v (`BL`/`BE`, the two lemmas, the two
`_block_` theorems).
Accept: `make -C lazy` exit 0; `grep -n "Admitted\|admit\." lazy/theories/*.v` empty;
`git diff --stat lazy/theories/ValueSpec.v` shows only the two `Module Type` lines and
the `Include` (clauses byte-identical: diff the clause region with `git diff -U0`);
`Print Assumptions template_direct_verdict_block_lazy` and `_block_eager`: the 36 of
FINAL.md §3 (sorted list diff empty against `template_direct_verdict_lazy`).

**Step 2 — extraction probe of the block (lazy/ only).**
A scratch file (not committed) `Separate Extraction BL.value_compare BE.value_compare
LazyValueM.load EagerValueM.load` with Driver.v's five `ExtrOcaml*` libraries and the
Thunk directive.
Accept: exit 0; `grep -l "Obj.magic" extracted/ValueDriverBlock.ml extracted/ValueLazy.ml extracted/VG*.ml extracted/ILLazyMachine.ml extracted/Thunk.ml` empty
(a hit means the Thunk directive did not seal the carrier — stop and report);
`ocamlfind ocamlopt -package rocq-runtime.kernel -c` of the extracted files in
dependency order succeeds (`ulimit -s unlimited`).

**Step 3 — the elaborator's conversion slot (safechecker/).**
Edits: TemplateAnnotationSearch.v:192-198 (field), :366 (`principal_head_exposure`
fills it), :886 (`check_inferred` uses it), the soundness lemma of `check_inferred`
w.r.t. `annotate_check` (TemplateBidirectional.v:248-254: use `isconv_term_view_iff`
in both directions through `conversion_result_iff`); proof sites
TemplateGlobalApplicationCompleteness.v:82, :796; TemplateCaseIntegration.v:861;
TemplateRecursiveIntegration.v:245; TemplateAnnotationCompleteness.v:291;
TemplateElaborationCompleteness.v:1236, :1321 (where `normalize` is the principal
instance these reduce by `cbn`; where it is a Section variable, destruct the field's
`conversion_result`).  TemplateEnvCheck.v: field `res_exposure`, `check_constant`'s
`normalize` as Context variable, `template_constant_checker` with the `let`,
`principal_resources`.  TemplateUnboundedChecker.v: `env_exposure`, the two
converters.  TemplateIndCheck.v:428.  TemplateQuoteCheck.v:44-49, 63-68 and the two
test records.
Accept: `make -j8 safechecker` exit 0 (expect ~20 min: TemplateAnnotationSearch.v is
early in the chain); `grep -rn "isconv_term_view" safechecker/theories/TemplateAnnotationSearch.v`
shows only `principal_head_exposure`'s field; `Print Assumptions` of
`unified_main_bounded_sound` = 36 and of `unified_main_bounded (resources_without_fuel quoted_resources)` = 40,
both sets identical to F2's (keep F2's lists in the packet; the probe files are
in /tmp/claude-1000/-home-yannick-research-computation-proof-lazy-vm-compute/39bbca10-ee52-44b3-b3f5-73abb8afc0bb/scratchpad/probe/ProbeAssum.v, reproduce from the plan's text);
`make -j8 lazy` exit 0 (nothing in lazy/ uses the record).
Statement check: `git diff safechecker/theories/TemplateExportPipeline.v` empty.

**Step 4 — the engine instances (lazy/theories/ValueElaboration.v).**
`engine_fuel`, `kernel_oracle`, `value_exposure_lazy`/`_eager` (1.1; one Section at
`{cf} {Σ} (wfΣ : ∥wf Σ∥) (hInj …) (hNorm …) (hComparison …) (guards …)`; the
`Some true` branch's proof: `destruct wfΣ, hInj, hNorm, hComparison, ht, hu, hAs`,
then `(proj1 (template_direct_verdict_block_lazy … guard_checking_correct … e)) eq_refl`),
`lazy_resources`, `eager_resources`, and the transfer lemma
```
Lemma value_exposure_answer_lazy … : conversion_answer (compare_annotated (value_exposure_lazy …) ht hu hAs)
                                  = conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs).
```
(from `template_direct_certified_agreement_value`, ValueDriverComplete.v:78, through
`value_compare_block_lazy`; the fallback branches are reflexive).
Accept: `make -C lazy` exit 0; `Print Assumptions lazy_resources` (applied to
`quoted_resources`): the 40 of F2, no more (the executor pastes the sorted diff);
`Print Assumptions value_exposure_answer_lazy`: ⊆ the 36.

**Step 5 — pipeline.**
pipeline/Makefile:22-29 RFLAGS `+= -R ../lazy/theories MetaRocq.Lazy -R ../lazy/il2 IL2`;
`DEPS_VO += ../lazy/theories/*.vo`; top Makefile:139 `pipeline: safechecker lazy`.
Driver.v: `From MetaRocq.Lazy Require ValueElaboration.`, the Thunk directive (1.4),
the four resources, four `run_checker_*`, four `bisect_*`; header: the trusted list
gets the Thunk paragraph and the sentence "`--engine=lazy|eager` run
`unified_main_bounded` at `lazy_resources`/`eager_resources`, whose only difference
from `executable_*_resources` is the elaborator's conversion field; the
specification is the same theorem at the same assumptions".  Inputs.v:166-172:
add the new entry points to `Separate Extraction`.  main.ml:33-46 usage,
:47-75 options (`--engine=` once, default `old`), :107 and :112 dispatch (`run` and
`bisect` by (prop, engine)).  run_tests.sh:44-54 (`run`) and :73 (`reprint`): every `checker.exe` call gets
`$ENGINE_FLAG`, set from `R4A_ENGINE` (empty = old); `make test` unchanged.
Accept: `make -C pipeline` exit 0 (check `ls pipeline/extracted | sort | uniq -d`
empty: no module-name clash between lazy/ and the rest; blacklist if needed);
`make -C pipeline test` passes with `R4A_ENGINE=` , `=lazy`, `=eager`
(the verdict column of the three runs identical: save `tests/out` per run and
diff the printed table); `Print Assumptions run_checker_sprop_lazy` = `run_checker_sprop`'s
(sorted diff empty), same for `prop`/`eager`;
`grep -c "Lazy.force\|lazy (" pipeline/extracted/Thunk.ml` ≥ 1 and
`grep -l "Obj.magic" pipeline/extracted/{Thunk,ILLazyMachine,ValueDriverBlock,VG*}.ml` empty.

**Step 6 — measurements.**
(a) Pipeline: for each engine, `/usr/bin/time -f %e,%M` on `tests/synthetic_500.ndjson`,
`synthetic_2000`, `stdlib_nat`, `le_trans`, `logic`, and
`fixtures/lean/DirectImport.ndjson`, `QuotImport.ndjson` (medians of 3, same
flags as the manifest).  Columns: old / lazy / eager, wall s, peak MB.
(b) `EXTRACT_INT=1` variant (Makefile switch adding a `DriverInt.v` directive
block; separate `checker-int.exe`; NOT the default): the same table.
(c) Bench (goal 1): lazy/bench — BenchAll.v adds sides over `BL`/`BE`
(`run_vb mode p fuel := (BL|BE).value_compare (pb_env p) universes kernel_oracle fuel …`,
split timing via `LazyValueM.load`/`EagerValueM.load` + `(BL|BE).vcompare` as
BenchAll.v:49-60 does for V4's copy), BenchExtract.v requires
`ValueLazy ValueEager ValueDriverBlock` and extracts `run_vb`/`vb_load_p`/`vb_run_p`;
harness.ml:148-163 sides `vlazy`, `veager`, `vlazy0`, `veager0`; run.sh SIDES
`"old vlazy veager evalue evalue-eager"`; `./run.sh results/v7-verified.tsv 7 300`;
`summarize_value.py` → a new section "verified build (V7)" in RESULTS-value.md,
same rows and columns as the main table, plus the verdict column (expect `none`
exactly where the V1 table has it).  Note the bench's `old` is `template_compare`,
the pipeline's is `isconv_term_view`: different baselines, say so.
Accept: the three tables in `lazy/gates/WP-V7.md`; verdict agreement on every row;
any row where the verified side is >1.5x slower than V1's `evalue` gets a profile
line (`perf record` or OCaml `-p`), since it is the same block text.

**Step 7 (conditional, from step 6's numbers) — 7a** thread the Template translation
through the walk (1.3); **7b** `closure` on `nat` fuel (1.3).  Each: measured
before/after on (a)'s table, proofs updated, or dropped with the number that says so.

**Step 8 — packet** `lazy/gates/WP-V7.md`: commits, the three tables, the assumption
diffs (verbatim sorted lists), the trusted delta (1.4) as it ended up, LIMIT/fallback
notes, open items.  Commit everything on `lv-V7`; no push.

## 3. Reviewer checklist (Fable)

- `unified_main_bounded_sound`: statement byte-identical (git diff empty on
  TemplateExportPipeline.v); assumptions 36.
- `run_checker_sprop_lazy` vs `run_checker_sprop`: assumptions identical (40).
- Driver.v header: Thunk is the only new directive; `grep -n "Extract" pipeline/*.v`
  shows the five `ExtrOcaml*` requires + the four Thunk lines (+ `infinite_fuel`).
- ValueSpec.v: clauses unchanged (`git diff -U0`, only `Module Type VALUE_OPS`/`Include`).
- `lazy/il2` unchanged (`git diff lv-final-rebased2 -- lazy/il2` empty) unless 7b.
- No `Admitted`; no new `Axiom`/`Parameter` outside EngineSpec.v/ValueSpec.v/Driver.v's `infinite_fuel`.
- `make test` verdicts identical across engines; the fallback is exercised (the
  rows with `none` in the bench) and the checker still accepts there.
- `grep Obj.magic` on the engine's extracted modules empty.

## 4. Risks

- R1 `Include ValueDriverBlock L` inside a functor: if refused, `Module B := …; Include B`;
  if that too, the proof modules get `B.` qualifiers (sed; ~1h).
- R2 `value_compare_block_lazy` by reflexivity slow: `Qed` once; worst case restate the
  block theorems through `VDL.D` by `change` at use.
- R3 The `prod`/Prop error reappears for something in `VALUE_OPS` or the block
  (step 2 catches it; grep `^Definition.*: Type` in the moved text first — none
  found in Part 2 by the planner).
- R4 Elaborator rebuild time (~20-25 min per iteration on TemplateAnnotationSearch.v):
  batch the step-3 edits, compile once.
- R5 The engine on real exports mostly answers `None` (LIMITs: `FFix`, lets, `HCase`
  types, FINAL.md §6) and the fallback makes `lazy` = old + overhead.  Then goal 2 is
  met (same theorem, flag off by default) and the numbers say what V6/V-LIMIT work
  is worth; report the fallback share by the bench's verdict column and by
  `--engine=lazy` timings vs old on each test.
- R6 Unary `nat` in the pipeline makes the engine slower than il2 predicts (F5);
  the int variant quantifies it; adopting it is a trust decision (§6).
- R7 Extracted-module name clashes in pipeline/_build (step 5 check).

## 5. Estimate

Step 1-2: 1 day (incl. builds).  Step 3: 1-1.5 days (mechanical but wide; one
rebuild cycle).  Step 4-5: 1 day.  Step 6: 0.5-1 day of wall time (bench rows
`fold200`/`rev1000` are long; BenchExtract needs `ulimit -v`, lazy/bench/Makefile:19-22).
Step 7: 0.5-1 day each, conditional.  Total 3.5-5 executor days + review.

## 6. Decisions for the user

D1. Engine default: plan keeps `old` as default, `--engine=lazy|eager` opt-in; flip
later by one line in main.ml.  (Alternative: flip now if step 6 shows a win and
tests pass; the soundness theorem is the same either way.)
D2. Numerals as `int` in the pipeline (il2 TRUSTED (ii)): measured in step 6(b),
not adopted by the plan.  Adopt only on the numbers.
D3. `trans_global_decls` per declaration (1.3) accepted for the first measurement;
7a only if it shows.
D4. The fallback-on-`Some false` choice (1.1): V5 is used as a lemma, not in the
checker's code path.  If the user prefers the engine's own rejection in the code
path, the `conversion_error` record must be filled with dummy normal forms
(PCUICNormalForms.v:11) — a wart the plan avoids.

## 7. Ordering with WP-V6a (δ write-back, store/cell threading, ../Rocq4All-v6a)

V7 first; V6a rebases onto `lv-V7` after step 1 at the latest (the only shared
files are ValueSpec.v's `VALUE_OPS` split and ValueDriverBlock.v's move; V6a's
store-passing `unfold1` changes `VALUE_OPS`' field types and the block's calls, and
the extraction instance (`BL := ValueDriverBlock LazyValueM`, the Thunk directive, the
pipeline's `ValueElaboration.v`) re-extracts without edits as long as `value_compare`'s
type is unchanged; if V6a changes that type, `value_exposure_*` adapts in one place).
V6a's acceptance benchmarks then run on step 6's harness sides (`vlazy`/`veager`)
and `--engine=lazy` timings.  Do not start V6a's extraction separately.
