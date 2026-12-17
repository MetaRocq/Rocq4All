# WP-V7 plan: extraction of the verified value driver; the value engine as the checker's conversion

Branch `lv-V7` (worktree `../Rocq4All-v7`, from `lv-final-rebased2` @ da5059c16,
unified-import b3da157c7).  Switch `plazy-dev`.  Planner: Fable, 2026-10-22.
Executor: Opus; reviewer: Fable.  Nothing is pushed.
Revised 2026-10-22 (user): no fixed engine fuel, no fuel search on the extracted
path; the engine runs on the checker's cyclic `infinite_fuel` (§0 F4, step 1b);
D4 (rejection final) designed and costed (§1.1, §6).  Revised again (user, same day):
D4 and D1 confirmed; D2 = binary numerals in Rocq, no `int` (step 7); D3 = the
Template translation threaded through the walk, mandatory (step 3b).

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

F4. **Fuel: one fuel, consumed by matching only (user decision).**  The pipeline's
fuel is the cyclic `let rec f = S f in f` (Driver.v:69-70) at unary `nat`, and the
checker's header argument is that it only matches on it.  The engine gets THE SAME
fuel, the elaborator's `res_fuel` (TemplateEnvCheck.v:240; `infinite_fuel` through
`resources_at_fuel`, TemplateUnboundedChecker.v:34): one pass, no search, no fixed
bound, no arithmetic on fuel.  Inventory of every fuel use on the extracted path
(`value_compare` → `load`/`vcompare` → ops → tree evaluator), from the grep
`fuel|S n|n +|of_succ_nat n|leb n` over lazy/theories/{ValueDriverSound,VG*,Value*,LazyFront,LazyEngine}.v
and lazy/il2/ILLazyMachine.v:
- driver block (ValueDriverSound.v:285,309,371,404,413,435,456,493,516; `value_compare` :1030):
  `match fuel with 0 => None | S n => …`, `n` passed on — OK;
  `TemplateSyntacticComparison.template_syntax_equal fuel` (TemplateConversion.v:254-256): match — OK;
- `load` = `VGInstance.vload delta n` (:92-97): `LazyEngine.reduce_front n` (**the one
  offender**, below), `mkvprog … n` stores it as `vp_fuel`, `vthunk (vF P) n P0 c` (:88-90):
  `ILLazyMachine.whnf … n (vlink F n P)` — OK; `vlink F n P` = `tlink … n` (ILLazyMachine.v:558-565):
  `fold_left` over `seq 0 ng` (a count), each slot a thunk at fuel `n` — OK;
- `whnf n` = `VGWhnf.vwhnfc n` (:184): `vwhnf' n` = `ValueOrigin.vwhnf` (:348, forces, no fuel use),
  then `vloop (S n)` (:172-184): matches, `S n` only allocates one cell on the cyclic value — OK;
- `apply n` = `VGOps.vapply n` (:186-189): `ILLazyMachine.apply … n` — OK;
- `unfold1 n` = `VGUnfold1.vunfold1 n` (:53-63): `ValueUnfold.unf … n` (:61, `{struct v}`,
  passes `n` to `whnf`/`apply`/`eval`), `vwhnfc n` — OK;
- `plug`, `inject`, `view`, `head`, `fast`, `decode`: no fuel argument; thunks they build use
  the stored `vp_fuel P` (VGWhnf.v:157 `vthunkc`, VGView.v:147) — OK;
- tree evaluator ILLazyMachine.v:283-550 (`eval`, `evargs`, `evfields`, `mkthunk`, `mkthunks`,
  `bind_ctx`, `apply`, `grab`, `bind_nest`, `enter_fix`, `grabrec`): all `{struct fuel}`,
  `match fuel with O => Tbot/botthunk | S n => …` — OK; `whnf` :553 passes it — OK.  The
  heap machine's `il_rt_fuel := S (Pos.to_nat (ih_next h))` (ILMachine.v:434) is NOT on
  this path (the value engine uses ILLazyMachine only; `ILMachine` occurs in VG*/Value*
  files only through `mr_rd` readings).  `gget/gset`'s `Pos.of_succ_nat g`
  (ILLazyMachine.v:201) is on a global INDEX, not on fuel — OK (unary cost, F5);
- the eager engine (ValueInstance.v:57-66, ValueOps.v:162, ValueWhnf.v:148-175): the same
  structure over the same `reduce_front` — one fix serves both;
- the elaborator: `check_inferred` calls the engine at `res_fuel`; `isconv_term_view` has
  no fuel.  No fuel search anywhere on the extracted path: `run_checker_*` =
  `unified_main_bounded` = one `check_template_environment_bounded` at `infinite_fuel`
  (TemplateExportPipeline.v:88-91); `search_fuel` (FuelSearch.v:19, used by
  `check_template_environment`/`unified_main`) is not extracted (Inputs.v:166-172 names
  the bounded entry points only); `bisect` iterates over declaration PREFIXES at
  `infinite_fuel` (Driver.v:100-125, diagnostics).

The one offender: `LazyEngine.reduce_front n := lazy_front (front_bound n)` with
`front_bound n := closure_bound * Pos.of_succ_nat n` (LazyFront.v:565-567, closure_bound = 2^30):
`Pos.of_succ_nat` walks the fuel (diverges on the cyclic value, O(n) on a finite one).
Fix (step 1b): the closure search consumes the `nat` fuel by matching, one
`closure_bound`-chunk of `iter_until` per unit — the same budget `2^30 * (n+1)`.

F5. **Unary-`nat` hot spots on the engine's extracted path** (il2 mapped these to
`int`, TRUSTED (ii); here they become binary numbers in Rocq, step 7):
- global atom indices: `IL.Iatom : nat -> il` (IL.v:39), `TAid : nat -> tatom`
  (ILLazyMachine.v:94), `gget/gset G g := pt_get/pt_set G (Pos.of_succ_nat g)`
  (ILLazyMachine.v:200-202: O(g) per global lookup, the hottest), the tables'
  entry numbers `tb_atom/tb_ctor/tb_ind/tb_inst/tb_proj : … -> nat` and
  `tb_*_of : nat -> …` (LazyFront.v:279-290), `arr`/`get_or`/`arr_get` (:343),
  `lp_ng` (:582), `iscoped ng`, `lazy_checks`'s `forallb (Nat.ltb g' g)` over every
  atom of every δ body per `load` (:599-606: O(atoms·ng) unary), `vfresh`'s
  `lp_ng + (d - #|ctx|)` per fresh binder (VGInstance.v:114), `Nat.leb ng g`
  (VGSteps.v:266), `tb_at`'s `ng + (k - 1 - j)` (ValueDepth.v:238-241);
- NOT changed (inherent list walks, same in `old`): de Bruijn `Irel i`/`inth i env`,
  `tRel k`, `k - d`, depths `d - #|vp_ctx P|`, `treplace n`, `firstn`, fix indices.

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
  match declsT (the walk's accumulator, step 3b: the Template translation of Σ, extended
                by one declaration per step; `option`, `None` only if a translation failed) with
  | None => verdict_of (isconv_term_view …)                 (* never on the real checker *)
  | Some decls =>
    match BL.value_compare decls (template_constraint_universes Σ) kernel_oracle fuel
            (trans_local Γ) (trans A) s (trans t) (trans u) as r return _ = r -> _ with
    | Some true => fun e => ConvSuccess (… template_direct_verdict_lazy … e : the Prop goal
                   destructs ∥wf Σ∥, ∥Property1 Σ∥, ∥DeepNormalizationIn Σ∥, ∥DCI∥, the typings …)
    | Some false => fun e => ConvRejected (refutation from V5, see D4 below)
    | None => fun _ => isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs   (* a LIMIT only: at infinite fuel the engine never runs out *)
    end eq_refl
  end
```
`fuel` is the elaborator's (`res_fuel`, §0 F4): in the executable the cyclic
`infinite_fuel`, so a `None` is a LIMIT (FINAL.md §6), never fuel exhaustion, and the
only fallback left is the LIMIT one.  **Rejection is final (D4, the user's decision of
2026-10-20: a "not convertible" from the engine is final).**  Design: the call site's
result type is weakened to a payload-free verdict,
```
Inductive conversion_verdict (P : Type) := ConvAccepted : P -> _ | ConvRejected : (P -> False) -> _
```
(TemplateAnnotationSearch.v, next to the record; `verdict_of : conversion_result P -> conversion_verdict P`
drops the `conversion_error` record, `verdict_answer` mirrors `conversion_answer`,
`verdict_answer (verdict_of r) = conversion_answer r` by case).  `compare_annotated`
returns `conversion_verdict (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)`; the principal
instance is `verdict_of ∘ isconv_term_view`; `check_inferred` matches
`[conv|no]` exactly as it matches `[conv|error no]` today (TemplateAnnotationSearch.v:886-889,
the error is dropped there already: `[|exact None]`); the 8 proof sites (step 3) see
`verdict_of (isconv_term_view …)` and reduce by `cbn`/`destruct`.  Nothing else in the
elaborator consumes `conversion_error` (only TemplateConversionOrigins.v:448 builds one,
in another function); `conversion_result` itself (PCUICSafeConversion.v:117) is untouched,
so no PCUICSafeConversion* rebuild.  The engine's `Some false` branch:
`ConvRejected (fun c => VDCL.template_direct_rejection_sound_value … (eq_ind … value_compare_block_lazy … e) c)`
(V5, ValueDriverComplete.v, `… = Some false -> ∥cumul∥ -> False`; a Prop goal, the
squashes destruct).  Cost of D4 over the fallback variant: the verdict type + `verdict_of`
(20 lines), the principal instance, the same 8 proof sites touched anyway, the V5 branch
(10 lines): **≈ 0.5 day inside steps 3-4**, no extra rebuild cycle (same files).
Alternative kept in reserve (not recommended): keep `conversion_result` at the call site
and fall back to `isconv_term_view` on `Some false` (0 extra cost, but the engine's
rejection is then not final and the old comparator runs on every rejection).  A third
option, filling `conversion_error` with dummy normal forms (PCUICNormalForms.v:11), is
rejected (a wart in extracted data).  With D4, V5's
`template_direct_certified_agreement_value` is still what the transfer lemma of step 4
uses (`verdict_answer (engine …) = conversion_answer (isconv_term_view …)`).
Acceptance by V4 (`template_direct_verdict_block_lazy`), rejection by V5.
`kernel_oracle k1 k2 := match k1, k2 with inr _, inl _ => true | _, _ => false end`
(`Conv_oracle.dep_order` at `l2r = false`, as lazy/bench/BenchV4Block.v:390; the
theorems hold for every oracle).  No engine fuel constant: the record's `nat` argument
IS the fuel (below).

The resources carry the choice: `elaboration_resources` (TemplateEnvCheck.v:232)
and `environment_resources` (TemplateUnboundedChecker.v:23) get a field
`res_exposure / env_exposure : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
  forall declsT : option Ast.Env.global_declarations,
  ∥ forall ds, declsT = Some ds -> trans_global_decls Σ.1.(declarations) = Some ds ∥ ->
  nat -> annotated_head_exposure Σ`
(the `nat` is the fuel the engine runs at; `declsT` the walk's translation, step 3b; the
principal instance ignores both);
`resources_at_fuel`/`resources_without_fuel` copy it; a smart constructor
`principal_resources inj norm cmp guard fuel` fills it with
`principal_head_exposure`, and `quoted_resources`/`quoted_prop_resources`
(TemplateQuoteCheck.v:44-49, 63-68) and the two test records
(TemplateEtaSPropTests.v:250, TemplateSortReaderTests.v:22) use it.
`lazy_resources res` / `eager_resources res` (ValueElaboration.v) replace only that
field, reading `res_inj/res_norm/res_comparison_injectivity/res_guard` of `res`.
`check_constant` (TemplateEnvCheck.v:189) takes `normalize` as a Section variable
instead of the `Local Definition` at :48, and `template_constant_checker` (:244)
binds it ONCE: `let normalize := res_exposure res Σ wfΣ declsT htrans (res_fuel res) in …`;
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

### 1.3 Costs designed out (user: D2, D3)

- `trans_global_decls Σ` is never recomputed: the walk threads the translation
  (step 3b), extended by `trans_global_decl kn d` (PCUICToTemplate.v:174-178) per
  accepted declaration — O(|d|) per declaration, O(n) total.
- Unary numerals on the engine's hot path (F5) become `positive`/`N` in Rocq
  (step 7): O(log) table keys and comparisons, no directive.  Fuel stays `nat`,
  match-only (F4).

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
- Not added: numerals as `int` (il2 TRUSTED (ii); the user: "not int") — the hot
  indices are binary numbers in Rocq (step 7), extracted as the inductive `positive`/`N`
  (no directive); `kernel_oracle` is a Rocq definition; the `assumed_*` axioms and `infinite_fuel` are unchanged.  The header's
  fuel sentence extends to the engine: "the checker and the value engine only consume
  fuel by matching on it" (§0 F4's inventory is the evidence; step 1b removes the one
  exception).
- Optional, measured variant only (not the default, listed for the user): realise
  `positive`/`N`/`Z` as zarith bignums (Stdlib's `ExtrOcamlZBigInt`): exact, no range
  argument, but it trusts zarith and that directive file's realisations of the
  constructors and of `Pos.*/N.*/Z.*`; the gain over Rocq's binary `positive` is
  machine-word arithmetic and O(1) comparison of small keys.  Build as
  `checker-zarith.exe` in step 7 if the step-7 numbers leave a gap to the bench's
  `int` build; adopt only on the user's word.

### 1.5 Deviations from the kernel / il2 / E2, with reasons

- Fallback to the old comparator on `None` only (the kernel has none): the
  verified driver's LIMITs (FINAL.md §6) are an incompleteness the kernel does not
  have; rejections are final (D4).  Keeps the accepted set and the completeness
  theorems' content intact.
- The front end's search budget is driven by the fuel by matching (step 1b) instead
  of `2^30 * Pos.of_succ_nat n`: same budget, no arithmetic on fuel (F4).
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

**Step 1b — the front end consumes its fuel by matching (lazy/ only; F4).**
LazyFront.v:565-572: delete `front_bound`; add
```
Fixpoint closure_iter (n : nat) (f : cstate -> cstate) (s : cstate) : cstate :=
  let s' := iter_until cs_done f closure_bound s in
  if cs_done s' then s' else match n with 0 => s' | S n' => closure_iter n' f s' end.
Definition closure (n : nat) Σ Γ lvl t := … if cs_done s0 then s0 else closure_iter n (closure_step Σ Γ lvl) s0.
```
(`iter_until` :549 and `closure_bound` :565 unchanged; budget `2^30 * (n+1)` as before);
`mk_lazy_prog`/`lazy_front` (:611, :632) take `n : nat`; `LazyEngine.reduce_front n := lazy_front n`
(:29-30; comment :10, :28 and LazyEngineProofs.v:28 updated; EngineDriverM.v:15 `Local Opaque`
loses `front_bound`).  Lemmas to re-prove, all local to the front files:
LazyFrontFacts.v:452 `Inv_closure` and LazyFrontTotal.v:669-676 `Inv2_closure` (via a
`closure_iter_iter : exists k, closure_iter n f s = Nat.iter k f s`, from `iter_until_iter` :280);
LazyFrontTotal.v:657-666 `closure_done` (`closure_cost <= Pos.to_nat closure_bound * S n -> cs_done (closure n …) = true`,
from `iter_until_done` :438 and `iter_stable`/`step_done` as today, by induction on `n`);
LazyFrontOk.v:397-398 `closure_mono` (`n <= n'`, same statement otherwise; the done
state is a fixpoint of `closure_step`, so every later chunk returns it), :417 `lazy_front_mono`
(`n <= n'`), :354 `lazy_front_total` (`front_small` stated with `Pos.to_nat closure_bound * S n`),
:427-453 `front_bound_*` deleted and `reduce_front_mono`/`reduce_front_total` restated
on `n` directly (their users LazyEngineImpl.v:111, LazyEngineProofs.v:55,
ValueLoadTotal.v:210, ValueOps.v:339,364, VGOps.v:363,389, VGSteps.v:203 only use
these two statements, which keep their shape).  `vload`'s stored `vp_fuel` and
`VGInstance.v:126,223` (`reduce_front (vp_fuel P) …`) are unchanged.
Accept: `make -C lazy` exit 0; `grep -rn "front_bound\|of_succ_nat n\|of_succ_nat fuel" lazy/theories lazy/il2`
empty; the inventory of §0 F4 re-run (same grep) shows no arithmetic on a fuel
variable; `Print Assumptions template_direct_verdict_block_lazy/_eager` unchanged (36);
the bench (step 6c) shows no change on the `load` column beyond noise (same budget).
Estimate 0.5-1 day.

**Step 2 — extraction probe of the block (lazy/ only).**
A scratch file (not committed) `Separate Extraction BL.value_compare BE.value_compare
LazyValueM.load EagerValueM.load` with Driver.v's five `ExtrOcaml*` libraries and the
Thunk directive.
Accept: exit 0; `grep -l "Obj.magic" extracted/ValueDriverBlock.ml extracted/ValueLazy.ml extracted/VG*.ml extracted/ILLazyMachine.ml extracted/Thunk.ml` empty
(a hit means the Thunk directive did not seal the carrier — stop and report);
`ocamlfind ocamlopt -package rocq-runtime.kernel -c` of the extracted files in
dependency order succeeds (`ulimit -s unlimited`).

**Step 3 — the elaborator's conversion slot (safechecker/).**
Edits: TemplateAnnotationSearch.v:192-198 (field; `conversion_verdict`, `verdict_of`,
`verdict_answer` and its agreement lemma just before it), :366 (`principal_head_exposure`
fills it with `verdict_of ∘ isconv_term_view`), :886 (`check_inferred` uses it), the soundness lemma of `check_inferred`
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

**Step 3b — the Template translation threaded through the walk (D3; safechecker/).**
TemplateEnvWalk.v: `checked_declarations raws` (:205) gains the accumulator:
```
∑ decls : global_declarations, ∑ declsT : option Ast.Env.global_declarations,
  ∥ on_global_decls … decls ∥ * All2 (kn_decl_adaptation …) raws decls *
  ∥ forall ds, declsT = Some ds -> trans_global_decls decls = Some ds ∥
```
`check_declarations` (:254-268): the nil case carries `Some []`; the cons case passes
`declsT`+proof to `check_declaration` and extends it:
`declsT' := match declsT, trans_global_decl kn d with Some ds, Some dT => Some ((kn, dT) :: ds) | _, _ => None end`
(invariant by `trans_global_decls`'s definition, `map_option_out` of a `map`:
PCUICToTemplate.v:179-182; one `cbn`/`rewrite`).  `check_declaration` (:212) and the
checker types `constant_checker`/`inductive_checker` (:174-184) take
`(declsT : option _) (htrans : ∥ … ∥)`; `check_global_env` (:285) drops the
accumulator at the end (`checked_global_env` :81 unchanged, so `export_checked`,
`unified_main_bounded` and its theorem are untouched; `trans_global_env` there runs
once, at the end, as today).  `template_constant_checker` (TemplateEnvCheck.v:244) and
`template_inductive_checker` (TemplateIndCheck.v:905) forward `declsT htrans` into
the record (1.1).  On the real checker `declsT` is always `Some`
(`checked_trans_global_env`, TemplateExportSupport.v:561, is the same induction; a
lemma `check_declarations_translation` restating it on the accumulator is optional,
not needed for soundness).  The walk stays generic in `ind_read`/`adapt`.
Accept: `make -j8 safechecker` exit 0; `grep -n "trans_global_decls" pipeline/extracted/*.ml`
hits only `TemplateExportPipeline.ml` (the final `export_checked`) and the
`ValueElaboration.ml` type-level residue, never `TemplateEnvWalk/EnvCheck/IndCheck.ml`
(there: `trans_global_decl`, singular); `Print Assumptions` as in step 3; timing
(step 6a) of `--engine=lazy` on `synthetic_2000` and `fixtures/lean/DirectImport.ndjson`
shows no super-linear term: `synthetic_500` vs `synthetic_2000` wall time ratio ≤ 5
(the old path's own ratio is the yardstick; report both).  Estimate 1 day.

**Step 4 — the engine instances (lazy/theories/ValueElaboration.v).**
`kernel_oracle`, `conversion_verdict`/`verdict_of` (in TemplateAnnotationSearch.v, step 3),
`value_exposure_lazy`/`_eager` (1.1; one Section at
`{cf} {Σ} (wfΣ : ∥wf Σ∥) (hInj …) (hNorm …) (hComparison …) (guards …) (declsT) (htrans) (fuel)`; the
`Some true` branch's proof: `destruct wfΣ, hInj, hNorm, hComparison, ht, hu, hAs`,
then `(proj1 (template_direct_verdict_block_lazy … guard_checking_correct … e)) eq_refl`;
the `Some false` branch by `VDCL.template_direct_rejection_sound_value`),
`lazy_resources`, `eager_resources`, and the transfer lemma
```
Lemma value_exposure_answer_lazy … : verdict_answer (compare_annotated (value_exposure_lazy …) ht hu hAs)
                                  = conversion_answer (isconv_term_view wfΣ hInj hNorm hComparison ht hu hAs).
```
(from `template_direct_certified_agreement_value`, ValueDriverComplete.v:78, through
`value_compare_block_lazy`; the `None` branch is reflexive).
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
(b) Bench yardstick for step 7: the bench harness built twice, with B2's `int`
numeral directives (as today) and WITHOUT them (unary `nat`/binary `positive` as the
pipeline has; that build's fuel is the cyclic `let rec f = S f in f` of Driver.v,
realised in harness.ml, so the bench runs the pipeline's fuel); the `vlazy`/`veager`
rows on both builds give the unary penalty per row
and its split (`load` vs `cmp`).  Throwaway, untrusted (lazy/bench).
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

**Step 7 — binary atom indices (D2; lazy/il2 and lazy/theories).**  The global
atom index type becomes `positive` (1-based; `gget/gset` then index the `ptrie`
directly, ILLazyMachine.v:200-202) or `N` where 0 is natural — ONE type `gidx := positive`
with `gidx_succ`, `gidx_ltb`, `gidx_eqb`, `gidx_of_nat` (used only at table
construction, once per entry) in a small `lazy/il2/GIdx.v`:
- lazy/il2: `IL.Iatom : gidx -> il` (IL.v:39; 41 occurrences in il2), `TAid : gidx`
  (ILLazyMachine.v:94), `gget/gset` (no conversion), `tlink`/`tlink_slot` (`seq` over
  `gidx`: a `gidx_seq ng`), `iscoped` (its atom bound), `atoms_of`; proofs in
  ILLazyDecode/Inv/Sound/Mono/Term, ILDecode, ILStepCalc where `Iatom n` is matched
  (mechanical: `n < ng` becomes `(n < ng)%positive`, `lia` handles `positive`/`N`
  through zify);
- lazy/theories: `LazyFront.tables` (:279-290: `tb_* : … -> gidx`, `tb_*_of : gidx -> …`),
  `arr`/`arr_get`/`get_or` (:343, keyed by `gidx`), `lp_ng : gidx`-count (`N`),
  `lazy_checks` (:599-606: `gidx_ltb`, `go` with `gidx_succ`), `trans_at`'s `Iatom (tb_atom …)`
  (:462), `front_level`/`leaves_at` levels stay `nat`; `ValueDepth.tb_at` (:238-241:
  `ng + (k-1-j)` becomes `gidx_add_nat ng (k-1-j)`, O(k)), `L_at` unchanged; `VGInstance.vfresh`
  (:114), `VGSteps.v:266` (`gidx_leb`), `VGView`/`VGInject`/`VGOps` (`lp_ng` 129 and `TAid`
  106 occurrences in lazy/theories, most in proofs); the driver block's `vflex`/`vkey_eqb`
  (`kername + nat` levels: the `nat` there is a de Bruijn LEVEL, stays `nat`).
  Not changed: everything listed under F5 "NOT changed".
Spec: `ValueSpec.v`'s `vhead`/`vframe` (:244, :285) carry no atom index; `VALUE_OPS`'s
types are unchanged; the clauses are unchanged — if a clause has to mention `gidx`,
it is a spec change and is re-reviewed.
Accept: `make -C lazy` exit 0 (`lazy/il2` diff is now expected: list its files in the
packet); `grep -n "Pos.of_succ_nat\|N.of_nat\|Pos.to_nat" lazy/il2/ILLazyMachine.v lazy/theories/VG*.v lazy/theories/LazyFront.v`
hits only table construction (`gidx_of_nat` at `lazy_tables`/`arr_of`, once per entry) and
proofs; `Print Assumptions` unchanged (36); step 6(a) and 6(c) re-run: the verified
rows' `load` and `cmp` columns against the `int` build of 6(b) — the remaining gap is the
unary de Bruijn/depth arithmetic (F5 "not changed") and is reported per row; the pipeline
timings before/after in the packet.  Estimate 3-4 days (wide, mechanical; the
risk is proof churn in lazy/il2's invariants).  Ordering: after step 6 (so the
before/after numbers exist and the pipeline is already working); independent of
steps 3-5.  If the user wants it earlier, it can follow step 1b (lazy-only).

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
- `lazy/il2` unchanged through step 6 (`git diff lv-final-rebased2 -- lazy/il2` empty);
  after step 7 exactly the files its packet lists, with `gidx` the only change.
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
  types, FINAL.md §6; at infinite fuel `None` is never fuel exhaustion) and the
  fallback makes `lazy` = old + overhead.  Then goal 2 is
  met (same theorem, flag off by default) and the numbers say what V6/V-LIMIT work
  is worth; report the fallback share by the bench's verdict column and by
  `--engine=lazy` timings vs old on each test.
- R6 Unary `nat` in the pipeline makes the engine slower than il2 predicts (F5;
  `gget`'s `Pos.of_succ_nat g` per global lookup is the known one); step 6(b)
  quantifies it, step 7 removes the index part; the de Bruijn part stays (also in `old`).
- R7 Extracted-module name clashes in pipeline/_build (step 5 check).
- R8 Non-termination at infinite fuel: a run that does not end gives no verdict, as
  for the checker today (Driver.v header); the engine's loops are all fuel-matched
  (F4) and its reductions are on typed terms under `DeepNormalizationIn`; the closure
  search ends on an acyclic checked environment.  Same class of risk as the old path.

## 5. Estimate

Step 1-2: 1 day (incl. builds); step 1b: 0.5-1 day.  Step 3 (+ D4): 1.5-2 days (mechanical but wide; one
rebuild cycle).  Step 4-5: 1 day.  Step 6: 0.5-1 day of wall time (bench rows
`fold200`/`rev1000` are long; BenchExtract needs `ulimit -v`, lazy/bench/Makefile:19-22).
Step 3b: 1 day.  Step 7: 3-4 days.  Total 8.5-11 executor days + review (5.5-7
without step 7, which is separable).

## 6. Decisions for the user

D1. Engine default: plan keeps `old` as default, `--engine=lazy|eager` opt-in; flip
later by one line in main.ml.  (Alternative: flip now if step 6 shows a win and
tests pass; the soundness theorem is the same either way.)
D2. (Settled: no `int`.)  Binary atom indices in Rocq, step 7 (3-4 days, separable,
after step 6).  Open for the user: (i) whether step 7 runs in this WP or as its own WP
after step 6's unary-vs-`int` bench delta is known; (ii) the optional zarith variant
(1.4) — build and measure it, or not.
D3. (Settled: fixed now.)  The translation threaded through the walk, step 3b.

D4. Rejection final (planned, per the 2026-10-20 decision): the engine's `Some false`
is a `ConvRejected` with V5's refutation; the call site's result type is the
payload-free `conversion_verdict` (1.1), ≈0.5 day inside steps 3-4.  **Recommended.**
The reserve alternative (fall back to the old comparator on `Some false`, keeping
`conversion_result` at the call site) costs nothing extra but makes rejections
non-final.  USER CONFIRMS D4 as planned.
D5. (Settled by the user, recorded.)  Fuel: the engine runs on the elaborator's
`infinite_fuel`, consuming it by matching only; the front end's bound is restructured
(step 1b); no fixed engine fuel, no fuel search on the extracted path.

## 7. Ordering with WP-V6a (δ write-back, store/cell threading, ../Rocq4All-v6a)

V7 first; V6a rebases onto `lv-V7` after step 1 at the latest (the only shared
files are ValueSpec.v's `VALUE_OPS` split and ValueDriverBlock.v's move; V6a's
store-passing `unfold1` changes `VALUE_OPS`' field types and the block's calls, and
the extraction instance (`BL := ValueDriverBlock LazyValueM`, the Thunk directive, the
pipeline's `ValueElaboration.v`) re-extracts without edits as long as `value_compare`'s
type is unchanged; if V6a changes that type, `value_exposure_*` adapts in one place).
V6a's acceptance benchmarks then run on step 6's harness sides (`vlazy`/`veager`)
and `--engine=lazy` timings.  Do not start V6a's extraction separately.
