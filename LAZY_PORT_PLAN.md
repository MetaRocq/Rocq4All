# Porting il2's verified lazy machine into Rocq4All — the plan

Branch `lazy-port` (worktree `../Rocq4All-lazyport`, from `5e363ba56`).
Specification: `lazy/theories/EngineSpec.v` (type-checks in the build,
`make lazy`).  Source of the port: `proof-lazy-vm-compute/il2` at `726cc743`
(Rocq 9.2, MetaRocq 1.5.1).  Toolchain of the port: switch `plazy-dev`
(Rocq 9.4+alpha, dev stdlib/Equations/rocq-partial), on which Rocq4All
builds (reference `../Rocq4All-dev`, branch `dev-build`, same commit).

Conventions: **verified** = read in the tree or run here (file:line given);
**proposal** = this plan's design choice; **estimate** = agent-days, one
Opus run per work package (WP), reviewed by Fable against the acceptance
criteria.  Rocq4All paths are relative to this tree, il2 paths to
`proof-lazy-vm-compute/il2/theories` unless said otherwise.

Decisions already made by the user and followed throughout: no MetaRocq
(one Template AST, Rocq4All's `Ast.term`); the product is the Template-level
driver (`safechecker/theories/TemplateConversion*.v`); exactly two engines
replace the driver's reduction (lazy; VM for `VMcast`, whose "no" is final
and complete on its fragment); the only head the driver keeps is the
irrelevant case decided by type comparison; normalization assumption `SN`
over an annotated any-position reduction `red1a`; Rocq dev toolchain;
small review surface first.

---

## 0. One-page summary

- **What the driver consumes from a reducer** (verified): the origin
  certificate `template_whnf_origin Σ Γ t A raw := ∑ u, trans u = raw *
  (cumulSpec0 typing Σ Γ Conv t u A * whnf Σ Γ u)`
  (`safechecker/theories/TemplateConversionWhnfSimulation.v:30-31`).  The
  generic positive/complete proofs take the reducer as a Section variable
  `head` with exactly this hypothesis (`TemplateConversionPositive.v:159-164`,
  record field `template_complete_heads`,
  `TemplateConversionCompleteness.v:39-43`), plus the syntactic
  `template_head_ready` of its output (`TemplateConversionReadiness.v:13-20`,
  used at `TemplateConversionWorkerPositive.v:174-175`).  So the driver
  re-parameterisation is one new mutual block (the step functions are
  already abstracted over `reduce`: `template_case_step (reduce …)`,
  `template_infer_step (template_whnf n) …`, `TemplateConversion.v:530,651,665`)
  and one connecting lemma per slot.
- **The engine** (proposal): il2's *tree evaluator* `ILLazyMachine.whnf`
  (`ILLazyMachine.v:547`) behind a front end restated on `Ast.term`, with a
  new **weak-head readback** (the decoding of the value; thunks read back as
  their code; nothing forced, nothing re-run) — not il2's force-mode `trb`,
  which builds full normal forms.  The driver wants weak heads
  (`template_whnf` returns `mkApps f' args` with the arguments untouched,
  `TemplateConversion.v:607-629`).  This drops il2's readback totality
  machinery (`ILLazyRbTotal`, `ILReadback*`, 17.7k lines) from the port.
- **The theory chain** (proposal): IL steps (`cred`, `ILRed.v:132-155`) ↔
  `red1t`, a Template-level any-position reduction (il2's `red1o`,
  `TransRed.v:111-135`, restated on `Ast.term`); `red1t` on `trans t` lifts
  to `red1a` on an annotated origin (syntactic, new); `red1a` on a typed term
  is a `cumulSpec0` step (typed, new; head cases exist,
  `TemplateConversionHeadReduction.v:167-182`,
  `pcuic/theories/Conversion/PCUICComputationalNormalSound.v:108-365`); L3
  by transporting `Acc red1a` through this chain with `cumul_typing`
  (`pcuic/theories/PCUICAnnotatedCumulTyping.v:13`).  **Critical path:
  WP-C2 (typed origin, any position).**
- **Probe results** (verified, §9): il2's whnf core — 26 files, 17.2k lines,
  the IL, calculus, tree evaluator, its soundness/termination/monotonicity
  proofs — compiles **unchanged** on `plazy-dev` against Rocq4All's
  `MetaRocq.Common` in 36 s (`-j16`); the 27th file only lacked a sibling I
  had not copied.  The Template driver extracts to OCaml on `plazy-dev`
  (86 modules, 4 s).  Rocq4All's `Ast.term` carries everything il2's front
  end needs, with five shape differences the restated front end absorbs
  (§2.3).
- **Four decisions the user should confirm before WP-A2/B1** (§8): the fix
  relevance rule in the IL calculus (FixRel), cofixpoints as inert
  encodings plus a driver-side unfolding step, the `pinvert` carriage, and
  keeping both normalization assumptions in v1.

---

## 1. Verified facts the plan rests on

### 1.1 Rocq4All's driver

- `template_whnf` is one of five fuelled mutual fixpoints
  (`TemplateConversion.v:585-690`): cast, ζ, let-bound `tRel`, δ, β through
  a flattened spine, fix unfolding only when the recursive argument's
  binder is `Relevant` (`template_fix_relevance`, `:78-80`), relevant ι with
  an instance check through the universe oracle (`template_case_step`,
  `:530-575`), projection on a constructor, cofix under a projection
  (`:640-643`), no cofix-case rule.  Primitives and evars make the comparator
  answer `None` (`:750-752`).
- The singleton ι is a conversion call: for an `Irrelevant` inductive with
  one constructor and `IntoAny` elimination it compares the motive at the
  stored indices with the branch's declared type by the comparator
  (`:537-561`); every other shape of irrelevant case is returned as is
  (`:559-560`, `| _,_,_ => Some t`), justified on typed terms by
  `TemplateConversionWhnfCaseShape.v:38-67` and
  `dn_whne_case_empty` (`TemplateConversionWhnfSingleton.v:147`).
- `template_whnf` takes Template declarations (`Section Algorithm`'s
  `Σ : E.global_declarations`) and a Template context; the link to the
  annotated world is `trans_global_decls Σ.1.(declarations) = Some
  declarations` and `trans_local` (`TemplateConversionWhnfSimulation.v:35-36`;
  `template-pcuic/theories/PCUICToTemplate.v:179-183`).
- Verdict theorems: `template_direct_verdict`,
  `template_direct_certified_agreement`, `template_direct_fuel_consistent`
  (`TemplateConversionCompleteness.v:137-160, 233-243`).  Their axioms
  (`Print Assumptions`, run here): the primitive-type axioms,
  `ProofIrrelevance.proof_irrelevance`, `guard_checking`,
  `guard_checking_correct`.  No functional extensionality.
- Termination is open (`progress.md` §6, §8: "discharge `comparisons`").
  A `rocq-partial` version exists (`TemplateConversionPartial.v`, §7).
- 40 safechecker files mention `template_whnf`; the ones that unfold its
  equations are the Whnf*/HeadProgress/HeadReduction/Simulation families
  (old-reducer specific); Positive/Completeness use only the abstract
  properties listed in §0.
- `type_Prim` is **commented out** (`pcuic/theories/PCUICTyping.v:270-312`);
  there is no `type_Var`/`type_Evar`.  Typed terms contain no primitives,
  arrays, evars or named variables.  (The v3 analysis said primitives were
  typed; that was wrong.)
- `PCUICDeepNormal.whnf` (`pcuic/theories/Conversion/PCUICDeepNormal.v:
  240-291`): weak-head normal with the neutral spine's scrutinee,
  projectee and recursive argument themselves neutral
  (`dn_whne_case`, `dn_whne_proj`, `dn_whne_fix_stuck`), and a fix blocked on
  an irrelevant argument neutral (`dn_whne_fix_irrel`).
- `cumulSpec0`'s reduction rules and their side conditions:
  `pcuic/theories/PCUICCumulativitySpec.v:1041-1218`; congruences carry
  typing premises (`:862-1010`).  `cumul_fix` requires `is_relevant … Targ`
  (`:1167-1184`); `cumul_iota_rel` requires `idecl.(ind_relevance) =
  Relevant` and `cmp_universe_instance … u p.(puinst)` (`:1073-1123`),
  the latter derivable on typed terms from `Property1`
  (`property1_ind_injective`,
  `pcuic/theories/Conversion/PCUICNormalInjectivity.v:546-554`).
- Translation lemmas available for the origin lemma: `trans_lift`,
  `trans_subst`, `trans_subst_instance`, `trans_surface_beta/zeta`
  (`TemplateConversionTranslation.v:28-89`), `trans_mkApps`
  (`PCUICToTemplate.v:199`), typing inversions `inversion_App_parts`,
  `annotated_lambda_parts`, `annotated_let_body`, `annotated_mkApps_argument`
  (used at `PCUICComputationalNormalSound.v:108-365`), uniqueness of typing
  (`pcuic/theories/PCUICAnnotatedTypingUnique.v:63-121`).
- Benchmarks (`safechecker/benchmarks/`) measure the **PCUIC** checker
  `isconv_term_view` inside `vm_compute`, not the Template driver
  (`README.md`: "Benchmark the direct checker … it has not been measured",
  `progress.md` §8).  Real terms enter through `MetaRocq Quote Recursively
  Definition` (`TemplateQuoteCheck.v:56-80`, plugin in `template-rocq/src`).
  There is no extraction in the tree.

### 1.2 il2

- Headline theorems: `plazy_lazy_sound/_open/_total/_mono`
  (`TransEnd.v:177-231`) and their session forms (`TransEndSession.v:
  229-287`); `tree_sound_front` (`TransEndTree.v:41-47`): the output is a
  `red_F Fp_all` reduct and `pnormal`; `tree_total_proof`
  (`TransEndTreeTotal.v:36-39`).  Totality assumes MetaRocq's
  `NormalizationIn` (`TransSN.v:37-45`).
- The tree evaluator: `ILLazyMachine.eval/whnf/tlink` (`:281,547,557`),
  values `tvalue` (`:65-90`) with thunks carrying their code and
  environment as ghost data (`Tthunk : option nat * il * list tvalue ->
  Thunk.thunk tvalue -> tvalue`, erased at extraction,
  `il2/extract/Extract.v:255`); `whnf_sound` (`ILLazySound.v:1664-1668`:
  the value is well formed, not a thunk, and decodes to an `ired` reduct);
  `eval_halts` (`ILLazyTerm.v:2664`, from `Acc (cred F)`); `eval_mono`
  (`ILLazyMono.v:533`).
- Readback: `ILLazyReadback.trb` is **force mode only** ("Quote mode is not
  defined here", `ILLazyReadback.v:23-28`); quote/strict modes exist for the
  heap machine (`ILReadback.v:94-102`).
- The calculus: `ihead`/`cred`/`ired` (`ILRed.v:108-157`); ι checks only
  `cr_ind rd r = ci_ind_i ci` (no instance); fix unfolding checks
  `iis_constructor narg args` (`:122-126`), no relevance.
- The IL imports only `MetaRocq.Common` (`BasicAst`, in some files
  `Kernames`/`Primitive`), which Rocq4All provides under the same logical
  names (`common/theories/BasicAst.v`, `Kernames.v`, `Primitive.v`).
- Front end: `TransTables.lazy_front` (`:510-515`) builds tables, the δ
  closure, the program and runs checks; `frag` (`TransSyntax.v:392-407`)
  excludes evars and cofixpoints; `lazy_policy` (`TransTables.v:413-418`)
  chooses which subterms are thunked.
- Extraction trusted base for the tree pipeline: `Thunk` as `Lazy.t`,
  numerals as `int` (`il2/extract/Extract.v:235-260, 103-160`),
  `il2/extract/TRUSTED.md`.  Functional extensionality is used only by the
  VM compiler (`CompileExt.v:159-167`).
- Axioms of il2's main theorems (`Audit.v`, scratch `axioms-36.txt`):
  MetaRocq's primitive-type axioms, `functional_extensionality_dep`,
  `guard_checking`, `guard_checking_correct`.

### 1.3 Rocq's kernel (for the VM semantics)

`check_cast … VMcast` calls `Vconv.vm_conv` (`~/research/coq-dev/kernel/
typeops.ml:336-337`); `NotConvertible` is final (`Result.Error None`), only
a bytecode-compiler failure falls back to the generic conversion
(`kernel/vconv.ml:243-258`).

---

## 2. Design of the port (proposal)

### 2.1 The lazy engine, piece by piece

`reduce n declarations Γ raw` =

1. **Front end** (restated, `lazy/theories/LazyFront.v`): tables and
   readings for the leaves of `raw` and of the δ closure of its constants
   (il2's `TransTables.closure_in`/`mk_lazy_prog_in`, `:263,440`), the
   IL translation `trans_il : tables -> nat (depth) -> Ast.term -> il`
   (il2's `TransSyntax.trans`/`transπ` with `lazy_policy`), linking
   (`tlink`), all as today but on `Ast.term` and a de Bruijn context.
2. **Run**: `ILLazyMachine.whnf F mr n G code []` (moved as is).
3. **Weak-head readback** (new, `lazy/theories/LazyReadback.v`): `trbw :
   tvalue -> il`, the executable decoding of a value — closure bodies with
   their environment substituted (`dsubst`), thunks by their ghost code
   and environment, accumulators as neutral spines with their frames.  No
   forcing, no re-run, structural.  Then `il_to_tterm` (il2's
   `TransPcuicFast.il_to_pcuic_fast_in`, `:124`, restated).
4. **Answer** `Some (il_to_tterm (trbw v))`, or `None` when the depth fuel
   ran out (`is_bot v`) or the front end declined (only on untyped shapes,
   §2.3).

Why weak-head: the driver compares heads then recurses into the arguments,
calling `reduce` on each; a full normal form would normalise arguments that
are never compared (their deep comparator costs 2.3 s at 32 β-steps against
0 for the view checker, `safechecker/benchmarks/README.md`).  Soundness of
`trbw` is `whnf_sound`'s decoding clause directly; its totality is
structural; head normality is a new lemma on `tvalue` shapes (WP-D3).
Cost: the ghost data of thunks must survive extraction (il2 measured
keeping the ghost as noise, `il2/DESIGN.md` §43 C298); the sharing between
driver calls is lost at the term boundary, as in the current driver.

### 2.2 What changes against il2's calculus and machine

Exactly one semantic change, forced by Rocq4All's theory:

- **FixRel.** `cumul_fix` unfolds a fixpoint only when the recursive
  argument's type is relevant; `dn_whne_fix_irrel` makes the blocked
  application neutral.  il2's `ih_fix` has no such premise.  The port adds
  to `ILRed.ih_fix`, `redex_head` and the tree evaluator's fix step the
  premise `fix_rel_ok mfix i = true`, read syntactically off the
  component's IL type (the `rarg`-th `Iprod`/`Ilet` binder's
  `binder_relevance`, exactly `template_fix_relevance`,
  `TemplateConversion.v:72-80`; `Iprod` carries the `aname`, `IL.v:40`).
  Sites to adapt (counted): `ILLazySound` 17, `ILRed` 10, `ILLazyTerm` 10,
  `ILLazyMachine` 8, `ILLazyInv` 7, `ILStepCalc` 4, `ILLazyTermBase` 4,
  `ILStrong` 3, `ILLazyReadback` 3, `ILLazyDecode` 2.  The alternative
  (encode blocked fixpoints as inert terms in the front end) fails for a
  mutual block mixing blocked and unblocked components, since `ifix_subst`
  re-creates `Ifix mfix i` inside unfolded bodies (`ILRed.v:85-93`); it
  would need a syntactic premise on inputs, which the user excluded.
  **Open question Q1.**

Everything else is absorbed by the restated front end and readback, with
the IL and the machine untouched:

- **Irrelevant cases are frozen.** A case on an `Irrelevant` inductive gets
  an inductive index that no constructor's `cr_ind` matches, so `ih_iota`
  never fires; the readback maps the alias back.  This is the driver's
  head (`whne_s`'s `ws_case_irrel` in the spec).
- **ι without instance check.** The engine's ι ignores universe instances
  (as il2's does); the origin lemma discharges `cmp_universe_instance` by
  `Property1`, which the driver's theorems already assume (`hInj`).
- **Cofixpoints as inert encodings.** `tCoFix mfix i` becomes an
  application of a fresh opaque atom (δ off) to the λ-abstracted types and
  bodies of the block: neutral in the IL (never a constructor, so no fix
  unfolds on it, no case or projection matches it), read back as the
  cofixpoint.  `tCoFix` and `mkApps (tCoFix) args` are `whnf`
  (`dn_whnf_cofix(_app)`); `tProj p (mkApps (tCoFix) args)` is not: the
  **driver-side wrapper** performs `cumul_cofix_proj`'s unfolding
  (`template_unfold true`, as `template_whnf` does today, `:640-643`) and
  calls `reduce` again.  Alternative: an `Icofix` constructor in the IL —
  84 files match `Ifix`; rejected for the review surface.  **Q2.**
- **`pinvert` carriage.** `trans` fills `pinvert := Some (map trans
  pindices)` (`PCUICToTemplate.v:51`); the driver's neutral comparison reads
  it (`TemplateConversion.v:695-712`).  The IL's `Icase` has no slot for
  index terms; the front end carries them without changing the IL (two
  encodings evaluated in WP-B1: appended to `pars` behind `ci_npar_i`, or
  folded into the inert predicate position), and the readback restores
  `pinvert`.  Congruence inside the indices is `red1a`'s `ra_case_ind`.
  **Q3.**
- **De Bruijn hypotheses.** The driver's `Γ : Ast.Env.context` replaces
  il2's named hypotheses (`Γn`, `ids`, `subst (map tVar ids)`): a free
  `tRel i` at depth `d` is the hypothesis atom `i - d`, with δ body
  `lift (S i) 0 body` as `template_whnf`'s `tRel` case and `cumul_rel`.
  il2's `TransOpen` (653 lines, the σ-substitution of `tVar`s) is replaced
  by stating `red1t` directly on open terms in `Γ`.
- **Casts** are stripped by the front end (`trans` never produces one;
  the driver reduces through them).  **Primitives, arrays, evars,
  `tVar`** are untyped in Rocq4All (§1.1): the front end answers `None`
  on them, which L1–L3 never see.  Branch contexts are names only in
  `Ast.term`; let-bound fields come from the declaration's `cstr_args`, as
  `template_fields_context` does (`TemplateConversion.v:140`, called at `:575`), so il2's
  `canon`/oracle machinery (`TransSyntax.v:535-560`) disappears.
- **No session in v1**: `reduce` is pure; the front end's per-call cost
  (tables + δ closure) is what the prototype milestone measures.  il2's
  session (`TransSession*.v`, `TransEndSession.v`) is the refinement if it
  dominates; threading it through the driver's mutual block is WP-E4.

### 2.3 Does `Ast.term` have what il2's front end consumes? (verified)

Yes.  `Ast.term` (`template-rocq/theories/Ast.v:295-316`) against il2's
input (MetaRocq 1.5.1 PCUIC): n-ary `tApp f args` instead of binary (IL
`Iapp` is binary: fold, and `mkApps`-flatten on readback; `trans` is
`mkApps`-normal, `PCUICToTemplate.v:38,41,43`); `tCast` (stripped);
`tCase` with `pinvert` (carried) and names-only `pcontext`/`bcontext`
(simpler than il2's E1 let-bodies); primitives as four constructors
instead of `tPrim` (untyped, declined); `tArray` with a universe
(declined).  `case_info`, `predicate`, `branch`, `mfixpoint`,
`kername`, `inductive`, `projection`, `Instance.t`, `aname`,
`relevance` exist with the same names (`common/theories/BasicAst.v:65`,
`Kernames.v`, `Universes.v`).  Declarations: `Ast.Env.global_declarations`
with `lookup_global` (`common/theories/Environment.v:533`), `cst_body`,
`ind_ctors`, `cstr_args`, `ind_projs`, `ind_relevance`, `ind_kelim`
(all used by the driver, `TemplateConversion.v:51-120`).

### 2.4 The theory chain

```
IL:        cred F  (ILRed)          ─ired_trans/red1_trans (WP-D1)─▶  red1t declarations Γ  (Template, open, de Bruijn)
Template:  red1t (trans t) raw'     ─origin_syntactic (WP-C1)──────▶  ∑ u, trans u = raw' × red1a Σ Γ t u
Annotated: red1a Σ Γ t u, typing t  ─red1a_cumul (WP-C2)───────────▶  cumulSpec0 typing Σ Γ Conv t u A, typing u A (cumul_typing)
SN:        Acc red1a t  ────────────(WP-C3)─────────────────────────▶  Acc red1t (trans t)  ─sn_cred (WP-D1)─▶  Acc (cred F) (code)  ─eval_halts─▶ L3
Heads:     value whnf (whnf_sound)  ─trbw head-normal (WP-D3)──────▶  red1t-head-normal raw'  ─(WP-C3)─▶  whnf_s u   ─(WP-E1)─▶  whnf u ∨ singleton
```

`red1a`, `SN`, `whnf_s` are defined in `lazy/theories/EngineSpec.v` (Part
A/B, with the rationale per rule).  `red1t` (WP-C1) is the erased image of
`red1a`'s rules on `Ast.term`: β through a flattened spine, ζ, δ-rel, δ,
relevant ι (no instance check), fix unfolding with the syntactic relevance
check, cofix-under-proj, projection, and congruence in every erased
position (including `pinvert`).

---

## 3. Classification of il2's theories (265 `.v` files, 125,542 lines)

Computed from the `From IL2 Require` graph (script in the scratchpad,
`classification.md`); "core" = imports nothing of MetaRocq beyond
`MetaRocq.Common`.

| class | files | lines | what |
|---|---|---|---|
| **A1 move-as-is** — lazy whnf core | 27 | 17,199 | IL, calculus, heap-machine library the tree evaluator's proofs use, tree evaluator, its soundness/termination/monotonicity.  Compiles unchanged (§9). |
| **B1 restate** — lazy front/pipeline | 10 | 5,917 | `TransSyntax`, `TransTables`, `TransRed`, `TransOpen`, `TransSN`, `TransPcuicFast`, `TransPipe*`, `TransIndex`, `ILLazyMono` (the half that states the pipeline). |
| **A2 defer** — force-mode readback and heap-machine extras | 23 | 17,673 | `ILLazyRb*`, `ILReadback*`, `ILFrame`, `ILMeasure`, `ILProgress`, `ILProvenance*`, `ILStutter*`, `ILStuckRun`, `ILTerm`, `ILForcePot`, `ILRbStrong`.  Not needed by a weak-head engine; the VM phase reuses some. |
| **B2 defer** — il2's end-to-end and session files | 13 | 4,499 | `TransEnd*`, `TransFront`, `TransRbPCUIC`, `TransSession*`, `TransTreeFlags`, `TransPipeSession`.  Replaced by the new engine files; sessions are WP-E4. |
| **A3 move-as-is (VM phase)** — VM core | 136 | 61,572 | `Compile*`, `Layer2*`, `Refine*`, `Machine`, `Emit*`, `Bytecode`, `VMReadback*`, `LinkVM*` (core part), `ILRbStrongQ`, `ILReadbackQNorm*`, `VMErase*`, `Progress`, `WF`, … |
| **B3 restate (VM phase)** — VM PCUIC-facing | 38 | 14,842 | `Erased*` (ETC), `LinkVM*` (PCUIC part), `VMSession*`, `VMEqE`, `RedEnum`, `RedOEnum`, `TransStrong`, `Layer2Safe*`. |
| **C drop** | 18 | 3,840 | tests (`*Test.v`, `ThunkProbe`), `*Old.v`, `Audit`, `P4Mono`, plugin glue for the display fill (`DispFill`, `DispSound`), `ErasedCx*`. |

A1 in full: `IL` 700, `ILAcyc` 3070, `ILAcycBase` 258, `ILDecode` 661,
`ILGlobals` 103, `ILHeap` 131, `ILInv` 225, `ILLazyDecode` 184,
`ILLazyInv` 209, `ILLazyMachine` 560, `ILLazyOrd` 151, `ILLazyReadback`
232, `ILLazySound` 1740, `ILLazyTerm` 2714, `ILLazyTermBase` 645,
`ILLazyTermInst` 107, `ILMachine` 822, `ILReadback` 536, `ILRed` 484,
`ILRunEnd` 179, `ILSim` 245, `ILSimRows` 1295, `ILStepCalc` 319,
`ILStepHeap` 529, `ILStepLemmas` 799, `ILStrong` 247, `Thunk` 54.
(`ILLazyReadback` and `ILReadback` are in A1 only as imports of
`ILLazyMono`/`ILLazyTermInst`; they can be dropped once `ILLazyMono` is
split.)  B1 in full: `ILLazyMono` 932, `TransIndex` 246, `TransOpen` 653,
`TransPcuicFast` 243, `TransPipe` 114, `TransPipeLazy` 50, `TransRed`
1433, `TransSN` 87, `TransSyntax` 1187, `TransTables` 972.

Dropped from il2's plugin side entirely (not Rocq): `il2/src/plugin`
(quoter/denoter, `TRUSTED.md` (i)-(i'')), the OCaml value denoter, the
policy/strict switches, the session cache in OCaml.

---

## 4. Target layout and build wiring

```
lazy/                          new sub-project, built after template-pcuic, before safechecker
  Makefile, _RocqProject.in, metarocq-config (generated)     — wired (this commit)
  il2/*.v          -R il2 IL2            the A1 core, file names and logical names as in il2 (diffable)
  theories/*.v     -R theories MetaRocq.Lazy
    EngineSpec.v                 the spec (this commit)
    TemplateRed.v                red1t                                   (WP-C1)
    OriginSyntactic.v            red1t lifts to red1a                    (WP-C1)
    OriginTyped.v                red1a on typed terms is cumulSpec0      (WP-C2)
    Normalization.v              SN transport; whnf_s bridge             (WP-C3)
    LazyFront.v                  tables, trans_il, closure, link         (WP-B1)
    LazyReadback.v               trbw, il_to_tterm                       (WP-B1/D3)
    LazyEngine.v                 reduce                                  (WP-B1)
    LazyReflect.v                cred ↔ red1t                            (WP-D1)
    LazyFrontFacts.v             front_ok on Ast.term                    (WP-D2)
    LazyEngineProofs.v           Module LazyEngineImpl : LAZY_ENGINE     (WP-D4)
    VM*.v                        the VM phase                            (WP-V*)
  bench/                         prototype harness and results           (WP-B2)
safechecker/theories/
    TemplateConversionEngine.v   the driver's mutual block over an engine (WP-B2 defs, WP-E1 proofs)
    TemplateConversionEngineCompleteness.v                                (WP-E1)
```

Wiring done in this commit (verified: `make lazy` builds `EngineSpec.vo`
through `configure.sh local`): `configure.sh` writes `lazy/metarocq-config`
and adds `-R ../lazy/theories MetaRocq.Lazy` to `SAFECHECKER_DEPS`; the
top-level `Makefile` has target `lazy: template-pcuic`, `safechecker`
depends on it, and `all/install/clean/mrproper/vos/.merlin` include it.
WP-A1 adds `-R il2 IL2` to `lazy/_RocqProject.in` (and to
`SAFECHECKER_DEPS` if the driver files need IL2 names, which they should
not: the driver sees only `MetaRocq.Lazy.LazyEngine`).

Logical name `IL2` for the moved core is deliberate: `diff -r
proof-lazy-vm-compute/il2/theories lazy/il2` must show only the deltas
listed in WP-A1/A2.

---

## 5. Work packages

Each WP: one Opus run, ≤ 1–3k changed lines, no `Admitted`, no new
`Axiom` (the spec's `Axiom`s are module-type fields, not axioms of the
development), builds with `opam exec --switch=plazy-dev -- make lazy`
(and `make safechecker` where safechecker files change).  `Print
Assumptions` expectation unless stated: a subset of Rocq4All's driver set
(§1.1: primitive-type axioms, `proof_irrelevance`, `guard_checking`,
`guard_checking_correct`); the moved core must be axiom-free.  Each WP
ends with a short packet (`lazy/gates/<WP>.md`: what was done, statements
proved, deviations, `Print Assumptions` output) for the Fable reviewer.

### Phase A — the core (sequential A1 → A2a → A2b)

**WP-A1 Core move.**  Copy the 27 A1 files to `lazy/il2/`; split
`ILLazyMono.v` into a core half (`eval_mono`, `evargs_mono`, …,
`ILLazyMono.v:533-550`, no MetaRocq.PCUIC) kept in `lazy/il2` and the
pipeline half left for WP-B1; drop `ILReadback`/`ILLazyReadback` if nothing
else needs them; add `-R il2 IL2`.
*Acceptance:* `make lazy` builds all; `diff -r` against il2 shows only the
split and import-line edits; `Print Assumptions` of `ILLazySound.whnf_sound`,
`ILLazyTerm.eval_halts`, `ILLazyMono.eval_mono` prints `Closed under the
global context`.  *Reviewer:* the diff is empty modulo the listed edits; no
`Admitted`; the dune-era `heapseal`/`thunkseal` properties are noted as
not carried (no dune here) and `Thunk.v`'s sealed interface is unchanged.
*Estimate:* 0.5 day.  Depends on: nothing.

**WP-A2a FixRel, definitions and machine.**  In `lazy/il2`: `fix_rel_ok`
(reads the IL type's telescope), the premise on `ih_fix` and in
`redex_head` (`ILRed.v:122-126, 165-186`); the tree evaluator's fix step
(`ILLazyMachine.v`, the `TAfix`/`Tpap` rows) returns a stuck value when
`fix_rel_ok` fails; `ILLazyDecode`, `ILLazyInv`, `ILStrong`, `ILStepCalc`
adapted.  *Acceptance:* builds; `ihead_redex_head`, `cred_has_redex`,
`inormal_no_cred` (`ILRed.v:229 ff.`) re-proved with the new rule; the
statements of `ILLazyInv`'s invariants unchanged in text except the new
premise where a fix is applied.  *Reviewer:* the rule equals
`template_fix_relevance`'s reading; no other rule changed.  *Estimate:*
1 day.  Depends on A1.  **Q1 must be confirmed first.**

**WP-A2b FixRel, soundness and termination.**  `ILLazySound.whnf_sound`
(`:1664`), `ILLazyTerm.eval_halts` (`:2664`), `ILLazyTermBase`,
`ILLazyMono.eval_mono` under the new rule (≈ 35 sites).  *Acceptance:*
the three theorems with unchanged statements; axiom-free.  *Reviewer:*
statements verbatim; the blocked-fix case of the decoding lemma produces a
`redex_head = false` term.  *Estimate:* 1–1.5 days.  Depends on A2a.

### Phase B — the engine's code and the early milestone

**WP-B1 Front end and readback on `Ast.term` (definitions).**
`LazyFront.v`: leaves/tables/readings for `Ast.term` and
`Ast.Env.global_declarations` (il2 `TransSyntax.v:50-160`,
`TransTables.v:263-520` as the template), `trans_il` with the policy,
casts stripped, n-ary application folded, de Bruijn hypothesis atoms with
δ bodies from `Γ`, frozen irrelevant cases, cofix inert encoding,
`pinvert` carriage, branch let-bodies from `cstr_args`; the δ closure
over constants; `tlink`.  `LazyReadback.v`: `trbw` (decoding of `tvalue`,
thunks by ghost code+env) and `il_to_tterm`.  `LazyEngine.v`: `reduce`.
Also a 30-line `lazy/theories/LazyEngineTests.v` running `reduce` by
`vm_compute` on the shapes of `TemplateConversionTests.v` (β, ζ, δ, ι,
fix, proj, cofix-under-proj via the wrapper, stuck singleton).
*Acceptance:* builds; tests pass; every constructor of `Ast.term` has a
documented translation or decline; `reduce`'s type is the spec's.
*Reviewer:* the translation table against §2.2/§2.3; `Q2`/`Q3` encodings
as decided; nothing in the IL changed.  *Estimate:* 1.5–2 days.  Depends
on A1 (the IL), not on A2.

**WP-B2 Prototype and benchmarks (the early milestone).**  (a)
`safechecker/theories/TemplateConversionEngine.v`: the driver's mutual
block with `reduce` as a Section variable wrapped by the singleton step
and the cofix-under-proj step (definitions only, ≈ 120 lines, reusing
`template_case_step`, `template_infer_step`, `template_compare_step`,
`template_compare_neutral`'s body), instantiated once with `template_whnf`
(must be extensionally the old driver on the tests) and once with
`LazyEngine.reduce`.  (b) `lazy/bench/`: a Rocq file quoting the problems
(`MetaRocq Quote Recursively Definition`) — the five families of
`safechecker/benchmarks/ConversionBenchmarks.v` transported to Template by
`trans`, plus real terms: `Nat.add`/`List.rev`/`fact 8`/a small `Z`
computation/`Ackermann 2 3`, a sharing row (`let x := big in f x x`), the
il2 `Bench.v` rows that are plain conversions, and an undecided pair; an
OCaml harness extracted with il2's directives (`Thunk` as `Lazy.t`,
`nat`/`positive` as `int`, `il2/extract/Extract.v:103-160,235-260`; the
ghost of `Tthunk` kept) timing both drivers (medians of 7, `Gc.full_major`
between runs) and checking verdict agreement; the same rows inside Rocq by
`vm_compute` for the old driver as a reference to their published numbers.
*Acceptance:* `lazy/bench/RESULTS.md` with the table; identical verdicts
on every row; the per-call split (front end / run / readback) reported;
a go/no-go recommendation on the session (WP-E4) from the front-end
share.  *Reviewer:* apples to apples (same extracted driver code, same
inputs), the rows cover β/δ/ι/fix/sharing/undecided, medians not best-of.
*Estimate:* 2 days.  Depends on B1 (and A1); not on any proof WP.
**Milestone M1 = B2 reviewed.**

### Phase C — Rocq4All-side theory (start immediately; the critical path)

**WP-C1 `red1t` and the syntactic origin lemma.**  `TemplateRed.v`:
`red1t (Σ : Ast.Env.global_declarations) (Γ : Ast.Env.context) : Ast.term
-> Ast.term -> Prop` (the erased image of `red1a`, §2.4).
`OriginSyntactic.v`: `origin_syntactic : trans_global_decls Σ.1.(declarations)
= Some decls -> red1t decls (trans_local Γ) (trans t) raw' -> ∑ u, trans u
= raw' × red1a Σ Γ t u`, by induction on `red1t` inverting `trans` on each
shape (spine flattening: `trans_mkApps`, `PCUICToTemplate.v:199`; a β or
fix redex of the erasure is a nested annotated spine; `trans_subst`,
`trans_lift`, `trans_subst_instance` for the contracta; `trans_global_decls`
for δ; the ι contractum through `iota_red`'s `expand_lets`, which needs a
`trans` lemma for `inst_case_branch_context` — write it).  No typing.
*Acceptance:* the two definitions and the theorem; a `red1t` case list
cross-checked against `red1a`'s constructor list (one-to-one).
*Reviewer:* every `red1t` rule has the same side conditions as the
`red1a` rule it images (relevance of ι's inductive, of fix's argument via
`template_fix_relevance` on the erased fix type = `isSortRel aa_sdom` on
the annotated node — the link is `template_fix_relevance_typed`,
`TemplateConversionContexts.v:202`, so state the erased rule with
`template_fix_relevance ds idx = Some Relevant` and prove the lifting
under typing if the syntactic lift fails for this one case; record which).
*Estimate:* 2 days.  Depends on: the spec only.

**WP-C2 The typed origin lemma (critical path).**  `OriginTyped.v`:
`red1a_cumul : wf Σ -> Property1 Σ -> typing Σ Γ t A -> red1a Σ Γ t u ->
cumulSpec0 typing Σ Γ Conv t u A`, by induction on `red1a`.  Head cases
from `PCUICComputationalNormalSound.v` (`let/rel/constant_step_comparison_sound`
`:108-150`, `beta_step_comparison_injective` `:229`,
`fix_step_comparison_sound` `:305`, `iota_step_comparison_sound` `:551`,
`proj_step_comparison_sound`/`_injective` `:630,825`,
`cofix_projection_comparison_sound` `:1231`); ι's instance premise from
`property1_ind_injective`.  Congruence cases: invert the typing of the node
(`inversion_App_parts`, `annotated_lambda_parts`, `annotated_let_body`,
case/fix/proj inversions used in the same file), apply the matching
`cumul_*` congruence with `cumul_Refl` for the untouched parts and the
induction hypothesis for the reduced one, then `conversion_retype` to the
given `A`.  Existing argument/scrutinee cases: `app_argument_comparison_sound`
`:319`, `mkApps_argument_comparison_sound` `:350`,
`projection_scrutinee_comparison_sound` `:365`,
`case_scrutinee_comparison_sound` `:431`.  New: under λ/Π/let binders,
case parameters/indices/return/branches, fix/cofix types and bodies,
`tInd`/`tConstruct` arguments.  Split into C2a (heads, app, prod, lambda,
let, proj) and C2b (case, fix, cofix, ind, construct) if the first run
cannot finish both.  *Acceptance:* the theorem; `Print Assumptions` ⊆ the
driver set.  *Reviewer:* no new axiom, no `Admitted`; the statement is
exactly as above (the typed origin of a *single* step; chains are C3's).
*Estimate:* 3–5 days (two runs).  Depends on: the spec only.

**WP-C3 SN transport and the head bridge.**  `Normalization.v`:
(i) `acc_red1t : wf Σ -> Property1 Σ -> SN Σ -> typing Σ Γ t A -> Acc (fun
r r' => red1t decls (trans_local Γ) r' r) (trans t)` (from C1, C2,
`cumul_typing`); (ii) the head bridge: a syntactic predicate
`whnf_t decls Γt raw` on erased terms (no `red1t` redex at the head, and
the neutral spine's scrutinee/projectee/recursive argument themselves
`whne_t`, with an irrelevant case as a base case) and `whnf_s_origin :
typing Σ Γ u A -> whnf_t decls (trans_local Γ) (trans u) -> whnf_s Σ Γ u`;
(iii) `head_ready_of_whnf_s : whnf_s Σ Γ u -> template_head_ready (trans u)`.
*Acceptance:* the three theorems.  *Estimate:* 1.5 days.  Depends on C1, C2
(statement only; can start on (ii)/(iii) at once).

### Phase D — the engine's proofs (il2's restated files)

**WP-D1 Reflection: `cred` ↔ `red1t`.**  `LazyReflect.v`: il2's
`TransRed.v` (`ired_trans`, `red1_trans`, `red1c_frag`, `red1c_leaves`,
`pnormal_trans`, `:1-1433`) restated on `Ast.term` with the hypothesis
atoms of §2.2 and the frozen/encoded shapes; plus `TransSN.sn_cred`
(`TransSN.v:50-72`) from `acc_red1t`.  *Acceptance:* `red1_trans` ("a
`cred F` step of `trans_il tb t` is the image of a `red1t` step of `t`"),
`ired_trans` (many steps), `sn_cred` (`Acc (cred F)` of the goal's code
under `SN`), head-normality transfer (`redex_head F (trans_il t) = false
-> whnf_t`'s head clause).  *Reviewer:* the inert encodings and frozen
cases are proved *neutral* (no `ihead` rule applies), the FixRel premise
is matched by `red1t`'s fix rule.  *Estimate:* 2.5–3 days (il2's file is
1433 lines; the open-term half of `TransOpen` folds in).  Depends on A2,
B1, C1 (for `red1t`).

**WP-D2 Front-end facts.**  `LazyFrontFacts.v`: il2's `front_ok` record
(`TransFront.v:24-52`) for the restated front end: tables invert on the
program's leaves (`tbl_ok`), δ table coherence (`glob_coh`, `delta_ok`:
each atom's body is `trans_il` of its `Ast` body; constants' bodies from
`declarations`, hypotheses' from `Γ`), scoping, `glob_below`'s linker
order checked.  *Acceptance:* `front_ok` for `reduce`'s front end;
decidable checks are `true` on every typed shape (no `None` from the
front end on typed input — needed for L3).  *Estimate:* 2 days.  Depends on
B1.

**WP-D3 Weak-head readback.**  `trbw_sound : twf v -> tdec v u -> trbw v
= u` (or `tdec v (trbw v)`), `trbw_head_normal : twf v -> v <> Tthunk ->
redex_head F (trbw v) = false` and the neutral-spine clause,
`il_to_tterm_trans : il_to_tterm tb (trans_il tb t) = t` on table leaves.
*Acceptance:* the three lemmas.  *Estimate:* 1–1.5 days.  Depends on B1,
A2.

**WP-D4 L1/L2/L3: `Module LazyEngineImpl : LAZY_ENGINE`.**
`LazyEngineProofs.v`: `reduce_origin` from `whnf_sound` + D3 + D1 + C1 +
C2 + C3(ii); `reduce_mono` from `eval_mono`; `reduce_total` from
`eval_halts` + D1's `sn_cred` + D2 (front end total on typed input).
*Acceptance:* the module type-checks against `EngineSpec.LAZY_ENGINE`
unchanged; `Print Assumptions` of the three fields ⊆ the driver set.
*Reviewer:* `EngineSpec.v` not edited (or every edit justified and
re-reviewed); the instance's `reduce` is the one benchmarked in B2
(same definition, `Eval compute` on the tests agrees).  *Estimate:* 1.5
days.  Depends on everything above.  **Milestone M2 = D4 reviewed: the
lazy engine is verified.**

### Phase E — the driver, extraction, refinements

**WP-E1 Driver on the engine.**  Complete `TemplateConversionEngine.v`:
the wrapper's origin (`template_complete_heads` for the new block: L1 +
`whnf_s` case split with the singleton step's existing origin,
`TemplateConversionWhnfSingleton.v:73-131`, and the cofix step
`cofix_projection_comparison_sound`), `template_head_ready` of its output
(C3(iii)), then instantiate the generic positive and complete proofs
(`TemplateConversionPositive.v`, `TemplateConversionCompleteness.v`) to
obtain `template_direct_verdict_engine`, `template_direct_certified_agreement_engine`,
`template_direct_fuel_consistent_engine` with the old statements.  First
task of the run: list every lemma about `template_whnf` the generic proofs
need (expected: `heads`, `head_ready`, fuel monotonicity) and confirm
nothing unfolds its equations; if something does, factor it.  *Acceptance:*
the three theorems; `TemplateConversion.v`'s old block untouched (their
termination work continues on it).  *Estimate:* 2–3 days.  Depends on D4
(statements: on the spec only — start with the spec's module type as a
parameter and instantiate at the end).

**WP-E2 Extraction of the verified checker.**  One extraction of the
engine driver (`check_template_environment_bounded`'s path or the direct
entry points) with the directives of B2; a `lazy/extract/TRUSTED.md` in
il2's style listing exactly: `Thunk` as `Lazy.t` (il2's argument,
`Extract.v:235-260`), numerals as `int` with the range argument
(`Extract.v:103-160`, `TRUSTED.md` (ii)), the primitive-type axioms, and
nothing else (no `Il2_heap`: the tree evaluator's table is a Rocq
`PositiveMap`; no quoter/denoter).  Re-run B2's benchmarks on the verified
build.  *Estimate:* 1–1.5 days.  Depends on E1.

**WP-E3 (optional) `DeepNormalizationIn` from `SN`.**  Well-founded
induction on `red1a` plus progress of Rocq4All's normalizer
(`PCUICCertifiedNormalizationFuel.v:78`).  Research-shaped; only if the
user wants one assumption.  *Estimate:* unknown (≥ 1 week).

**WP-E4 (conditional) The session.**  If B2 shows the per-call front end
dominating: thread il2's session (`TransSession.v`, `TransEndSession.v`
theorems `plazy_lazy_s_*`) as a state through the driver's block or as a
memo table in the extracted driver with a verified refinement.  *Estimate:*
3–4 days.

### Phase V — the VM (coarse; after M2 and after the user reads B2's numbers)

- **WP-V0** VM core move (A3, 136 files, 61.6k lines, `-R il2 IL2`; expect
  it to compile as A1 did) and FixRel in the compiler (`Compile*.v`: a
  blocked component compiles to code that never dispatches on its
  argument) with `Layer2*`/`Refine*` adapted — 2–3 runs.
- **WP-V1** VM front end on `Ast.term` (shares B1's tables), strict
  readback, the fragment predicate `vm_fragment` ⊇ `vm_core` of the spec,
  and the comparison: decide (user) whether η/irrelevance enter the value
  comparison or the fragment excludes them (Q6) — 2 runs.
- **WP-V2** ETC on Rocq4All's typing (`ErasedTyped.erase_typed_conv`,
  1285 lines + `ErasedEq` 1160 + `ErasedTrans*` 950 in il2, against
  `cumulSpec0`; unique typing should shorten the inversions) — 2–3 runs.
- **WP-V3** V4 completeness on the fragment (new): on `vm_core` inputs the
  strict readbacks of convertible terms are `eqE`-equal — needs confluence-
  or normal-form-uniqueness on the fragment (Rocq4All has deep-normal-form
  uniqueness, `PCUICDeepNormalDeterminism.v`; relate strict readbacks to
  deep normal forms on the fragment) — 2–3 runs; the riskiest VM item.
- **WP-V4** `Module VMEngineImpl : VM_ENGINE`; the driver's `VMcast` route;
  extraction with the C byterun and il2's `to_c`/`of_c`/`rerun` trusted
  items (`TRUSTED.md` (viii)); a differential test against stock `vm_conv`
  in the checker's test suite — 2 runs.

### Critical path and parallelism

```
day 0  ──┬─ A1 ─▶ A2a ─▶ A2b ─────────────▶ D3 ─┐
         ├─ B1 (after A1) ─▶ B2 [M1] ─▶ D2 ─────┤
         ├─ C1 ─────────────────────▶ D1 ───────┼─▶ D4 [M2] ─▶ E1 ─▶ E2
         └─ C2a ─▶ C2b ─▶ C3 ───────────────────┘
```

Critical path: **C2 → C3 → D4 → E1** (the typed origin lemma; estimate
3–5 days of agent work, review included).  Four worktrees can run from
day 0: A (core), B (code), C1, C2.  Lazy total: 14 WPs, ≈ 22–28 agent-days
plus reviews; M1 (measured prototype) at about day 4–5 of wall time.

---

## 6. The early milestone (WP-B2) — what it must answer

1. Speedup of the engine driver over the current driver on the same
   extracted code, per row, and the split front end / run / readback.
2. Whether the per-call front end (tables + δ closure of the constants'
   bodies, rebuilt at every `reduce` call) dominates: decides WP-E4.
3. Whether keeping the thunks' ghost data (code + environment) for the
   weak-head readback costs memory (`Gc.allocated_bytes`, max RSS per row).
4. Verdict agreement between the two drivers on every row, including the
   undecided pair (both `None`) and a non-convertible pair.
5. A sanity point against Rocq4All's published PCUIC numbers
   (`safechecker/benchmarks/README.md`: application congruence 0.027 /
   0.003 / 0.009 s at 8 / 16 / 32; guarded fixpoint arguments 0.166 /
   0.100 / 0.748 s), run here inside Rocq.

---

## 7. Review checklist for the Fable reviewer (every WP)

- Build: `opam exec --switch=plazy-dev -- make lazy` (and `make
  safechecker` for E-phase WPs) from a clean `make -C lazy clean`.
- `grep -n "Admitted\|admit\." lazy/theories/*.v lazy/il2/*.v
  safechecker/theories/TemplateConversionEngine*.v` is empty; `grep -n
  "^Axiom\|^Parameter"` outside `EngineSpec.v` is empty.
- `Print Assumptions` of the WP's named theorems matches the WP's
  expectation (moved core: closed; Rocq4All-facing: ⊆ the driver set).
- Statements of the named theorems are verbatim what the WP lists
  (copy them into the packet); `EngineSpec.v` unchanged unless the WP says
  otherwise.
- For A-phase: `diff -r proof-lazy-vm-compute/il2/theories lazy/il2`
  shows only the listed deltas.
- For B2: the harness times the same extracted driver code on both sides.

---

## 8. Risks and open questions for the user

**Q1 (blocks A2).  FixRel.**  Rocq4All's `cumul_fix` (`PCUICCumulativitySpec.v:
1167-1184`) blocks fix unfolding on an irrelevant recursive argument;
Rocq's kernel reduction has no such rule (I could not find a kernel check
that forbids relevant fixpoints on SProp arguments; `kernel/inductive.ml`
only pins an irrelevant fix's return sort, `:1858`).  The port adds the
premise to the IL calculus and the tree evaluator (≈ 70 proof sites in
10 files, WP-A2), so the ported core diverges from il2 in one rule.
Alternative: encode blocked fixpoints inertly in the front end, which
fails for mixed mutual blocks and would add a syntactic premise to L1/L3.
Recommendation: FixRel.  Confirm.

**Q2.  Cofixpoints.**  No `Icofix` in the IL (84 files match `Ifix`);
cofixpoints are inert encodings and the cofix-under-proj step is the
driver wrapper's (as it is today).  Confirm the wrapper may keep this one
step besides the singleton (it is a syntactic substitution, origin
`cumul_cofix_proj`, not a reducer).

**Q3.  `pinvert`.**  Carried through the IL by an encoding in the front
end (WP-B1 chooses between two); the IL is not changed.  Confirm.

**Q4.  Two normalization assumptions in v1.**  `SN` (engines) and
`DeepNormalizationIn` (the driver's completeness proofs).  Deriving the
second from the first is WP-E3, optional and open-ended.  Confirm v1 keeps
both.

**Q5.  Sharing across driver calls.**  v1's `reduce` is pure; each call
rebuilds tables and re-evaluates arguments that the previous call left as
code.  B2 measures it; E4 (session) is the remedy.  The deeper remedy — a
value-level interface where the driver compares machine values — is il2's
goal C (`il2/DESIGN.md` §43, architecture B, measured at 0.48–1.18x of
Rocq's kernel on whole libraries) and is out of scope here; say if it
should instead be the target.

**Q6.  VM completeness.**  V4 forces either η and proof irrelevance in the
VM's value comparison (il2's `eqE` has neither) or a fragment that excludes
them (`vm_core` in the spec: closed first-order computation, all binders
relevant, no cofix, no primitives, environment restricted likewise —
`vm_core_env` is too strong for a real Stdlib environment and should be
relaxed to the δ closure of the pair).  Decide the fragment before WP-V1.

**Q7.  Driver termination** stays with Rocq4All's owners
(`progress.md` §6-8); the engine removes weak-head reduction from the
mutual recursion (L3 is total), which should simplify their measure.  The
engine driver is a *new* block; their old block is untouched.

**Q8.  Toolchain drift.**  Rocq4All tracks Rocq master (`rw` tactic,
`CONVERSION_PLAN.md:961`); il2's core compiled on today's dev without
edits, but every rebase of Rocq4All may break the moved core in ways il2
(on 9.2) never sees.  The port owns those fixes.

**Q9.  Prototype inputs.**  Quoting real definitions needs the
`template-rocq` plugin (built here, `make -C template-rocq`); large
environments extracted as OCaml data are slow to compile but work for
benchmark sizes.  If the user has a corpus in mind (il2's `Bench.v` rows,
BB5, Equations' `gcd`), name it before B2.

---

## 9. Probe results (verified, 2026-10-20, switch `plazy-dev`)

1. **il2's whnf core compiles unchanged on Rocq dev against Rocq4All.**
   The 27 A1 files copied to `lazy/il2/`, `_RocqProject` = `-R il2 IL2 -R
   ../utils/theories MetaRocq.Utils -R ../common/theories MetaRocq.Common`,
   `rocq makefile` + `make -j16 -k`: **26/27 `.vo`**, 36 s wall (13:50:07 →
   13:50:43), 38 warnings, no error in any il2 file; the one failure is
   `ILLazyTermInst.v:13` requiring `ILLazyMono`, a B1 file I had not copied
   (its core half moves in A1).  Nothing was edited.  Log:
   scratchpad `probe-core.log`.  (The files were removed again before this
   commit; A1 redoes the copy.)
2. **The driver extracts.**  `Separate Extraction infer_template_conversion
   isconv_template_direct …` on `plazy-dev`: 86 OCaml modules in 4 s,
   `TemplateConversion.ml` 2,813 lines (scratchpad `extrprobe/`).  So the
   prototype's OCaml harness has no toolchain obstacle.
3. **`Ast.term` coverage**: §2.3 (read, not run).
4. **The spec type-checks against the real vocabulary** through the
   build (`make lazy`): `red1a` (29 rules), `SN`, `whne_s`/`whnf_s`,
   `LAZY_ENGINE`, `VM_ENGINE` with `vm_core_term`/`vm_core_env`.
5. **Build seeding**: `.vo` files copied from `../Rocq4All-dev` (same
   commit) are byte-identical to ones rebuilt here (md5 of `PCUICAst.vo`,
   `PCUICDeepNormal.vo`, `utils.vo`), so executors may seed their
   worktrees the same way (`rsync` the `.vo/.vos/.vok/.glob/.aux`, then
   `touch` them, then `configure.sh local`); note that `configure.sh`
   runs `make mrproper` and a later `make` may still rebuild `utils`/
   `common` (it did here once, 5 min); `safechecker` stays consistent
   because the rebuild is deterministic.

---

## WP-C2 notes

Run 1 (branch `lp-C2`).  File `lazy/theories/OriginTyped.v` (in
`lazy/_RocqProject.in`), builds with `opam exec --switch=plazy-dev -- make
lazy`; no `Admitted`, no `admit`, no `Axiom`.

**Proved.**  `red1a_rect_nested` (a recursor for `red1a` giving the
induction hypothesis under every `OnOne2`), one lemma per rule (`*_sound`,
motive `red1a_sound Γ t u := forall A, typing Σ Γ t A -> cumulSpec0 typing
Σ Γ Conv t u A`), and

```
Theorem red1a_cumul_open (hguard : guard_red1a_stable) (hopen : red1a_open_cases) Γ t u A :
  typing Σ Γ t A -> red1a Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A.
```
in `Section OriginTyped` (`wfΣ : wf Σ`, `hInj : Property1 Σ`).  `Print
Assumptions red1a_cumul_open`: the primitive-type axioms,
`ProofIrrelevance.proof_irrelevance`, `guard_checking`,
`guard_checking_correct` (= the driver set).

**Rules covered: 26 of 29.**  Heads (8): `ra_beta`, `ra_zeta`, `ra_rel`,
`ra_delta`, `ra_iota` (instance premise from `property1_ind_injective`,
`iota_instance_agreement`), `ra_fix`, `ra_cofix_proj`, `ra_proj`
(`projection_instance_agreement`, `projected_field_retyping`).
Congruences (18): `ra_prod_l/r`, `ra_lam_l/r`, `ra_let_d/ty/b`,
`ra_app_l/r`, `ra_ind_arg`, `ra_construct_arg`, `ra_case_ind`,
`ra_case_ret`, `ra_case_scr`, `ra_case_br`, `ra_proj_c`, `ra_fix_body`,
`ra_cofix_body`.  **Open (3): `ra_case_par`, `ra_fix_ty`, `ra_cofix_ty`**,
the three components of `red1a_open_cases`, stated exactly as the
recursor hands them over.

**Deviation (unavoidable): the guard hypothesis.**  `cumul_Fix`/`cumul_CoFix`
carry the RIGHT block's `fix_guard Σ Γ mfix'`.  The guard is an abstract
predicate (`PCUICCumulativitySpec.GuardChecker`) and `GuardCheckerCorrect`
(`pcuic/theories/PCUICGuardCondition.v:29-80`) has no reduction-stability
field: `guard_red1` was dropped with the legacy `red1` (comment at `:24-27`).
So no proof of the four (co)fixpoint congruences exists without a
hypothesis; the theorem takes

```
Definition guard_red1a_stable : Prop := forall Γ mfix mfix' idx,
  (red1a Σ Γ (tFix mfix idx) (tFix mfix' idx) -> fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix') /\
  (red1a Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx) -> cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix').
```
The final statement will therefore be `red1a_cumul : wf Σ -> Property1 Σ ->
guard_red1a_stable Σ -> typing Σ Γ t A -> red1a Σ Γ t u -> cumulSpec0 …`.
Decision for the user: keep it as a hypothesis (carried by C3/L3), or
restore a `guard_red1`-style field in `GuardCheckerCorrect` (an axiom
change in pcuic, stated with `cumulSpec0` or a pcuic-level one-step
relation, since pcuic cannot mention `red1a`).

**Other deviations.**  (i) `OriginTyped.v` copies 13 PCUIC-level definitions and lemmas
verbatim from `safechecker/theories/PCUICConversionCongruence.v`
(`it_mkLambda_or_LetIn_conv` … `case_branch_type_conv`, `all2i_declared`;
section `CopiedFromConversionCongruence`), because `lazy/` is built before
`safechecker/`.  A cleaner home for them is pcuic; moving them is outside
this WP.  (ii) `EngineSpec` is `Require`d, not `Import`ed: its constructor
`wf_sort` (of `whnf_s`) shadows `PCUICTyping.wf_sort`; the file uses
`Abbreviation red1a := EngineSpec.red1a`.

**Plan for run 2.**
1. `ra_fix_ty`/`ra_cofix_ty` (one lemma for both blocks, like
   `body_step_typing`): the reduced type is typed by `cumul_typing` of the
   IH at `tSort dsort`; the contexts `Γ ,,, fix_context mfix` and
   `Γ ,,, fix_context mfix'` are related by `recursive_contexts_conv_gen`
   (`safechecker/theories/PCUICConversionCongruence.v:859`, copy it with
   `def_body_moved`'s argument `:928-960`): each body is moved by
   `context_cumulativity_typing` and retyped by `weakening_cumulSpec0_0` +
   `type_Cumul`; `cumul_mfixpoint` compares the changed type by the IH and
   every body by reflexivity in the left context.  New: `wf_fixpoint` and
   `wf_cofixpoint` are stable under a `red1a` step of one `dtype`
   (`check_one_fix` reads the `rarg`-th assumption of
   `smash_context [] (decompose_prod_assum [] ty).1`, `check_one_cofix`
   the conclusion; a step in the spine is a congruence, which keeps the
   decomposition, or a ζ step at a spine let, which commutes with
   `smash_context`; an assumption type that is a `tInd` node stays one).
   This lemma is the bulk (upstream MetaRocq had it as
   `wf_fixpoint_red1_type` in `PCUICSR`).
2. `ra_case_par`: build the right node's data and conclude with
   `case_comparison_step` (`pcuic/theories/PCUICAnnotatedBeta.v:440`) as
   `case_ind_sound` does.  New pieces: the argument walk of the right
   parameters by the `tInd` trick of `case_ind_sound`; `wf_predicate` (the
   parameter list keeps its length); the predicate context
   `case_predicate_context … p'` and `cumul_ctx` both ways between it and
   the left one (the parameters are substituted into the declared
   telescope: substitution congruence `typing_subst_congr_list2` /
   `substitution_cumulSpec0`, as in `case_branch_type_params_conv`,
   `PCUICConversionCongruence.v:1640`); the return retyped there by
   `context_cumulativity_typing`; each branch retyped in its new branch
   context (`case_branch_context` reads the parameters) at its new branch
   type, i.e. subject reduction of `case_branch_typing` along a parameter
   step — the hypotheses `ccb`/`ccp`/`hsub`/`hsortedR` of
   `case_branch_type_params_conv` are exactly what has to be produced, and
   `safechecker/theories/PCUICCaseParameters.v` has the parameter
   substitution lemmas for branch contexts.  Largest of the three.
3. `red1a_cumul` as `red1a_cumul_open hguard (hpar, hfixty, hcofixty)`;
   packet `lazy/gates/WP-C2.md`.

### WP-C2 run 2

Proved additionally: `ra_fix_ty`, `ra_cofix_ty` (`type_step_typing`; the
static checks `check_one_fix`/`check_one_cofix` are stable under a `red1a`
step of a type: `check_one_fix_red1a`, `check_one_cofix_red1a`).  The guard
hypothesis is gone: by the user's decision `GuardCheckerCorrect` gains the
field `guard_red1` over the pcuic relation `red1_guard`
(`pcuic/theories/PCUICGuardCondition.v`), into which `red1a` embeds
(`red1a_red1_guard`, `guard_red1a_stable_holds`).  Theorem now:
`red1a_cumul_but_case_par wfΣ hInj (hopen : red1a_open_cases)`, where
`red1a_open_cases` is exactly the `ra_case_par` case.  Remaining: that one
rule; plan in `lazy/gates/WP-C2.md` ("Why `ra_case_par` is still open").

## 10. User decisions (2026-10-20)

- **Q1 FixRel: yes.** Rocq4All's SProp is modelled after Lean, not Rocq; not unfolding a fixpoint on an irrelevant recursive argument is intended. Add the relevance premise to the IL calculus and the tree evaluator (WP-A2a/A2b).
- **Q9 corpus: Rocq4All's own benchmark families plus il2's `Bench.v` rows**, so B2's numbers compare against both the current driver and Rocq's `lazy`.
- **Q6 VM completeness: option (a).** η and proof irrelevance go into the VM's value comparison and are proved, as in Rocq's `vm_conv`; the fragment is not restricted to `vm_core`.
- **Q2–Q5, Q7, Q8: as recommended.** Cofixpoints are inert, with cofix-under-proj in the driver wrapper. `pinvert` uses a front-end encoding. v1 keeps both `SN` and `DeepNormalizationIn`. `reduce` is pure in v1 (session in E4 if B2 shows the need; value-level interface out of scope). Driver termination stays with Rocq4All's owners. The port owns dev-drift fixes.

---

## WP-A1 notes

- **The split of `ILLazyMono.v`.**  The core half kept in `lazy/il2` is
  il2's §1-7, §10 and §11 (the order, `eval_mono` … `tlink_mono`,
  `tle_tdec*`, `eval_mono_loose_false`), not only `:533-550`.  Of the
  rest, only §9 (`plazy_lazy_tree_mono`, `plazy_lazy_mono_tree`, the
  pipeline) is WP-B1's to restate; §8 (`trb_mono` and its companions) is
  monotonicity of the force-mode readback `trb`, class A2-defer like
  `ILLazyReadback` itself, so it is not carried anywhere.  WP-B1/D3
  states `trbw`'s monotonicity afresh if the engine needs it.
- **Dropped:** `ILReadback`, `ILLazyReadback` (no moved file imports them
  after the split).  25 files are byte-identical to il2's.
- **Moved but outside the closure of the lazy theorems.**  The `From IL2
  Require` closure of `ILLazySound`, `ILLazyTerm`, `ILLazyTermInst` and
  the core `ILLazyMono` is 18 files.  Eight moved A1 files are not in it:
  `ILAcyc`, `ILAcycBase`, `ILGlobals`, `ILRunEnd`, `ILSim`, `ILSimRows`,
  `ILStepHeap`, `ILStrong` (5,926 lines; heap-machine theory).  They are
  kept because §3/§5 list them and WP-A2a names `ILStrong`; but under
  FixRel they need adapting too (`Ifix`/`ih_fix`/`iis_constructor`
  matches: `ILStrong` 8, `ILSimRows` 7, `ILAcyc` 4).  Dropping them would
  shrink WP-A2a's surface; the planner should decide before A2a.
- **`.gitignore`** gets `/lazy/_RocqProject` (generated by `lazy/Makefile`,
  was untracked-but-not-ignored after step 0).
- **Build seeding:** after the `rsync`, `touch` every seeded product with
  one timestamp before `configure.sh` (as §9.5 says); without it `make`
  rebuilt from `utils` (the checkout's `.v` files are newer).

## WP-A1 review outcome (Fable reviewer, APPROVE)

- **Drop the eight files outside the lazy closure.** These are ILAcyc, ILAcycBase, ILGlobals, ILRunEnd, ILSim, ILSimRows, ILStepHeap and ILStrong. WP-A2a's first commit removes them from `lazy/il2/` and `_RocqProject.in`. ILStrong is struck from A2a's file list. A2a's surface is the 18-file closure only. Phase V re-copies them from il2 and adapts them to FixRel together with the heap machine.
- **D3 gains `trbw_mono`:** `trbw v = Some u -> tle v v' -> trbw v' = Some u`, including the thunk/env case. D4's `reduce_mono` needs it, and il2's ILLazyMono §8 (`trb_mono`, `R_*` relations, il2 `ILLazyMono.v:619-820`) is the template.
- Optional: `-arg -w -arg -register-all` in `lazy/_RocqProject.in` for quiet builds.

## WP-B1 notes

- **Q3 `pinvert`: encoding (a), split by the instance entry.**  The
  indices are appended to the IL parameter list, but the readback splits
  by the case's instance table entry `(puinst, option_map length
  pinvert)`, not at `ci_npar_i`: this tells `None` from `Some []` (the
  driver's neutral comparison branches on it; quoted ordinary matches
  carry `None`) and does not trust `ci_npar = #|pparams|` on untyped
  input.  The branch let-bodies refer to the parameters behind the `m`
  indices (`LazyFront.lz_param_rels`), since `ictx_subst` substitutes
  `List.rev (pparams ++ indices)`.  Encoding (b) (indices in the predicate)
  was rejected: it needs the indices lifted under `#|pcontext|` binders,
  which is not structural recursion on the input.
- **Branch let-bodies from `cstr_args`** are the driver's
  `template_fields_context` at the parameters as de Bruijn indices, the
  instance substituted at translation time (il2's `mono_br`/`transO`
  disappear).  They are not subterms of the input, so the leaves and the
  translation carry a level, run at `S #|Σ|`; level 0 declines.  A case is
  also frozen when its inductive is undeclared or a context cannot be
  built (untyped input only).
- **Weak-head readback and partial applications.**  `trbw` decodes a
  `Tpap` of a λ-nest (or of a fixpoint unfolded on a constructor) as the
  remaining binders with the arguments bound, not as `tdec`'s application
  (a β-redex or fix redex, not `whnf_s`).  WP-D3's soundness statement is
  therefore `tdec v T -> trbw v = Some u -> ired T u` under `twf v` (via
  `pap_ok`), not `tdec v u`; `trbw_mono` is unaffected.
- **δ closure**: depth-first search numbering atoms in post-order (il2
  sorts by C28's key); `glob_below` is checked as il2 does, on
  `lp_gcode`, with `lp_glob := strip ∘ lp_gcode`.  The step bound is a
  positive (`2^30`, halving recursion with early exit).  Constants are
  looked up linearly per visited atom (no per-call `EnvMap` of Σ); B2
  measures the front end's share.
- **For A2a (FixRel)**: `fd_type` is the translated `dtype` with the same
  `aname`s, casts stripped, no laziness marker on the `Iprod`/`Ilet`
  spine.  Open point: on a non-syntactic telescope (a `dtype` that is a
  constant unfolding to a product) the driver answers `None`; the IL rule
  must do something there (block or look through δ), and L1's `whnf_s`
  must have the matching case.  Not decided here.
- **Tests**: 39 examples (the plan said 30 lines); the driver's tests that
  use `tVar "unknown"` are not mirrored, since `tVar` is declined.
- **Extraction smoke test** (scratch, not committed): `Separate
  Extraction reduce` builds and runs with `ocamlfind ocamlopt` once the
  three primitive types are realised; the `Tthunk` ghost must be kept.
- **Guard (WP-C2, user, 2026-10-20):** option (b). A guard-preservation field (cf. upstream `guard_red1`) is added to `GuardCheckerCorrect` (pcuic/theories/PCUICGuardCondition.v), stated over a pcuic-level relation. `guard_red1a_stable` is derived from it in lazy/, so the engine theorems carry no extra guard hypothesis. Another agent working on guard conditions in Rocq4All integrates the field on their side; WP-C2's packet carries the exact diff for them.

---

## WP-C1 notes

(Executor's record of where WP-C1 departs from §5's text; packet:
`lazy/gates/WP-C1.md`.)

1. **`origin_syntactic` needs a hypothesis; the plan's statement is false
   without one.**  `trans` drops three pieces of data that `red1a` reads,
   so a `red1t` step of `trans t` need not lift when `t` is untyped:
   - ι: `iota_red` substitutes the let-bound fields of the branch's OWN
     `bcontext`; the erasure keeps only names, so `red1t` (like the driver
     and the engine) takes the fields from the declaration's `cstr_args`.
     Counterexample: a branch whose annotated context binds `x := 1` where
     the constructor declares `x := 0`;
   - ι and projection: the erasure merges an applied saturated constructor
     node `tApp (tConstruct i k u args) a` into the spine
     `mkApps (tConstruct i k u) (args ++ [a])`, which `red1t` contracts and
     `ra_iota`/`ra_proj` (which want a `tConstruct` node) do not;
   - fix: `ra_fix` reads `isSortRel aa_sdom Relevant` off the annotation,
     `red1t` reads `template_fix_relevance` off the declared type (§5 C1's
     reviewer note anticipated this one).
   Minimal sound choice: a hereditary syntactic predicate
   `origin_ready Σ t` (OriginSyntactic.v) collecting exactly these three
   facts (`construct_head f = false` at application nodes,
   `case_shape_ready`, `fix_spine_ready`), each a consequence of typing.
   Not proved here: `typing Σ Γ t A -> origin_ready Σ t` — it belongs with
   C3, which iterates the origin lemma along typed reductions and must add
   it (by induction on `typing`; the fix part needs `wf`/`Property1` via
   `fix_argument_binder`, `safechecker/theories/PCUICFixArgumentRelevance.v`,
   which `lazy` cannot import, see 3).  `acc_red1t`'s statement is unchanged.
2. **`red1t` is `Type`-valued**, like `red1a`: the theorem returns a `∑`,
   which cannot be eliminated from a `Prop` derivation.  C3's `Acc` uses
   `∥ red1t … ∥`, as `SN` does for `red1a`.
3. **Build order: `lazy` is built before `safechecker` and cannot import
   it**, so the translation lemmas (`trans_lift`/`trans_subst`/
   `trans_subst_instance`, context and fixpoint lemmas) and the driver's
   context helpers are copied with prefix `tred_` (TemplateRed.v,
   OriginSyntactic.v; sources cited at each copy).  C2/C3 will hit the same
   wall for every safechecker lemma they reuse; the alternative is to build
   `lazy` after `safechecker` and move `TemplateConversionEngine*.v` into
   `lazy/`, which is the user's call.
4. **One deliberate difference from the driver's `template_fields_context`**:
   `tred_branch_context` substitutes the block's inductives back at the
   declaration's ABSTRACT instance and instantiates afterwards, so the
   restoration is exact without `consistent_instance_ext`.  The lazy
   front end (B1) should compute branch fields the same way, or D1 must
   prove the two agree on consistent instances.
5. **List positions** are `l1 ++ a :: l2` instead of `OnOne2`, so `red1t`
   is non-nested and its generated eliminator suffices.  `rt_app_r` images
   three `red1a` rules (`ra_app_r`, `ra_ind_arg`, `ra_construct_arg`); every
   other `red1t` rule images exactly one (table at the end of TemplateRed.v).
6. **Side conditions** of `rt_iota` are those of `ra_iota` plus one:
   `nth_error ind_ctors c = Some cd` (needed to read the fields; holds on
   typed terms by `wf_branches`).  The arity premise is
   `ci_npar <= #|args|` together with the field values being defined, which
   is `ra_iota`'s `#|args| = ci_npar + context_assumptions bcontext` under
   the correspondence.  Binder contexts of `red1t` are computed from the
   declarations; the proof needs them to agree with `red1a`'s only on let
   bodies (`bodies_agree`), and they agree exactly except for the type of a
   case predicate's self binder.

## WP-C1 review outcome (Fable reviewer, APPROVE WITH CHANGES; merged)

- **Change 1, WP-C3(0):** `origin_ready_of_typing : wf Σ -> Property1 Σ -> typing Σ Γ t A -> origin_ready Σ t` becomes an explicit C3 deliverable with its own acceptance line, by induction on typing. It needs `case_branch_typing`'s `eq_context_upto_names`, `typing_unique` + `property1_ind_not_prod`, and `fix_argument_binder` (safechecker/PCUICFixArgumentRelevance.v:230). C3 is re-estimated at 2.5–3 days. No new hypothesis leaks: SN and C3 already assume wf and Property1.
- **Change 2, for B1/D1:**
  - (i) B1's front end computes branch contexts with `tred_branch_context`, predicate contexts with `tred_predicate_context` and fix relevance with `tred_fix_relevance`, importing TemplateRed.v, so D1 gets red1t's premises definitionally. Otherwise D1 must prove `tred_branch_context` = the driver's `template_fields_context`.
  - (ii) D1's `red1_trans` takes D2's `front_ok` as a hypothesis, because `rt_case_ret` needs `pcontext ≠ []` and parameter values that materialize.
  - (iii) `rt_rel` has no IL counterpart except via hypothesis atoms.
  - (iv) `red1t` is Type-valued, so C3's `Acc` squashes.
- **Change 3:** `red1t` has 27 rules imaging `red1a`'s 29 (`rt_app_r` images `ra_app_r`/`ra_ind_arg`/`ra_construct_arg`).
- **Build order changed (reviewer's option b, adopted):** `lazy/` now builds AFTER `safechecker` (Makefile `lazy: safechecker`; `LAZY_DEPS` and `lazy/_RocqProject.in` get `-R ../safechecker/theories MetaRocq.SafeChecker`; `SAFECHECKER_DEPS` no longer mentions Lazy). The engine-parameterised driver block (B2a/E1) takes `reduce` as a Section variable and stays in safechecker, while its instantiation and all engine proofs live in lazy/. Follow-up (with C3): OriginSyntactic and OriginTyped drop their copied safechecker lemmas and import them instead. `tred_*` stay as red1t's own definitions.

## WP-B1 review outcome (Fable reviewer, APPROVE WITH CHANGES)

- **Spec change (adopted):** EngineSpec's `whne_s`/`whnf_s` gains a clause for `tProj p (mkApps (tCoFix …) args)`, the driver's head, parallel to the irrelevant-case clause. This keeps Q2 as decided: the cofix-under-proj step stays in the driver wrapper, and L1 holds for the engine's own answer.
- **B1 fix-up:** `lz_fields_context` adopts C1's `tred_branch_context` text (restore at the abstract instance, then `subst_instance`), importing TemplateRed.v, so D1 gets `lz_fields_context = tred_branch_context` by reflexivity. A2a's `rel_ok_binder` comment ("B1 declines such fixpoints") is wrong: B1 translates every `tFix`; fix the comment.
- **Non-telescope fix type: block** [SUPERSEDED by WP-D3: decline (untypable), see "WP-D3 notes"] (A2a's `rel_ok_binder None = false`). Typed fixpoints always have a syntactic telescope (`wf_fixpoint`, PCUICCumulativitySpec.v:555-586), so L1 and L3 are vacuous there. No front-end normalisation, no decline.
- **D3:** `twf v -> tdec v T -> trbw v = Some u -> ired T u` is provable. After A2a, `pap_ok` also carries `fix_rel_ok`. D3 needs il2's IL substitution-composition lemmas.
- **B2 hot spots:** per call, the closure visits every reachable constant, translates all δ bodies and links all slots, even unforced ones. `case_view` runs twice per case node. `lz_lookup` is linear.

## Scope stop (user, 2026-10-20)

Run the lazy WPs up to and including E1. **PAUSE before E2 (extraction):** E2 was already done by another agent in Rocq4All, so it gets reconciled with the user before any extraction WP starts. The VM phase does not start. After E1, merge the reviewed WPs into `lazy-port` and bring it up to date with `origin/fully-annotated-syntax`. The user pushes.
## WP-A2a notes

- **First commit** drops the eight files outside the lazy closure
  (`ILAcyc ILAcycBase ILGlobals ILRunEnd ILSim ILSimRows ILStepHeap
  ILStrong`) from `lazy/il2/` and `lazy/_RocqProject.in`, as the WP-A1
  review asked, and passes `-arg -w -arg -register-all`
  (`COQMF_OTHERFLAGS = '-w' '-register-all'` in the generated
  `Makefile.rocq.conf`).  The remaining noise is the deprecated
  `Notation`-for-abbreviation warning (11 sites, untouched il2 text).
- **The rule** (`ILRed.v`, before `Section Calc`):
  `itele_binder k t` walks the IL type as `template_telescope_binder`
  does (`Iprod na _ B`: binder `k` is `na` at `k = 0`, else recurse into
  `B`; `Ilet`: recurse into the body; anything else `None`), with one
  addition: `Ithunk`/`Iforce` are transparent (the Template side has no
  markers; it makes the reading `strip`-invariant).
  `rel_ok_binder : option aname -> bool` (`Some na` ↦ `binder_relevance na
  = Relevant`, `None` ↦ `false`) is **the single definition deciding the
  non-telescope case**; `fd_rel_ok d := rel_ok_binder (itele_binder
  (fd_rarg d) (fd_type d))`; `fix_rel_ok mfix i` = `fd_rel_ok` of the
  `i`-th component (`false` out of range).
  New premise `fix_rel_ok mfix i = true` on `ih_fix` (second premise,
  after `f_fix F = true`); `redex_head`'s fix clause is `f_fix F &&
  fix_rel_ok mfix i && …`.  No other rule changed.
- **The machine** (`ILLazyMachine.v`): `enter_fix`'s test `f_fix F &&
  Nat.ltb r …` and `grabrec`'s `f_fix F && Nat.ltb r … && …` become `f_fix
  F && fd_rel_ok d && …`: a component with an irrelevant (or not found)
  recursive binder is entered exactly as with fix off — its recursive
  argument is not forced, `grabrec` returns the pap (too few arguments) or
  `Taccu (TAfix recarg (Tpap fn prefix true)) rest`.  No new value shape.
  The heap machine (`ILMachine.v`'s `OPgrabrec` rows) is **not** changed:
  nothing in the 18-file closure relates it to `cred`; Phase V adapts it
  together with the dropped heap-machine files.
- **How relevance reaches the IL** (for WP-B1 and the reviewer): through
  the type already in `Ifix`'s components, no new field and no table.
  WP-B1's front end translates `dtype` with `tProd na A B ↦ Iprod na …`
  and `tLetIn ↦ Ilet` keeping the `aname` (binder name and relevance),
  casts stripped, no laziness marker on that spine; so on B1's output
  `itele_binder (rarg d) (trans (dtype d))` is
  `template_telescope_binder (rarg d) (dtype d)` and `fd_rel_ok` is
  `template_fix_relevance … = Some Relevant` (except where the driver's
  type contains a `tCast` on the spine, which B1 strips: the IL may then
  find a binder where the driver returns `None`).  B1 translates every
  `tFix`; the IL **blocks** the (untypable) non-telescope case.  If the review decides
  otherwise (e.g. look through δ), only `rel_ok_binder None` moves, plus
  the two proofs that use its value (`fd_rel_ok_dsubst`,
  `fd_rel_ok_dsubst_eq`, `ILRed.v`) — and a look-through-δ rule cannot be
  a value of `rel_ok_binder` alone, since the walk would need the δ table.
  L1's `whnf_s` (spec `ws_fix_*`) has no "type not a telescope" case; on
  typed terms that case must then be excluded by the front end (as B1
  does) or added to the spec.
- **Code vs decoding.**  The machine reads `fd_rel_ok` off the code, the
  calculus off the decoding `isubst es 0 (strip ty)`.  `fd_rel_ok_dsubst`
  (code `true` ⇒ decoding `true`; uses `rel_ok_binder None = false`) is
  what soundness needs (`ILStepCalc.fix_rel_dec`, used by `fix_red`).
  The converse, needed by WP-D3's head-normality ("a blocked fix decodes
  to a `redex_head = false` term"), is `fd_rel_ok_dsubst_eq`, under
  `itele_binder (fd_rarg d) (fd_type d) <> None` — a free index of the
  type substituted by a product can turn `None` into `Some`; B1's
  decline of non-telescope types gives the side condition.
- **Re-proved in `ILRed.v`:** `ihead_redex_head`, `cred_has_redex`,
  `inormal_no_cred` (statements unchanged), `ihead_iclosed` (hypothesis
  renaming).  `ILStepCalc.fix_red` gains the premise `fd_rel_ok d =
  true`.  `ILLazyInv`: `pap_ok`'s skip clause gains `fd_rel_ok d = true`
  (a skip pap is built only after an unfolding), `twa_fix`'s
  `(f_fix F = true -> tis_ctor r = false /\ is_thunk r = false)` becomes
  `(f_fix F = true -> fd_rel_ok d = true -> …)` (a blocked component's
  recursive argument is left unforced).  `ILLazyDecode`, `ILDecode`,
  `ILInv`, `ILStepLemmas` (heap machine) needed no change.
- **Deviation: the build is green without WP-A2b's five files.**  The
  plan's split cannot keep them compiling without A2b's proofs (the
  first break is `ILLazySound.enter_fix_S`, the unfolding equation of
  `enter_fix`, at `ILLazySound.v:383`).  `ILLazySound`, `ILLazyMono`,
  `ILLazyTermBase`, `ILLazyTerm`, `ILLazyTermInst` are commented out in
  `lazy/_RocqProject.in` (marked `# WP-A2b restores`), their text
  unchanged.  What WP-A2b has left, by site: the unfolding equations
  `enter_fix_S`/`grabrec_S` (`ILLazySound.v:383-405`) and
  `uenter_fix_S`/`ugrabrec_S` (`ILLazyTermBase.v:308-335`) restated with
  `fd_rel_ok d`; `ILLazySound` `:590-620` (the `pap_ok`/`twa_fix`
  premises of the grab/grabrec invariants), `:929-935` (`fix_red`'s new
  premise), `:952-958, 1029-1047` (the `destruct (f_fix F && …)` case
  splits); `ILLazyTerm` `:557, 943-955, 991-1029, 1093-1157`;
  `ILLazyMono` `:499-514` (the `destruct (f_fix F && _)` patterns) and
  §11's counterexample `cex_mfix` (`:687`), whose type `Irel 0` is now
  not a telescope, so the fixpoint is blocked and `cex_right` no longer
  reduces to `Tbot` — give it the type `Iprod cex_na (Irel 0) (Irel 0)`.

## WP-A2b notes

- **The A2a deviation is resolved.**  `ILLazySound`, `ILLazyMono`,
  `ILLazyTermBase`, `ILLazyTerm`, `ILLazyTermInst` are back in
  `lazy/_RocqProject.in`; `make -C lazy clean && make -j8 lazy` builds the
  18 closure files and `EngineSpec`.  Packet (A2a and A2b together):
  `lazy/gates/WP-A2.md` (renamed from `WP-A2a.md`).
- **Statements.**  `whnf_sound`, `eval_halts`, `eval_mono`, `whnf_mono`,
  `tlink_mono`, `eval_halts_c`, `halts_env_c` are unchanged in text and
  closed under the global context.  Changed, all by a FixRel premise or
  test only: the unfolding equations `enter_fix_S`/`grabrec_S`
  (`ILLazySound`) and `uenter_fix_S`/`ugrabrec_S` (`ILLazyTermBase`); the
  internal specifications `enter_fix_spec`, `grabrec_spec`,
  `fix_step_dec` (`ILLazySound`), `Henter`, `fix_step_ok` (`ILLazyTerm`).
- **`cex_mfix`** (`ILLazyMono` §11) has the type `Iprod cex_na (Irel 0)
  (Irel 0)`: the counterexample needs an unblocked fixpoint.
- **The site count** was smaller than §2.2's estimate (≈ 35 for A2b):
  4 equations, 5 internal specifications, ~15 proof-script lines.  No
  proof needed a new argument: every fired fix row already had `f_fix F
  = true` in hand, and `fd_rel_ok d = true` travels next to it to
  `ILStepCalc.fix_red`; the blocked rows are the fix-off rows.
- **Non-telescope case** stays isolated in `ILRed.rel_ok_binder None`;
  no A2b proof reads its value (only `fd_rel_ok_dsubst` and
  `fd_rel_ok_dsubst_eq` do, both in `ILRed.v`).
- **D3** (head normality of the result): the plan's A2b reviewer item
  ("the blocked-fix case of the decoding lemma produces a `redex_head =
  false` term") has no object here, since `whnf_sound` claims reduction,
  not normality.  D3 gets it from `twa_fix`'s premise (with fix on and
  `fd_rel_ok d`, the recursive argument is forced and not a constructor)
  and from `fd_rel_ok_dsubst_eq` (a blocked component decodes to a
  blocked one when its binder is found on the code).

## WP-A2 review outcome (Fable reviewer, APPROVE WITH CHANGES; merged with the comment fixes)

- FixRel is faithful: `itele_binder` = `template_telescope_binder` clause by clause on B1's output, `rarg` is 0-based on both sides, it is per-component in mutual blocks, and "blocked = fix-off" is right for `pap_ok` and `twa_fix`. The only divergence is a `tCast` on the type spine, which `trans` never emits.
- **For D3:** blocked-fix head normality via `fd_rel_ok_dsubst_eq` holds only under `itele_binder (fd_rarg d) (fd_type d) <> None` on the CODE. `twf` does not carry this. D3 adds it to a code invariant (e.g. `fix_tele_ok` in `ifix_ok`/`acode`), proved on B1's output from `wf_fixpoint` (`check_one_fix`: `decompose_prod_assum` + `smash_context`) and preserved by `itele_binder_isubst`. In the relevant-but-stuck case D3 also needs `twf r -> tis_ctor r = false -> is_thunk r = false -> tdec r tr -> iis_ctor_app tr = false`.
## WP-B1 fix-up

- `lazy-port` (`000f3022f`) merged into `lp-B1`.
- `LazyFront` now reads declarations through C1: `lz_lookup =
  tred_lookup`, `lz_inductive = tred_inductive`, `lz_fields_context`
  calls `tred_branch_context` (abstract-instance restoration, then
  `subst_instance`), with `lz_fields_context_eq` by reflexivity; the
  copied driver helpers are removed.  B1 does not need
  `tred_predicate_context` or `tred_fix_relevance`.
- `EngineSpec.whne_s` gains `ws_proj_cofix` (the only spec change).
- The reviewer's 23 edge cases are `lazy/theories/LazyEngineEdgeTests.v`;
  `rv_fix_const_type` pins pre-A2a behaviour, and A2a updates it.
### WP-C2 run 3

`ra_case_par` proved (`case_par_sound`), normalization-free;
`red1a_cumul` stated as in WP-C2 and proved; `Print Assumptions` = the
driver set.  After the merge of `lazy-port` (lazy after safechecker) the
copied safechecker helpers are imported instead.  Packet:
`lazy/gates/WP-C2.md`.

## WP-C2 fix-up

After review: `red1_guard` moved to its own file
`pcuic/theories/PCUICRed1Guard.v` (registered in `pcuic/_RocqProject.in`);
`PCUICGuardCondition.v` only imports it and adds the `guard_red1` field
(+ `fix_guard_red1`/`cofix_guard_red1`), so the `consistency` branch can take
the same one-field change (in `PCUICGuardCorrectSpec.v`).  Packet section
"For the guard-condition agent" rewritten: the field is a new proof
obligation for `structural_guard` on `consistency` (Fix/body case only).

## WP-C3 notes

(Executor's record; packet: `lazy/gates/WP-C3.md`.)

1. **C3(0) lives in its own file** `lazy/theories/OriginReady.v`;
   (i)–(iii) are in `lazy/theories/Normalization.v` as planned.
2. **(i) statement:** `acc_red1t` takes `translated : trans_global_decls
   Σ.1.(declarations) = Some decls` (Section variable, as in C1/EngineSpec)
   and squashes `red1t` (C1 review, Change 2 (iv)).  The ambient `wf Σ`,
   `Property1 Σ` are Section variables, `SN Σ` is the theorem's argument.
3. **(ii) `whnf_t` is a rule-by-rule erased copy of `whnf_s`**, not a "no
   red1t redex at the head" negation: D3 must produce a derivation.
   Choices that make D3's job easier: `wt_app` does not require a non-app
   head; `wt_fix_irrel` asks `tred_fix_relevance mfix idx <> Some Relevant`
   (covers the non-telescope `None` that the IL also blocks); `wt_fix_short`
   is stated with `Ast.mkApps`, so a bare `tFix` with a defined unfolding is
   covered.  `whne_t` includes the two driver heads (`wt_case_irrel`,
   `wt_proj_cofix`).  `whnf_s_origin` needs typing (applied saturated
   nodes; the irrelevant fix argument's sort).
4. **(iii) needs no typing.**
5. **EngineSpec:** the B1 review's `ws_proj_cofix` was cherry-picked from
   lp-B1 before lazy-port carried it; content identical to lazy-port's.
6. **Not done (C1 review follow-up "with C3"):** OriginSyntactic.v still
   carries its `tred_*` copies of safechecker translation lemmas; replacing
   them by imports is cosmetic and touches a reviewed file, left for a
   separate clean-up.

## WP-C3 review outcome (Fable reviewer, APPROVE; merged)

- `whnf_t` is faithful to `whnf_s` under `trans`, and `whnf_s_origin` is proved for every rule (typing refutes saturated ind/ctor heads). `acc_red1t` has the orientation of `SN` and il2's `sn_cred`.
- **For D4 (glue, ~15 lines, in Normalization.v):** `reds_origin : typing t A -> clos_refl_trans (∥red1t∥) (trans t) raw' -> ∥∑ u, trans u = raw' × cumulSpec0 Conv t u A × typing u A∥`, from `red1t_origin` + `red1a_cumul` + `cumul_Trans` (with `is_closed_context Γ` from `wf_local_closed_context (typing_wf_local h)`). L1 follows from it plus `whnf_s_origin`.
- **For D3/D4:** `whnf_t` is a derivation, not a negation. `redex_head = false` alone does not give `wt_case`/`wt_fix_stuck`/`wt_proj`: the forced scrutinee, recursive argument or projectee must be `whne_t`. Excluding λ/sort/prod/ind/cofix shapes there needs the origin's typing (from `reds_origin`) and a canonical-forms argument (a whnf of inductive type is a constructor application or neutral).
- **For E1:** `head_ready_of_whnf_s` needs no typing. The whnf_s → whnf ∨ driver-head split is on `ws_case_irrel`/`ws_proj_cofix` only.
- Deferred clean-up (tracked): OriginSyntactic.v's 8 `tred_*` copies of TemplateConversionTranslation's lift/subst lemmas.
## WP-D3 notes

(Executor's record; packet: `lazy/gates/WP-D3.md`.)

- **Delivered**: `trbw_mono` (with `trbws_mono`), `trbw_sound` (the B1
  review's `twf v -> tdec v T -> trbw v = Some u -> ired T u`, plus
  `iclosed 0 u`), IL head normality `trbw_hnf` (the neutral-spine predicate
  `ihnf`) with `trbw_head_normal` (`redex_head = false`) and the A2 review's
  `trbw_not_ctor`, `il_to_tterm_trans` and its stripped form
  `il_to_tterm_strip_trans` (via `strip_trans`), and the `whnf_t` transfer
  `ihnf_whnf_t`/`trbw_whnf_t` with explicit hypotheses.  Closed (IL) or
  primitive types only (Template).
- **Deviation 1 (core change)**: the fixpoint-telescope invariant lives in
  `ifix_ok` itself (`fix_hdr_ok`, `fd_tele_ok`, `itele_ok` in `IL.v`), not in
  `twf`, so the evaluator's existing `ifix_ok` preservation carries it; 7
  core proof lines adjusted.  Consequence: the front end's `iscoped` check
  now DECLINES non-telescope fixpoints.  **Supersedes** the WP-B1 review's
  "Non-telescope fix type: block" decision: decline (untypable), accepted
  by the WP-D3 review; L1/L3 unaffected; two edge tests now expect `None`.
  D2 must show the check passes on typed input (exact statement in the
  packet: every `tFix` in the goal, in constant and hypothesis δ bodies,
  in branch-context let bodies, and in cofix components).
- **Deviation 2 (statements)**: `trbw_sound` adds closedness (needed for
  the β/fix steps and for D4); head normality is `is_thunk v = false`
  (not `v <> Tthunk`) and needs β, ζ, fix on; the `whnf_t` lemma is
  squashed (`ihnf` is a `Prop`, `whnf_t` a `Type`), as is L1.
- **`il_to_tterm_trans`'s side conditions**: `tfront_clean` (no casts —
  `trans` emits none; `mkApps`-normal applications; nonempty cofixpoints:
  an empty `tCoFix` reads back as the marker) and `LIs` on the term's
  leaves (table inversion; D2's `tbl_ok`).
- **What remains for D4** (typing, canonical forms): `Hprod`, `ASort`
  unapplied, `ACofix` applied, `Hneu` (a relevant scrutinee / relevant
  recursive argument / projection argument in `whnf_t` is neutral, or for a
  projection an applied cofixpoint); the IL's "rule did not fire" facts
  are carried by `nchild` (WP-D3 review fix-up).  D4 also needs the
  syntactic lemma that `inpos (strip (trans t')) c` yields `trans` of a
  scrutinee / projection argument / relevant recursive argument subterm of
  `t'` at depth 0 (for `AHole` and the typing transfer).
## WP-D1 notes

(Executor's record; packet: `lazy/gates/WP-D1.md`.)

1. **Files.** `LazyReflect.v` as planned, plus `LazyAstLemmas.v`:
   Rocq4All's `template-rocq` has no lift/subst theory for `Ast.term`
   (MetaRocq's `LiftSubst.v` is not in the fork), and the reflection needs
   `simpl_lift`, `commut_lift_subst`, `simpl_subst`, `subst_app_simpl`,
   `distr_subst` (closed form), `lift/subst` of closed terms and
   `closedn` under `lift/subst/subst_instance`, with an induction principle
   through the nested lists.  Where `Ast.subst` re-normalises spines
   (`mkApps`) the lemmas carry `napp` (spine normality).
2. **The calculus reads the strict translation.** `strip (trans_at lvl π d t)
   = trans_at lvl strict_policy d t` (`strip_tr`); all reflection lemmas are
   on the strict one.  `lp_glob = strip ∘ lp_gcode` matches `fh_glob` by it.
3. **Head normality: deviation.** "`redex_head F (trans_il t) = false` ⇒
   no head redex" is false on n-ary spines: `mkIApps (Ilam ..) [a; b]` has
   `redex_head = false` (the outermost `Iapp`'s function is an `Iapp`) but a
   β-redex below.  The transfer is stated with `iwhnf_head rd F t :=
   negb (redex_head rd F t) && (the spine's head is not a λ under an
   argument)`; fix redexes need no prefix check (`redex_head` reads the whole
   spine).  **WP-D3 must prove `iwhnf_head` of `trbw v`**, not only
   `redex_head = false`.  "No head redex" is the inductive `head_step`
   (β, ζ, δ-rel, δ, ι, fix, proj with `red1t`'s premises; `rt_cofix_proj`
   is not an engine step, it is `whnf_s`'s `ws_proj_cofix`), since C3's
   `whnf_t` does not exist yet; C3 should define `whnf_t`'s head clause as
   `~ head_step` or prove the equivalence.
4. **The fragment `rfrag` is a premise** (as il2's `frag`): no cast,
   `tVar`, `tEvar`, primitive, array; spines `mkApps`-normal; every case
   `case_ready` (inductive declared, `tred_predicate_context` and each
   branch's `tred_branch_context` defined — `rt_case_ret`/`rt_case_br`
   need them, Change 2(ii)).  A cast is transparent in the IL but has no
   `red1t` rule, a non-normal spine breaks `rt_fix` (the recursive argument
   may sit in an outer `tApp`), so neither is avoidable.  All hold on
   erasures of typed terms; D2 (decidably, or D4 from typing) must provide
   `rfrag Σ (trans t)` and, through `fh_delta_inv`/`fh_decl`, the same for
   the δ bodies and the declarations' let bodies.  `rfrag` is preserved by
   the reflected steps (they return it for the reduct).
5. **`front_hyps` (for D2)**, stated against an abstract leaf set `L` (the
   table's leaves): `fh_nobad` (`Lbad ∉ L`), `fh_delta` (`f_delta` is "has a
   body"), `fh_ind_inj` (injectivity of `tb_ind` on `L`, which makes frozen
   cases neutral), `fh_ctor`, `fh_proj` (the readings), `fh_glob` (δ table
   = strict translation of `atom_body` at depth 0), `fh_const_closed`
   (constant bodies closed — `rt_delta` does not lift), `fh_delta_inv`
   (δ bodies in `rfrag`, leaves in `L`), `fh_decl` (for a relevant case's
   inductive: parameter let bodies closed in their telescope, constructor
   field let bodies closed under `#params + #bodies`, both in `rfrag`).
   No atom injectivity is needed.  The flags facts of the head transfer
   (`f_beta`… `true`, `f_proj` constant `true`) hold for `lazy_flags`.
6. **ι** is the one non-local proof: the IL contracts with the branch
   context built at the parameters as relative indices (`lz_param_rels`)
   and substituted by `ictx_subst`, `red1t` with the context at the
   actual parameters.  `iota_contract` proves the two agree:
   parameter values at `P` are the `σ`-images of those at the relative
   indices (`subst_param_rels`, `map_subst_actx`), field bodies likewise
   (`bsub_bsub`, needs `fh_decl`'s closedness), context values are one
   substitution (`actx_bsub`), and the IL side is `ictx_bridge`; branch
   let bodies are translated at `lvl - 1` and at their own depth, bridged by
   `tr_stab`/`lv_stab` (no `Lbad` ⇒ the level does not matter) and
   `tr_closed_depth`/`lv_closed_depth`.
7. **`sn_cred`'s premise** is `Acc (fun u v => ∥ red1t Σ Γ v u ∥) t`
   (`red1t_sq`), the squashed form C1's review fixes for C3's
   `acc_red1t`; `sn_cred_code` gives it in `eval_halts`'s form
   (`dsubst [] 0 code`).
8. **Build seeding** (for the next executors): `touch` the seeded products
   to the *current* time; a fixed past time is older than the switch's
   `rocqworker` and `make` rebuilds everything from `utils`.

## WP-D1 review outcome (Fable reviewer, APPROVE WITH CHANGES; merged). Supersedes WP-D1 notes items 3-4 where they conflict

- **Change 1:** D1's head transfer (`head_normal_transfer`, `head_normal_no_head_step`, `iwhnf_head`, `fix_rel_ok_ts_conv`) is NOT in D4's chain. It stays as a sanity corollary and is surplus. D3's `ihnf` already implies `iwhnf_head` (`ihnf_redex_head` + `spine_mkIApps_head`). The note "C3 should restate `whnf_t` as `~ head_step`" is WRONG: L1 needs the `whnf_t` derivation.
- **Change 2:** `rfrag` is correct and necessary (no `red1t` rule for casts; `rt_fix` needs mkApps-normal spines; `rt_case_br` needs `tred_branch_context` for EVERY case, frozen ones included). So C3's Relevant-only `case_shape_ready` is not enough: D4 needs an unconditional variant from `case_branch_typing` (~20 lines in OriginReady.v).
- **Changes 3–4, for D2:** one fragment predicate `pfrag Σ := htest (pnode Σ)`, with `pnode = rnode && no empty tCoFix && every tFix component has a telescope binder (tred_telescope_binder)`. Lemmas: `pfrag -> rfrag`, `pfrag -> tfront_clean`, `pfrag -> itele_ok` on every fix. And one front-end record `front_ok := { fo_leaf : forall l, L l -> leaf_ok l; fo_flags : F = lazy_flags body }`, where `leaf_ok` = `leaf_inv tb l` plus per-leaf facts (atom: delta flag ↔ body, glob = ts 0 body, pfrag body, body leaves in L, constants closed; Lind false: decl_ok; ctor/proj readings). `fh_ind_inj` follows from `leaf_inv`. Full text in the review: /tmp/claude-1000/-home-yannick-research-computation-proof-lazy-vm-compute/97ce14a0-c849-4433-bb4f-f0461e85dc6a/scratchpad/rv-D1/ and the session log.
- **D4 chain (L1):**
  1. `whnf_sound` → `trbw_sound` (`ired (strip code) u`, iclosed);
  2. → D1 `ired_trans` (`u = strip (trans_at π 0 t')`);
  3. → C3 `reds_origin` (typed origin u'');
  4. → D3 `il_to_tterm_strip_trans` (`tfront_clean` from `pfrag`, `LIs` from `fo_leaf`);
  5. → D3 `trbw_whnf_t` (Hatoms/Hcase from front_ok + pfrag; Hprod/Hneu from typing of u'');
  6. → C3 `whnf_s_origin`.

  **L3:** `sn_cred_code` + C3 `acc_red1t` + `eval_halts`. **L2:** `trbw_mono`. **Typing-side obligations for D4:** `pfrag Σ (trans t)`, Hprod, Hneu, ASort unapplied, ACofix applied.

## WP-D2 notes

(Executor's record; packet: `lazy/gates/WP-D2.md`.)

- **Files**: `LazyFrontFacts.v` (builder facts, `lazy_front_facts`), `LazyFrontTotal.v`
  (`code_ok`, `closure_done`, `lazy_front_some`), `LazyFrontEnv.v` (`tsyn`, `below`,
  rank, `lazy_front_total_syn`), `LazyFrontOk.v` (the D1 review's `pfrag`/`leaf_ok`/`front_ok`,
  `front_ok_hyps`, `front_ok_LIs`, Hatoms/Hcase table halves, `lazy_front_ok`, `lazy_front_total`).
  Print Assumptions: the three primitive types only.
- **Program-leaf predicate** = table membership `tbl_mem (lp_lists P)`; it gives D1's `L`
  and D3's `LIs`.
- **`pnode` adds the fixpoint index bound** (`i < #|mfix|`) to the review's text: `ifix_ok`
  (hence `lp_ok`) checks it, so the front end's totality needs it; typed fixpoints have it.
- **Deviation, size hypothesis**: `front_small` (the search's exact step budget over the
  reachable atoms ≤ 2^30) is a premise of totality. L3 as stated in EngineSpec has none. Either
  L3 gains it or the closure's bound is taken from `reduce`'s fuel (B1/D4 change). Planner's call.
- **Environment hypothesis** `env_front` (constant bodies `pfrag`/closed/below their position,
  hypothesis bodies `pfrag`, branch-context let-bodies `tsyn`/closed/below their inductive,
  `decl_ok`): stated, not derived from `wf Σ`. Remaining: R1 `pfrag (trans t)` from typing
  (needs the unconditional `case_shape_ready`), R2 `env_front` from `wf`; see the packet.
- **"Never AHole"** is not a table fact (AHole is a member whenever a cofixpoint occurs); it is a
  shape fact of the translation for D4.
- **Kernel note**: lemmas about the closure are stated over an abstract state `C` and only
  instantiated with `closure …` through `generalize`; otherwise `Qed` overflows the kernel stack
  (it runs the 2^30-step search).
- **Run 2 (planner: R3 = bound from the fuel)**: `closure`/`mk_lazy_prog`/`lazy_front` take the
  bound; `reduce_front n := lazy_front (front_bound n)`, `front_bound n = 2^30 * (n+1)`;
  `reduce_front_mono` (L2) and `reduce_front_total` (L3, no size premise). EngineSpec unchanged.
  R2 partial: `env_raw_front` (Template side) and `ctx_raw_trans` (under R1); `env_raw` of a
  translated wf environment remains, and `below` must admit a same-block case without branches in
  constructor let-bodies (they are typed in `arities_env`). Details: packet, "Run 2".

## WP-D4 notes

(Executor's record, run 1; packet: `lazy/gates/WP-D4.md`.)

1. **Proved:** L2 (`reduce_mono_proof`, exact `LAZY_ENGINE` statement), L1
   (`reduce_origin_proof`) and L3 (`reduce_total_proof`) with the driver's
   premises (`wf Σ`, `Property1 Σ`, `translated`) and one D2 hypothesis,
   `env_raw decls`. R1 (`pfrag_typed`) delivered to D2, with the
   unconditional `case_ready_typed`. Print Assumptions ⊆ the driver set.
2. **EngineSpec defect (blocks the module):** section `Axiom`s drop the unused
   `Context` premises, so `LAZY_ENGINE.reduce_origin`/`reduce_total` (and
   `VM_ENGINE`'s fields) quantify over arbitrary `Σ`, `declarations` without
   `wf`, `Property1` or `translated`, and are unprovable. Needs an explicit
   premise list in EngineSpec (reviewed edit); then `Module LazyEngineImpl :
   LAZY_ENGINE` is `reduce := LazyEngine.reduce` plus the three `_proof`s.
3. **Readback totality was missing** for L3 (D3 proves soundness only):
   `trbw_total` (twf has no `Tbot`; product codomains are λ-closures).
4. **Hneu's constructor case** goes through D1's `head_normal_transfer`:
   typing gives the `head_step` premises (ι: right inductive by `Property1`,
   branch present, arity from the constructor's telescope; projection: one
   constructor, field index below `#ind_projs`).
5. **Fixpoint recursive argument** typed at the guard's Finite inductive by
   replaying the declared telescope (`telescope_replay`, the typing analogue
   of `comparison_spine_declared_argument`); cofix excluded by
   `cofix_not_inductive`.
6. **Kernel pitfall:** never case on `reduce_front n` inside a hypothesis
   (stack overflow at `Qed`); use `reduce_inv`/`reduce_intro`.
## EngineSpec fix (found by WP-D4 run 1)

The `LAZY_ENGINE`/`VM_ENGINE` clauses lived in a Section whose `Context` held `wfΣ`, `hInj` and `translated`. An `Axiom` in a Section is generalized only over the section variables its statement mentions, so these premises silently disappeared (`Print` showed `reduce_origin`/`reduce_total` without them, and with `declarations` unrelated to `Σ`): the spec was unsatisfiable as stated. Fix: `Definition spec_env : Type := wf Σ × Property1 Σ × (trans_global_decls … = Some declarations)`, with `spec_env ->` written into `reduce_origin`, `reduce_total`, `decide_sound`, `decide_complete` and `decide_total`. The mono clauses hold unconditionally and are unchanged. Checked with `About` on a module of that type. This is a review-surface change: the D4 reviewer re-checks it.

### WP-D4 run 2

- Merged lazy-port (EngineSpec `spec_env`). `Module LazyEngineImpl (H : ENV_RAW) : EngineSpec.LAZY_ENGINE`
  type-checks; `ENV_RAW.env_raw_of` (D2 run 3) is the one remaining hypothesis, as a functor parameter.
- Print Assumptions of the three fields (with `ENV_RAW` axiomatized): the driver set plus `env_raw_of`;
  `reduce_mono`: primitive-type axioms only.

## WP-D4 review outcome (Fable reviewer, APPROVE WITH CHANGES; merged with the change)

- **Required change, applied at merge:** the ascription is now transparent, `Module LazyEngineImpl (H : ENV_RAW) <: EngineSpec.LAZY_ENGINE`, so the instance's `reduce` is definitionally `LazyEngine.reduce` (the one B2 benchmarks).
- **EngineSpec fix endorsed:** correct and minimal. Optional follow-up: define `spec_env` once at top level instead of inside both module types.
- **Robustness:** never `destruct (reduce_front n …)` in a hypothesis (the kernel unfolds `front_bound`). Use the `reduce_inv`/`reduce_intro` interface lemmas. Optional hardening: `Local Opaque LazyFront.closure LazyFront.front_bound` in the proof files.
- **Remaining for M2:** instantiate `ENV_RAW` from D2's `env_raw_trans` (WP-D2 run 3). This needs D4's `pfrag_typed` (HR1) plus HR1a, pfrag of constructor-field let-bodies, which are typed in `arities_env`.
- **Run 3**: R2 done: `env_front_trans` (LazyFrontWf.v) from `wf Σ`, `wf_local`, `translated`,
  under D4's R1 as `HR1` (bodies typed in Σ) and `HR1a` (constructor fields, typed in
  `arities_env`). No `below` change: field let-bodies cannot match on their own block
  (`arities_env` has no eliminations). Edge test `rv_self_case_field`.

### WP-D4 run 3

- `HR1a` proved (`pfrag_cargs`, through `pfrag_trans_gen` over `arities_env`); `EnvRawWf : ENV_RAW`
  from D2's `env_raw_trans`; `LazyEngineM := LazyEngineImpl EnvRawWf`. Print Assumptions of its three
  fields = exactly the driver set (mono: primitive types only). `Local Opaque` of the front-end bound not
  added (the proofs avoid unfolding it through `reduce_inv`/`reduce_intro`).

## WP-D2 + WP-D4 run 3 review outcome (Fable reviewer, APPROVE) — M2 closed

`LazyEngineM := LazyEngineImpl EnvRawWf : LAZY_ENGINE`. `reduce_origin`/`reduce_total` assume exactly the driver set (prim axioms, proof_irrelevance, guard_checking, guard_checking_correct); `reduce_mono` assumes the primitive types only. No hypothesis remains. The retraction of the `below` correction is right: `arities_body` sets `ind_kelim := None`, and `type_Case` requires an allowed elimination. Note for E1: `Check (eq_refl : LazyEngineM.reduce = LazyEngine.reduce)` stack-overflows, because the unifier unfolds the 2^30 search. Use `Local Opaque LazyFront.closure LazyFront.front_bound` (or `Strategy opaque`) where converting over `reduce`.

## WP-E1 notes

(Executor's record. The packet is `lazy/gates/WP-E1.md`.)

1. **The generic proofs were only partly generic.** The plan (§1.1, §5 E1)
   expected the driver's positive and complete proofs to use only the
   reducer's origin, `head_ready` and fuel monotonicity. The step lemmas
   used by `template_conversion_positive_sound` and
   `template_conversion_complete_on_return` were stated for the old block's
   constants at budget n: about 80 lemmas in about 25 files, found with a
   glob dependency closure. Two of them also computed `template_whnf`:
   - on products and lets, when reading telescopes
     (`TemplateConversionTelescope`, used by the inductive and constructor
     readers);
   - on `tSort`, in `template_compare_worker_types_accepts`.

   To honour "old block untouched", they were factored as **new** generic
   copies (`TemplateConversionLevel{,Spec,Readers,Neutral,Agreement,Worker}.v`)
   and no existing file was edited. Clean-up item: make the old lemmas
   instances of the generic ones, which removes about 2000 lines of
   duplicated proof.
2. **Telescope reading** for an arbitrary head is re-proved from the head
   origin alone, by product injectivity and ζ
   (`template_apply_type_telescope_origin`).
3. **Extra level hypotheses**, which the engine block meets at every budget
   (lemmas in the same files):
   - `level_bare_readers` (Readers) and `level_bare_heads` (Neutral):
     bare `tInd`/`tConstruct` heads are read as the block does. These are
     two forms of the same fact; merging them is a clean-up item.
   - `level_neutral_shape`: three syntactic facts about the neutral
     comparison at the smaller budget, which the old proofs got by
     computing it.
4. **The wrapper** (`engine_whnf_step`):
   - Returns a sort at once. This gives the worker-on-types lemma its
     `head (tSort s) = Some (tSort s)`.
   - Returns the engine's answer only if `template_head_readyb` holds. This
     is a syntactic check that makes `level_head_ready` unconditional, as
     the generic comparison lemmas require. On typed input it never fires
     (`Normalization.head_ready_of_whnf_s`). That this fact is not proved
     for the wrapper does not matter for the verdicts.
   - After a driver step, plugs the reduct into the spine context and calls
     the engine on the **whole** term again. There is no driver β/ι/fix
     after the engine, so the engine replaces all reduction (§10).
   - The old singleton step returned the case itself when the reduct was
     syntactically equal to it; that fixed-point check is dropped. On typed
     input there is no fixed point
     (`template_singleton_preparation_no_fixed_point`), and an untyped one
     only uses up fuel.
5. **`engine_focus`'s fixpoint branch** computes `nth_error (map engine_focus args) rarg`,
   because the guard checker rejects a recursive call on an `nth_error`
   result. This costs one focus walk per argument of a relevant fixpoint
   application with a driver-head candidate; each walk follows only that
   argument's spine.
6. **The spine lemmas** (`lazy/theories/EngineDriver.v`, by induction on
   `whne_s`) confirm C3's note that the split is on
   `ws_case_irrel`/`ws_proj_cofix` only:
   - `engine_focus_stuck_whne`: no head, or a head whose step is
     `Some None`, gives `whne`. This uses typing for the nonproof sorts of
     the frames, `template_relevant_irrelevant_case_shape`, and
     `template_fix_relevance_typed` to relate the template relevance test
     to the annotation.
   - `engine_focus_step_sound`: a head that steps, plugged back, is a
     `cumulSpec0` step, by the existing congruences
     `app_head_/case_scrutinee_/projection_scrutinee_/mkApps_argument_comparison_sound`.
7. **Only L1 is used.** No SN; `DeepNormalizationIn` stays an argument, as
   in the old theorems. L2 and L3 are not needed for verdicts.
8. **The work was split across sub-agents.** Two forks of the executor
   wrote the Readers file (G1/G2) and the Neutral/Agreement files (G3/G4)
   in parallel, against Section-hypothesis statements fixed in
   `TemplateConversionEngineVerdict.v` beforehand. The hypotheses were then
   replaced by the theorems.
9. **Tests**: `lazy/theories/EngineDriverTests.v` runs the new block with
   `LazyEngine.reduce` by `vm_compute`, against the old block: β, cofix
   under projection, singleton, singleton under a relevant case (a driver
   step under a frame), and conversions `Some true` / `Some false`. Not
   done: E2 extraction (scope stop); the clean-up items in 1 and 3.
10. **Overlap with WP-B2's prototype** (`lp-B2` @ 90d4845cd, not merged
    into `lazy-port`): it has a file of the same name,
    `safechecker/theories/TemplateConversionEngine.v`, with definitions only.
    Its block has the same design as this one: the other four operations
    reuse the old steps; the wrapper searches the stuck spine for the two
    driver heads, does one step and sends the whole term back to the
    engine. **Decision: there is one engine block, this one (lp-E1)**,
    because it is the verified one. When lp-B2 merges, its file is
    dropped, and the harness measures `engine_compare reduce Σ u` from
    lp-E1 with `reduce := LazyEngine.reduce`. B2's `engine Σ` is this
    block's `reduce n Σ` with the declarations applied. Differences B2's
    numbers should be re-checked against (expected to be small):
    - this block returns a sort without calling the engine;
    - it checks `template_head_readyb` on the engine's answer;
    - it enters a fixpoint's recursive argument only when
      `template_fix_relevance` is `Relevant` (as `whne_s` / the old
      `template_whnf` do; B2 enters it always);
    - its singleton step is `engine_driver_step`, which is
      `template_case_step`'s `Irrelevant` branch without the fixed-point
      check;
    - its spine search is structural (`engine_focus`), not fuelled.

    **The universe-instance check of the old ι:** the lazy engine does not
    perform it (B2's note). This is not a gap in the verified statements:
    the verdict theorems are about typed input. There the check holds by
    `Property1` (`property1_ind_injective`), which is how L1
    (`reduce_origin`, proved in M2) discharges `cumul_iota_rel`'s
    `cmp_universe_instance` premise. The verdicts use only L1, so no
    verified theorem depends on the check. On ill-typed input the engine
    may contract an ι step that the old driver refuses; neither block
    claims anything there.

## WP-E1 review outcome (Fable reviewer, APPROVE; merged)

- The three engine verdict theorems are byte-identical to the old statements modulo `isconv_template_direct → isconv_template_direct_engine L.reduce`. They have the same 36 axioms as `template_direct_verdict`. `DeepNormalizationIn` stays an explicit `hNorm` argument; SN is not needed. The old block is untouched (append-only `_RocqProject.in`).
- The engine is the only reducer: there are zero `template_whnf` references in the engine block. Dropping the singleton fixed-point check is safe: no typed fixed points at non-proof sorts, and wrapper positions are non-proof.
- **Tracked clean-up 1:** 67 lemmas (2002 lines) are copied as generic `_level` versions. Make the old block's lemmas instances of them, and fold the fork duplicates (`level_bare_*`/`lv_bare_*`, LevelNeutral.v:455-468 vs LevelAgreement.v:84-97).
- **Tracked clean-up 2:** EngineDriverTests.v is a smoke test on a toy environment; the comparison on real terms is B2's harness.
- **When lp-B2's harness is kept:** drop lp-B2's `TemplateConversionEngine.v` and point BenchAll.v/BenchExtract.v/harness.ml at E1's `engine_compare reduce Σ universes fuel …`, with `old_engine := fun n Σ => template_whnf Σ universes n` for the "eold" row. Keep `LazyFront.closure`/`front_bound` opaque.

**Lazy phase up to the E2 pause: complete** (A1, A2, B1, C1, C2, C3, D1, D2, D3, D4 = M2, E1). B2 (M1, benchmarks) is under review.
