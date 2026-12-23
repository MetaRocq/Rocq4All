# R334 — Scoping: a guard-independent interface "the guard guarantees the unique solution"

Branch `guard-interface` from origin/fully-annotated-syntax (e8a57c214). Scoping only; no existing file modified.

## Raw findings (working notes, refined below)

- Core (`theories/Core/ModelSound.v`): `Section Sound` (:604) takes `{gc : GuardChecker}` abstract, no
  `GuardCheckerCorrect`. `fix_prems` (:2219) = local env typed × `fix_guard Σ Γ mfix` × dtypes typed × bodies
  typed × `wf_fixpoint Σ mfix` × typed `guard_obligations Σ mfix`. Section hypotheses `hfix` (:2228,
  fix_prems -> Box(unique solution)) and `hcofix` (:2241, cofix_prems -> False). Used only at :3430, :3444
  (typing Fix/CoFix), :3602-3603, :3631 (conversion), :4267, :4305. `Record ind_fix_interp` (:4561) fields
  `ri_fix` (:4608) / `ri_cofix` (:4611); `model_sound_rec(X)` (:4626ff) assemble. => the core is ALREADY
  guard-generic: the only guard property it uses is the semantic one (a) plus cofix rejection (d).
- `ModelGlobal.v`: `instance_valuation_satisfies` (:1068) takes `{gc}{pc}{pst}{gcc}` and `wf Σ0`, used only
  to derive universe validity (`consistent_instance_valid_constraints`); Σ0 is in practice the EMPTY
  environment (`wf_univs (gc:=base) univs retro hu`, see NestedGuardDirect `definition_step`), so this is a
  guard-irrelevant universe fact (e).
- `guard_solutions Σ g other` (:1263) = exactly ri_fix at guard `other`.
- `gm_ind_fix_solutions(_prems)` (:1269,:1302): builds `ind_fix_interp` at ANY guard `other` from
  `genv_model` + guard_solutions + cofix rejection. `sound_in_guard` (:1456, Section Mixed with
  `{base}{pc}{pst}{gcc@base}`): env_model Σ + wf Σ0 (base) + cofix rejection(other) + guard_solutions(other)
  -> sound_par at other and typing(other) -> PtyX.
- `structural_solution` (:1441): unique solution from `structural_prems` (any `other`) at env_model.
- `gm_ind_fix_interp` (:1357) uses `GuardShape` via `shape_prems` (ModelFixSol.v:972: fix_prems -> its
  structural form, rewriting `gsh_obligations`) and `guard_sound` record (:1116, gs_fix: fix_blocks,
  gs_cofix). `shape_guard_sound` (:1472ff) and `shape_semantic_guard_sound` instantiate them via GuardShape.
- `semantic_guard_sound_with_induction cf gc pc spines` (fields sgs_fix: given wf Σ, guard_environment,
  spine induction -> unique solutions; sgs_cofix) is ALREADY a semantic guard interface; used by
  `gm_sound_in_semantic(_par)` (:1381,:1395) and by the block construction ModelBlocks.v (:133 GS param,
  `block_ok_of` :231, `ind_closed_typed` :144, arities_rec_sound_source_semantic :416,:588,:770) and
  ModelRelBlock.v (:2113, :2138, :2239, :2496, :2510). Lean replay has `replay_semantic_guard_sound`
  (ModelLeanGuard.v:1423).
- Generic-block wrappers pinned to GuardShape: ModelGenericBlocks.v :48 env_model_cons, :55 block_ok_arities,
  :63 arities_rec_sound, :89 ind_closed_typed, :99 block_ok_of (all pass `shape_guard_sound` /
  `shape_semantic_guard_sound`); ModelRealizedEnv.v :75-112; ModelRelBlock.v :2571 ro_hX.
- `NestedGuardDirect.v`: `guard_solutions_at other` (:134), `shape_guard_solutions_at` (:139, via
  structural_solution + shape_prems), `definition_step` (:149, uses sound_in_guard with Σ0 = empty env at
  base), `params_below_nestedc`, `env_model_wf_nestedc_guard` (:~265; bottom typed at base with
  gcc/gsh/psh, top definitions typed at other).
- `SetModelGuardSpecification.v:139` `Record semantic_guard_sound_with_induction cf gc pc spines` with
  `sgs_fix : forall Σ g, @wf pc cf gc Σ.1 -> guard_environment Σ g -> guard_spine_induction_when spines Σ.1 g
  -> forall Γ mfix, fix_prems Σ g Γ mfix -> Box(unique solution)` and `sgs_cofix : forall Σ g, wf Σ.1 ->
  forall Γ mfix, cofix_prems Σ g Γ mfix -> False`; `semantic_guard_sound := ... true` (:154).
  `guard_environment Σ g` (:22) is the guard-free semantic data of the inductives in g (ctor/branch/sub/
  closed/single/uniq/rec/recarg/indices/idxcl/cidx), available both for completed environments and for
  temporary arities genvs during block checking. THIS RECORD IS ALREADY THE REQUESTED INTERFACE.
- Instances: `shape_semantic_guard_sound` (ModelGlobal ~:1478, from GuardShape, any spines);
  `replay_semantic_guard_sound find : semantic_guard_sound cf (replay_guard find) pc`
  (ModelLeanGuard.v:1423, from `replay_solutions_in` which needs only guard_environment).
- `env_model_wf_semantic` (ModelBlocks.v:~1179): `{gc}{pc}{pst}{gcc}{spines} (GS : sgs cf gc pc spines)`
  `positivity_sound_semantic spines -> retro empty -> on_global_univs -> on_global_decls (typing at gc) ->
  shape_env -> all_axioms_semantically_valid -> (spines -> constructor fields) -> env_model × spine_ind`.
  So the env-model construction is generic in GS but still requires `GuardCheckerCorrect` of the SAME gc.
- `env_model_wf_pos` (ModelBlocks.v:1232, `{gsh}`) instantiates GS := shape_semantic_guard_sound;
  `comparison_positivity_sound` (ModelBlocks.v:1108, `{gsh}{psh}`) calls `model_positivity_sound (spines:=false)
  shape_semantic_guard_sound`; `env_model_wf_nestedc` (Instance/ModelNestedShapeC.v:445, `{gcc}{gsh}{psh}`)
  = env_model_wf_pos with comparison_positivity_sound + shape_env_autoc. => GuardShape enters the nested
  direct route ONLY as the choice GS := shape_semantic_guard_sound (c is replaceable by (a)).
- `consistent_instance_valid_constraints` (pcuic Conversion/PCUICUnivSubstitutionConv.v:747) needs only
  `wf_ext_wk (Σ, φ)`: universe-only; `instance_valuation_satisfies` uses wf Σ0 just for that.
- GuardCheckerCorrect instances exist only for structural guard (PCUICStructuralGuardCorrect.v:109) and
  test guards; NOT for replay_guard nor the list guard. This is why `other` cannot be the base.
- GM module = ModelGlobal.v:1928-3432.
- GM (ModelGlobal.v): gcc appears in `env_model_cons` (:2457), `block_ok_arities(_semantic)` (:2819,:2877),
  `arities_rec_sound_source*` (:3002-:3403); the only explicit consumer is `instance_valuation_satisfies`
  (:2491, :3100, :3249, :3267). `arities_rec_sound_source_par_with` (:3002) takes
  `guard_environment(arities env, gAr_source) -> guard_solutions` and cofix rejection: model-level only.
  `arities_rec_sound_source_semantic_par` (:3317) takes `wf` of the arities-extended env as a hypothesis and
  feeds `sgs_fix`/`sgs_cofix` of SG; callers build it with `wf_arities_env` (pcuic PCUICTyping.v:1144,
  `{gc}` only, NO gcc) — ModelBlocks.v:165, :252.
- PROBE (scratch, not committed): a copy of ModelGlobal.v with EVERY `{gcc : GuardCheckerCorrect}` /
  `{gcc : @GuardCheckerCorrect cf base}` binder and every `(gcc:=gcc)` removed compiles (rc 0, 9 s).
  => in ModelGlobal.v (core assembly, GM module, `sound_in_guard`, `instance_valuation_satisfies`)
  `GuardCheckerCorrect` is NOT USED AT ALL; it is a vestigial binder. (`instance_valuation_satisfies` needs
  only `wf Σ0`, for universes, via `consistent_instance_valid_constraints` which needs `wf_ext_wk`.)
- Public pinning: NestedDirectConsistency.v:61 `direct_model_ax {gc}{pc}{pst}{gcc}{gsh}{psh}`, :76
  `direct_typing_model`, Section AxiomFree (:85) `direct_model`/`direct_consistency_gen`/
  `direct_empty_inductive`; ConsistencyDirect.v instantiates at the structural guard via GuardInst.
- No lemma transfers typing/`wf` from one guard to another (grep of pcuic/safechecker/setmodel: none
  except a template-level syntactic transfer `template_structural_fix_guard_transfer`). Typing derivations
  embed `fix_guard`/`cofix_guard` of their guard, so `wf` is guard-indexed with no bridge.
- ModelBlocks.v: `positivity_sound_semantic spines` (:1076; `{gcc}` binder),
  `model_positivity_sound {gcc}{psh}{spines} (GS : sgs cf gc pc spines)` (:1093) is GENERIC in GS;
  `comparison_positivity_sound` (:1108) is the only place fixing GS := shape_semantic_guard_sound (+gsh);
  `env_model_wf_semantic` (:1147) generic in GS; `env_model_wf_pos` (:1232) fixes GS := shape.
- ModelNestedShapeC.v:445 `env_model_wf_nestedc` = env_model_wf_pos + comparison_positivity_sound +
  `shape_env_autoc` (:338, `{cf}` only, guard-free) + `Fresh.cont_okbA_typed` (wf at the same gc).
- NestedDirectConsistency.v:61 `direct_model_ax` = env_model_wf_nestedc after `direct_okb_spec`;
  :76 `direct_typing_model` uses `sound_in` (ModelGlobal.v:1488, `{gsh}`) — replaceable by
  `gm_sound_in_semantic(_par)` (ModelGlobal.v:1381/:1395) which takes SG, `wf Σ0`, `wf Σ`, spine induction
  (spines=false: `spine_induction_disabled`).
- PROBE 2 ("Hide" experiment, scratch copy of setmodel, not committed): every `{gcc : GuardCheckerCorrect}`
  binder in the 18 non-Legacy files was retyped `{gcc : Hide GuardCheckerCorrect}` where
  `Class Hide (A : Type) := hide : A` (setmodel lemmas still find it, PCUIC lemmas that ask for
  `GuardCheckerCorrect` by resolution cannot). Result: ModelGlobal, ModelBlocks, ModelRelBlock, ModelAxioms,
  ModelNestedGlobal, ModelNestedShape, ModelNestedShapeC, ModelLeanGuard, ReplaySelection,
  PCUICFixElimGuardSemanticsCorrect all COMPILE. The only genuine PCUIC-metatheory use found:
  `Core/ModelNoInductives.v:91` `annotated_wf_smash (wfΣ := wfΣ)` (wf_local of a smashed context; only
  used by SetModelInstantiation, not by the direct route). `SetModelInstanceSpecification.v:95` failed only
  because its record field `guard_correct` is a plain (un-Hidden) instance — an artefact of the probe.
- Existing guard-generic theorem: SetModelInstanceSpecification.v:66 `Record ModelInstance cf pc gc :=
  {positivity_stable; guard_correct : GuardCheckerCorrect; positivity_shape : ModelPositivityShape;
  instance_guard_sound : semantic_guard_sound cf gc pc}` and `consistency_of_semantic_instance` (:140),
  `soundness_of_semantic_instance` (:98) — for `only_plain` environments with spines=true.
- PROBE 2, build 3 (after importing GuardHide into the scratch SetModelInstanceSpecification):
  SetModelInstanceSpecification, NestedDirectConsistency, NestedGuardDirect, ConsistencyDirect,
  NestedListGuardDirect, ModelGenericBlocks, ModelRealizedEnv all COMPILE with gcc hidden.
  LeanReplayDirect.v:23 fails only because an explicit `_` for the gcc argument is no longer solved by
  resolution through the `Hide` wrapper (probe artefact; the structural instance is available).

---------------------------------------------------------------------------------------------------------

# Answers

## Q1 — Inventory of guard properties between core soundness and public theorems

| where | what | class | needed by |
|---|---|---|---|
| Core/ModelSound.v:2228 `hfix`, used :3430, :3602-3603, :4267; record field `ri_fix` :4608 | `fix_prems -> Box(uniqueS (fix_sol ...))` | (a) | the MODEL |
| Core/ModelSound.v:2241 `hcofix`, used :3444, :3631, :4305; `ri_cofix` :4611 | `cofix_prems -> False` | (d) | the MODEL |
| Core/ModelSound.v:2219 `fix_prems` | `fix_guard`, `wf_fixpoint`, typed `guard_obligations` | (e) | only carried as the premise of (a) |
| ModelGlobal.v:1263 `guard_solutions`, :1269/:1302 `gm_ind_fix_solutions*`, :1456 `sound_in_guard` | (a)+(d) at any guard `other` | (a),(d) | model |
| SetModelGuardSpecification.v:139 `semantic_guard_sound_with_induction` (`sgs_fix`, `sgs_cofix`) | (a)+(d) given `wf`, `guard_environment`, spine induction | (a),(d) | model, both for completed envs and for the arities env during block checking (ModelGlobal.v:3317, ModelBlocks.v:165,:252) |
| ModelFixSol.v:972 `shape_prems` (rewrites `gsh_obligations`), ModelGlobal.v ~:1472/:1478 `shape_guard_sound`/`shape_semantic_guard_sound`, ModelGlobal.v:1357 `gm_ind_fix_interp`, ModelBlocks.v:1108 `comparison_positivity_sound`, :1232 `env_model_wf_pos`, ModelNestedShapeC.v:445, NestedGuardDirect.v:139 | `GuardShape` | (c) | ONLY to produce an instance of (a)/(d) for the structural guard; every consumer has a twin taking the semantic record instead (`gm_sound_in_semantic`, `env_model_wf_semantic`, `model_positivity_sound`) |
| ModelGlobal.v:1068 `instance_valuation_satisfies` (uses at :2491, :3100, :3249, :3267) | `wf Σ0` -> universe validity via `consistent_instance_valid_constraints` (pcuic PCUICUnivSubstitutionConv.v:747, needs only `wf_ext_wk`) | (e) universe-only | model, but guard-irrelevant; Σ0 is the empty env in practice |
| `{gcc}` binders in ModelGlobal, ModelBlocks, ModelRelBlock, ModelAxioms, ModelNestedGlobal, ModelNestedShape(C), ModelGenericBlocks, ModelRealizedEnv, ModelLeanGuard, ReplaySelection, NestedDirectConsistency, NestedGuardDirect, NestedListGuardDirect, ConsistencyDirect, SetModelInstanceSpecification | `GuardCheckerCorrect` | (b) | PROBE 1: ModelGlobal.v compiles with ALL gcc binders deleted. PROBE 2: with gcc made invisible to PCUIC resolution, the whole direct route compiles. So (b) is plumbing, not a used law, on this route |
| Core/ModelNoInductives.v:91 `annotated_wf_smash (wfΣ := wfΣ)` | wf_local of a smashed context | (b) genuine | only `SetModelInstantiation` (not the direct route) |
| `wf_arities_env` (pcuic PCUICTyping.v:1144) | `wf` of the arities extension | needs `{gc}` only | wf of prefixes, not gcc |

Conclusion of Q1: on the direct route the model uses exactly (a) unique solutions and (d) cofix rejection;
(c) is one way to construct (a); (b) is not used by the model (two compiled probes; only one genuine PCUIC
use, outside the direct route). The remaining guard-indexed object is `wf` itself.

## Q2 — Why two guards

`env_model_wf_nestedc_guard` (NestedGuardDirect.v ~:265) types the inductive blocks in `bottom` at the
structural `base` because the block-construction lemmas it reuses (`env_model_wf_nestedc` ->
`env_model_wf_pos`, `comparison_positivity_sound`, `block_ok_of`) are pinned to `GuardShape` (they choose
GS := `shape_semantic_guard_sound`), and `wf` of the prefix must be at the same guard as GS; and the only
guards with `GuardCheckerCorrect` instances (formally required by those binders) are the structural one and
test guards — none for `replay_guard` or `list_nested_guard`. Since no lemma transfers `wf`/typing between
guards, the second guard `other` can only type the `top` definitions, where `sound_in_guard` needs merely
`guard_solutions(other)`, cofix rejection(other) and `wf` of the EMPTY env at base for universes.

Could it be ONE guard? Yes for the model: the generic twins (`env_model_wf_semantic`,
`model_positivity_sound`, `gm_sound_in_semantic`) take any GS and the probe shows gcc is not really used.
The minimal obstacle is (i) the formal `{gcc}` binders (removable: PROBE 1/2) and (ii) that the instance
must provide `sgs_fix` in the strong form "given `wf Σ` + `guard_environment Σ g` (+ spine induction)",
also for the temporary arities env during block checking, rather than the `guard_solutions_at` form
(env_model + params_below + nested_blocks_mono). Replay already has this form
(`replay_semantic_guard_sound`, ModelLeanGuard.v:1423); the list guard has only `guard_solutions_at`
(NestedListGuardDirect.v:357) — NOT examined whether its proof can be restated from `guard_environment`
(it uses `nested_blocks_mono`, `params_below`, which are properties of a completed environment model).
Inductive declarations do not mention the guard semantically, but their typing (`on_global_decls`) does
(e.g. Fix inside a parameter/index type), so "inductives at base, definitions at other" is a real
restriction that a one-guard statement removes.

## Q3 — The interface

`guard_solutions_at` is too weak for one-guard use (it presupposes a completed `env_model`; the block
construction needs solutions for the arities env BEFORE the model of the block exists) and too specific
(`params_below`, `nested_blocks_mono` are nested-route facts). The right interface already exists:
`semantic_guard_sound_with_induction` (SetModelGuardSpecification.v:139), whose model hypothesis is
`wf Σ.1 × guard_environment Σ g × guard_spine_induction_when spines Σ.1 g` (guard-free semantic data of the
inductives in g). It is symmetric for cofix (`sgs_cofix : ... cofix_prems -> False`, today's behaviour
"rejects all"); a cofix unique-solution field would require a coinductive semantics in the core
(`hcofix` is `-> False` in ModelSound.v:2241) — out of scope.

Proposed class (compiled in the probe file):

    Class GuardSolves {cf : checker_flags} (gc : GuardChecker) (pc : PositivityCriterion) (spines : bool) :=
      guard_solves : semantic_guard_sound_with_induction cf gc pc spines.
    #[export] Instance shape_guard_solves {cf gc pc} {gsh : GuardShape} {spines} : GuardSolves gc pc spines
      := shape_semantic_guard_sound.

Instances: structural (any spines, from GuardShape) — proved; Lean replay (spines=true via
`semantic_guard_sound`) — exists (`replay_semantic_guard_sound`); list/rose guard — not available, only
`guard_solutions_at` (would need a new proof or a weaker class variant with `params_below`/
`nested_blocks_mono` threaded through `guard_environment`).

## Q4 — Target theorem (compiled, fully proved in GuardInterface.v)

    Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
        {pst : PositivityStable} {gcc : GuardCheckerCorrect} {psh : PositivityShape}
        {spines : bool} {GS : GuardSolves gc pc spines}.
    Definition fields_when decls := spines = true -> Forall (fun d => declaration_constructor_fields d.1 d.2) decls.
    Theorem guard_solves_consistency (Σ : global_env_ext) na s t :
      Σ.1.(retroknowledge) = Retroknowledge.empty ->
      wf_ext Σ ->
      axiom_free Σ.1 -> direct_okb Σ.1 = true ->
      fields_when Σ.1.(declarations) ->
      Sort.is_propositional s = true ->
      @typing cf gc Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.

Assembly: `direct_okb_spec` -> `env_model_wf_semantic GS` (ModelBlocks.v:1147) with
`model_positivity_sound GS` (:1093), `shape_env_autoc` (ModelNestedShapeC.v:338),
`on_decls_supported`, `axioms_valid_of` => `env_model` × spine induction; then
`gm_sound_in_semantic _ (fun _ _ _ _ => I) GS` (ModelGlobal.v:1381) => typing model; then
`consistency_of_typing_model`. ~70 lines, no existing lemma changed.
Corollary `direct_consistency_gen_from_solves` ({gsh}, spines:=false) has EXACTLY the statement of the
sealed `direct_consistency_gen` (NestedDirectConsistency.v:102) — proved. The public sealed statements
(ConsistencySpec, CheckerConsistencySpec, Consistency, ConsistencyDirect, CheckerConsistency) are pinned at
the structural guard and are therefore corollaries with unchanged statements via `shape_guard_solves`
(checked for `direct_consistency_gen`; the others not re-derived, but they go through
`direct_consistency_gen`/`ConsistencyDirect` — not individually verified).

Still present in the target: `{gcc}` (formally; Q1 shows it is removable) and `{pst}`/`{psh}`
(positivity, not guard). To drop gcc: delete the binders (Stage 2).

## Q5 — Probe file

`theories/Inductive/Instance/GuardInterface.v` (117 lines, new, registered in `_RocqProject.in`), fully
proved: class, structural instance, `env_model_wf_solves`, `solves_model_ax`, `solves_typing_model`,
`guard_solves_consistency`, `direct_consistency_gen_from_solves`.

## Q6 — Plan (each stage behaviour-preserving)

1. (done here) Add the class + generic theorem as a new file. 0 existing lines.
2. Remove `{gcc}` binders from ModelGlobal and dependants (≈72 binders + `(gcc:=gcc)` args in ~18 files,
   ~150 lines touched, mechanical; PROBE 1/2 indicate it compiles; ModelNoInductives:91 keeps it).
   Touches ModelGlobal/ModelBlocks/ModelRelBlock (perf-sensitive by size, but binder removal only changes
   implicit args; time before/after per the set-model perf rule). Then drop `{gcc}` from the target.
3. Restate `env_model_wf_nestedc_guard` and the replay direct route as one-guard corollaries of
   `guard_solves_consistency` with `GS := replay_semantic_guard_sound` (replay: ~50 lines new; needs the
   replay route's `direct_okb`/fields side conditions checked — not examined).
4. List/rose guard: prove `GuardSolves list_nested_guard` from `guard_environment` (unknown; the current
   proof uses `params_below`/`nested_blocks_mono` of a finished model — possibly needs those added to
   `guard_environment` or a class variant; estimate 200-500 lines, risk medium-high).
5. Optional: re-express public sealed statements via the class (statements unchanged; ~30 lines).

## Verdict

MODEST refactoring. The interface already exists in the development (`semantic_guard_sound_with_induction`);
the generic theorem is a ~70-line new file over existing generic lemmas (done, compiled), and the sealed
statements are corollaries. The `GuardCheckerCorrect` requirement is formal, not used by the model on the
direct route. The open item is the list/rose guard instance (it currently proves only the weaker
`guard_solutions_at`), which is why the existing theorem uses two guards.

## Not examined / not confirmed
- Whether the list guard proof can be lifted to `guard_environment` form.
- Legacy/ files; SetModelInstantiation route beyond the ModelNoInductives:91 finding.
- Public sealed files other than `direct_consistency_gen` not re-derived individually.
- Removing gcc was probed by a `Hide` wrapper / deletion in scratch copies, not by a real refactoring;
  `LeanReplayDirect.v:23` failed in the probe only by an elaboration artefact.

## Outcome (run 335)

Commits on local `guard-interface` (not pushed): d35677411 (stage 1, gcc removal), 5955b2099
(stage 2, one-guard corollaries), plus this note/design/r335.

### Stage 1 — gcc removed from the direct route
`{gcc : GuardCheckerCorrect}` removed (binders, `(gcc:=gcc)`, positional `@... gcc` args) from
ModelGlobal, ModelBlocks, ModelRelBlock, ModelAxioms, ModelNestedGlobal, ModelGenericBlocks,
ModelRealizedEnv, ModelLeanGuard (Section Sound), Instance/{ModelNestedShape, ModelNestedShapeC,
NestedDirectConsistency, NestedGuardDirect, NestedListGuardDirect, GuardInterface}; positional call
sites adjusted in LeanReplayDirect.v (:23, :54, :66), NestedListGuardDirect.v (:386, :468/472/499/503),
Legacy/Pipeline/ModelNestedBornAr.v (:162, :184: `@G.block_ok_arities` / `@G.arities_rec_sound` take one
`_` fewer), tests/Inductive/{ModelBlockNTests, ModelNestedShapeTests}.v, tests-long/TypingEnvModel.v.
Sealed files (ConsistencySpec, CheckerConsistencySpec, Consistency, ConsistencyDirect,
CheckerConsistency) have an empty diff; ConsistencyDirect's section `{gcc}` is now simply unused.

Genuine gcc uses kept: Core/ModelNoInductives.v:91 `annotated_wf_smash` (SetModelInstantiation route);
`PCUICWeakeningEnvTyp.comparison_positivity_stable` (pcuic/, :1057) needs gcc to give `PositivityStable`
for the production criterion — hence tests/Inductive/ModelNestedShapeTests.v
`list_ale_tk_env_model_pcuic`/`list_rose_env_model_pcuic` keep `{gcc}`; tests/Guard/ModelRecursorFamily.v
:132/:147; PCUICFixElimGuardSemanticsCorrect.v:2086 and :17542/:17663; Guard/ReplayWitness.v:25;
SetModelInstanceSpecification `guard_correct`; Legacy (not examined beyond the build).

`guard_solves_consistency` now: `{cf gc pc} {pst : PositivityStable} {psh : PositivityShape} {spines}
{GS : GuardSolves gc pc spines}`. pst and psh remain because they are used: pst by the wf/weakening
part of `env_model_wf_semantic`/`model_positivity_sound`, psh by `shape_env_autoc` (comparison positivity of
constructors from `on_inductive`).

### Stage 2 — one-guard corollaries
GuardInterfaceCore now includes `NestedGuardDirectCore` (superset) so LeanReplayDirect can use it as `D`.
New in GuardInterface (Section Generic): `guard_solves_env_model`, `guard_solves_typing_model`,
`guard_solves_empty_inductive`. New in LeanReplayDirect (old theorems unchanged):
`replay_guard_solves` (GuardSolves of the replay guard at any `spines`: fix part from
`R.replay_solutions_in`, cofix part from `R.replay_semantic_guard_sound`), and in Section OneGuard
(`{pc} {pst} find {psh : PositivityShape (gc := replay_guard find) pc}`): `replay_env_model_one`,
`replay_consistency_one`, `replay_empty_inductive_one`, all at `spines := false` (fields side condition
vacuous; using `replay_semantic_guard_sound` directly would force `spines = true` and hence
`Forall declaration_constructor_fields` on the whole environment).

Hypothesis comparison. Old (Section Extension): retro empty, `Σ.1 = top ++ bottom`, bottom `wf` under the
STRUCTURAL guard, `axiom_free bottom`, `direct_okb bottom`, `Forall is_definition top`, `wf_ext Σ` under
the replay guard at `pc := pcuic_positivity_criterion` (at the structural guard). New: retro empty,
`wf_ext Σ` under the replay guard only, `axiom_free Σ.1`, `direct_okb Σ.1` (whole env; top may contain
inductives), and the two positivity laws for the pair (replay guard, pc). The laws are NOT discharged for
the production criterion (probe design/r335/probe-replay-laws.*): at `pc := pcuic_positivity_criterion`
over the replay guard `PositivityShape` resolves but `PositivityStable` needs `GuardCheckerCorrect` of the
replay guard (not available); at the old pc (over the structural guard) `PositivityStable` resolves but
`PositivityShape (gc := replay_guard)` does not (`convSpec0 typing` depends on the guard). So "wf_ext under
the replay guard only" holds modulo these laws; discharging one of them is open.

### Verification
make -j8 0; make -f Makefile.rocq -q real-all 0; make -j8 tests 0 (after each stage); check-build-coverage 0;
layer checks 0 bad deps (22 / 65 / 76+218 / 125); root Print Assumptions = r332 PA.after (filtered diff
empty); new theorems PA (design/r335/PA.out.txt): only Z.*, Ch.ZFchoice and primitives. Perf (3 interleaved
runs, o=120, design/r335/perf.txt): ModelGlobal 7.70→7.74 s (+0.4%), ModelBlocks 5.93→6.15 (+3.9%),
ModelRelBlock 6.97→6.97 (0%), NestedDirectConsistency 10.06→10.17 (+1.0%). Long test
long-test-envmodel rc 0, transaction 118.22 s (ref ~124 s).
