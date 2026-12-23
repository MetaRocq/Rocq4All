# R336 — positivity laws in the guard-generic direct route

Branch `guard-interface` @ 0e514971c. Scoping run, plus one new fully proved probe file,
`theories/Inductive/Instance/GuardPositivity.v` (155 lines). No existing theory file was edited; the only
change outside the new file is one line in `_RocqProject.in`.

**Verdict: easy.** The direct route never needs the *production* positivity criterion inside the model.
It needs only semantic constructor positivity (`postel`), which is syntactic and does not depend on the guard.
Production `wf_ext` implies `wf_ext` at a guard-independent criterion built from `postel`, and that holds for
**every** guard. At that criterion `PositivityStable` is trivial and `ModelPositivityShape` follows from
`on_inductive`. The probe proves `replay_consistency_production`: direct consistency for the Lean replay guard
at `pcuic_positivity_criterion (R.replay_guard find)`, with no positivity hypothesis.

## Q1 — definitions and where the guard enters

| item | location | guard dependence |
|---|---|---|
| `PositivityCriterion` | common/theories/EnvironmentTyping.v:1300 | none (record of `positive_inductive`) |
| `comparison_positive_argument` / `_constructor` | EnvironmentTyping.v:1968 / :2055 | through the conversion parameter, used only by `cpa_nested` (`comparison_abstract_nested_constructor` :1712, `nested_capture_free`); `cpa_reduction` uses the guard-free `positivity_red` |
| `pcuic_positivity_criterion` | pcuic/theories/PCUICPositivityDefault.v:12 | `comparison_positivity_criterion (convSpec0 typing)`: the guard enters through `typing` inside `convSpec0` |
| `PositivityStable` | EnvironmentTyping.v:2103 | none in the class; the production instance `comparison_positivity_stable` (pcuic/theories/Typing/PCUICWeakeningEnvTyp.v:1057) needs full `GuardCheckerCorrect` |
| `PositivityShape` | setmodel/theories/Inductive/PositivityShape.v:11 | `psh_ctor` concludes `comparison_positive_constructor (convSpec0 typing)` from `on_inductive` at the ambient pc, so the pc and gc must agree |
| `ModelPositivityShape` | setmodel/theories/SetModelPositivitySpecification.v:53 | `mpsh_postel` concludes `postel`, which is syntactic (:41); gc enters only through the premise `on_inductive (lift_typing typing)` |

Where gcc enters `comparison_positivity_stable`: `comparison_positive_constructor_lookup` (WeakeningEnvTyp
:1037) discharges the conversion premise with `weakening_env_convSpec0_lookup` (:792). That lemma lives in a
section with `{gcc : GuardCheckerCorrect}` and goes through `weakening_env_all` (:700), the full
environment-weakening of typing. Typing derivations can contain `type_Fix`/`type_CoFix`, so it needs
`guard_extends` and the other guard fields. No smaller subclass is visible without re-proving `weakening_env_all`
for a restricted guard.

Run 335 observed the deadlock. `pc` over replay makes psh available but pst needs replay gcc. `pc` over
structural makes pst available but psh at gc := replay fails, because `on_inductive` at gc := replay does not
give structural-guard comparison positivity.

## Q2 — what the direct route takes from positivity

1. **Shape.** psh is consumed in exactly one place: `comparison_model_postel` (ModelGlobal.v:1858-1870), which
   becomes the instance `comparison_model_positivity_shape : ModelPositivityShape` (:1873).
   `model_positivity_sound` (ModelBlocks.v:1093) and everything downstream take `{psh : ModelPositivityShape}`,
   that is, only `postel`. `postel_of` / `mpos_of_comparison` (ModelRecursive.v:198/:85) are generic in gc.
   Under `plain_tel` (forced by `direct_okb` through `plain_positivity`), the `cpa_nested` case, the only one
   that uses conversion, is refuted. So the comparison derivation is turned into `postel` without ever using
   conversion facts.
2. **Stability.** pst is a section variable of the whole `PCUICWeakeningEnvTyp` AbstractPositivity section
   (:32-1010): `weakening_on_global_decl_gen` (:145), `weaken_lookup_on_global_env` (:244), `declared_*_inv`,
   `on_declared_*`. The model reaches these through `env_model_wf_semantic` (ModelBlocks.v:1147),
   `solves_typing_model`, and so on. It is used to move `on_inductive` (including its positivity field) from
   a prefix environment to an extension. The model never inspects the result of the transported positivity
   field except through (1).
3. **`direct_okb` alone is not enough.** `plain_positivity` / `plain_tel` (SupportedSpec.v:94/99) constrain only
   the *shape* of recursive arguments. They do not check product domains or conclusion indices for block
   occurrences. So the semantic content of the criterion (block-free domains and indices) has to come from
   `wf`. What `wf` must provide is exactly `postel` per constructor. That is a closed, syntactic property, stable
   under any environment change.

**Answer to Q2.** Once `direct_okb` holds, the direct route uses positivity only through `mpsh_postel`, the
syntactic semantic positivity `postel` of each constructor telescope; the typed comparison criterion is needed
only as the source of `postel` (through `postel_of`, generic in the guard, with the nested case refuted by
`plain_tel`). `direct_okb` itself does not imply `postel` (product domains and indices are unchecked), so `wf`
must supply it, and the pervasive `PositivityStable` requirement exists only because pcuic's
environment-weakening lemmas transport the criterion. Taking the criterion to be `postel` itself makes stability
trivial and shape immediate, and production `wf_ext` transfers to it for every guard.

## Q3 — candidate fixes

- **(a) Prove the `PositivityStable` field for an arbitrary guard without gcc.** For the *production* criterion
  this is unsound to attempt cheaply. The conversion premise of `cpa_nested` is `convSpec0 typing`, and moving
  it to an extension is `weakening_env_convSpec0_lookup`, which needs `weakening_env_all` and so the full
  guard `extends`/raise/... laws. A sub-class would have to restate `weakening_env_all` for typing derivations.
  That is deep, touches pcuic, and the replay guard would still have to prove `guard_extends`, which is what
  run 335 could not do. **Not recommended.** It is also unnecessary: see (c').
- **(b) Guard-independent shape, or transfer between guards.** A "derivation without `type_Fix`/`type_CoFix` is
  valid under any guard" lemma is plausible, since the guard appears only in those two rules plus wf
  conditions. But `on_inductive` derivations go through `convSpec0`, which quantifies over typings of
  arbitrary terms, and the environment's definitions may contain fixpoints. A monotonicity proof would be a new
  pcuic induction over all of typing: **deep**. The variant "state the shape law with an untyped conversion"
  is what the recommended fix does in its strongest form: it drops conversion altogether and states `postel`.
- **(c) pc over structural for declarations, gc for definitions, one `wf_ext`.** This is well typed (`wf_ext`
  takes pc and gc separately: `@wf_ext (pcuic_positivity_criterion structural) cf replay Σ`), and it is what the
  rose/list theorem does. But psh then needs `on_inductive` at gc := replay to give structural-guard
  comparison positivity: the same block as run 335. It works only through a guard-transfer lemma, which is
  (b). **Not recommended.**
- **(c') Recommended: a guard-independent criterion built from `postel`.** Sound, and proved in the probe. See Q4.
- **(d) Drop both laws, using `direct_okb` / `wf` only.** `direct_okb` cannot supply `postel` (Q2.3).
  Strengthening `plain_positivityb` to check block-freeness of domains and indices would make
  `direct_okb -> postel` syntactic. That would let the route use `no_positivity`-style or any criterion, but it
  changes the checker, its spec and decidability proofs (SupportedDec.v:133), and could reject environments
  that pass today. pst still cannot be dropped outright: pcuic's weakening lemmas take it as a section
  variable. (c') gets the same effect with no checker change.

## Q4 — recommended fix, exact statements (all proved in the probe)

File `theories/Inductive/Instance/GuardPositivity.v`, functor `GuardPositivityF Z C` (it instantiates
`LeanReplayDirect Z C` as `LR`):

```coq
Definition postel_positivity_criterion : PositivityCriterion :=
  {| positive_inductive _ kn md :=
       forall i body j cd Δ s t,
         nth_error md.(ind_bodies) i = Some body ->
         nth_error body.(ind_ctors) j = Some cd ->
         cd.(cstr_type) = it_mkProd_or_LetIn Δ s t ->
         plain_tel kn Δ ->
         postel kn md i (List.rev Δ) t |}.

#[export] Instance postel_positivity_stable : @PositivityStable postel_positivity_criterion.

Lemma postel_accepts_production {cf} {gc} Σ kn md :
  @positive_inductive (@pcuic_positivity_criterion cf gc) Σ kn md ->
  @positive_inductive postel_positivity_criterion Σ kn md.          (* via postel_of, any gc *)

Lemma wf_ext_postel {cf} {gc} (Σ : global_env_ext) :
  @wf_ext (@pcuic_positivity_criterion cf gc) cf gc Σ ->
  @wf_ext postel_positivity_criterion cf gc Σ.                       (* wf_ext_production_transfer *)

#[export] Instance postel_model_positivity_shape {cf} {gc} :
  @ModelPositivityShape cf gc postel_positivity_criterion.          (* staged case: no ctors; else cstr_eq *)

Section PostelGeneric.
Context {cf} {gc} {spines : bool} {GS : @GuardSolves cf gc postel_positivity_criterion spines}.
(* postel_env_model_wf, postel_model_ax, postel_typing_model: copies of GuardInterface's
   env_model_wf_solves / solves_model_ax / solves_typing_model with pc := postel. *)
Theorem production_consistency (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf gc) cf gc Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  (spines = true -> Forall (fun d => declaration_constructor_fields d.1 d.2) Σ.1.(declarations)) ->
  Sort.is_propositional s = true ->
  @typing cf gc Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
End PostelGeneric.

Theorem replay_consistency_production {cf} find (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf (R.replay_guard find)) cf (R.replay_guard find) Σ ->
  axiom_free Σ.1 -> direct_okb Σ.1 = true ->
  Sort.is_propositional s = true ->
  @typing cf (R.replay_guard find) Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
(* := production_consistency (GS := replay_guard_solves (pc := postel_positivity_criterion) find false) *)
```

This works because `replay_guard_solves` (LeanReplayDirect.v:96) is already pc-generic, so it can be
instantiated at the postel criterion. `Print Assumptions LR.replay_consistency_production` (inside a functor
`T Z C`) lists only the `Z`/`C` functor parameters and Rocq's primitive int/float/string axioms.

### Stage plan

| stage | content | files | size | risk |
|---|---|---|---|---|
| S0 (done) | probe: criterion, stability, transfer, shape, generic consistency, replay corollary | new `Instance/GuardPositivity.v` | 155 lines | none |
| S1 | weaken GuardInterface `Section Generic` from `{pst} {psh : PositivityShape}` to `{pst} {mpsh : ModelPositivityShape}`; existing callers still resolve via `comparison_model_positivity_shape` | GuardInterface.v | ~5 lines | low (instance resolution); it removes the S0 copies |
| S2 | add `production_*` wrappers (consistency, env_model, empty_inductive) in GuardInterface or GuardPositivity, pc := production, proved by `wf_ext_postel` + the generic theorem at pc := postel | GuardInterface.v or new file | ~40 lines | low |
| S3 | restate LeanReplayDirect `Section OneGuard` (`replay_env_model_one`, `replay_consistency_one`, `replay_empty_inductive_one`) at `pcuic_positivity_criterion (R.replay_guard find)` with no `pst`/`psh` context, via S2; keep the old ones or delete them | LeanReplayDirect.v | ~30 lines | low; signature change of the `_one` theorems (no sealed public statement uses them, as far as checked) |
| S4 | optional: same transfer for `SetModelInstantiation` instances (could drop the closed_replay gcc for pst) | SetModelInstantiation.v | ~20 lines | low/medium |

Estimate: S1-S3 in one short run (around 1 hour); perf impact nil, since ModelGlobal and ModelBlocks are not
touched. The new file compiles in about 11 s.

**Sealed public statements.** These are unchanged by S0-S3: GuardInterface's generic theorems only get a weaker
hypothesis (S1), and the replay theorems gain strictly fewer hypotheses.

**Rose/list guard.** `NestedListGuardDirect.direct_consistency_guard_gen` (:451) pins pc to
`pcuic_positivity_criterion structural_guard_checker` for both `wf` (bottom) and `wf_ext` (at gc :=
`list_nested_guard`), and gets pst/psh from the structural instances through the old two-guard
`env_model_wf_nestedc_guard`. It is not blocked, so it does not need the fix. It would benefit only if restated
over `GuardSolves` at pc := production over `list_nested_guard`, the same S2 wrapper. Not done here.

## Q5 — probe

`setmodel/theories/Inductive/Instance/GuardPositivity.v`, registered in `_RocqProject.in`.
`make -j8` rc 0, `make -f Makefile.rocq -q real-all` rc 0, hygiene grep empty.

## Not examined / not confirmed

- Whether some sealed or public statement outside GuardInterface/LeanReplayDirect/NestedListGuardDirect
  mentions `PositivityShape` in a way S1 would change (grep before S1).
- No closed instance for a concrete `find` (e.g. empty hints) was built. The replay corollary's hypotheses are
  the production `wf_ext` plus `direct_okb`, so satisfiability reduces to existing ones.
- The spines = true variant was not exercised for replay (`replay_guard_solves ... false` only).
- (a)/(b) sizes are judgements from reading `weakening_env_all`'s dependencies, not attempted proofs.
- Perf was not re-timed: no existing file was changed.

## Outcome (run 337: S1-S3 done)

- **S1.** `GuardInterface` `Section Generic` now assumes `{pst : PositivityStable} {mpsh : ModelPositivityShape}`
  instead of `{psh : PositivityShape}`. Existing `PositivityShape` users resolve `mpsh` through
  `comparison_model_positivity_shape`. The only callers outside the file were the three `_one` theorems (an `_`
  replaced `psh`). The S0 copies `postel_env_model_wf`, `postel_model_ax`, `postel_typing_model` and
  `postel_consistency` are gone; `production_consistency` (unchanged statement) is `guard_solves_consistency` at
  the postel criterion after `wf_ext_postel`. The sealed files have an empty diff.
- **S2.** In `GuardPositivityF`, `Section PostelGeneric` (`{GS : GuardSolves gc postel_positivity_criterion
  spines}`): `production_env_model` (premise `wf` at `pcuic_positivity_criterion` under gc; new transfer lemma
  `wf_postel`), `production_typing_model : TypingModel Σ` and `production_empty_inductive`. All have the same
  premises as `production_consistency`.
- **S3.** To avoid the import cycle, `GuardPositivityF` now does `Include GuardInterfaceCore Z C` and no longer
  depends on `LeanReplayDirect`. `LeanReplayDirect` takes `Module D := GuardPositivityF Z C`, and `_RocqProject.in`
  lists GuardPositivity before LeanReplayDirect. `Section OneGuard` of `LeanReplayDirect` (context only
  `{cf} (find)`) now holds `replay_env_model_production`, `replay_consistency_production` (moved from
  GuardPositivity, same statement) and `replay_empty_inductive_production`. These are proved from `production_*`
  with `replay_guard_solves (pc := postel_positivity_criterion) find false`. `replay_env_model_one`,
  `replay_consistency_one` and `replay_empty_inductive_one` are deleted (no test used them). The two-guard
  `replay_consistency` / `replay_empty_inductive` are untouched.
- **Assumptions.** `design/r337/PA.v.txt` produces `PA.out.txt` (`rocq repl $(grep -- '^-R' _RocqProject | tr '\n' ' ')
  < design/r337/PA.v.txt`). Each of the 8 theorems lists 26 `Z.*`, `Ch.ZFchoice` and Rocq's primitive
  int/float/string axioms. The root theorems (`design/r335/PA-root.v.txt`) match `design/r332/PA.after.txt` after
  filtering the banner and loading lines. The only remaining lines are the three "Module ... is declared/defined"
  echoes, which the archived file does not contain.
- **Not done.** S4 of the stage plan (SetModelInstantiation transfer) and the rose/list restatement.
- **Verification.** `make -j8` rc 0, `make -f Makefile.rocq -q real-all` rc 0, `make -j8 tests` rc 0,
  `check-build-coverage.py` rc 0, hygiene grep empty. Compile time (3 interleaved runs, `OCAMLRUNPARAM=o=120`,
  `design/r337/perf.txt`, mean s, base 049fa8a7e to S3): GuardInterface 9.01 to 8.99, LeanReplayDirect 10.34 to
  10.25, GuardPositivity 10.51 to 9.13 (now it includes GuardInterfaceCore instead of applying LeanReplayDirect).
