# R339: readback acceptance to set-model consistency

New files: `guard/Nested/Instance/ReadbackConsistency.v` (theorems),
`guard/Nested/Regressions/ReadbackConsistencyTests.v` (non-vacuity).
Print Assumptions: `design/r339/PA.out.txt` (script `design/r339/PA.v.txt`).

## Final statement (functor `ReadbackConsistency (Z : IZFU) (C : ChoiceOp Z)`, `Context {cf}`)

```coq
Theorem readback_consistency
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) raw checked :
  ReadbackPipeline.reconstructed raw ↦ Some checked ->
  checked.(TE.retroknowledge) = Retroknowledge.empty ->
  template_axiom_freeb checked = true ->
  ∥ ∑ Σ : global_env,
    Box (trans_global_env Σ = Some checked) *
    @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ *
    (S.D.direct_okb Σ = true -> constructor_fieldsb Σ = true ->
     (forall na s t, Sort.is_propositional s = true ->
       @typing cf RecursorView.checker (empty_ext Σ) [] t
         (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False) *
     (forall ind u args t md id, declared_inductive Σ ind md id -> id.(ind_ctors) = [] ->
       @typing cf RecursorView.checker (empty_ext Σ) [] t (tInd ind u args) -> False)) ∥.
```

Also `main_consistency` (the whole `ReadbackPipeline.main`, splitting via the
assumption-free `main_branches`) and the PCUIC-level
`recursor_wf_consistency` / `recursor_wf_empty_inductive`.

## Premises

| premise | class |
|---|---|
| `kernel : direct_kernel_assumptions` (RecursorView guard, production criterion) | named meta-assumption (same one `ReadbackPipeline.main_sound` takes) |
| `em : em_hyp` | named meta-assumption (SProp, about the set model) |
| `reconstructed raw ↦ Some checked` | the checker run (RecursorView branch) |
| `checked.(retroknowledge) = Retroknowledge.empty` | computable, on `checked` (decidable equality) |
| `template_axiom_freeb checked = true` | computable, on `checked`; transported to PCUIC `axiom_freeb Σ` by `trans_axiom_freeb` |
| `S.D.direct_okb Σ = true` | computable boolean, but on the PCUIC witness `Σ`, not on `checked` |
| `constructor_fieldsb Σ = true` | computable boolean (new, with `constructor_fieldsb_spec`), on the PCUIC witness `Σ` |
| `Sort.is_propositional s = true` | computable |

Flagged gap (not a blocker, kept explicit): `direct_okb` and
`constructor_fieldsb` inspect PCUIC declarations; there is no Template-side
decider nor an inversion lemma for `trans_global_env`, so they are stated
on the existential `Σ` with `trans_global_env Σ = Some checked`. A
Template-side mirror plus transport lemma (as done for axiom freeness)
would move them onto `checked`.

## Coverage

- RecursorView first disjunct of `ReadbackPipeline.run`: fully covered.
- ScopedDescent fallback (`reconstructed raw ↦ None`): NOT covered;
  `main_consistency` returns it as an explicit, uninterpreted disjunct.

## Route

GuardSolves: `ReadbackSolves.original_recursor_consistency em`
(`production_consistency` with `spines = true`) at guard
`RecursorView.checker`, the same guard and production positivity criterion
as the `wf` from `ReadbackEnvironment.run_with_sound`; `wf → wf_ext` via
`on_global_env_ext_empty_ext`. The concrete-model wrapper in
`RecursorDirect` needs a split into definitions above a structurally
checked inductive environment. The generic wrapper used below avoids
this split by assuming pair induction.

## Non-vacuity

`ReadbackConsistencyTests`: on `NatEnv.env0` (from `ReplayClosedNat`), the
computable checks hold by `vm_compute` and `recursor_wf_consistency` gives
consistency with only `em_hyp` left. The later `void_run` regression below
exercises the readback-level statement on a concrete input.

## Print Assumptions (summary of `design/r339/PA.out.txt`)

No project axioms, no admits. Beyond Rocq primitive-type axioms
(PrimInt63/PrimFloat/PrimString/Uint63 specs, from the Lean import code):
- `main_branches`, `readback_consistency`, `main_consistency`: also
  `ProofIrrelevance.proof_irrelevance` (already used by the pipeline).
- `recursor_wf_consistency`, `recursor_wf_empty_inductive`,
  `readback_consistency`, `main_consistency`, `nat_recursor_consistent`:
  the functor parameters `Z.ZF*` (IZFU) and `Ch.ZFchoice`.
- `trans_axiom_freeb`, `constructor_fieldsb_spec`, `nat_checks`: primitives only.

`direct_kernel_assumptions` and `em_hyp` are hypotheses of the theorems, not axioms.

## Run 340: side conditions on `checked`

Script and output: `design/r340/PA.v.txt`, `design/r340/PA.out.txt`. Decision record:
`setmodel-resume/r340/NOTES.md`.

Final statement (same functor/section; the old `readback_consistency` is kept and
the new one is derived from it):

```coq
Theorem readback_consistency_checked
    (kernel : direct_kernel_assumptions (gc:=RecursorView.checker)
      (pc:=@pcuic_positivity_criterion cf RecursorView.checker))
    (em : S.D.em_hyp) raw checked :
  ReadbackPipeline.reconstructed raw ↦ Some checked ->
  checked.(TE.retroknowledge) = Retroknowledge.empty ->
  template_axiom_freeb checked = true ->
  template_params_freshb checked = true ->
  ∥ ∑ Σ : global_env,
    Box (trans_global_env Σ = Some checked) *
    @wf (@pcuic_positivity_criterion cf RecursorView.checker) cf RecursorView.checker Σ *
    (constructor_fieldsb Σ = true ->
     (forall na s t, Sort.is_propositional s = true ->
       @typing cf RecursorView.checker (empty_ext Σ) [] t
         (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False) *
     (forall ind u args t md id, declared_inductive Σ ind md id -> id.(ind_ctors) = [] ->
       @typing cf RecursorView.checker (empty_ext Σ) [] t (tInd ind u args) -> False)) ∥.
```

Also `main_consistency_checked` (same shape as `main_consistency`).

| premise | evaluated on |
|---|---|
| `checked.(retroknowledge) = Retroknowledge.empty` | `checked` |
| `template_axiom_freeb checked = true` | `checked` (transport `trans_axiom_freeb`) |
| `template_params_freshb checked = true` (new) | `checked` (transport `trans_params_freshb`: exact, `no_ind_occ` is erasure invariant) |
| `S.D.direct_okb Σ` | removed: implied by `params_freshb Σ` and `constructor_fieldsb Σ` (`plain_direct_okb`: every block is `plain_positivityb`) |
| `constructor_fieldsb Σ = true` | still the PCUIC witness `Σ` |

Why `constructor_fieldsb` cannot move: `trans_global_env` erases `tUp`/`tUpA`
and `tApp` annotations, while `prod_ind_shape` rejects them.
`ReadbackConsistencyTests.fields_not_erasure_invariant` (vm_compute) exhibits
`env1` (field of `S` is `tUp g_sort g_sort natT`) with
`trans_global_env env1 = trans_global_env env0`, `constructor_fieldsb env0 = true`,
`constructor_fieldsb env1 = false`. Hence no function of `checked` equals
`constructor_fieldsb Σ`. (`env1` is not shown to be well formed, so this does not yet
rule out a sound one-way mirror on accepted environments.)
Missing lemma (needs edits in safechecker/ and guard/ readback, outside this run's scope):
`run_with_sound_canonical : run_with RecursorView.decision raw ↦ Some checked ->
∥∑ Σ, wf Σ * Box (trans_global_env Σ = Some checked) * Box (fields_canonical Σ)∥`, where
`fields_canonical` means no `tUp`/`tUpA`/`tApp`-over-`tInd` on constructor field spines, plus
`fields_canonical Σ -> trans_global_env Σ = Some checked -> template_constructor_fieldsb checked = constructor_fieldsb Σ`.
Estimate: several hundred lines, threaded through `ReadbackEnvironment.step` and `C.select_sound`.

Relation to the old theorem: neither implies the other formally. The new one needs
`params_freshb`; the old one needs `direct_okb Σ`. They differ only on an environment whose
parameters mention the block being declared but which `nested_okcb` still accepts. That should
not happen under `wf`, since parameters are typed before `kn` is declared, but this is NOT proved.

Non-vacuity: `ReadbackConsistencyTests.nat_template_checks` evaluates
`template_axiom_freeb` and `template_params_freshb` with `vm_compute` on the translation of `env0`
(`trans_global_env env0 = Some _`).

## Run 341: every side condition on `checked`

How the witness Σ is built: `run_with_sound` takes Σ = `mk_global_env raw.universes ds raw.retro`,
where `ds` comes from `declarations_sound`. For each block, `step` uses the readback candidate
`C.select … kn m = Some a` verbatim if there is one. Otherwise it falls back to the existential
witness of the safechecker's `nested_inductive_sound_at`, whose syntactic shape is not determined.
`declarations_sound` already returns `agrees cache ds` (lookup inclusion of the readback cache
in `ds`), and `run_with_sound` threw that away. The smallest change keeps it, plus the fact that
the cache depends on `checked` alone.

New in `ReadbackEnvironment.v` (additive):
- `replay` re-runs `extend` over Template declarations.
- `declarations_cache` : `declarations raws ↦ Some (decls, cache) -> cache = replay decls`.
- `fields_canonical cache Σ := forall kn d, lookup_global cache kn = Some d -> lookup_env Σ kn = Some d`.
- `readback_cache checked := replay decide checked.universes checked.retroknowledge checked.declarations`.
- `run_with_sound_canonical` is `run_with_sound` plus `Box (fields_canonical (readback_cache checked) Σ)`.

New in `ReadbackConsistency.v` (additive):
- `template_constructor_fieldsb checked`: every inductive of `checked` has its readback-cache entry
  as an `InductiveDecl`, with `plain_telb` constructor fields.
  This is a boolean on `checked`. It is not a purely syntactic Template check: it replays the readback.
  It is false if some block of `checked` was only accepted through the safechecker fallback.
- `fields_canonical_fieldsb` gives `constructor_fieldsb Σ` from canonical fields, `trans`, the boolean
  and `NoDup` of names (which follows from `wf`).
- `readback_consistency_output` and `main_consistency_output` take as premises: retro empty,
  `template_axiom_freeb`, `template_params_freshb` and `template_constructor_fieldsb`, all on `checked`.

Test: `ReadbackConsistencyTests.nat_output_checks` checks all four by `vm_compute` on
`trans_global_env env0`. Print Assumptions output: `design/r341/PA.out.txt`.
A purely syntactic decider (characterising `NestedReadback.read` output) is not done.

Run 341 verification: top-level `make -j16 setmodel` and `make -j16 guard`, setmodel `make -j8`,
`real-all -q`, `make -j8 tests` and the coverage script all exit 0.
`make -C pipeline readback_checker.exe` fails during extraction ("The informative inductive type prod has a
Prop instance"). It fails the same way with the base (ff2e2cb15) `ReadbackEnvironment.v` recompiled, so this
run did not cause it. Probe timings (one run each, before -> after): `ReadbackEnvironment.v` 10.1 s -> 14.5 s;
`ReadbackConsistency.v` 180.3 s -> 135.0 s (the before run was probably on a loaded machine).

## Nested readback with `spines = false`

`readback_nested_consistency` applies
`RecursorDirect.original_recursor_generic_consistency` directly to the
well-formed witness returned by `run_with_sound_canonical`. Its additional
set-theoretic hypothesis is induction over components of ordered pairs.
Membership induction implies this hypothesis via
`Fold.pair_induction_of_foundation`. The plain theorem still needs only the
original kernel assumptions and membership excluded middle.

The output checks are empty retroknowledge, `template_axiom_freeb` and
`template_direct_okb`. The last walks declarations from newest to oldest.
It skips constants and checks each plain inductive against its cached
declaration. At the first nonplain inductive it recovers the complete
older suffix by name and runs the model's `direct_okb` on that block and
suffix. Missing entries cause failure. Lookup inclusion and unique names
identify each recovered declaration with the corresponding entry in the
witness, while translation preserves their order. This matters because
container and universe checks can inspect the older declarations.

`consistent_output` retains both conclusions for one PCUIC witness,
including the exclusion of inhabitants of declared empty types.
`main_nested_consistency` carries both conclusions through the streaming
import on the reconstruction branch. The scoped fallback remains separate.

`ReadbackConsistencyTests.void_run` proves that reconstruction returns
the input environment containing the single declaration of `Void`, an
inductive with no constructors. Both output theorems apply with computed
side conditions. The nested rose test checks a translation containing
`node : list rose → rose` and the wrapped size and addition definitions.
Both the translation and its kernel view pass the nested check and fail
the plain-field check. The cache now recovers ordinary `add` even below
the rose declaration. A let-bound local fixpoint outside the reader's
fragment exercises the missing-cache case. It prevents recovery of the
older suffix when placed below `rose` and leaves the check unaffected
when placed above it.

## Execution of the nested example

The two candidate-typing changes address distinct failures. The
implementation of `add` names an argument where its signature has an
anonymous binder. `lambda_target_sound` justifies this conversion using
product congruence with equal relevance, sorts, domain and codomain.
In `size`, a saturated successor constructor takes an application of a
local fixpoint. `constructor_sound` checks its arguments recursively
against the instantiated telescope. Both checks retain the existing
typing alternatives.

`RoseExecution.rose_run` proves definedness and the returned value of
`ReadbackPipeline.reconstructed`. Each declaration is checked in the
kernel view of the older declarations with the cache obtained by
replaying that prefix. The proof composes these partial computations
from `list` through `size`, using finite graph certificates and a rule
for suspended conversion probes. `rose_pipeline` then proves that
`ReadbackPipeline.run` succeeds without invoking the scoped fallback.

`ReadbackConsistencyTests.Nested.rose_consistent` supplies this execution
to `rose_if_reconstructed`. The direct kernel hypotheses, membership
excluded middle and pair induction remain explicit. No hypothesis about
successful readback or a pre-existing PCUIC witness is needed. This is
a proof for the concrete translated environment. It does not assert
termination on arbitrary inputs.

A fresh build of `pipeline/readback_checker.exe` with the patched
extraction plugin succeeded, as did the CLI and extracted readback tests.
