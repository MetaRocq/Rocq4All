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
`on_global_env_ext_empty_ext`. RecursorDirect was not chosen: it needs the
environment split as definitions on top of a `structural_guard_checker`-wf
inductive bottom, i.e. a guard-transfer lemma that does not exist.

## Non-vacuity

`ReadbackConsistencyTests`: on `NatEnv.env0` (from `ReplayClosedNat`), the
computable checks hold by `vm_compute` and `recursor_wf_consistency` gives
consistency with only `em_hyp` left. No concrete `run_with ↦ Some` run
exists, so the readback-level statement is not exercised on a concrete
input.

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
