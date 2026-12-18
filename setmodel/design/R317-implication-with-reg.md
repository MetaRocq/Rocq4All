# Run 317: the old gate implies the direct gate, with hypothesis `nested_reg_ok`

File: `theories/GateImplication.v` (functor `GateImplication Z C`, `E := ModelNestedEnv`,
`D := NestedDirectConsistencyCore`).

## Final statement

```coq
Fixpoint nested_reg_ok φ (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => nested_reg_ok φ rest
  | (kn, InductiveDecl md) :: rest =>
    (E.plain_blockb kn md = false ->
     E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md = true ->
     D.nested_okcb φ rest kn md = true) /\ nested_reg_ok φ rest
  end.

Theorem mvp_env_okb_direct_okb (Σ : global_env) :
  E.mvp_env_okb Σ.(declarations) = true ->
  D.cont_okbA (D.valtC Σ.(universes).2) (Some Σ.(universes).2) Σ.(declarations) = true ->
  nested_reg_ok Σ.(universes).2 Σ.(declarations) ->
  D.direct_okb Σ = true.
```

A fourth premise, `plain_proofs_ok`, existed between the rebase onto the `Acc` change
of the plain gate and the removal of `sprop_elim_proofsb` from the direct gate
(`nested_env_okcb`, `env_chk`, `nested_env_okb`). Neither gate asks
`sprop_elim_proofsb` now, and the theorem has its original three premises.

## The hypotheses

- `mvp_env_okb`: the old gate.
- `cont_okbA`: every later name is fresh against the containers registered by
  `cs_ofA (valtC φ)`. The old gate never checks this. It is not independent
  of typing: `F.cont_okbA_wf` (Mutual/Instance/ContFreshTyped.v) derives it
  from `wf Σ`, and `mvp_env_okb_direct_okb_wf` is the theorem above with
  `wf Σ` in place of this hypothesis. For that proof `valtC` got one more
  decidable conjunct (the `wfm` check of the entry's domains against its own
  name, the one `reg_okb` already had).
- `nested_reg_ok`: on each inductive block that fails `plain_blockb` and is accepted
  by a nested disjunct of the old gate (closed mode `mvp_nested_okb` or capture mode
  `mvp_nested_cap_okb`), the direct registration check `nested_okcb` holds at the
  environment's constraints. Blocks accepted by the plain disjunct and constants
  impose nothing.

The two facts below were conjuncts of the direct per-block check. Neither is one any
more (`supported_declb` was removed when typing started to give `supported_decl`); they
are kept as lemmas:
- `supported_declb`: from `nested_okcb`, whose first conjunct is `rel_blockb`
  (`nested_okcb_rel_blockb`, `nested_okcb_supported_declb`).
- `sprop_elim_proofsb`: from `mvp_source_shapeb`, the first conjunct of both
  nested disjuncts (`mvp_source_shapeb_sprop_elim`, moved here from
  `tests/Nested/GateGapWitnesses.v`; `mvp_nested_okb_sprop_elim`,
  `mvp_nested_cap_okb_sprop_elim`; combined in `mvp_nested_direct_blockb`).

## Relation to the run-309 statement

- `nested_gap_ok_nested_reg_ok : ind_decls_all supported_decl decls ->
  nested_gap_ok φ decls -> nested_reg_ok φ decls`
  (the first premise was added when `supported_declb` left the direct check; it holds
  on every well-formed environment, `SupportedTyped.wf_supported`).
- `nested_reg_ok_nested_gap_ok : mvp_env_okb decls = true -> nested_reg_ok φ decls -> nested_gap_ok φ decls`.
  Under the old gate the two hypotheses are equivalent. The new theorem is proved
  from `mvp_env_okb_direct_okb_restricted` with this lemma, and the restricted
  theorem follows from the new one with `nested_gap_ok_nested_reg_ok`.
- Boolean version: `nested_reg_okb`, with `nested_reg_okb_spec` (`= true -> nested_reg_ok`)
  and the converse `nested_reg_ok_nested_reg_okb`. On a concrete environment the
  hypothesis is discharged by `apply nested_reg_okb_spec; vm_compute`.

## Why `nested_reg_ok` cannot be dropped

The full implication `mvp_env_okb -> direct_okb` is false, and so is
`mvp_env_okb -> cont_okbA -> direct_okb`:
- `tests/Nested/GateImplicationCounterexample.v`, `wtree_Σ` (run 309): container `WTree`
  that `valtC` does not register.
- `tests/Nested/GateGapWitnesses.v`, `pb1tree_Σ` (run 315/316): `mvp_env_okb` holds
  (`pb1tree_Σ_old_gate_G`), `cont_okbA` holds (`pb1tree_Σ_cont`), `direct_okb` is false,
  and `pb1tree_Σ_not_reg : ~ nested_reg_ok ...` (through `nested_reg_okb = false`).
  R316 explains why this domain shape is not registered (open domains).

Accepted example: `pp2tree_Σ_direct_via_reg` applies `mvp_env_okb_direct_okb`
with all three hypotheses discharged by computation.

## Assumptions

`design/r317/PA.out.txt` (source `PA.v.txt`): only the primitive int/float/string
axioms of the vm_compute stack, which is the same axiom set as `design/r309/PA.out.txt`.
There are no project axioms.
