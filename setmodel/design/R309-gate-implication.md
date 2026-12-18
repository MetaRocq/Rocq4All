# R309: does the old gate imply the direct gate?

Question: does `mvp_env_okb Σ.(declarations) = true` (theories/Nested/ModelNestedEnv.v,
section AtNone1), together with the hypotheses of `checked_model` (retro empty,
`wf_ext` at `pcuic_positivity_criterion`/`structural_guard_checker`, `axiom_free`), imply
`direct_okb Σ = true` (theories/Mutual/Instance/NestedDirectConsistency.v)?

**Answer: no.** Shown by an explicit counterexample. The restricted implication that does hold
is proved, with the missing direct-gate facts as explicit hypotheses.

## The two gates

- Old gate, per inductive block: `plain_blockb kn md || mvp_nested_okb rest kn md ||
  mvp_nested_cap_okb rest kn md`, and recursion on the tail. Constants are skipped.
  - `plain_blockb = supported_declb && plain_positivityb` (until the `Acc` change it also
    contained `sprop_elim_proofsb`; strict propositions whose fields are supplied by the
    result indices are now plain).
  - `mvp_nested_okb` (closed mode) and `mvp_nested_cap_okb` (capture mode) contain neither
    `supported_declb` nor `sprop_elim_proofsb`.
- Direct gate = `cont_okbA (valtC φ) (Some φ) decls && nested_env_okcb φ decls`, with
  φ = `Σ.(universes).2`.
  - `cont_okbA`: every declaration name is fresh against the containers registered in its
    tail (`ce_freshb`: a different name, and the container parameter domains pass `wfm` with
    "≠ kn"). The old gate has no counterpart.
  - `nested_env_okcb`, per block: `plain_positivityb || nested_okcb φ rest kn md`
    (until the `Acc` change for nested blocks it also asked `sprop_elim_proofsb` of
    every block; until the kernel rule `onRecArgsIndependent` was extended it also had
    the conjunct `supported_declb`, which now follows from typing,
    `SupportedTyped.wf_supported`).
  - `nested_okcb` = `nested_okgb` over the registered containers `cs_ofA (valtC φ) (Some φ) rest`.

### Per disjunct
- Plain disjunct: it is the direct per-block check (`plain_blockb_direct`, no further
  premise; neither gate asks `sprop_elim_proofsb` any more).
- Closed-mode nested disjunct: does **not** imply `nested_okcb`. See the counterexample.
- Capture-mode nested disjunct: no implication was found. Of the 16 old-gate test envs, every
  capture-mode one also passes the direct gate, but no general proof was attempted after the
  refutation.
- Both nested disjuncts also lack `supported_declb`. This is a second
  possible gap; no concrete witness was built for it (run 317 derives it from `nested_okcb`).
- `cont_okbA`: deriving it from `wf` would need a lemma "typed term ⇒ `wfm (declared_name Σ)`"
  that does not depend on a model. The only version in the repo is bundled with the model
  soundness (`Pty`, ModelSound.v). `wfm` is also false on terms outside the fragment (e.g.
  `tCoFix`) that `wf` allows in parameter types. So it is kept as a hypothesis.

## Refutation search (probe)

- Ran the old gate, `cont_okbA` and `nested_env_okcb` (φ = empty) on the 16 test envs of
  tests/Nested/ModelNestedEnvTests.v.
- All 16 are old-accepted and have `cont_okbA` true. Only `wtree_env` and `uwtree_env` fail
  `nested_env_okcb`.
- Diagnosis for `Tree := node : WTree Tree -> Tree` with
  `WTree A := wnode : (nat -> WTree A) -> WTree A` (monomorphic):
  - `supported_declb`, `sprop_elim_proofsb`, `rel_blockb`, the body sorts, `kfree_from` and
    `recarg_okb` are all true. `plain_positivityb` is false.
  - `cs_ofA (valtC φ) (Some φ) rest = []`: WTree is not registered, because its recursive
    field is under a product. So `nested_okcb` is false.
  - Old gate: `mvp_nested_okb` is true (closed mode).

## Counterexample (tests/Nested/GateImplicationCounterexample.v)

`wtree_Σ := {| universes := ContextSet.empty; declarations := wtree_env; retroknowledge :=
Retroknowledge.empty |}`:
- `wtree_Σ_old_gate : mvp_env_okb wtree_Σ.(declarations) = true`
- `wtree_Σ_direct_gate : direct_okb wtree_Σ = false`
- `wtree_Σ_cont` (cont_okbA true) and `wtree_Σ_shape` (`nested_env_okcb` false)
- `wtree_Σ_axiom_free`, `wtree_Σ_retro`
- the same for the universe-polymorphic `uwtree_Σ`
- `wtree_Σ_gap : ~ nested_gap_ok ...`: the hypothesis of the restricted theorem fails here,
  so it cannot be dropped.

**Not formal: `wf_ext`.** The repo has no sound executable whole-environment checker and no
`wf` proof for a nontrivial environment. Evidence: module `Native` in the same file has the
Rocq kernel accept the same two definitions, and Rocq's nested positivity accepts nesting
through a container whose recursive field sits under a product. The PCUIC
`comparison_positivity_criterion` is meant to match it. So the refutation is formal for
"old gate + axiom_free + retro empty". Its `wf_ext` part rests on this evidence.

## Restricted statement proved (theories/GateImplication.v, functor GateImplication Z C)

```
Fixpoint nested_gap_ok φ (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl _) :: rest => nested_gap_ok φ rest
  | (kn, InductiveDecl md) :: rest =>
    (E.plain_blockb kn md = false ->
     E.mvp_nested_okb rest kn md || E.mvp_nested_cap_okb rest kn md = true ->
     direct_blockb φ rest kn md = true) /\ nested_gap_ok φ rest
  end.

Theorem mvp_env_okb_direct_okb_restricted (Σ : global_env) :
  E.mvp_env_okb Σ.(declarations) = true ->
  D.cont_okbA (D.valtC Σ.(universes).2) (Some Σ.(universes).2) Σ.(declarations) = true ->
  nested_gap_ok Σ.(universes).2 Σ.(declarations) ->
  D.direct_okb Σ = true.
```

Corollaries:
- `plain_env_nested_env_okcb`: `plain_envb decls = true -> nested_env_okcb φ decls = true`,
  with no further hypothesis. `plain_envb` asks `plain_blockb kn md` of every block.
- `plain_env_direct_okb`: `plain_envb` plus `cont_okbA` gives `direct_okb`.

**Weakenings (all stated explicitly, none from the allowed H):** `cont_okbA` and
`nested_gap_ok` (the hypothesis `plain_proofs_ok`, present between the `Acc` change of the
plain gate and its extension to the direct gate, is gone). The
wf/axiom_free hypotheses are not used.

**Final relationship (run 317, `design/R317-implication-with-reg.md`).** The theorem
`mvp_env_okb_direct_okb` replaces `nested_gap_ok` by the weaker `nested_reg_ok`: on
blocks accepted only through a nested disjunct of the old gate it asks for
`nested_okcb` alone. Under the old gate the two
hypotheses are equivalent (`nested_reg_ok_nested_gap_ok`; `nested_gap_ok_nested_reg_ok`
now has the premise `ind_decls_all supported_decl decls`, given by typing, because the
direct per-block check no longer contains `supported_declb`).
So: old gate + `cont_okbA` + `nested_reg_ok` implies the direct
gate, and `nested_reg_ok` cannot be dropped (`pb1tree_Σ`).

- Reused: `plain_blockb`/`plain_declb` (definitional), the
  `nested_env_okcb` unfolding.
- No other existing lemma is needed.
- Print Assumptions: design/r309/PA.out.txt (source PA.v.txt). It shows only the primitive
  int/float/string axioms of the vm_compute stack, with no project axioms.
- Timings (single `rocq c`): theories/GateImplication.v 8.4 s,
  tests/Nested/GateImplicationCounterexample.v 14.6 s. No existing file was changed, so the
  compile and gate-eval times of existing files are unchanged.
