# Run 291: the direct nested route in the public consistency theorems

Base 6caa147b0 (branch setmodel-m7, in parallel with run 290).

## What is new

The side condition is `direct_okb Σ := cont_okbA (valtC φ) (Some φ) Σ.(declarations) &&
nested_env_okcb φ Σ.(declarations)`, where φ = `Σ.(universes).2`. These are the first two
components of `env_chk` (`direct_okb_of_chk : env_chk univs.2 decls = (true, true, cs) ->
direct_okb (mk_global_env univs decls retro) = true`). The model is `env_model_wf_nestedc`.
The consequences go through `sound_in` (`model_sound_rec`), as in the root `Consistency.v`.

theories/Mutual/Instance/NestedDirectConsistency.v (`NestedDirectConsistencyCore Z C`, which
includes `ModelNestedShapeC`):
- `direct_model_ax P Σ : retro = empty -> hval(P) -> wf Σ -> direct_okb Σ = true -> axioms_ok P decls -> env_model Σ`
  (generic classes, as in `env_model_wf_nestedc`).
- `direct_model`, `direct_consistency_gen`, `direct_empty_inductive`: the statements of
  `checked_model`, `checked_consistency_gen` and `checked_empty_inductive`
  (NestedEnvConsistency.v). They differ in the following ways:
  * `mvp_env_okb Σ.1.(declarations)` is replaced by `direct_okb Σ.1 = true`. This is the only
    hypothesis that differs.
  * `direct_model` concludes `env_model Σ.1`, the model at `genv_of`. `checked_model`
    concludes `realized_env_model Σ.1 (genv_checked ...)`.
  The other hypotheses are identical: retro = empty, `wf_ext` at the production positivity
  criterion and the structural guard, and `axiom_free Σ.1`.
- `NestedDirectConsistency (Z : IZFU)` (at NoChoice): `direct_sprop_consistency`,
  `direct_prop_consistency`, `direct_empty_inductive`.

theories/ConsistencyDirect.v (root): `ConsistencyDirectCore` (`direct_model_safe`,
`direct_consistency_gen`, `direct_empty_inductive_gen`, with safe axioms em/ac). The modules
`ConsistencyDirectAxioms`, `ConsistencyDirect`, `ConsistencyDirectEM` and `ConsistencyDirectAC`
contain `direct_sprop_consistency`, `direct_prop_consistency` and `direct_empty_inductive`.
These are the 12 statements of `Consistency.v` with `only_supported Σ.1` replaced by
`direct_okb Σ.1 = true`. No signature is ascribed, because the `*Sig` signatures mention
`only_supported`.

There is a new root file and nothing was added to `Consistency.v`. As a result `Consistency.v`,
its Print Assumptions output and its compile time stay as they were. The root
`axiom_free_safe_axioms_decls` is reused from it.

tests-long/TypingEnvModel.v now includes `NestedDirectConsistencyCore`, which includes
`ModelNestedShapeC`, so nothing defined before is lost. It adds `tyΣ`, `tyenv_direct_okb`
(from `tyenv_okb`, with no new evaluation), `typing_env_consistency` and
`typing_env_empty_inductive`.

## Relation to the old theorems (T2)

No implication is proved. `mvp_env_okb` (the encoding gate) and `direct_okb` are independent
sufficient checks. The models they build also differ: `genv_checked` and `genv_of`. On a
plain environment neither check is known to imply the other in Rocq. Proving it would need
`cont_okbA` for every plain block, and that is not cheap. All existing statements are
unchanged, and NestedEnvConsistency.v and Consistency.v are not edited.

## Assumptions

- `design/r291/PA-nested-direct.*`: the axioms of the 3 public statements are the same names as
  `checked_sprop_consistency` (the PA10 set without `C.ZFchoice`, because of NoChoice).
- `design/r291/PA-root-direct.*`: for each of the 12 statements, the axiom set equals that of
  the matching root theorem in the Root reference (60/60/60, 60/60/60, 61x3 for EM, 63x3 for AC).
- `design/r291/PA-typing-env-consistency.*`: see the Verification section.
