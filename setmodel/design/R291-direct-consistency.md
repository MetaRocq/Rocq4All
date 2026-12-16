# Run 291: the direct nested route in the public consistency theorems

Started on 6caa147b0 (branch setmodel-m7, in parallel with run 290); interrupted, then the three
commits were cherry-picked onto ea5ea02af (run 290 + today's upstream with `onSU`) and finished there
(branch setmodel-m6). The new base broke nothing in the run-291 files.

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
- `design/r291/PA-typing-env-consistency.*`: `typing_env_model`, `typing_env_consistency` and
  `typing_env_empty_inductive` each use the 61 axiom names of PA10 (`.names-vs-PA10.txt`); the
  `typing_env_model` block is byte-identical to design/r289.

## Verification (closing run, base ea5ea02af) [m]

- `make -j8` 0, `real-all -q` 0, `make tests` 0, coverage script rc 0 with no setmodel file
  unregistered; PA10 and no-inductives PA identical; root Consistency Check+PA identical (1878
  lines); coredep 18/0, mutualdep 56/0, pipelinedep 0 (`design/r291/verify-final.txt`).
- PA of the direct theorems regenerated on the new base: byte-identical to the stored
  `PA-nested-direct.out.txt` and `PA-root-direct.out.txt`.
- `make long-test-envmodel` (TypingEnvModel.v): rc 0, 2:00 wall; `tyenv_chk` Qed 107.5 s, every
  other sentence under 5 s. The stale `TypingAcceptanceDefs.vo` (compiled against the old PCUICAst)
  had to be rebuilt first (`make -W tests-long/TypingAcceptanceDefs.v long-test-envmodel`); the
  Makefile does not track tests-long dependencies on the theories.
- Pitfall found: the first draft of `tyenv_direct_okb` was `rw /direct_okb /= hc hn`. Here `/=`
  unfolds `tyenv` and evaluates the check with `simpl`, and the compile did not finish in 12 min.
  The proof now uses `change` + `andb_true_intro` (0.001 s).
- Perf, 3 rounds at o=120, load ~4 from another worktree's build (`design/r291/perf-times.txt`):
  ModelNestedShapeC 6.35–6.41 s (r290: 6.22–6.48 s, unedited), Consistency 5.64–5.75 s,
  NestedEnvConsistency 7.25–7.40 s (both unedited), new NestedDirectConsistency 7.18–7.26 s,
  new ConsistencyDirect 12.7–13.5 s. No existing file changed, so no compile time can have moved.
