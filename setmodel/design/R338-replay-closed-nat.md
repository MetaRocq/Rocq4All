# R338: a closed instance of replay consistency for nat

File: `tests/Inductive/ReplayClosedNat.v` (registered in `_RocqTests.in` and
`tools/check-build-coverage.py`). Compile time is about 12 s.

## Environment (`NatEnv`, no functor)
- `env0`: the inductive `nat := O | S of nat` (`nat_kn = (MPfile ["ReplayClosedNat"],"nat")`),
  with 0 params, Finite, Monomorphic, sort `Type0`, IntoAny.
- `env1 = env0 + f`, where `f : nat -> nat := tFix [rule_def] 0` and
  `rule_def := fun n => match n with O => O | S m => (fun y => match y with O => O | S k => f k end) m end`.
  The recursive call sits under a beta-redex.
- `Σ0 = (env0, Monomorphic_ctx)`, `Σ1 = (env1, Monomorphic_ctx)`.

## Closed statements (inside `Module ClosedNat (Z : IZFU) (C : ChoiceOp Z)`)
`find := R.bounded_stages R.completed_stage` (the production hint selection),
`R := LeanReplayDirect.LeanReplayDirect(Z,C).R`, and checker flags `sprop_checker_flags`.

    Theorem nat_env_consistent : forall na s t, Sort.is_propositional s = true ->
      @typing sprop_checker_flags (R.replay_guard find) Σ1 []
        t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
    Theorem nat_only_consistent : (the same statement, for Σ0)

Both apply `LR.replay_consistency_production`. The premises are proved as follows:
- retroknowledge: `eq_refl`.
- `axiom_free`: `repeat constructor` (plus `cbn; intros _; discriminate` for the constant).
- `direct_okb`: `vm_compute; reflexivity`.
- `wf_ext` (Qed, proved by hand):
  - Universes and udecl: explicit LevelSet and constraint-set specs, as in LeanGuardBoundary.
  - `on_inductive`, generic in the guard: constructors are typed by
    `ReplayObligations.check_sound`. The `on_cargs`, `ind_sorts` and variance obligations hold.
    Positivity at `pcuic_positivity_criterion` (that is, `comparison_positivity_criterion`)
    uses `cpc_outer_conclusion` and `cpc_outer_product` + `cpa_recursive`. No conversion
    facts are needed.
  - The constant: `ReplayObligations.checked_fix` under `R.replay_guard find`. Its
    `fix_guard`, `wf_fixpoint` and replay obligations are decided by `vm_compute`. The body
    is typed by hand-written case/beta lemmas (`typed_case`, `motive_beta`), adapted from
    `ModelLeanGuardTests` to this environment. Those originals live in the non-wf
    `G.g_env`, so they could not be reused directly.

## Replay-specific
`rule_replay_specific`: `R.replay_guardb find Σ0 [] rule = true` and
`GuardDef.structural_guard Fix env0 rule = false` (vm_compute). So `Σ1` is a well-formed
environment that is admissible under the replay guard and not under the structural guard.

## Assumptions
`design/r338/PA.out.txt`: Z.* (the IZFU parameters, 26), C.ZFchoice, and primitive
int/float/string/array axioms. Nothing else. The theorems are parametric only in the
functor arguments Z and C.

## Not shown
- Only one concrete hint function is covered (the production selection), with one
  checker-flags instance.
- There is no executable wf checker: wf_ext is a manual derivation for this specific environment.
- The fixpoint always returns O. It shows the guard and typing interplay, not a useful function.
