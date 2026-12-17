# WP-D4 packet (runs 1-2): L1, L2, L3 for `LazyEngine.reduce`

Branch `lp-D4` (from `lazy-port` 866e4e632, with lp-D2 merged at d1a7e4a46).
Files: `lazy/theories/LazyEngineProofs.v`, `LazyEngineFrag.v`,
`LazyEngineTyped.v`, `LazyEngineImpl.v` (wired at the end of `_RocqProject.in`).
`EngineSpec.v` is lazy-port's (`git diff lazy-port -- lazy/theories/EngineSpec.v` is empty); its spec_env fix is described below.

## Named theorems

- `LazyEngineProofs.reduce_mono_proof : forall n n' Σ Γ raw raw', n <= n' ->
  reduce n Σ Γ raw = Some raw' -> reduce n' Σ Γ raw = Some raw'` (L2,
  exactly `LAZY_ENGINE.reduce_mono`). No hypothesis.
- `LazyEngineImpl.reduce_origin_proof` (L1), in `Section Impl` with
  `wfΣ : wf Σ`, `hInj : Property1 Σ`, `translated`, and `Henv : env_raw decls`:
  `typing Σ Γ t A -> reduce n decls (trans_local Γ) (trans t) = Some raw' ->
   ∥ ∑ u, (trans u = raw') × cumulSpec0 typing Σ Γ Conv t u A × whnf_s Σ Γ u ∥`.
- `LazyEngineImpl.reduce_total_proof` (L3), same section:
  `SN Σ -> forall Γ t A, typing Σ Γ t A -> exists n raw', reduce n decls (trans_local Γ) (trans t) = Some raw'`.
- R1 for D2: `LazyEngineTyped.pfrag_typed : wf Σ -> translated ->
  forall φ Γ t A, typing (Σ.1, φ) Γ t A -> pfrag decls (trans t) = true`
  (via `pfrag_trans`, and the unconditional `case_ready_typed`).

Print Assumptions (all three): primitive-type axioms, `proof_irrelevance`,
`guard_checking`, `guard_checking_correct` (L2: primitive-type axioms only).

## Supporting results

- `reds_origin` (C3 review glue), `trbw_total` (the readback answers on every
  `twf` value), `run_sound`/`run_halts`.
- Syntactic halves (`LazyEngineFrag`): `tpos`, `inpos_tpos` (every visited IL
  position is the translation of a visited Template position: the
  `AHole`/`inpos` lemma), `obl_atoms` (hole never visited; applied cofix
  decodes), `obl_prod`, `obl_case`, `obl_neu` (the IL "rule did not fire"
  becomes `~ head_step` through D1's `head_normal_transfer`).
- Typing halves (`LazyEngineTyped`): `tpos_origin`, canonical forms
  (`sort/prod/lambda/ind_not_ind`, `construct_typed_ind`,
  `cofix_not_inductive`, `fix_argument_inductive` via `telescope_replay`),
  `typed_rel/sort/const/prod/case/proj/fix_arg`.

## Standing hypothesis

`Henv : LazyFrontRaw.env_raw decls` (D2 run 3: `env_raw` of the translated
environment from `wf Σ`).

## The instance (run 2)

`LazyEngineImpl.v`, end of file:

```coq
Module Type ENV_RAW.
Axiom env_raw_of : forall {cf} {Σ : global_env_ext} {decls}, wf Σ ->
  trans_global_decls Σ.1.(declarations) = Some decls -> LazyFrontRaw.env_raw decls.
End ENV_RAW.

Module LazyEngineImpl (H : ENV_RAW) : EngineSpec.LAZY_ENGINE.
  Definition reduce := LazyEngine.reduce.
  (* Section Spec, Context {cf} {Σ} {declarations}, Definition spec_env as in EngineSpec *)
  Theorem reduce_origin : spec_env -> ...   (* reduce_origin_proof, H.env_raw_of *)
  Theorem reduce_mono : ...                 (* reduce_mono_proof *)
  Theorem reduce_total : spec_env -> SN Σ -> ...  (* reduce_total_proof, H.env_raw_of *)
End LazyEngineImpl.
```

The functor parameter `ENV_RAW` is the ONE remaining hypothesis (WP-D2 run 3:
`env_raw` of the translated environment from `wf Σ`). When it lands:
`Module LazyEngineM := LazyEngineImpl D2Module`.

Print Assumptions, with `ENV_RAW` instantiated by an axiomatic `HAx`
(`Module I := LazyEngineImpl HAx`):
- `I.reduce_origin`, `I.reduce_total`: primitive-type axioms,
  `proof_irrelevance`, `guard_checking`, `guard_checking_correct`, `HAx.env_raw_of`;
- `I.reduce_mono`: primitive-type axioms only.

## EngineSpec diff (lazy-port d726a9b37, found by run 1; for the reviewer)

The section `Axiom`s were generalized only over the `Context` variables they
mention, so `wfΣ`, `hInj`, `translated` had silently disappeared and
`reduce_origin`/`reduce_total` were unsatisfiable. Fix: both `Section Spec`s
now have `Context {cf} {Σ} {declarations}` and
`Definition spec_env : Type := wf Σ × Property1 Σ × (trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)`,
and `spec_env ->` is the first premise of `reduce_origin`, `reduce_total`,
`decide_sound`, `decide_complete`, `decide_total`. `reduce_mono`,
`decide_mono`, `decide_outside`, `vm_fragment_core` unchanged.
`git diff 866e4e632 lazy-port -- lazy/theories/EngineSpec.v` shows exactly this.

## Kernel pitfall

Do not `destruct (reduce_front n ...)` in a hypothesis: `Qed` then unfolds
`front_bound n` and overflows the stack. Use `LazyEngineProofs.reduce_inv` /
`reduce_intro` / `reduce_front_facts` / `reduce_front_ok`.

## Run 3: the hypothesis discharged

- `LazyEngineTyped.pfrag_trans_gen`: `pfrag` holds for terms typed in any well-formed
  environment that declares its eliminable inductives as `Σ0` does (`lifts_inductives`).
- `LazyEngineTyped.pfrag_cargs` (D2's `HR1a`): the constructors' field let-bodies.
  They are typed in `arities_env` of the declaring prefix, which `find_inductive_decl`
  and `wf_arities_env` show to be well formed. Its own block has `ind_kelim = None`, so
  only `Σ`'s inductives are eliminable there.
- `Module EnvRawWf : ENV_RAW` uses `LazyFrontWf.env_raw_trans` with `pfrag_typed` and
  `pfrag_cargs`. `Module LazyEngineM := LazyEngineImpl EnvRawWf` is the verified engine.

Final Print Assumptions:
- `LazyEngineM.reduce_origin` and `LazyEngineM.reduce_total`: the primitive-type
  axioms, `proof_irrelevance`, `guard_checking` and `guard_checking_correct`;
- `LazyEngineM.reduce_mono`: the primitive-type axioms only.

There is no `env_raw_of` axiom, and none outside the driver set.
