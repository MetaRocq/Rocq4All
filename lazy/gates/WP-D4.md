# WP-D4 packet (run 1): L1, L2, L3 for `LazyEngine.reduce`

Branch `lp-D4` (from `lazy-port` 866e4e632, with lp-D2 merged at d1a7e4a46).
Files: `lazy/theories/LazyEngineProofs.v`, `LazyEngineFrag.v`,
`LazyEngineTyped.v`, `LazyEngineImpl.v` (wired at the end of `_RocqProject.in`).
`EngineSpec.v` is unchanged (`git diff lazy-port -- lazy/theories/EngineSpec.v` is empty).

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

## BLOCKER for `Module LazyEngineImpl : LAZY_ENGINE` (EngineSpec defect)

The `Axiom`s of `LAZY_ENGINE` are stated in `Section Spec` with
`Context ... (wfΣ) (hInj) ... (translated)`; Rocq generalizes a section
`Axiom`/`Parameter` only over the section variables its statement mentions.
`Print LAZY_ENGINE` shows `reduce_origin : forall cf Σ declarations n Γ t A raw', ...`
and `reduce_total : forall cf Σ declarations, SN Σ -> ...`: no `wf Σ`, no
`Property1 Σ`, and no link between `declarations` and `Σ`. As stated they are
false (take `declarations` unrelated to `Σ`). The same holds for `VM_ENGINE`.
Fix (needs a reviewed EngineSpec edit): add the premises explicitly, e.g.
`Axiom reduce_origin : wf Σ -> Property1 Σ -> trans_global_decls Σ.1.(declarations) = Some declarations -> forall n Γ t A raw', ...`
(or mention the variables in the statements). The `_proof` theorems above have
exactly those premises.

## Kernel pitfall

Do not `destruct (reduce_front n ...)` in a hypothesis: `Qed` then unfolds
`front_bound n` and overflows the stack. Use `LazyEngineProofs.reduce_inv` /
`reduce_intro` / `reduce_front_facts` / `reduce_front_ok`.
