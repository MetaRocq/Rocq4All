# R144: soundness of the gate argument checks for `hk_args` (born_kargsb)

## 1. What is needed

`born_kargsb L T` (ModelNestedBornArgs.v:56) is consumed by `born_hk_args`. It must produce, for every key `k`,

    tau_key_args Σt tg mt φ #caps (map nb_type caps) ue k.1.2 k.2 (rev cmd.params)
      = Forall2 (tau_arg_g ui) args ps  \/  tau_dargs ui [] args ps         (TauSource:706)

and the only consumer of that is `tau_key_pars_fit_any` (TauSource:708):
`pars_fit gt cmd (siv ui v) (map (interp g' wt Ecap) args)`. Semantically this means: **each key argument,
interpreted in the target model g' under the capture environment, belongs to the container parameter
type** (with dependent telescope substitution in the `tau_dargs` case). Nothing else is used.

Today `born_kargsb` accepts only `mvp_args_capb_mt None` / `(Some L)` (the run-11 per-argument arms
plus `mvp_dargs_go_mt`). Probe144h [vm] on convSpec0: old `Some L` passes only keys 0, 2, 3, 7, while
**`mvp_args_capb_n15` and `mvp_dargs_capb_n15` are true for all 14 keys**. Many failing arguments have
`tau_free tg = false` (they mention the target), so the existing semantic arm `tau_open_arg` (which
requires `tau_free tg a`) does not cover them.

## 2. What the gate arms actually check

* `mvp_sopenz{,11..14}_arg_mb ue D kn target md caps ui a p`: with `a' := nested_map_names (mvp_swap kn target) a`,
  levels of `a'` and `T := p.type@ui` in `L`, `closedn 0 T`, `mvp_infer_cv* ... [] T = Some (tSort s)` in `D`, and
  `mvp_check_cvi* (lookup_global Ds) ... (mvp_hole_pctx md caps) s a' T`, where
  `Ds = mvp_src_decls D kn md = (kn, InductiveDecl (arities_decl md)) :: D` and
  `mvp_hole_pctx caps = md.params ,,, nested_binders_context caps`.
  So the certificate is a **typing of the source-named argument in the arities environment of the source block**
  under the parameters and the capture binders.
* `mvp_dargs_go_n15`: per argument `is_assumption p`, `mvp_dtype_cvb` (unused semantically),
  `mvp_ddeps_okb safe`, the per-argument check `mvp_arg_capb_n14`, and a safety flag
  `mvp_dsafe_cvb` (closed/universe-closed `a` checked against `T` in `D` with `mvp_check_cvia`) for the dependents.

## 3. Can the existing typing chain (copy_subslet_tgt_*) be reused?

No, not directly. `copy_arg_tgt_sopenz11..14` / `copy_dsubslet_n15` / `copy_subslet_tgt_n*`
(NestedMvpArgSOpenZ11.v Section SoundN9 and successors) conclude
`Σt ;;; md.params ,,, Γc |- a : T@ui` in the **arities env of the compiled target** `arities_env Σ target mt`, but
their section hypotheses include `onI : on_inductive (Σ0, univs) kn md` (the typing of the *source* block) plus
`mvp_block_okb`, `hidx`, `hcps0` ... `onI` is a typing derivation of the full source declaration: it is exactly
what the gate is supposed to *establish*, so it is not available in the born route (the born certificate must be
decidable). The algorithmic parts of those proofs (the `mvp_check_cvia_sound` step, context bookkeeping of
`mvp_hole_pctx`, the swap lemmas `nested_map_names`/`mvp_swap_injective`) are reusable.

What the born route does have: `wfr : wf Σr` and `wk : wf` of the step env, `realized_env_model Σr g0`,
`realized_env_model Σt (block_step g0 tg mt)`, and the validity `satisfies v (global_ext_constraints (Σt,φ))`.

## 4. Semantic route

The membership of a target-mentioning argument cannot come from `realized_sound_in` for an env containing
`(tg, arities mt)`: arities bodies are non-informative with no constructors, so `rm_noctors` would force
`g'.g_ind tg = ∅`, false for `tau_ind`. The right tool is the **arities soundness theorem**
`arities_rec_sound univs retro kn mdecl rest φ X` (ModelGenericBlocks.v:1182; used in
ModelNestedRecursiveOpening.v:134 and ModelNestedUniformCandidates.v:236), which gives
`Pty (Σarities, φ) (gAr g kn mdecl X)` for every typing in the arities env, for any family `X` with
`vfam_inv X`, `fix_blocks` (discharged by `fix_blocks_of_checks ... (kernel_fix_checks_ok _)`) and the size bound
`small` (`fib (bbnd ..) (X w) j args ∈ 𝕍 (lvl w ind_sort)` under `pars_fit`).

Plan:

1. **mvp_check_cvia_sound in Ds** (NestedMvpInferA.v:373): needs `wf (Σ0 with Ds)` = `wf_arities_env`
   (PCUICTyping.v:1082) from `wfr`, `fresh_global kn rest` and `on_inductive` of `arities_decl md` --
   the last is typing of the *arities only* (params + arities), which is decidable and already checked by the gate
   (`mvp_block_okb` arities part); a lemma `born_on_arities` from those booleans is required [M].
   Also `wf_local Ds (mvp_hole_pctx md caps)` (cap telescope check `mvp_cap_tel_wb`) and `wf_universes` from the
   level check [S].
2. **Family**: `Xτ w j args := tau_ind ... (params of args ++ capture values)` so that
   `gAr g0 kn md Xτ` interprets `kn` as the target interprets `tg` at `container_args` [M-L]. `vfam_inv Xτ`
   and `small` from the existing `tau_ind` bound lemmas (TauGenv) [M].
3. **Renaming**: `interp g' w γ (nested_map_names (mvp_swap kn tg) a') ≡ interp (gAr g0 kn md Xτ) w γ a'`
   for `a'` with `tau_free`-style side conditions (kn/tg occurrences only as `tInd` at container args) [L,
   genv-agreement induction on `interp`, ~400 lines]. **Open point**: source occurrences `tInd kn j u pars`
   carry `md.npars` arguments while the target `tInd tg j ..` carries `container_args mt.npars m` (parameters
   and captures); the swap is a pure name swap, so the capture arguments must be accounted for by Xτ reading the
   capture environment `Ecap` -- this requires the hole context `nested_binders_context caps` and Γ1 = capture
   binders to line up (`#|Γ1| = m`, types `rev capTs`) exactly as in `tau_open_arg`.
4. **New semantic arm** in a new file: `tau_aopen_arg ui a p` (typing in Ds under the hole context, plus the side
   conditions) with `tau_aopen_mem` analogous to `tau_open_mem` (TauSource:567) [M]; and
   `tau_key_args_x := tau_key_args \/ Forall2 (fun a p => tau_arg_g a p \/ tau_aopen_arg a p) ..` with
   `tau_key_pars_fit_anyx` generalising `tau_key_pars_fit_any` in place [S-M].
5. **n15 dependency layer**: `tau_dargs_of_go_n15` generalising `tau_dargs_of_go_mt` in place over the
   per-argument lemma; the `mvp_dsafe_cvb` -> `tau_dsafe` step is the first layer
   (`mvp_check_cvia_sound` in Σr with `wfr`, then `tau_free_of_typing_mt`) [S-M].
6. **Threading**: `born_kargsb` gains the n15 arm lazily (`if old then true else n15`), `born_hk_args`
   generalised in place [S].

Sizes: S < 150 lines, M 150-500, L > 500. Total estimate ~1500-2500 lines, 2-3 runs. The critical
risk is step 3 (capture arguments vs pure name swap); step 1 needs a decidable `on_inductive` of the arities.

## 5. Status (run 144)

Correction to section 3 (found late in run 144): `onI` *is* available in the born route. `born_kkbx_cert_b`
takes `wk : wf ((kn, InductiveDecl md') :: rest)`, which contains `on_inductive` of the source `md'`; the
pre-pass and the np regrouping preserve it (`mvp_born_pre_oi_g`, `np_on_inductive_b`, exactly as the gate
soundness does in ModelKKBornFoldIx around line 290). So step 1 (typing of the argument in the target arities
env) can reuse `copy_arg_tgt_sopenz11..14` once their SoundN9 section is instantiated at the born mt (cost S-M:
the born mt must be shown to be `nested_declaration_block target univs (mvp_params md) originals cps` up to the
`bix_mt_*` layout lemmas). This does **not** close hk_args: those args mention the target (Probe144h/m: the
failing args have `tau_free tg = false`), so `tau_open_arg` (which interprets through the realized model of
`rest` only) does not apply; membership still needs steps 2-4 (the family `Xτ` and `arities_rec_sound`).

Built this run (ModelNestedBornKargs.v):
- `tau_dsafe_of_cvb`, `tau_dsafe_of_dsafe_cvb`: the widened safety test of the gate is sound (step 5, safety half).
- `born_dgo` (generic dependent walk over an arm and a safety test) and `tau_dargs_of_dgo`: sound for `tau_dargs`
  given per-argument arm soundness; `tau_dargs_of_go_n15` is an instance (`born_dgo_n15`). Step 5 is therefore
  done except the per-argument arm (`mvp_arg_capb_n14 -> tau_arg_g`), which is steps 1-4.
- TauSource: `tau_dsafe_of_argb` factored out (in place).

Negative result (Probe144m): a hybrid check (old sound arm `mvp_arg_capb_mt` per argument + widened safety
`mvp_dsafe_cvb`) gains no key: every failing argument also fails `mvp_arg_capb_mt` and `mvp_arg_capb_n4`; they
pass only through the sopenz arms (s11..s14). Remaining size: steps 1 (S-M, now via onI), 2-4 (~1200-2000 lines).
