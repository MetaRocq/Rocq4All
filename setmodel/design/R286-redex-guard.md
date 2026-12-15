# R286: partial parameter spines as redexes; guarded field accessibility

Base 5790fd630. Commits: b9978f7ff (step a, semantic part, and b), da6a0ea1d (step a, first half of the checker part).

## Landed
- `ModelVirtualMember.v`: `vt` contracts only FULL spines `P a1..am`. A partial
  spine stays the redex `(vlamp m []) a1..an`. `pok`/`hpart` are removed from `vsafe`/`vt_sim`.
  `vinst_bare` is proved. It takes a semantic-closedness hypothesis on the domains
  (`interp` independent of γ) instead of `forallb (closedn 0)`.
  Helpers: `pushl_rels` and `interp_vlams`.
- `ModelNestedGen.v`: the `hacc` hypothesis of `QΦ_acc` is required only at the
  environments of constructor fields, `pushl bs (pushl pv junk)` with `Gp w pv`
  and `#|bs| = i`. `QTS_acc`, `interp_monoQ` and `tsat_monoQ` are generalized.
  `QB_below` gets `Gp` from `hGp_in`. `acc_guardP` is added in `ModelContainerInv.v`.
  The callers (`block_*`, `vblock_*`) specialize their ∀γ lemmas.

## Measurements
- T0 [m]: `vblock_okb convSpec0 = true`, 77.5 s (vm_compute).
- After step a [m]: `vmd kn 2 convSpec0` gives 650 ζ-expanded fields. 4 fail
  (indices 294, 376, 609, 610), all `ctx_inst ((λΣ Γ t T. P Σ Γ t T) Σ) ..` redexes.
  Time 516 s, a 6.7x slowdown against convSpec0 itself: the vmd check needs a perf look.

## Why the redex cannot be accepted under the ∀γ field checker
`app (lam D h) a = {z ∈ h a | a ∈ D}`. The family argument is therefore
`sep L_X (Σ ∈ ⟦global_env_ext⟧)`. Accessibility in X needs a case split on that
proposition in the reconstruct clause, and the model is IZF without LEM.
The fix needs the γ-invariant "Σ is a parameter of the right type". The
`hacc` restriction (da6a0ea1d) provides the place for that invariant: the params `pv` pass `Gp`.

## Next (exact plan)
1. `ptyq md q : option term`. Set it to `Some T` when `nth_error ind_params q = Some (vass T)`,
   `wfm (fun _ => true) 0 T`, `no_ind_occ kn T` and `T@[ai] == T`.
   Define `Gp' w pv := qGp s0 w pv ∧ ∀ q T, ptyq q = Some T → pushl pv junk q ∈ interp g0 w junk T`.
   - `hGp_in`: from `tsat_sat_ass` + `qtenv_ass` (tenv = pushl), `interp_closed`,
     `interp_genv_noocc` with `gV_gb_agree`.
   - `hGp_v`: `interp_agree_box`.
   - `hGp_wa`: `interp_subst_instance`.
2. `bpar d t`: β-contract `tApp _ _ sB _ _ (tLambda _ _ s2 D _ L) (tRel r)` to `L{0 := tRel r}`
   when `d ≤ r`, `ptyq (r-d) = Some D`, and sB, s2 are not propositional. It descends through tProd/tApp/tInd args.
   Soundness: `Qop w X γ t ≡ Qop w X γ (bpar d t)` under
   `∀ q T, ptyq q = Some T → γ (d+q) ∈ interp g0 w junk T`, by `interp_subst0`, lam/app β, at `d = i`, `γ = pushl bs (pushl pv junk)`.
3. In `vblock_okbT`, check `tfield_okb (bpar i d.(decl_type))` per field (index-carrying `allfields`).
   `vblock_hacc`/`vblock_hfs` then transport by AccR/membership extensionality.
4. Then steps c (block identity), d (nest_join_acc transport), e (cont_ok entry, reg_okb alternative, cs_envx) and T2.
