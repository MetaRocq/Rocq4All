# Run 287: least tuple below block_lfp, fibre transport, access export

Base 40d8dac3d (run 286, rebased). Author tabareau. The registration of convSpec0 (T4 proper), the
env_model instance (T5) and the check-time cut (T6) did NOT land; `env_chk φ tyenv` is still
(true,false,28) [i] (no checker code changed in this run).

## Landed

**T1 (ModelNestedGen, Section QN, end).** Converse of `QB_closed`:
`QNT_lfp w hw j args x : x ∈ QNT w (fcode j args) -> block_lfp g0 kn mdecl (wa w) j args x`,
by `AC.mu_least` at `C := XR w block_lfp`; `QNT_lfp_closed` is the closure step
(`QTS_in`, converse of `QTS_out`; `block_lfp_closed_on`; `tsat_waQ`/`map_waQ` move from `w` to
`wa w`). `QNT_lfp_iff` combines it with `qnested_lfp_small`'s direction. New section hypotheses
(after `hGp_in`, so no earlier statement changes):
- `hpT` (parameter telescope agreement, as `rec_hpar`/`cont_hpar`),
- `hnpA : ind_npars = context_assumptions params`,
- `hGp_out : G w -> #|pv| = np -> Gp w pv -> tsat (gV R) w (ptel) junk pv` (the converse of
  `hGp_in`; for convSpec0 every parameter has `ptyq = Some _`, so `vGp` gives it [i]),
- `hproj : ind_projs = []` for every body (so `projs_ok` holds).

**T2 (new file theories/Mutual/ModelVirtualNest.v, Section VNest).**
`vnest_eq l : nth p1 l ∅ ≡ Fg -> M (fcode 0 (setq p1 D l)) ≡ N (fcode 0 l)` with
`Fg := lamN Ds (F ∘ enc)`, `Ψ := QΦ[vmd kn p1 md] Gp' w`, `Θ := NJ.Θt Ψ (vDom Ds) F`,
`M := μ Θ`, `N := μ QΦ[md] Gp w`.
Design change vs the R286 plan: D is a constant (not Fg), so the code `fcode 0 (setq p1 D l)` does
not depend on F, which is what AccR needs. The proof uses the two intersection families
`vI` (N restricted to M) / `vI'` (M restricted to N) and two `mu_least` with `vblock_id`
at `X := vI`, `X' := Jt F vI'`; no `mu_unfold`. Lengths come from `QΦ_len`.

**T3.** ModelTupleField Section TB exports `vblock_acc`/`vblock_maps`/`vblock_tsp`; Section NB
exports `nblock_acc (hb : vblock_okb … = true) w hw` (AccC ∧ A small ∧ Maps ∧ TSp of QNT).
ModelVirtualNest: `vnest_inner` (Maps/Mono of `Θt Ψ DomC F` and TSp of its μ for TSp F, through
`NJ.nest_tag_acc`).

**T4 (part).** `AccR_ext_on` (extensionality only on TSp containers), `vnest_ccomp`,
`vnest_ccomp_of`: a `ccomp n C mk` from `nest_tag_acc` as soon as
`heq : ∀ F idx, TSp n F -> C (mk F idx) ≡ μ (Θt Ψ DomC F) (code idx)`.

## Next (exact)

1. The `heq` argument of `vnest_ccomp_of` for convSpec0 (n := lvl (siv u v) s0,
   `Ψ := QΦ g0 kn (vmd kn 2 md) (vGp g0 kn (vmd kn 2 md) s0) w`, DomC := vDom Ds,
   Ds := famDs (block_base (genv_of rest) kn md) md 2 s0 w idx,
   code idx := fcode 0 (setq 2 D (insF 2 ∅ idx)) for a fixed D in the type of `typing`):
   `g_ind (genv_of tyenv) (mkInd kn 0) u v (mkfamN 2 Ds enc F idx) ≡ μ(Θt Ψ (vDom Ds) F)(code idx)`.
   Chain: `fam_heqg` (fib of block_lfp) → `QNT_lfp_iff` (needs `wa` on the instance; convSpec0 is
   monomorphic) → `vnest_eq` (hypotheses hGp1/hGp2 between `vGp[md]` and `vGp[vmd]`, hDs, hFb from
   TSp + cleaf, hcl, hns, hct) for `#|idx|` right; ∅ = ∅ otherwise via `ccompG_dec` on `#|idx|`.
   Also the fib of block_lfp is a comprehension over `bbnd`: needs QNT ⊂ bbnd (QB_below shape).
2. `cont_ok` entry: co_cc from (1), co_small from `nblock_parts`, co_doms as in `reg_cont`.
3. `reg_okb`/`reg_all` alternative (lazy: only when `famc_okgb` fails and the block is used as a
   container), `cs_envx` case, then evaluate `env_chk φ tyenv` (expect ≈ 110 s + 730 s).
4. env_model via `env_model_wf_nestedc`; then cut the check time (share per-field verdicts).
