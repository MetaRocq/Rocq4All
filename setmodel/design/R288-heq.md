# Run 288: toward the `heq` of convSpec0

## What landed

- `vblock_lfp_iff` (ModelTupleField, Section TB). This is `QNT_lfp_iff`
  instantiated at the checked block: `block_lfp g0 kn mdecl (wa w) j args x ↔
  x ∈ QNT … vGp (fun w => lvl w s0) w (fcode j args)`. It takes the four QN
  hypotheses `hpT`, `hnpA`, `hGp_out` (stated for `vGp`) and `hproj`.
- `vblock_fib` (same section): for a body `b` at index 0 with `ind_sort b =
  s0`, `fib (bbnd mdecl (wa w)) (block_lfp … (wa w)) 0 args ≡ QNT … w (fcode
  0 args)`. Combined with `block_heq` (ModelContAuto), this is the left half
  of the `heq` chain: `g_ind g (mkInd kn 0) u v args ≡ fib (bbnd …(siv u v))
  (block_lfp …)`, read at `siv u v = wa w`.
- New file theories/Mutual/ModelVirtualReg.v: `vptyq` (`ptyq` is unchanged
  by `vmd`), `vpl_shift`/`vpl_lt` (local copies of the section-bound pushl
  lemmas), `pushl_setq`, `nth_setq`, and `vGp_setq` / `vGp_setq_inv`. The
  last two are the `hGp1`/`hGp2` content of `vnest_eq`: `vGp md` at `pv` iff
  `vGp (vmd kn p1 md)` at `setq p1 D pv`, given that D and the replaced
  parameter lie in the universe and in the p1 parameter type.

## What did not land (exact next steps)

1. The `wa`/`u` step. `cont_ok.co_cc` quantifies over an arbitrary instance
   `u`, while `vblock_fib` is read at `wa w = subst_instance_valuation ai w`.
   Choose `w := siv u v` and show `vagree (wa (siv u v)) (siv u v)` when
   `#|u| = #|ai|` (`vagree_abstract`, ModelGlobal:1343). Other lengths need
   the ccompG guard (`G (siv u v)`), or a `ccompG_dec` on the length.
2. Ds constant in idx: `famDs (block_base …) md 2 s0 w idx` reads
   `firstn 2 idx`. For convSpec0 the Π-domains of parameter 2 are closed
   (they do not use earlier parameters), so `famDs` does not depend on idx.
   This needs a lemma that `interp` of a closed term ignores `pushl`.
3. The vnest_eq side conditions `hDs`, `hcl`, `hFb` and `hct` at
   `vmd kn 2 convSpec0`. `hct` needs `vctor_ok` per constructor; there is no
   boolean `vctor_okb`, so a reflected checker is needed (or proofs by
   computation on the quoted constructors).
4. `ccompG_dec` on `#|idx| = npars` (for the wrong-length idx, both sides
   are junk), and j ≠ 0 (convSpec0 has one body, so `g_ind` at j ≠ 0 is ∅).
5. Then T2 (the `cont_ok` entry, `reg_okb` alternative, `cs_envx` case),
   T3 (env_chk = (true,true,_)), T4 (env_model) and T5 (perf), unchanged
   from the run 288 brief.

## Continuation (after the coordinator's message)

- `QNT_lfp_closedv` / `QNT_lfp_at` / `QNT_lfp_iff_at` (ModelNestedGen, Section QN):
  the closure lemma now takes the top-level valuation `w'` as a parameter.
  The old `QNT_lfp_closed` is its `w' := wa w` instance, so no existing statement
  changed. `QNT_lfp_iff_at`: `block_lfp … w j args x ↔ x ∈ QNT w (fcode j args)`
  at `w` itself. This solves the wa/u step (item 1 above) for any instance `u`,
  because `G` is closed under instances.
- `vblock_lfp_iff` and `vblock_fib` (run 288 additions) are now stated at `w`,
  without `wa`.
- `insF_len`, `insF_len_lt`, `nth_insF_eq`, `nth_insF_ne`, `setq_insF` and
  `vnest_heq` (ModelVirtualNest): `M (fcode 0 (setq p1 D (insF p1 ∅ idx))) ≡
  N (fcode 0 (insF p1 Fg idx))` for every idx (both sides are empty when `#|idx| < p1`,
  by `vlen`/`vlen'`). This closes item 4's wrong-length case.
- `vnest_ccomp_reg` (ModelVirtualReg): `ccomp n C mk` from the VNest data plus
  `hC : C (mk F idx) ≡ μ Φ (fcode 0 (insF p1 (lamN Ds (F∘enc)) idx))`.

Remaining for `co_cc` of convSpec0 (exact):
(a) `hC`: `block_heq` (needs `block_noocc kn md = false`), then `vblock_fib` at
    `siv u v` (needs `G (siv u v)`, `b.(ind_sort) = s0`, and hpT/hnpA/hGp_out/hproj),
    then `mkfamN 2 (famDs …) enc F idx = insF 2 (lamN Ds …) idx` once `famDs` is shown constant (item 2).
(b) The arguments of `vnest_ccomp_reg` at `vmd kn 2 convSpec0`: hacc/hA/hm from `nblock_acc` (the virtual
    block's `vblock_okb` is true); hΦ* from `vblock_maps`/`vblock_tsp`; hGp1/hGp2 from `vGp_setq`/`vGp_setq_inv`;
    hDl, hFb, hcl, hDs, hct by computation on the quoted convSpec0 (hct needs a `vctor_ok` decision).
(c) j ≠ 0: `bbnd md _ j = ∅` because the block has one body.
Then T2–T5 as in the brief.
