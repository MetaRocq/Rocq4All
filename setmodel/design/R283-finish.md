# Run 283: relativised `dargFr`, extension component class; virtual member 12 -> 0

Base 272e9115f (run 282 docs). Commits (author tabareau, no trailer):

- 06a13eba5 T1: `fpinb`/`fpo`/`dargFr` and `dargF_sound_rel` (ModelNestedAuto).
- 183786144 T2: the extension component class `Section Ext` (ModelPairField).
- docs (this note, design/r283, handoff block).

## Counts [m]

| after | virtual member rejected / 661 | typing | term | registrations | env_chk φ tyenv |
|---|---|---|---|---|---|
| base (r282) | 12 | 228/229 | 63/63 | 28 | (true,false,28), 112.4 s |
| T1 | 4 (unreg:case_branch_typing 4) | 228/229 | 63/63 | 28 | (true,false,28), 114.3 s |
| T2 | **0** | 228/229 | 63/63 | 28 | (true,false,28), 110.1 s |

The VCheck outputs are in `design/r283/VCheck-T1.out.txt` (residuals verbatim) and
`VCheck-T2.out.txt` (`(661, 0, [], [])`, 513 s). Counts and env_chk are in
`Counts-T2.out.txt` and `envchk-T2.out.txt`. The typing residuals did not change:
`cont-bad:case_side_conditions(args-occ)`, `cont-unregistered:case_branch_typing` and
`cont-unregistered:convSpec0` (one each). All three need convSpec0 registered (T3).

## T1: relativised type-level check

Attempt 1 (constb-headed blocks, `blkC := blkb ∨ constb`) compiled but did not change
the count (VCheck stayed at 12). Probe VP7 showed the rejection is
`deltab`'s `dbodyk dargb` on the stack argument
`F = λ(context).UpA(lift_typing0 @ λtT.Up(convSpec0[#13,..]))`, where #13 is the outer Σ.
`dargF` refuses `F` because it is not closed.

Attempt 2 (landed):

- `fpinb o k t`: like `wfm` at depth k, except that the outer variable o may occur, and only
  as the bare first argument `tRel (k+o)` of a self occurrence `tInd kn j u (tRel _ :: l)`.
- `fpo` finds that variable.
- `dargFr D a`: requires `fpinb o 0` on both `a` and `D`, then runs `dargF`'s
  `dpig lamify … (blkapp blkF dfreeb) dfreeb`.
- Soundness (`dargF_sound_rel w hw X γ D a : AC.TSp (lvl w s0) X -> dargFr D a -> Qop X γ a ∈ Qop X γ D`):
  - the simulation `fpin_sim_box` gives `interp_{gV(RX X)} γ t ≡ interp_{gV(RX (Xsh (γ o) X))} (fun _ => ∅) t`;
  - here `Xsh v X c := X ⟨pfst c; ⟨v; psnd (psnd c)⟩⟩` re-inserts the pinned value in the fibre code, and `Xsh_TSp` keeps smallness;
  - `dargF_core` (shared with `dargF_sound`) then applies at γ = ∅.
- No statement of `darg_transp` / `delta_in` / `field_acc` changed (`design/r283/stmts-T1.txt`).

## T2: case_branch_typing x4

VP5 isolated the failing component: the `All2i` component of `case_branch_typing`.
VP8 narrowed it to one prod leaf,
`((λ(global_env_ext).λ(list[context_decl]).Up(All_local_env[…])) @ #26) @ (app_context …)`,
on which every `compb` disjunct is false. VP9 showed that
`stepP … (contPb kn cs s0 φ vbs)` accepts that leaf.

The fix is in ModelPairField:

- A new inner `Section Ext` abstracts an extension class `ex`/`exsA`/`exsB`/`exsG`, with hypotheses `hexacc`/`hexsmall`/`heA` at all γ.
- `compb` gets a last disjunct `exb`. `cA`/`cB`/`cG` get a last branch `exA`/`exB`/`exG`.
- After `End Ext`, the class is instantiated in two strata:
  - `ex0 := None`;
  - `ex1 a := stp (contPb … (vbs (ex:=ex0))) a`, whose sets are the `vcA`/`vcB`/`vcG` of stratum 0.
- Its hypotheses `hexacc1`/`hexsmall1`/`heA1` come from `stepP_in` and the stratum-0 `vc_acc`/`vc_small`/`vcA_small`. All of these hold at any γ.
- The public `vf0`/`vP`/… use stratum 1.
- ModelTupleField and later files are unchanged. Statements are in `design/r283/stmts-T2.txt`.

## T3 / T4: did NOT land

No T3 code was written. The virtual-member block check is now 0/661, but registering
convSpec0 still needs a new registration kind (`reg_allx` / `cs_ofx`) whose `cont_ok` entry
(`co_cc`, `co_small`, `co_doms`) is built from the virtual-member block. The pieces, in order [i]:

1. Move `vlam`/`vsub`/`vnf`/`vfix`/`vmd` from the probe (`design/r282/VCheck.v.txt`) into
   theories (with `vmd` built by `map_constructor_body np (vfix kn md PT)`).
2. Fibre-restricted identity (the next lemma to state), for `QΦ` of ModelNestedGen:
   `∀ w X Y c, TSp X -> TSp Y -> pfst c ≡ tag 0 -> par 2 c ≡ graph(P) ->
    QΦ[convSpec0] w Y c ≡ QΦ[vmd convSpec0] w (J P Y) c`,
   where `J P Y` sends tag 0 to `Y` and tag 1 to the fibres of P (`insF 2 Pv idx`).
   The proof is a simulation on `interp` of the constructor types, in the style of
   `fpin_sim_box` (vsub replaces the applied parameter by `tInd kn 1`).
3. The `hJ`/`hJX`/`hJY`/`hJinv`/`hdisj` facts for this `J`, then `nest_join_acc` (ModelNestJoin), with
   `hacc` from the existing `QΦ_acc` of the virtual block.
4. The transport `QNT[convSpec0] w` ↔ `mu (Nest Θ)` on these fibres, and `co_cc`/`co_small`
   in the `mkfamN`/`ccompG` form of `reg_cont` (ModelContRedex.v:508).
5. A `reg_okb` alternative (`vblock_okb … (vmd …)`) in `reg_all`, then `cs_envx`.

T4 (the env_model instance) depends on T3 reaching typing 229/229 and `env_chk = (true,true,_)`.

## Verification

Measured once at the end (`design/r283/verify-final.txt`, `perf-times.txt`) [m]:

- `make -j8`, `make -q real-all` and `make tests` are all 0. Coverage is clean (no unregistered file).
- PA10 and PANI are identical. Root Consistency Check+PA is identical (1878 lines).
- Layer checks: coredep 18/0, mutualdep 53/0, pipelinedep 0.
- Perf, 3 interleaved rounds against 272e9115f on the Mutual chain:
  - ModelNestedAuto 7.56 → 7.76 s (+2.6%);
  - ModelPairField 7.68 → 7.71 s (+0.4%);
  - ModelTupleField 7.36 → 7.32 s (−0.6%);
  - every other file within ±3%;
  - chain total 69.22 → 69.70 s (+0.7%).
- env_chk φ tyenv: 110.1 s after T2 (base 112.4 s).
- Long tests: not run (per the brief).
