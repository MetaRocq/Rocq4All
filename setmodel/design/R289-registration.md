# Run 289: registering convSpec0 through its virtual member, and env_model of the typing environment

Base d0831bc05. Commits (author tabareau, no trailer):

- 83f6f2703 T1: `vreg_ccompG`, the container of a block registered through
  its virtual member (theories/Mutual/ModelVirtualReg.v, Section VR).
- 2ec56541a T2: `vreg_cont`; the lazy registration `valtC` in
  `reg_allA`/`cs_envA`, used by `env_chk`.
- b10e96cf4 T4: `typing_env_model` (tests-long/TypingEnvModel.v, opt-in
  target `make long-test-envmodel`).
- the docs commit (this note, design/r289/, handoff, README).

## Results [m]

- `env_chk φ tyenv` = `(true, true, 29)`. The new entry is `("convSpec0", 2)`;
  the 28 entries from before are unchanged. It takes 1161 s under `vm_compute`
  (design/r289/T3-env_chk.out.txt).
- `typing_env_model : … -> env_model (mk_global_env tyunivs tyenv
  Retroknowledge.empty)`, proved by `env_model_wf_nestedc`. The file compiles
  in 1154 s; the `Qed` of `tyenv_chk` takes 1147 s (design/r289/T4-time.txt).
  Its Print Assumptions (design/r289/PA-typing-env-model.out.txt, harness
  PA-typing-env-model.v.txt) uses the same 61 axioms as
  design/r185/PA10.out.txt (names-vs-PA10.txt). The text differs only in
  printing, because the harness has fewer notations in scope.
- Closing verification (design/r289/verify-final.txt):
  - make, make -q real-all and make tests all return 0;
  - coverage is clean;
  - PA10 and PANI are byte-identical, and Root is identical (1878 lines);
  - coredep checks 18 files with 0 violations, mutualdep 56/0, pipelinedep 0.

## T1: the container (ModelVirtualReg.v, Section VR)

- `vregck kn md p1 s0 fs lb` is a boolean check on (md, p1), with
  `T := vptype p1 md`. It checks:
  - `famdP` has type T, and `pidoms 0 T = vdomsA T`;
  - the domains are closed and kn-free, pass `fs`, and `pi_okgb lb fs 0 T` holds;
  - s0 is not propositional;
  - every parameter has a `ptyq`, and the parameters are kn-free and `tclosed`;
  - npars equals `context_assumptions`, which equals the number of parameters;
  - there are no projections;
  - every constructor passes `vctor_okb` (the reflected `vctor_ok`, with
    `vctor_okb_sound`) and has the same number of indices.
- From this check, `vreg_ccomp` instantiates `vnest_ccomp_reg` with
  `D := lamN Ds (fun _ => ∅)` and `Ds := famDs g0 md p1 s0 w []`:
  - `vr_famDs_const`: famDs is constant in idx;
  - hDl, hcl, hDs: by closedness (`interp_closed`, `interp_genv` + `gV_gb_agree`);
  - hFb: from `vr_bbnd1` (body 1 of vmd is 𝕍 s0) and `vblock_hwa`;
  - hGp1/hGp2: `vGp_setq`/`vGp_setq_inv`, with `vr_lam` (`pi_tel_lam`);
  - hct: `vctor_okb_sound`;
  - hC: `vblock_fib` with its four QN hypotheses discharged from the check
    (hpT `vr_hpT`, hnpA, hGp_out `vr_hGp_out` via `vr_tsat_closed`/`vr_par`,
    hproj `vr_hproj`). Since `mkfamN` is definitionally `insF`, this closes hC.
- `vreg_ccompG` turns this into the `ccompG` under `G w ∧ leaf`, with data
  equalities by computation (`ccompG_fun`).
- For bodies j ≠ 0, the fibre is empty (`vr_fibS`), and `vr_ccomp_empty`
  supplies the container.
- `vreg_cont` assembles the `cont_ok` record, with `co_g := g0`.

## T2: lazy registration (ModelContRedex.v, ModelNestedShape.v, ModelNestedShapeC.v)

- `altT`/`noalt`. `reg_allA alt` tests `reg_okb … || alt …`, so the
  alternative is evaluated only where `reg_okb` fails.
- `cs_ofA`, `cont_okbA` and `cs_envA` take `alt_ok alt xo G decls`, the
  soundness of `alt` on each suffix. `cs_ofA_noalt`/`cont_okbA_noalt` show the
  old functions are the `noalt` instances, and `cs_envx` is now derived from
  `cs_envA` (no proof twin).
- ModelNestedShape now Includes ModelVirtualReg. It factors the base-genv
  facts into `base_nb` and adds `valtb` (single body, sort s0, p1 < npars,
  nq, `block_noocc = false`, `vregck`, `vblock_okb` of md and of
  `vmd kn p1 md`) together with its soundness `valt_cont` (`vreg_cont` +
  `block_heq` + `reg_doms_agree0`).
- In ModelNestedShapeC, `valtC φ` instantiates `valtb` with the clos_cs
  oracle, and `env_chk`, `nested_okcb` and `env_model_wf_nestedc` use
  `cs_ofA (valtC φ)` / `cont_okbA (valtC φ)`. `alt_ok` is discharged from
  `hm (S k)`.

Changed statements: design/r289/stmts-changed.txt.

## Perf [m] (one round, base d0831bc05 vs new; design/r289/perf-times.txt)

```
ModelContRedex           5.81   5.86  +0.8%
ModelSigView             6.23   6.13  -1.6%
ModelPairField           7.75   6.93 -10.5%
ModelTupleField          7.12   7.01  -1.6%
ModelVirtualMember       6.95   6.93  -0.3%
ModelVirtualNest         6.21   6.12  -1.4%
ModelVirtualReg          6.03   6.56  +8.9%
ModelNestedShape         5.96   6.27  +5.2%
ModelNestedShapeC        6.12   6.26  +2.4%
```
No file is above +10%. ModelVirtualReg (+8.9%) gains the new Section VR proofs;
ModelNestedShape (+5.2%) now Includes ModelVirtualReg and gains `valt_cont`.
The times are a single round and include about 5 s of startup per file.

## Next

- The `tyenv_chk` Qed (about 19 min) is the cost of the capstone. It is
  dominated by evaluating `vblock_okb` on `vmd kn 2 convSpec0`, and by the
  other blocks.
