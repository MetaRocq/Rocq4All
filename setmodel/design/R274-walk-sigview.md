# Run 274: a δ-measured walk, the option_default component, and the sigT view

Base 8a961511b (run 273, local) on ff5dfd83b. Measurements are in `design/r274/`.
Tags: [m] measured, [i] inferred, [g] guess.

## T0: repairing `stepw` (commit b78bf083b)

**Defect.** Run 273's `stepw P l t` used one walk entry per step of any kind,
so the walk was a step counter (fuel).

**New walk.** It lives in `theories/Mutual/ModelWalk.v` (plain, not a functor).
δ is the only measure:

- `walk ns ds P l t` first runs `nseq4`, a fixed composition of at most four
  non-δ steps (`nst ∘ nst ∘ nst ∘ nst`). There is no counter.
- It then takes a δ step `ds`, which returns the head constant c.
- `dwalk` looks for c's entry in the walk:
  - It continues with the suffix strictly after that entry, and recurses
    structurally on that suffix.
  - If c is not in the walk, it stops.
- With walk `[]` there is no δ step at all, and only the non-δ composition
  runs. `nested_shape_auto` (walk `[]`, `cdf = fun _ => None`) therefore
  keeps its pre-273 β step [i].

**Generic lemmas.**

- `walk_R`: every reduct is related to the start, for a reflexive,
  transitive SProp relation R that is preserved by each ns/ds step.
- `walk_P`: if the walk accepts, P holds on the reduct.

**Instances in `ModelNestedAuto.v`.**

- `inormw` (ι-normalisation of arguments) is `walk istn idel (fun _ => false)`.
  `inormw_eq` follows from `walk_R`.
- `stepP P t` is `walk nstep dstep P cwalk t`. `stepP_in` and `stepP_P` keep
  their statements.

**Cost** [m] (`r274/prof*.out.txt`). `env_chk` went from 115.5 s to 86.3 s.
At the end of T1(a) it is 91.4 s.

| profile | time |
|---|---|
| registrations only | 30.4 s |
| env_chk, walk `[]` | 74.3 s |
| env_chk, walk `rest` | 111.7 s |

- `Prof2` (per variant) shows that the extra ~40 s came from
  `vfield_okb` = `field_okb t || vf0 t || stp vf0 t`. It walked twice, and
  `vf0` → `contPb` → `vbs` nests a third walk at each outer step.
- The fix is a single walk with the predicate `vP := field0b || vf0`:
  - `vfield_okb t := stp vP t <> None`;
  - `vd` is the accepted reduct;
  - `xA/xB/xG` branch on `fz (vd t)`.
- A cheaper variant, `stp0` (component walk `[]` inside `vbs`), was
  measured and rejected. It lost one typing field and one convSpec0 field.
- `walk` skips the δ computation on an empty walk. `inorma` is lazy.

**Counts.** They are unchanged: typing 222/229, convSpec0 661/661,
term 63/63, 28 registrations.

## T1(a): component A of lift_typing0 (commit 5129dafd9)

**Probe** (`r274/res3-probe.out.txt`, `res4.out.txt`) [m]. The `dargb` check
of `option_default`'s argument 3,

    λ(Up(term[])).((UpA(λλ.Up(typing…)) @ #0) @ …)  :  Π(Up(term[])).Up(S)

failed for two reasons:

- `blkapp` had no `tUpA` case. The decision allows it.
- `dfreeb (Up(term[]))` failed because `fsmall2b` had no `tUp` case.
  Run 273 had not identified this cause.

**Fix.**

- `blkapp` gains `tUpA _ _ f => blkapp f`.
- `dpig` gains `tUp _ _ D' => dpig D' a`.
- `fsmall2b` gains `tUp _ _ A => fsmall2b A`.
- Each case is sound by `interp (tUp/tUpA …) = interp …`.

**Result** [m] (`res2-T1a.out.txt`). Component A of all four fields now
δ/ι/β-reduces and is accepted. The fields still fail on component B:
`sigT[t, λ(t).prod[…, Box[and[…]]]]`. Counts are unchanged.

## T1(b): the sigT view, part 1 (commit b646a3ccc)

`theories/Mutual/ModelSigView.v` is a functor over ModelPairField. It provides:

- `sig_view`: params `[A : Type sA; P : Π(_:A). Type sB]`, one constructor
  `(x : #1) (p : #1 #0)`.
- `sig_view_inv`.
- `sig_char`: an element is `pval y1 y2` with `y1 ∈ a` and `y2 ∈ app b y1`.
- `sigv`, `sig_sem`, `bf_of_sig`.

`sigv` recognises `sig` and `sigT` in the typing environment [m]
(`SigChk.v.txt`).

**Not done.** The `vb` case for `tInd sigT [A; λ(A).body]` is not written.
It needs four things:

- a VBlock hypothesis `hsig`, which would be a new premise of
  `nested_shape_gen` discharged by `bf_of_sig`;
- an accessibility lemma over the union `⋃_{y1∈A} {pval y1 y2 | y2 ∈ B y1}`
  (an `acc_pairimg` analogue whose second component depends on y1);
- a reading of the body at `(pfst (pdec y)) :: γ`;
- the `vbs/vA/vB/vG` data sets for the dependent case.

The existing `vb_acc` and `vb_small` work at a fixed γ, so the binder is the
new difficulty [i]. Counts are unchanged.

## T2–T4: not attempted

After T0, T1(a) and T1(b) part 1, the run budget went to the mandatory perf
comparison and the long tests.

The fixed Diag classifier (`r274/Meas.v.txt`, `cwhy`) labels
`case_side_conditions` as **(args-occ)**, not "(level)". The block occurs in
an argument other than p1, as in `ctx_inst[UpA((#16 @ #15)),…]`. That is
T2's real blocker, and it matches R272 P3.

## T5: residual table (typing, 222/229) [m]

| field class | # | blocker |
|---|---|---|
| lift_typing0 ×4 (`occ:app`) | 4 | component B = sigT (vb case missing) |
| case_side_conditions | 1 | cont-bad (args-occ): two-position registration (acc_comp2) |
| case_branch_typing | 1 | unregistered: pi_okgb at p0, All2i prod/let at p1–2 |
| convSpec0 | 1 | unregistered: container prototype (T4) |

## Perf and long tests

**Perf** [m]. There were three interleaved rounds against base ff5dfd83b,
rebuilt in place in r271base. The load average was 1.7 at the start and
1.1 at the end. Results are in `r274/perf-summary.txt` (means) and
`r274/perf.raw.txt`.

```
tests/Nested/ModelNestedEnvTests.v                      base   94.15 new   93.96  -0.2%
theories/Mutual/Instance/ModelNestedShape.v             base    5.53 new    5.66  +2.2%
theories/Mutual/Instance/ModelNestedShapeC.v            base    5.75 new    5.88  +2.1%
theories/Mutual/ModelDpi.v                              base    5.81 new    5.80  -0.2%
theories/Mutual/ModelNestedAuto.v                       base    6.44 new    6.80  +5.6%
theories/Mutual/ModelPairField.v                        base    6.48 new    6.50  +0.3%
theories/Nested/ModelNestedEnv.v                        base   20.10 new   20.19  +0.5%
theories/Nested/NestedEnvConsistency.v                  base    7.37 new    7.39  +0.3%
theories/Nested/Pipeline/ModelNestedBornEnv.v           base   10.98 new   10.98  -0.0%
theories/Nested/Pipeline/ModelNestedBornFold.v          base   11.24 new   11.21  -0.2%
theories/Nested/Pipeline/ModelNestedBornFoldK.v         base   10.94 new   10.93  -0.1%
theories/Nested/Pipeline/ModelNestedBornKbxNp.v         base   10.98 new   10.84  -1.2%
theories/Nested/Pipeline/ModelNestedBornSelf.v          base    8.03 new    8.00  -0.4%
```

- Every file is within the relaxed 10% limit. The largest change is the
  edited `ModelNestedAuto.v` at +5.6%.
- The Shape files are +2.1% to +2.2%.
- The protected files (Env, EnvConsistency, EnvTests, Born*) are within
  ±1.2%.
- `env_chk` [m]:
  - 86.3 s after T0 (base run 273: 115.5 s; run 272: 88.5 s).
  - 91.4 s after T1(a).
  - 92.3 s after T1(b), measured with a concurrent base build at load 3.2.

**Native.** The edited and new modules (`ModelNestedAuto`, `ModelPairField`,
`ModelWalk`, `ModelSigView`, `ModelDpi`, `ModelConstSmall`) are not in the
dependency closure of the r231 driver roots (352 files) [m]. The extraction
closure is therefore unchanged, and the gate line was not re-run.

**Verification** [m]:

- make 0, `real-all -q` 0, tests 0.
- coverage clean (5 pre-existing pipeline files).
- PA10/PANI identical.
- coredep 18/0, mutualdep 50/0, pipelinedep 75/218/0.
- Root identical (1878 lines).
- Long tests exit 0 (1900 s, load 0.7 to 1.1).
