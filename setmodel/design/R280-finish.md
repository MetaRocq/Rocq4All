# Run 280: match class and inner walk in the pair-field block check

Base e06485e46 (run 279 docs). Brief: change the checker so that convSpec0 is
accepted as a container inside `typing` (T1..T6).
**Result:** T1 and T2 landed. T3, T4 and T5 did not. Typing is still 228/229.

## T1 (3626e3aec): match class in `vb` (ModelPairField)

`vb (tCase ci p c brs)` is accepted when all of these hold:
- the scrutinee `c` and the `pparams` are kn-free;
- `psort` is not propositional;
- every branch body satisfies `brokb`: a kn-free small closed type (`dfreeb`), a
  block field after at most one step (`cblkb'`), or a walk reaching a block
  field under `tUp` (`cwk`).

Semantics:
- `vA` is the union (`bigU`) of the branch `cA`s.
- `vB` and `vG` are `case_sel (interp g0 w γ c) (mapi … brs)` in the branch
  environment `brenv`.
- Soundness: `Qop_case` (interp_tCase + case_val_args + Qop_free/map_free),
  then `CaseA.acc_case_mapi` per branch (`brok_acc`), with `AccR_weakA` into
  the union.
- Smallness: `CaseA.small_case_sel_gen` (`brok_small`).
- `vb_small` now takes `AC.TSp (lvl w s0) X` (statement change; vb_small is
  local to ModelPairField).
- `ModelCaseAcc` now comes right after `ModelParamAcc` in `_RocqProject.in`.

## T2 (4ca74e33d): match class at inner positions

`caseb t` (the tCase check on `strip_up t`) is factored out of `vb`.
`stcase a := stepP caseb a` is a new `compb` alternative, so a component whose
δ/β/ι walk (ModelWalk's `walk`, no counter) reaches a match is accepted.
- `cA`, `cB` and `cG` are now wrappers over `cA0`, `cB0` and `cG0` with
  `caseA`, `caseB` and `caseG`.
- Soundness: `stcase_acc` (acc_transfer + stepP_in + case_acc) and
  `stcase_small`.
- δ stays at inner positions; the top level is untouched.

## Measurements [m]

| after | typing | term | regs | vmd convSpec0 rejected | env_chk φ tyenv |
|---|---|---|---|---|---|
| base (r279) | 228/229 | 63/63 | 28 | 26/661 (P2 = β only) | (true,false,28) 114.8 s |
| T1 | 228/229 | 63/63 | 28 | 26/661 | (true,false,28) 110.25 s |
| T2 | 228/229 | 63/63 | 28 | 26/661 | (true,false,28) 110.9 s |

The 26 rejected fields of the virtual member (VCheck = P5 without `nrm`; the
checker alone does the work) break down as:
- All_local_env(strip) 10
- All(inner/doms) 8
- case_side_conditions(args-occ) 4
- unreg case_branch_typing 4

The brief's target "after T1+T2 reproduce P5's 8/661" was NOT reached.
P5's 8 depended on the measurement-only `nrm` (δ, η of `UpA(Π…) f`, and case
collapse).

## The single remaining wall (diagnosed, probes in design/r280)

Every remaining rejection, the 8 two-slot fields included, comes from one
syntactic form: a partial application of a transparent constant under `tUpA`,
`λ(context).UpA(lift_typing0 @ λλ.Up(convSpec0[…]))`. That is the
`All_local_env (lift_typing typing)` family after the vsub/β of the virtual
member.

1. **All_local_env(strip):** `contb_atP` needs `strip_lams #|ce_doms|` of the
   family, which is 2 λs. The family has only one syntactic λ.
2. **All(inner/doms) 8** (VOne.v.txt, `vtwo`): the body is
   `Up(((on_def_type @ λ(context).UpA((lift_typing0 @ λ(term[]).λ(term[]).Up(convSpec0[#13,#2,#1,#0])))) @ #9) @ #0)`.
   - `deltab` gives NONE, because `dargb` (`dpig`) wants a λ under the first
     binder and finds `UpA(lift_typing0 @ …)`.
   - With a permissive argument guard, δ then β gives
     `(UpA((lift_typing0 @ λ(term[]).λ(term[]).Up(convSpec0[#12,#11,#1,#0]))) @ Cjudgment_0[…])`.
     After that the walk stops (NONE), because `dstk` does not look through
     `tUpA`.
   - The stcase route of T2 cannot fire, because the walk never reaches the
     `option_default` match.
3. **T3, tuple view on case_side_conditions** (VOne-tuple.out.txt, `vthree`):
   `tinfo` holds; nargs = nPTs = 12; `tnoocc` passes.
   - Every parameter slot passes `pqb` except slot 1, the wf_local family
     `λ(global_env_ext).λ(list[context_decl…]).Up(All_local_env[λ(context).UpA((lift_typing0 @ …)),#0])`
     against `Π(global_env_ext).Π(list[context_decl…]).S`.
   - The virtP slot passes.
   - Every component passes `tcokb` except the `All_local_env` one.
   - So no two-slot container rule is needed. The tuple route is blocked only
     by wall 1/2.

## Proposed next step [i]

Add one normaliser `lamify` ("δβ until λ"):
- When the term under the binder prefix is not a λ, strip `tUpA`/`tUp` (the
  interp is unchanged, `interp_unupa`).
- If the head is a transparent kn-free constant, apply `deltab`; its
  `dbodyk` returns the residual `λj. body[P']` once the stack is consumed.

Use `lamify` in `dpig` (ModelDpi) and in `contb_atP`'s `strip_lams`
(ModelNestedAuto ContFieldB). Let `dstk` look through `tUpA`.
- Soundness: δ/β equalities under binders (lam extensionality) at a fixed
  stratum, using the existing `dargb`, so there is no fuel.
- Cost: this edits ModelDpi and ModelNestedAuto, the container checker used by
  every registration. It needs coordinator approval, and the perf of
  env_chk must be re-timed.

After this change, P5's remaining 8 should vanish by themselves, because the
tuple view would then accept them. T4 (semantic identity and registration)
and T5 are unchanged from run 279's list.

## Verification [m]

- make -j8, `make -f Makefile.rocq -q real-all` and make tests: all 0. Coverage is clean.
- PA10, PANI and Root Consistency Check+PA (1878 lines): identical.
- Layer checks: coredep 18/0, mutualdep 53/0, pipelinedep 0.
- Perf: ModelPairField compile time went from 7.23 s to 7.58 s on average (+5%, 3 interleaved rounds). env_chk φ tyenv took 110.9 s, against 114.8 s in run 279.
- Long tests: skipped by user request.
