# Run 270: product-domain δ arguments, leftover-argument β/δ

Base 8348fa2da (run 269 docs). Commits: 897b544a6 (T1), be9b285bf (T2), and the docs commit.
Tags: [m] measured, [i] inferred, [g] guess.

## T1: the level check for function-typed δ arguments (landed)

Diagnosis, probe `r270/P3-levels.v.txt`, output `P3-levels.out.txt` [m]:

- s0 = `Type(PCUICCumulativitySpec.82)`. |φ| = 4693, |clos_cs φ s0| = 4809.
- All 6 failing convSpec0 δ targets (conv_predicate, conv_branches, conv_mfixpoint ×2,
  conv_mfixpoint_up ×2) are monomorphic, with use-site instance `[]`. So the instance
  substitution is not involved, and neither are the constant's own constraints.
- The comparison direction is right: `s0 ≤ S`, which is what `univ_in_sort` needs.
- The leaf sort is `Type(CS.N)` (N = 554/631/632/746). The inequality follows from the
  GLOBAL constraints, but only by transitivity: `CS.82 = All_Forall.78` and
  `CS.N = All_Forall.78`.
- The Π levels are `sort_of_product` unions of the form `[0, BA…, CS.N+1]`.
- `leqcb` is a one-step test (one constraint, then `lsubb`, which is exact membership).
  It cannot chain two constraints, and it cannot compare `(N,0)` against `(N,1)`.
  The earlier "level" failures were this incompleteness, not a missing constraint.

Fix (new file `theories/Mutual/ModelDpi.v`, functor `ModelDpi`, Includes `ModelConstSmall`;
ModelNestedAuto now Includes `ModelDpi`):

- `lvl_leqcb2 φ s s0`. First `lvl_leqcb`. Otherwise each expression is bounded either by
  `edomb`, or through one constraint whose other side is bounded by `leqcx` (exleb, or one
  more constraint with an exleb bound). No fuel: there are two fixed steps.
  Its soundness lemma is `lvl_leqcb2_spec`.
- `dpig lev blk free D a` and `dpig_sound` are the run-269 `dpib` (T3a), parametrised by the
  level, block and free tests. A λ argument at `Π A. D'` must have domain `A` (`eqb`), `A`
  must be block-free, closed and small (`dfreeb`), the product level must fit, and the
  body must be accepted at `D'`.
- `lam_in_piV`, plus `lam_small'` (a copy, because ModelNestedAuto defines `lam_small`).
- ModelNestedAuto: `dargb`'s block branch is `dpig (lvl_leqcb2 φ s0) … dfreeb`.
  New: `dfreeb` and `dfreeb_small`.

Effect [m]: with `lvl_leqcb2`, the first argument of all 6 convSpec0 δ targets is accepted
(probe P4). The fields still fail later, because after δ they reach `prod`/`All2`/`All3`
bodies (T3, T5). Counts are unchanged.

## T2: leftover-argument β and δ (landed)

- `bstk` and `dstk` read the application spine and KEEP the annotated nodes (`stkn`).
- `dbodyk` is `dbody`, except that once the body is no longer a λ, it re-applies the
  remaining nodes (`mkst`).
- Lemmas: `bstk_sound`, `dstk_sound`, `dbodyk_eq`, `dbodyk_guard`, `dguardk_transp`.
- `deltab`/`redb` use them; `delta_in`/`red_in` are reproved. The new lemma is
  `delta_headk`. `delta_head` is kept unchanged.
- `unupa`: dpig looks through `UpA` at a λ argument.
- `blkapp`/`blkapp_small`: a block argument at a sort may be an unreduced application
  `Up((λ x y. Up(typing ..)) #1 (Cterm3 #0))`. Its value is small without reducing it:
  `app_small'` gives an application of a small value, and a λ over a small closed domain
  is small. These checks hold for every γ, which is what `dpig_sound` requires.

Effect [m] (P5-chain-T2.out.txt): the 4 lift_typing0 typing fields now reduce

    lift_typing0 … @ Cjudgment_0[…]
      -> lift_sorting @ UpA(…) @ λ.λ.Up(…) @ Cjudgment_0[…]
      -> Up(prod[option_default … Cjudgment_0[…] … Up(unit[]), sigT[t, λ.prod[…, Box[and…]]]])

They stop there. The next steps are ι (`option_default` on `Cjudgment_0`, T4) and
prod/sigT (T3). In addition, `field_okb` takes only one step (T5).

## T3–T7: not landed (not started)

What the remaining fields need, from the measured chains [m] and the existing code [i]:

- T5 (multi-step). `field_okb` is `field0b t || field0b (stepb t)`.
  - A structural bound by the environment suffix needs the Block context to see the
    constants as a list (`cdf` is an abstract `kername -> option constant_body`).
  - So `cdf` would be replaced by a declaration list, and `deltab` would continue in the
    suffix before the unfolded constant.
  - This changes the Context of Section Block and the instantiation in
    `Instance/ModelNestedShape(C)` [i]. Internal statements only.
- T3 (variant entries). `cont_ok` (ModelNestedAuto.v:124) carries one entry per container.
  - A prod/sigT entry needs the Q1a lemmas (`acc_img`, `acc_diag_prod_img`, `acc_sigma`;
    design/r268/Q1a.v.txt). It also needs the link from the real `prod`/`sigT`
    interpretation to an injective image of pairs (`in_ind_sem_v`/`is_ctor_val`,
    ModelRecursive.v).
  - Every typing field 1–4 and every convSpec0 field reaches a `prod[…]` or `sigT[…]` body
    after δ [m]. So no field can pass before T3.
- T4 (ι): not started. Routes (a)/(b) are unchanged since run 269.
- T6/T7: these depend on all fields passing.

## Remaining fields [m chain, i needs]

| # | block | field | stops at (after T2) | needs |
|---|-------|-------|---------------------|-------|
| 1–4 | typing | lift_typing0 redexes | `Up(prod[option_default …Cjudgment_0…, sigT[…]])` after 2 δ | T5, T4 (ι option_default), T3 (prod, sigT) |
| 5 | typing | case_side_conditions | stuck at the head | T3 (prod), Q1 flag (typing inside a container argument) |
| 6 | typing | case_branch_typing | unregistered | ζ, prod with 2 family parameters (T3) |
| 7 | typing | All[fix_obligation, on_obligation…] | stuck | δ+β in the inner body (T5), prod |
| 8 | typing | convSpec0[…] | unregistered | T6 |
| 9–14 | convSpec0 | conv_predicate, conv_branches, conv_mfixpoint(_up) ×4 | first argument accepted (T1). After one δ: `prod[conv_ctx_inst…]`, `All3[…conv_branch…]`, `All2[…, λλ.Up(prod[…])]` | T3 (prod diagonal), T5 (nested δ of conv_branch) |

Counts [m]: typing 221/229, convSpec0 655/661, term 63/63, registrations 28. These are the
same at base, after T1 and after T2.

## Perf and env_chk [m]

- T1: ModelNestedAuto +0.5%, ModelContRedex +2.3%; protected files within ±0.2%.
- T2 (cumulative vs base): ModelNestedAuto +0.8%, ModelContRedex -0.9%, ModelNestedEnv
  -1.4%, NestedEnvConsistency -0.8%, ModelNestedEnvTests -0.7%.
- ModelDpi (new) is not compared.
- env_chk (EnvChk.v) is base 60.3 / 62.5 s, T1 64.5 s, T2 67.8 s (single runs). That is
  about +5–9% on this probe, which is not a build file. The cause is
  [i] the extra `lvl_leqcb2` fallbacks and the deeper `dpig` traversals on the arguments
  that used to fail fast.

## Decisions needed

1. T5: may Section Block take the constants as a list (env suffix) in place of `cdf`? This
   changes internal statements only.
2. T3: the variant-entry form of `cont_ok` (per Q1a). Should it be a new `centry`
   constructor, or a separate list in `cont_env`?
3. T4: route (a) or (b), still open.
4. Is the env_chk increase from T1/T2 acceptable?

## Final checks (measured)

- Long tests (`rm -f tests-long/*.vo; make -j8 long-test-typing long-test-cs`) exited 0 in 1895 s (design/r270/long.txt).
- Native r231 steps 1–3 printed `changed files: 0` (design/r270/native.txt). The extraction closure is unchanged, so the native gate line was not rerun.
