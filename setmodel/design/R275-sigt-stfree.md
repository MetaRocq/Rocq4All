# Run 275: sigT components and walk-free components; two-position containers blocked

Base 6f1e98694 (runs 273+274 pushed). Measurements are in `design/r275/`.
Tags: [m] measured, [i] inferred, [g] guess.

## Start

The tree had been rebased after the last build. `make -j8` rebuilt 10 files
(ModelDpi, ModelWalk, ModelIota, ModelNestedAuto, ModelContKind, ModelContRedex,
ModelPairField, ModelSigView, Instance/ModelNestedShape, Instance/ModelNestedShapeC) and exited 0 [m].

## T1: lift_typing0 ×4 (commit 0375ad411): typing 222 → 226/229 [m]

**Layering.** ModelSigView now sits below ModelPairField. ModelSigView Includes
ModelContRedex. `eqS_nat_elim'`, `pval`, `pdec`, `pdec_pval` and `acc_img2` were
moved into it verbatim. ModelPairField Includes ModelSigView. The order in
`_RocqProject.in` was swapped to match.

**(i) Accessibility of a dependent pair.** The new lemma is `acc_sigimg` (ModelSigView).
It covers an image `{pval y1 y2 | y1 ∈ C, y2 ∈ F2 y1 X}` whose first component C does not
depend on the hole, under a premise P that does not depend on X. The data are read at
`pfst (pdec y)` and `psnd (pdec y)`. The proof uses `acc_img2` and `AC.acc_sig_free`, so no
tagging is needed: the first component is hole-free in every measured field, so
the `acc_sigma` of `r268` was not needed [m].

**(ii) The `vb` sigT case** (ModelPairField). It applies when `pairv` returns None and
`sigv` gives (sA,s1,s2,sB,idecl). Its conditions:
- B is `tLambda _ _ sl A' _ body` with `A' == A`;
- A is block-free, and sl is not propositional;
- `compb` holds on the body;
- `bsmallb` and `lvl_leqcb` hold;
- `sortokc u sB body` and `lvokc u (sort_of_product s1 s2) body` hold.

`vA/vB/vG` read the body at `scons (pfst (pdec y)) γ`. `lam_par` shows that the
premise P (`b ∈ setPi …`) at X is equivalent to P at X0.

**(iii) The `hsig` premise.** It is a Context hypothesis of the VBlock and NB sections, and
a premise of `nested_shape_gen` added after the pair premise. `nested_shape_auto`
discharges it with `discriminate`, `nested_shape_autoc` with `bf_of_sig`.

**Walk-free components (`stfree`).** After (i)–(iii) only one field was gained (223/229) [m].
The diagnostic (`r275/Res5.v.txt`) showed that the sigT component was now accepted, and
that the blocker was component A, `option_default (λtm. P tm (j_typ j)) (j_term j) unit`
with `j_term = None`. It is not syntactically block-free, but its walk reaches `Up(unit[])`
[m]. `stfree a := stp (no_ind_occ kn) a <> None`. With this, `compb`, `sortokc`, `lvokc` and
`cA/cB/cG` treat such a component as constant (∅ data). The proofs are `stfree_eq`
(stepP_in both ways, then Qop_free) and `stfree_acc` (`acc_const` plus `AccR_ext_T`).
Result: typing 226/229 [m].

Residual after T1 [m]: case_side_conditions (args-occ), case_branch_typing
(unregistered), convSpec0 (unregistered).

## T2: case_side_conditions: not landed (three attempts)

Use site: arguments 1 (`λΣΓ.Up(All_local_env_c[…])`) and 2 (`λΣΓtT.Up(typing[…])`)
both mention the block. All other arguments are block-free [m] (`r275/Res7`).
The registration at p1=1 passes; p1=2 fails only on the η-short
`ctx_inst[UpA((#16 @ #15)),…]` [m] (`r275/P4-registration-probe.out.txt`).

1. **`jacc_of_sep` with the registration data** (`r275/T2-attempts.v.txt`, `att1`).
   A registration (`ccompG`) gives data `cg_B idx` that depend on the values of the
   other parameters. The JAcc needed by `acc_comp2` wants data in X that are uniform in Y.
   Failing goal:
   `AccC n (fun X : ZFSet -> ZFSet => Θ X Y) AX (BX Y0) (gX Y0)`, from
   `cc1 : forall Y, TSp n Y -> AccC n (fun X => Θ X Y) AX (BX Y) (gX Y)`.
2. **One registered position, with the second reading in the index** (`att2`).
   Here the data move with X. Failing goal (third component):
   `forall X', TSp n X' -> (forall b, b ∈ BX (Ψ2 X0) j x -> InT X' (gX (Ψ2 X0) j x b)) -> x ∈ Θ X' (Ψ2 X') j`,
   with only `hc : … -> x ∈ Θ X' (Ψ2 X) j` available.
3. **η-expanding the p1=2 argument** (`r275/T2-attempt3-eta.v.txt`). This is needed to
   register p1=2, so that a p1=2 AccC exists at all. Failing goal:
   `app F a ≡ lam D (fun x : ZFSet => app (app F a) x)`. It is false in general (a ∉ dom F
   gives ∅). It needs the family's value to lie in the Π type, which the hole value
   `mkfamN` gives only in the domain [i].

Conclusion [i]: a two-position use needs a registration whose data at p1 provably do not
read the other family parameter. Both fields here mention only one of the two
(`wf_pctx` mentions only wf_local_fun, `ind_inst` mentions only typing). One option is a
field-wise registration over a SET of positions, where each field mentions at most one of
them. Another is to inline non-recursive one-constructor inductives (a generic n-ary
`pair_sem`), which reduces the use to single-position container uses after β.
DECISION NEEDED.

## T3: case_branch_typing: not landed

Registration probe [m] (`r275/P4-registration-probe.out.txt`):
- p1=0 fails `pi_okgb`;
- p1=1 and p1=2 fail only the `All2i[…λiλcdeclλbr.Up(prod[All2[…], let … in prod[…]])…]` field;
- p1 ≥ 3 have no family type.

Three attempts:
- p1=0: pi.
- p1=1: All2i body, which needs the pair/ζ reading in the registration check. That check
  lives in ModelContRedex, BELOW ModelPairField/ModelWalk (a layering obstacle).
- p1=2: same field.

Even registered, the use has arguments 1 and 2 block-occurring, with both inside the SAME
field. So it needs T2's two-position reading in its harder, non-separable form [i].

## T4/T5: not attempted (budget)

## Perf and verification [m]

- 3 interleaved rounds against base 6f1e98694, with load about 1.0–1.1 (`r275/perf-summary.txt`).
  Medians: ModelPairField +3.9%, ModelNestedShape +1.8%, ModelNestedShapeC +0.9%,
  ModelSigView -0.3%. The protected files and Born* are within ±1.4%
  (ModelNestedEnvTests 93.1 → 93.3 s).
- `env_chk φ tyenv` = (true,false,28) in 101.9 s, quiet (`r275/envchk-final.txt`). Run 274 measured
  86.3 s (T0) and 92.3 s (T1b, load 3.2). The increase comes with the extra accepted fields and the
  `stfree` walks [i]. It was not optimised in this run (deviation).
- make 0, real-all -q 0, tests 0, coverage clean (5 pre-existing pipeline files), PA10/PANI
  identical, coredep 18/0, mutualdep 50/0, pipelinedep 75/218/0, Root identical (1878 lines)
  (`r275/verify-final.txt`).
- Long tests (`rm tests-long/*.vo; make -j8 long-test-typing long-test-cs`): exit 0 in 1894 s.
- Native closure: the edited Mutual modules are not in the r231 closure (as in run 274), so the
  gate line was not re-run [i].

## T6

This note, design/r275, and the handoff block. README unchanged: no new file
(Mutual stays at 50 files).
