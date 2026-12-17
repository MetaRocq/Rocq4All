# R312: containers whose field is a product over an applied family parameter (E1)

## Problem (from R311)

`pftree_Σ`: `pfbox (P : nat -> Type0) : Type0 := mk (f : forall n : nat, P n)`,
`Tree := leaf | node (b : pfbox (fun _ : nat => Tree))`.  The old gate
accepts it, `direct_okb pftree_Σ = false`: `pfbox` is not registered by
`cs_ofA (valtC φ) (Some φ)`, so `nested_okcb` rejects `Tree`.

Diagnosis (probe, run 312):
- `reg_okb` (generic family container `GenF`, Mutual/ModelContainerFam.v)
  fails: the field `Π (n : nat). P n` is none of the field kinds.  `P n`
  alone is the `fview` kind (a full application of the family parameter,
  read `Z (cX (pc ⟦args⟧))`); that is how `pbox` registers.
- The virtual-member route `valtC` (`valtbP`) fails at
  `negb (block_noocc kn md)`: it only applies to recursive containers;
  `pfbox` is not recursive.  `vregck` itself holds on `pfbox`, so
  `vregck` needs no change.
- Use side: `nested_okcb φ pbox_env nm_source ptree_lam_block = true`
  already (`pbox` at the lambda key `fun _ => Tree`), so a lambda
  instantiation of a registered family position is handled by the
  existing `nested_okcb` and its soundness; no use-side change is
  expected once `pfbox` registers.

## Supported class

A sixth field view of `GenF`, `qviewF k t = Some (A, s, l)` iff

    t = tProd na s1 s2 A B,  s2 not propositional,
    A closed (wfm _ 0 A), ft k A (block-free),
    s = sort_of_product s1 s2 with s@[ai] = s,
    fview (S k) B = Some l   (B a full relevant application of the
                              family parameter to block-free arguments,
                              which may mention the bound variable),

and `kind_okF` additionally requires `#|l| = m` (the family's arity), as
for `fview`.  So: containers whose constructor fields may additionally be
`Π (x : A). P a1 .. am` with `P` the registered family parameter,
`A` closed, block-free, small by the registration's small-term check,
the product sort not propositional and stable under the abstract
instance.  One product layer only; domains mentioning parameters or
earlier fields are not covered (same limits as `pviewF`).

## Set interpretation

    FTF  = setPi (lvl w s) ⟦A⟧∅ (fun d => Z (cX (pc (map ⟦·⟧(d·γ) l))))
    FBF  = fun _ => AC.dpairs ⟦A⟧∅ (fun _ => oneS)
    FAF  = ⟦A⟧∅ ⨯ oneS
    FgF  = fun f p => ⟨ cX (pc (map ⟦·⟧(pfst p·γ) l)) ; f(pfst p) ⟩

Access by `AC.acc_pi` over `AC.acc_hole` (as `pviewF` uses it over
`acc_sub_hole`).

## Where checked

`kind_okF` (hence `body_okF`, `famc_okgb0`); `skipK` skips `qviewF`
fields from the `fs` small check; the domain is checked small by `fs` in
`pdomsb` (generalised from `pviewF` domains to the domains of both
product views, through `pdomF`).

## Lemmas needing a new case

ModelContainerFam.v: `FTF_acc`, `FTF_in`, `FTF_out` (via a new equality
`FTF_eq_f` for the `fview` case, reused under `scons d`), `FTF_IR`, the
valuation-invariance companions at the abstract instance, `TSF_small`,
`FAF_small`; the internal `GenF` hypotheses `hfs` (one more `= None`
premise) and `hPs` (stated on `pdomF`).  ModelContAuto.v: `skipK`,
`pdomsb`, `hfsK`, `famc_hPs`.  No public statement changes.

## Outcome (run 312)

- T2 (3582d40b2): `qviewF`, `pdomF` and the new `GenF` cases in
  Mutual/ModelContainerFam.v (`FTF_acc`, `FTF_eq_f`, `FTF_in`/`FTF_out`,
  `FTF_IR`, `TSF_small`, `FAF_small`, `AU_small`, `ΦF_maps`); in
  Mutual/ModelContAuto.v `skipK`, `pdomsb` (now over `pdomF`), `hfsK`,
  `famc_hPs`.  The internal hypotheses `hfs` (extra `qviewF = None`
  premise) and `hPs` (stated on `pdomF`) stay discharged by the gate
  check `pdomsb`/`fields_smallgb`.  tests/Mutual/ModelFamTests.v: `al_hPs`
  restated on `pdomF` (internal test hypothesis, not a public statement).
- T3: no code change.  The use side (`nested_okcb`, lambda key
  `fun _ => Tree`) already handled registered family containers;
  `env_model_wf_nestedc` and `env_model_wf_nestedc_guard` build unchanged.
- `direct_okb pftree_Σ = true`; registered list is
  `[pfbox; nested_mutual; nmc_list]`; `pftree_Σ_model` via `direct_model`
  under `wf_ext` only.  `mrtree_Σ` facts unchanged (still rejected).
- `make tests` rc 0; `long-test-envmodel` (OCAMLRUNPARAM=o=120) rc 0,
  125.76 s vs 126.34 s base.
- Compile times (s, base → after): ModelContainerFam 7.91/7.79 →
  7.96/8.10; ModelContAuto 5.36/5.47 → 6.22/5.53/6.37/5.47 (noisy;
  best +2 %, median about +8 %).
- Print Assumptions (design/r312/PA.out.txt): the r310 blocks are
  byte-identical; `pftree_Σ_direct_gate`, `pftree_Σ_model` add no axiom.
- Not covered: product domains mentioning parameters or earlier fields,
  more than one product layer, and the beta-redex field of `mrtree_Σ`
  (E2, not started).
