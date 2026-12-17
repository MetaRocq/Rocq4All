# R310: W-style containers on the direct nested route

## Problem (from R309)

`WTree A := wnode : (nat -> WTree A) -> WTree A` is not registered by
`cs_ofA (valtC φ) (Some φ)`: its constructor field `nat -> WTree A` is a
product over a recursive occurrence.  In the generic family container
(`GenF`, theories/Mutual/ModelContainerFam.v) the field kinds are
`fview` (the family parameter), `rviewF` (a recursive occurrence of the
block, applied to its parameters), the abstract container kind `cfb`, and
otherwise a field free of the block (`ft`).  The product field is none of
these, so `kind_okF` fails, `famc_okgb` fails, the block is not
registered, and `nested_okcb` rejects `Tree := node : WTree Tree -> Tree`.

## Why not a new `cfb` kind

The abstract kind interface `fkind_ok` only lets a kind read the
family slots `Z (cX _)` (its `ko_ag` agreement hypothesis constrains
`Z` on `cX` only).  A product over a recursive occurrence must read the
recursive slots `Z (cY _)`, which are constrained only one way at a time
(`FTF_in` / `FTF_out`).  Lifting `fkind_ok` to that would mean splitting
`ko_ag` and re-proving every lifted kind; extending `GenF` itself is
smaller.

## Design

A fifth view in `GenF`:

    pviewF k t = Some (A, s, j', l)   iff
      t = tProd na s1 s2 A B, s2 not propositional,
      A closed (wfm _ 0 A), ft k A (block-free, abstract-instance stable),
      s = sort_of_product s1 s2 with s@[ai] = s,
      rviewF (S k) B = Some (j', l).

Read as `setPi (lvl w s) ⟦A⟧ (fun d => {a ∈ bbnd j' | a ∈ Z (cY (j', ⟦l⟧[d·γ]))})`
with access data from `AC.acc_pi` over `acc_sub_hole`.  The domain is
interpreted in the empty environment (closed), so the access bound
`⟦A⟧ ⨯ oneS` does not depend on γ.

Obligations:
- access: `acc_pi` + `acc_sub_hole`;
- agreement (`FTF_in`/`FTF_out`): domain by closedness + `IR_gV`, codomain
  by the recursive case at level `S k` under `scons d`, products monotone in
  the codomain at a fixed level;
- valuation invariance: level by `s@[ai] = s` (abstract instance) or
  agreement; domain by `IR`;
- smallness: the domain must be small.  `famc_okgb` gets an extra check
  that every such domain passes the registration's small-term check `fs`;
  the product is then small via `setPi_typing` at the block level after
  moving the level (codomain lies inside `Z`, which is small).

## Supported class

Containers whose constructor fields may additionally be
`Π (x : A). I params` with `A` closed, free of the block, small by the
registration's small-term check, the product sort not propositional and
stable under the abstract instance, and `I params` a recursive occurrence
in the `rviewF` shape.  One product layer only; domains mentioning
parameters or earlier fields are not covered.

## Not changed

Public statements (`direct_model`, `direct_consistency_gen`,
`direct_empty_inductive`, guard versions, `env_model_wf_nestedc`) keep
their statements; the new hypotheses are internal to `GenF` sections and
are discharged in ModelContAuto.

## Outcome (run 310)

- Implemented in `ModelContainerFam.v` as a fifth field view `pviewF`
  (not as a `cfb` kind: `ko_ag` only constrains `Z (cX _)`, so a kind
  cannot read the recursive slots `cY`).  Interpretation
  `setPi (lvl w s) ⟦A⟧ (fun d => {a ϵ bbnd .. j' | a ∈ Z (cY ..)})`, access by
  `AC.acc_pi`, with `FTF_in/out`, `FTF_IR`, `TSF_small`, `FAF_small` extended.
  New context hypothesis of the (internal) `GenF` smallness section: `hPs`
  (the domain of each `pviewF` field is small), discharged in
  `ModelContAuto.v` by the new conjunct `pdomsb` of `famc_okgb` (the domain
  passes the registration's `fs`); `skipK` also skips `pviewF` fields.
- `direct_okb wtree_Σ = true`, `direct_okb uwtree_Σ = true`,
  `nested_env_okcb .. wtree_env = true` and `nested_gap_ok` on `wtree_Σ`
  (tests/Nested/GateImplicationCounterexample.v); `wtree_Σ_model` gives
  `env_model wtree_Σ` from `direct_model` under `wf_ext` alone.
- Public statements unchanged; Print Assumptions in design/r310/PA.out.txt
  (only the `IZFU`/`ChoiceOp` parameters and primitive-type axioms).
- `long-test-envmodel`: 126.21 s before, 125.84 s after (rc 0 both).
