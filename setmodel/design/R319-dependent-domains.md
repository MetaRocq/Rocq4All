# R319 — product-telescope domains depending on earlier binders (design D1)

Base `13adbffe8`, branch `setmodel-m6`.  Follows R315 (closed telescopes) and
R316 §Q3 D1.  Witness: `dptree_Σ` in `tests/Legacy/GateGapWitnesses.v`
(`forall (n : nat) (v : vec nat n), A`).

## Class supported

A container field of the form

    forall (x1 : A1) ... (xn : An), C        (n >= 1)

where every domain `Ai` mentions no de Bruijn variable other than the earlier
binders `x1 .. x(i-1)` of the same telescope (`wfm (fun _ => true) (i-1) Ai`),
is free of the family (`ft`), every product sort is non-propositional and fixed
by the abstract instance, and the codomain `C` is a field view `fview` (the
parameter, or the family parameter fully applied to free terms, possibly
mentioning `x1 .. xn`).  Domains still may not mention container parameters,
earlier fields or indices (D2/D3 are not started).  The one-layer W-style view
`pviewF` is unchanged (closed domain).

## Changes (all in `theories/Inductive/ModelContainerFam.v` unless noted)

* View: `qviewF k t := qviewD 0 k t`, where `qviewD d k` checks the domain
  with `wfm (fun _ => true) d A` and recurses with `qviewD (S d) (S k)`.
  `qviewF_inv` becomes `qviewD_inv` (depth-indexed); `pdomF` unchanged
  (the list of domains).
* Semantics: `QTF`, `QAF`, `QBF`, `QgF` take a local environment `ρ` of the
  telescope binders; domains are read at `ρ` (`FTF` etc. start at
  `ρ = fun _ => ∅`), `ρ` is extended with `scons d ρ` under each layer.
  `QAF w ρ ((A,s)::Ds) = AC.dpairs (interp ρ A) (fun d => QAF w (scons d ρ) Ds)`:
  still valuation-independent.
* Access: new local lemma `acc_dpi` (dependent `AC.acc_pi`, bound
  `dpairs D A'`); `QTF_acc` by induction, unconditional.
* Reconciliation with the real interpretation at γ: `QTF_eq` (and through it
  `FTF_in`/`FTF_out`) carries the invariant "ρ and γ agree below the depth";
  `interp_closed` with `wfm .. d A` replaces `interp_closed` at depth 0.
  `QTF_IR` generalises over ρ (the `IR` hypothesis is environment-generic).
* Smallness: `QTF_small`, `TSF_small`, `FAF_small` under the new internal
  hypothesis `hPs : .. In A (pdomF ..) -> forall ρ, (forall i, ρ i ∈ 𝕍 nw) ->
  interp ρ A ∈ 𝕍 nw`; `QAF` small by `dpairs_in_univ`.
* `ModelContAuto.v`: `famc_hPs` discharged from `pdomsb` with `hfs0 w ρ`
  instead of `hfs0 w ∅` (check unchanged); `tests/Inductive/ModelFamTests.v`:
  `al_hPs` restated accordingly.
* No public statement changes; no new check in the gate.

## Outcome (run 319)

1. `D.direct_okb dptree_Σ = true` by `vm_compute` (`tests/Legacy/GateGapWitnesses.v`,
   fact flipped; old-gate fact kept), plus `dptree_Σ_axiom_free` and
   `dptree_Σ_model` through `D.direct_model` under `wf_ext` only (style of
   `pp2tree_Σ_model`).
2. `make -j8` rc 0, `make -f Makefile.rocq -q real-all` rc 0, `make -j8 tests`
   rc 0.  The only test fact that changed is `dptree_Σ_direct_gate`; the
   `pb1/pb2/pc/pd/wb` witnesses stay `direct = false`.
3. No public statement changes, no new hypothesis on a public theorem.
   Only internal hypotheses changed (`hPs`, `TSF_small`/`FAF_small` premises,
   `famc_hPs`, the test-local `al_hPs`), now quantified over small local
   environments ρ.  `famc_hPs` is discharged inside the gate from `pdomsb`
   via `hfs0 w ρ`.  The gate's check is unchanged except that `qviewF`
   now accepts domains with free variables below the telescope depth.
4. `design/r319/PA.out.txt`: 18 Print Assumptions blocks (r315's 16 plus
   `dptree_Σ_direct_gate`, `dptree_Σ_model`).  Axiom names: 61 in both r315
   and r319, the same set (only the primitive Int63/Float/String axioms).
5. Interleaved per-file compile times, `OCAMLRUNPARAM=o=120`, 3 runs each,
   base / after (s):
   `ModelContainerFam.v` 9.00/9.09, 8.95/9.05, 8.90/8.94, mean 8.95 / 9.03
   (+0.8 %); `ModelContAuto.v` 6.74/6.55, 6.70/6.62, 6.65/6.71, mean
   6.70 / 6.63 (-1.0 %).  The base runs used a shadow tree with the base
   `ModelContainerFam`/`ModelContOk`/`ModelSatLvl` recompiled.
   `make -W tests-long/TypingAcceptanceDefs.v long-test-envmodel`: base
   135.28 s, after 132.49 s and 135.03 s, rc 0 every time.
