# Run 282: stratified type-level field check `dargF`

Base cdf906584 (run 281 docs). Commits (author tabareau, no trailer):

- 6e92ed2e0 T0: `lstrip` restructured through a single-match `lopen`
  (`islamd`, `islamd_eq`, `lopen_sem`; `lstrip_sem` statement unchanged).
  The run-281 cost was the `all: destruct (lamify _)` case split in
  `lstrip_sem` (0.35 s) plus the Fixpoint `lstrip` (0.14 s), as measured with
  `rocq c -time`. Splitting NestedAuto into a separate Pre file was tried and
  reverted: most of the file's time is Require/Include loading (about 4.7 s of
  7.2 s), which a split does not remove.
- 8e578e5ab T1: `dargF` / `dargF_sound`, `dpig_sound_s` / `blkapp_small_s`
  (ModelDpi), `tyf`/`htyf` threaded through Block / VBlock / TB, the two-strata
  `tyf0` and the public `vblock_okb` (ModelTupleField). Statements are listed in
  `design/r282/stmts-T1.txt`.
- docs (this note, design/r282, handoff block).

## T1 design

`dargb D a` falls back to `dargF D a`. `dargF` requires `a` and `D` to be
closed (`wfm _ 0`). It then runs `dpig lamify` with the block predicate
`blkF := blkb ∨ tyf`, where `tyf` is a section parameter: a type-level field
check supplied by the layer below. Soundness (`dargF_sound`) moves to
γ = (fun _ => ∅) with `interp_closed` and applies `dpig_sound_s`, a copy of
`dpig_sound` whose `hblk` is needed only at small γ. Every variable bound by
the dpig traversal comes from a small free domain, so it is small
(`ZFuniv_trans`, `scons_small`).

Because the type-level arguments are closed, the approved small-γ hypothesis
on `darg_transp` / `delta_in` / `field_acc` was **not needed**, and those
statements are unchanged. This is deliberate: `field_acc` feeds `block_hacc` →
`qnested_ctor_mono`'s `hacc` (ModelNestedGen.v:311), which is quantified over
all γ (QTS_acc, QB at `pushl params junk`, interp_monoQ). A small-γ `field_acc`
would therefore force a NestedGen refactor.

Stratification: `tyf0 := tfield_okb … (fun _ => false)` and
`vblock_okb := vblock_okbT … tyf0`. That is two strata with no fuel. The
signature of the public `vblock_okb` / `nblock_parts` is unchanged (new NB
lemma `tyf0_small`), so ModelNestedShape is untouched.

## Measurements [m]

- VCheck (virtual member convSpec0, 492.6 s): **16 → 12 / 661 rejected**.
  case_side_conditions(args-occ) 4 → 0 (now accepted by `tupb`, its params
  via `pqb`/`dargb`→`dargF`). Remaining: All(inner/doms) 8 and
  unreg:case_branch_typing 4, verbatim in `design/r282/VCheck-T1.out.txt`.
- Counts (`design/r282/Counts-T1.out.txt`): typing 228/229, term 63/63,
  28 registrations, all unchanged.
- env_chk φ tyenv = (true,false,28) in 112.4 s (base 110.7 s).

## Residual wall [m + i]

- All(inner/doms) 8: the family is
  `λ(Up(def…)).Up(on_def_type @ P2' @ #9 @ #0)` with
  `P2' = λ(context).UpA(lift_typing0 @ λλ.Up(convSpec0[#13,#2,#1,#0]))`.
  `#13` is the OUTER Σ parameter of the enclosing constructor, so `P2'` is not
  closed and `dargF` refuses it.
- unreg:case_branch_typing 4 (diagnostic `design/r282/VDcbt.*`): `tinfo` holds,
  12/12 params pass `pqb`, `wf_brs` passes, but the `All2i` component
  (`brs_ty`) fails `tcokb`. Its body contains
  `(λΣ.λΓ.Up(All_local_env[…]) @ #26 @ …)` and
  `(λΣΓtT.convSpec0… @ #26 @ …)`, i.e. again a family applied to the outer Σ
  (#26) [i: exact failing step not isolated].
- Semantically both are fine for every γ: the outer variable only flows into
  `X'`-fibres, which are small by `AC.TSp`. The checker lacks
  "γ-irrelevant smallness".

## Next (needs a decision)

Two routes [i]:
1. **Relativised dargF**: allow free variables in `a`/`D` that occur only as
   arguments of container calls `convSpec0[…]` (fibre positions). Prove
   smallness of such terms at arbitrary γ from TSp X (the fibre of X at any
   index is small), i.e. a `blkb`-style rule "kn-application with arbitrary
   args is small", which `selfb` already has for the block itself. The next
   lemma to state:
   `dargF_sound_rel w hw X γ D a : AC.TSp (lvl w s0) X -> dargFr D a -> Qop X γ a ∈ Qop X γ D`,
   where `dargFr` checks `wfm (fun _ => true) 0` after replacing
   fibre-argument subterms by a placeholder (`fibstrip`), with
   `interp_fibstrip` for the semantic side.
2. **Small-γ field_acc** (the approved decision 1): requires restating
   `qnested_ctor_mono`'s `hacc` with a small-γ premise in ModelNestedGen and
   checking that QTS_acc / interp_monoQ only use small γ (params are small via
   qGp; the bound field values via hfs). This is larger but uniform.

T2–T5 of the run-282 brief (residual fields, semantic identity and
registration, the env_model capstone) did NOT land. Typing remains 228/229.

## Verification [m] (design/r282/verify-final.txt, perf-times.txt)

- make -j8, `make -q real-all` and make tests are all 0; the coverage check is clean.
- PA10 and PANI are identical. Root Consistency Check+PA is identical (1878 lines).
- Layer checks: coredep 18/0, mutualdep 53/0, pipelinedep 0.
- Compile times, 3 interleaved rounds at o=120, base cdf906584:
  - ModelNestedAuto: 8.11 s → 7.59 s (−6.5%). Against the run-280 reference of 7.21 s this is +5.3%.
  - Every other file in the ModelDpi…ModelNestJoin chain is within ±1%.
  - Chain total: 69.49 s → 68.95 s (−0.8%).
- Long tests: skipped by user request.
