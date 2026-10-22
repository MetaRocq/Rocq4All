# WP-V6a packet: δ write-back for the verified lazy value engine (S0–S5)

Branch `lv-V6a` (worktree `../Rocq4All-v6a`, from `lv-final-rebased2` @
da5059c16; plan ce843572d `lazy/gates/WP-V6a-plan.md`).  Executor: Opus,
2026-10-22.  User decisions on the plan's §0 (binding): D1 pure design, no
store/cell, the cross-sharer update (iv) a LIMIT; D2 by the S0 rule; D3
`lazy/il2` edits allowed under β, listed; D4 S0–S5 now, S6 after the
rebase onto `lv-V7`.

Commits: 302e99a73 (S0), 35f7ad4ab (S1–S3), the commit adding this packet (S4–S5).

## 1. What was done

- **S0** (prototype ablation, decides D2): three new prototype sides in
  `ValueEngine.v`/`ValueEngineView.v` (`vunfold_on_loop`,
  `vunfold_off_loop`, `vunfold_offz` = variant α with a frame zipper),
  wired into the bench (`BenchV4Block.v`, `gen_v4block.py`, `BenchAll.v`
  modes 3–5, `harness.ml` sides `evalue-onloop/offloop/offz`), one
  re-extraction, 15 rows × 7 sides (§2).  **Decision: β.**
- **S1** (G-mix, `lazy/il2` edited in place): `ILLazyInv.twf F dA Ft`
  (machine flags / atoms allowed blocked / thunk flags), `ILLazySound`
  generalised (§4), `ILLazyTerm*` ported; the readback and the old engine
  ported; the eager twins (`Value*.v`) at the old instantiation
  `(F, f_delta F, F)`; `ValueOrigin` Part 1b: `twf_flags` (the invariant
  along an equal `nodelta`, fewer allowed-blocked atoms, bigger thunk
  flags), `twfs_flags`, `gtab_ok_flags`, `twf_delta_irrel`.
- **S2** (table and loop): `VGInstance.vprog` gets `vp_Gon`, the δ-ON link
  table (`vlink lp_F (vp_fuel P) (vp_P P)`, built at `load`, its slots
  `Thunk`-memoised: each constant's δ-on weak head is computed once per
  program; `vp_Gon_eq`, erased, pins it; `mkvprog` is now a notation for
  `mkvprog'` with the table and `eq_refl`).  `ValueUnfold.unf` reads the
  blocking atom's value from a body table (`bget bt g` = the forced slot).
  `VGUnfold1.vunfold1` (variant β): `vunf` = `unf` at `lp_F` with `vp_Gon`
  as body table and as the run's table (frames re-run by the machine at δ
  on), looped by `vul` (on a decline: the instance's `whnf`, `vwhnfc`, and
  on if that exposes a δ redex; exit test `trbw` defined, as before).
- **S3** (instance port and clauses): the lazy instance's invariant is
  `twf (vF P) (f_delta (vF P)) lp_F` (machine flags and blocked atoms of
  the mode, thunks at the program's δ-on flags); every VG file ported
  (machine runs at `vF P` reduce at `lp_F`: `vF_ired`); `f_gon`;
  `vunf_sound` (the value moved to the δ-on machine flags by `twf_flags`,
  `unf_sound` there, moved back); `unfold1c_holds` (via `vunf_holds`,
  `vul_holds`), `unfold1c_rigid`, `unfold1c_progress`, `unfold1c_mono`
  (via `unf_mono_tle`, `unf_none_tle`, `vwhnfc_tle`, `vul_decline_trbw`,
  `vul_mono`).  `ValueLazy.v`'s three theorems and the `LazyValueM_check`
  ascription unchanged in text.
- **S4**: `lazy/gates/repro/v6a_pa.v` (Print Assumptions, §5),
  `lazy/gates/repro/v6a_run.v` (the verified lazy and eager drivers by
  `vm_compute` against the current driver on nine of `ValueDriverTests`'
  problems: β, δ chain, flex/flex, axiom, cofix under projection,
  singleton under case, open fixpoint, hypothesis; all agree, 6 s).
- **S5**: `ValueSpec.v` v6.14 (prose only: header note, `unfold1`'s
  parameter comment, VL1c's "Instance" sentence, Part C departures 7 and
  9), `VALUE_PLAN.md` §WP-V6 (a) done and the "No δ write-back" item,
  `FINAL.md` V6a paragraph, `lazy/bench/RESULTS-value.md` section "V6a S0",
  `lazy/bench/README.md`.

## 2. S0: the δ loop inside `unfold1`, four ways (prototype, decides D2)

Machine `zbook`, load average 5.8–7.3 (32 threads, logged per row in
`lazy/bench/results/v6a-s0.tsv`), OCaml's default GC, median of 7 (3 if > 5
s, 1 if > 30 s), timeout 60 s, ms.  `evalue` = today's `unfold1` (one δ-off
step); `evalue-on` = one δ-on full weak head; `evalue-onloop` = that,
iterated (the shape of the verified β `vunfold1`); `evalue-offloop` = the
δ-off step iterated, nest re-descended; `evalue-offz` = α, δ-off with the
frame zipper.

| row | old | evalue | evalue-eager | evalue-on | evalue-onloop | evalue-offloop | evalue-offz | offz/on | offloop/on | onloop/on | eager/best lazy | verdicts |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| mul100 | 288.095 | 24.262 | 24.878 | 24.298 | 25.412 | 24.675 | 24.837 | 1.02x | 1.02x | 1.05x | 1.03x | true / true / true / true / true / true / true |
| map200 | 12.859 | 29.884 | 29.667 | 29.580 | 29.196 | 29.447 | 29.748 | 1.01x | 1.00x | 0.99x | 1.02x | true / true / true / true / true / true / true |
| A1_fin_proofs | 159.220 | 26.245 | 25.066 | 24.508 | 25.007 | 26.268 | 25.563 | 1.04x | 1.07x | 1.02x | 1.02x | true / true / true / true / true / true / true |
| B3_search_free | timeout | timeout | 6.638 | 6.492 | 6.904 | timeout | 43169.281 | 6649.61x | >9242x | 1.06x | 1.02x | timeout / timeout / true / true / true / timeout / none |
| C2_vrev | 60.791 | 22.224 | 4.036 | 3.950 | 4.036 | 22.657 | 4.492 | 1.14x | 5.74x | 1.02x | 1.02x | true / true / true / true / true / true / true |
| D_pfilter | 663.671 | 4051.932 | 6.887 | 8.729 | 8.794 | 3259.807 | 9.249 | 1.06x | 373.45x | 1.01x | 0.79x | true / true / true / true / true / true / true |
| E2_tauto | 213.241 | 86.537 | 0.673 | 0.692 | 0.678 | 87.927 | 7.737 | 11.18x | 127.06x | 0.98x | 0.99x | true / true / true / true / true / true / true |
| fold_Nadd | timeout | timeout | 77.868 | timeout | timeout | timeout | 93.164 | — | — | — | 0.84x | timeout / timeout / true / timeout / timeout / timeout / true |
| church_exp | 3121.669 | 61.859 | 53.400 | 59.659 | 60.304 | 60.893 | 60.885 | 1.02x | 1.02x | 1.01x | 0.90x | true / true / true / true / true / true / true |
| dead_arg | 0.005 | 0.056 | 0.051 | 0.054 | 0.060 | 0.059 | 0.059 | 1.09x | 1.09x | 1.11x | 0.94x | true / true / true / true / true / true / true |
| shared_let | 1009.843 | 56.542 | 50.942 | 54.765 | 54.696 | 53.765 | 54.941 | 1.00x | 0.98x | 1.00x | 0.95x | true / true / true / true / true / true / true |
| open_add | 384.252 | 48.199 | 6.538 | 11.625 | 11.575 | 46.754 | 42.147 | 3.63x | 4.02x | 1.00x | — | true / true / none / true / true / true / true |
| mr_string_of_nat | 205.325 | 92.707 | 4.615 | 4.885 | 5.425 | 91.527 | 3.309 | 0.68x | 18.74x | 1.11x | 1.39x | true / true / true / true / true / true / true |
| fact8 | 4839.303 | 587.627 | 115.688 | 116.787 | 116.226 | 582.808 | 480.425 | 4.11x | 4.99x | 1.00x | 1.00x | true / true / true / true / true / true / true |
| share_beta | 90.597 | 12.754 | 3.176 | 3.594 | 3.828 | 12.669 | 11.281 | 3.14x | 3.53x | 1.07x | 0.88x | true / true / true / true / true / true / true |

**D2 rule** (β iff α is > 2x slower than `evalue-on` on any of D_pfilter,
E2_tauto, fact8, B3_search_free): α/`on` = 1.06x, 11.18x, 4.11x, 6650x →
β.  **Caveat (review S1):** `evalue-offz` has a known defect (B3_search_free:
43.2 s and verdict `None`, not chased).  The E2_tauto 11.18x and fact8
4.11x ratios come from the same code, so they are an UPPER BOUND on α's
cost, not a measurement of a correct α; D_pfilter's 1.06x shows a zipper
can recover the gap.  β stands on (i) the kernel's and il2's letter
(`whd_stack all`, `unfold_full`: δ on), (ii) the plan's default for D2
(β unless S0 clears α), and (iii) `offloop` ≈ `evalue` (the δ-off loop
without the zipper gains nothing).  The likely reason α is slow is the
flags, not the driver round trip (what a δ-off run builds stays
δ-blocked and is unfolded again at every later use), but given the defect
this is not established by these numbers.  No δ-step counter was run.

Also: `onloop`/`on` 0.98x–1.11x (the internal loop costs and gains
nothing measurable here); `offloop` ≈ `evalue` (the driver loop already
did exactly that); `evalue-eager` vs the best lazy side within noise
(0.79x–1.39x) on every row but **fold_Nadd** (eager 77.9 ms, `on`/`onloop`
timeout): the LIMIT (iv)/"δ at use" row (§6).

**The four losing rows, before/after on the prototype sides** (the
verified engine's before/after is S6, after V7's extraction):

| row | `evalue` (before: one δ-off step) | `evalue-onloop` (after: β's shape) | `evalue-eager` |
|---|---|---|---|
| D_pfilter | 4051.932 | 8.794 | 6.887 |
| E2_tauto | 86.537 | 0.678 | 0.673 |
| fact8 | 587.627 | 116.226 | 115.688 |
| B3_search_free | timeout (60 s) | 6.904 | 6.638 |

(mr_string_of_nat 92.7 → 5.4, open_add 48.2 → 11.6, share_beta 12.8 → 3.8,
C2_vrev 22.2 → 4.0; fold_Nadd timeout → timeout.)

## 3. Statements (verbatim, unchanged)

`lazy/theories/ValueDriverLazy.v` and `ValueDriverEager.v` are not edited
(`git diff ce843572d.. -- lazy/theories/ValueDriver*.v` empty), nor
`EngineSpec.v`; `ValueSpec.v` changed in comments only.

```coq
Theorem template_direct_verdict_lazy oracle fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : VDL.D.value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.

Theorem template_direct_verdict_eager oracle fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : VDE.D.value_compare declarations universes oracle fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
```

and the term-level
`TemplateConversionVerdicts.TemplateConversionCompleteness.template_direct_verdict`
(safechecker, read from `../Rocq4All-final-rb2`, not rebuilt).  Section
context as in FINAL.md §2.

## 4. Files changed (`git diff --stat ce843572d..HEAD`)

`lazy/il2` (the D3 list, each a generalisation in place):

| file | change |
|---|---|
| `ILLazyInv.v` (+24/−) | `Section Inv` over `(F : flags) (dA : nat -> bool) (Ft : flags)`: `twa_id : dA g = false -> …`; `tw_thunk`: `Some g => f_delta Ft g = true`, content an `ired … Ft` reduct; `gtab_ok F dA Ft`; `twf_tfix_env_from` likewise. |
| `ILLazySound.v` (+113/−) | `Basic`/`Sound`/`Theorems` over `F dA Ft`; hypotheses `HFt_d : ∀ g, f_delta F g = true -> f_delta Ft g = true`, `HFt_r : ∀ t u, ired … F t u -> ired … Ft t u`; the specs' relation `R := ired … Ft`; the five reduction-step lemmas lifted by `HFt_r`; `tlink_slot_ok`/`tlink_ok` take `HdA : ∀ g, f_delta F g = false -> dA g = false`.  Arities: `eval_sound/apply_sound/whnf_sound F dA Ft mr glob HFt_r`, `force_val_sound F dA Ft mr glob`, `tlink_ok F dA Ft mr glob HFt_d HFt_r HdA`. |
| `ILLazyTerm.v`, `ILLazyTermBase.v` (+68/+4) | arity port: halting at `twf F dA F` (thunks at the machine flags: the argument runs on `Acc` of `cred F`), any `dA`. |
| `ILLazyTermInst.v` (+13) | `HdA` hypothesis; `eval_halts_c`/`halts_env_c F dA mr gcode glob ng gcode_ok gbelow HdA …`. |

`ILLazyMono.v`, `ILLazyMachine.v`, `Thunk.v`: untouched.

`lazy/theories` (S1–S3): `ValueUnfold.v` (+245: body table, `unf_sound` at
the mixed invariant, `gtab_bt_ok`, `unf_mono_tle`, `unf_none_tle`,
`link_off_ok` generalised), `VGUnfold1.v` (+331: §1), `VGInstance.v`
(`vp_Gon`, `vF_ired`, `vF_nd`, `vF_dA`, `f_gon`, `f_vlink`, CoreG at `Ft =
F`), `ValueOrigin.v` (+140: Part 1b; the origin theorems at the old
instantiation), `LazyReadbackFacts.v` (`trbw_sound` over `F dA Ft`;
`trbw_hnf` at normal-form flags `F'` with `HdA' : dA g = false -> f_delta
F' g = false`, `Hiota'`, `Hproj'`), `LazyReadbackWhnf.v`,
`LazyEngineProofs.v`, the VG files (arity port), the eager twins
`Value*.v` (arity port, old instantiation), `ValueFrozen.v`/`VGFrozen.v`
(`tdec_fne` over `dA Ft`).  S0: `ValueEngine.v`, `ValueEngineView.v`.
Driver files, `ValueLazy.v`, `ValueEager.v`: unchanged in text.

## 5. Review surface

`Print Assumptions` (`lazy/gates/repro/v6a_pa.v`, 78 s) of
`ValueDriverLazy.template_direct_verdict_lazy`,
`ValueDriverEager.template_direct_verdict_eager` and
`TemplateConversionVerdicts.TemplateConversionCompleteness.template_direct_verdict`:
**36 axioms each, the three sorted name lists identical**, and identical
to FINAL.md §3/§4's: `PCUICCumulativitySpec.guard_checking`,
`PCUICGuardCondition.guard_checking_correct`,
`ProofIrrelevance.proof_irrelevance`, `PrimInt63.*` (9), `Uint63Axioms.*`
(5), `PrimFloat.*` (10), `FloatAxioms.SF2Prim_Prim2SF`, `PrimString.*` (6),
`PrimStringAxioms.*` (2).  No `L.*`, no new axiom.

Checklist: `grep -n "Admitted\|admit\." lazy/theories/*.v lazy/il2/*.v`:
empty.  `grep -n "^Axiom\|^Parameter"` outside `EngineSpec.v`/`ValueSpec.v`:
`LazyEngineImpl.v:134 Axiom env_raw_of` (pre-existing on da5059c16, not in
the three theorems' assumptions) and the `Module Type VALUE_OPS` fields of
`ValueEngineView.v` (pre-existing prototype module type); nothing new.
`ValueDriverTests.v` (prototype driver) passes unchanged.

## 6. LIMITs

- **(iv) the update seen by other sharers of a thunk** (kernel `Zupdate`
  into shared `FCLOS` cells, il2 `unfold_in`/`t_dnorm`): not built (D1).
  Ceiling measured at S0: `evalue-eager` (every thunk memoises its δ-on
  weak head) vs the best lazy side is within noise everywhere but
  **fold_Nadd** (eager 77.9 ms, the β-shaped side timeout at 60 s); that
  row is attributed to the "δ at use" effect (a δ-off argument applied
  inside the δ-on run stays blocked: deviation 2 of the plan), not to
  sharing.  This is an inference, consistent with `offz` deciding the row
  in 93 ms, not a measurement: it is the hypothesis S7 tests (review N5).
- **S6 not done**: the verified engine's before/after waits for V7's
  extraction (D4).
- The prototype `evalue-offz` answers `None` on B3_search_free (43 s);
  prototype only, α rejected.

## 7. Fuel discipline (coordinator's constraint of 2026-10-22)

No fixed fuel constant anywhere.  `vul k n P v` takes its loop counter
from the driver's fuel (`vunfold1 n P v` calls `vul n n P w`) and only
peels it (`match k with 0 => None | S k => …`); no arithmetic on fuel, no
literal bound.  `vp_Gon` is built with the load's own fuel argument
(`vp_fuel P`, the driver's `fuel` passed to `load`).  The cofixpoint loop
`vwhnfc`'s `vloop (S n)` is unchanged code (WP-V2).  The prototype sides
(S0) likewise peel the driver's fuel.

## 8. Deviations (beyond the plan's §5 list), with reasons

1. **The lazy invariant is `twf (vF P) (f_delta (vF P)) lp_F`**, not the
   plan's `twf lp_F (fun _ => false) lp_F`.  For the lazy mode the two are
   equivalent (`twf_delta_irrel`: `vF P = nodelta lp_F`, `f_delta (nodelta
   lp_F) = fun _ => false`); this form keeps the VG files generic in
   `vp_delta` (the eager mode stays the old invariant) and lets every
   machine run keep its `vF P` flags.  The δ-on run is done at `(lp_F,
   f_delta (vF P), lp_F)` (`HdA` by `vF_dA`) and its values moved back by
   `twf_flags`.
2. **`renvb` unchanged** (the plan said the lazy `vholds` would read its
   chain at `renvb true`).  Not needed: a held value's witness chain is the
   readback reduction (δ-free: `trbw_sound` is at the machine flags, it
   never looks into a thunk), and the δ-on run's reduction (body, frames,
   forced δ-on thunks) goes into the clause's conversion, as `unfold1`'s δ
   step already did (`holds_of_ired_F`).  R1-nb (WP-V2 §15) is kept intact.
3. **One transfer lemma `twf_flags`** (equal `nodelta`, `dA` and `Ft`
   monotone) instead of separate `twf_mono_Ft`/`twf_mono_dA`;
   `twf_delta_irrel` is its corollary.  No `with_delta`: `trbw_hnf` takes
   its normal-form flags `F'` as a parameter (`HdA'`, `Hiota'`, `Hproj'`),
   instantiated at `F' = F` (evaluator) or `F' = vF P` (VG).
4. **`ILLazyTerm*` at `Ft = F`** (plan: "arity port, old instantiation"):
   the halting argument needs the machine's reductions at the flags of its
   `Acc`; `dA` is generic.
5. **`bt_ok`: the forced slot decodes to a reduct of the ATOM** `Iatom g`
   (plan: `unf`'s δ case as today's expression up to `force_delay`).  The
   table β uses is the δ-on link table, whose slot decodes to its atom
   (`gtab_ok`), and whose forced content already contains the δ step
   (`gtab_bt_ok`); `unf_sound`'s δ case loses its explicit `ih_delta` step.
   The δ-off body table of variant α is not built (α not chosen).
6. **`vp_Gon` uses the load fuel** (`vp_fuel P`), not the call's `n`: the
   table is built once per program (that is the memoisation); soundness
   holds at any fuel, mono compares the same table at both fuels.
7. **Loop shape**: `vwhnfc` (cofixpoint steps) runs only when `vunf`
   declines, and once more `vunf` decides whether to continue; the exit
   value is a `vwhnfc` answer whose readback is tested (one readback per
   call, as before; the plan's sketch had an `is_same_head` test, not
   needed).  `Some None` iff the FIRST `vunf` declines (today's).
8a. **`vul` re-descends the accumulator nest once per round** (review N1):
   each round's `vunf` walks from the top of the nest to the blocking
   atom (il2proto's `unfold` :970–989), not the kernel's stack
   discipline.  Measured cost on the prototype: `onloop`/`on`
   0.98x–1.11x (the δ-on run does the work in one descent).
8. **Bench**: `lazy/bench/Makefile` builds `_RocqProject` from a
   git-ignored `metarocq-config` (absolute `-R` lines) dropping the
   relative MetaRocq lines; `make coq OCAMLPATH=…` on the command line (the
   Makefile's own prepend of `../../template-rocq` shadows the plugin with
   an unbuilt META in a fresh worktree).  `lazy/_RocqProject` was generated
   the same way locally (not committed).

## 9. Build

**Warning (review S2):** select the switch for the whole shell and
regenerate the makefile before building:
`eval $(opam env --switch=plazy-dev --set-switch)`, then in `lazy/`
`make mrproper` and regenerate `_RocqProject` + `Makefile.rocq` as below.
A stale `Makefile.rocq` run with another switch's `rocq` on `PATH`
overwrote all 118 `.v` files with `.cmx` headers on the reviewer's machine.

Switch `plazy-dev`; MetaRocq `.vo` read-only from
`../Rocq4All-final-rb2` (git-ignored `lazy/metarocq-config` with absolute
paths); `lazy/_RocqProject` = `metarocq-config` + `_RocqProject.in` without
its relative MetaRocq lines; `rocq makefile -f _RocqProject -o
Makefile.rocq`; `make -f Makefile.rocq -j8`.  Clean full build of `lazy/`
(il2 + theories, incl. `ValueDriverLazy.v`/`ValueDriverEager.v`): **3:00
wall, 2.77 GB max RSS, exit 0** (load average ~6; the same build on the
base da5059c16 before any change: 2:58).
Bench: `make -C lazy/bench coq OCAMLPATH=…/Rocq4All-final-rb2/template-rocq:$OCAMLPATH`
(3 min), `./build_harness.sh` (1.5 min), `./run.sh results/v6a-s0.tsv 7 60
"…"` with `ROWS=…` (S0: ~25 min).

## 10. Open, for S6 and the reviewer

- S6 (after the rebase onto `lv-V7`): the extracted `LazyValueM` before
  and after, both GC settings.  An observation for it: every engine
  operation of the verified instance rebuilds the δ-off link table
  (`vlink (vF P) n (vp_P P)`, O(ng log ng)) per call (pre-existing, WP-V2);
  `vp_Gon` shows how such a table can live in the program if S6's numbers
  ask for it.
- The loop's mono proof needs a defined readback at every declined
  intermediate value (`vul_decline_trbw`); it holds because the exit test
  fails otherwise, so no new hypothesis.
- Review N4: `open_add`'s `eager/best lazy` entry is "—" (the eager side
  answers `none`; the RESULTS table keeps the raw 0.56x of the generated
  column, marked).  N6: `vp_Gon_eq` is a Prop field, erased by
  extraction; the table is one `tlink` per `vload` (O(ng log ng), nothing
  forced); the per-call δ-off table rebuild is to be measured at S6
  before being changed.  N2/N3 (proof style: the inlined `Forall` fix in
  `twf_flags`, shape-based renames after `inversion` in `unf_mono_tle`/
  `unf_none_tle`) left as is.
