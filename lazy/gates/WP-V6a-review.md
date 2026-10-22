# WP-V6a review (S0–S5): δ write-back for the verified lazy value engine

Reviewer: Fable, 2026-10-22.  Reviewed: `lv-V6a` @ 54940f94d (ce843572d plan,
302e99a73 S0, 35f7ad4ab S1–S3, 54940f94d S4–S5, packet
`lazy/gates/WP-V6a.md`), base `lv-final-rebased2` @ da5059c16.  Independent
of the packet: everything in §1 was rebuilt or re-derived here; §2 says what
was taken on trust.

## 0. Verdict

**Accept with changes.**  No blocking finding.  The proofs are complete and
sound as far as I can check them (clean rebuild, assumption lists, the
G-mix generalisation read line by line, the loop's four clauses read in
full); the verdict theorems are byte-identical to the base; the 36
assumptions are the same three identical lists as FINAL.md.  The changes
are documentation-level (§3, should-fix): the S0 decision is presented more
firmly than its data supports, and the build recipe needs one sentence.

## 1. Verified myself

| check | result |
|---|---|
| Clean rebuild of `lazy/` (il2 + theories, 118 files, `ValueDriverLazy.v`/`ValueDriverEager.v`/`ValueDriverTests.v` included) under `plazy-dev` (Rocq 9.4+alpha), `make -f Makefile.rocq -j8` after `make clean` | **3:07 wall, 2.78 GB max RSS, exit 0**, no error, 118 `.vo` (packet: 3:00 / 2.77 GB; base 2:58 — no regression beyond load noise) |
| `gates/repro/v6a_pa.v` (`rocq c` with `_RocqProject`'s `-R` lines) | 77.5 s; **36 / 36 / 36**, the three sorted lists **identical**, equal to FINAL.md §3/§4's categories (2 guard + 1 proof_irrelevance + 9 PrimInt63 + 5 Uint63Axioms + 10 PrimFloat + 1 FloatAxioms + 6 PrimString + 2 PrimStringAxioms = 36); no `L.*`, no `env_raw_of`, nothing from `lazy/` |
| `gates/repro/v6a_run.v` (the two verified drivers and the current one by `vm_compute`, nine problems) | exit 0, 6.7 s, all nine `Example`s close |
| Verdict statements verbatim | `git diff da5059c16..54940f94d -- lazy/theories/ValueDriverLazy.v ValueDriverEager.v ValueDriverSound.v ValueDriverComplete*.v EngineSpec.v ValueLazy.v ValueEager.v` **empty** |
| `ValueSpec.v` | diff is comments only (header v6.14 note, `unfold1`'s comment, VL1c's "Instance" sentence, departures 7 and 9); no `Axiom`/`Parameter`/`Definition` line touched |
| `Admitted`/`admit.` in `lazy/theories/*.v lazy/il2/*.v` | empty |
| `Axiom`/`Parameter`/`Hypothesis`/`Conjecture` at line start outside `EngineSpec.v`/`ValueSpec.v` | empty with `^ *Axiom` etc. (the packet's `LazyEngineImpl.v:134 Axiom env_raw_of` is indented inside a section: present on da5059c16 — `git show da5059c16:lazy/theories/LazyEngineImpl.v` line 134 — and **not** in any of the three assumption lists) |
| `lazy/il2` diff | exactly the D3 list: `ILLazyInv.v` (+24/−), `ILLazySound.v` (+113/−), `ILLazyTerm.v`, `ILLazyTermBase.v`, `ILLazyTermInst.v`; `ILLazyMono.v`, `ILLazyMachine.v`, `Thunk.v` untouched.  Read in full: `ILLazyInv.v`, `ILLazySound.v`, `ILLazyTermBase.v`, `ILLazyTermInst.v`; `ILLazyTerm.v` by its `+`/`−` lines (arity only: `twf F dA F`, `twf_neq_bot F dA F`, `bind_ctx_dec F dA`, `iota_step F dA`, `ctor_dec F dA`) |
| S0 data | `results/v6a-s0.tsv` sha256 `01dbadc5…` matches `SHA256SUMS`; the D2 ratios recomputed from the TSV medians: D_pfilter 9.249/8.729 = 1.06x, E2_tauto 7.737/0.692 = 11.18x, fact8 480.425/116.787 = 4.11x, B3 43169/6.492 = 6650x; rep counts follow the 7/3/1 rule (B3 offz 43 s: 1 rep); load average logged per row, 5.84–7.29; medians, not best-of |
| Fuel discipline | `VGUnfold1.v:71–95`: `vul` peels `k` (`0 => None | S k => …`), `vunfold1 n P v` calls `vul n n P w`; no literal, no arithmetic on fuel; `vp_Gon` = `vlink lp_F (vp_fuel P)` at load (`VGInstance.v:56–67`); `vwhnfc`'s `vloop (S n)` is WP-V2's unchanged code |
| Worktree | clean against 54940f94d after the review (`git status` empty; note §4) |

## 2. Taken from the packet (not re-run)

The bench run itself (25 min; I did not re-run `run.sh`), the re-extraction
(`extracted/` regenerated on this branch; `extracted/ValueEngine.ml` does
contain `vunfold_on_loop`/`vunfold_offz`/`vzloop`, so the sides measured
are this branch's), and the claim that the prototype `evalue-offz`'s B3
`None` is "a defect of the zipper" (no diagnosis given, none made here).

## 3. Findings

### Blocking

None.

### Should-fix

**S1. The D2 decision rests on a prototype known to be defective; say so
where the decision is recorded.**  `lazy/gates/WP-V6a.md:86–92`,
`lazy/bench/RESULTS-value.md` section "V6a S0" (the "Decision" paragraph).
The α side (`evalue-offz`, `ValueEngine.v` `vzloop`/`vzpop`) answers `None`
after 43 s on B3_search_free, i.e. the prototype does something wrong on
at least one row.  The two ratios that trigger the 2x rule independently of
B3 (E2_tauto 11.18x, fact8 4.11x) are measured with the same code; a
defect that does redundant work (the only kind compatible with the `true`
verdicts on those rows) inflates α's cost, so these two numbers are an
upper bound on α, not a measurement of it.  The packet's explanation ("the
δ-off loop is slow for the flags, not for the round trip") is an inference
— D_pfilter contradicts its generality (offz 1.06x: there the zipper
recovers everything), and no row isolates "flags" from "zipper defect".
The decision is still right: β is the kernel's letter
(`conversion.ml:584–591`) and il2's `unfold_full`, the standing rule
prefers it, D2's default was β, and `offloop ≈ evalue` shows α without a
stack is today's driver loop.  Fix: one sentence in both places stating
that α's E2/fact8 numbers come from a prototype with a known defect and
are an upper bound, and that β is chosen on the rule *and* on the
kernel-faithfulness rule.  Optional, cheap, and it would settle it: a δ-step
counter on E2 for offz vs on (same count ⇒ flags; more ⇒ defect).

**S2. Build recipe: name the switch and the Makefile regeneration.**
`lazy/gates/WP-V6a.md:250–258` (§9).  Reproducing the build with the
committed-state untracked `Makefile.rocq` (generated by 9.4+alpha) under a
shell whose `PATH` had another switch's `rocq` (9.2) did not merely fail:
`make -f Makefile.rocq clean; make -f Makefile.rocq -j8` reported
"target 'theories/X.v' doesn't match the target pattern" for every file
and left all 118 project `.v` files overwritten by 198-byte OCaml `.cmx`
headers (recovered with `git restore`; nothing was committed; the shared
`../Rocq4All-final-rb2` was untouched).  The recipe should say: `eval
$(opam env --switch=plazy-dev --set-switch)` first, then `make -C lazy
mrproper && make -C lazy Makefile.rocq` before any `make -f Makefile.rocq`,
and `git status` after.  Under `plazy-dev` with a regenerated
`Makefile.rocq` the recipe works as written (§1).

### Nits

**N1. `vul` re-descends the accumulator nest once per round.**
`VGUnfold1.v:71–87`: each round's `vunf` is `ValueUnfold.unf`, which walks
from the top of the nest to the blocking atom (il2proto's `unfold`
:970–989, re-descent per step), not the kernel's stack discipline.  S0
shows it costs nothing measurable (`onloop`/`on` 0.98x–1.11x) because the
δ-on run does the work in one descent; but it is a deviation from the
kernel that packet §8 does not list.  Add it as item 9 with that number.

**N2. `twf_flags` repeats the `Forall` fix nine times.**
`ValueOrigin.v:152–205`: the `(fix go l (Hl : Forall …) … )` term is
inlined at every `Forall` premise.  Same style as the pre-existing
`LazyEngineProofs.trbw_total`, so consistent; but one nested helper
(`let fix go …` before the `match`, or the mutual induction scheme) would
cut the file by 40 lines.  Cosmetic.

**N3. `match goal with … rename` after `inversion`.**
`ValueUnfold.v:532–564` (`unf_mono_tle`) and the same pattern in
`unf_none_tle`: hypotheses picked by shape after an unnamed `inversion`.
Works; brittle to any reordering of `tle`'s constructor arguments.
`inversion Hv as [...]` with names, as elsewhere in the file.

**N4. `eager/best lazy` column on `open_add`.**  Packet §2 table and
`RESULTS-value.md`: 0.56x for a side whose verdict is `none` (pre-existing
in the main table) is not a ratio of two decisions; print "—" as the
`offz/on` column does for fold_Nadd.

**N5. The "δ at use" attribution of fold_Nadd is an inference.**  Packet
§6: the ceiling claim is correct from the data (eager within noise of the
best lazy side on every row but fold_Nadd), and "δ at use, not sharing" is
consistent with `offz` deciding the row in 93 ms (a δ-off loop re-steps the
applied `N.add` accumulators where the δ-on run leaves them), but it is not
measured.  Mark it as the hypothesis S7 tests.

**N6. Packet §4 says "`mkvprog` is now a notation for `mkvprog'`".**  Note
for S6/V7: the Prop field `vp_Gon_eq` is erased and the table is built
once per `vload` call (a shared trie of `Thunk.delay` slots, `tlink`
`ILLazyMachine.v:558–564`: `fold_left` over `seq 0 ng` with `gset`,
O(ng log ng), nothing forced).  Good; this is the shape that fixes the
packet's own S6 observation about the δ-off table being rebuilt per
engine call (`vlink (vF P) n (vp_P P)` in `vwhnf`/`vapply`/…), which is
pre-existing and should be measured at S6 before being changed.

## 4. The G-mix generalisation (`twf F dA Ft`), checked

- `ILLazyInv.v:42` `Section Inv (F dA Ft)`: only three clauses changed —
  `tw_thunk`'s `Some g => f_delta Ft g = true` (:83), its content reduct
  `ired … Ft` (:88), `twa_id : dA g = false` (:105); every other clause
  reads β/ζ/ι/fix/proj of `F`, never `f_delta F`.  Old = `twf F (f_delta
  F) F` syntactically.
- `ILLazySound.v:534–541` and `:1639–1646`: the two hypotheses `HFt_d`,
  `HFt_r`; the specs' relation is `ired Ft`; each of the five machine-step
  lemmas (`beta1`, `zeta1`, `fix_step_dec`, `iota_red`, `proj_red`) is
  lifted by `HFt_r` once, at its `ired_step`.  `HdA` (:1710) is introduced
  only for `tlink_slot_ok`/`tlink_ok` (the table's blocked atoms), which is
  the only place the machine builds a `TAid` accumulator (`eval`'s `Iatom`
  case with an absent slot is `Tbot`, `ILLazyMachine.v:290`; `apply` on an
  accumulator only extends it, :464).  So the soundness proofs never used
  `twa_id`'s δ-condition — as the plan's §3.3 predicted — and nothing is
  weakened: the old statements are the instance `(F, f_delta F, F)` with
  identity hypotheses, which is how the eager twins (`Value*.v`), the old
  engine (`LazyEngineProofs.v:218`), `ValueLoadTotal.v:103` and
  `LazyReadbackWhnf.v:288` instantiate it.
- `LazyReadbackFacts.v:743–752` `trbw_hnf` at normal-form flags `F'` with
  `HdA'`/`Hiota'`/`Hproj'`: the only place `twa_id`'s condition is consumed
  (`ihn_atom`).  The lazy instance takes `F' = vF P`, `dA = f_delta (vF
  P)`, so `HdA'` is the identity and the conclusion `ihnf (nodelta lp_F)`
  is what `ihnf_nodelta_split` splits, as before (`unfold1c_rigid`,
  `VGUnfold1.v:256–263`).
- `ValueOrigin.v:116–220` Part 1b: `twf_flags` needs `nodelta F1 = nodelta
  F2`, `dA` monotone, `Ft` monotone (`HFt_d`, `HFt_r`); used with `vF_nd`
  and identities to move a value between the mode flags `vF P` and the δ-on
  flags `lp_F` (`vunf_sound`, `VGUnfold1.v:134–142`).  `twf_delta_irrel`
  is its corollary.  All hypotheses discharged at the instance; nothing
  pushed into the driver or the spec.
- `ValueUnfold.v:259` `bt_ok`: the forced slot decodes to a reduct of
  `Iatom g` at `Ft`; `gtab_bt_ok` (:360) derives it from `gtab_ok` by
  `force_val_sound`.  `unf_sound`'s δ case drops its explicit `ih_delta`
  step because the slot's content already contains it (`tlink_slot_ok`).
  Correct: the kernel's `ref_value_cache` cell after its first `Zupdate`
  holds exactly the body's weak head; memoising `whnf lp_F (gcode g) []`
  (the unapplied body, with the prefix table) and applying the arguments
  afterwards is that state.

## 5. The eight deviations of packet §8

1. Invariant `twf (vF P) (f_delta (vF P)) lp_F` instead of the plan's
   `twf lp_F (fun _ => false) lp_F`: equivalent for the lazy mode
   (`vF_nd`, `twf_delta_irrel`), and the eager mode stays literally the
   old invariant.  Justified; better than the plan (one VG port serves
   both modes).
2. `renvb` unchanged: correct — the readback never forces, so a held
   value's chain is at the mode flags (`trbw_sound` at `F = vF P`), and
   the δ-on reduction enters the conversion through `holds_of_ired_F`
   (`VGUnfold1.v:156–177`, `canon_ired_a` at `lp_F`).  Justified.
3. One transfer lemma, `trbw_hnf` parameterised by `F'` rather than a
   `with_delta`: fine; the three side conditions are `(fun g h => h)
   eq_refl (fun p => eq_refl)` at every instance.
4. `ILLazyTerm*` at `Ft = F`, `dA` generic, `HdA` at `ILLazyTermInst`:
   justified (the halting argument's `Acc` is at the machine flags).
5. `bt_ok` decodes to a reduct of the atom: see §4 last item.  No
   semantic change relative to the kernel.
6. `vp_Gon` at the load fuel: the kernel's cache has no fuel; the
   driver's `n` is the load fuel anyway (`value_compare fuel` loads at
   `fuel` and runs at `fuel`); mono compares the same table; a `Tbot` slot
   answers `None` (fuel) and `load_total` + the mono clauses cover it, as
   for `whnf`.  The prototype's `Gon := tlink Fd mr gcode ng n`
   (`ValueEngine.v:386`) is also at the load fuel, so S0 measured the same
   choice.  Justified.
7. Loop shape (`vwhnfc` only on a decline, then one more `vunf`, exit
   readback once): the IL machine has no cofix, so cofix steps cannot be
   inside `unf`'s run; the kernel's `whd_stack all` would do both in one
   pass.  `Some None` iff the first `vunf` declines (`vunfold1_none`).
   Justified; the cost is one `vwhnfc` + one readback per call, the same
   as today's `vunfold1`, so S6's before/after is not biased by it.
8. Bench `Makefile`: fine, git-ignored config (`.gitignore:1` covers
   `lazy/bench/metarocq-config`).

## 6. Is the verified `vunfold1` what `evalue-onloop` measured?

Yes, to the degree that matters for S6.  `evalue-onloop` =
`unfold1_with (vloop_with vunfold_on)` (`ValueEngineView.v:142–149`,
`ValueEngine.v:451–477, 499–520`): force; `vunfold_on` (thunk → its forced
value, bodied atom → its `vp_Gon` slot applied to the arguments, the three
frame re-runs at `vp_Fon`/`vp_Gon`); iterated until a decline; on the
first decline `cofix_step`.  The verified `vul` (`VGUnfold1.v:71–95`):
`vunf` = `ValueUnfold.unf lp_F lp_F mr (vp_Gon P) n (vp_Gon P)` (the same
atom case through `bget`, the same three re-runs, `ValueUnfold.v:76–95`);
iterated; on a decline `vwhnfc` then one more `vunf`; exit readback.  Same
tables (both at the load fuel), same flags, same loop; the differences —
the per-call `vwhnfc` and exit readback, and `unf` stepping a top-level
thunk as a round of its own — are shared with today's `vunfold1`, so the
prototype's before/after (D_pfilter 4052 → 8.8, E2 86.5 → 0.68, fact8 588
→ 116, B3 timeout → 6.9 ms) is a fair proxy until S6 measures the
extracted `LazyValueM`.

## 7. Proof quality

Read in full: `VGUnfold1.v` (390 lines), `ValueUnfold.v`'s diff,
`ValueOrigin.v` Part 1b, `VGInstance.v`'s diff, `LazyReadbackFacts.v`'s
diff, the il2 diffs.  No giant proof terms; the heaviest new proofs are
`unf_mono_tle`/`unf_none_tle` (structural `fix` over the value, as the
pre-existing `unf_mono`) and `vul_mono` (induction on the loop counter
with `vul_decline_trbw` supplying the readback the exit test guarantees —
the plan's risk item, closed without a new hypothesis).  No duplicated
lemma (`gtle_refl` exists only in `ValueUnfold.v`; `nodelta_idem`,
`twf_delta_irrel`, `twfs_flags`, `gtab_ok_flags` are used).  No automation
beyond the file's existing style; N2/N3 are the only cosmetic points.
Build time unchanged (3:07 at load ~6 vs 3:00/2:58).

## 8. Summary for the coordinator

Accept with changes: S1 (one caveat sentence on the S0 decision, in the
packet and in RESULTS-value.md) and S2 (the build recipe names the switch
and regenerates `Makefile.rocq`).  Everything load-bearing checked here
holds: clean build exit 0, 36/36/36 identical, statements verbatim,
`ValueSpec.v` prose-only, `lazy/il2` edits exactly the D3 list, no
Admitted/Axiom, fuel only peeled, hypotheses discharged at the instance.
S6 remains the open item (D4).
