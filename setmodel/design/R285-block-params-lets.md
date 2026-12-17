# Run 285: value parameters and let-in fields in the nested block check

Base 885101f15 (run 284). Tags: [m] measured in this run, [i] inferred.

## What changed

**T1, value parameters (c193b0497).** `vblock_okbT` (ModelTupleField) used
`qsortsb s0 (ptel mdecl)`: every parameter had to be a sort `≤ s0`. It now
uses `qsortsgb psmallb s0 (ptel mdecl)` (the existing generalisation from
ModelContOk, with its soundness lemma `tsat_sortsg`):

- `pfsb t := if no_ind_occ kn t then tfield_okb t else false`: a `kn`-free
  type accepted as a field type. Soundness (`pfsb_sound`): such a type is
  interpreted the same in `gV … R` and in `g0` (`interp_genv_noocc`,
  `Qop_free`), and is small by `tfield_small` at `X := const ∅`.
- `plb s := if lvl_leb s s0 then true else lvl_leqcb φ s s0`: leaf sort
  below `s0`, under the block's constraints `φ` (sound by
  `lvl_leqcb_spec` and `hGφ`).
- `psmallb t := if pfsb t then true else pi_subgb plb pfsb 0 t`: a
  Π-telescope of accepted domains ending in a sort accepted by `plb`
  (soundness `pi_sub_sub`). `psmallb_sound` gives `qs_sound`.

`tsat_sortsg` needs `G w`, so the section hypothesis `hGp_in` of
ModelNestedGen (and its instances `vblock_hGp_in`, `block_hGp_in`, the test
lemmas) now also takes `G w`. It is used only in `QB_closed`, where `G w`
is available. Statements: `design/r285/stmts-T1.txt`.

Parameters met [m] (Q1, Q2, Q3): `typing` has `checker_flags`,
`GuardChecker` (accepted by `pfsb`). convSpec0 has in addition
`global_env_ext`, `context` and
`Π(global_env_ext).Π(context).Π(term).Π(term).Type@{1491}` with
`s0 = Type@{82}`. The Π passes `pi_subgb` except at the leaf with a
syntactic `lvl_leb` (Q2); `lvl_leqcb (clos_cs φ s0)` proves
`1491 ≤ 82` (Q3), hence `plb`.

**T2, let-in constructor fields (dcf20339e).** Chosen: a proved
ζ-expansion of the constructor telescope before the check, not a let case
inside `QTS`. A let case in `QTS` needs the let value to be small in the
environment, which needs typing facts the check does not have; the
ζ-expansion needs none.

- `zeta_tel σ T` (ModelNestedGen, Section Zeta) substitutes each let body
  (`inst σ b`) into the rest of the telescope and keeps the assumptions;
  it returns the new telescope and the substitution for the whole
  context. `zeta_sem`: `tsat T γ bs ↔ tsat (fst zeta) E bs` and the
  environments agree through the substitution.
- `zt cdecl := if qass_tel (ctel cdecl) then ctel cdecl else fst (zeta_tel tRel (ctel cdecl))`
  and `zidx cdecl` (indices through the substitution); lemmas `zt_ass`,
  `zt_ca` (`context_assumptions cstr_args = #|zt cdecl|`), `zt_le`,
  `zt_tsat`, `zt_idx`, `zidx_len`.
- Section QN reads `zt`/`zidx` instead of `ctel`/`cstr_indices`
  (`qbody_ok`, `QCT`, `QTB`/`QTg`, `hacc`, `hfs`, `ctor_okQ`, `cind_eqQ`,
  `ca_ctelQ`); `QB_closed`/`QB_below` bridge `ctor_fits` (still stated on
  `ctel`) with `zt_tsat`/`zt_idx`. ModelNestedAuto `allfields`/`fld`/`fld_in`
  and the test hypotheses read `zt`. For a block without lets `zt = ctel`
  and `zidx = cstr_indices` by computation, so nothing changes there.
  The field set and the `QΦ` codes are those of the ζ-expanded
  telescope (same assumptions, same arity `context_assumptions`).
  Statements: `design/r285/stmts-T2.txt`.

No public theorem changed (only theories/Mutual non-Instance files were
edited; `ModelNestedEnv.v`, `NestedEnvConsistency.v`, Core untouched).

## Measurements

P8 table (columns: supported_declb, rel_blockb, qbody_ok, qass_tel, npars,
params, ¬prop, inst), probes `design/r285/M1` (after T1), `M2` (after T2):

| block | run 284 | after T1 [m] | after T2 [m] |
|---|---|---|---|
| typing | qbody_ok=0, qsortsb=0 | qbody_ok=0, params=1 | all 1 |
| convSpec0 | qbody_ok=0, qsortsb=0 | qbody_ok=0, params=0 | all 1 |
| term | all 1 | all 1 | all 1 |

After T1 convSpec0's params were still 0 (the Π leaf, see above); the
`plb` fix was folded into the T1 commit, and M2 includes it.

ζ-expanded fields (Q4, after T2) [m]: `type_Case` 18 → 16 fields,
`conv_Case` 31 → 27, `conv_iota_rel` 28 → 26, `conv_iota_irrel` 29 → 24;
every ζ-expanded field passes `tfield_okb`.

`env_chk φ tyenv` [m]: `(true, false, 28)` after T1 and after T2, 110.5 s
and 110.7 s (run 283: about 110 s).

## What the field counts mean

"typing 228/229" and "convSpec0 661/661" count only `tfield_okb` on the
fields. They are not "the block is accepted". The block check
`vblock_okbT` also needs the parts in the table above; after this run all
of those are true for `typing` and convSpec0 [m].

- convSpec0: `vblock_okbT convSpec0` is true [i], if run 284's 661
  count is over convSpec0's own fields. 661 − 11 lets = 650, which fits. The non-field parts are
  true [m]. The 650 ζ-expanded fields are the 661 of run 284 minus 11 let
  declarations; the ones that changed (the 4 constructors with lets) pass
  [m]. The rest are unchanged and passed in run 284. The whole-block
  value was not recomputed in this run's final state, by the rule against
  the whole-661-field scan. But convSpec0 is not a registered block (it is
  the container `convSpec0 typing`), so this does not by itself change
  `env_chk`. That is T3.
- typing: one field still fails `tfield_okb` (run 284's 228/229, the
  field needing convSpec0 as a container) [i]. Hence
  `nested_env_okcb` is still false.

## Not done

- T3 (convSpec0 registration, R284 "Next" item 3, with `hpart` by option
  (b)): not started.
- Long tests: not run (user request).

## Next

R284 "Next" item 3, unchanged: prove
`QΦ[convSpec0] w (Y∘erase2) (fcode 0 (ins2 (graph F) l)) ≡ QΦ[vmd kn 2 convSpec0] w (J F Y) (fcode 0 (ins2 D l))`,
restrict `ModelNestJoin`'s `hJX` to a domain predicate, then a `cont_ok`
entry for convSpec0, with `hpart` handled by accepting the β-redex
`(vlamp m []) @ a` (option (b)). `vmd` now has to read `zt` (or its fields
are already ζ-expanded through `allfields`). Check this when composing.

## Final verification (run 285)
- [m] At dcf20339e plus docs: `make -j8` 0, `make -q real-all` 0, `make tests` 0, coverage clean. PA10 is identical to r185, PANI identical to r219, and Root+PA is identical (1878 lines). coredep is 18/0, mutualdep 54/0, pipelinedep 0.
- [m] Perf: 3 interleaved rounds at o=120, base 885101f15, over the 18 dependents of ModelNestedGen (medians, `r285/perf.txt`). Chain total 117.9 s -> 118.7 s (+0.7%); largest change ModelSatLvl +2.7%; ModelNestedGen +1.4%, ModelTupleField +0.6%, ModelNestedAuto +0.3%.
- [m] env_chk φ tyenv = (true, false, 28), about 110 s (base 109 s).
- Deviation: probe M (`r285/M.*`) included a `vblock_okb` column, which evaluates `tfield_okb` over all fields of typing and convSpec0. That is the forbidden whole-field scan; it took 1106 s for the whole table. It was dropped from M1 and M2. M's `vblock_okb` column was false for both blocks, because qbody_ok was still false then (before T2).
- Long tests: not run (user request).
