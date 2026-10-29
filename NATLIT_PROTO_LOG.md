# Nat-literal prototype log

## Leaf port

Branch `natlit-leaf` (from `natlit-proto` d88c68dd4). It ports the throwaway `tNat` leaf
probe (`natlit-probe`, 1e4238dd2..fe15f29ef, report `natlit-plan/PROBE-risk1-4.md`) onto WP1+WP2.

- The probe diff is applied squashed. WP1's real `common/theories/NatLit.v` replaces the probe
  stub. PCUIC `Ast` and Template `Ast` `Require` NatLit without exporting it, because NatLit's
  `succ`/`add`/`eqb`/... would shadow downstream names. The leaf is `tNat (ind : inductive)
  (n : NatLit.natlit)` in both ASTs (D6).
- Updated for the new arity: every arm and pattern, the hand-written induction principles,
  `eqb_term` (compares `ind` and `n`), and Template `eqb_template_term`. The `tNat` arm sits
  before the `_, _ => false` wildcard, and `eqb_template_term_spec` is proved again with no
  admit. Also updated: `eq_Nat ind n`, `trans` in both directions, and the printers
  (PCUICAstUtils `NatLit(ind,n)`, PCUICPretty decimal).
- JSON codec (export/): a new Rocq-only tag `{"ie":i,"natLit":{"idx":j,"name":n,"val":"d"}}`
  (`ENat`/`TgNat`/`l_nat`). `val` is the decimal string from `print_N`, and the reader accepts
  only the canonical spelling. `print_term` emits it, `expr_step` reads it, `exportable tNat =
  true`, and the safechecker mirror `pcuic_supported tNat = true`. The round-trip lemmas
  (`expr_line_enc_dec`, `print_term_prints`, `expr_step_exportable`) are proved. See FORMAT.md §9.2.
- Semantics are stubbed as in the probe. `whnf_step` on `tNat` returns `None`, there is no
  `tNat` success in inference, and the shortcut keeps its wildcard. The probe's op-hook stub
  `nat_op_spine_stub` in `TemplateConversionPartial.v` stays. There are no typing rules yet.
- The probe's axiom `probe_hole_tNat` is gone. Its lemma is now a whole-lemma admit.
- `pipeline/` does not build on d88c68dd4 itself. The WIP survey section in `pipeline/Driver.v`
  refers to `LeanTranslate.ires` and `ContextSet.empty`, which do not exist. The pipeline was
  built and tested with that commit reverted in the working tree only. This branch does not
  change it.

### Admit inventory (`PROTO-ADMIT`, 15, all whole-lemma `Admitted.` with `Proof using`)

Each admit is checked against the base proof (1e4238dd2) recompiled on this branch. Every one
fails inside the lemma itself, on the `tNat` case or the hook, so none is a cascade.

| file | lemma | reason |
|---|---|---|
| pcuic/theories/PCUICAlphaAdmissible.v | alpha_admissible_pred | tNat leaf case of the alpha induction |
| safechecker/theories/GuardChecker/PCUICFixShapeNameless.v | abstract_nl | tNat leaf case of abstract vs nl |
| safechecker/theories/GuardChecker/PCUICFixShapeSkeletonCheck.v | phi_HC | tNat case (17-branch intro pattern) |
| safechecker/theories/GuardChecker/PCUICFixShapeSkeletonCheck.v | phi_ret | tNat case (17-branch intro pattern) |
| safechecker/theories/GuardChecker/PCUICFixShapeSkeletonCheck.v | abstract_skel | tNat leaf case of abstract on the skeleton |
| safechecker/theories/GuardChecker/PCUICFixShapeUnivSubst.v | def_shape_si | tNat case (17-branch intro pattern) |
| safechecker/theories/GuardChecker/PCUICFixShapeUnivSubst.v | abstract_si | tNat leaf case under subst_instance |
| safechecker/theories/TemplateConversionPartialProofs.v | template_generic_whnf_application | op-hook stub wraps the tApp arm of whnf_step |
| safechecker/theories/TemplateConversionPartialProofs.v | template_generic_whnf_leaf | whnf_step declines on tNat (stub None) |
| safechecker/theories/TemplateConversionPartialProofs.v | template_generic_application_dispatch | op-hook stub wraps the tApp arm |
| safechecker/theories/TemplateConversionSplitNeutrals.v | template_partial_shortcut_sound | shortcut accepts tNat/tNat; needs eq_Nat + type_Nat |
| safechecker/theories/TemplateConversionSplitTotality.v | template_split_reader_total | tNat case; needs type_Nat/inversion_Nat |
| safechecker/theories/TemplateStagedTotality.v | staged_structural_reader_total | tNat case; needs type_Nat/inversion_Nat |
| setmodel/theories/ModelAbsSem.v | abstract_sem | tNat leaf case of the abstraction semantics |
| setmodel/theories/ModelAbsSyntax.v | abstract_spine | tNat leaf case of abstract on a spine |

Compared with the probe's 16: `eqb_template_term_spec` is proved again, and none is new.

### Build and tests (2026-10-29)

- `make all` is green with 0 errors (pcuic 114/114, export 39/39, safechecker 191/191,
  template-pcuic 3/3, UntypedSafeChecker 20/20, setmodel 36/36 .vo).
- `make pipeline` is green. It needs d88c68dd4's survey section reverted, as noted above.
- `pipeline/make test` passes: the compact runtime PASS, `natlit_tests` 447734 checks with
  0 failures, `run_tests.sh` with 0 failures, and the streaming differential PASS (262 cases).

## S0/S1 (exec branch, 2026-10-29)

Worktree `Rocq4All-natlit-exec`, branch `natlit-proto-exec` off `natlit-leaf` (b629b6df2).

### S0
- Merged `natlit-proto` at 4e27a8c16 cleanly (864651291). The Driver.v Survey section,
  which d88c68dd4 could not compile (`LeanTranslate.ires`, `ContextSet.empty`),
  compiles at 4e27a8c16, so the merge needed no fix.
- `make -k -j6 all template-rocq pipeline` is green (`all` includes setmodel). `pipeline/make test` passes:
  the compact runtime PASS, `natlit_tests` 447734 checks with 0 failures, `run_tests.sh` with 0 failures,
  and the streaming differential PASS (262 cases).

### S1 (f8c671a3b, dbc066b29, 42aafa29b, 28e731891)
- NatLit.v:
  - `nat_aux` (AuxPred) and `nat_role` (RoleOp | RoleAux), with EqDec and ReflectEq.
  - `succ_checked_at` and `nat_op_checked_at`. `succ_checked` and `nat_op_checked`
    are now these at `nat_max_bits`.
  - `*_at_spec` lemmas, with the old specs derived from them by Qed.
  - The identity markers `nat_cap_declined` and `nat_op_fired`.
- `cst_nat_op : option nat_role` in Environment.v and Ast.v.
  - Quoter: Constants.v registers `metarocq.ast.nat_role`; the reification has `tnat_role`;
    constr_quoter emits `@None nat_role`.
  - PrimitiveFree: `natlit_op_type` matches on the role (`RoleAux AuxPred` ↦ Nat -> Nat).
    `prim_*_decl` take an `option nat_role`.
  - ExportJsonAtoms: `c_nat_op` is a nat_role codec with "pred".
- TemplateConversion.v:
  - Fields `template_nat_ops : list (kername * nat_role)` and `template_nat_cap : N`.
    The defaults are `[]` and `nat_max_bits`.
  - Builders `template_prepared_universes_nat` and `template_environment_universes_nat`.
    The old builders call them with `[]` and `nat_max_bits`.
  - Helpers `template_nat_ops_of`, `nat_role_lookup`, `template_nat_role`,
    `retro_nat_registered retro ind` (D2), `template_nat_registered`, `nat_sort := Sort.type1`,
    `natT ind := T.tInd ind []` and `nat_value_of`.
- Pipeline:
  - Driver.v extracts the markers to `Natlit_glue.cap_declined` and `op_fired`.
  - natlit_glue.ml has the counters `cap_hits`, `op_hits` and `reset`.
  - Inputs.v and NatLitRef.v extract the `_at` functions; Inputs.v also extracts the markers.
  - natlit_tests checks cap 64 against the reference on all pairs and at the add/mul/pow/shiftl/succ boundaries,
    and checks the counter markers.
- Build: `make -k -j6 all template-rocq pipeline` is green (401 files recompiled).
- `make test` passes, with `natlit_tests` at 702435 checks and 0 failures.
- Quote smoke test: `MetaRocq Quote Recursively Definition q := Nat.add` with the built plugin
  (OCAMLPATH=template-rocq). Every constant gets `cst_nat_op = None`, and the result type-checks.
- **Admits added: 0.** The leaf's 15 PROTO-ADMITs are unchanged.

### Deviations
- Addition: `nat_role_lookup`, the list lookup behind `template_nat_role`.
- The codec keeps the names `c_nat_op` and `f_nat_op`, because ExportJsonEnv uses `f_nat_op`.
  The JSON key stays "natOp".
- No caller passes a non-empty `template_nat_ops` yet. All checker paths still build the comparison with
  `template_prepared_universes`, which supplies `[]`. Wiring `template_environment_universes_nat`
  is left to S2, and the markers count nothing until S2 wraps the step.

## S4 (codec, importer, strings) — branch natlit-s4

- **Codec, reconciled with the leaf (no change).** The plan's `ENat`/`{ie,nat}` is the leaf's
  `{"ie":i,"natLit":{"idx":j,"name":n,"val":"d"}}` (ExportJsonTerm `ENat`/`TgNat`/`l_nat`,
  print_term, expr_step, round-trip lemmas proved; FORMAT.md §9.2). It is kept as is; the
  `natLit` key replaces the plan's `nat` key. TemplateExportSupport already has `pcuic_supported tNat = true`.
- **Importer (LeanTranslate.v).** `XNat`: `parse_decimal`, then `NatLit.fits` on the source
  literal (answer 3), then `reference nat_name`. `tInd ind` gives `tNat ind (of_N k)`, anything
  else gives `mreject`; over the cap and malformed both `mdecline`. The 100000 limit is gone.
  `step_infer` gets `tNat ind _ => tInd ind []`. `XStr`: `utf8_code_points` (minimal encodings,
  no surrogates, <= 0x10FFFF, decline on malformed) builds `String.ofList (List.cons.{0} Char
  (Char.ofNat (tNat natind c)) ... (List.nil.{0} Char))` through `reference` (cons/nil at
  `[Sort.sSProp]` = level 0; any undeclared name declines through `symbol_of`).
  `build_constant`: `cst_nat_op := if mask = 0 then nat_role_of n else None`, where
  `nat_op_table` maps Nat.add/sub/mul/pow/gcd/mod/div/beq/ble/land/lor/xor/shiftLeft/shiftRight
  to `RoleOp`, and Nat.pred to `RoleAux AuxPred` (by name, `name_eqb`). `import_of_ires`:
  `retro_nat := declared nat_name; retro_bool := declared bool_name` (bool_name = `Bool`).
- **LeanTranslateRun.v.** `tr` mirrors both arms. Two PROTO-ADMITs (now false for literals,
  since `pplain`/`plainb` exclude tNat and are not S4's): `step_translate_ok`
  (`Proof using ds Hnames.`) and `tr_pplain` (`Proof using ds.`). About (baseline, s6a build):
  `step_translate_ok : forall ds, NoDup (map name_key (all_names ds)) -> forall st env e, Inv ds st -> owp (step_translate (symbol_table ds) st env e) (run_post ds (CTranslate st env e))`;
  `tr_pplain : forall ds env e t, tr (symbol_table ds) env e = IOk t -> pplain t`.
  PROTO-ADMIT count: 15 -> 17.
- **LeanBack.v:526** `unabstract`: `| tNat _ _ => Some t`. `lean_of_term` has no tNat arm
  (outside :526), so literal readback is None.
- **LeanErase: no change.** It does not use `map_constant_body`. `erase_const/erase_cert/erase_rec`
  set `cst_nat_op := None`, matching the readback, which does not carry it.
- **LeanBackFixtures `natVal_5_out`/`natVal_int_7_out`: no change.** These are static export
  strings and do not depend on the importer. Regenerating them with tNat/retro.nat is S6b's work.
- **FORMAT.md:** :312 paragraph on the translator's natVal/strVal reading; the natOp bullet
  covers by-name tagging at mask 0 and the retro Nat/Bool registration.
- **Manifest and run_tests (D1).** natVal_100000 is now run (0 ACCEPT). natVal_100001 and
  natVal_huge flip DECLINED -> 0 ACCEPT. Bit sizes: 100000 and 100001 are 17 bits, huge
  (99999999999999999999999) is 77 bits, all far below 2^30. The 1 MB stack test
  (run_tests.sh:334-343) expects `ACCEPT (0)`, because the successor chain is gone.
  strVal stays DECLINED (no String/List/Char declared).
- **The flips depend on S2 and S3.** With retro_nat set, the env check (S2.3 staging base case
  and `natlit_wellformed`) and tNat inference (S2.2) are S2's, and conversion on literals
  (whnf_step, offset) is S3's. So on natlit-s4 alone, every crafted fixture that declares Nat is
  expected to fail until S2 and S3 merge. Manifest lines 84-89 are D1's target verdicts.
- **LeanReadbackTerm.v (added to S4's row by the coordinator).** Four whole-lemma PROTO-ADMITs,
  all false or unprovable for XNat/XStr literals until the readback is extended (statements
  unchanged; `Proof using` from About on the baseline build):
  `read_tr` (`ds G Pres HGc HGi HGk HGr HGq`; false: [tr] gives tNat or a string term, while
  [canon_expr] gives a successor chain and [lean_of_term] has no tNat arm), `tr_plainb` (`ds`;
  false, [plainb] excludes tNat), `tr_refs` (`ds Pres`) and `tr_shape` (top level). The proofs
  of the last two walk the old chain.
  PROTO-ADMIT count: 15 -> 21 (2 LeanTranslateRun, 4 LeanReadbackTerm).
- **`lean_of_term` tNat arm: tried and reverted.** `| tNat _ n => Some (XNat (string_of_N (to_N n)))`
  compiles in LeanBack but makes `read_not_lit` (LeanErase.v:690, "a non-application never reads
  as XNat/XStr/XApp") false, and the injectivity chain (`lean_of_term_inj`) depends on it. That is
  over the ~20-line budget, so `lean_of_term` still returns None on tNat. Consequence: `--back`
  of literal-bearing fixtures will keep failing even after S2/S3, until the readback is extended.
- **Build:** `make -k -j3 all template-rocq pipeline` is green (capped, plazy-dev).
- **`pipeline/make test`: 99 failures, all expected.** natlit_tests: 0 failures. Classified with
  an uncommitted probe (retro_nat/retro_bool := None):
  (a) 53 come from retro_nat/retro_bool being set: every Nat-declaring Lean fixture REJECTs in
      the env check (S2.3 staging base case / `natlit_wellformed` asks retro_nat = None). Needs S2.
  (b) the remaining 46 (still there in the probe) are exactly the fixtures containing a natVal:
      crafted natVal_{3000,5,int_7,100000,100001,huge}, 12_universes, letE, mdata, opaque,
      weird_name; DirectImport, QuotNoSound, QuotImport, ProofRecordEta (report/--back/lean-reader
      lines for each), and the 1 MB stack test. These REJECT because tNat has no inference
      (S2.2) and no conversion (S3). Their `--back` lines also need the readback tNat arm (above).
  No unexpected failures: no test without a natVal or a Nat declaration fails.
