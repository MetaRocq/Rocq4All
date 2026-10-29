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
