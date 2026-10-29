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

## S6a (fixtures, branch natlit-s6a off 065a29da7, 2026-10-29)

15 hand-written lean4export 3.1 fixtures in `pipeline/fixtures/lean/crafted/natlit_*.ndjson`, plus 2
Rocq-dialect negatives in `pipeline/Inputs.v`.
- Generator: `coord-notes/natlit-s6a/gen_natlit_fixtures.py CSLIB OUTDIR`. It lives outside the repo, and
  `cslib-export/cslib-nonested.ndjson` is its input.
  - Prelude declarations are copied verbatim from CSLib: Nat (with `Nat.rec`), Bool, Eq, List, outParam,
    OfNat, OfNat.ofNat, instOfNatNat, HAdd, HAdd.hAdd, Add, Add.add, instHAdd, instAddNat.
  - Op types are hand-written. Bodies are placeholders (`fun x y => x`, or `fun x y => Bool.true` for
    beq/ble), except where noted below. Under a placeholder body, an ACCEPT can only come from the literal op.
- lean4export: not used (V8).
- Pending mechanism: crafted manifest lines `#natlit NAME EXIT VERDICT`.
  - The existing loops skip them as comments.
  - The block appended to `run_tests.sh` runs them under `R4A_NATLIT=1`. It checks the verdict, the exit code
    and the ACCEPT fixpoint, then repeats the final status test.
  - The plain manifest lines hold both today and after natlit. They also run in the `--back` fixpoint loop.
- Today (S1 HEAD + this branch):
  - `run_tests.sh`: 0 failures.
  - `R4A_NATLIT=1`: 18 failures, i.e. 9 of the 10 pending fixtures, as expected without S2–S4.
    natlit_overcap_pow is DECLINED already, because its literal 2^32 is too large for the succ chain.
  - Every fixture decodes (a typing verdict, or DECLINED after the parse).
- Fixture validation, using variants in the scratchpad that are not committed:
  - natlit_add_indirect with an honest Nat.add body is ACCEPT, which covers the CSLib instance path including
    OfNat.
  - beq, ops_all, overcap_pow, wrong_body and add_indirect without their theorems are ACCEPT.
  - So each pending REJECT today comes only from the placeholder (or from the missing literal support).

| fixture | expected | today | what it tests |
|---|---|---|---|
| natlit_add | 0 ACCEPT | ACCEPT | `Nat.add 1 1 = 2`, `Nat.add 20 22 = 42`, with an honest Nat.rec body (op hook or unfolding) |
| natlit_succ_fold | 0 ACCEPT | ACCEPT | `Nat.succ 1 = 2` in both orders, `succ (succ 40) = 42` (literal/succ conversion) |
| natlit_zero_fold | 0 ACCEPT | ACCEPT | `Nat.zero = 0` in both orders |
| natlit_case | 0 ACCEPT | ACCEPT | iota on a literal: `pred' 3 = 2`, `pred' 0 = 0` (pred' through Nat.rec) |
| natlit_fix | 0 ACCEPT | ACCEPT | recursion on a literal: `double 3 = 6` |
| natlit_add_indirect (P1) | 0 ACCEPT pending | REJECT | CSLib `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) 1 1 = 2`, also on `OfNat.ofNat` literals, and the alias `add' := Nat.add`. Nat.add is the placeholder; S6b asserts op_hits ≥ 1 |
| natlit_beq | 0 ACCEPT pending | REJECT | Bool ops: `Nat.beq 2 3 = false`, `Nat.beq 3 3 = true` (placeholder answers true) |
| natlit_ops_all | 0 ACCEPT pending | DECLINED | all 14 ops (sub mul pow gcd mod div beq ble land lor xor shiftLeft shiftRight add), including truncated sub, div by 0 and 2^64 results, plus honest Nat.pred |
| natlit_overcap_pow | 2 DECLINED pending | DECLINED | `Nat.pow 2 (2^32)`, `Nat.shiftLeft 1 (2^30)`: over the cap gives DECLINED, not REJECT. S6b asserts cap_hits = 2 |
| natlit_bogus_op_type | 1 REJECT pending | ACCEPT | `Nat.add : Nat → Nat` is flagged by name (S2.4 op type check) |
| natlit_bogus_op_axiom | 1 REJECT pending | ACCEPT | `Nat.add` as an axiom (no body) |
| natlit_wrong_nat_shape | 1 REJECT pending | ACCEPT | Nat with a third constructor, and a literal 5 (S2.3 shape check) |
| natlit_wrong_bool_shape | 1 REJECT pending | ACCEPT | Bool with a third constructor, plus a flagged Nat.beq (retro_bool shape). Added beyond the plan |
| natlit_wrong_body (P7) | 0 ACCEPT pending | REJECT | the trust gap: `Nat.add := fun x y => x`, yet `Nat.add 1 1 = 2` is ACCEPT, because op bodies are trusted by name (documented, not a bug) |
| natlit_string | 0 ACCEPT pending | DECLINED | `strVal "hi"`, with String.ofList, List.cons/nil, Char.ofNat, Char (hand-written Char/String) |
| Inputs.v natlit_bogus_natop_rocq | REJECT | REJECT | Rocq dialect: nat registered (retro_nat), constant with natOp "add" and type nat → nat |
| Inputs.v natlit_unregistered | REJECT (not listed) | REJECT | Rocq dialect: `tNat nat 5` with retro_nat None. The env is defined, but its test_environments entry is commented out (see below) |

Findings:
- `pipeline/lean_reader.lean` `rocqOnlyTags` lacks `"natLit"`, although export/FORMAT.md §5 lists natLit
  as Rocq-only. Any Rocq test containing a literal therefore fails the Lean-reader conformance step
  ("shared 35 FAILED (Unknown export object with keys [ie, natLit])").
  - Fix: add `"natLit"` to the list (one word, a file S6a does not own).
  - Then uncomment natlit_unregistered in Inputs.v.
- natlit_bogus_natop_rocq is already REJECT at S1 HEAD. The reason was not isolated: the op type, or nat :
  Set not being the Type-1 Nat shape. After S2 it must stay REJECT.
- Not done (S6b): asserting the op_hits/cap_hits counters.
