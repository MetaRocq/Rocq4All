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

## S2 (branch natlit-s2 off 065a29da7, 2026-10-29)

### S2.0 probe
- CSLib `Nat` (cslib-nonested.ndjson:51, lean 4.34.0) and the crafted natVal_5.ndjson prelude:
  - the type is `{"ie":0,"sort":1}`, i.e. Sort 1, which the importer maps to `Sort.type1`;
  - succ's binder type is `const Nat`, which imports as `tInd Nat []` (not `tRel 0`);
  - 0 params, 0 indices, levelParams [];
  - ctors zero and succ, where succ has numFields 1.
- The importer (LeanTranslate `build_inductive`) gives:
  - `ind_relevance = relevance_of_sort` (Relevant) and `ind_variance = None`;
  - `ind_finite = Finite` when recursive, `BiFinite` otherwise, so Bool is BiFinite;
  - `cstr_indices = []`.
- The crafted fixture has `recs: []`. S6a owns the crafted prelude.

### Items
- PCUICPrimitiveFree.v:
  - `natlit_sort := Sort.type1` and `natlit_natT ind := tInd ind [] []`.
  - `natlit_nat_shape ind m` follows the v2.2 clauses: `inductive_ind = 0`, Finite, npars 0, params [],
    Monomorphic_ctx, variance None, one body, no indices, sort type1, Relevant, ctors
    `[zero; succ]`, and succ's args `[vass na s (natlit_natT ind)]`.
  - `natlit_bool_shape` has the same shape with BiFinite and two argument-less ctors.
  - `natlit_op_type` uses `natlit_natT`. The comparison clause is now
    `exists bk, retro_bool = Some bk /\ res = natT (mkInd bk 0)`; before it was `forall bk, ... ->`.
  - All NATLIT-STAGING items are deleted: the staging conjunct, `natlit_staged`, `_spec`, `_env`,
    `natlit_decl_wellformed_staged`, `retroknowledge_wellformed_cons_staged` and `natlit_wellformed_staged`.
    `retroknowledge_wellformed_nil` is now unconditional.
  - `grep -rn NATLIT-STAGING` finds nothing outside admit-reason comments.
- New file safechecker/theories/TemplateDirectNatLit.v, registered in safechecker/_RocqProject.in after
  TemplateConversion.v:
  - `natlit_nat_shapeb` and `natlit_bool_shapeb` on Template bodies;
  - `natlit_registered_shapeb retro kn md`;
  - `direct_nat_literal retro decls ind`, which is `Some (natT ind)` iff `retro_nat_registered` holds (D2)
    and the lookup gives an InductiveDecl (P13: registration plus a declared inductive only);
  - `is_natT`, `natlit_op_typeb` and `natlit_op_typeb_complete` (proved);
  - `natlit_declared_shapeb` and `direct_nat_op_checks` (v2.2 §2.8, trust mode).
- TemplateDirectCheck.v: the `T.tNat ind _` arm returns `p_ret (direct_nat_literal ...)`.
- TemplateDirectEnvCheck.v:
  - The inductive branch requires `natlit_registered_shapeb` on the checked body, and gives `p_ret None` otherwise.
  - The nil case is `p_ret (Some [])`.
  - The `staged` hyps of `retroknowledge_wellformed_env_of_decls` and `direct_{global,constant}_declarations_complete`
    are replaced by `hnat : natlit_wellformed (mk_global_env univs ds retro)`.
    The public theorems take hnat from `hretro`.
  - :228 is untouched (S5).
- TemplateDirectDeclarationCheck.v: `direct_constant_declaration` matches `cst_nat_op` first. `Some r` gives
  `if direct_nat_op_checks ... then direct_declaration [] ... else p_ret None`.
  `None` keeps the old quot/plain match.
- TemplateDirectKernelEnvironment, TemplateDirectKernelCompleteness and TemplateKernelView: the staging is
  removed the same way. In KernelView, the `kernel_global_declaration_inv` inductive branch now destructs
  `natlit_registered_shapeb`.
- TemplateDirectDeclarationTests: the staged hyp is dropped from `environment_accepts_empty`, and
  `Ast.Env.cst_nat_op` is added to the `environment_test_exec` cbv delta list.
- Build: `make -k -j3 all template-rocq pipeline` (MEM=14G) is green. `pipeline/make test` (MEM=10G) passes: natlit_tests 702435 checks / 0 failures, suite failures: 0.

### Admits
- PROTO-ADMITs went from 15 to 28, so S2 added 13 (plan: about 11).
- The `Arguments` lines from `About` show the kept section variables, which match the `Proof using` lists:
  - TemplateDirectNatLit:
    - `natlit_nat_shapeb_spec` and `natlit_bool_shapeb_spec`: reflect against the PCUIC shape through
      `trans_minductive_body`. This is plumbing.
  - PCUICPrimitiveFree:
    - `retroknowledge_wellformed_arities_env` (`Σ kn mdecl {h}`): an arities-only copy fails `natlit_nat_shape`.
  - TemplateDirectCheck:
    - `template_direct_infer_correct` (`wfΣ hInj hNorm hComparison translated conversion
      valid_sort_spec valid_instance_spec`): PCUIC has no tNat typing rule yet.
  - TemplateDirectDeclarationCheck:
    - `direct_constant_declaration_correct` (`wfΣ hInj hNorm hComparison translated conversion
      sorts instances guard_sound`) and `direct_constant_declaration_complete` (`settings`): the op branch.
  - TemplateDirectEnvCheck:
    - `direct_global_declaration_correct` (`resources hunivs`);
    - `direct_global_declaration_complete` and `direct_global_declarations_complete`
      (`resources guard_complete ind_complete hunivs`);
    - `direct_constant_declarations_complete` (`resources guard_complete hunivs`).
    - The reasons are the shape gate and natlit_wellformed for the new prefix.
  - TemplateDirectKernelEnvironment:
    - `direct_kernel_declaration_correct` (`resources hunivs`).
  - TemplateDirectKernelCompleteness:
    - `direct_kernel_declaration_complete` and `direct_kernel_declarations_complete` (`resources complete hunivs`).
- Kept proved: `direct_global_declarations_correct` (nil case reproved), `direct_kernel_declarations_correct`,
  `direct_kernel_environment_complete`, the KernelView inversions, and `natlit_op_typeb_complete`.

### Deviations
- `Proof using` lists come from the section contexts and positional callers, not from a green
  `About` before the admit. The sibling build was stale. The `About` output above was taken
  afterwards and agrees.
- PCUIC binder sorts in the shape and op type are existential (`exists na s`). PCUIC fixes them only
  up to `lift_sorting`, and Template context_decls carry no sort.
- The Template succ arg is checked as `tRel 0`, because PCUICToTemplate abstracts the block's own
  `tInd`. The PCUIC shape states `tInd ind [] []`.
- `natlit_op_type` is changed from `forall` to `exists` on the Bool kn. This matches §2.8, where
  `retro_bool` must be Some.
- Known gap of the admitted soundness: a constant that is both registered as a primitive and nat-tagged
  is checked by the op branch only. An `untagged_primb` guard was tried and dropped.
- Not done here: wiring `template_environment_universes_nat` with `template_nat_ops_of`.
  The S1 log assigned it to S2, but EnvCheck:228 and the Staged* builders belong to S5.
  Until S5 lands, `template_nat_ops = []`, so op tags reach only the declaration check.

## S3 (branch natlit-s3 off 065a29da7: 9db3c29f4 and the log commit)
- TemplateConversionPartial.v:
  - `nat_result_term` (S3.1). RBool needs a registered `retro_bool`, otherwise None.
  - `nat_construct_view`, plus `nat_decompose_app`, which reads a literal through the view.
    Three helper lemmas: `nat_decompose_app_other` and `nat_decompose_app_mkApps_construct/_cofix`.
  - Shortcut arm `tNat`/`tNat`.
  - `p_case_step` decomposes the scrutinee's whnf with `nat_decompose_app` (S3.4).
  - `p_application_step` (S3.3):
    - Succ arm `tConstruct ind 1 _,[a]`. On a registered ind it whnfs `a` and applies `succ_checked_at cap`.
      A non-literal keeps the original `a`.
    - Op hook arm `tConst kn inst,_` for `RoleOp op`. `[a;b]` whnf to two literals → `nat_op_checked_at cap`
      wrapped in `nat_op_fired`. Every other shape (non-literal, wrong arity) δ-unfolds with the
      original args (`delta tt`). The quot branch and the fallthrough are unchanged under `| _ =>`.
    - The cap hit goes through `lift_option (nat_cap_declined None)`.
    - The fix arm accepts a `tNat` head.
  - `whnf_step` (S3.2):
    - `tNat` ↦ `Some t`.
    - Zero fold `tConstruct ind 0 _` ↦ `tNat ind 0` when `template_nat_registered`.
    - A `RoleOp` constant is opaque in the tConst arm.
    - `nat_op_spine_stub` was deleted, which restores the tApp arm.
  - `p_infer_step` has the arm `tNat ind _ ↦ natT ind` (S3.5).
- TemplateConversion.v:286-310 (S3.5, D3): `template_immediate_type` has the arm `tNat ind _ ↦ natT ind`.
- TemplateConversionTwoContexts.v (S3.6):
  - `neutral_step` has the arm `tNat`/`tNat` (`eqb i j && eqb n m`).
  - Offset arms `tNat i n` vs `tApp h ys` and their mirror, through the helper `nat_offset`.
    - When `h = tConstruct j 1 _` with one argument x, `eqb i j` and `pred_view n = Some p`, it runs
      `compare Γ (natT i) nat_sort Δ (natT i) nat_sort (tNat i p) x`. Otherwise the result is `Some false`.
    - The helper is needed because nested patterns in the `match t,u` split the `tApp`/`tApp` arm, which
      broke `template_backend_application` (TwoContexts:432).
- SplitNeutrals.v: `template_partial_structure` mirrors the new shortcut arm, so
  `template_partial_shortcut_structure` keeps its proof.
- Proof repairs (Qed):
  - `template_generic_whnf_application` and `template_generic_application_dispatch` have their pre-leaf proofs
    back (the stub is gone).
  - `template_generic_whnf_axiom` case-splits on `template_nat_role`.
  - The iota proofs (`template_partial_iota` in PartialProofs and its twin in StagedReduction.v) rewrite
    `nat_decompose_app_mkApps_construct` first.
- Unaffected: SplitTotality, Simulations, StagedTotality and StagedReaders compile unchanged. Their
  breakage points are the already admitted leaf lemmas (`template_partial_shortcut_sound`,
  `template_split_reader_total`, `staged_structural_reader_total`), or they use the admitted generic
  lemmas abstractly (StagedReaders:161 `staged_delta_prefix` via `template_generic_whnf_constant`). The
  `template_syntactic_tag` rank of tNat (20) was already there. The three test files compile unchanged.
- Build: `make -k -j3 all template-rocq pipeline` is green.
- `pipeline/make test` passes: compact runtime PASS, `natlit_tests` 702435 checks with 0 failures,
  `run_tests.sh` 0 failures, streaming differential PASS (262 cases).
  The hook is not exercised yet, because `template_nat_ops = []` on every path until S2.

#### Admits (PROTO-ADMIT 15 → 25)
- Removed: `template_generic_whnf_application`, `template_generic_application_dispatch` (leaf, stub gone).
- Re-reasoned: `template_generic_whnf_leaf`. A registered `tConstruct ind 0` is no leaf (zero fold).
- Added, all in TemplateConversionPartialProofs.v, all whole-lemma `Proof using model. Admitted.`:
  - `template_generic_whnf_atomic_spine` (the zero/succ folds).
  - `template_generic_whnf_constant` (RoleOp is opaque).
  - `template_generic_application_blocked` (succ of one argument now reaches the succ arm).
  - `template_generic_application_constant_plain`, `_constant_missing`, `_quot_short`, `_quot_irrelevant`,
    `_quot` and `_quot_stuck` (the op hook precedes the quot branch; false for a RoleOp constant).
  - `template_generic_application_fix_stuck` (tNat is no stuck head of a fixpoint argument).
  - `template_generic_case_stuck` (tNat is read through the view).
  - `template_generic_quot_argument_prefix` (Congruence section).
- `About` (natlit-exec S1 build): each binds the section variables `Σ`/`declarations`, `universes` and
  `{model : template_local_model …}`, e.g.
  `TemplateConversionPartialProofs.TemplateConversionPartialReduction.template_generic_whnf_constant :
  forall Σ universes {model} Γ kn inst cb body result, …` (model is the only one not in the statement).
  Hence `Proof using model.`
- No `Defined.` lemma was admitted (PartialProofs:182 and SplitNeutrals:1132 are untouched). No caller changed.

#### Deviations
- The op hook is unguarded. Lean's `reduce_nat` only fires when `!has_fvar e`; here open literal
  arguments also compute. This is sound, because a literal has no free variables after whnf.
- Over the cap the step declines (`nat_cap_declined None`, failing to the fallback) instead of unfolding.
  The review notes that Lean rejects here (its only bound is the `pow` exponent guard). Rocq's kernel has no cap.
  This follows the plan's cap decision.
- An `RBool` result without a registered Bool declines (None). Lean assumes `Bool` exists.
- The arity is exactly two. An over-applied op (`[a;b;c]`) δ-unfolds rather than folding the prefix and
  reapplying; Lean's `reduce_bin_nat_op` also requires exactly two arguments.
- Addition: `nat_decompose_app`, a named wrapper so the proofs can rewrite it away on non-literals.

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

## S5 (integration and wiring, exec branch, 2026-10-29)

Merges into natlit-proto-exec. NATLIT_PROTO_LOG.md was the only conflict each time; sections are kept in step order.
- natlit-s2 57ed101e1: no conflict.
- natlit-s3 ca71a125d: merge 5e428b581.
- natlit-s6a 73d1fbbb9: merge e742c489a.
- natlit-s4 97e166a1d: merge b2ff4f1c7.

S2 and S3 were disjoint apart from the log.

Wiring (P5). Every real checker path builds its comparison with the env's Nat ops:
- TemplateDirectEnvCheck (`template_prepared_universes_nat ... (template_nat_ops_of decls) NatLit.nat_max_bits`).
- TemplateStagedBlockConstructors :21-22 (both) and TemplateStagedConstructorCheck :21-22 (`staged_nat_ops_of ds`).
- TemplateStagedDirectCheck :43/:58 (`template_environment_universes_nat ... (staged_nat_ops_of ds) NatLit.nat_max_bits`).
- One site the plan did not list: TemplateDirectArityCheck `direct_prepared_arities_worker`, called from TemplateDirectInductiveCheck:100.

The other `template_prepared_universes` callers are lemma statements or tests: TemplateQuotTests:347 (unchanged) and the completeness statements below.

`staged_nat_ops_of` is new in TemplateStagedEnvironment.v, after `staged_quot_names_of`.

No admits instead of D4. The specification model was moved, not the callers:
- `template_universes Σ` (TemplateConversion.v) now uses `template_environment_universes_nat` with `pcuic_nat_ops_of` (new) and `NatLit.nat_max_bits`.
- Proved siblings of the quot lemmas: `template_nat_ops_translated` (TemplateConversionFoundations.v) and `staged_nat_ops_translated` (TemplateStagedEnvironment.v). Both hold because `trans_constant_body` copies `cst_nat_op`.
- Every `rw (template_quot_names_translated ..)` / `rw (staged_quot_names_translated ..)` in the proofs is followed by the nat-ops rewrite.
- The completeness statements in TemplateDirectCheck(.v/Casts/DeclarationCheck) now name `template_nat_ops_of declarations`.
- `template_constraint_instance_eqb` was generalized over quots/natops/cap (its only caller is `template_universes_instance_eqb`).
- `staged_direct_domain` proves as is (D4 needs no admit).

Integrator fixes asked by the coordinator: `"natLit"` was added to `rocqOnlyTags` (pipeline/lean_reader.lean), and `natlit_unregistered` was uncommented in Inputs.v.

Build: `make -k -j3 all template-rocq pipeline` is green. PROTO-ADMIT total 44 (base 15, S2 13, S3 10, S4 6, S5 0), with no other `Admitted.`.

Hook smoke: an ad hoc Rocq-dialect file (not committed), checked with a temporary `at_exit` print of `Natlit_glue.op_hits ()` that was removed afterwards. Contents:
- retro nat = `Corelib.Init.Datatypes.nat` (sort Type, level succ (succ 0)).
- `myadd := fun x y => x` with natOp "add".
- `F : nat -> Set`, `c0 : F 5`, `c : F (myadd 2 3) := c0`.

Result: ACCEPT with op_hits=1, cap_hits=0. Without natOp it is REJECT at `c`.

`make -C pipeline test`: natlit_tests 0 failures; suite `failures: 114`.
- (a) 31 are `--back` on fixtures with literals: expected, since `lean_of_term` has no tNat arm.
- (b) 83 come from one cause. Every Lean export that declares `Nat` is REJECT at `LeanDirect.["Nat"]@0`, in `natlit_registered_shapeb` (TemplateDirectEnvCheck:237).
  - The S4 importer gives every declaration `Polymorphic_ctx (AUContext.make [] _)` (LeanTranslate.v `universe_context`), even with no universe parameters.
  - S2's shape (and `direct_nat_op_checks`) requires `Monomorphic_ctx`, per v1.1.
  - The dependent failures follow from it: admissible/agreeing reports, `--explain name_clash`, natVal 100000 at 1 MB stack, and lean reader on missing .back files.
  - This is a design question, so it is not fixed here. Options: the importer emits `Monomorphic_ctx` for universe-free declarations; or the checker accepts an empty polymorphic context, as Rocq's kernel does (`ind_peano_nat`: "monomorphic (or empty poly ctx)").
- Rocq-dialect note: Rocq's `nat : Set`, while `nat_sort` is Type. A registered Rocq `nat` therefore always fails the shape, and `natlit_bogus_natop_rocq` is REJECT for the shape, not for the op type.

`R4A_NATLIT=1 sh run_tests.sh` gives `failures (with natlit): 126` (114 + 12). Every pending fixture is REJECT for the same Nat-shape reason:
- The four REJECT negatives pass only vacuously: bogus_op_type, bogus_op_axiom, wrong_nat_shape, wrong_bool_shape.
- These fail: add_indirect, beq, ops_all, wrong_body, string (expected ACCEPT); overcap_pow (expected DECLINED).

### S5 follow-up (coordinator decisions, 2026-10-29)

- Universe-free context.
  - `NatLit.nat_univ_free_ctx` (common/theories/NatLit.v) is true for `Monomorphic_ctx`, and for `Polymorphic_ctx` with no names and an empty constraint set. A zero-universe polymorphic declaration is a monomorphic one, so this follows the kernel.
  - It replaces `= Monomorphic_ctx` in the spec (`natlit_nat_shape`/`natlit_bool_shape`, PCUICPrimitiveFree.v), in `natlit_block_shapeb` and in `direct_nat_op_checks` (TemplateDirectNatLit.v), where it is now checked on the constant's `cst_universes`.
  - The S4 importer is unchanged; it always emits `Polymorphic_ctx`. All proofs go through, so there are no new admits.
- Rocq `nat : Set` is out of scope. `nat_sort` stays Type1, the Lean `Nat`.
  - `natlit_bogus_natop_rocq` now moves its `nat` to Type1 (`natlit_type1`, pipeline/Inputs.v), so it reaches the op-type check (bisect: `Driver.bogus_add`).
  - New positive test: `natlit_good_natop_rocq` (`add : nat -> nat -> nat` flagged RoleOp NatAdd) is ACCEPT.
- `make -C pipeline test`: 5 failures from 2 causes, both design questions and not fixed.
  - `no_recs_nonrec` (3 FAIL lines: verdict, report, --back). Its `Nat` has `isRec: false`, so the importer emits BiFinite, and `natlit_nat_shapeb` requires Finite. Before natlit this was ACCEPT.
  - `natVal_100000` at a 1 MB stack is DECLINED. The checker accepts (survey is ok at 1 MB). The overflow is in `Driver.lean_report` -> `lean_admissible` -> `LeanNorm.canon_expr`, whose `XNat` case still unfolds literals of at most 100000 to a unary `nat_chain` (export/theories/LeanNorm.v:347/364). The threshold is between 4 and 8 MB.
- `R4A_NATLIT=1`: 9 of the 10 pending fixtures get their expected verdict (add_indirect, beq, ops_all, wrong_body and string ACCEPT; bogus_op_type, bogus_op_axiom, wrong_nat_shape and wrong_bool_shape REJECT, each at the intended declaration).
  - `natlit_overcap_pow` is REJECT (exit 1), not DECLINED. The cap fires (cap_hits=3), but `nat_cap_declined None` is a failed conversion, and the checker has no decline channel, so the verdict is REJECT. This is a design question.
- PROTO-ADMIT total: 44, with no other `Admitted`.

### S5 follow-up 2: decisions on the 3 design questions (2026-10-29)

- (b1) Finiteness is not part of the shape. `natlit_nat_shape`/`natlit_bool_shape` (PCUICPrimitiveFree.v) require `ind_finite <> CoFinite`, and `natlit_block_shapeb` (TemplateDirectNatLit.v) has no finiteness argument any more; it rejects only CoFinite. Literal folds, case and fix do not depend on finiteness.
  - `no_recs_nonrec` failed because of a fixture quirk: its recursive `Nat` carries `isRec: false`, so the importer, which is unchanged, emits BiFinite. It is ACCEPT again.
  - WP3 spec: say "finiteness is not part of the shape".
- (b2) Keeping `natVal` literals in `LeanNorm.canon_expr` would not be a local change. `nat_chain` is in the statements of `xe_nat` (an `xequiv` constructor, LeanEquiv.v:172), `ct_nat` and `contract_chain`, with 37 references across LeanEquiv, LeanNormProps and LeanReadbackTerm. So I did not change it.
  - The `natVal_100000` 1 MB stack test is a known skip: "report path canonicalises literals to unary (LeanNorm), checker itself ACCEPTs at 1 MB". run_tests.sh still checks that survey is ok at 1 MB.
- (b3) Over the cap: pipeline/main.ml relabels `CheckRejected` as `DECLINED` when `Natlit_glue.cap_hits () > 0`, with the reason `natlit cap: the checker rejected after N Nat operation(s) over the cap; the REJECT is withheld (DECLINED, never ACCEPT)`. This is conservative: it never produces an ACCEPT.
  - WP3: a real decline channel through the checker, so that the cap result is not a failed conversion.
- No new admits. PROTO-ADMIT total: 44, with no other `Admitted`.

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

## S6b (exec branch, 2026-10-29)

The plan's S6b asserts hits through survey and leaves main.ml to S7. The coordinator overrode this: `--natlit-stats` and the trust line are added now. The first pass flipped no `#natlit` line because 3 design questions were open; S5 follow-up 2 settles them, and the completion below flips the lines.

- pipeline/main.ml:
  - `--natlit-stats` registers an at_exit that prints `natlit-stats: op_hits=N cap_hits=M` to stderr.
  - P7 trust line, outside survey mode, on stderr whenever `Driver.nat_ops_registered` (pipeline/Driver.v; this counts constants with a `cst_nat_op`) is positive: `trust: N Nat-op constant(s) registered; on literals the checker computes the 14 Lean kernel Nat ops (and Nat.pred) natively: their bodies are trusted, not verified`.
- Hook smoke test: `natlit_add_indirect` gives op_hits=3, and `natlit_overcap_pow` gives cap_hits=3.
- pipeline/run_tests.sh, known skips for literals. A Lean fixture with `natVal`/`strVal` imports a `tNat`, and `lean_of_term` has no tNat arm (adding one breaks `read_not_lit`, LeanErase.v:690).
  - `--back` fixpoint skipped (18): DirectImport QuotNoSound 12_universes letE mdata natVal_100000 natVal_3000 natVal_100001 natVal_5 natVal_huge natVal_int_7 opaque weird_name natlit_add natlit_succ_fold natlit_zero_fold natlit_case natlit_fix.
  - `--explain` report: "does not read back" is skipped (4): DirectImport ProofRecordEta QuotNoSound QuotImport.
  - Lean reader on a missing back file is skipped (2): DirectImport.back QuotNoSound.back.
  - The earlier count of 31 `--back` failures included the 13 Nat-REJECT fixtures that the universe-free context now accepts.

### S6b completion

- All 10 `#natlit` manifest lines are now normal crafted lines: add_indirect, beq, ops_all, wrong_body and string are 0 ACCEPT; bogus_op_type, bogus_op_axiom, wrong_nat_shape and wrong_bool_shape are 1 REJECT; overcap_pow is 2 DECLINED. The `R4A_NATLIT` block in run_tests.sh is gone, because no pending line is left.
- Hit assertions (`natlit_stats` in run_tests.sh, through `--natlit-stats`; each also requires the trust line):
  - `natlit_add_indirect`: ACCEPT, exit 0, op_hits >= 1. Actual: op_hits=3.
  - `natlit_overcap_pow`: `declined: natlit cap`, exit 2, cap_hits >= 1. Actual: cap_hits=1.
- `make -C pipeline test`: failures 0; natlit_tests: 0 failures.
- Known skips (30, all from literals):
  - `--back` fixpoint (23): DirectImport QuotNoSound 12_universes letE mdata natVal_100000 natVal_3000 natVal_100001 natVal_5 natVal_huge natVal_int_7 opaque weird_name natlit_add natlit_succ_fold natlit_zero_fold natlit_case natlit_fix natlit_add_indirect natlit_beq natlit_ops_all natlit_wrong_body natlit_string.
  - `--explain` report, "does not read back" (4): DirectImport ProofRecordEta QuotNoSound QuotImport.
  - Lean reader on a missing back file (2): DirectImport.back QuotNoSound.back.
  - natVal_100000 at a 1 MB stack (1): report path, see S5 follow-up 2 (b2).

## S7 (CSLib survey with literals, exec branch, 2026-10-29)

- Merge: `natlit-proto` (080dd6f35 survey hash-consing / heap+RSS progress,
  2421c6398 survey_summary.sh) merged clean as 8660c9112.
- Counters (3cd2899f0): survey.ml takes `Natlit_glue.op_hits/cap_hits`
  deltas around each timed call (import and check) and writes them as two
  trailing columns `ops caps`; the first seven columns are unchanged, so the
  diff joins a 7-column baseline.  A timed-out line carries a partial count
  (the timed call is abandoned mid-way).  A check-phase rejection with a cap
  delta > 0 is a `decline` "natlit cap: the rejection is withheld ..." (as
  main.ml).  The summary prints `natlit: op_hits X on Y line(s), cap_hits ...`
  and the P7 trust line with the flagged kernames, read from the extracted
  `cst_nat_op` field directly in OCaml (no Driver.v/Inputs.v change).
  survey_summary.sh sums the new columns.  `make -C pipeline test`: 0
  failures, 30 known skips; 44 PROTO-ADMITs.
- survey-diff.py: in `pipeline/` (generic tool for any two survey TSVs,
  stdlib Python).  Tested on the 50k slice (baseline s50.tsv vs a natlit
  run of the same slice, with a truncated last line) and on synthetic
  transitions.  On the slice, checking was ~0.7x the baseline's time per
  declaration (p50 0.73); 71 op hits on 32 lines, no caps.
- Run: `ulimit -s 4000000; OCAMLRUNPARAM=o=40 MEM=24G capped.sh /usr/bin/time -v
  checker.exe --survey --timeout 30 cslib-nonested.ndjson` (the baseline's
  exact flags), binary frozen at coord-notes/natlit-s7/checker-natlit.exe
  (= 3cd2899f0), output survey-runs/natlit-nonested.{tsv,err}, started
  2026-10-29T21:10, concurrently with the baseline (timing perturbed).
- Parse: ~22 min for cslib-nonested in both binaries (superlinear; on 1M/2M/4M
  line prefixes, base 9.8/24.6/71.5 s, natlit 9.9/24.9/70.5 s): not a natlit cost.
  Import phase: natlit 2151 s (baseline ~45 min, the two runs concurrent).
- Import-phase diff (complete, 121264 rows each, all joined): ok->reject 1,
  ok->dep-missing 5 (dependents), ok->timeout 1 (IsMLL.eq_def, 29.7 s in the
  baseline: noise), dep-missing->ok 3, timeout->ok 1 (UInt16.ofNat_mod_size
  30 s -> 15 ms).  Kernel declarations to check: 100339 (base 100343).
- **Regression (translator, not fixed: outside the S7 file list).**
  `Batteries.BinomialHeap.Imp.HeapNode.WF.rank_eq._f` import REJECT
  "projection scrutinee is not an inductive".  Reproduced on a 51-declaration
  slice (coord-notes/natlit-s7/rank_eq_f.ndjson, sliced with
  coord-notes/natlit-s7/tools/slice.py): plain mode natlit REJECT, baseline
  ACCEPT; rewriting the literal `1` as `Nat.succ (natVal 0)` makes natlit
  ACCEPT.  Root cause: LeanTranslate.v `CWhnf` (tFix and tCase branches)
  iota-reduces only on a `tConstruct` head; no literal-to-constructor view
  (Lean's `toCtorIfLit`), so the scrutinee type `... 1` is stuck and the
  projection's structure type is not found.  Fix: in both branches view
  `tNat ind 0` as `tConstruct ind 0 []` and `tNat ind (n+1)` as
  `tConstruct ind 1 [] (tNat ind n)`.  Plain mode on all of CSLib would REJECT.
- Coordinator (after the regression report): the CWhnf fix is being done in
  Rocq4All-natlit-fix1 (branch natlit-fix-ctorlit), and the coordinator merges it
  after the runs.  No rebuilds in this worktree while the runs use it.
  survey-diff.py gets a throughput section (slowest N per run, timeout share per
  phase).  Import phase, summed ms: base 1128 s, natlit 777 s (UInt16/UInt32/UInt64
  `toUInt16_*` lemmas drop out of the slowest-20); timeouts are 4 rows each.
- **Sharding (coordinator, 2026-10-30 00:40).** The check phase slowed to about
  40 declarations/min (5000->10000).  The time split at about 11k rows: timeouts
  are 27.6% (base) / 27.8% (natlit) of the summed check time, and slow ok
  rows of at least 5 s are 42% / 39%.  Timeouts do not dominate, so the
  timeout stays at 30 s.  `--check-range A:B` plus `--check-claim DIR:K`
  (chunks of K claimed with mkdir, increasing), `--check-prefix TSV` and
  `--check-refs FILE`, in survey.ml/main.ml of fresh worktrees:
  Rocq4All-natlit-shard-base (natlit-proto-shard 36b06814b, off natlit-proto)
  and Rocq4All-natlit-shard-exec (natlit-exec-shard 4d32ee195, off
  natlit-proto-exec).  Each was relinked against a copy of its original _build
  (only survey/main recompiled: coord-notes/natlit-s7/tools/relink.sh).
  Binaries: coord-notes/natlit-s7/checker-{base,natlit}-shard.exe.  Indices
  before a chunk are replayed (refused per the prefix TSV, dep-skipped,
  otherwise assumed checked: direct_global_declaration without typing a
  constant).  coord-notes/natlit-s7/tools/shard-merge.py relabels as
  dep-missing the rows the full run would skip.  Test on slice50k (timeout 0.2
  for failures, 2 claimers over [240,1109) in chunks of 100): the merged TSV is
  identical (cols 1-5) to the full run on both sides, with 18/27 relabels; with
  no flags the output equals the running binary's.
- Launched 2026-10-30 00:51: 2 shards per side, `MEM=12G capped.sh /usr/bin/time -v`
  with the same flags (coord-notes/natlit-s7/shards/launch.sh).  Ranges: base
  13300:100343, natlit 12400:100339, chunks of 500.  The original runs (R0) are
  stopped by shards/kill-r0.sh at 13500 / 12600 check rows (200 rows overlap
  with chunk 0, for verification).
- Self-driving state (2026-10-30 00:56).  Detached watchers
  (coord-notes/natlit-s7/shards/watchers.sh): kill-r0.sh stops R0 at 13500
  (base) / 12600 (natlit) check rows.  third.sh then starts shard 3 per side
  if at least 30 GB are available; it logs to shards/kill-r0.log.
  Progress: `shards/status.sh`.
  Also: fix1 (af8dcd569) checker ACCEPTs rank_eq_f.ndjson (copy
  coord-notes/natlit-s7/checker-fix1.exe; base ACCEPT, natlit REJECT).
- Resume recipe once no `shard.exe --survey` process remains.  For each side:
  `shard-merge.py --full R0.tsv --cut <R0 check rows> --n <100343|100339>
   --shard S-1.tsv S-1.refs --shard S-2.tsv S-2.refs [--shard S-3.tsv S-3.refs]
   > coord-notes/natlit-s7/merged-S.tsv`.
  Then `survey-diff.py merged-base.tsv merged-natlit.tsv --base-err ... --new-err ...`
  (peak RSS = max over the R0 and shard err logs).  Then write
  natlit-plan/REPORT-proto-cslib.md.

## Fix: ctor-of-literal in translator whnf (branch natlit-fix-ctorlit off 398f66228, 2026-10-29)

- **Root cause (S7 regression).** The importer's weak-head evaluation
  (LeanTranslate.v `step_whnf`, the `CWhnf` call) iota-reduced only on a
  `tConstruct` head.  It had no literal-to-constructor step (Lean's
  `toCtorIfLit` in `inductive_reduce_rec`, Rocq's `nat_lit_to_constructor`),
  so a fixpoint or case on a `tNat` scrutinee was stuck.  In
  `Batteries.BinomialHeap.Imp.HeapNode.WF.rank_eq._f` the type of a
  projection's scrutinee is a `Nat.rec` on the literal `1`, and the
  projection's structure was not found ("projection scrutinee is not an
  inductive").
- **Sites changed.**
  - template-rocq AstUtils.v: `nat_construct_view` moved here from
    TemplateConversionPartial.v (same body), so the checker and the
    importer share it.  TemplateConversionPartial's `nat_decompose_app`
    uses it unchanged (AstUtils is imported there).
  - LeanTranslate.v: new `deapp_ctor` (a `tNat` read through
    `AstUtils.nat_construct_view`, otherwise `deapp`).  It is used in
    `step_whnf` for the tFix branch (recursive argument) and the tCase
    branch (scrutinee), the two places where Lean's whnf applies
    `toCtorIfLit`.
  - Not changed, following Lean:
    - The tProj branch of `step_whnf`: Lean's `reduce_proj` converts only
      string literals, and a Nat literal is not a structure.
    - The Quot.lift/Quot.ind branch, which tests for `Quot.mk`.
    - The `deapp … tInd` tests in infer, annotate and build_ctor: these
      are type heads.
  - LeanTranslateRun.v: no change.  `tr` has no whnf of its own, and the
    generic `owp_whnf_*` proofs (destruct on the match) go through.
- **Admits: none added.** PROTO-ADMIT total stays 44.
- **Fixture.** `natlit_ctorlit_proj` (crafted, appended to the manifest,
  `0 ACCEPT`; generator coord-notes/natlit-fix1/gen_ctorlit.py, which
  reuses natlit-s6a's generator):
  - It defines `F n := Nat.rec.{2} (fun _ => Type) Box (fun _ _ => Box) n`
    and the projections `get0 : F 0 → Nat`, `get1 : F 1 → Nat` (`b.1`).
  - It also has `mk1 : F 1 := Box.mk 7` and the theorem `get1 mk1 = 7`.
  - Before the fix: REJECT "projection scrutinee is not an inductive"
    (frozen natlit-s7 checker-natlit.exe; checker-base.exe ACCEPTs).
    After the fix: ACCEPT.
- **Slices.**
  - coord-notes/natlit-s7/rank_eq_f.ndjson (51 declarations).
    - Before: plain REJECT; survey 1 import reject.
    - After: plain ACCEPT; survey 51 import ok, 91 check ok.
  - The 4 dependents are not in that slice.  coord-notes/natlit-fix1/rank_eq_deps.ndjson
    (87 declarations) is sliced on rank_eq, WF.toHeap, WF.toHeap.go and WF.toHeap.go._f.
    - Before: survey 1 reject, 4 dep-missing (exactly the S7 set).
    - After: plain ACCEPT; survey 87 import ok, 143 check ok, the same as the baseline binary.
- **Build and tests.** `make -k -j3 all template-rocq pipeline` is green (capped, plazy-dev, from scratch).
  `make -C pipeline test`: 0 failures (natlit_tests 702435 checks, run_tests.sh, streaming differential with 333 cases).
  There are 31 skips: the 30 known ones, plus the `--back` skip of the new literal fixture (no tNat read-back).

## S8 (op-body equation verifier, diagnostic, 2026-10-29)

Branch natlit-s8 off natlit-proto-exec 398f66228.  This step is non-gating and
droppable.  It never changes a verdict: the verifier runs after the check phase
on the accepted declarations and only prints.
- `safechecker/theories/TemplateDirectNatOps.v` (new, plain definitions, no
  lemmas): `nat_role_equations` holds the PLAN-natlit-v2 §2.7.3 equation sets
  (AuxPred, add, sub, mul, pow, shiftLeft, beq, ble) over
  `nat_eqn_ctx = [y : Nat; x : Nat]`.  `direct_nat_op_verify univs retro decls kn
  role : partial nat_op_verdict` checks each equation with
  `infer_template_backend_conversion` (the direct conversion).  The universes
  are `template_prepared_universes_nat` with natops minus `(kn, role)`, so the
  hook is disabled for the op under test (no circularity), while dependencies
  stay hooked: their hook fires only on two literals, and otherwise they
  δ-unfold.  Dependencies (add for mul, AuxPred for sub, mul for pow and
  shiftLeft) are any constant tagged with that role; each candidate is tried.
  Verdicts: `NOVerified | NOUnverified reason | NONoEquations`.  The reason
  names the first failing equation, e.g. "add x (S y): not convertible".
  Phases B and C (div, mod, gcd, land, lor, xor, shiftRight) report
  no-equations.
- Driver.v `survey_verify_op` (Survey section, extracted via Inputs.v).
- survey.ml / main.ml: `checker.exe --verify-ops FILE` reuses the survey's
  import and check phases quietly, then prints one TSV line per tagged op in
  dependency order, `role  name  verified|unverified(reason)|no-equations|
  declined(timeout|heap cap|...)  ms`.  The per-op timeout is `--timeout`.  An
  op that is not accepted by the check phase is reported as
  `unverified(not accepted by the check phase)`.  `--survey` adds a
  `verify-ops: …` summary line after the trust line.
- Fixtures (coord-notes/natlit-s8/fixtures.txt):
  - natlit_add: verified (honest Nat.rec body).
  - natlit_wrong_body and natlit_add_indirect: unverified(add x (S y)).
  - natlit_beq: unverified(beq 0 (S y)).
  - natlit_ops_all: pred verified; add, sub, mul, pow, shiftLeft, beq and ble
    unverified (placeholder bodies); the other 7 no-equations.
  - overcap_pow: pow and shiftLeft unverified(no constant tagged mul).
  - bogus_op_axiom and bogus_op_type: unverified(not accepted by the check
    phase).
- CSLib slice (coord-notes/natlit-s8/cslib-natops.ndjson, 350 declarations,
  built with natlit-s7/tools/slice.py with Nat.pred and the 14 ops as targets):
  all 350 declarations ok in --survey.  **pred, add, sub, mul, pow, shiftLeft,
  beq and ble are verified (1–3 ms each)**, and the 7 ops without equations
  report no-equations.  0 unverified, 0 declined.
- **Open question (§4) answered: yes.**  The direct conversion decides CSLib's
  brecOn-compiled bodies (`Nat.add := … Nat.add._f … Nat.brecOn`, likewise for
  sub, mul, pow, shiftLeft, beq and ble) with no checker change: no fuel and no
  change to the unfolding policy.  It needs the stuck-fix projection and PProd
  eta that the plan worried about, and they already work.
- `make -C pipeline test`: failures 0, streaming differential PASS.  No
  run_tests.sh case was added for --verify-ops (that file is not owned here).

## S8b probes (EQUATIONS-7ops v1.0 §4 and v1.1 R1–R6, diagnostic, 2026-10-29/30)

Code: `safechecker/theories/TemplateDirectNatProbes.v` (plain definitions,
HOAS-style builders over de Bruijn levels, real CSLib constants at explicit
instances).  Entry point `checker.exe --probe-conv [--timeout S] INPUT`
(Driver `survey_probe_line`, survey.ml loop; one line per probe: label,
yes/no/no-answer stage, node sizes of both sides, whnf heads, ms).  Input:
`coord-notes/natlit-s8/cslib-natops.ndjson`.  Outputs:
`coord-notes/natlit-s8b/probes-v3.txt` (final), v1/v2 superseded.
Each probe decides typed sides with `infer_template_backend_conversion`
(both sides inferred, types compared, then terms), the op's own hook removed.

| probe | result |
|---|---|
| R1 universe instances (dite [1], fix/fix.go [1,1], casesOn [1,1,1], PSigma.mk [1,1], Eq [1], ite [1], Bool.rec [1], bne@1 []) | match the importer's |
| R1+R5 `dite (0<0) (decLt 0 0) 1 0 ≡ 0`, `dite (0<S y) …≡ 1`, DI1, DI2 | yes |
| v1.1 R1 dite on a literal / R6 `Decidable.rec` ι isTrue, isFalse, on `decLt 0 0` | yes |
| R5 relevance: `Decidable.rec` body tCase `ci_relevance` | Relevant |
| R3 / v1.1 R2 `PSigma.casesOn ⟨1,2⟩`, `⟨x,y⟩`, `PSigma.rec M f ⟨a,b⟩ ≡ f a b` | yes |
| R2 / v1.1 R3 WG1 `fix.go (S k)` step (Nat.rec on S k) | yes |
| R4 / v1.1 R4 ζ of the 5 lets of `bitwise._unary` | yes |
| v1.1 R5 Bool.and η `bitwise Bool.and ≡ bitwise (λ a b. Bool.rec _ ff b a)` | yes |
| BREC ff / tt ι | yes |

Spot checks (sizes = every term node incl. binder types and motives):
D2 yes 6/15 (31 ms); G1 v1.0 yes 9/46, v1.1 yes 9/163 (11 ms);
GC1 v1.0 yes 4/286, v1.1 yes 4/555 (64 ms); B1 v1.0 yes 5/760,
v1.1 yes 5/3329 (2.5 s); land/lor v1.1 yes 4/16; xor v1.1 yes 4/143.
Negative controls decided `no`: G1 with else-branch 1; `gcd x y ≡ gcd y x`.

- Against the doc: node sizes are well above v1.1's estimates (GC1 ≈190,
  B1 ≈320, G1 ≈75); the δ-normal spelling repeats RECTY/motives in every
  binder type.  B1 v1.1 is 4.4× its v1.0 spelling and costs 2.5 s.
- A G1 "no answer" seen in earlier runs was a probe bug (`Nat.le` built as
  a constant instead of the inductive), not the engine: with `Nat.le` as
  `tInd`, every G1 variant is decided.  An undefined constant in a binder
  type makes `split_compare` return None (TemplateConversionTwoContexts.v
  `arguments`, the non-product head case), which the probe reports as
  "no answer".
- `make -C pipeline test`: failures 0, streaming differential PASS.

## S8b

Spec: natlit-plan/EQUATIONS-7ops.md v1.1 variant I (+ v1.2 integrator notes). Diagnostic only: the verifier never changes a verdict.

### Day 1: div, mod, shiftRight

- **Code.** `safechecker/theories/TemplateDirectNatOps.v`.
  - `Module NatTerms` holds the HOAS/δ-normal builders, moved from `TemplateDirectNatProbes.v`. Probes now `Import NatTerms`.
  - `nat_erole` (8 E-roles), `nat_eqn` (`NEq` | `NTele`, where a telescope equation builds its context from the worker's `cst_type` with `fuel := S k`; the context declines "type shape" unless the fuel binder is syntactically `Nat`).
  - The equation tables are plain definitions: `nat_role_eqns`, `nat_erole_eqns`.
  - Role lookup by name over the checked decls (`resolve_name`):
    - Op deps go by tag, other constants by Lean name; the exact name or a `_private.<file>.0.<name>` copy matches.
    - 0 candidates → `declined(no constant tagged X)`; ≥2 → `declined(two candidates for X)`.
  - `NODeclined` verdict added.
- **Typed-sides conjunct.** Before conversion, each equation's context and both sides go through the checker's own typing (`direct_context` + `template_direct_infer_terms`). The conversion request alone synthesises types without checking application arguments, so `natlit_bogus_thm` passed until this was added.
- **Plumbing.**
  - `Driver.survey_verify_erole`, extracted in `Inputs.v`.
  - `survey.ml` prints the S8 ops, then the E-role lines needed by the tagged ops, then the S8b ops.
- **Slice** (`coord-notes/natlit-s8/cslib-natops.ndjson`, wall ms, whole `--verify-ops` run ~7 s including load):

  | role | verdict | ms |
  |---|---|---|
  | AuxDivGo | verified | 38 |
  | AuxModCore | verified | 21 |
  | AuxModCoreGo | verified | 33 |
  | AuxDecidableRec | verified | 3 |
  | AuxBoolRec | verified | 2 |
  | div | verified | 32 |
  | mod | verified | 52 |
  | shiftRight | verified | 58 |

- **Negative fixtures.**
  - They are generated by `coord-notes/natlit-s8b/fixtures/gen_s8b_fixtures.py` (patcher `ndpatch.py`, re-sliced). Each is about 730 KB, so they stay in coord-notes and are not added to pipeline/tests. Output is in `coord-notes/natlit-s8b/work/fixtures-day1.txt`.
  - div_fuel_x → div `unverified(D2 …: not convertible)`
  - divgo_swapped → AuxDivGo `unverified(G1 …: not convertible)`
  - mod_ite_swapped → mod `unverified(M3 …: not convertible)`
  - decle_true → mod `unverified(M3 …: not convertible)`
  - div_missing_go → AuxDivGo/div `declined(no constant tagged AuxDivGo)`
  - nrole_missing → `declined(no constant tagged ["Nat","lt_succ_self"]@0)`
  - bogus_thm → div `unverified(D2 …: ill-typed)` and AuxModCore `unverified(MC2 …: ill-typed)`
  - two_candidates → `declined(two candidates for AuxDivGo)`. The spec §4.4 expected `verified`; the task brief asked for declining. The brief was followed; see the report.
- `make -C pipeline test`: 0 failures.

### Day 2: gcd, land, lor, xor

- **Tables.**
  - AuxWfFixGo: WG1, telescope context of `fix.go`'s type at `.{1,1}`, fuel index 4.
  - AuxPSigmaRec: PREC ι.
  - AuxBitwise: B1.
  - gcd: GC1.
  - land/lor/xor: the op equations `op x y ≡ bitwise (λ a b. …) x y`.
  - The builders are the S8b-probe ones (`probe_WG1`, `probe_GC1_v11`, `probe_B1_v11`, `probe_bitop`, `probe_PREC`).
- **B1 spelling fix (v1.2 note [Low], binding).** In `BF`, the proof argument of `bitwise._unary._proof_1 n m h` is the binder of the `¬ n = 0` branch, whose type is `Π n m, ¬ n = 0 → …`. The v1.1 builder passed the `¬ m = 0` binder. The R-probe conversion did not see this (the proof slot is SProp), but the typed-sides check did: `B1: ill-typed`. After the fix B1 is verified. No spec equation failed.
- **Slice** (whole run 11.4 s wall including load and check; RSS 63 MB; output in `coord-notes/natlit-s8b/cslib-verify.txt`): 23 verified, 0 unverified, 0 declined.

  | role | ms |
  |---|---|
  | AuxWfFixGo | 6 |
  | AuxPSigmaRec | 6 |
  | AuxBitwise (B1) | 3770 |
  | gcd | 197 |
  | land | 52 |
  | lor | 50 |
  | xor | 100 |

  Day-1 timings are unchanged (div 30, mod 49, shiftRight 59, AuxDivGo 39, AuxModCore 21, AuxModCoreGo 33). The verify time for the environment sums to about 4.4 s, below the 5 s threshold. B1 alone takes 3.8 s (the probe took 2.5 s; the typing pass adds the rest). Not optimised.
- **Negative fixtures, day 2** (`gen_s8b_fixtures.py … day2`; output in `coord-notes/natlit-s8b/work/fixtures-day2.txt`):
  - lor_as_land (the `Nat.lor` declaration under the name `Nat.land`, hence tagged RoleLand) → land `unverified(land x y: not convertible)`.
  - bitwise_bits_swapped (in `Nat.bitwise._unary`, the `dite` branch bodies `R+R` and `R+R+1` exchanged) → AuxBitwise `unverified(B1 …: not convertible)`.
  - eager_id → gcd `unverified(GC1 …: not convertible)`.
    - Construction: `gcd._unary` is built on a copy `WellFounded.Nat.fix_id` whose `eager` is `λ n. n` (β-reduced), with `_proof_2` replaced by an axiom of the matching type.
    - Setting `WellFounded.Nat.eager := λ n. n` directly does not work: it makes the checker reject `fix._proof_2` and everything above it.
  - gcd_swapped_pair (`rec ⟨m, n % m⟩`; the decreasing proof is an axiom of the swapped type, so the declaration still checks) → gcd `unverified(GC1 …: not convertible)`.
  - fixgo_no_step (`fix.go`'s step is `λ k ih x hf. bogus α M x`) → AuxWfFixGo `unverified(WG1 …: not convertible)`.
  - psigma_missing → AuxPSigmaRec, gcd and AuxBitwise `declined(no constant tagged ["PSigma"]@0)`.
    - A recursor cannot be renamed or dropped on its own (the importer rejects it with "misnamed recursor for PSigma"), so the whole `PSigma` family is renamed.
    - The first missing name reported is the N-role `PSigma` itself.
  - The day-1 fixtures were re-run with this build and give the same results.
- `make -C pipeline test`: 0 failures.

## Merge fix1 + S8/S8b (exec branch, 2026-10-30)

- **Merges.** `natlit-fix-ctorlit` (af8dcd569) → c1929b445, then `natlit-s8`
  (d9f99c4fb) → 5f39a422d.  Both branches fork off 398f66228; since then exec
  only changed this log and `pipeline/survey-diff.py` (S7's ops/caps survey
  columns, trust line and `--natlit-stats` predate the fork).  So the code
  merged without conflicts: survey.ml has the per-row `ops`/`caps` columns and
  S8's `verify-ops:` summary line; main.ml has `--natlit-stats`,
  `--verify-ops` and `--probe-conv`.  The only conflict was this log (each
  side appended); all sections are kept in the order S7, fix1, S8, S8b probes,
  S8b.  S8's code does not use `nat_construct_view`/`nat_decompose_app`, so
  nothing needed adapting to the AstUtils.v location.
- **Build.** `make -k -j3 all template-rocq pipeline` (capped 14G, plazy-dev): green.
- **Tests.** `make -C pipeline test` (capped 12G): failures 0; natlit_tests
  702435 checks, 0 failures; streaming differential PASS (333 cases).
  31 skips, the known ones as in the fix1 section (30 + natlit_ctorlit_proj's
  `--back` skip): 24 `back`, 4 `report`, 1 `stack 1MB`, 2 `lean read`.
- **Smoke** (outputs in coord-notes/natlit-merge8/):
  - `--verify-ops` on coord-notes/natlit-s8/cslib-natops.ndjson: 23 lines, all
    `verified` (AuxBitwise 4.8 s under concurrent load, gcd 254 ms, the rest ≤ 134 ms).
  - `--verify-ops` natlit_add: add verified; natlit_wrong_body:
    add `unverified(add x (S y): not convertible)`.
  - `--natlit-stats` natlit_add_indirect: ACCEPT, op_hits=3 cap_hits=0;
    natlit_overcap_pow: DECLINED (exit 2), op_hits=0 cap_hits=1.
  - natlit_ctorlit_proj: ACCEPT.
  - `--probe-conv` on the CSLib slice: 69 lines, 45 yes, the 2 NEG controls
    `no`, the same as coord-notes/natlit-s8b/probes-v3.txt.
- **Admits.** PROTO-ADMIT 44 (each a whole-lemma `Admitted.`), unchanged;
  TemplateDirectNatOps.v and TemplateDirectNatProbes.v have no admits.
- 01:55: available memory fell to 16 GB (another agent's rocqworker at 20 GB).
  The natlit R0 was stopped by hand at **11165** check rows (exit 143; its
  `time -v` block is in natlit-nonested.err).  third.sh now (a) starts
  **natlit-3 = gap shard 11165:12400** (claims natlit-gap-claims, prefix
  natlit-prefix-gap.tsv = R0's TSV) once at least 30 GB are available, and (b)
  starts base-3 after the base R0 stops (13500).  Merge for natlit:
  `--cut 11165`, shards natlit-1/2/3.
- 02:33: the base R0 was stopped at 13502 check rows.  The **check list depends on the
  import verdicts**: base-1/2 timed out `Cslib.Logic.CLL.Proof.IsMLL.eq_def`
  at import (29.7 s in R0; eq_7 then dep-missing), so their check list has
  100340 entries, against 100343 in R0.  The IsMLL entries come after R0's last
  check row, so R0[0,13500) and the shard indices agree.  Base merge:
  `--imports base-1.tsv --n 100340`.  The natlit shards have the same import
  verdicts as the natlit R0.  shards/guard.sh compares the import verdicts of
  base-3 and natlit-3 with shard 1 before they claim anything, and stops them
  on a difference.  shard-merge.py now has `--imports` and a name-alignment
  check (overlap and duplicate rows).  Re-tested on shtest: identical.
- 03:58 rates: the shard check phase does 2.5–3.7 s/row in the 12k–15k region,
  about 12–20 rows/min per process; timeouts are 25–35% of shard time.
  The full remainder (~85k rows per side) would need ~40 h with 2 shards per side.
  Rows with literals: 22% of rows, ~50% of time (R0), so restricting to them
  would not save enough.  base-3 was stopped by guard.sh (37 import verdicts
  differ from base-1, e.g. CLL.CutFreeProof ok vs dep-missing: import timing);
  it had claimed nothing.  natlit-3 (gap 11165:12400) finished, 1235 rows.
- **Systematic sample from chunk 8 on (decided 03:59).** On both sides, chunks
  j >= 8 with j % 4 != 0 are pre-claimed (empty dirs with a SKIPPED-sample
  marker), so the shards check chunks 0–7 and then every 4th chunk.  That is
  about 23k of the remaining ~87k rows per side, the same chunk indices on both
  sides (index lists differ by a few rows, so a sampled chunk's boundary can
  shift by a few rows between the sides; the diff joins on (name, kind)).
  Inside a sampled chunk, skipped declarations count as checked (as in the
  replay), so a dependent of a declaration that fails in a skipped chunk is
  checked rather than reported dep-missing, on both sides alike.  Reversible
  (rmdir) until a shard reaches the chunk.  Launched base-4 and natlit-4
  (guarded) at 03:59.
- Coordinator (04:0x): the 1-in-4 sample is accepted, keep the pre-claims.
  Report conditions: put the sampling design up front; give extrapolated counts
  with intervals for any category under ~50 sampled rows; mark ok->reject and
  ok->timeout "unknown outside the sample"; report the import phase in full;
  keep timeout flips separate from verdict changes.  Afterwards, run a fill-in
  of the skipped chunks and add a "full-run addendum".
- **Fill-in recipe (skipped chunks), for whoever is around.**  Wait until no
  `shard.exe --survey` process remains.  Then, in coord-notes/natlit-s7/shards:
  1. Free the skipped chunks, both sides:
     `for s in base natlit; do for d in $s-claims/*/SKIPPED-sample; do rm "$d"; rmdir "$(dirname "$d")"; done; done`
     A new claimer tries j = 0, 1, ... and takes the first chunk dir it can
     mkdir, so it takes exactly the freed chunks.
  2. Per side, if at least 30 GB are available, start up to 3 claimers with new
     K values (never reuse a K: tsv/refs/err are per K), each guarded:
     `setsid nohup ./launch.sh base 5 13300:100343 >/dev/null 2>&1 </dev/null &`
     `setsid nohup ./guard.sh base 5 >/dev/null 2>&1 </dev/null &`
     and likewise `natlit 5 12400:100339`, then K = 6, 7 ...
     guard.sh SIGTERMs a claimer whose import verdicts differ from shard 1's
     (logged in kill-r0.log with the chunks it claimed: free those again).
  3. Check `./status.sh` and kill-r0.log.  When every chunk dir has a row in some
     shard, merge with every shard of the side.  Base:
     `python3 ../tools/shard-merge.py --full <R0 base TSV> --cut 13500 --n 100340
      --imports base-1.tsv --shard base-1.tsv base-1.refs --shard base-2.tsv base-2.refs ...`
     Natlit: `--full <R0 natlit TSV> --cut 11165 --n 100339`, shards natlit-1..N.
     Expect "missing check indices: 0" and "name alignment: 0 misaligned".
  4. Run `pipeline/survey-diff.py merged-base.tsv merged-natlit.tsv`, then add
     the "full-run addendum" to natlit-plan/REPORT-proto-cslib.md.

### S7 close-out (2026-10-30)

- The user stopped the CSLib runs (all shards and watchers killed at 08:34 by the integrator). The fill-in plan is dropped.
- **Merge** (coord-notes/natlit-s7, tools/shard-merge.py):
  - Base: R0 cut at 13300 + base-1/2/4, `--n 100340 --imports base-1.tsv`. 158 relabels, 2 anomalies.
  - Natlit: R0 cut at 11165 + natlit-1..4, `--n 100339`. 139 relabels, 4 anomalies.
- **Paired range** (tools/pair.py): check indices 0–16899 on both sides, 16,900 rows. The sampled chunks do not pair because the grids start at 13300 vs 12400.
- **Import phase** (R0 vs R0, full):
  - Transitions: ok→reject 1 (rank_eq._f), ok→dep-missing 5, ok→timeout 1 (eq_def, near 30 s), timeout→ok 1 (UInt16.ofNat_mod_size, 15 ms), dep-missing→ok 3.
  - Summed time ×0.69.
- **Check phase, paired:**
  - Transitions: ok→reject 0, ok→timeout 83, timeout→ok 106 (52 of them under 5 s, real literal wins), ok→dep-missing 124, dep-missing→ok 171. All dep flips trace to timeout-flip roots (tools/paired-analysis.py).
  - The 7 ok→timeout rows with a base time under 5 s were re-checked on closure slices (reg/). They are equal and take 35–180 ms, so this is noise.
  - Time: ok/ok ×1.01 overall, ×0.77 on rows with literals.
  - 0 cap hits; 4300 op hits on 628 rows.
- **Fix1** (af8dcd569) ACCEPTs the rank_eq_f slice. It is not merged here.
- **Report.** The harness refused to let the subagent write natlit-plan/REPORT-proto-cslib.md (no report files from subagents). The full text went to the coordinator in the handback. The data is in coord-notes/natlit-s7/{diff-paired.txt, paired-analysis.txt, imp-diff.txt}.

## Nested upstream merge (natlit-proto-nested, 2026-10-30)

- Branch `natlit-proto-nested` (worktree Rocq4All-natlit-nested), from
  natlit-proto-exec 13e9ed2ff, `git merge` of origin/fully-annotated-syntax
  58ff68607 (71 commits: nested inductives, nested positivity, import/arena
  pipeline, partial nested positivity in the env checker, Lean nested
  eliminators as checked definitions).  Merge commit 338087610.  Proved line
  rebased separately: `natlit-nested` (WP1/WP2 on 58ff68607, no admits).
- Conflicts (4): safechecker/_RocqProject.in (union), TemplateDirectKernel
  Completeness.v (PROTO-ADMITs kept, upstream's `ordinary` parameter added),
  pipeline/Inputs.v (natlit + nested_* test envs; upstream extraction line +
  survey/NatLit names), pipeline/main.ml (trust line, survey; upstream's
  partial `execute`).
- Leaf adaptations: tNat arms in the new upstream term matches (atoms, ind
  not renamed); `cst_nat_op := None` in new constant bodies (LeanTranslate
  nested recursors, nested positivity tests), copied in the native
  reification; nat-op tables threaded through the typed nested reader and
  the nested inductive proofs (`*_nat_ops_translated` next to upstream's
  quot-names rewrites); lemma `retroknowledge_wellformed_univs` for the
  two-field RetroknowledgeWellformed; TemplateNestedKernelView gets the
  `natlit_registered_shapeb` branch (proved).
- Importer: step_whnf unchanged upstream; its tFix/tCase arms already use
  `deapp_ctor`/`nat_construct_view`, and the nested recursors are built as
  tFix/tCase, so they iota-reduce on literals at the same points.  Nested
  helpers' wildcards (nested_replace/nested_occurs) are correct for tNat.
- Survey: `survey_import_one` uses `step_nested` (as import_step);
  `survey_check_one` uses `TemplateNestedInductiveCheck.nested_inductive`
  (main path's check), so survey rows now see nested positivity.
- PROTO-ADMIT 44 -> 47 (all S2, as their direct counterparts):
  `nested_kernel_declaration_sound` (TemplateNestedKernelEnvironment),
  `nested_kernel_declaration_execution_complete` and
  `nested_kernel_declarations_execution_complete` (TemplateNestedKernel
  Execution): the inductive branch needs `natlit_decl_wellformed` of the
  head / the cons step needs `natlit_wellformed` of the prefix, which the
  unstaged retroknowledge does not give.
- Build: green, `make -k -j2 all template-rocq pipeline` under 24G.  Needs
  `ulimit -s unlimited` (upstream TemplateNestedPositivityNativeTraces.v
  overflows an 8 MB stack) and -j2 (the PCUICNativeTypingConversion*Tests
  take 6-9 GB each; -j4 hit 24G).
- Tests: `make -C pipeline test` 0 failures, 31 skips (all literal, as
  before; no new skips); natlit_tests 702435 checks, 0 failures; nested_*
  and lean_NestedPipeline(_forced) pass; tools/test-nested-positivity.py
  all PASS.  `--verify-ops` cslib-natops: 23 verified.  Timing on
  cslib-natops unchanged vs exec (8.6 s vs 9.2 s check, 13.7 s vs 13.5 s
  verify-ops).
- Nested+literal smoke: coord-notes/natlit-nested/mech-nested.ndjson (29
  decls, streaming slicer tools/slice_stream.py; Cslib.Languages.Mech.Expr,
  numNested 1, its recursor via _sizeOf_1/below, and `Expr.var.sizeOf_spec`
  with natVal 1): ACCEPT (also `--lean`); natlit-nested (upstream + WP1/WP2)
  gives the same verdict.

## Survey shard and profiling tooling (natlit-proto-nested, 2026-10-30)

- `git merge natlit-prof` (647cbf2ed). That branch is natlit-exec-shard
  (4d32ee195) merged on 13e9ed2ff, so this brings both:
  - `--check-range A:B`, `--check-claim DIR:K`, `--check-prefix FILE`,
    `--check-refs FILE` (sharded check phase, natlit S7);
  - `--check-only FILE` (check only the listed names, replay the rest);
  - `NATLIT_PERF_CTL` (perf --control around each checked target);
  - `NATLIT_NOSHARE` (skip the survey's hash-consing).
  All of these are survey-only, and none changes a verdict. The
  merge-base is 13e9ed2ff, and survey.ml is unchanged on the nested side,
  so the merge is clean. Only pipeline/main.ml and pipeline/survey.ml
  change.
- Replay (`assume_one`) types no constant. It falls back to
  `Driver.survey_check_one` for everything else, which on this branch
  runs `nested_inductive`, so replayed inductives see nested positivity.
- The counter patch is not tracked. It lives in coord-notes/natlit-prof/
  scripts/counters.patch. M0's full counter diff (with NATLIT_LMEMO and
  NATLIT_ONLY_STRIP) is coord-notes/natlit-speed/M0/scripts/cnt3-full.patch.
  The untracked copy is pipeline/_build_cnt3, built with
  M0/scripts/build-cnt3-nested.sh.
- Build: green (`make -k -j2 all template-rocq pipeline`, 24G).
  `make -C pipeline test`: 0 failures, 31 skips (unchanged).
- Same output without the new flags: the survey TSV with the ms column
  dropped, and the main verdict, are byte-equal between the pre-merge
  checker.exe (5aa3982b4) and the new one. Checked on
  natlit-nested/mech-nested.ndjson (77 rows, ACCEPT) and on M0 slice
  m0a/A097 (292 rows).
