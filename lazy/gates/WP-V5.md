# WP-V5 packet: completeness and fuel consistency of the value driver (status 2026-10-21)

Branch `lv-V5` (from `lv-V4` @ 8e9d44352). Spec merged up to v6.12 (433b0d2ec v6.10: `whnf_fix`, and `unfold1_rigid` with an independent whnf fuel; 180ef1f16 v6.11: universe `value_u`; f3d667b86 v6.12: `vo_fix`). The port to v6.12 is 6d340b4bd, and 2669bcfcb then makes every `HFix` head plain, which lifts that v6.12 candidate's completeness loss. The design decisions D1–D7 are in VALUE_PLAN.md ("WP-V5 design decisions"); they were taken without Fable and are to be reviewed.

## 1. Driver changes (soundness re-proved, `make lazy` green)

| commit | change |
|---|---|
| 052f7681c | `veqwhnf`: three-valued `unfold1` (stepped / rigid / unknown), with unknown answering `None`. Flex against rigid now takes one δ step and then re-dispatches (the kernel's `unfold_ref_with_args` + `eqappr`); a rigid flex side answers `Some false`. `vfinal` is removed. `vcompare` answers `None` at an `HCase` type. |
| e6ced28de | `vplain` excludes `FCase` frames on non-Relevant inductives and `HFix` heads applied up to their recursive index (helper A: `fr_case` has no relevance premise; `ho_fix`+`fr_app` hide the recursive argument). |
| 7c500427b | `vplain` excludes `FApp []`; `vcompare` answers `None` at a non-plain reduced type, which subsumes D5 (helper B: wrong rejections through an empty frame, and through η skipped at a non-plain type). |
| d8ac37304 | `vplain`/`vreject`: a rejection stands only on plain views. `vneutral`'s mismatched heads answer `Some false`. `vframes`' spines of different lengths and frames of different kinds answer `Some false`. |

**Bug fixed (D1): a wrong rejection that V4's acceptance-only soundness could not catch.**
- V4's `veqwhnf` treated `unfold1 = None` (fuel exhausted) as rigid.
- Minimal input: `c := 0`, `d := 0`, and the problem `c ≡ d : nat` at a fuel where `unfold1` answers `None` on both. V4 reached `vneutral` on `HConst c` against `HConst d` and answered `Some false`.
- The same bug occurred in V4's `vfinal`. It reduced the flex side at δ on without the singleton step and then compared heads, so a singleton-reducible irrelevant case was rejected against its reduct.

Deviations from the kernel:
- `vreject` (D3) rejects only on plain views: no `HCase` head, no `FFix` frame and no `FCase` frame without stored indices. Everywhere else it answers `None`.
- The `HCase`-type LIMIT (D5).

## 2. LIMITs (answer `None`: sound, incomplete; not rejections)
- `FFix` frames (V4).
- C4 lets (V4):
  - let-bound `ind_params`, `ind_indices` or `cstr_args` in the singleton step, the case heads and the case frames;
  - let-bearing case views;
  - let-bearing plugged `FCase` frames.
- `pinvert = None` cases (V4).
- New (D3): no rejection on a view with an `HCase` head (including V4's own `vcase_step` rejections on two stuck irrelevant cases), or with an `FFix` or `FCase None` frame.
- New (D5, 7c500427b): `vcompare` at a type whose δ-on weak head has a non-plain view.

## 3. Theorems (`lazy/theories/ValueDriverComplete.v`)
- `template_direct_rejection_sound_value oracle fuel (sorted) (left) (right) (computed : value_compare declarations universes oracle fuel (trans_local Γ) (trans A) s (trans t) (trans u) = Some false) : ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False`. This discharges `rejections` of `template_direct_verdict_value`.
- `template_direct_certified_agreement_value` (the statement of E1's `template_direct_certified_agreement_engine`).
- `template_direct_fuel_consistent_value` (the statement of `template_direct_fuel_consistent_engine`). It is a corollary of the two above, not of the mono clauses.

**Print Assumptions**, diffed against E1's `template_direct_certified_agreement_engine`:
- E1's 36 assumptions;
- plus the `L` fields of `template_direct_verdict_value`;
- plus `whnf_fix` and `unfold1_rigid` (v6.10).

`DeepNormalizationIn` is the Section argument `hNorm`, as in E1. `unfold1_progress` and `load_total` are not used: a rejection needs no progress, and `None` is never a rejection.

**No hypotheses remain** (f0ab78b8c).
- Part B's walks invariant is discharged by `ValueDriverCompleteC3.walks_invariant_holds`.
- The diff was checked with `Print Assumptions` on `Declare Module L0 : VALUE_ENGINE`: E1's set minus ours is empty. Ours minus E1's is exactly the 38 `L0` fields `apply apply_holds closure_enter_holds closure_subst_holds ctx_ok ctx_ok_load ctx_ok_push decode fast fast_decode fresh fresh_holds head holds holds_clos holds_conv_ctx holds_ctx holds_lift holds_means inject inject_holds load load_holds plug plug_holds plug_prefix_holds prog unfold1 unfold1_holds unfold1_rigid value view view_holds view_means whnf whnf_fix whnf_holds whnf_idem`.
- The three theorems have equal sets.

## 4. Files
- `ValueDriverCompleteA.v`:
  - `settle`, `settle_view`, `settle_rigid`: on a plain view with a non-flex head, or a rigid one, the held term is `PCUICDeepNormal.whnf`, resp. an opaque `whne`;
  - the sublemmas `irr_case_head`, `whne_s_whne`, `whnf_s_whnf`, `view_plain`, `view_rigid_whne`.
- `ValueDriverCompleteA2.v`: `plain_heads_agree`, i.e. convertible whnf terms at a positive type with plain views have agreeing heads (`vheads_agree`). Its parts: `term_heads_agree`, `neutral_bottoms`, `view_bottom`.
- `ValueDriverCompleteB.v`: the level facts `lc_*` and their steps for `vcompare`, `vtypes`, `veqappr`, `veqwhnf`, `vrigid` and `vneutral`, then `vcomplete_all`.
- `ValueDriverCompleteC.v`, `C2.v`, `C3.v`: the walks `vtelescope`, `vargs`, `vframes` (application, projection and case frames, `vcase_frame`/`vbranches`) and `vblock`, i.e. `walks n := lc_telescope n /\ lc_args n /\ lc_frames n /\ lc_block n`, with `walks_step`.
  - `fagree_match` pairs the two spines frame by frame from `declarative_neutral_agree`, re-applying `comparison_neutral_injectivity` at case scrutinees.
  - The seven entry lemmas, and `walks_invariant_holds`.
- `ValueDriverComplete.v`: the theorems.

## 5. The four non-plain views against V3's instance (lv-V2 `ValueView.v` `vspine`, read-only)

| view made non-plain | produced by the real instance? | verdict |
|---|---|---|
| `FCase` frame on a non-Relevant inductive | No. `TAswitch` gives an `FCase` frame only when the case is not `frozen`, and an Irrelevant inductive is always frozen (`LazyFront.v:27-28,210`), so it becomes the `HCase` head. | dead branch |
| `HFix` head whose leading `FApp` arguments reach the recursive index | Yes. `TAfix r (Tpap (Tfix …) pre true)` with `fix_rel_ok = false` (the recursive argument is irrelevant, `ws_fix_irrel`) gives `(HFix …, cons_app (pre ++ r :: args) acc)`, as in well-founded recursion on an SProp `Acc`. Such neutrals are never rejected. The relevant case becomes an `FFix` frame, and `Tpap … false` (under-applied) stays below the index. | was a real completeness loss: **lifted by v6.12 + 2669bcfcb**. Proposed spec alternative: a `vo_fix` rule like `vo_ind` (`Forall2 holds vs args`, `frames_of (mkApps (tFix mfix' idx) args) K t`, and the recursive argument absent or `isSortRel … Irrelevant`), with `ho_fix` only unapplied; then `vplain_head` can accept `HFix` when its recursive argument's relevance is Irrelevant. |
| `FApp []` | No. Every `FApp` is built by `cons_app`, which drops `[]`. `Tblock`'s `cons_app (pars ++ fs)` drops it as well. | dead branch. Spec alternative: `fr_app` with `args <> []`. |
| non-plain reduced type in `vcompare` | Partly. An `HCase` type head (a frozen irrelevant case as a type) and the `HFix`-on-an-irrelevant-argument type are real but rare. The other two kinds are dead, as above. | `HCase`: design D5, inherent while the singleton step is not run at δ on, so not a spec issue. `HFix`: same v6.12 candidate as above. |

## 6. Reviewer checklist
- `grep -n "Admitted\|admit\." lazy/theories/ValueDriver*.v` is empty, and there is no `Axiom`/`Parameter` outside the spec files.
- `ValueSpec.v` changes only through merges of `lazy-value` (v6.10–v6.12, the coordinator's).
- `EngineSpec.v` and `lazy/il2` are unchanged.
- The Print Assumptions script is at the scratchpad's `v5_pa.v` (`Declare Module L0 : VALUE_ENGINE`). The sets did not change after the v6.12 port.
- Soundness is re-proved after every driver change; `template_direct_verdict_value` and `template_direct_acceptance_sound_value` are unchanged as statements.
