# WP-V5 packet: completeness and fuel consistency of the value driver (status 2026-10-21, in progress)

Branch `lv-V5` (from `lv-V4` @ 8e9d44352). Spec v6.10 is merged (433b0d2ec: `whnf_fix`, and `unfold1_rigid` with an independent whnf fuel). The design decisions D1–D7 are in VALUE_PLAN.md ("WP-V5 design decisions"); they were taken without Fable and are to be reviewed.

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

## 3. Theorems
(in progress; see §4)

## 4. Status
- `ValueDriverCompleteA.v`: the settle lemma (plain view + rigid ⇒ `PCUICDeepNormal.whnf`).
- `ValueDriverCompleteB.v`: the `lc_*` level facts, their steps, and the theorems.

## 5. The four non-plain views against V3's instance (lv-V2 `ValueView.v` `vspine`, read-only)

| view made non-plain | produced by the real instance? | verdict |
|---|---|---|
| `FCase` frame on a non-Relevant inductive | No. `TAswitch` gives an `FCase` frame only when the case is not `frozen`, and an Irrelevant inductive is always frozen (`LazyFront.v:27-28,210`), so it becomes the `HCase` head. | dead branch |
| `HFix` head whose leading `FApp` arguments reach the recursive index | Yes. `TAfix r (Tpap (Tfix …) pre true)` with `fix_rel_ok = false` (the recursive argument is irrelevant, `ws_fix_irrel`) gives `(HFix …, cons_app (pre ++ r :: args) acc)`, as in well-founded recursion on an SProp `Acc`. Such neutrals are never rejected. The relevant case becomes an `FFix` frame, and `Tpap … false` (under-applied) stays below the index. | real completeness loss: **v6.12 candidate**. Proposed spec alternative: a `vo_fix` rule like `vo_ind` (`Forall2 holds vs args`, `frames_of (mkApps (tFix mfix' idx) args) K t`, and the recursive argument absent or `isSortRel … Irrelevant`), with `ho_fix` only unapplied; then `vplain_head` can accept `HFix` when its recursive argument's relevance is Irrelevant. |
| `FApp []` | No. Every `FApp` is built by `cons_app`, which drops `[]`. `Tblock`'s `cons_app (pars ++ fs)` drops it as well. | dead branch. Spec alternative: `fr_app` with `args <> []`. |
| non-plain reduced type in `vcompare` | Partly. An `HCase` type head (a frozen irrelevant case as a type) and the `HFix`-on-an-irrelevant-argument type are real but rare. The other two kinds are dead, as above. | `HCase`: design D5, inherent while the singleton step is not run at δ on, so not a spec issue. `HFix`: same v6.12 candidate as above. |
