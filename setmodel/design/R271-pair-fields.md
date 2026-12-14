# Run 271: pair fields (prod) and container bodies after one step

Base 5ee785af6. Commits: abf29d1b6 (T1) and c2741eb6d (T1b). All tags are [m] measured, [i] inferred or [g] guessed.

## What landed

- New file `theories/Mutual/ModelPairField.v`, included by `Instance/ModelNestedShape.v`.
  - `pair_view`/`pairv` recognise an earlier block that is a non-recursive, one-constructor inductive with two Type parameters and two arguments of types `#1`/`#1`, i.e. `prod`.
  - `pair_char`/`bf_of_pair` give the semantics: `g_ind prod u w [a;b]` is the set of values `pval y1 y2 = ⟨tag 0; enc [y1;y2]⟩` with `y1 ∈ a` and `y2 ∈ b`, provided `a` and `b` are in the parameter sorts.
  - `acc_img2`/`acc_pairimg` (built from `acc_prod`) handle membership up to an X-independent side condition. Variant accessibility is uniform per parameter position.
  - `upset`/`upleb` add an upward level closure, the dual of `clos_cs`, computed by well-founded recursion with no fuel. The parameter sort check `sortokc` applies only to components that mention the block.
  - The `vb` check is structural: through tUp, then into the components of `tInd prod u [A;B]`. A component is free, a block field after at most one step (`cblkb'`, which also accepts a tUpA-wrapped container argument (`upaarg`) or a tUpA-headed application (`unhd`)), or a nested pair.
  - Containers over pairs are handled by `vc_acc`, which uses `cfb_accP` with inner `vbs` (a pair field directly, or after one `stepb` of `strip_up b`).
  - `vfield_okb := field_okb || vf0 || vf0 ∘ stepb`, then `vblock_okb`, `vblock_ctor_mono`, `vblock_small` and `nblock_parts`.
- `nested_okgb` uses `vblock_okb`. `nested_shape_gen` gains one premise (the pair semantics of earlier blocks), discharged by `discriminate` in `nested_shape_auto` and by `bf_of_pair` in `nested_shape_autoc`.

## Counts [m] (design/r271/measV-T1b.txt)

| | base | T1 | T1b |
|---|---|---|---|
| typing | 221/229 | 221/229 | 222/229 |
| convSpec0 | 655/661 | 660/661 | 661/661 |
| term | 63/63 | 63/63 | 63/63 |
| registrations | 28 | 28 | 28 |
| env_chk tyenv (s) | 66.3 (base tree, same session) | 82.5 | 87.6 |

## Remaining typing fields [m] (measV-T1b)

- `occ:app` ×4: lift_typing0 fields 1–4. These need ι of `option_default` on `j_term Cjudgment_0[…]` under a case scrutinee (a weak-head step inside `tCase`), multi-step δ (option_default, j_typ), and a `sigT` variant (`acc_sigma`). Not started.
- `case_side_conditions` (level): not investigated in this run.
- `case_branch_typing` and `convSpec0`: the container is unregistered. The convSpec0 block now passes 661/661, so T4 (registration as a container: two-family block check plus `nest_param_acc`) is the next step.

## Not done

- T2 (ι), T3 (multi-step δ with cdf as a list), T4, T5 and the sigT variant.
- The fkind_ok/acc_diag definition-side kind; registrations stay at 28.

## Deviations

- ModelNestedShape compile time is +1.3% to +3.1% over the runs (Require/Include of the larger functor). This is within the relaxed limit of about 10%.
- env_chk time is +24% (T1) and +32% (T1b) against base. [i] The block checks now get past their first previously failing field and evaluate the remaining fields; reordering the universe checks did not change the time [m].
- `stmts.py` reports `blk` and `pair_view` as CHANGED. Both are name collisions with test-file definitions; those definitions are unchanged.

## Long tests and native line

- Long tests (`rm -f tests-long/*.vo; make -j8 long-test-typing long-test-cs`, o=120): exit 0, 1926 s [m]. Log: `design/r271/long.txt`.
- Native r231 rebuild: `changed files: 0` [m]. The extraction closure is unchanged, so the gate/cert rerun is not needed. Log: `design/r271/native.txt`.
