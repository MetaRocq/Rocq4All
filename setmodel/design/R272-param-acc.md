# Run 272: family-parameter accessibility (semantic core) and the dependency order of the remaining typing fields

Base d6e46ab5d (run 271). Counts are unchanged [m]: typing 222/229, convSpec0 661/661,
term 63/63, 28 registrations. `[m]` = measured, `[i]` = inferred, `[g]` = guess.

## Landed

The new file `theories/Mutual/ModelParamAcc.v` depends on Core only.

- `jacc_of_sep` and `nest_param_acc` (from design/r268/Q3).
  - `jacc_of_sep` gives `JAcc n Θ` from two separate canonical accessibility statements with uniform data: in the parameter with self fixed, and in self with the parameter fixed.
  - `nest_param_acc` then gives `AccC`, `Mono`, `Maps`, `Paths ∈ 𝕍 n` and `TSp (mu (Nest Θ))` for `P ↦ μY. Θ P Y`. This is the semantic side of reading `convSpec0` as a container in its parameter `typing` (p1=2, m=4, nq=2).
- `jacc_left`/`jacc_right`: the converse projections.
- `acc_comp2`: a container that is jointly accessible in two family positions (`JAcc`), applied to two accessible readings `Ψ1 X`, `Ψ2 X` of one hole, is accessible in the hole.
  - Bound: `tsumS (AX ⨯ A1) (AY ⨯ A2)`.
  - Data: `tinj` of the two `acc_comp` supports, with `pick`.
  - This is the semantic shape of `case_side_conditions[.., wf_local_fun, typing, ..]` and `case_branch_typing[..]`, where both family arguments mention the block (T2/T4).

No existing statement changed (design/r272/stmts-T1.txt: NEW entries only). No existing file imports the new file, so no existing compile time or `env_chk` can change [i].

## Why no field count moved: the measured dependency order

**P2 (design/r272/P2.*)** [m]: GenF's `kind_okF` on the convSpec0 ctor types at p1=2 (m=4) rejects 37 fields. They fall into these shapes:

| shape | examples | needs |
|---|---|---|
| (a) eta-short or partial `P` as a container family argument | `primitive_typing_hyps[#12,UpA(#10),…]`, `ctx_inst[UpA((#22 @ #21)),…]` | eta (or partial application) of the parameter in the container kind |
| (b) δ-headed uses of `P` | `on_def_type`, `on_def_body`, `on_obligation`, `conv_mfixpoint(_up)`, `is_relevant/is_irrelevant @ UpA(P)` | δ kinds in the GenF (`fkind_ok`) direction |
| (c) β-redexes over `lift_typing0` | `(λΣΓ.(lift_typing0 @ λtT.Up(P…))) @ #13 @ #12 @ Cjudgment_0[…]` | δ, ι, sigT: the same residual as typing fields 1–4 (T3) |
| (d) `All`/`All_local_env` over `lift_typing0` | `All_local_env[λ.UpA(lift_typing0 @ …)]` | T3 |
| (e) the two-position containers | `case_side_conditions`, `case_branch_typing` | T2/T4 (`acc_comp2` is the semantic part) |
| (f) self inside λ next to `P` | `conv_prims`, `conv_ctx_inst` | a two-family kind, with self as a block variable and `P` as a family variable |

So T1 (convSpec0 as a container in `typing`) depends on T3 and T2/T4 [i]. These fields are the same ones the self direction already accepts through `vfield_okb`. Making the parameter direction reuse them means a two-family version of the Section Block field checks: `P` read as a family variable alongside the block. Every Section Block lemma would need a second family argument [i].

**P3 (design/r272/P3.*)** [m], famc conjuncts per p1:

- case_side_conditions:
  - p1=1 (`wf_local_fun`, m=2) passes; this is the registered entry.
  - p1=2 (`typing`, m=4) fails only `body_okF`, on the one field `ctx_inst[UpA((#16 @ #15)),…]`, which is `typing Σ` eta-short.
  - The other p1 fail `body_okF` and `pi_okgb`.
- case_branch_typing:
  - p1=0: the body is accepted but `pi_okgb` fails.
  - p1=1 and p1=2: `body_okF` fails on the single `All2i[…, λiλcdeclλbr.Up(prod[All2[…], let … in prod(wf_local_fun…, prod(typing…, typing…))])]` field. It needs pair/ζ kinds in the GenF direction.

**T2 "cont-bad (level)" label** [i]. Diag's `fcls` compares only `lvl_eqb`, not the closure, so the label is an artefact (the third time). The real rejection is `contb_atP`'s requirement that the arguments after p1 be free. For case_side_conditions registered at p1=1, arg2 (`typing`) mentions the block. So the field needs a two-position container entry:

- semantics: `acc_comp2`, landed;
- syntax: a two-position `famc_okgb`, not done.

## Remaining, per field (typing 7 missing)

| field | measured residual | next piece |
|---|---|---|
| typing 1–4 lift_typing0 | `Up(prod[option_default @ … @ j_term Cjudgment_0[…] @ Up(unit[]), sigT[t, λ.prod[…, Box[and…]]]])` (r270 P5) | ι, then multi-step δ, then sigT (`acc_sigma`) |
| typing 5 case_side_conditions | `contb_atP`: arg2 (`typing`) not free at p1=1 | two-position registration over `acc_comp2` |
| typing 7 case_branch_typing | p1=0 `pi_okgb`; p1=1,2 `All2i[… prod/let …]` | as typing 5, plus pair/ζ kinds in GenF |
| typing 8 convSpec0 | 37 ctor fields at p1=2 (table above) | all of the above, plus the two-family block check over `nest_param_acc` |

## ι (T3a), measured obstacles

- `iota_eq` (ModelContRedex) needs `g_ctor … ≡ ⟨tag k; e⟩`.
- Relating `g_branch` to the constructor arguments needs `branch_sem`/`ctor_sem` (gm_ctor/gm_branch) and the branch-context facts that `sound_iota_rel` (Core/ModelSound.v:1709) takes from typing: `eq_context_upto_names` of `bcontext` with `cstr_branch_context`, closedness, and `ctx_inst` of the arguments.
- In Section Block these must arrive as a new premise from `nested_shape_gen` (gm_ctor, gm_branch and the declared bodies of `rest`). Reducing `option_default`/`j_term` also needs `iota_red`'s `subst` to line up with the `dbodyk` guard.
- This is a premise and statement change of `nested_shape_gen` and of the Section Block lemmas. It was not attempted this run.

## Decisions needed

1. A two-family version of Section Block: a second family argument in every field lemma, or a separate copy restricted to the kinds that convSpec0 uses.
2. The ι premise: its form, and whether `nested_shape_gen` may take it.
3. Whether eta-short `P` (`UpA(#k)`, `UpA(#k @ Σ)`) should be eta-expanded syntactically. That needs a typed eta lemma for `interp`, and none exists.
