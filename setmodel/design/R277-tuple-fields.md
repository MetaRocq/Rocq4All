# Run 277: tuple fields (one-constructor non-recursive inductives inlined), walk-to-block components

Base bd8bcad7f (run 275 docs). Probe sources and outputs are in `design/r277/`. Useful
outputs of the run 276 probes are copied there as `r276-P6.*`.
Tags: [m] measured, [i] inferred, [g] guess.

## Results [m]

| step | commit | typing | convSpec0 | term |
|------|--------|--------|-----------|------|
| base | bd8bcad7f | 226/229 | 661/661 | 63/63 |
| T1 | b67a9365d | 227/229 (case_side_conditions) | 661/661 | 63/63 |
| T2 | 03292e38e | 228/229 (case_branch_typing) | 661/661 | 63/63 |
| T3 perf | f26290775 | 228/229 (M1 re-run, 192 s) | 661/661 | 63/63 |

What remains is `convSpec0`, which is unregistered as a container in the typing block.
This run did not attempt it.

## T1: `Mutual/ModelTupleField.v` (new file, Includes ModelPairField)

ModelNestedShape now Includes ModelTupleField instead of ModelPairField. The block check
(`AF`, `vqAb`/`vqB`/`vqG`, `vblock_okb`…`vblock_small`, Section NB with `nblock_parts`)
was moved here from ModelPairField. Inside it, `vfield_okb`/`xA`/`xB`/`xG`/`vfield_acc`/`vfield_small`/`xA_small`
became `tfield_okb`/`yA`/`yB`/`yG`/`tfield_acc`/`tfield_small`/`yA_small`.

The generic part, outside any section:
- **The view.** `tup_view md` returns `(idecl, cdecl, PTs, CTs)`. It requires:
  - one body, no indices, no projections;
  - one constructor without indices;
  - `npars = #|PTs|`;
  - parameters and arguments without bodies;
  - a sort that is not Prop.

  `CTs` are the argument types with the earlier arguments removed: each one is checked by
  `lift0 i CT_i == T_i` (`indep_tys`) and is `wfm`-closed under the parameters. The inversion lemma is `tup_view_inv`.
- **The characterisation.**
  - `tfit`/`ffit` are telescope fits.
  - `tup_char` and `tup_char_genv` say: an element of the `ind_sem` comprehension is `⟨tag 0; enc bs⟩`, with the parameters fitting `PTs` and `bs` fitting `CTs` in the flat environment `ctx_env #|PTs| (rev pv) junk`.
  - `tfit_iff` gives the pointwise form.
- **The n-ary product.** `NP`, `in_NP`, `NP_small`.
- **Argument-position β.** `brdA`/`brd1`/`brd`, with soundness proved under a guard `gd A x ⇒ ⟦x⟧ ∈ ⟦A⟧`.
  The guard `bguard` accepts the redex `(λA.b) x` only when `x` is parameter q of the use site and `A` is the instantiated parameter type `pdom args u PTs q`. Membership then comes from `pars_fit`.
- `tcomps args u PTs CTs` are the components: `brd (bguard …) (subst0 (rev args) CT@[u])`.

Section TB (the VBlock/NB context plus `htup`):
- `tinfo`/`tupb` are the field check. Its conditions:
  - the head is not kn and has index 0;
  - `bf` finds the inductive and `tupv` (block_noocc, Monomorphic) succeeds;
  - `#|args| = #|PTs|`;
  - `tnoocc` (kn-free types, `u = []`);
  - per parameter q: `pqb` (`dargb` of the argument against `pdom`);
  - per component: `tcokb` (`stp (vP ∨ vP∘upaarg)`).
- `tq_char`: membership in `Qop X γ t` is `PQ` (parameters) ∧ `fitl (map Qop comps)` ∧ the tag/enc shape.
- `PQ_transp` (via `darg_transp`) gives invariance in X. `tup_acc` uses `acc_img2` over `NP_acc` (`AC.acc_prod`/`AC.acc_const`/`c_acc`) with P := PQ at X0. `tup_small` gives smallness.

The new premise `htup` is a Context of TB/NB. It holds for `u` of length 0, `G w` and a kn-free `PTs++CTs`:
```
x ∈ g0.(g_ind) (mkInd kn' 0) u w pv ↔
  (tfit g0 (siv u w) PTs junk pv ∧
   exS bs, ffit g0 (siv u w) (ctx_env #|PTs| (rev pv) junk) CTs bs ∧ x ≡ ⟨tag 0; enc bs⟩)
```
- `nested_shape_gen` gains the premise `htp0`, after the sig premise and before iota. It is the
  comprehension form on `genv_of rest`, for `mono_sat` w and `#|u| = 0`. It is turned into `htup` (on `block_base`) with `tup_char_genv` and `interp_genv_noocc_box`.
- `nested_shape_auto` discharges `htp0` by `discriminate` (`bf = fun _ => None`).
- `nested_shape_autoc` discharges it with the new `bf_of_tup` (ModelNestedShapeC). That proof goes through
  `env_model`: `em_sub` for ⊂, and `em_ind` with Monomorphic `consistent_instance_ext`/`satisfies_union` for ⊇, following
  `bf_of_iota`/`cst_find_type`.

  An induction over `bf_of` like `bf_of_pair` does not work here [m]: the
  statement mentions `ind_sem (genv_of decls)`, which changes at each step.

## T2: case_branch_typing

Probes P1–P6 (design/r277) [m] showed three separate obstacles:
1. **Parameter q = 2** (the typing family). The argument `λ(global_env_ext).λ(context).…` has the λ-domain `context`
   (a constant), while the Π-domain is its body `list context_decl`. `dpig` compares the two
   syntactically. Fix: `deqc`/`deq`/`dal` (ModelTupleField). `dal` replaces a λ-domain that is a
   transparent, kn-free, monomorphic constant whose body@uc `==` the Π-domain. `dal_eq`
   proves `Qop (dal D a) ≡ Qop a` (hcb + Qop_free + lam_ext). `pqb q := dargb a || dargb (dal a)`.
2. **ζ inside the All2i body** (`λ.λ.λ.Up(prod[All2…, let … in …])`). Fix: `zn` (a structural ζ
   through tLambda bodies, tUp, tInd args), applied after `brd1` in `brd`. Its soundness, `zn_sound`, uses `interp_subst0`, `lam_ext`
   and the args fix.
3. **Container leaves** that are typing-family redexes under binders and `Up`. In ModelPairField
   `compb` gets a fourth case `cwk a`: the walk `stp (blk ∘ strip_up)` reaches a block field.
   The data are `fAw (cwd a)`, with `cwd a = strip_up a'`. New lemmas: `cwk_spec`/`cwk_small`/`cwk_field`/`cwk_acc`.
   `comp_par`, `comp_acc`, `vcomp_small` and `cA_small` each gain one case. `cA`/`cB`/`cG` gain the matching case.
   Their statements are unchanged.

## Changed existing statements (all internal; public theorems and PA unchanged) [m]

Full list: `design/r277/stmts.txt` (scripted, header text before `:=`/`Proof`).
- `nested_shape_gen` (ModelNestedShape): + premise `htp0` (above).
- `vblock_parts`: `forallb vfield_okb AF` → `forallb tfield_okb AF`.
- `vblock_okb` (header unchanged): body `forallb vfield_okb AF` → `forallb tfield_okb AF`.
- Section contexts of the moved block lemmas and `nblock_parts`: + `htup`. The statement of `nblock_parts` is unchanged.
- Bodies of `compb`, `cA`, `cB`, `cG` (ModelPairField): + the `cwk` case (T2).
- Moved verbatim apart from the renames: AF, vqAb, vqB, vqG, vqAb_small, vblock_hwa, vblock_hacc, vblock_hfs,
  vblock_hGp_in, vblock_ctor_mono, vblock_small, nblock_parts.

## T3: env_chk regression and its fix (lazy disjunctions) [m]

`env_chk` before the fix: on HEAD 03292e38e, rest took 88.9 s and tyenv 143.9 s. Base bd8bcad7f took 67.8 s and 102.4 s. At the T1 state, rest took 89.4 s and tyenv 135.9–137.4 s.
The cause: `vm_compute` evaluates call-by-value, so `vfield_okb t || tupb t` (an `orb` application) evaluated
`tupb` on **every** field, including its `tinfo` lookups and `tup_view`. A profile (probe P7) showed that only 3 fields
across the whole typing environment reach a tuple check where `vfield_okb` fails. Fix (f26290775):
`tfield_okb`, `tcP` and `pqb` use `if … then true else …`. The proofs needed no change.
Result: rest 67.0 s, tyenv 110.3 s (base 102.4 s, +7.7%). The result is still `(true,false,28)`. The remaining
cost is attributed to the T2 `cwk` case and to the three real tuple checks [i]. Output: `r277/envchk-final.out.txt`.

## Perf: 3 interleaved rounds vs bd8bcad7f [m]

Medians, load 1.0–1.4 (`r277/perf-summary.txt`, `perf.raw.txt`, `perf-load.txt`). Measured at 03292e38e, before
the lazy-`||` change, which only touches three definition bodies in ModelTupleField.

| file | base s | new s | Δ |
|------|--------|-------|---|
| Mutual/ModelTupleField (new) | – | 7.24 | – |
| Mutual/ModelPairField | 7.35 | 7.27 | −1.1% |
| Instance/ModelNestedShape | 6.14 | 6.31 | +2.8% |
| Instance/ModelNestedShapeC | 6.37 | 6.50 | +2.0% |
| Nested/ModelNestedEnv | 21.90 | 21.62 | −1.3% |
| Nested/NestedEnvConsistency | 7.90 | 7.94 | +0.5% |
| tests/Nested/ModelNestedEnvTests | 96.41 | 96.28 | −0.1% |
| Born{Env,Fold,FoldK,KbxNp,Self} | | | −0.7 / 0.0 / +0.2 / +0.3 / +0.2% |

## Verification [m]

At f26290775 (`design/r277/verify-T1.txt`, `verify-T2.txt`; same checks for T3): make, `make -q real-all`,
tests 0; coverage lists only the 5 pre-existing `pipeline/` files; PA10 and PANI byte-identical; coredep 18/0,
mutualdep 51/0, pipelinedep 0; Root consistency check identical (1878 lines). Long tests
(`rm -f tests-long/*.vo; make -j8 long-test-typing long-test-cs`): exit 0, 1932 s wall. The native driver was not
rebuilt, because its extraction closure is unchanged [i].

## Deviations

- T1 infrastructure and acceptance landed in one commit (b67a9365d), not two.
- `htup` is restricted to monomorphic tuple inductives (`#|u| = 0`, `Monomorphic_ctx`). Its discharge goes through
  `em_sub`/`em_ind` (`bf_of_tup` in ModelNestedShapeC), because an induction over `bf_of` in the style of `bf_of_pair` fails: `ind_sem (genv_of decls)`
  changes with the prefix.
- An extra perf commit (f26290775) was added after the closing env_chk measurement showed +40%.
