# Run 278: convSpec0 as a container. Step 0 measurements, ModelNestJoin, three attempts

Base eeac1f8e5 (run 277). Counts are unchanged [m by construction: no checker file changed]:
typing 228/229, convSpec0 661/661, term 63/63, 28 registrations.

## Commit

- bcad540d0: new `theories/Mutual/ModelNestJoin.v` (Core + ModelParamAcc only, listed after
  ModelTupleField; nothing imports it yet).
  - `join_jacc`: let Ψ be a single-family operator with `AccC n Ψ A B g`, and let Θ P Y ≡ Ψ (J P Y) on
    small families, for a join J whose occurrence encodings eX/eY are injective (dX/dY) and disjoint.
    Then `JAcc n Θ A A jBX jBY jgX jgY`, with the supports split by encoding.
  - `nest_join_acc`: the same plus `Maps n Ψ` gives, through `nest_param_acc`, AccC/Mono/Maps/
    smallness of P ↦ μY. Θ P Y.
  - This replaces `jacc_of_sep` on the intended route. The block check of md' (P as a virtual member)
    yields ONE AccC over the joined family, so the non-uniform-data failure of run 275 does not arise.
  - No existing statement changed.

## Step 0 [m]

(i) convSpec0 parameters: checker_flags, GuardChecker, P : Π(global_env_ext)(context)(term)(term). S,
Σ, Γ. So npars 5, one body, p1 = 2, m = 4, nq = 2, 661 fields. Probe: `r278/S0a.v.txt`.

(ii) Virtual-member probe (`r278/S0b/S0c/S0d`).
- Construction: md' = convSpec0 plus a body `virtP` (ind_type = P's type, no ctors). In every ctor field,
  P is replaced by λ^4. virtP[x1..x4] (`vsub`). Self occurrences keep P in parameter slot 2, and
  applications of P are β-reduced.
- Result: `tfield_okb` with convSpec0's own cs/s0 rejects **32 of 661** fields.

| class (cwhy) | count | shape |
|---|---|---|
| All_local_env (strip) | 10 | `All_local_env[λΓ. UpA(lift_typing0 @ λt T. Up(virtP…)), Γ]` |
| All (inner/doms) | 8 | `All[def, λd. Up(on_def_type @ λ…virtP… @ … @ d), mfix]` (δ-headed inner) |
| ctx_inst (strip) | 4 | `ctx_inst[UpA((λΣΓtT. virtP…) @ Σ), …]` (UpA around a partial application) |
| case_side_conditions (args-occ) | 4 | two arguments mention virtP (all_local_env wrapper and the λ) |
| case_branch_typing (unregistered in convSpec0's cs) | 4 | `case_branch_typing[…, λΣΓtT. virtP[…], …]` |
| primitive_typing_hyps (strip) | 2 | `primitive_typing_hyps[…, UpA(λΣΓtT. virtP[…]), …]` |

- Substituting P in the self parameter slots too gives 71 rejected fields (65 self occurrences with a
  λ argument). β-reducing the P applications changes nothing (still 32).
- Every rejected shape is a container use whose family argument is P wrapped in UpA/λ/δ. These are the
  shapes `typing` itself passes only through block-specific registrations (case_side_conditions and
  case_branch_typing through the tuple path of run 277).

## T1 attempts (each one fails)

1. **Virtual member + current block check** (S0c/S0d): the boolean goal
   `vblock_okb … (vmd convSpec0) = true` fails, because `forallb tfield_okb AF = false` on the 32 fields
   above. First failing field, verbatim from the probe:
   `All_local_env[λ(context).UpA((lift_typing0 @ λ(term[]).λ(term[]).Up(…))),#7]`, class (strip).
2. **GenF registration** (`reg_okb` at p1=2, nq=2; `r278/AB.*`):
   `(reg_okb, famm, cont_posb, fields_smallgb, #ctors, #ctor_okF-false) = (false, 4, false, false, 47, 31)`.
   The failing ctors include conv_Ind, conv_Construct, conv_Sort, conv_Const, conv_App, conv_Lambda,
   conv_Prod and conv_LetIn. Even `cont_posb` (container positivity) is false, so this path needs more
   than new field kinds.
3. **Semantic identification Θ P Y = Ψ (J P Y)** (`r278/AC.*`): the field identity
   `interp g v γ (subst [vv] k (lift 1 (S k) T)) ≡ interp g v γ T` reduces, after `interp_subst` and
   `interp_rename`, to the goal
   `(if 0 <? 1 then interp g v (fun n : nat => γ (k + n)) vv else γ (k - 1)) ≡ γ k`.
   This is false for an arbitrary fibre. It holds only on fibres whose parameter value is the λ-graph of
   the joined family's P-part. So Θ must be restricted to those fibres: c = fcode 0 (pars ++ idx) with
   pars[2] = mkfamN-graph of P. The container entry (`co_cc`, `insF p1 Pv idx`) supplies exactly those
   fibres [i]. Self occurrences keep P in slot 2, so μ stays in the fibre [i]. Not proved.

## What T1 needs next [i]

- (a) In the block check: accept a family argument of the form UpA(λ…), λ… under UpA, and partial
  application of a virtual member under UpA (strip after `upaarg`). Also the δ-headed inner of
  `All[…on_def_type…]` with the virtual self, and case_branch_typing/case_side_conditions over the
  virtual self.
- (b) The fibre-restricted identity of (3), the fixed-point transport QNT ↔ Nest, and a `cont_ok` entry
  built from `nest_join_acc`.
