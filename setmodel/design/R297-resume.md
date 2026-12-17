# Run 297 resume note (nested list guard: outer obligation landed; N3 open)
Landed: e53e1511d — option (A) of R296-resume in `theories/Guard/NestedListGuard.v`:
`leaves`/`repl_leaves`/`fix_dom`/`fix_codom`/`brs_codom`/`ctor_args_of`/`leaves_okb`/
`brs_leaves_okb`; `outer_okb` now also asks `brs_codom brs = Some (sQ, Q)` (at least one
leaf) and `brs_leaves_okb Σ ci_ind sQ Q 0 brs` (per branch k: all leaves are the same
`(tFix [d] 0, j)`, codomain `(sQ, Q)`, and field j of ctor k has `decl_type == L`, the inner
domain). `nested_obligations` = inner ones ++ `outer_obligation`:
`[x : T; y : Q] ⊢ tCase ci p (tRel 0) brs' : P` (brs' = leaves -> `tRel (S #|bcontext|)`).
Rose test: `size_obligations` updated (third obligation `match x with node l => S y`), passes.
Design point for N4 (not yet written): no-leaf branches still need `y ∈ ⟦Q⟧` to use the
outer obligation; take `y := ⟦e_nil⟧` of the first leaf's inner fix (nil obligation), so
`Y x rec := lfold base_k (step_k rec) field_jk` on leaf branches, `⟦e_nil⟧` otherwise.
Obstruction for N3 (why it stopped): `block_lfp` (Mutual/ModelRecursive.v:670) is the meet of
prefixed points R that are `ctor_mono_below_on G R`; `block_lfp_ind_on` (ModelLfpOn.v:66)
needs `ctor_mono_on G` for the outer block. `nested_list_semantics` only gives `env_model Σ`,
whose induction `em_rec` (`rec_ih`, ModelFixOk.v:889) covers direct recursive arguments only
and has no monotonicity field; `em_sub` gives the unfold direction. So the restricted family
`{x | P x}` cannot be shown to be below the lfp from `env_model` alone.
Next lemma (pick, coordinator): (i) checker side condition "every field of the outer ctors
either does not mention ci_ind or has type L = list[T]", then prove `ctor_mono` for such a
block from list monotonicity in its parameter (`em_rec` on list + `em_ctor`), unfold
`genv_of` at the outer block (`single_declb`, `genv_of_rec`), and apply
`block_lfp_ind_on` with `ctor_mono_on_of` (ModelLfpOn.v:250); or (ii) add an explicit
nested-induction premise (statement change, needs approval).
