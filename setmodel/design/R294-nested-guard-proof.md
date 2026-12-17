# Run 294 — nested guard obligations (N0, N1, N2 set-level landed; next: N2 model part)

Status: **partial**. Landed: N0 (obligations in the checker), N1 (abstraction lemmas), and the
set-level core of N2 (unique solution of list recursion along the spine). Not landed: the model
part of N2, N3, N4 and T2. `nested_list_semantics` is still a hypothesis of
`list_nested_solutions`, `env_model_list_nested`, `direct_*_guard` and the rose test.
The run stopped on context budget, not on a failing goal: no Rocq goal was left unproved after an
attempt in a landed layer.

Commits: `439b6e19a` (N0), `df504620e` (N1), `cb645c1d8` (N2 set level).

## N1 (landed): `theories/Mutual/Instance/NestedListSem.v`
Module `NestedListSemCore (Z) (C)` includes `NestedGuardDirectCore Z C`;
`NestedListGuardDirectCore` now includes `NestedListSemCore` instead (mechanical, no statement
changed). Lemmas: `is_call_rel`, `calls_only_interp`, `repl_interp` (with `_box` versions):

    Lemma calls_only_interp g v f a t γ0 γ1 :
      NestedListGuard.calls_only f a t = true ->
      (forall i, (i == f) = false -> γ0 i ≡ γ1 i) ->
      app (γ0 f) (γ0 a) ≡ app (γ1 f) (γ1 a) ->
      interp g v γ0 t ≡ interp g v γ1 t.
    Lemma repl_interp g v f a t γ γ' :
      NestedListGuard.calls_only f a t = true ->
      (forall i, (i == f) = false -> γ' i ≡ γ i) ->
      γ' f ≡ app (γ f) (γ a) ->
      interp g v γ' (NestedListGuard.repl f a t) ≡ interp g v γ t.

## N2, set level (landed): Section `ListRec` of `theories/Guard/ModelNestedListFix.v`
Context `Lset T base step`; `lrun l` (fold of the spine), `lfold xs` (`read_value` of `lrun`),
`lfold_spine`. Under `hspine` (spines of elements of `T` are in `Lset`), `hnil`
(`E s nil_value ≡ base`) and `hcons` (`E s (cons_value a (spine l)) ≡ step a (spine l) (app s (spine l))`):
`list_rec_unique s : s ≡ lam Lset (E s) -> forall l, all_in (∈ T) l -> app s (spine l) ≡ lrun l`.
With `hL` (every element of `Lset` is the spine of a list of elements of `T`):
`list_rec_exists : lam Lset lfold ≡ lam Lset (E (lam Lset lfold))`,
`list_rec_eq s : s ≡ lam Lset (E s) -> s ≡ lam Lset lfold`; with `nil_ok`/`cons_ok` into `Q`:
`lrun_in`, `lfold_in x : x ∈ Lset -> lfold x ∈ Q x`.

## Next lemma (exact), N2 model part
In `NestedListSemCore` (needs `ModelNestedListFix` there: do the functorization of
"Module plumbing" below first, or move Section `ListRec` with `spine`/`read_value` into the
Mutual chain):

    Lemma list_model_spine Σ (m : env_model Σ) ind mdecl u v φ X x :
      list_shapedb Σ ind = true -> declared_minductive Σ ind.(inductive_mind) mdecl ->
      Sp Σ φ v -> #|u| = #|abstract_instance mdecl.(ind_universes)| ->
      x ∈ g_ind (genv_of Σ.(declarations)) ind u v [X] ->
      exS (list ZFSet) (fun l => x ≡ spine l ∧ all_in (fun a => a ∈ X) l).

Proof: `em_rec` (= `gm_rec` with `rec_step`) with `P j a x := ∃ l, x ≡ spine l ∧ all_in (∈ nth 0 a) l`;
for `k = 0` `ctor_val idecl 0 [] = nil_value` (`plain_blockb`: not propositional); for `k = 1`
`ctor_val idecl 1 [a; xs]` with `rec_ih` on `xs`. **Gap found**: `list_shapedb` checks only the
arities of the two constructors, not their argument types; `rec_ih` gives the hypothesis on the
second field only if its type is the recursive occurrence `tRel` applied to the parameter, and
`a ∈ X` needs the first field typed by the parameter. Add to `list_shapedb` the exact
`cstr_args` of `cons` (compare with the `list` of `nl_env`/`el_rest_b`) before proving this.
Converse (`hspine`): `spine l ∈ g_ind … [X]` when `all_in (∈ X) l`, from the constructor
introduction field of `genv_fields` (`em_sub` side) — find the field name (`gm_ctor`/`ctor_fits`).

Then `inner_fix_value`: under `inner_okb Σ T F d`, the on_obligation facts of the nil/cons
obligations (from `fix_prems`, last component) and a total `f ∈ Π ⟦T⟧ ⟦P⟧` at slot `F`,
`interp γ (tFix [d] 0) ≡ lam ⟦L⟧ (lfold ⟦L⟧ ⟦T⟧ ⟦nb⟧ step)` with
`step a xs y := interp (ctx_env 4 [xs; a; y; app f a] γ) (rename (cons_ren F) (cons_body F bc))`
(order as in `ob_ctx`, innermost first): `fix_val_eq` + `list_rec_eq`/`list_rec_exists`,
`hnil`/`hcons` from `interp_tCase` + `case_sel_at` on `ctor_val`, then `repl_interp` twice and
`interp_rename`; membership by `lfold_in` with `obligation_at`.

## N0 (landed): `theories/Guard/NestedListGuard.v`
- `list_nested_guard.guard_obligations` is now
  `if nested_listb Σ.1 mfix then nested_obligations mfix else FixShape.fix_obligation_list Σ.1 mfix`.
  Before, the nested case gave `[]`.
- For each inner fixpoint `fix g (l : L) : Q := match l with nil => e_nil | cons a l' => e_cons end`
  in a branch, where the outer `f : T -> P` is `tRel F` at the branch, there are two obligations
  (`inner_obligations`):
  - nil: `mk_fix_obligation [] e_nil Q sQ`
  - cons: `mk_fix_obligation [ob_bind sL L; ob_bind sT T; ob_bind sQ Q; ob_bind sP P]
    (rename (cons_ren F) (cons_body F e_cons)) Q sQ`, where
    `cons_body F t = repl (4+F) 1 (repl 3 0 t)` (the calls `g l'` and `f a` are abstracted into their
    slots) and `cons_ren F` sends 3 to 2, `4+F` to 3, and leaves every other index fixed.
- The class is stricter: all checks were added to `outer_okb` and `inner_okb`.
  - The types `T`, `P`, `L` and `Q` are closed.
  - `L == tInd ci_ind puinst [T]` for the list match, and the inner λ domain is `L`.
  - `sT`, `sP`, `sQ`, the inner λ sort, the inner case sort and the sorts at call and inner-fix
    application nodes are not propositional (`calls_only` checks the call node sort).
  - The nil branch is closed.
  - The cons branch passes `calls_only 3 0`, then `calls_only (4+F) 1` on `repl 3 0` of it. Its
    abstraction mentions only `l'`, `a`, `y` and `xa`: `closedn (5+F)`, `noccur 2` and `noccur 4..3+F`.
  - The outer body is `tLambda _ _ _ _ _ (tCase ci p (tRel 0) brs)`. `strip_lambdas` is no longer
    used there.
- Rose `size`: `size_obligations` now states the two obligations `⊢ O : nat` and
  `l':list rose, a:rose, y:nat, xa:nat ⊢ add xa y : nat`. Both are typable.

## Plan for N2–N4 (the decided proof route)
Use `ModelNestedFix.fix_sol_nested` with `D = fnodes`, `B = fconcl`, `m 0 = 1`, `inner 0 = tCase ..`,
and `H t r := fstep t (tot r)`.
- `tot r c` is `r c` if `r c ∈ B c`, and `ZFchoice (B c)` otherwise. Define it with `read_value` and
  case on `ZFem`. `B` is non-empty at nodes: the nil obligation puts `⟦e_nil⟧` in Q.
- `agree`: a total typed `r` gives `tot r ≡ r` on the nodes, then use `curn_ext`.
- Membership in `determined`: `hbody` via `finner_body`, since `tot r` is total and typed.
- Equality in `determined` (**Loc**): if `f0, f1 ∈ Π T P` agree on the list elements of the fields of
  `e` that inner fixes are applied to, then the body at `(f0, e)` equals the body at `(f1, e)`.
  - Under a total typed `f`, an inner fix has the unique solution `lam L (fold f)` (**N2**). This uses
    `fix_val_eq`. Existence comes from the nil and cons obligations through `obligation_at` (sat_ass
    with closed types) and `interp_rename`. Uniqueness comes from list induction (`em_rec` on the list
    block).
  - `run f l` reads `f` only at the elements of `l`.
  - Off the domain `L`, both applications give the same value.
- **N1** (landed, see above):
  - `calls_only_interp`: if `calls_only f a t`, `γ0` and `γ1` agree off `f`, and
    `app (γ0 f) (γ0 a) ≡ app (γ1 f) (γ1 a)`, then `interp γ0 t ≡ interp γ1 t`. Prove it by induction
    following `calls_only`, using `interp_noccur` at the leaves.
  - `repl_interp`: if `calls_only f a t`, then
    `interp (γ[f := app (γ f) (γ a)]) (repl f a t) ≡ interp γ t`. The call node sort is not
    propositional.
- **N3**, the cover: every `e ∈ T` lies in the nested least fixed point. The children of `e` are the
  elements, in `T`, of the list field `j` of an inner-fix occurrence. The proof needs
  `block_lfp_ind_on` on the outer block, together with: the elements of a value of `list X` are in
  `X`, the field `j` lies in the list block's interpretation at the current approximation, and
  `rec_step_nested` / `ModelFixNested.nest_ih` as a model. This is the hard part.
- **N4**: combine the above into `nested_list_semantics_holds`, then drop `hsem` everywhere (T2).

### Module plumbing (required first)
`ModelNestedFix`, `ModelNestedListFix` and `ModelGuardedCalls` live in the Guard chain, which is not
included by `NestedGuardDirectCore`.
- Functorize them like `Mutual/ModelFixNested.v`:
  - `Module Type FixT (Z) := Include ModelFix.ModelFix Z`.
  - `ModelNestedFixF (Z) (M : FixT Z)`, then `Module ModelNestedFix (Z). Include ModelFix.ModelFix Z.
    Include ModelNestedFixF Z. End`.
  - Do the same for `ModelNestedListFix`.
- Move Section `Obligations` (`obligation_instance`, `obligation_at`) from `ModelGuardedCalls.v` into
  `ModelNestedFixF`. Its dependencies are all in the ModelFix chain.
- `theories/Mutual/Instance/NestedListSem.v` exists (N1) and `NestedListGuardDirectCore` includes
  it; after the functorization add `Include ModelNestedFixF Z. Include ModelNestedListFixF Z.` to it.

## Verification (closing, design/r294/verify-final.txt)
`make -j8` 0, `-q real-all` 0, `make tests` 0 (includes the updated `size_obligations`), coverage clean
(no new file outside `_RocqProject.in`; the new file `NestedListSem.v` is registered), PA10 and PANI identical,
Root Consistency Check+PA identical (1878 lines), coredep 18/0, mutualdep 56/0, pipelinedep 0,
`make long-test-envmodel` rc 0 (up to date). Perf rounds not run: T2 has not landed (rule of the r288 brief).
No Print Assumptions file: no theorem lost a hypothesis in this run; the new lemmas use no axiom
beyond those of the files they live in (no Admitted/Axiom/Parameter added).
