# Run 256: universe-polymorphic and multi-level containers

## T0: design

Run 255 measured that no container of the `typing` environment registers:
the container checks compared sorts *syntactically* to one closed sort
`s0` (`pi_okb`, `qsortsb`, `famc_okb`/`genc_okb` `ind_sort == s0`,
`ce_okb`, `contb_at`), and quoted containers are polymorphic (the real
`list` has parameter sort `Type@{lvar 0}` and block sort
`max(Set, lvar 0)`) or use several levels.

### What the model needs

Every container theorem is stated at one level function `nw : valuation -> nat`
(`ccomp_fam_gen`, `container_inv_gen`, `fib_lfp_small_famF`) and only
uses the sorts through `lvl w s` and `interp_sort w s`.  So the right
replacement of `s == s0` is a check that implies

    forall w, lvl w s = lvl w s0   and   is_propositional s = is_propositional s0

for EVERY valuation `w`.  This is `lvl_eqb` (ModelContOk.v): `s == s0`, or
both are `sType` and each non-`(lzero,0)` level expression of one is
present in the other (`lsubb`).  Its soundness (`lvl_eqb_spec`,
`lvl_eqb_interp`) uses only `val_ge_caract`/`val_In_le` of
common/theories/Universes.v: **no constraint-satisfaction hypothesis**.

### Why level *equality* and not a constraint-dependent `leq`

A `leq`-style check (`lvl w s <= lvl w s0` under `satisfies w φ`) was
considered and rejected for this run:

* `cc_small` (smallness of the container at its level) only transfers
  *upward* and `AccR` only *downward*; a container used at a level that
  differs from the block level needs both, i.e. equality, unless the
  container theory is made level-generic (a new `mu`/`Nest` development).
* `nested_shape`'s `ctor_mono` conjunct (ModelBlocks.v, ModelRecursive.v,
  statements we may not change) is quantified over ALL valuations, with no
  `satisfies` hypothesis; constraints from `on_global_decls`, `hval` or a
  `consistent_instance_ext` cannot be used there.

So with level equality the hypothesis needed is: none.  The constraint
route (decision for the user) would need `satisfies v (global_ext_constraints ..)`
added to `ctor_mono_below`/`nested_shape`, i.e. a change of protected
statements.

### Level data

* container entry: unchanged `ce_s0` (the block sort of the container, now
  possibly with universe variables);
* container level at a use `tInd ic uc args`: `lvl (sub uc v) ce_s0`
  (instance substitution of the valuation, as before);
* nested block (T2): the use is accepted when
  `lvl_eqb (subst_instance_sort uc ce_s0) s0`, which gives
  `lvl v s0 = lvl (sub uc v) ce_s0` for every `v`
  (`subst_instance_sort_val'`), replacing the closedness argument
  `lvl_closedu`.
