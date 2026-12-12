**RESUME HERE (run 250, 2026-12-12).** Base cad246fe6. **`GMB.block_ok_of` is now generic: its hypothesis `plain_decl` became `shape_decl` = (`plain_positivity` ∨ `GMB.nested_shape`) ∧ `sprop_elim_proofs`. `nested_shape` is semantic data that the nested classes produce: `rel_block`, `ctor_mono`, smallness of the fixed point, the computable `ctor_kfree` check (kn is never used as a constant, constructor, case or projection in the constructor types) and `recarg_ok`. The plain chain in GMRel.RelOk was generalised in place (no twin). `rose` is proved `block_ok` by the generic lemma, but only under `wf`/`on_inductive` hypotheses that no test derives; the hand proofs stay.** Details: `design/R250-generic-block-ok.md`.
- Commits (author tabareau, no trailer):
  - 8bb86b214 (T1+T2): ModelRelBlock (`Section Plain`, hypotheses `hX`/`hagF`, `ctor_kfree`, `tagreeA_kfree`, `ctor_kfree_transfer`) and ModelBlocks (`recarg_ok`, `nested_shape`, `shape_decl`, `shape_of_plain`). ModelGenericBlocks gets a one-line proof change.
  - 60bb1ff7d (T3): `ModelBlockN` includes ModelBlocks, still off the hot chain. ModelNestedGen `QT` became `QNT`. `nested_lfp_small`/`NB_small` now take any `args`. `rose_block_ok_generic` added.
  - T4: note and this block. README counts are unchanged.
- Changed existing statements: `GMB.block_ok_of` (`plain_decl` -> `shape_decl`), `NB_small`/`nested_lfp_small` (+`args`), the `QT`->`QNT` rename (7 lemmas mention it), the ModelBlockN Include, and the RelOk lemma arguments (`hpp` -> `hX`/`hagF`). The public statements, top-level `block_ok_of`, `G.block_ok_of` and `comparison_positivity_sound` are unchanged.
- Open:
  - env-level nested `positivity_sound`: needs a model-dependent env predicate; decision needed;
  - a bridge from the ModelNestedGen QN data to `nested_shape` (about 10 lines per block by hand now);
  - `on_inductive` derivations for nested blocks, which would turn the hand-proved `list_block_ok`/`rose_block_ok` into instances;
  - `typing`: family `container_inv_gen` (R249) plus the items a-e of the R250 note.
- Verification [m], after T1+T2 and after T3: make -j8 0, `make -f Makefile.rocq -q real-all` 0, make tests 0. Coverage lists no setmodel file. PA10/PANI identical. coredep 18/0, mutualdep 32/0, pipelinedep 75/218/0. Root Consistency Check+PA identical. Long tests exit 0 (about 32 min). Perf (o=120, user median, interleaved): ModelBlocks +1.0% (5 rounds), ModelRelBlock -0.5%. Across 3 rounds, ModelGlobal, ModelNestedEnv(+Tests), NestedEnvConsistency, KbxNp and Born* all stay within +-1.5%. ModelBlockNTests is +4.0% (new content). Native: not rerun, because the extraction closure is unchanged [i].


