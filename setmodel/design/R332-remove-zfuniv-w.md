# R332 — remove the axiom `ZFuniv_W` from `IZFU`

Follow-up of [R331](R331-zfuniv-w.md), which proved `univ_W` (the statement of `ZFuniv_W`,
character for character) over a copy `IZFU0` of the signature without that axiom.

## Change

- `Core/SetTheory.v`: `Axiom ZFuniv_W` is deleted from `Module Type IZFU`; `ZFpair` and `ZFgraph`
  stay (definitions, used by `univ_W` and its clients).  `IZFU_EM`/`IZFU_AC` include `IZFU`, so
  they lose the same field and nothing else.  Header comment updated.
- `Core/UnivW.v`: the copy `IZFU0` is deleted; `UnivW` is a functor over `IZFU` itself.
- Clients: `Core/ModelAccess.v` (`W_trees`) and `Inductive/ModelW.v` (`W_bound_gen`) instantiate
  `Module UW := UnivW.UnivW Z` and use `UW.univ_W`; `Inductive/ModelNestedGuardedW.v` includes
  `ModelW` and uses the same `UW.univ_W`.  A targeted instance was preferred over re-exporting the
  lemma from `ZFLibrary`, which is instantiated in every `ModelSets` and would carry the whole
  `UnivW` body into all of them.  No statement of any `Theorem`/`Lemma`/`Corollary` changed.
- README "Trust surface" and `NOTICE` no longer list the axiom.

## Assumptions

`design/r332/PA.before.txt` (base `fcb6a4206`) and `PA.after.txt`, `PA.diff`: Print Assumptions
of `C.sprop_consistency`, `K.wf_env_no_forall_P_P`, `K.direct_wf_env_no_forall_P_P`,
`K.direct_wf_env_no_empty_constant`.  The only difference is the disappearance of
`Z.ZFuniv_W` from each of the four lists: 27 `Z.*` assumptions per theorem before, 26 after (the
added output line "Fetching opaque proofs from disk for ...UnivW" is a Rocq message, not an
assumption).  For the older `design/r*/` outputs see "Reference outputs" below.

## Reference outputs (run 333)

Every `design/r*/` Print Assumptions output that listed `ZFuniv_W` and has its generating script
next to it was recompiled at this tip (each script compiled unchanged; none needed the
`Mutual`->`Inductive` / `Nested`->`Legacy` renames).  An output was regenerated in place only when
the new output equals the old one with the `*.ZFuniv_W` entries removed (the diffs are pure
deletions).

Regenerated (only `ZFuniv_W` entries removed):
`r185/PA10.out.txt`, `r289/PA-typing-env-model.out.txt`, `r291/PA-root-direct.out.txt`,
`r291/PA-typing-env-consistency.out.txt`, `r308/PA-guard.out.txt`, `r310/PA.out.txt`,
`r312/PA.out.txt`, `r313/PA.out.txt`, `r315/PA.out.txt`, `r319/PA.out.txt`, `r320/PA.out.txt`,
`r328/PA.out.txt`.

Left as pre-removal records (they still list `ZFuniv_W`):
- `r291/PA-nested-direct.out.txt`: the script compiles, but the new output also differs by
  upstream changes made after run 291 (six new section instances `?gc ?pc ?pst ?gcc ?gsh ?psh`
  in a `where` block; the `env_chk` premise now `(co, true, cs)` with an extra `co : bool`; record
  fields printed as `PCUICToTemplate.PE.*`).
- `r292/PA-guard.out.txt`: the script compiles, but the new output also differs by upstream
  changes made after run 292 (the `nested_list_semantics` premise is gone from the guard theorems
  and `T.rose_size_model`; the last `Axioms:` block lists the primitive-type axioms in a different
  order and set).  `r308/PA-guard.out.txt` is the current output of the same script.
- `r322/PA.out.txt`, `r323/PA.out.txt`, `r324/PA.out.txt`: no generating script is kept next to
  them.
- `r332/PA.before.txt`, `r332/PA.diff`: the record of this removal.
- `r239/R239Access.v.txt`: a source snapshot, not an output.

The design notes (`R206`, `R239-R240`, `R331`, this note) mention the axiom as history and are
unchanged.  README, `NESTED_MODEL_HANDOFF.md` and `TO_REVIEW.md` were checked: none says in the
present tense that the W-type closure is an axiom (README already describes `univ_W` as a theorem).
