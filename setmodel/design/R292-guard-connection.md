# Run 292: the guard for nested recursion on the direct route

Base 58faa371f (run 291). Commits (author tabareau, no trailer):
85c669dac T1, 9d30875ab T2 (+ T4 code), 92474a6f8 T3, and the docs commit (T4 docs).
Statements: `design/r292/stmts.txt`. Print Assumptions: `design/r292/PA-guard.*`.
Verification and perf: `design/r292/verify-final.txt`, `design/r292/perf-times.txt`.

## T1: a second guard for definitions (`NestedGuardDirect.v`)

`env_model_wf_nestedc_guard other P univs retro top bottom` (Module
`NestedGuardDirectCore Z C`, which includes `NestedDirectConsistencyCore`):
the environment `top ++ bottom` has a model when
- `bottom` satisfies the hypotheses of `env_model_wf_nestedc`, at the base
  guard (any `GuardShape` checker; inductive blocks, axioms, quotients);
- `top` contains only definitions (`Forall is_definition top`, constants
  with a body), and `top ++ bottom` is `on_global_decls` at `@typing cf other`;
- `other` rejects cofixpoints and solves its fixpoints in every model
  (`guard_solutions_at other`).

Each definition goes through `sound_in_guard` with the trivial base
environment `Σ0 = mk_global_env univs [] retro` (`wf_univs`), so no
well-formed prefix at the base guard is needed above `bottom`
(`definition_step`). `shape_guard_solutions_at` shows the base guard itself
satisfies `guard_solutions_at`.

The interleaving risk (REVIEW §6): an inductive block declared after a
constant typed under `other` would need `wf` of its prefix at the base
guard, which does not hold when that constant uses the nested guard; the
block lemmas of ModelBlocks use `gm_sound_in`/`shape_prems` at the base
guard throughout. The theorem therefore splits the environment: all
inductive blocks in `bottom`, all definitions under `other` in `top`.
Definitions in `bottom` are allowed but are typed at the base guard.

## T2: a decidable nested guard through `list` (`Guard/NestedListGuard.v`)

`list_nested_guard : GuardChecker`:
- `guard Fix Σ Γ mfix := structural guard \/ nested_listb Σ.1 mfix = true`,
  `guard CoFix := False`;
- obligations: `[]` on the nested class, `fix_obligation_list` otherwise
  (`list_nested_obligations`).
Decision: `list_nested_guardb` with `list_nested_guardb_spec` (iff);
`list_nested_rejects_cofix`.

The class `nested_listb Σ mfix` accepts exactly (syntactically):
- a single fixpoint `fix f (x1..xn) (t : I ..) := match t with ... end`,
  where the body after `S rarg` lambdas is a `tCase` on `tRel 0`;
- in each branch, every occurrence of `f` is under an inner fixpoint
  `(fix g (l : L ..) := λ l. match l with nil => N | cons a l' => C end) y`
  applied to a field `y` of the branch (`tRel j`, `j` < number of branch binders),
  where `L` is checked to be list-shaped (`list_shapedb`: one parameter,
  one body, constructors of arities 0 and 2, looked up in Σ);
- `N` mentions neither `f` nor `g`; in `C`, `g` occurs only as `g l'` and
  `f` only as `f a` (`calls_only`), the return predicates do not mention
  them (`pred_noccur`), and the branch mentions `f` nowhere else.

Soundness (`NestedListGuardDirect.v`, Module `NestedListGuardDirectCore Z C`):
`list_nested_solutions : nested_list_semantics -> guard_solutions_at list_nested_guard`.
Off the nested class the solution is `structural_solution` (the obligations
are `fix_obligation_list`). On the nested class the unique solution is the
named premise `nested_list_semantics` — `guard_solutions` restricted to
`nested_listb Σ mfix = true`. It is NOT proved. What it needs from the
generic theory: `ModelNestedFix.fix_sol_nested` (body typing, `relprods`,
`strip_lambdas`, `headok`, `cover`, `agree`) with the cover from
`ModelNestedListFix.list_cover` (`list_induction` for the tree
interpretation through the list spine, `project`, `inside`/`outside`,
`nil_ok`/`cons_ok`/`node_ok`) — all facts about the interpretation of the
tree inductive in the direct (AccC) model and about the evaluation of the
matched body against `list_step`. `ModelGuardedCalls`' `represented`/
`simulate` remain open as before.

Not covered: containers other than `list` (option, prod, vectors, user
containers), recursion through several containers or mutual nesting,
mutual fixpoints in the nested class (single `def` only), inner fixpoints
with extra arguments or not applied to a branch field, calls `f` on
anything but the `cons` head, and cofixpoints (rejected).

## T3: rose-tree `size` (`tests/Guard/RoseSizeGuardTests.v`)

`rose : Type@{a}`, `node : list@{a} rose -> rose` over the quoted `nat`
and `list` of the elaborated typing environment, the structural `add`,
and `size` as in the header of the test. Computed by `vm_compute`:
`size_nested` (`nested_listb` true), `size_not_structural`
(`GuardDef.structural_guard` false), `size_guard`, `size_obligations = []`,
`add_not_nested`, `add_guard`, `rs_axiom_free`, `rs_direct_okb`.
`rose_size_model` and `rose_size_consistency` take `nested_list_semantics`
and the well-formedness (`wf` of the inductive part at the structural
guard, `wf_ext` of the whole at `list_nested_guard`) as hypotheses, as
`tests-long/TypingEnvModel.v` does for `wf`; no typing derivation is built.

## T4: direct public counterparts

`direct_model_guard`, `direct_consistency_guard_gen`,
`direct_empty_inductive_guard` (Core), and `Module NestedListGuardDirect (Z)`:
`direct_sprop_consistency_guard`, `direct_prop_consistency_guard`,
`direct_empty_inductive_guard`. The hypotheses of `direct_model` with
`Σ.1.declarations = top ++ bottom`, the base-guard `wf`/`axiom_free`/
`direct_okb` of `bottom`, `Forall is_definition top`, `wf_ext` at
`list_nested_guard`, and `nested_list_semantics`. Assumptions: the ZF
interface and primitive axioms only, same names as run 291
(`design/r292/PA-guard.out.txt`); `nested_list_semantics` is a hypothesis.

## Next step

Prove `nested_list_semantics` for the direct model: instantiate
`fix_sol_nested`/`list_cover` at the AccC interpretation of a nested block
whose container is the quoted `list`, reading `inside`/`project` off
`ind_sem_elim` and the list spine off the container's interpretation.
