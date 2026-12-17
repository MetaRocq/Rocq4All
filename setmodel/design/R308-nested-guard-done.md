# Run 308: the nested list guard is closed

Base 2fb4949ed. `nested_list_semantics` is proved (`nested_list_semantics_holds`,
theories/Mutual/Instance/NestedListGuardDirect.v) and is no longer a premise of the
direct guard theorems or of the rose-tree test.

## Accepted class (`nested_listb Σ mfix`, theories/Guard/NestedListGuard.v)

`mfix = [d]` with `outer_okb Σ d && outer_sideb Σ d`:

- `outer_okb` (runs 292–297): `rarg d = 0`; `dtype d = T -> P` (`tProd`, both closed, both sorts
  non-propositional); `dbody d = λ x : _. match x with brs end` on `tRel 0`; the matched inductive
  passes `plain_blockb` (single declaration, non-propositional, no indices, no let in constructor
  arguments); the predicate does not mention `f`; `T = tInd ind (puinst p) (pparams p)`; every branch
  passes `branch_okb` (calls to `f` only inside leaves `tFix [g] 0 · tRel j`, j a field, with
  `inner_okb`: `rarg g = 0`, `g : L -> Q` closed, `L = tInd lst pu' [T]` with `list_shapedb lst`, body
  `λ l : L. match l with nil => e_nil | cons a l' => e_cons end`, `e_nil` closed, `e_cons` calling `g`
  only on `l'` and `f` only on `a`); there is a leaf, and all leaves of a branch are the same term,
  have the codomain `(sQ, Q)` of the first leaf and are applied to a field declared at their domain
  (`brs_leaves_okb`).
- `outer_sideb` (run 308, user decision 2026-12-17; facts 1–4 approved, fact 5 see below):

```coq
Definition is_nilb {A} (l : list A) : bool := match l with [] => true | _ => false end.

Definition ctors_countb (Σ : global_env) (ind : inductive) (n : nat) : bool :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl md) =>
    (md.(ind_npars) == 0) &&
    match nth_error md.(ind_bodies) ind.(inductive_ind) with
    | Some b => #|b.(ind_ctors)| == n
    | None => false
    end
  | _ => false
  end.

Definition leaf_doms (brs : list (branch term)) : list term :=
  map (fun l => fix_dom l.1) (concat (map (fun br => leaves br.(bbody)) brs)).

Definition closed_inst_domb (L : term) : bool :=
  match L with tInd _ u _ => closedu_instance 0 u | _ => false end.

Definition outer_sideb (Σ : global_env) (d : def sort term) : bool :=
  match d.(dbody) with
  | tLambda _ _ _ _ _ (tCase ci p (tRel 0) brs) =>
    is_nilb p.(puinst) && is_nilb p.(pparams) && ctors_countb Σ ci.(ci_ind) #|brs| &&
    match leaf_doms brs with
    | L :: Ls => forallb (fun L' => L' == L) Ls && closed_inst_domb L
    | [] => false
    end
  | _ => false
  end.

Definition nested_listb (Σ : global_env) (mfix : mfixpoint) : bool :=
  match mfix with [d] => outer_okb Σ d && outer_sideb Σ d | _ => false end.
```

  1. `puinst p = []`; 2. `pparams p = []` and `ind_npars = 0`; 3. `#|brs| = #|ind_ctors|`;
  4. one leaf domain `L` for all leaves of all branches; 5. **`closed_inst_domb L`, i.e.
  `closedu_instance 0 pu'` — ADDED AS A CHECKER CONDITION, not derived.** It could not be derived
  inside `nested_list_semantics` as stated: its premises (`env_model`, `params_below`,
  `nested_blocks_mono`, `on_global_univs`, `fix_prems` at an arbitrary `φ`) carry no well-formedness of
  the tree declaration, and `φ` may be polymorphic, so `pu'` may legally contain `Level.lvar`
  for the typing in `fix_prems`. The rose-tree test satisfies it (`size_nested` by computation).

## Obligations generated (`nested_obligations`)

For each inner fixpoint of a branch, with the outer `f : T -> P`: nil `⊢ e_nil : Q`; cons
`l' : L, a : T, y : Q, xa : P ⊢ e_cons[g l' := y, f a := xa] : Q` (`inner_obligations`), plus the
outer obligation of each branch with the leaves replaced by a variable of type `Q` (`outer_obligation`).

## Theorems

- `Theorem nested_list_semantics_holds {cf : checker_flags} : nested_list_semantics.` (new; with
  `outer_sideb_inv`, `ctors_countb_inv`, `leaf_doms_in`).
- Premise `nested_list_semantics ->` removed (otherwise unchanged; moved after
  `nested_list_semantics_holds` in the same module): `list_nested_solutions` (now
  `guard_solutions_at list_nested_guard`), `env_model_list_nested`, `direct_model_guard`,
  `direct_consistency_guard_gen`, `direct_empty_inductive_guard`; module `NestedListGuardDirect (Z)`:
  `direct_sprop_consistency_guard`, `direct_prop_consistency_guard` (argument `hsem` dropped),
  `direct_empty_inductive_guard`; tests/Guard/RoseSizeGuardTests.v: `rose_size_model`,
  `rose_size_consistency`.
- `nested_listb` itself changed (`&& outer_sideb Σ d`); `list_nested_guardb_spec` and
  `nested_listb_shape` keep their statements.
- Print Assumptions: design/r308/PA-guard.out.txt (script PA-guard.v.txt): only the primitive axioms
  and the parameters of `Z : IZFU`, same axiom names as run 292 (44).

## Not covered

Other containers than `list` (option, pairs, vectors, user containers); mutual nesting (a tree nested
through another mutual block) and mutual inductive trees; mutual fixpoints (`mfix` must be `[d]`);
polymorphic or parameterised trees (`puinst = []`, no parameters) and lists at an open universe
instance; trees with indices or let-bound constructor arguments; inner fixpoints with extra
arguments or `rarg ≠ 0`, or nested inner fixpoints; outer fixpoints with arguments before the tree;
matches with missing branches; cofixpoints (rejected).
