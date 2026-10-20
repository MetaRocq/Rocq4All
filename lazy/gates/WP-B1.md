# WP-B1 — front end and weak-head readback on `Ast.term` (packet)

Branch `lp-B1` (from `lazy-port` at `0fc663345`), worktree
`../Rocq4All-lp-B1`.  Templates (read only): il2 `TransSyntax.v:50-160`,
`TransTables.v:263-520`, `TransIndex.v`, `TransPcuicFast.v:124`,
`TransPipeLazy.v`, `ILLazyDecode.tdec`.  Definitions only; nothing in
`lazy/il2` or `EngineSpec.v` changed.

## What was done

| file | lines | contents |
|---|---|---|
| `lazy/theories/LazyIndex.v` | 253 | il2's `TransIndex.v` (arrays, kername-keyed index/sets, merge sort, dedup lists) with its lemmas, the `TransSyntax` import replaced by `index_of` |
| `lazy/theories/LazyFront.v` | 657 | the declarations as the driver reads them (`lz_*`, copies of `TemplateConversion.v:51-56,87-88,119-148`), atoms, leaves, `case_view`, tables/readings/flags, the translation `trans_at`, the δ closure, `lazy_front` |
| `lazy/theories/LazyReadback.v` | 245 | `trbw`, `il_to_tterm` |
| `lazy/theories/LazyEngine.v` | 52 | `reduce_front`, `reduce_run`, `reduce_readback`, `reduce` |
| `lazy/theories/LazyEngineTests.v` | 313 | 39 `vm_compute` tests |

`lazy/_RocqProject.in` lists the five files.  Three commits (front end;
readback and engine; tests) plus this packet.

Main definitions (`T := Ast`, `E := Ast.Env`):

```
lazy_front   : E.global_declarations -> E.context -> T.term -> option lazy_prog
mk_lazy_prog : E.global_declarations -> E.context -> policy -> T.term -> lazy_prog
trans_at     : E.global_declarations -> tables -> nat (level) -> policy -> nat (depth) -> T.term -> il
leaves_at    : nat (level) -> E.global_declarations -> nat (depth) -> T.term -> list leaf
case_view    : E.global_declarations -> case_info -> T.predicate T.term -> list (T.branch T.term)
               -> option (list (list (aname * option T.term)))
atom_body    : E.global_declarations -> E.context -> latom -> option T.term
closure      : E.global_declarations -> E.context -> nat -> T.term -> cstate
lazy_tables  : lists -> tables
lazy_readings: lists -> tables -> readings
lazy_mreadings : E.global_declarations -> lists -> readings -> mreadings
lazy_flags   : (nat -> option T.term) -> flags
lazy_checks  : bool -> bool -> nat -> il -> list (option il) -> bool
trbw         : tvalue -> option il            (with trbw_atom : tatom -> option il, trbws)
il_to_tterm  : tables -> nat -> il -> T.term
reduce       : nat -> E.global_declarations -> E.context -> T.term -> option T.term
```

`lazy_prog` carries `lp_goal lp_lists lp_tb lp_rd lp_mr lp_ng lp_F lp_body
lp_gcode lp_glob lp_code lp_ok`; `lp_glob g := strip (lp_gcode g)`.

`reduce n Σ Γ raw` = `lazy_front Σ Γ raw`, then `whnf (lp_F P) (lp_mr P) n
(tlink (lp_F P) (lp_mr P) (lp_gcode P) (lp_ng P) n) (lp_code P) []`, then
`None` if `is_bot`, else `option_map (il_to_tterm (lp_tb P) 0) (trbw v)`.

## The translation table (every constructor of `Ast.term`)

Also in `LazyFront.v` above `Section Trans`.

| `Ast.term` | IL | readback |
|---|---|---|
| `tRel k`, `k < d` | `Irel k` | `tRel k` |
| `tRel k`, `k >= d` | `Iatom (AHyp (k-d))`; δ body `lift (S j) 0 b` iff `Γ[j]` has body `b` | `tRel (j + d)` |
| `tSort s` | `Iatom (ASort s)` | `tSort s` |
| `tConst c u` | `Iatom (AConst c u)`; δ body `subst_instance u b` iff `cst_body = Some b` | `tConst c u` |
| `tInd i u` | `Iatom (AInd i u)` | `tInd i u` |
| `tConstruct i k u` | `Ictor` entry `(i,k,u)`; readings from `lz_constructor` | `tConstruct i k u` |
| `tCast t _ _` | stripped | — |
| `tProd`/`tLambda` | `Iprod`/`Ilam`, same `aname` | same |
| `tLetIn na b A t` | `Ilet na (delay b) A t` | `tLetIn` |
| `tApp f args` | `mkIApps f (map delay args)` (binary fold) | `mkApps` (flattened); `tApp f []` reads back `f` |
| `tCase ci p c brs` | `Icase`: `ci_ind_i` = entry `(ind, frozen)`, `ci_npar_i = ci_npar`, `ci_rel_i = ci_relevance`, `ci_inst_i` = entry `(puinst, option_map length pinvert)`, `ci_pnames = pcontext`; pars `pparams ++ pinvert`; contexts from `case_view` (frozen: names only) | alias → `ind`; pars split by the instance entry; `bcontext := map fst ctx` |
| `tProj p c` | `Iproj` entry `p` | `tProj p` |
| `tFix mfix i` | `Ifix` (dname, type, rarg, body under `#|mfix|`) | `tFix` |
| `tCoFix mfix i` | `mkIApps (Iatom (ACofix (map (dname, rarg) mfix) i))` of `[delay type; λ^#|mfix| (AHole). body]` per component | `tCoFix mfix i` applied to the rest |
| `tVar`, `tEvar`, `tInt`, `tFloat`, `tString`, `tArray` | declined (leaf `Lbad`; placeholder `Iatom 0`) | — |

Policy: il2's `lazy_policy` (delay unless `tRel/tSort/tConst/tInd/
tConstruct/tLambda/tProd`); branch let-bodies strict (il2 C324).  Flags:
β ζ ι fix on, `f_delta g` iff atom `g` has a body, every projection on.

### Decisions on Q2/Q3 and the other encodings (plan §2.2/§2.3, §10)

- **Q3 `pinvert`: encoding (a), with the shape in the instance entry.**
  The indices are appended to the IL parameter list (they live where the
  parameters do, `Ast.v:20-22`; reductions in them are `cr_case_par`, the
  image of `ra_case_ind`).  The split is NOT at `ci_npar_i` as the plan
  sketched: the instance table entry is `(puinst, option_map length
  pinvert)`, so the readback splits exactly and tells `None` from `Some []`
  (the driver's neutral comparison branches on that, `TemplateConversion.v:
  695`; quoted ordinary matches have `None`).  `ictx_subst` substitutes
  `List.rev (pparams ++ indices)` under a branch context, so the branch
  let-bodies refer to the parameters behind the `m` indices
  (`lz_param_rels n m`).  Encoding (b) (indices folded into the predicate)
  was rejected: the indices would have to be lifted under the
  `#|pcontext|` binders, which is not structural recursion on the input,
  and nested `pinvert`s compose lifts at different cutoffs.
- **Q2 cofixpoints: inert** as planned; the encoding binders' domain is a
  dedicated δ-off atom `AHole` (no IL rule fires inside it); the types are
  `delay`ed like arguments.
- **Irrelevant cases frozen** by the alias entry `(ind, true)`; also frozen
  (only possible on untyped input): an undeclared inductive, or a branch
  whose context `lz_fields_context` cannot build (wrong name count, more
  branches than constructors, parameter count mismatch).
- **Branch let-bodies** are `lz_fields_context ind puinst md cd
  (lz_param_rels n m) bcontext` (the driver's computation with the
  parameters as de Bruijn indices): instance substituted at translation
  time (il2's `mono_br`/`transO` disappear), the block's inductives
  substituted, let-bound parameters expanded.  These terms are not
  subterms of the input, so `leaves_at`/`trans_at` take a level, run at
  `S #|Σ|` (on a well-founded environment a constructor's context mentions
  only older inductives); reaching level 0 is a decline (`Lbad`).

## Checks

- `opam exec --switch=plazy-dev -- make -C lazy clean; opam exec
  --switch=plazy-dev -- make -j8 lazy`: rc 0, 32 files (26 il2 +
  EngineSpec + the five), 44 s wall.
- `grep -n "Admitted\|admit\." lazy/theories/*.v lazy/il2/*.v`: empty.
  `grep -n "^Axiom\|^Parameter" lazy/theories/*.v` outside `EngineSpec.v`:
  empty.
- `Print Assumptions` (scratch file): `reduce`, `lazy_front`,
  `il_to_tterm`: `PrimString.string`, `PrimInt63.int`, `PrimFloat.float`
  (the primitive types of `Ast.term`, in the driver's set); `trbw`:
  `Closed under the global context`.
- Tests (`LazyEngineTests.v`, all `vm_compute. reflexivity.`, about 2 s):
  β (`lz_beta`, `lz_nested_app`), ζ, δ (`lz_delta`, `lz_delta_chain`: a
  body mentioning an older constant, `lz_opaque`), cast, local definition,
  de Bruijn hypotheses (`lz_hyp_neutral`, `lz_hyp_lift`: the
  `lift (S j) 0`, `lz_hyp_under_binder`), ι (`lz_iota`, `lz_iota_scrutinee`,
  `lz_neutral_case`, `lz_iota_let_field`: a let-bound constructor field, `lz_iota_let_field_inv`,
  `lz_iota_let_param(_inv)`: a let body reading the parameter, with and
  without a stored index,
  `lz_iota_param`: a parameterised inductive), fix (`lz_fix`,
  `lz_fix_blocked`, `lz_fix_unfolded_pap`, `lz_fix_short`), projection,
  cofix (`lz_cofix_inert`, `lz_cofix_proj_stuck`, `lz_cofix_proj_wrapper`
  through a test-local wrapper doing `cumul_cofix_proj`'s unfolding),
  stuck singleton (`lz_singleton_frozen`: frozen even on the constructor,
  `lz_singleton_frozen_hyp`), `pinvert` (`None`, `Some []`, `Some [_;_]`
  read back exactly, `lz_pinvert_iota`), weak head (`lz_lambda_whnf`,
  `lz_thunk_reads_back_as_code`: `box (id true)` stays, `lz_beta_closure_env`),
  declines (`tVar`, an inner `tEvar`) and fuel 0.  The driver's own tests
  that use `tVar "unknown"` are not mirrored (declined here: untyped).
- Extraction smoke test (scratchpad `extr/`, not committed):
  `Separate Extraction reduce` plus three test inputs on `plazy-dev`: 74
  OCaml modules; the only axioms are the three primitive *types*
  (patched to `unit` for the test); `ocamlfind ocamlopt` builds; the
  binary prints `Some` for β, cofix-under-projection (via the wrapper) and
  the thunk readback, and the β and cofix answers equal `tru`.  No
  extraction directive was used (`Thunk` extracted as the Rocq closure
  type; the `Tthunk` ghost kept, which `trbw` reads).

## Acceptance criteria (plan §5, WP-B1)

1. *Builds*: met (above).
2. *Tests pass*: met, 39 examples (the plan said "30 lines"; the file is
   longer because each encoding gets a test).
3. *Every constructor of `Ast.term` has a documented translation or
   decline*: met, the table above and in `LazyFront.v`.
4. *`reduce`'s type is the spec's*: met, `LazyEngine.reduce_has_spec_type
   : nat -> Ast.Env.global_declarations -> Ast.Env.context -> Ast.term ->
   option Ast.term := reduce` (`EngineSpec.v` Part C, `Parameter reduce`).
5. *Nothing in the IL changed*: `git diff 0fc663345 -- lazy/il2
   lazy/theories/EngineSpec.v` is empty.

## Deviations

- `trbw` is not `tdec` read as a function on one point: a `Tpap` of a
  λ-nest (skip off) or of a fixpoint unfolded on a constructor (skip on,
  more than `rarg` arguments) is decoded as the nest's remaining binders
  with the arguments bound, the β/ι-fix reduct of `tdec`'s decoding.
  Without it the engine answered `(λa b. a) (id true)` unchanged, a
  β-redex, not `whnf_s`.  `pap_ok` (`ILLazyInv.v:46-55`) guarantees the
  shape.  So WP-D3's soundness lemma is `twf v -> tdec v T -> trbw v =
  Some u -> ired T u` (not `tdec v u`); `trbw_mono` is unaffected (no
  `Thunk.force` is read).
- The δ closure is a depth-first search numbering atoms in post-order
  (il2: worklist, then a sort by C28's key with `decl_info`); the order is
  checked by `lazy_checks` (`glob_below_b`'s condition, decided on
  `lp_gcode`; `strip` keeps atoms).  Its bound is a positive step count
  (`closure_bound = 2^30`, halving recursion with early exit) rather than
  il2's `Nat.pow 2 20`, so `vm_compute` never builds a unary bound.
- Constants are looked up linearly (`lz_lookup`, the driver's
  `template_lookup`) once per visited atom; il2 builds an `EnvMap` of Σ
  per call (C40).  B2 should measure whether this matters.
- The pinvert split uses the instance entry, not `ci_npar_i` (above).
- `eqb` on `aname` is written out (`eqb_aname`): `eqdec_binder_annot` is
  `Qed`-opaque and would block `vm_compute`.

## What B2, A2a and the D phase must know

- B2: the stages are `reduce_front` / `reduce_run` / `reduce_readback`;
  the per-call front end recomputes the closure, the tables and
  `case_view` (twice per case node: leaves and translation).  Keep the
  `Tthunk` ghost at extraction (no `Extraction Implicit Tthunk [1]`), map
  the primitive types.  The cofix-under-projection step is the wrapper's
  (test-local version `LazyEngineTests.reduce_w`).
- A2a (FixRel): `fd_type` is the translated `dtype`: same `aname`s, casts
  stripped, `Ithunk` never on the `Iprod`/`Ilet` spine (only inside
  argument positions and let definitions), so reading the `rarg`-th
  `Iprod` binder skipping `Ilet`s equals `template_telescope_binder`
  except through a `tCast` (which the driver does not see through).
  Open point for the planner: when the telescope is not syntactic (a
  `dtype` that is a constant unfolding to a product), the driver answers
  `None`; whatever `fix_rel_ok` does there (block or unfold), L1's
  `whnf_s` needs a matching neutral or a front-end normalisation of the
  type.
- D2: `lazy_checks` decides no declined leaf, the closure finished, every
  code `iscoped` (closed, `ifix_ok`, atoms `< ng`), δ codes mention only
  smaller atoms; `lp_glob = strip ∘ lp_gcode` by definition.  Frozen-by-
  failure cases and the level bound are untyped-only (to be shown under
  `wf`).
- D3: `trbw`'s head normality relies on the pap rule above; `il_to_tterm`
  inverts `trans_at` modulo casts, `tApp f []`, and the frozen alias.

## Reviewer, look closely at

- `case_view` and `lz_param_rels`: the de Bruijn arithmetic of the branch
  let-bodies behind the appended indices (tested by
  `lz_iota_let_param_inv`: a let body reading the parameter behind one
  stored index).
- `trbw`'s `Tpap` clauses (environment order `rev args ++ es`, and
  `fix_env_dec`'s component order against `tfix_env_from`).
- `closure_step`'s post-order and that a cycle (non-wf Σ) is declined by
  the `atoms_of (gcode g) < g` check.

## Fix-up after review (APPROVE WITH CHANGES)

- Merged `lazy-port` at `000f3022f` (C1's `TemplateRed.v`,
  `OriginSyntactic.v`; the new build order: `lazy` after `safechecker`).
- **C1 alignment.**  `LazyFront` imports `TemplateRed` (not `Import`ed;
  qualified names).  `lz_lookup := TemplateRed.tred_lookup`,
  `lz_inductive := TemplateRed.tred_inductive`, and `lz_fields_context`
  calls `TemplateRed.tred_branch_context` (argument order of the driver's
  `template_fields_context`; `lz_fields_context_eq`, by reflexivity).  The
  branch fields are therefore restored at the declaration's ABSTRACT
  instance and then instantiated, as `red1t`'s `rt_iota` reads them.  The
  copied helpers (`lz_context_values*`, `lz_subst_context`,
  `lz_context_names`, `lz_parameter_values`, `lz_inductive_subst`) are
  gone.  `tred_predicate_context` and `tred_fix_relevance` are not used by
  B1: the IL has no predicate context, and the fix relevance is A2a's rule
  on `fd_type`.
- **Spec clause** (separate commit, `EngineSpec:`): `whne_s` gains
  `ws_proj_cofix`, `tProj p u pars s (mkApps (tCoFix mfix idx) args)`,
  the driver's head (Q2), and the Part B header now names two extra
  neutrals.
- **Reviewer's edge cases**: `lazy/theories/LazyEngineEdgeTests.v`, the
  reviewer's `RvB1Tests.v` with a header (23 examples).  `rv_fix_const_type`
  expects the pre-A2a answer (unfolded); A2a's FixRel blocks a fixpoint
  whose type is not a syntactic telescope and must update it.
