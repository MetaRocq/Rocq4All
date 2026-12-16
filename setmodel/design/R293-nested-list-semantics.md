# R293 — towards `nested_list_semantics`

Status: T1 NOT completed. `nested_list_semantics` (theories/Mutual/Instance/
NestedListGuardDirect.v) is still a hypothesis of `list_nested_solutions`,
`env_model_list_nested`, `direct_*_guard` and the rose `size` test. T2 (removing
it) was therefore not done; no run-292 statement changed.

## Landed

1. `nested_listb` now requires `rarg d = 0` (`outer_okb`, theories/Guard/NestedListGuard.v).
   Without it the premise is FALSE: with a parameter before the tree a partial
   call `f a` passes `calls_only`, and `f n (node [a]) := S (f a (node [a]))`
   is accepted and has no solution in `nat`. The rose `size` test (rarg 0) is
   still accepted (`size_nested` by `vm_compute`, `make tests` rc 0).
2. Side conditions `plain_blockb` (outer matched block AND the list block) and
   stricter `list_shapedb` (cons/nil have exactly 2/0 `cstr_args`), in
   theories/Guard/NestedListGuard.v. Each closes a source of falsity or
   unprovability found by hunting the class accepted by run 292:
   - `single_declb`: the matched name is declared once in `Σ.(declarations)`.
     `genv_of` takes the outer block's lfp over the declarations AFTER its first
     occurrence, so a re-declared `list` before it makes the model's container
     differ from the one typing (and `lookup_env`) sees; nested induction
     (L1 below) is then underivable. This is the freshness of (b) below, made a
     decidable check on `Σ` instead of a new premise.
   - not propositional: proofs are `∅`, a node equals its own field, so
     well-founded recursion on VALUES fails (the lfp induction still holds, but
     every Guard-theory interface, e.g. `fix_sol_rec` `hwf`, is on values).
   - no indices, no let-ins among constructor arguments: a branch variable
     `tRel j` passed to the inner fix is then a field of the matched value; a
     let-bound list (e.g. `let y := c rose l`, `c` an earlier constant or axiom)
     need not have only children as elements, and showing it would need
     parametricity, which the set model does not have.
   The rose `size` test is still accepted.
3. `block_lfp_ind_on` (theories/Mutual/ModelLfpOn.v, Section MonoOn): induction on
   a block's least fixed point at a valuation where the block is positive, whose
   step sees the family below as the fixed point restricted to the predicate.
   This is the principle that gives well-foundedness through a container field
   (rose `node : list rose -> rose`); `gm_rec`/`rec_step` only gives an
   induction hypothesis for DIRECT recursive arguments and is satisfied by
   non-well-founded families too, so no nested induction follows from
   `env_model Σ` through its fields.

## Why the rest does not follow from the current premises

(a) Local typing. With obligations `[]` (the nested branch of
`list_nested_guard`), `fix_prems` gives semantic information (Pty) only for the
whole body, under TOTAL typed assignments of `f : Π t. P t`. Every existence
argument in the Guard theory (`fix_sol_rec` `hmem`, `fix_sol_nested` `determined`,
`ModelNestedListFix` `nil_ok/cons_ok/node_ok`, `ModelGuardedCalls` `trace`/`returns`)
needs LOCAL typing: the step at node `t` lands in `P t` when `f` is typed only on
the children of `t`. Subterm typing derivations carry no Pty (only `TPΓ` of the
body), and obtaining it would require the soundness theorem that
`guard_solutions` is a premise of (circular). The Guard theory's intended source
is obligations: `ModelGuardedCalls.list_minors` (nil/cons minors) and an outer
branch obligation with the nested call abstracted, typed in Γ without `f` and
hence semantically valid via `obligation_at`.
Needed checker change (decision): the nested branch of `list_nested_guard` must
return these obligations instead of `[]` (then `size_obligations` in the rose
test changes; its `wf_ext` premise is unaffected).

(b) Identity of the container's model. In `genv_of`, the rose block's least
fixed point is taken over `genv_of rest` (declarations after the first
occurrence of rose), so its `list` field is `(genv_of rest).g_ind list`. The
checker, the typing derivation and `env_model Σ` see `list` through
`lookup_env Σ` (first occurrence in the WHOLE list). They agree only if `list`
is not re-declared before rose, i.e. under freshness of the declarations, which
`env_model Σ` does not imply (`gm_uniq` is trivial for `lookup_env`) and which
`guard_solutions_at` does not provide. Without it the list elements of a rose
value need not be in the rose model, and the closure premise of
`block_lfp_ind_on` cannot be shown.
Needed (decision): a freshness premise (`fresh_global`-style, available at the
use site `env_model_wf_nestedc_guard` from `wf`) added to `guard_solutions_at`
/ `nested_list_semantics`, which ADDS a premise to run-292 statements.

## Next layers (exact statements and plan)

(b) is now handled by `single_declb`. (a) is the blocking point: with
obligations `[]`, local typing is not derivable (see above). The plan below
turns the nested branch of `list_nested_guard` into an obligation generator,
mirroring the base guard (`FixShape.branch_obligation`, whose semantic link is
`ModelFixSol` Section FixProp `hobm`/`step_prop`).

N0 (checker, decidable). For `nested_listb Σ [d] = true`, `guard_obligations`
returns, for each inner fix occurrence `tApp _ _ _ A B (tFix [e] 0) (tRel j)` in
an outer branch (fields Δ, `P` the fix codomain as in `motive_return`, `Q` the
inner codomain `e.(dtype)` = `Π l : list X. Q l`):
  - `ModelGuardedCalls.nil_minor`: `Γ, Δ ⊢ nil body : Q nil`;
  - `cons_minor`: `Γ, Δ, a : X, l : list X, x : P a, y : Q l ⊢ cons body[f a := x, g l := y] : Q (cons a l)`;
  - outer: `Γ, Δ, z : Q (tRel j) ⊢ branch body[(fix …) (tRel j) := z] : P (node Δ)`.
  `size_obligations` in the rose test then changes from `[]` to these three.
N1 (abstraction): for `calls_only`-shaped `t`,
  `interp g v (ctx_env 1 [r] E) t ≡ interp g v (tenv_cons (r a) E') (abstract t)`
  where `abstract` is N0's replacement (by induction on `t`, the only binder
  case is `tApp`, so no weakening beyond `lift` of the non-occurring parts).
N2 (inner fold): for `l ∈ g_ind list [X]` (head genv), with `r a ∈ P a` for
  all elements, the inner fix has the unique solution `fold` (`ModelNestedListFix.fold`)
  and `fold r l ∈ Q l`; existence by `em_rec` on the list block (direct
  recursion on the tail), membership by the minors (N0) via `obligation_at`.
N3 (nested induction at `genv_of`): `single_declb`, `plain_blockb`,
  `lookup_env Σ kn = Some (InductiveDecl mdecl)` ⇒
  `forall P, (forall x, x ∈ g_ind rose -> (forall a, a ∈elements of x's list fields -> P a) -> P x) -> forall x ∈ g_ind rose, P x`;
  proof: split `Σ.(declarations)` at the unique occurrence (constant and other
  inductive heads do not change `g_ind kn`), `ind_of` = `fib (bbnd …) (block_lfp …)`
  (`block_noocc` false), `block_lfp_ind_on` (landed), and N2-style list
  induction for "every element of `l ∈ list (fib R)` is in `fib R`".
N4 (assembly): `fix_sol_rec` (ModelFix, already in the direct Core) with
  `m := fun _ => 1`, `child a t := a is an element of a list field of t`,
  `hwf` from N3, `hmem` from the outer obligation + N1 + N2, `hloc` from N1
  and `ModelNestedListFix.run_local`; `hrel/hstrip/hok/hbody` from `fix_prems`
  as in `ModelGuardedCalls.ordinary_fix_headok/ordinary_fix_bodies`.
  Result: `nested_list_semantics_holds : nested_list_semantics`, then T2.
