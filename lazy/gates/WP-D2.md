# WP-D2 packet: front-end facts

Branch `lp-D2` (from `lazy-port` @ 2181f5284; `lazy-port` re-merged twice, last
at 866e4e632, so D1 and D3 are both in). New files, registered at the end of
`lazy/_RocqProject.in`:

- `lazy/theories/LazyFrontFacts.v`: the closure invariants, the table
  inversion on members, `front_facts`, `lazy_front_facts`.
- `lazy/theories/LazyFrontTotal.v`: code scoping (`code_ok`), the search's
  termination and post-order (`closure_done`, `Inv2`), `lazy_front_some`.
- `lazy/theories/LazyFrontEnv.v`: `tsyn`, `below`, `env_ok`, the rank,
  `front_small`, `lazy_front_total_syn`.
- `lazy/theories/LazyFrontOk.v`: the WP-D1 review's packaging (`pfrag`,
  `leaf_ok`, `front_ok`) and the final theorems.

No front-end, core, D1 or D3 file changed. `EngineSpec.v` is unchanged.

## The interface (LazyFrontOk.v; the shape the D1 review asked for)

```coq
Definition pnode Σ t := rnode Σ t && match t with
  | tCoFix [] _ => false
  | tFix mfix i => Nat.ltb i #|mfix| && forallb (fun d => is_some (tred_telescope_binder d.(rarg) d.(dtype))) mfix
  | _ => true end.
Definition pfrag Σ := htest (pnode Σ).
Lemma pfrag_rfrag Σ t : pfrag Σ t = true -> rfrag Σ t = true.
Lemma pfrag_tfront_clean Σ t : pfrag Σ t = true -> tfront_clean t = true.
Lemma pfrag_tsyn Σ t : pfrag Σ t = true -> tsyn t = true.

(* Section Record: Variables Σ Γ lvl tb rd glob F body L. *)
Definition leaf_ok l := leaf_inv tb l /\ match l with
  | Lbad => False
  | Latom a => f_delta F (tb_atom tb a) = is_some (atom_body Σ Γ a) /\
      forall v, atom_body Σ Γ a = Some v -> glob (tb_atom tb a) = ts 0 v /\ pfrag Σ v = true /\
        Forall L (leaves_at lvl Σ 0 v) /\ (forall c u, a = AConst c u -> closedn 0 v = true)
  | Lind i false => forall md id, tred_inductive Σ i = Some (md, id) -> decl_ok Σ md id
  | Lctor i k u => cr_ind rd (tb_ctor tb i k u) = tb_ind tb i false /\ cr_c rd (tb_ctor tb i k u) = k
  | Lproj p => pr_ind .. = tb_ind tb (proj_ind p) false /\ pr_npars .. = proj_npars p /\ pr_arg .. = proj_arg p
  | Lind _ true | Linst _ _ => True end.
Record front_ok := { fo_leaf : forall l, L l -> leaf_ok l; fo_flags : F = lazy_flags body }.

Theorem front_ok_hyps : front_hyps Σ Γ lvl tb rd glob F L.                 (* D1's record, all 9 fields *)
Theorem front_ok_LIs ls : (forall l, In l ls -> L l) -> LIs tb ls.           (* D3 *)
Theorem front_ok_atom_hyp j : L (Latom (AHyp j)) -> f_delta F (tb_atom tb (AHyp j)) = false -> j < #|Γ| ->
  option_map decl_body (nth_error Γ j) = Some None.                          (* Hatoms, AHyp *)
Theorem front_ok_atom_const c u cb : L (Latom (AConst c u)) -> f_delta F (tb_atom tb (AConst c u)) = false ->
  tred_constant Σ c = Some cb -> cb.(cst_body) = None.                        (* Hatoms, AConst *)
Theorem front_ok_case Σ Γ lvl tb rd glob F body L ci p brs : front_ok .. ->
  L (Lind ci.(ci_ind) (is_frozen (case_view Σ ci p brs))) -> case_ready Σ ci p brs = true ->
  let e := tb_ind_of tb (tb_ind tb ci.(ci_ind) (is_frozen (case_view Σ ci p brs))) in
  exists md id, tred_inductive Σ (fst e) = Some (md, id) /\ id.(ind_relevance) = if snd e then Irrelevant else Relevant.
                                                                             (* Hcase *)
(* Section Front: Variables Σ Γ, Hypothesis HE : env_front Σ Γ. *)
Theorem lazy_front_ok t P : lazy_front Σ Γ t = Some P ->
  front_ok Σ Γ (front_level Σ) (lp_tb P) (lp_rd P) (lp_glob P) (lp_F P) (lp_body P) (tbl_mem (lp_lists P)).
Theorem lazy_front_total t : pfrag Σ t = true -> front_small Σ Γ t ->
  exists P, lazy_front Σ Γ t = Some P /\ front_facts Σ Γ t P /\ front_ok Σ Γ (front_level Σ) .. (tbl_mem (lp_lists P)).
```

`decl_ok` is D1's `fh_decl` body. `fh_ind_inj` follows from `leaf_inv`. The
program-leaf predicate is the table membership `tbl_mem (lp_lists P)` (an atom
of `l_atoms`, a constructor of `l_ctors`, and so on, never `Lbad`). It implies
D1's `L` (via `front_ok_hyps`) and D3's `LIs` (via `front_ok_LIs`).
`front_facts` additionally exports `fo_mem_goal` (the goal's leaves are
members), `fo_mem_body` (so are the leaves of a member atom's body),
`fo_code`, `fo_body`, `fo_gcode`, `fo_glob`, `fo_scoped`, `fo_gcode_ok`,
`fo_glob_below`, `fo_atom_lt`, `fo_atom_of`, `fo_nodup` and `fo_delta_out`.
These are the facts D4 needs for `tlink`/`eval_halts`/`whnf_sound`
(`gcode_ok`, `glob_below`, `iscoped` of the code).

### Environment conditions (`env_front Σ Γ`, the hypothesis of the two front-end theorems)

```coq
Record env_front Σ Γ := {
  ef_const : forall c cb b u, lz_lookup Σ c = Some (ConstantDecl cb) -> cst_body cb = Some b ->
    pfrag Σ b@[u] = true /\ closedn 0 b@[u] = true /\ below Σ (ilev Σ c) b@[u] = true;
  ef_hyp : forall j d b, nth_error Γ j = Some d -> decl_body d = Some b -> pfrag Σ (lift (S j) 0 b) = true;
  ef_view : forall ci p brs ctxs, case_view Σ ci p brs = Some ctxs -> forall ctx, In ctx ctxs ->
    forall pre na b post, ctx = pre ++ (na, Some b) :: post ->
    tsyn b = true /\ closedn (#|post| + (#|pparams p| + #|case_indices p|)) b = true /\
    below Σ (ilev Σ (inductive_mind ci.(ci_ind))) b = true;
  ef_decl : forall ind md id, tred_inductive Σ ind = Some (md, id) -> decl_ok Σ md id }.
```

`ilev Σ kn` is a declaration's position counted from the oldest. `below Σ n t`
says that every transparent constant `t` mentions, and every declared inductive
it matches on, sits below position `n`. That is the acyclicity of δ, and it
bounds the nesting of the branch let-bodies by the front level `S #|Σ|`.

### The size hypothesis: `front_small`

```coq
Definition front_small Σ Γ t := closure_cost Σ Γ (front_level Σ) t (front_reach Σ Γ t) <= Pos.to_nat closure_bound.
```

`front_reach` is the set of atoms reachable from the goal through δ bodies (a
finite list, from the rank). `closure_cost R = 1 + #rootkids + Σ_{a∈R} (2 +
#kids a)` is the search's exact step budget (`meas_done`). A hypothesis is
**needed**: `closure_bound` is a fixed constant (2^30), so on a large enough
environment the search runs out of steps and the front end declines. L3
(`reduce_total`, which has no size premise) therefore needs one of two things.
Either EngineSpec's L3 gains this premise, or the closure's step bound is taken
from `reduce`'s fuel `n` (for example `Pos.of_succ_nat n`). With the second
choice L3 is hypothesis-free: `lazy_front_some` is stated for the generic bound
via `closure_done`, and the bound only enters through `fi_cost`. That changes
B1's `LazyFront.closure` and D4's `reduce_mono` (the search is monotone in its
bound: `iter_stable`). The decision belongs to the planner.

## Lower layers (for reuse)

- `lazy_front_facts : lazy_front Σ Γ t = Some P -> front_facts Σ Γ t P`
  (LazyFrontFacts.v). No hypothesis.
- `lazy_front_some : front_input Σ Γ t R rank -> exists P, lazy_front Σ Γ t = Some P /\ front_facts Σ Γ t P`
  (LazyFrontTotal.v). `front_input` asks for: `R` contains the goal's atoms
  and is closed under δ bodies; `rank` decreases along δ bodies on `R`; the
  cost fits the bound; no `Lbad` among the leaves of the goal and of the
  bodies; `fixok_at` (index in range, telescope binder) for the goal and the
  bodies, branch let-bodies included.
- `code_ok`: the code of a term whose leaves are not `Lbad` (atoms in a given
  set) and whose fixpoints are `fixok_at` is `iclosed`, `ifix_ok` (hence
  D3's `fd_tele_ok` on every fixpoint), with its atoms in that set.
- `closure_done`, `Inv2`: the depth-first search finishes within
  `closure_cost R` steps and emits children before parents. The emitted
  order is the linker's order (`glob_below`).
- `lazy_front_total_syn` (LazyFrontEnv.v): `env_ok Σ ->` (hypothesis bodies
  `tsyn`) `-> tsyn t = true -> front_small Σ Γ t -> exists P, ..`, using the
  rank `front_rank` (`S (ilev c)` for a transparent constant,
  `S (#|Σ| + (#|Γ| - j))` for a let-bound hypothesis `j`, otherwise `0`).

## Print Assumptions

For `lazy_front_facts`, `lazy_front_some`, `lazy_front_total_syn`,
`lazy_front_ok`, `lazy_front_total`, `front_ok_hyps`, `front_ok_LIs`,
`front_ok_atom_hyp`, `front_ok_atom_const`, `front_ok_case`, `pfrag_rfrag`,
`pfrag_tfront_clean`, `pfrag_tsyn`, `code_ok` and `closure_done`, the result
is the same each time:

```
Axioms:
PrimString.string : Set
PrimInt63.int : Set
PrimFloat.float : Set
```

These are the primitive types of `Ast.term`, a subset of the driver set. The
`lazy` sub-project has no `Admitted`, `admit` or `Axiom`.

## D3's obligations

1. **Telescope check in `lp_ok`, on typed input**: this is discharged
   relative to `pfrag`. `pnode` carries `tred_telescope_binder (rarg d)
   (dtype d) <> None` and the index bound for every `tFix`. `ef_view` and
   `tsyn` carry them for the branch let-bodies, and `code_ok` turns them into
   `ifix_ok` (`fix_hdr_ok`, `fd_tele_ok`) of the goal's and every δ body's
   code (`tele_okb_itele`). The front end then answers `Some`
   (`lazy_front_total`). The typed side (`pfrag Σ (trans t)`) remains; see
   below.
2. **`LIs tb (leaves_at …)`**: done by `front_ok_LIs`, for any leaf list in
   `L`. The goal's leaves are in `L` by `fo_mem_goal`, δ bodies' leaves by
   `fo_mem_body`/`leaf_ok`. For reducts, D1's `Inv` keeps the leaves in `L`
   along `red1t`.
3. **Table halves of `Hatoms`**: `front_ok_atom_hyp` and
   `front_ok_atom_const`, with `j < #|Γ|` and "declared" as the typing-side
   premises. `ASort`, `AInd` and `ACofix` are typing or shape facts for D4.
   "Never `AHole`" is not a table fact: `AHole` is a table member whenever a
   cofixpoint occurs (it is the encoding's binder domain). That a visited head
   is never `AHole` follows from the shape of `trans_at` (heads of translated
   spines are the translations' head atoms). This is D4's, on `u = strip (ts
   t')`.
4. **Table half of `Hcase`**: done by `front_ok_case`. The frozen bit is
   `Irrelevant` exactly when `case_ready` holds (`case_view_relevance`).
5. **`tfront_clean`**: done by `pfrag_tfront_clean`.

## What remains (precisely)

- (R1) `pfrag decls (trans t)` for `typing Σ Γ t A`, with
  `trans_global_decls Σ = Some decls`. The fixpoint parts follow from
  `wf_fixpoint_binder` + `tred_telescope_binder_trans`, the cofixpoint part
  from `nth_error`, the declined constructors from the absence of typing rules.
  It needs `case_ready` on EVERY case: `tred_inductive decls` from
  `declared_inductive` (the converse of `tred_inductive_trans`), and the
  parameter, predicate-context and branch-context lengths from
  `wf_predicate`, `wf_branches` and `case_branch_typing`. The latter is the
  unconditional `case_shape_ready` variant the D1 review asked for. Not done.
- (R2) `env_front (trans decls) (trans_local Γ)` from `wf Σ` and
  `wf_local Σ Γ`:
  - constant bodies are `pfrag` (R1 in the prefix environment), closed
    (`declared_constant_closed`), and `below` (typed in the prefix
    environment, so they only mention older declarations; needs the fresh
    names of `on_global_decls`);
  - `ef_hyp` is R1 on `wf_local` plus `rfrag_lift`/`tele_lift`;
  - `ef_view` and `ef_decl` come from `on_inductive`/`on_constructor`
    (constructor and parameter let bodies typed in the prefix environment,
    closed).

  Not done.
- (R3) `front_small`, the size hypothesis above. It is not dischargeable; it is
  a planner decision.

## For D4

- Instantiate D1 with `L := tbl_mem (lp_lists P)`, `tb := lp_tb P`,
  `rd := lp_rd P` (`mr_rd (lp_mr P) = lp_rd P` is `fo_mr`),
  `glob := lp_glob P`, `F := lp_F P`, `lvl := front_level Σ`. Then
  `front_ok_hyps` gives `front_hyps`.
- `eval_halts`/`whnf_sound` premises: `fo_gcode_ok` (`gcode_ok` with
  `ng := lp_ng P`), `fo_glob_below`, `fo_scoped` (`iclosed 0`, `ifix_ok`,
  atoms `< lp_ng P` of `lp_code P`), and `fo_code` (the code is
  `trans_at … lazy_policy 0 t`).
- L3 needs R1, R2 and the R3 decision.
- Name change: the builder-level record is `front_facts` / `lazy_front_facts`
  (it was called `front_ok` in drafts). `front_ok` / `lazy_front_ok` is now
  the packaged interface.

---

# Run 2 (planner decisions: R3 = bound from the fuel; R2; R1 goes to D4)

## R3: the search bound comes from the fuel (EngineSpec unchanged)

The B1 change is minimal. `LazyFront.closure`, `mk_lazy_prog` and `lazy_front`
now take the step bound `p : positive` as their first argument. A new
definition `front_bound n := Pos.mul closure_bound (Pos.of_succ_nat n)` gives
`2^30 * (n+1)` steps, and `LazyEngine.reduce_front` now takes `n`:

```coq
Definition reduce_front (n : nat) Σ Γ raw : option lazy_prog := lazy_front (front_bound n) Σ Γ raw.
(* reduce n Σ Γ raw := match reduce_front n Σ Γ raw with Some P => reduce_readback P (reduce_run n P) | None => None end *)
```

Since the bound is at least 2^30 for every `n`, B1's and the edge tests
(fuel 100) are unchanged and green. Both functions are computable; no axiom is
added. Extraction realises `Pos.mul` and `Pos.of_succ_nat` natively. The
latter is linear in `n` once per call unless `nat` is extracted as `int`, in
which case it is O(1) after realisation.

Statements (LazyFrontOk.v §5):

```coq
Theorem closure_mono p p' Σ Γ lvl t : Pos.to_nat p <= Pos.to_nat p' ->
  cs_done (closure p Σ Γ lvl t) = true -> closure p' Σ Γ lvl t = closure p Σ Γ lvl t.
Theorem lazy_front_mono p p' Σ Γ t P : Pos.to_nat p <= Pos.to_nat p' ->
  lazy_front p Σ Γ t = Some P -> lazy_front p' Σ Γ t = Some P.
Theorem reduce_front_mono n n' Σ Γ raw P : n <= n' ->
  reduce_front n Σ Γ raw = Some P -> reduce_front n' Σ Γ raw = Some P.          (* for L2 *)
Theorem reduce_front_total Σ Γ t : env_front Σ Γ -> pfrag Σ t = true ->
  exists n0 P, forall n, n0 <= n -> reduce_front n Σ Γ t = Some P /\ front_facts Σ Γ t P /\
    front_ok Σ Γ (front_level Σ) (lp_tb P) (lp_rd P) (lp_glob P) (lp_F P) (lp_body P) (tbl_mem (lp_lists P)).  (* for L3 *)
```

`front_small` is now a lemma, not a hypothesis. Its `n0` is the search cost
over the reachable atoms (`closure_cost … (front_reach Σ Γ t)`). The lower
layers take the bound as a parameter: `lazy_front_facts p`, `lazy_front_some …
p` (with `closure_cost … R <= Pos.to_nat p`), `lazy_front_total_syn p`,
`lazy_front_ok bnd`, `lazy_front_total bnd`.

## The `pfrag` statement D4 targets (R1, D4's)

```coq
Definition pnode Σ t := rnode Σ t && match t with
  | T.tCoFix [] _ => false
  | T.tFix mfix i => Nat.ltb i #|mfix| && forallb (fun d => is_some (tred_telescope_binder d.(B.rarg) d.(B.dtype))) mfix
  | _ => true end.
Definition pfrag Σ : T.term -> bool := htest (pnode Σ).
(* D4: forall φ Γ t A, typing (Σ.1, φ) Γ t A -> pfrag decls (trans t) = true *)
```

`rnode` is D1's: no cast, `tVar`, `tEvar`, primitive or array; `mkApps`-normal
`tApp`; every case `case_ready`.

## R2: `env_front` from the declarations (partial)

- `LazyFrontRaw.v`: a raw form of the condition, on the declarations as they
  stand:

  ```coq
  Record env_raw Σ := {
    er_const : lz_lookup Σ c = Some (ConstantDecl cb) -> cst_body cb = Some b ->
      pfrag Σ b = true /\ closedn 0 b = true /\ below Σ (ilev Σ c) b = true;
    er_params : tred_inductive Σ ind = Some (md, id) -> ind_params md = pre ++ d :: post -> decl_body d = Some b ->
      pfrag Σ b = true /\ closedn #|post| b = true /\ below Σ (ilev Σ (inductive_mind ind)) b = true;
    er_args : tred_inductive Σ ind = Some (md, id) -> In cd (ind_ctors id) -> cstr_args cd = pre ++ d :: post ->
      decl_body d = Some b -> pfrag Σ b = true /\
      closedn (#|post| + #|ind_params md| + #|ind_bodies md|) b = true /\ below Σ (ilev Σ (inductive_mind ind)) b = true }.
  Definition ctx_raw Σ Γ := forall j d b, nth_error Γ j = Some d -> decl_body d = Some b -> pfrag Σ b = true.
  Theorem env_raw_front Σ Γ : env_raw Σ -> ctx_raw Σ Γ -> env_front Σ Γ.
  ```

  These rest on stability lemmas: `pfrag` and `below` are stable under
  lifting, substitution and instances (`pfrag_lift`, `pfrag_si`,
  `pfrag_subst`, `below_lift`, `below_si`, `below_subst`, via the generic
  `htest_lift`, `htest_subst_instance`, `htest_subst`). `raw_view` handles
  the branch contexts that `tred_branch_context` builds.
- `LazyFrontWf.v`: under R1 as the hypothesis `HR1`,

  ```coq
  Theorem ctx_raw_trans Γ : wf_local Σ Γ -> ctx_raw decls (trans_local Γ).
  ```

- **Remaining:** `env_raw decls` for `trans_global_decls Σ.1.(declarations) =
  Some decls` and `wf Σ`. It needs:
  1. A strengthening lemma: a term typed in a prefix environment mentions
     only that prefix's constants and inductives. Neither half is in the
     tree yet: the strengthening lemma itself, and the lemma that splits a
     well-formed environment into prefix, declaration and suffix with fresh
     names (`lookup_on_global_env` has the shape but not the freshness).
  2. `closedn` through `trans`, and through `abstract_inductive_block` for
     constructor arguments.
  3. Typing of the parameter and field let bodies (`onParams`, `on_cargs`).

  **One correction found on the way:** constructor arguments are typed in
  `arities_env Σ kn mdecl`, so a field let-body may match on its OWN block's
  inductive (with zero branches, since that environment has no
  constructors). `er_args`'s `below Σ (ilev ind)` is then false. The bound
  must allow a same-block case without branches (`ilev = n ∧ brs = []`), and
  `syn_clean` must use that the context list of such a case is empty. This is
  a small change to `below` and `syn_clean`.

Print Assumptions: `env_raw_front` and `raw_view` give the three primitive
types; `ctx_raw_trans` gives those plus `guard_checking` (PCUIC typing's
guard, which is in the driver set).

## Note for D4 (kernel)

Never let the kernel see `closure p …` in a goal it must reduce. State lemmas
over an abstract state (`generalize (closure p Σ Γ lvl t)`), as
`lazy_front_mono` and `lazy_front_some` do. Otherwise `Qed` runs the search
and overflows the stack.

---

# Run 3: R2 complete

`lazy/theories/LazyFrontWf.v`, Section Wf. The context is `{cf} {Σ : global_env_ext}`, `wfΣ : wf Σ` and
`translated : trans_global_decls Σ.1.(declarations) = Some decls`. There are two hypotheses, both of them WP-D4's R1:

```coq
Hypothesis HR1 : forall φ Γ t A, typing (Σ.1, φ) Γ t A -> pfrag decls (trans t) = true.
Hypothesis HR1a : forall ind md id cd pre d post b, declared_inductive Σ.1 ind md id -> In cd id.(ind_ctors) ->
  cstr_args cd = pre ++ d :: post -> decl_body d = Some b -> pfrag decls (trans b) = true.
Theorem env_raw_trans : env_raw decls.
Theorem env_front_trans Γ : wf_local Σ Γ -> env_front decls (trans_local Γ).
```

`HR1a` is separate from `HR1` because constructor fields are typed in `arities_env`, not in `Σ`.

Ingredients (all proved):
- `typing_mentions`: a typed term mentions only declared constants, and only
  inductives with an elimination.
- `split_decl`: splits the environment into newer declarations (fresh
  names), the declaration, and its prefix.
- `mentions_below`: what a prefix-typed term mentions is below the
  declaration's position.
- `closedn_trans`; `closedn_abs`, `pfrag_abs` and `below_abs` for
  `abstract_inductive_block`.
- The let-body typings: `params_body` for `onParams`,
  `sorts_local_ctx_body` for `on_cargs`, and `wf_arities_env` for the
  closedness of the fields.

**No `below` correction is needed** (this retracts run 2's note). A match on
the block itself cannot occur in a field let-body: in `arities_env` the block
has `ind_kelim = None`, and `type_Case` requires `is_allowed_ind_elimination`.
`typing_mentions` records the elimination, so the strict bound holds. The
front end does not decline that (untypable) shape either: a match without
branches has no contexts to nest. The edge test
`LazyEngineEdgeTests.rv_self_case_field` checks this.

Print Assumptions for `env_front_trans` and `env_raw_trans`: the primitive
types and their axioms, `guard_checking`, and `guard_checking_correct`. This
is the driver set.
