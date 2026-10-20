# WP-C1 packet — `red1t` and the syntactic origin lemma

Branch `lp-C1` (from `lazy-port` @ 68e94e7b7).  Files:
`lazy/theories/TemplateRed.v` (`red1t`, 27 rules), `lazy/theories/OriginSyntactic.v`
(`origin_syntactic`), `lazy/_RocqProject.in` (both added to the build).
Deviations: LAZY_PORT_PLAN.md, "WP-C1 notes".

## Statements

```coq
(* TemplateRed.v *)
Inductive red1t (Σ : E.global_declarations) (Γ : E.context) : T.term -> T.term -> Type := ...

(* OriginSyntactic.v, Section Origin:
   Context {cf : checker_flags} {Σ : global_env_ext} {decls : Ast.Env.global_declarations}
     (translated : trans_global_decls Σ.1.(declarations) = Some decls). *)
Theorem origin_syntactic Γ t raw' :
  origin_ready Σ t ->
  red1t decls (trans_local Γ) (trans t) raw' ->
  ∑ u, (trans u = raw') × red1a Σ Γ t u.

(* the induction, for any context agreeing on let bodies *)
Theorem origin_gen Γt raw raw' : red1t decls Γt raw raw' ->
  forall Γ t, bodies_agree Γt (trans_local Γ) -> trans t = raw -> origin_ready Σ t ->
  ∑ u, (trans u = raw') × red1a Σ Γ t u.
```

`origin_ready` (hereditary over erased positions): no application node's
function has a constructor node at its head; `case_shape_ready` (branches of
a case on a declared relevant inductive have `eq_context_upto_names` the
declared `cstr_branch_context`); `fix_spine_ready` (on a fix spine,
`tred_fix_relevance = Some Relevant` implies `isSortRel aa_sdom Relevant` for
the recursive argument).

## Build

```
opam exec --switch=plazy-dev -- make -C lazy clean
opam exec --switch=plazy-dev -- make -j8 lazy      # EngineSpec, TemplateRed, OriginSyntactic
```
`grep -n "Admitted\|admit\." lazy/theories/*.v` and
`grep -n "^Axiom\|^Parameter"` outside EngineSpec.v: empty.  EngineSpec.v unchanged.

## Print Assumptions (origin_syntactic, origin_gen, red1t, origin_ready)

```
Axioms:
PrimString.string : Set
PrimInt63.int : Set
PrimFloat.float : Set
```
(⊆ the driver set.)

## Rule correspondence

Table at the end of TemplateRed.v: one `red1t` rule per `red1a` rule, except
`rt_app_r`, which images `ra_app_r`, `ra_ind_arg` and `ra_construct_arg`
(the erasure of a saturated node is an application spine).
