# WP-C3 packet — origin readiness, the SN transport, the head bridge

Branch `lp-C3` (from `lazy-port` @ 000f3022f, then `lazy-port` @ 54f3e6303
merged, which brings WP-C2 as reviewed).  Files:
`lazy/theories/OriginReady.v` (C3(0)), `lazy/theories/Normalization.v`
((i)–(iii)), `lazy/_RocqProject.in` (both added after `OriginSyntactic.v` /
`OriginTyped.v`).  EngineSpec.v: unchanged against `lazy-port` (the
`ws_proj_cofix` clause of the B1 review is already there; lp-C3 also carries
the cherry-picked B1 commit, with identical content).
Deviations: LAZY_PORT_PLAN.md, "WP-C3 notes".

## Statements

```coq
(* OriginReady.v — C3(0) *)
Theorem origin_ready_of_typing {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) Γ t A :
  typing Σ Γ t A -> origin_ready Σ t.

(* Normalization.v, Section Transport:
   Context {cf} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
     {decls : Ast.Env.global_declarations}
     (translated : trans_global_decls Σ.1.(declarations) = Some decls). *)
(* (i) *)
Theorem acc_red1t (sn : SN Σ) Γ t A :
  typing Σ Γ t A ->
  Acc (fun r r' => ∥ red1t decls (trans_local Γ) r' r ∥) (trans t).
(* helpers, same section *)
Lemma red1a_typing {Γ t u A} : typing Σ Γ t A -> red1a Σ Γ t u -> typing Σ Γ u A.
Lemma red1t_origin {Γ t A raw'} : typing Σ Γ t A ->
  red1t decls (trans_local Γ) (trans t) raw' ->
  ∑ u, (trans u = raw') × red1a Σ Γ t u × typing Σ Γ u A.

(* (ii), Section Typed (same context as Transport) *)
Inductive whne_t (decls : Ast.Env.global_declarations) (Γ : Ast.Env.context) : Ast.term -> Type
Inductive whnf_t (decls : Ast.Env.global_declarations) (Γ : Ast.Env.context) : Ast.term -> Type
Theorem whne_s_origin Γ u A :
  typing Σ Γ u A -> whne_t decls (trans_local Γ) (trans u) -> whne_s Σ Γ u.
Theorem whnf_s_origin Γ u A :
  typing Σ Γ u A -> whnf_t decls (trans_local Γ) (trans u) -> whnf_s Σ Γ u.

(* (iii) *)
Theorem head_ready_of_whnf_s {cf : checker_flags} {Σ : global_env_ext} {Γ u} :
  whnf_s Σ Γ u -> template_head_ready (trans u).
```

`whne_t` (erased neutrals, one rule per `whne_s` rule): `wt_rel`
(`option_map decl_body (nth_error Γ i) = Some None`), `wt_const`
(`tred_constant decls c = Some cb`, `cst_body cb = None`), `wt_app f args`
(`whne_t f`, `tred_isFix f = false`, `args <> []`), `wt_case` (declared
`Relevant` via `tred_inductive`, scrutinee `whne_t`), `wt_case_irrel` (declared
`Irrelevant`, any scrutinee), `wt_proj`, `wt_proj_cofix` (`tProj p (mkApps
(tCoFix ..) args)`), `wt_fix_undef` (`tred_unfold false = None`),
`wt_fix_short`, `wt_fix_stuck` (recursive argument `whne_t`), `wt_fix_irrel`
(`tred_fix_relevance mfix idx <> Some Relevant`).  `whnf_t`: `wft_ne`, bare
`tSort`/`tProd`/`tLambda`, and `mkApps` of `tInd`/`tConstruct`/`tCoFix`.

## Proof structure

- C3(0): `typing_ind_env` with `P := Property1 Σ -> origin_ready Σ t`.
  Applied constructor node: `constructor_principal_type` +
  `typing_types_comparison` + `property1_prod_not_ind`
  (`construct_head_not_prod`).  Case: `case_branch_typing`'s
  `eq_context_upto_names` + `declared_inductive_inj`.  Fix spine:
  `spine_argument_typing` (the argument node types `aa_arg` at `aa_dom :
  tSort aa_sdom`) + `fix_argument_binder` (safechecker
  PCUICFixArgumentRelevance.v:230) + `tred_fix_relevance_trans`.
- (i): Acc induction on `SN`; each step by `origin_syntactic` with
  `origin_ready_of_typing`, typing kept by `red1a_cumul` + `cumul_typing`.
- (ii): induction on `whne_t`, inverting `trans` with C1's `tred_*_inv`,
  `tred_spine`, `tred_trans_nonapp`; applied `tInd`/`tConstruct` nodes are
  ruled out by typing (`saturated_spine`: `ind_not_prod`, `construct_not_prod`);
  the irrelevant-fix rule gets `isSortRel aa_sdom Irrelevant` from
  `fix_argument_binder`.
- (iii): structural, untyped (`template_head_ready_mkApps`).

## Build

```
opam exec --switch=plazy-dev -- ./configure.sh local
opam exec --switch=plazy-dev -- make -j8 lazy
```
`grep -n "Admitted\|admit\." lazy/theories/*.v`: empty.
`grep -n "^Axiom\|^Parameter" lazy/theories/*.v` outside EngineSpec.v: empty.

## Print Assumptions

`origin_ready_of_typing`, `acc_red1t`, `whnf_s_origin`: the primitive
int/float/string axioms and types, `ProofIrrelevance.proof_irrelevance`,
`PCUICCumulativitySpec.guard_checking`, `PCUICGuardCondition.guard_checking_correct`
(the driver set; no `DeepNormalizationIn`, no `NormalizationIn`).
`head_ready_of_whnf_s`:
```
Axioms:
PrimString.string : Set
PrimInt63.int : Set
PrimFloat.float : Set
```
