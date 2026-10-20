# WP-C2 — the typed origin lemma (gate packet, runs 1–2)

Branch `lp-C2`.  Files: `lazy/theories/OriginTyped.v` (new),
`pcuic/theories/PCUICGuardCondition.v` (one relation + one class field, see
the last section).  `EngineSpec.v` unchanged.

## Status: 28 of 29 rules; `ra_case_par` open

Proved (no `Admitted`, no `admit`, no new `Axiom`):

```
Theorem red1a_cumul_but_case_par {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (hopen : red1a_open_cases (Σ := Σ)) Γ t u A :
  typing Σ Γ t A -> red1a Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A.

Definition red1a_open_cases : Type :=           (* exactly the ra_case_par case *)
  forall Γ ci p params' c brs,
     OnOne2 (fun x y => red1a Σ Γ x y × red1a_sound Γ x y) p.(pparams) params' ->
     red1a_sound Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs).
```
(`red1a_sound Γ t u := forall A, typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A`.)
The plan's `red1a_cumul` is this theorem once `red1a_open_cases` is proved:
`red1a_cumul := red1a_cumul_but_case_par wfΣ hInj case_par_sound`.

`Print Assumptions red1a_cumul_but_case_par`: the primitive-type axioms,
`ProofIrrelevance.proof_irrelevance`, `PCUICCumulativitySpec.guard_checking`,
`PCUICGuardCondition.guard_checking_correct` — the driver set.

Build: `opam exec --switch=plazy-dev -- make -j8 safechecker` (builds
pcuic, template-pcuic, lazy, safechecker).

## Rules

| rule | lemma | via |
|---|---|---|
| ra_beta | beta_sound | beta_step_comparison_injective (Property1) |
| ra_zeta, ra_rel, ra_delta | zeta/rel/delta_sound | let/rel/constant_step_comparison_sound |
| ra_iota | iota_sound | iota_step_comparison_injective + iota_instance_agreement (property1_ind_injective) |
| ra_fix | fix_sound | fix_step_comparison_sound |
| ra_cofix_proj | cofix_proj_sound | cofix_projection_comparison_sound |
| ra_proj | proj_sound | proj_step_comparison_injective, projection_instance_agreement, projected_field_retyping |
| ra_prod_l/r, ra_lam_l/r, ra_let_d/ty/b | *_sound | cumul_Prod/Lambda/LetIn + conversion_retype |
| ra_app_l/r, ra_proj_c, ra_case_scr | *_sound | existing head/argument/scrutinee lemmas |
| ra_ind_arg, ra_construct_arg | ind/construct_arg_sound | cumul_Ind/Construct, ctx_inst_OnOne2_cumul |
| ra_case_ind | case_ind_sound | tInd congruence's boundary for the new walk; case_comparison_step |
| ra_case_ret | case_ret_sound | case_branch_type_conv (copied) per branch |
| ra_case_br | case_br_sound | cumul_Case, branch typing updated in place |
| ra_fix_body, ra_cofix_body | fix/cofix_body_sound | cumul_Fix/CoFix; guard: guard_red1 |
| ra_fix_ty, ra_cofix_ty | fix/cofix_ty_sound | type_step_typing (alpha_fix_context_cc, context_cumulativity_typing); wf_fixpoint/wf_cofixpoint stable: check_one_fix_red1a, check_one_cofix_red1a |
| **ra_case_par** | **open** | see below |

New syntactic results: `check_one_fix d = arg_head hnone d.(rarg) d.(dtype)`
(the smashed-context reading of `check_one_fix` as a walk with an
environment of let heads) and its stability under `red1a`; `concl_ind` for
`check_one_cofix`.

## Why `ra_case_par` is still open

The right node's typing must be rebuilt: the parameters are read by the
predicate context, every branch context and every branch type.  The
pcuic pieces exist for the contexts (`alpha_case_params_conv_subslet`,
`alpha_predicate_ctx_cc_names`, `alpha_branch_ctx_cc_names`), but they take
the well-formedness of BOTH contexts, and the right branch TYPES need a
sorting and a conversion `case_branch_type p ≤ case_branch_type p'`.  The
tree has this only in safechecker, and only under `DeepNormalizationIn`
(`TemplateCaseCompleteness.reconstructed_branch_type_conversion`, through
`reconstructed_motive_spine_conversion`).  Plan (WP-C2c, ~1 run):
(1) copy `recovered_declaration_context_wf`, `recovered_index_context_wf`,
`recovered_constructor_context_wf` (TemplateCaseTyping) and
`to_extended_list_typed`: right index and branch contexts well formed;
(2) the right predicate head by moving the left one into the right index
context and `cumul_Ind` along lifted parameter comparisons
(`ctx_inst_cmp_at_typed`, `cmp_at_lift`), as `reconstructed_predicate_head`
does: right predicate context well formed; (3) branch types: a
normalization-free proof of the branch-type conversion, by beta of the
motive along each spine (`annotated_beta_telescope`) and substitution
congruence (`typing_subst_congr_list2`), as in
`case_branch_type_params_conv`, with the right sorting from
`case_branch_substitution`/`case_branch_type_subst`; (4) close with
`case_comparison_step` as `case_ind_sound` does.

## Other deviations

- 13 PCUIC-level helpers are copied verbatim from
  `safechecker/theories/PCUICConversionCongruence.v` (section
  `CopiedFromConversionCongruence`): `lazy/` builds before `safechecker/`.
- `EngineSpec` is `Require`d, not imported (its `wf_sort` constructor
  shadows `PCUICTyping.wf_sort`).

## For the guard-condition agent

`cumul_Fix`/`cumul_CoFix` carry the guard of the RIGHT block, and
`GuardCheckerCorrect` had no stability under reduction (upstream's
`guard_red1` had been dropped with `red1`).  The user chose to restore it
in pcuic.  The addition is self-contained: a one-step relation
`red1_guard` (rule for rule `EngineSpec.red1a`, which pcuic cannot import)
and one field `guard_red1` (+ `fix_guard_red1`, `cofix_guard_red1`).  The
only instance of the class is the axiom `guard_checking_correct`, so no
instance breaks.  `lazy/` embeds `red1a` into `red1_guard`
(`red1a_red1_guard`) and derives `guard_red1a_stable_holds`.

Exact diff against `lazy-port`:

```diff
diff --git a/pcuic/theories/PCUICGuardCondition.v b/pcuic/theories/PCUICGuardCondition.v
index 43403a2a0..a0048006a 100644
--- a/pcuic/theories/PCUICGuardCondition.v
+++ b/pcuic/theories/PCUICGuardCondition.v
@@ -3,7 +3,7 @@ From MetaRocq.Utils Require Import utils.
 From MetaRocq.Common Require Import config.
 From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
      PCUICEquality PCUICTyping PCUICSigmaCalculus
-     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv.
+     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv PCUICOnOne.
 
 (* AXIOM postulate correctness of the guard condition checker *)
 
@@ -22,10 +22,125 @@ Definition inst_mfix (mfix : mfixpoint) σ := map (map_def (inst σ) (inst (up (
 
 Definition rename_mfix (mfix : mfixpoint) f := map (map_def (rename f) (rename (shiftn (List.length mfix) f))) mfix.
 
-(* [guard_red1] is DROPPED while the reduction theory is out of this branch:
-   it is stated with [red1], which lives in the legacy [PCUICReduction.v].
-   Nothing in the build uses it, and [PCUICWeakeningEnvConv.v] already drops
-   [weakening_env_red1] for the same reason. *)
+(* [guard_red1] of upstream MetaRocq was stated with [red1], which lives in
+   the legacy [PCUICReduction.v], out of this branch.  It is restored below,
+   stated with [red1_guard], a self-contained one-step reduction on annotated
+   terms. *)
+
+(** ** One reduction step, for the guard's stability
+
+    One step of reduction anywhere in an annotated term: every contraction
+    rule of [cumulSpec0] with its syntactic side conditions (the declared
+    relevance for iota, the recorded relevance of the recursive argument for
+    fix unfolding; no cofix-case rule), closed under every position that the
+    erasure to Template keeps, with the binder contexts of [cumulSpec0]'s
+    congruences.  It is the relation [red1a] of [lazy/theories/EngineSpec.v]
+    rule for rule (that file is downstream and cannot be imported here); the
+    lazy engine's typed origin lemma ([lazy/theories/OriginTyped.v]) embeds
+    [red1a] into it.  No typing premise. *)
+Inductive red1_guard (Σ : global_env_ext) (Γ : context) : term -> term -> Type :=
+| rg_beta na sA sB A B na' sA' sB' A' B' t a :
+    red1_guard Σ Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a})
+| rg_zeta na sA a A t B :
+    red1_guard Σ Γ (tLetIn na sA a A t B) (t {0 := a})
+| rg_rel i decl body :
+    nth_error Γ i = Some decl -> decl.(decl_body) = Some body ->
+    red1_guard Σ Γ (tRel i) (lift0 (S i) body)
+| rg_delta c decl body u :
+    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
+    red1_guard Σ Γ (tConst c u) body@[u]
+| rg_iota ci mdecl idecl c u args p brs br :
+    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
+    idecl.(ind_relevance) = Relevant ->
+    nth_error brs c = Some br ->
+    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
+    red1_guard Σ Γ (tCase ci p (tConstruct ci.(ci_ind) c u args) brs)
+            (iota_red ci.(ci_npar) p args br)
+| rg_fix mfix idx args narg fn arg :
+    unfold_fix mfix idx = Some (narg, fn) ->
+    is_constructor narg (map aa_arg args) = true ->
+    nth_error args narg = Some arg ->
+    isSortRel arg.(aa_sdom) Relevant ->
+    red1_guard Σ Γ (mkApps (tFix mfix idx) args) (mkApps fn args)
+| rg_cofix_proj p u pars s mfix idx args narg fn :
+    unfold_cofix mfix idx = Some (narg, fn) ->
+    red1_guard Σ Γ (tProj p u pars s (mkApps (tCoFix mfix idx) args))
+            (tProj p u pars s (mkApps fn args))
+| rg_proj p u pars s u' args arg :
+    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
+    red1_guard Σ Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg
+| rg_prod_l na sA sB A A' B :
+    red1_guard Σ Γ A A' -> red1_guard Σ Γ (tProd na sA sB A B) (tProd na sA sB A' B)
+| rg_prod_r na sA sB A B B' :
+    red1_guard Σ (Γ ,, vass na sA A) B B' ->
+    red1_guard Σ Γ (tProd na sA sB A B) (tProd na sA sB A B')
+| rg_lam_l na sA sB A A' B t :
+    red1_guard Σ Γ A A' ->
+    red1_guard Σ Γ (tLambda na sA sB A B t) (tLambda na sA sB A' B t)
+| rg_lam_r na sA sB A B t t' :
+    red1_guard Σ (Γ ,, vass na sA A) t t' ->
+    red1_guard Σ Γ (tLambda na sA sB A B t) (tLambda na sA sB A B t')
+| rg_let_d na sA a a' A t B :
+    red1_guard Σ Γ a a' -> red1_guard Σ Γ (tLetIn na sA a A t B) (tLetIn na sA a' A t B)
+| rg_let_ty na sA a A A' t B :
+    red1_guard Σ Γ A A' -> red1_guard Σ Γ (tLetIn na sA a A t B) (tLetIn na sA a A' t B)
+| rg_let_b na sA a A t t' B :
+    red1_guard Σ (Γ ,, vdef na sA a A) t t' ->
+    red1_guard Σ Γ (tLetIn na sA a A t B) (tLetIn na sA a A t' B)
+| rg_app_l na sA sB A B f f' a :
+    red1_guard Σ Γ f f' -> red1_guard Σ Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)
+| rg_app_r na sA sB A B f a a' :
+    red1_guard Σ Γ a a' -> red1_guard Σ Γ (tApp na sA sB A B f a) (tApp na sA sB A B f a')
+| rg_ind_arg ind u args args' :
+    OnOne2 (red1_guard Σ Γ) args args' -> red1_guard Σ Γ (tInd ind u args) (tInd ind u args')
+| rg_construct_arg ind k u args args' :
+    OnOne2 (red1_guard Σ Γ) args args' ->
+    red1_guard Σ Γ (tConstruct ind k u args) (tConstruct ind k u args')
+| rg_case_par ci p params' c brs :
+    OnOne2 (red1_guard Σ Γ) p.(pparams) params' ->
+    red1_guard Σ Γ (tCase ci p c brs) (tCase ci (set_pparams p params') c brs)
+| rg_case_ind ci p indices' c brs :
+    OnOne2 (red1_guard Σ Γ) p.(pindices) indices' ->
+    red1_guard Σ Γ (tCase ci p c brs)
+      (tCase ci {| pparams := p.(pparams); pindices := indices'; psort := p.(psort);
+                   puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |} c brs)
+| rg_case_ret ci mdecl idecl p ret' c brs :
+    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
+    red1_guard Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) ret' ->
+    red1_guard Σ Γ (tCase ci p c brs) (tCase ci (set_preturn p ret') c brs)
+| rg_case_scr ci p c c' brs :
+    red1_guard Σ Γ c c' -> red1_guard Σ Γ (tCase ci p c brs) (tCase ci p c' brs)
+| rg_case_br ci mdecl idecl p c brs i br cdecl b' :
+    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
+    nth_error brs i = Some br ->
+    nth_error idecl.(ind_ctors) i = Some cdecl ->
+    red1_guard Σ (Γ ,,, case_branch_context ci.(ci_ind) mdecl p (forget_types br.(bcontext)) cdecl)
+      br.(bbody) b' ->
+    red1_guard Σ Γ (tCase ci p c brs)
+      (tCase ci p c (firstn i brs ++ {| bcontext := br.(bcontext); bbody := b' |} :: skipn (S i) brs))
+| rg_proj_c p u pars s c c' :
+    red1_guard Σ Γ c c' -> red1_guard Σ Γ (tProj p u pars s c) (tProj p u pars s c')
+| rg_fix_ty mfix mfix' idx :
+    OnOne2 (fun d d' => red1_guard Σ Γ d.(dtype) d'.(dtype) ×
+      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
+      mfix mfix' ->
+    red1_guard Σ Γ (tFix mfix idx) (tFix mfix' idx)
+| rg_fix_body mfix mfix' idx :
+    OnOne2 (fun d d' => red1_guard Σ (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
+      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
+      mfix mfix' ->
+    red1_guard Σ Γ (tFix mfix idx) (tFix mfix' idx)
+| rg_cofix_ty mfix mfix' idx :
+    OnOne2 (fun d d' => red1_guard Σ Γ d.(dtype) d'.(dtype) ×
+      (d.(dname), d.(dsort), d.(dbody), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dbody), d'.(rarg)))
+      mfix mfix' ->
+    red1_guard Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx)
+| rg_cofix_body mfix mfix' idx :
+    OnOne2 (fun d d' => red1_guard Σ (Γ ,,, fix_context mfix) d.(dbody) d'.(dbody) ×
+      (d.(dname), d.(dsort), d.(dtype), d.(rarg)) = (d'.(dname), d'.(dsort), d'.(dtype), d'.(rarg)))
+      mfix mfix' ->
+    red1_guard Σ Γ (tCoFix mfix idx) (tCoFix mfix' idx).
+
 Class GuardCheckerCorrect `{checker_flags} :=
 {
   guard_eq_term b Σ Γ mfix mfix' idx :
@@ -77,6 +192,15 @@ Class GuardCheckerCorrect `{checker_flags} :=
     guard b Σ Γ mfix ->
     guard b Σ Δ (rename_mfix mfix f) ;
 
+  (* The guard is preserved under one reduction step in a fix/cofix block
+     (cf. upstream MetaRocq [guard_red1]).  Required by [lazy/] OriginTyped:
+     [cumul_Fix]/[cumul_CoFix] carry the guard of the reduced block, so the
+     congruence of a step inside a block needs it. *)
+  guard_red1 b Σ Γ mfix mfix' idx :
+    red1_guard Σ Γ (tFixCoFix b mfix idx) (tFixCoFix b mfix' idx) ->
+    guard b Σ Γ mfix ->
+    guard b Σ Γ mfix' ;
+
 }.
 
 Axiom guard_checking_correct : forall `{checker_flags}, GuardCheckerCorrect.
@@ -89,6 +213,7 @@ Definition fix_guard_extends `{checker_flags} := guard_extends Fix.
 Definition fix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity Fix.
 Definition fix_guard_inst `{checker_flags} := guard_inst Fix.
 Definition fix_guard_rename `{checker_flags} := guard_rename Fix.
+Definition fix_guard_red1 `{checker_flags} := guard_red1 Fix.
 
 Definition cofix_guard_eq_term `{checker_flags} := guard_eq_term CoFix.
 Definition cofix_guard_subst_instance `{checker_flags} := guard_subst_instance CoFix.
@@ -97,3 +222,4 @@ Definition cofix_guard_extends `{checker_flags} := guard_extends CoFix.
 Definition cofix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity CoFix.
 Definition cofix_guard_inst `{checker_flags} := guard_inst CoFix.
 Definition cofix_guard_rename `{checker_flags} := guard_rename CoFix.
+Definition cofix_guard_red1 `{checker_flags} := guard_red1 CoFix.
```
