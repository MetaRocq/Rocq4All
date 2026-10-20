# WP-C2 — the typed origin lemma (gate packet, runs 1–3)

Branch `lp-C2`.  Files: `lazy/theories/OriginTyped.v` (new),
`pcuic/theories/PCUICRed1Guard.v` (new: the relation `red1_guard`),
`pcuic/theories/PCUICGuardCondition.v` (one class field; see
the last section).  `EngineSpec.v` unchanged.  `lazy/` now builds after
`safechecker/` (merged from `lazy-port`), and `OriginTyped.v` imports the
safechecker lemmas it uses instead of copying them.

## Status: complete, all 29 rules

```
Theorem red1a_cumul {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) Γ t u A :
  typing Σ Γ t A -> red1a Σ Γ t u -> cumulSpec0 typing Σ Γ Conv t u A.
```
(`red1a` is `EngineSpec.red1a`.)  This is the plan's statement verbatim.

`Print Assumptions red1a_cumul`: the primitive-type axioms,
`ProofIrrelevance.proof_irrelevance`, `PCUICCumulativitySpec.guard_checking`,
`PCUICGuardCondition.guard_checking_correct` — exactly the driver set.  No
`DeepNormalizationIn`.  No `Admitted`/`admit`/`Axiom` in `OriginTyped.v`.

Build: `opam exec --switch=plazy-dev -- make -j8 lazy` from a clean
`make -C lazy clean` (safechecker first, since the guard field changes
pcuic: `make -j8 safechecker` then `make -j8 lazy`).

Structure: `red1a_rect_nested` (induction with hypotheses under `OnOne2`),
one `*_sound` lemma per rule (motive `red1a_sound Γ t u := forall A,
typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A`), assembled in
`red1a_cumul_open` / `red1a_cumul_but_case_par` / `red1a_cumul`.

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
| ra_case_par | case_par_sound | right node rebuilt: reconstructed_predicate_head, recovered_predicate_context_wf, recovered_constructor_context_wf, reconstructed_*_context_conversion; branch types by branch_type_conversion_same_sort; case_comparison_step |
| ra_case_ind | case_ind_sound | tInd congruence's boundary for the new walk; case_comparison_step |
| ra_case_ret | case_ret_sound | case_branch_type_conv per branch |
| ra_case_br | case_br_sound | cumul_Case, branch typing updated in place |
| ra_fix_body, ra_cofix_body | fix/cofix_body_sound | cumul_Fix/CoFix; guard: guard_red1 |
| ra_fix_ty, ra_cofix_ty | fix/cofix_ty_sound | type_step_typing (alpha_fix_context_cc, context_cumulativity_typing); check_one_fix_red1a, check_one_cofix_red1a |

New syntactic results: `check_one_fix d = arg_head hnone d.(rarg) d.(dtype)`
(the smashed-context reading of `check_one_fix` as a walk with an
environment of let heads) and its stability under `red1a`; `concl_ind` for
`check_one_cofix`.

## Normalization-free restatements (for review)

`motive_spine_conversion_same_sort` and `branch_type_conversion_same_sort`
are `TemplateCaseCompleteness.reconstructed_motive_spine_conversion` and
`reconstructed_branch_type_conversion` restated.  The originals take
`DeepNormalizationIn` (and `Property1`) only in one line,
`reconstructed_domain_sort`, which compares the two predicates' sorts.  The
restatements take `esort : psort' = psort` instead and pass
`compare_sort_refl`; a parameter step never changes the sort.  The rest of
both proofs is verbatim.  `params_walk_of_args` is the body of
`TemplateConversionCase.template_case_parameters` without the side
conditions.

## Other deviations

- `EngineSpec` is `Require`d, not imported (its `wf_sort` constructor
  shadows `PCUICTyping.wf_sort`); `Abbreviation red1a := EngineSpec.red1a`.
- The guard (below) is an extension of an existing axiom class, decided by
  the user.

## For the guard-condition agent

`cumul_Fix`/`cumul_CoFix` carry the guard of the RIGHT block
(`fix_guard Σ Γ mfix'`), so the (co)fixpoint congruences of `red1a` need the
guard to survive one step inside the block.  By the user's decision this is
one new field of `GuardCheckerCorrect`:

```
guard_red1 b Σ Γ mfix mfix' idx :
  red1_guard Σ Γ (tFixCoFix b mfix idx) (tFixCoFix b mfix' idx) ->
  guard b Σ Γ mfix -> guard b Σ Γ mfix'
```
over `red1_guard`, a self-contained pcuic relation in its own file
`pcuic/theories/PCUICRed1Guard.v` (rule for rule `EngineSpec.red1a`, which
pcuic cannot import; it needs only PCUICAst, PCUICAstUtils, PCUICTyping and
PCUICOnOne).  `PCUICGuardCondition.v` only imports it and adds the field
plus `fix_guard_red1`/`cofix_guard_red1`.  `lazy/` embeds `red1a` into
`red1_guard` (`red1a_red1_guard`) and derives `guard_red1a_stable_holds`.

(a) **A new proof obligation on `consistency`.**  There the class lives in
`PCUICGuardCorrectSpec.v` and `guard_checking_correct` is a Lemma
(`PCUICGuardCorrectProofs.v:759`), so the field is a NEW proof obligation
for `structural_guard`.  Only the Fix/body case has content: the
structural guard never reads `dtype`, so `rg_fix_ty` steps are trivial, and
for `CoFix` the guard is `false`, so that case is vacuous.  Body steps look
provable with the existing lemmas (`spec_of_le`, `guarded_stack_app`,
`inst_ok`/`guarded_inst`, `guarded_norec`); estimate: several hundred lines.

(b) **Placement on `consistency`.**  The field goes into
`PCUICGuardCorrectSpec.v`; `PCUICRed1Guard.v` comes along unchanged.  On
both branches the change is then one field (plus the new file).

(c) **Strength.**  Same shape as upstream MetaRocq's `guard_red1`, but over a
strict subrelation of legacy `red1` (no steps in annotation fields, no
cofix-case rule, relevance side conditions on iota and fix), hence weaker
than or equal to upstream's.  Unavoidable: `cumul_Fix` demands
`fix_guard Σ Γ mfix'`, and no other field of `GuardCheckerCorrect` relates
the guards of two blocks that differ by a reduction step.

Exact diff against `lazy-port`:

```diff
diff --git a/pcuic/_RocqProject.in b/pcuic/_RocqProject.in
index 16530b91b..a25665cc6 100644
--- a/pcuic/_RocqProject.in
+++ b/pcuic/_RocqProject.in
@@ -43,6 +43,7 @@ theories/Conversion/PCUICClosedConv.v
 theories/Typing/PCUICClosedTyp.v
 theories/Conversion/PCUICOnFreeVarsConv.v
 theories/Conversion/PCUICOnFreeVarsSpec.v
+theories/PCUICRed1Guard.v
 theories/PCUICGuardCondition.v
 theories/PCUICGlobalEnv.v
 theories/PCUICUnfinishedInductives.v
diff --git a/pcuic/theories/PCUICGuardCondition.v b/pcuic/theories/PCUICGuardCondition.v
index 43403a2a0..b5209e1ef 100644
--- a/pcuic/theories/PCUICGuardCondition.v
+++ b/pcuic/theories/PCUICGuardCondition.v
@@ -3,7 +3,7 @@ From MetaRocq.Utils Require Import utils.
 From MetaRocq.Common Require Import config.
 From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils
      PCUICEquality PCUICTyping PCUICSigmaCalculus
-     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv.
+     PCUICNamelessDef PCUICRenameDef PCUICInstDef PCUICWeakeningEnv PCUICRed1Guard.
 
 (* AXIOM postulate correctness of the guard condition checker *)
 
@@ -22,10 +22,11 @@ Definition inst_mfix (mfix : mfixpoint) σ := map (map_def (inst σ) (inst (up (
 
 Definition rename_mfix (mfix : mfixpoint) f := map (map_def (rename f) (rename (shiftn (List.length mfix) f))) mfix.
 
-(* [guard_red1] is DROPPED while the reduction theory is out of this branch:
-   it is stated with [red1], which lives in the legacy [PCUICReduction.v].
-   Nothing in the build uses it, and [PCUICWeakeningEnvConv.v] already drops
-   [weakening_env_red1] for the same reason. *)
+(* [guard_red1] of upstream MetaRocq was stated with [red1], which lives in
+   the legacy [PCUICReduction.v], out of this branch.  It is restored below,
+   stated with [red1_guard] ([PCUICRed1Guard.v]), a self-contained one-step
+   reduction on annotated terms. *)
+
 Class GuardCheckerCorrect `{checker_flags} :=
 {
   guard_eq_term b Σ Γ mfix mfix' idx :
@@ -77,6 +78,15 @@ Class GuardCheckerCorrect `{checker_flags} :=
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
@@ -89,6 +99,7 @@ Definition fix_guard_extends `{checker_flags} := guard_extends Fix.
 Definition fix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity Fix.
 Definition fix_guard_inst `{checker_flags} := guard_inst Fix.
 Definition fix_guard_rename `{checker_flags} := guard_rename Fix.
+Definition fix_guard_red1 `{checker_flags} := guard_red1 Fix.
 
 Definition cofix_guard_eq_term `{checker_flags} := guard_eq_term CoFix.
 Definition cofix_guard_subst_instance `{checker_flags} := guard_subst_instance CoFix.
@@ -97,3 +108,4 @@ Definition cofix_guard_extends `{checker_flags} := guard_extends CoFix.
 Definition cofix_guard_context_cumulativity `{checker_flags} := guard_context_cumulativity CoFix.
 Definition cofix_guard_inst `{checker_flags} := guard_inst CoFix.
 Definition cofix_guard_rename `{checker_flags} := guard_rename CoFix.
+Definition cofix_guard_red1 `{checker_flags} := guard_red1 CoFix.
diff --git a/pcuic/theories/PCUICRed1Guard.v b/pcuic/theories/PCUICRed1Guard.v
new file mode 100644
index 000000000..c341ad0e9
--- /dev/null
+++ b/pcuic/theories/PCUICRed1Guard.v
@@ -0,0 +1,122 @@
+(* Distributed under the terms of the MIT license. *)
+(** One reduction step on annotated terms, the relation along which
+    [GuardCheckerCorrect.guard_red1] ([PCUICGuardCondition.v]) states that
+    the guard is preserved. *)
+From MetaRocq.Utils Require Import utils.
+From MetaRocq.Common Require Import config.
+From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICOnOne.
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
```
