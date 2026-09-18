# Plan to finish conversion completeness

Baseline: `de78a4b4` on `Rocq4Lean-spec-only`, 2026-09-18.
This is an implementation plan; the independent completeness proof is still
open. The proposed logical-relation construction and its substitution lemma
are the main mathematical work, not established facts.

## 1. Completion criterion and allowed assumptions

Prove `DeepTypeComparisonComplete Σ` from the existing foundations, then
instantiate the current comparison and inversion bridges. The intended
maximum dependency signature is:

```coq
Theorem deep_type_comparison_complete
    {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} {norm : DeepNormalizationIn Σ}
    (hIndLF : ind_telescope_let_free Σ)
    (hCtorLF : ctor_args_let_free Σ)
    (boundary : CumulTypingStatement Σ)
    (hInj : DeepTypeCtorInjStatement Σ) :
  DeepTypeComparisonComplete Σ.
```

This is a proposed signature, not an existing theorem. Remove unnecessary
premises if the proof permits it. The final `complete_closed` must have the
same allowed assumptions and conclude `CompleteStatement Σ`, without a
completeness or term-inversion parameter.

Keep these scope decisions explicit:

- `DeepNormalizationIn` retains its two unary fields. Proving normalization
  existence is outside this task.
- Property 1 remains the unchanged `DeepTypeCtorInjStatement` assumption.
- Endpoint typing remains the explicit `CumulTypingStatement` assumption,
  as previously requested. Discharging it is a separate project.
- The existing inductive and constructor telescope restrictions remain.
  A proof for a smaller language is an intermediate result only.
- Do not add a binary normalization field, strengthen Property 1, weaken
  normal-form equality, or export a renamed completeness assumption.
- Do not change declarative conversion to make the proof easier. If a new
  counterexample is found, record it as a checked regression and explain the
  required rule correction separately.

## 2. What is already available

| Existing result | How it helps |
| --- | --- |
| `deep_type_unique`, `deep_normal_unique` in [PCUICNormalDet.v](pcuic/theories/Conversion/PCUICNormalDet.v) | Compare different witnesses for the **same** subject. They do not compare arbitrary convertible subjects. |
| `normal_form_eqb_sym`, `normal_form_eqb_trans`, `normal_form_eqb_compat` in [PCUICNormalFormEquality.v](pcuic/theories/Conversion/PCUICNormalFormEquality.v) | Algebra of the finite comparator, including both outcomes of a test. |
| `normal_derivation_rename`, `rename_nf_eqb` in [PCUICNormalRename.v](pcuic/theories/Conversion/PCUICNormalRename.v) | Transport under renaming and cancellation of injective weakening. General substitution remains different work. |
| `deep_type_comparison_complete_of_whnf` in [PCUICNormal.v](pcuic/theories/Conversion/PCUICNormal.v) | Lifts completeness on weak-head normal types to arbitrary supplied type normalizations. |
| `normal_comparison_complete_of_types` in [PCUICNormalComparison.v](pcuic/theories/Conversion/PCUICNormalComparison.v) | Derives term completeness once type completeness is proved. |
| `type_comparison_complete_of_normal` in [PCUICAlgoConvInversion.v](pcuic/theories/Conversion/PCUICAlgoConvInversion.v) | Allows the independent proof to establish term completeness first. Under unary normalization, neither completeness statement is a weaker obligation. |
| `normal_derivation_to_conv`, `deep_type_comparison_sound`, `head_sound_closed` | Soundness results that do not assume comparison completeness. Audit their explicit premises before reuse. |
| `typing_cumulSpec0_ind` in [PCUICCumulSize.v](pcuic/theories/PCUICCumulSize.v) | Simultaneous induction over typing and conversion, including nested branch, predicate, fixpoint, and guard premises. |
| Declarative substitution in [PCUICSubstitution.v](pcuic/theories/PCUICSubstitution.v) and [PCUICConvCheckSubst.v](pcuic/theories/Conversion/PCUICConvCheckSubst.v) | Supplies typing and declarative conversion after substitution; it does not establish equality of the resulting normal forms. |

The following current results are **downstream consumers**, not tools for
proving the missing theorem:

- `neutral_inversion`, `canonical_neutral`, `constructor_inj`, `cofix_inj`;
- `irrel_test_move`, `irrelevant_test_move`, `weak_head_move`;
- `complete_closed`, `coincidence`, and completeness-backed checker wrappers;
- the algorithmic substitution lemmas in `PCUICConvCheckSubst.v`, whose
  `SpecImpliesAlgo*` premises already supply completeness.

Inspect compiled signatures rather than judging dependencies from names or
imports. Some independent helpers and conditional theorems share a file.

## 3. Proof strategy

Build a logical relation stable under related substitutions, prove that
typing and declarative conversion satisfy it, and prove that related terms
have equal deep normal forms. Specializing to the identity substitution then
establishes completeness.

The relation must contain enough structure to compare neutral heads and
their eliminator arguments. Property 1's `dtca_ne` case only returns
neutralness and declarative conversion; it cannot supply that structure.
This observation identifies a missing lemma, not a proof that Property 1
could never contribute to deriving it.

The dependency order must be:

```text
existing foundations + unary normalization + endpoint typing + Property 1
    -> semantic relations and their well-founded construction
    -> structural reflection/reification and compatibility lemmas
    -> simultaneous fundamental theorem for typing and conversion
    -> comparison completeness at the identity substitution
    -> existing inversion, context-movement, and algorithmic bridges
    -> public conversion and decision procedures without hTypeComplete
```

Reflection, reification, and compatibility may need a mutual proof. Specify
that mutual statement and its decreasing argument before implementing it.
There must be no dependency back from the fundamental theorem to an assumed
comparison-completeness theorem.

### Milestone A: define the relation and justify recursion

- [ ] Introduce explicit relations for types, terms at related types,
  neutral heads and eliminations, contexts, and dependent substitutions.
  Names such as `RelTy`, `RelTm`, and `RelSub` below are provisional.
- [ ] Make the statements uniform in target contexts, weakening, universe
  instances, and the two independently chosen normalization witnesses.
  Dependent applications need terms at related types, not only terms at a
  syntactically identical type.
- [ ] For products, quantify over related arguments in future contexts.
  For neutral types, retain structural head and argument information.
  Account for `nfProof` retaining its proposition, and for record eta
  comparing projections.
- [ ] Give Rocq-accepted definitions and the actual well-founded recursion
  or induction supporting reflection/reification. A substituted codomain
  need not be smaller syntactically, and unary normalization alone does not
  prove arbitrary substitution closure.
- [ ] Use `typing_cumulSpec0_ind` for the later fundamental theorem. Its
  `typing_size'` counts conversion premises; ordinary `typing_size` does not.
  Keep this derivation induction distinct from the argument needed to
  construct the semantic relation itself.
- [ ] Account explicitly for global declarations. The combined principle
  is for a fixed environment; constants' bodies and declaration typings may
  require an outer induction over well-formed environment prefixes, with
  the necessary weakening and assumption transport proved.

**Exit criterion:** definitions and structural lemmas compile without
completeness parameters. If positivity, universe stratification, or a
decrease proof is missing, document that exact obligation before building
more wrappers. Do not replace it with a new assumed class.

### Milestone B: prove substitution and application compatibility first

- [ ] Prove identity, weakening, extension, and composition for related
  substitutions. Handle assumptions and local definitions, including the
  dependent types of later entries.
- [ ] Prove compatibility for sorts, products, lambdas, local definitions,
  and type transport. Universe equality must use the existing comparator's
  interpretation of constraints, not syntactic equality of expressions.
- [ ] Establish an application lemma of the following schematic shape:

  ```text
  RelTm (Pi A B) f f'  and  RelTm A a a'
      -> RelTm (B[a]) (f a) (f' a')
  ```

  Its actual statement must also provide the relation between `B[a]` and
  `B[a']` and carry the required typing information.
- [ ] Prove the substitution instance theorem under `RelSub`: related
  bodies remain related after substitution of related arguments. Derive
  beta, zeta, and function-eta compatibility from these results.
- [ ] Cover a neutral application whose head becomes a lambda after
  substitution. Transporting the original neutral derivation cannot cover
  this case; normalize the resulting applications and relate their results.
- [ ] Connect the relation to the actual `deep_type`/`deep_normal` witnesses
  by reification. Use determinism to reconcile independent witnesses for
  the same resulting term.

**Exit criterion:** a checked function-fragment proof handles dependent
application, beta, eta, and type transport without any `hTypeComplete`,
`NormalComparisonComplete`, or neutral-inversion hypothesis. This is the
first feasibility checkpoint, not completion for the full calculus.

### Milestone C: settle irrelevant-case guards early

This is the second feasibility checkpoint. Work on it before completing all
the routine constructor cases.

- [ ] Relate the instantiated predicate and branch contexts and the two
  guard types. Keep the comparison under `ic_context`, which extends the
  ambient context by the branch context.
- [ ] Prove equality of test outcomes for the two related instances by
  reifying their corresponding guard types and using
  `normal_form_eqb_compat`. Supply the semantic premises through the mutual
  proof or smaller fundamental-theorem hypotheses, not full completeness.
- [ ] In the `cumul_iota_irrel` fundamental case, use the induction
  hypothesis for its explicit declarative guard premise to obtain equality
  of the guard normal forms. This must justify the operational accepting
  step before relating the reduct to the branch substitution.
- [ ] Handle the rejecting branch as well: the neutral comparison must
  include the stored test data and the normalized motive and branches.
  Neither branch may require normalization of the proof scrutinee.
- [ ] Distinguish context transport from arbitrary substitution. A test
  that rejects before substitution may accept afterwards. The needed
  statement compares the **two resulting related instances**, not either
  result with the original boolean. Likewise, neutrality need not survive
  substitution.
- [ ] Reuse `irrelevant_case_test_consistent` only for different witnesses
  of the same syntactic test. It does not by itself prove stability under
  conversion of the guard types.

**Exit criterion:** acceptance from a declarative guard and agreement of
related resulting tests are proved with a checked decrease argument. The
proof does not call the current `irrel_test_move` or `weak_head_move`.

### Milestone D: cover the remaining term formers and equations

Keep a clause ledger for every active constructor of `typing` and
`cumulSpec0`; the latter currently has 29 constructors. Do not omit typing
cases merely because they have no dedicated conversion congruence rule.

| Family | Required proof work |
| --- | --- |
| Neutrals and constants | Relate variables, opaque constants, applications, projections, stuck fixpoints, and stuck cases structurally; handle transparent constants by their body equations and universe instantiation. |
| Inductives and constructors | Relate universe instances and the full dependent argument spine, with result-type transport at each argument. Reuse the existing telescope restrictions. |
| Relevant and empty cases | Relate motives, branches, and scrutinees; handle constructor iota and stuck/empty cases. Preserve comparison of `pparams ++ pindices` from the corrected congruence rule. |
| Projections and record eta | Relate substituted field types and projected fields. Include constructor projection and cofix unfolding under projection. |
| Fixpoints | Relate definition types and bodies under their recursive contexts, recursive-argument indices, stuck applications, and permitted unfolding. Use the existing guard and unfolding-typing results. |
| Cofixpoints | Relate definition blocks and spines; justify unfolding only in the eliminations provided by the rules. Do not assume bare cofixpoints and their unfoldings have identical normal forms. |
| Proof irrelevance | Erase proof bodies while proving the comparison of the propositions retained in `nfProof`. |
| Equivalence and retyping | Prove semantic reflexivity, symmetry, transitivity, and conversion of the assigned type. Track both sorts and both contexts where necessary. |

The fix/cofix and inductive clauses may require additional internal mutual
invariants. Each must be proved from the allowed foundations. Neither a
new positivity assumption nor an extra restriction on accepted recursive
definitions counts as finishing the stated target.

**Exit criterion:** every active rule has a proved compatibility lemma or
an explicit branch in the simultaneous proof. No eliminator case invokes
algorithmic completeness to regain a lost induction hypothesis.

### Milestone E: close the fundamental theorem and extract completeness

- [ ] Instantiate `typing_cumulSpec0_ind` with validity under related
  substitutions for typing, and related interpretations for conversion.
  Thread the global-environment invariant from milestone A.
- [ ] Discharge the `type_Cumul` and `cumul_Cumul` cases through the semantic
  type-transport lemma. They must use the available conversion induction
  hypotheses, not a separate call to completeness.
- [ ] Instantiate the resulting conversion theorem with the identity
  substitution and reify into equality of the supplied deep normal forms.
- [ ] Choose one final extraction path: prove
  `NormalComparisonComplete` and use `type_comparison_complete_of_normal`,
  or prove `DeepTypeComparisonCompleteWhnf` and use
  `deep_type_comparison_complete_of_whnf`. Do not use the two equivalence
  bridges to justify each other.
- [ ] Audit `Check @deep_type_comparison_complete` and `Print Assumptions`
  before changing public wrappers.

**Exit criterion:** `DeepTypeComparisonComplete Σ` is a theorem with only
the assumptions in section 1. No semantic-validity, substitution-closure,
neutral-inversion, or comparison-completeness obligation escapes as a
parameter of that theorem.

### Milestone F: integrate the theorem

- [ ] Supply the proved theorem to the existing term-comparison bridge,
  four inversion proofs, and weak-head context-movement proof.
- [ ] Remove `hTypeComplete` from the assembled `complete_closed` and
  `coincidence` interfaces. Generic conditional lemmas may remain useful,
  but clearly distinguish them from the completed public assembly.
- [ ] Update [PCUICDeepNormalize.v](pcuic/theories/Conversion/PCUICDeepNormalize.v),
  [PCUICConversionDecision.v](safechecker/theories/PCUICConversionDecision.v),
  and [PCUICConversionFragment.v](safechecker/theories/PCUICConversionFragment.v),
  then follow their callers. Replace supplied completeness with the proved
  theorem. Where a wrapper did not previously take Property 1, expose that
  allowed premise explicitly if the new proof needs it.
- [ ] Preserve the computed boolean answers and the checked-telescope
  wrappers' `None` result for unsupported declarations.
- [ ] Update [PLAN.md](PLAN.md), [TO_REVIEW.md](TO_REVIEW.md), and
  [deep-normalization.md](deep-normalization.md) with actual compiled
  dependency signatures. Continue to list endpoint typing separately.

## 4. File and import organization

Suggested new modules under `pcuic/theories/Conversion/`:

1. `PCUICNormalLogicalRelation.v`: relation definitions and structural
   reflection/reification lemmas.
2. `PCUICNormalCompatibility.v`: related substitutions and compatibility
   with term formers, reductions, and guard tests.
3. `PCUICNormalFundamental.v`: simultaneous fundamental theorem and the
   independent comparison-completeness theorem.

Adjust this split to the actual mutual dependencies; register new modules
in `pcuic/_RocqProject.in` as they become buildable.

`PCUICAlgoConvInversion.v` currently mixes independent soundness helpers
with completeness-dependent consumers and final assembly. If the new proof
needs those independent helpers, first move the relevant section into a
module below both the fundamental theorem and final assembly. Do not create
an import cycle by importing the existing final assembly back into its new
completeness proof. Audit signatures after any move; preserve the existing
generic comparison bridges.

## 5. Validation and definition of done

Use Rocq 9.4+alpha from the existing toolchain:

```sh
env PATH=/opt/opam/rocq-dev/bin:$PATH make -j4 all
git diff --check
```

Compile the affected modules during development and run the full build after
integration. Extend
[PCUICConversionDecisionTests.v](safechecker/theories/PCUICConversionDecisionTests.v)
with interface assertions for the new signatures and focused regressions
for the difficult proof cases:

- dependent application with beta, eta, and retyping;
- a neutral head becoming a redex after substitution;
- corresponding irrelevant-case tests accepting and rejecting, including
  substitution that changes an initially rejecting test to acceptance;
- corrected case-index congruence, retaining the existing negative example;
- record eta and constructor projection;
- fix/cofix congruence and the supported unfolding eliminations;
- rejection implying absence of declarative conversion without a caller
  supplying completeness.

The final audit must include both signatures and axioms:

```coq
Check @deep_type_comparison_complete.
Check @complete_closed.
Check @coincidence.
Check @deep_nf_complete.
Check @compare_typed_terms.
Print DeepNormalizationIn.
Print Assumptions deep_type_comparison_complete.
Print Assumptions complete_closed.
Print Assumptions compare_typed_terms.
```

`Print Assumptions` alone is insufficient: an unproved Section hypothesis
can become an ordinary theorem parameter and therefore requires a signature
check. Existing guard-checker and Rocq primitive assumptions must remain
distinguishable from any proposed new axiom.

Completion requires all of the following:

- [ ] The independent completeness theorem has a kernel-checked proof.
- [ ] Public complete conversion/decision interfaces require no supplied
  comparison completeness or term-inversion theorem.
- [ ] `DeepNormalizationIn` still has exactly its two unary fields.
- [ ] No admits, new axioms, disabled checking, stronger Property 1, or
  unadvertised language restriction fills a proof gap.
- [ ] Full build, interface assertions, and relevant regressions pass.
- [ ] Documentation states that endpoint typing is still assumed.

## 6. First implementation session

Start with milestone A and the dependent-application part of milestone B.
Write the strengthened semantic statements and their recursion argument,
instantiate the existing combined induction for the core cases, and expose
the exact substitution/reification subgoals. Then test the design against
milestone C's irrelevant guard before expanding to all inductives and
recursive definitions. More public wrappers should wait until this proof
architecture has passed those two checkpoints.
