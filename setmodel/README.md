# A set model of the kernel: consistency

This subproject proves that the kernel of `pcuic/` is consistent, by
interpreting well-formed environments and typed terms in every model of an
intuitionistic set theory with universes. The structural consistency proof
uses the PCUIC guard. The direct nested recursion lemmas also import the
Template guard and its list elimination proofs. Run `make setmodel` from the
repository root to build the prerequisites and the model.

The public statements live at the root of `theories/`. The direct model
uses Core, Inductive and Guard. The default build also checks the legacy
encoding and the comparison between the two interpretations.

| Folder | Content |
|---|---|
| [Core](theories/Core/) | Set theory, shared fixed-point lemmas, interpretation of terms and soundness of typing |
| [Inductive](theories/Inductive/) | Direct interpretation of ordinary and supported nested mutual blocks and fixpoints, with concrete instances in [Instance](theories/Inductive/Instance/) |
| [Guard](../guard/README.md) | Guard conditions and semantic lemmas for recursion |
| [Legacy](theories/Legacy/) | Nested-to-mutual encoding, consistency results, comparison with the direct model and the [experimental pipeline](theories/Legacy/Pipeline/) |

## What is proved

The two review-surface files state the theorems as module types; the files
proving them implement those module types for every model of the set theory.

- [`theories/ConsistencySpec.v`](theories/ConsistencySpec.v), proved in
  `Consistency.v`. `ConsistencySig` (`Consistency`): for `wf_ext Σ`,
  `only_plain Σ` (every inductive block passes plain positivity,
  `plain_decl`) and `axiom_free Σ` (no constant without a body but the
  quotient constants), there is
  no closed term of type `forall P : SProp, P` (`sprop_consistency`, with
  `sprop_checker_flags`) nor of type `forall P : Prop, P` (`prop_consistency`,
  with `prop_checker_flags`), and no closed term inhabits a declared inductive
  type without constructors (`empty_inductive`, any flags).
- [`theories/CheckerConsistencySpec.v`](theories/CheckerConsistencySpec.v),
  proved in `CheckerConsistency.v`. `CheckerConsistencySig`
  (`CheckerConsistency`): the corollary for global environments, at the
  judgement a checker establishes (`wf Σ`). In a well-formed global
  environment satisfying the same side conditions, no declared constant has
  type `forall P : s, P` for a propositional sort `s`, whatever the
  annotations of the product (`wf_env_no_forall_P_P`), nor a declared
  inductive type without constructors as its type
  (`wf_env_no_empty_constant`).

Both sets of theorems use the [direct interpretation](#direct-interpretation)
of ordinary and nested mutual inductives. Their statements follow
from the more general theorems by `only_supported_of_wf` (typing and
`only_plain` give `only_supported`) and `only_supported_direct_okb`. This
inclusion requires no hypotheses about containers or strict propositions
beyond `only_plain` itself.

Both are stated for typing at the recursor-shaped guard
`structural_guard_checker`
(`guard/Structural/Checker/PCUICStructuralGuard.v`), whose contract
`GuardCheckerCorrect` is proved
(`PCUICStructuralGuardCorrect.structural_guard_checker_correct`). The
statements have no premise about the guard.

Each theorem has three variants with axioms, stated after the axiom shapes:
`ConsistencyAxiomsSig`/`CheckerConsistencyAxiomsSig` (`ConsistencyAxioms`,
`CheckerConsistencyAxioms`; every model of `IZFU`, `safe_axioms`),
`ConsistencyEMSig`/`CheckerConsistencyEMSig` (every model of `IZFU_EM`,
`classical_safe_axioms`, adding excluded middle) and
`ConsistencyACSig`/`CheckerConsistencyACSig` (every model of `IZFU_AC`,
## Layer 1: Core (CIC without inductive types)

`theories/Core/` interprets the terms and contexts of PCUIC in a model `Z` of
the set theory `IZFU` ([`Core/SetTheory.v`](theories/Core/SetTheory.v)) and
proves that typing is sound for that interpretation
([`Core/ModelSound.v`](theories/Core/ModelSound.v)). The soundness theorem
is abstract in the inductive types: it is stated for an arbitrary model `g`
of the environment (`genv`) and takes what it needs of `g` as three
boundary records, all in `Section Rec` of `ModelSound.v`:

```
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (g : genv).
```

- `const_interp`: the constants (and the quotient constants) have
  interpretations in `g` (fields `ci_const`, `ci_delta`, `ci_quot`,
  `ci_quot_ty`, `ci_quot_lift`).
- `ind_fix_interp`: every inductive type, its constructors, case analysis
  and projections, and every accepted block of fixpoints, has an
  interpretation; the premises of an accepted block of cofixpoints never
  hold (`ri_cofix`).
- `decl_facts`: syntactic facts that hold of every declaration the kernel
  accepts (`df_closed`, `df_single_ctors`, `df_irr_prop`, `df_proj_rec`,
  `df_uniq`, `df_free`).

The comment above these records in the source says: "No positivity
criterion and no concrete guard occur; [gc] is the abstract guard class
[typing] is parametrised by." The theorem is

```
Theorem model_sound_rec :
  genv_ok g -> const_interp -> decl_facts -> ind_fix_interp -> sound_par Σ g.
```

a repackaging of `model_sound_par`.

### The corollary without inductive types

[`Core/ModelNoInductives.v`](theories/Core/ModelNoInductives.v) instantiates
the boundary records for environments that declare no inductive type. "No
inductive type" is expressed through the positivity criterion: typing is
parametrised by a class `PositivityCriterion`
(`common/theories/EnvironmentTyping.v`), and Core uses the criterion that
rejects every block:

```
Definition no_positivity : PositivityCriterion := {| positive_inductive _ _ _ := False |}.
```

The theorem, in `Module ModelNoInductives (Import Z : IZFU)`, at an
arbitrary guard `gc` with `GuardCheckerCorrect`:

```
Theorem consistency_no_inductives (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext no_positivity cf gc Σ -> axiom_free Σ.1 ->
  Sort.is_propositional s = true ->
  Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
```

`axiom_free` is restated in this file (no constant without a body but the
quotient constants). The caveat on "no inductive type": the kernel condition
`on_inductive_positive` is

```
        on_inductive_positive : (arities_decl mdecl = mdecl) +
          positive_inductive Σ mind mdecl;
```

so a block equal to its arity-only view (`arities_decl`: no constructors,
no eliminations, no projections, `common/theories/Environment.v`) is
accepted without the criterion. Such blocks may occur in `Σ`; the model
interprets each as the empty set (`triv_ind_fix_interp`). Quotient constants
need a non-empty retroknowledge, which the first hypothesis excludes.
Nothing in `Core/` depends on `Inductive/` or `Legacy/` (checked by
`design/r218/coredep.py.txt`, below).

## Layer 2: Inductive types and fixpoints

`theories/Inductive/` interprets ordinary, mutual and supported nested
inductive types and supplies the model required by Core. The corresponding
tests live in [`tests/Inductive/`](tests/Inductive/).

For fully qualified imports, replace `MetaRocq.SetModel.Mutual` with
`MetaRocq.SetModel.Inductive`. Short imports such as
`From MetaRocq.SetModel Require Import ModelBlocks.` still work.

### Interface for positivity and guard instances

- [SetModelPositivitySpecification.v](theories/SetModelPositivitySpecification.v)
  specifies the constructor telescope evidence required from positivity.
- [SetModelGuardSpecification.v](theories/SetModelGuardSpecification.v)
  specifies how to interpret accepted fixpoints and rule out typed
  cofixpoints. It provides induction hypotheses for functional recursive
  fields, which a guard proof may ignore.
- [SetModelInstanceSpecification.v](theories/SetModelInstanceSpecification.v)
  combines those requirements for one checker configuration.
  [`soundness_of_semantic_instance`](theories/SetModelInstanceSpecification.v)
  constructs an environment model and proves soundness of typing and
  conversion for the same interpretation. Consistency and emptiness of
  constructor-free inductives follow from this theorem.
- [SetModelInstantiation.v](theories/SetModelInstantiation.v) assembles the
  four existing configurations and provides a conditional constructor for
  replay, `Instances.replay`.

The generic theorems assume `only_plain` for the inductives.
`only_supported_of_wf` derives the remaining support conditions from
well-formedness. Empty retroknowledge and semantic validity of the axioms
are still required.

`ModelConsequences` proves consistency and emptiness once for a
`TypingModel`, which pairs an environment model with sound typing.
The plain construction supplies this evidence from a `ModelInstance`.
The nested construction uses `direct_okb` and its own shape laws, and
the replay extension uses `replay_typing`. This lets all three reuse the
final argument without requiring nested containers to satisfy `only_plain`.

### ElimGuard proof

`Instances.syntactic_elim` pairs syntactic positivity with ElimGuard.
It shares the inductive interpretation of `Instances.syntactic_reject`
and supplies a proof for the eliminator blocks that ElimGuard accepts.

[PCUICFixElimGuardSemantics.v](../guard/Elimination/Instance/PCUICFixElimGuardSemantics.v)
describes the arguments passed to each constructor method. For the successor
branch of natural number elimination, the method receives `k` and the
recursive result at `k`. The
[semantic proof](../guard/Elimination/Instance/PCUICFixElimGuardSemanticsCorrect.v)
uses constructor induction to build these results, proves that applying
the method gives a value in the motive at `S k`, and shows that the
resulting graph satisfies the original fixpoint equations uniquely.
The proof uses the method types in the eliminator signature and needs
no additional branch typing obligations from the guard.

### Structural guard proof

The structural proof is generic in the guard checker `gc`
(with `GuardCheckerCorrect`) and asks of it the class of
[`Inductive/GuardShape.v`](theories/Inductive/GuardShape.v):

```
Class GuardShape {gc : GuardChecker} : Prop := {
  gsh_obligations : forall (Σ : global_env_ext) mfix,
    guard_obligations Σ mfix = FixShape.fix_obligation_list Σ mfix ;
  gsh_cofix : forall (Σ : global_env_ext) Γ mfix, cofix_guard Σ Γ mfix -> False }.
```

What the model needs of the guard is the record `guard_sound` of
[`Inductive/ModelGlobal.v`](theories/Inductive/ModelGlobal.v):

```
Record guard_sound {cf : checker_flags} {gc : GuardChecker} : Type := {
  gs_fix : forall (Σ : global_env_ext) (g : genv), fix_blocks Σ g;
  gs_cofix : forall (Σ : global_env_ext) Γ mfix, cofix_guard Σ Γ mfix -> False }.
```

and `shape_guard_sound` (same file) builds it from any `GuardShape`.

**Direct nested recursion.** The separate
[set-model extension](theories/Inductive/ModelNestedGlobal.v) uses the existing
PCUIC interpretation of fixpoints. For example, when a constructor has a
field of type `List (Tree A)`, the induction hypothesis covers every tree in
the list. The list spine and the result of a fold do not themselves become
smaller trees.

* `global_nested_ind` obtains constructor field membership in the family
  restricted by the induction predicate. `field_shape` covers direct
  occurrences, compositions of accessible containers in their first
  parameter, and functions over a fixed domain. It requires the corresponding
  smallness and container invariants. The induction principle transfers to
  later environments that agree on the declarations used by the block.
* [ModelNestedGuard](theories/Inductive/ModelNestedGuard.v) proves existence and
  uniqueness for data and proof blocks under the respective branch premises.
  Data branches can read recursive answers at typed smaller inputs, inspect
  further constructors and use earlier answers in later computations.
  [ModelNestedList](theories/Inductive/ModelNestedList.v) relates callback traces
  to container support.
* [ModelNestedCalls](theories/Inductive/ModelNestedCalls.v) recovers the scans of
  individual functions and case arms from the executable block decision.
  `aligned_sound` uses those scans to authorize calls on marked arguments.
  It handles case branches, lambdas, local helpers and list folds.
  `lean_nested_block` and `lean_nested_proof_block` use the decision of
  `lean_template_guard` when the ordinary structural check returned false.
* `nested_fix_ok` discharges the model's fixpoint case from `fix_prems` and
  a nested block certificate. `nested_sound_in_par` combines this case with
  a separately supplied solver for ordinary blocks and cofixpoint rejection.

[ModelNestedAlignment](theories/Inductive/ModelNestedAlignment.v) derives
`block_alignment` and `proof_alignment` from typing rules for open bodies.
The rules keep the recursive functions out of the environment used to
type ordinary terms. They recover the actual PCUIC meaning after the
recursive functions are inserted. The lemmas `checked_value`,
`checked_method` and `checked_call_arguments` consume matching entries in
the guard obligations of `type_Fix` when available.

For unary functions over parameter-free, unindexed families with a common
result type, `lean_paths` uses a syntactic derivation (`path_block`), field
annotations and the model laws. It handles successive constructor matches,
a typed base value, recursive calls on fields and ambient unary methods.
The regression `AlignmentTest.inferred_alignment` derives alignment for a
call on the predecessor of the predecessor. The guard rejects the variant
calling on the original input.

[ModelDependentAlignment](theories/Inductive/ModelDependentAlignment.v)
extends the derivation to mutual blocks with different arities,
parameters, indices and dependent results. The major is the last
argument of the stripped telescope. `dependent_alignment` substitutes
the actual spine into the residual type of the called member. On a
constructor match it instantiates the branch telescope, including
universe and parameter substitutions, and lifts earlier field paths
through the new binders. `lean_dependent_block` packages the data or
proof case using the executable guard decision and nested induction.
The regression `DependentCallTest.inferred_call` checks a four-argument
call returning `Vec n` in the successor branch of a three-argument caller.
It exercises the call rule in isolation.

[ModelReplayGuard](../guard/Replay/Semantics/ModelReplayGuard.v) derives
`checked_block` by replaying the viewed Template block against the
annotated PCUIC bodies. For direct constructor fields it obtains the
induction hypotheses from ordinary mutual induction. It checks signatures,
dependent call arguments, result indices and strict descent. It generates
typing obligations for leaves, non-variable arguments and ambient methods
applied to recursive results. For a lambda-headed recursor rule applied
to local assumptions, `beta_step_sound` checks the original annotated
domain and the relevance of the lambda and application. The semantic
proof uses substitution and application of a set-theoretic function at
an argument in its domain. It restores the original body for every
recursive oracle, including any remaining applications. When a method
takes several recursive results, replay checks the function prefix as
well as the last argument. Each recursive result needs its own descent
evidence. The new prefix rule uses a nondependent product with a
nonpropositional codomain.

[PCUICContextInsertion](../pcuic/theories/Syntax/PCUICContextInsertion.v)
characterizes terms that avoid a range of de Bruijn indices.
`avoids_binders_iff_lift` proves that removing `n` binders below `h`
locals and lifting back recovers the term exactly when the term has the
form `lift n h u`. The test includes cached types and allows references
to variables beyond the removed binders.

[ModelContextInsertion](theories/Core/ModelContextInsertion.v) proves
that inserting arbitrary values into an environment preserves the
interpretation of a lifted term. `interp_remove_binders` applies this
fact to a successful binder test. `semantic_typing_insertion` transports
membership from the smaller context, and `semantic_typing_lift` lifts
both the term and its type. Only the original assignment must satisfy
its context. These results apply to any insertion depth and width.
[ModelContextInsertionTests](tests/Core/ModelContextInsertionTests.v)
inserts two arbitrary values below a local variable and checks which
indices a cached codomain can refer to under a lambda.

Nested replay uses the number of mutually recursive definitions as
the insertion width. `live_env_insertion` establishes the environment
relation for every recursive oracle. Before splitting a match or
inspecting an application, replay checks whether the annotated term
avoids those binders. `replay_nonrecursive_branch` proves that the
generated typing entry suffices at every replay depth, with the usual
shortcut for a local data variable. The entry still requires a typing
proof when the automatic checks leave it pending.

An ambient method can also receive a callback that calls the recursive
function. For a data result and a nonpropositional callback codomain,
`visit_callback_sound` verifies the annotated domain and codomain and
replays the callback body under a fresh binder. `shifted_sound` lifts the
captured field paths and their indices. The callback argument has no
descent evidence. A separate obligation checks that the codomain has
the specified sort for every argument. This lets the model interpret
the callback as a function for each recursive oracle.

[ReplayObligations](../guard/Replay/Model/ReplayObligations.v) checks the two
judgments required by `type_Fix` for each generated obligation. It checks
the closed term against its product and the product against its sort.
The checker handles variables, sorts, products, lambdas, applications,
constants and saturated inductive and constructor nodes. It substitutes
actuals into dependent telescopes and uses the verified universe-instance
test. It compares annotated types exactly, with one additional rule for
the application of a case motive to a constructor. Beneath the closing
lambdas, it checks the premises of a typed head beta step on the expected
type and converts the term back to the original type. Other conversions
and unsupported syntax can still prevent certification.

[ReplayDepth](../guard/Replay/Model/ReplayDepth.v) bounds the traversal by
counting applications, lambdas and case arms in the annotated block.
Substitution of a local variable preserves this weight, so contracting
a rule on a variable strictly decreases it. `alignment_bound` and
`bounded_obligations` prove that larger depths give the same decision
and the same obligations. `ReplayObligations.budget_spec` proves that
the maximum size of the closed subjects suffices whenever any fuel
would succeed. The staged interface computes both bounds per block.

The [tests](../guard/Replay/Regressions/ModelLeanGuardTests.v) include
`applied_rule_typed`, a complete PCUIC typing derivation for a nested
match with an unreduced rule application. `pending_rule` checks the same
block with a pending inductive signature. In `structural_view_typed` the
view passes the structural test while the original application fails it.
Replay uses the separate descent scan of the view and proves typing for
the original application. `two_results_typed` passes the results of calls
on two different descendants to the same binary method. The tests reject
a call on the original input in either position, a wrong domain hidden
by the rule view, and an ambient method of the wrong type.
In `captured_callback_typed`, the callback may recurse on either of
two captured predecessors. The immediate predecessor uses structural
checking and case replay. The second predecessor needs the nested descent
scan. The tests reject recursion on the arbitrary callback argument
or the original input, and reject a missing codomain obligation.

`replay_semantic_guard_sound` proves the semantic guard interface for
arbitrary hints. It uses `guard_environment` to interpret constructor
branches and obtain induction on recursive fields. The proof relates the
major argument selected by replay to `check_one_fix`, so the kernel's
`wf_fixpoint` supplies the required finiteness check.

[GuardInterface](theories/Inductive/Instance/GuardInterface.v) states the
direct route for any guard with `GuardSolves` (fixpoints accepted by the guard
have unique solutions, cofixpoints are rejected), assuming `PositivityStable`
and `ModelPositivityShape` for the positivity criterion.
[GuardPositivity](theories/Inductive/Instance/GuardPositivity.v) instantiates
it at `postel_positivity_criterion`, for which both laws hold for every guard,
and transfers production `wf`/`wf_ext` to it (`production_consistency`,
`production_env_model`, `production_typing_model`,
`production_empty_inductive`).
[LeanReplayDirect](../guard/Replay/Instance/LeanReplayDirect.v) applies this
to the replay guard alone: `replay_consistency_production`,
`replay_env_model_production` and `replay_empty_inductive_production` assume
exactly empty retroknowledge, `wf_ext` (`wf` for the environment model) at
`pcuic_positivity_criterion (replay_guard find)` under `replay_guard find`,
`axiom_free`, `direct_okb = true`, and, for consistency, a propositional sort
`s`; there is no positivity or guard-law hypothesis and no structural
`bottom` part.

The [semantic guard interface](theories/SetModelGuardSpecification.v)
makes the same constant interpretation available to guard proofs and
to typing and conversion. The field `guard_environment.ge_ind` identifies the
interpretation of an informative inductive with its semantic definition
for fitting parameters. This lets a guard proof construct an inhabitant
using a constructor. The field `guard_environment.ge_constants`
provides constant types, defining equations and quotient semantics.
The field `ge_small` supplies constructor telescope smallness.
Together with `ge_ind` and `ind_sem_sorted`, it gives the carrier's
sort membership before any recursive assignment is available.
[ModelGlobal](theories/Inductive/ModelGlobal.v) obtains this record
from the completed model and also constructs it for the temporary
arities used while checking inductive declarations. The
[alias regression](../guard/Nested/Regressions/ScopedDescentBoundary.v)
shows why the definition equation matters for fixpoint signatures.

[NestedProduction](../guard/Nested/Instance/NestedProduction.v) applies the
same production interface to `pcuic_lean_guard`. It provides
`nested_env_model_production`, `nested_typing_model_production`,
`nested_consistency_production` and `nested_empty_inductive_production`.
[MethodInstances](../guard/Nested/Model/AmbientMethods.v) and
[MultipleBlocks](../guard/Nested/Model/MultipleBlocks.v) expose the same
four results without the `nested_` prefix. All three instantiate
`GuardSolves` with `spines = false`. They obtain unique solutions from
`guard_environment` during model construction, including at a pending
inductive declaration, and reject cofixpoints.

[NestedPlain](../guard/Nested/Instance/NestedPlain.v) proves production
consistency for the dedicated list guard and the NestedStructural,
OpenStructural, MethodStructural and AutomaticNested extensions with
`spines = true`. The resulting `environment_constructor_fields` premise
excludes the nested list field. For actual descent through a list field,
the [existing model proof](../guard/Nested/Instance/NestedListGuardDirect.v)
uses the completed inductive model to obtain induction on the elements
of the list. The corresponding `spines = false` result for these policies
remains open.

[ReadbackSolves](../guard/Nested/Instance/ReadbackSolves.v) provides
`original_recursor_solves` for the executable `RecursorView.checker`
with `spines = true` and the model's `em_hyp` principle.
[RecursorStructural](../guard/Nested/Instance/RecursorStructural.v)
uses the case shapes of the inspected block together with the original
body typing. In [ModelFixType](theories/Inductive/ModelFixType.v),
`structural_steps` supplies locality and result membership on partial
assignments. The lemma `fix_ok_original` uses membership excluded
middle to extend a partial table while keeping every typed answer.
For independent blocks and inspected structural or unary match cases,
`original_recursor_fix` needs no assumption on unrelated constructor fields.

[RecursorDirect](../guard/Nested/Instance/RecursorDirect.v) proves
`guard_solutions_at RecursorView.checker` for the direct model, including
genuinely nested fields. It uses `em_hyp` and the direct model's
`params_below` and `nested_blocks_mono` facts. Its model, consistency and
empty-inductive theorems use the direct split between the inductive
environment and the definitions checked above it. The general
`GuardSolves` interface at `spines = false` does not supply these model
facts. That case and the general `ScopedDescent.policy` fixpoint proof
remain open.

[ScopedFields](../guard/Nested/Instance/ScopedFields.v) proves a
constructive case of the original scoped policy for mutual recursion over
a single finite tree type. It uses `ge_rec` to represent semantic inputs
and `ge_branch` to track direct recursive fields among ordinary data
fields. Additional lambdas can bind parameters after the tree argument.
For the supported body forms, `scoped_fields_iff` reduces dependent
computational results to simultaneous signature inhabitation.
`scoped_arguments` supplies an initial assignment from expressions
over each member's parameters. This covers the identity on trees and
the polymorphic accumulator in the labelled tree regression. These
proofs require no membership excluded middle, choice or spine induction.

`Instances.replay` also requires `GuardCheckerCorrect` for the chosen
hint policy. The tests `erased_replay_not_correct`,
`bounded_completed_not_correct` and `selected_completed_not_correct`
show why this matters. Adding a fresh pending inductive preserves all
previous lookups, but `completed_stage` cannot translate its arity.
The resulting structural fallback rejects a previously accepted nested
match, violating `guard_extends`. The separate `pending_rule` example
supplies the actual stage and succeeds.

### Replay by lookup

`ReplaySelectionF.lookup_replay` reads the mutual inductive declaration
of the major argument and translates that declaration alone. This is a
separate replay policy for direct fields. It refuses a missing or pending
major declaration, and it can reject blocks that need additional staged
declarations. The production Lean checker and the whole-environment
replay policies remain available.

`lookup_replay_kept` preserves acceptance and generated obligations under
inductive lookup agreement. `lookup_arities_transfer` and
`lookup_arities_swap` handle temporary arities. `lookup_body_stable`
covers sealing constant bodies. The model supplies constructor scope
through `ge_closed` and `ic_ctors`, so replay can derive field scope
without walking the ambient declarations. `lookup_semantic_sound`
establishes semantic soundness for this policy.

The [tests](../guard/Replay/Regressions/ModelLeanGuardTests.v) show that the
previously lost nested match remains accepted with unchanged obligations
when an unrelated arity is added. `MethodSubstitution.lookup_identity`
also proves acceptance after substituting the identity function for an
ambient method applied to a recursive result. The raw law still fails.
`MethodSubstitution.method_inst_fails` uses a number in function position
in an untyped source, then substitutes zero for that number.

### Closed recursive blocks

[ReplaySelectionF.closed_replay](../guard/Replay/Model/ClosedReplay.v) runs
bounded lookup replay with an empty source context. The theorem
`closed_correct` proves `GuardCheckerCorrect` for every choice of checker
flags. [Instances.closed_replay](theories/SetModelInstantiation.v) combines
this proof with `closed_replay_semantic_sound` and production positivity.
It requires no extra guard laws.

The guard accepts only blocks closed over term variables. A recursive
function can take a method as an explicit parameter. It cannot capture
the ambient method from the substitution counterexample. Every generated
obligation must also be closed under its own telescope. Cofixpoints are
rejected.

Replay and obligation generation use the same representative. PCUIC's
`nl` removes binder names while retaining relevance. Stripping outer
signature lifts allows a raise to introduce a fresh universe. The
remaining block and every emitted obligation, including declaration
sorts, must have no free universe variables. This restriction makes
universe substitution act as the identity on the representative and
its obligations. The theorem `closed_universes` proves both acceptance
and equality with the substituted obligation list.

The original block supplies the typing derivations. The proof
`canonical_solution` transports the unique semantic solution back using
pointwise equality of the interpreted types and bodies. The
[tests](../guard/Replay/Regressions/ModelLeanGuardTests.v) derive PCUIC typing for
a beta-reduced recursor rule and for a closed fixpoint that passes a
recursive call under a callback. They also cover nested binder changes,
callback relevance, fresh signature lifts and rejection of free universe
variables.

### Structural and closed replay

`Instances.fallback` combines the two PCUIC guards with production
positivity. `fallback_accepts` proves that either decision suffices.
Structural success takes priority and keeps the original obligations,
including for open blocks. Otherwise the checker uses closed replay and
its obligations. Both policies reject cofixpoints.

`fallback_correct` proves all guard and obligation laws. A successful
replay fixes the major inductive lookup, so an unrelated extension cannot
turn structural rejection into acceptance. `canonical_skeleton` shows
that the structural check reads the same skeleton after normalization.
Universe substitution therefore preserves the selected obligations even
when signature raising introduces a fresh universe. `fallback_body_stable`
covers sealing constant bodies. `fallback_semantic_sound` obtains the
solution from the selected route using the actual typing premises.
The production Lean checker is unchanged.

### Synchronized Lean decisions

`ModelLeanGuard.pcuic_lean_guard` uses the Lean test on the PCUIC erasure.
`pcuic_lean_correspondence` proves the two guard decisions agree for each
valid stage. `lean_obligations` keeps structural obligations on structural
success and uses replay obligations when the annotations support replay.
If neither route works, the structural obligations still have to be
typed. In `Replay.synchronized_cast`, this exposes the untypable
`annotation_mismatch`. `lean_semantic_guard_sound` proves the model's
fixpoint solution property from the actual typing and semantic premises.
`Replay.synchronized_open` types both members of the ambient-method example.

In `Replay.synchronized_inst`, replacing the ambient method by the
identity function preserves acceptance of the application to a constructor.
The descent scan can skip this application because it is in scope and
contains no reference to the recursive block. The set-model proof carries
this absence of references through case arms, arguments and local binders.

`MethodSubstitution.synchronized_identity` also passes the result of a
decreasing recursive call through the identity. The scan checks each
lambda argument for recursive calls and gives computed results an unknown
descent mark. The model uses the same marks in `al_apply` and sequences
reads in the actual arguments with `al_lambda_arg`.

`MethodSubstitution.synchronized_returned` substitutes a higher-order
identity applied to the first-order identity. After flattening the
application, the scan reaches a variable with another argument pending.
The variable is in scope and cannot refer to a recursive binder.
`DirectListSoundness.returned_function` records these facts. All arguments,
including the recursive call, have already been checked at the application.

`synchronized_let` and `synchronized_capture` cover an identity returned
by a let and a lambda returning an outer variable. `scan_method` proves
acceptance for independent, well-scoped computed methods and lambdas
whose arguments pass the scan. The model uses `checked_actual` to justify
argument reads for variables, lambdas and computed methods.
[The obligation checker](../guard/Replay/Model/ReplayObligations.v)
checks a let in the extended context and verifies the result type after
substitution. A failed sort guess leaves an obligation for the caller.

[The certified policy](../guard/Nested/Model/NestedCertificate.v)
transports a whole block certificate through a typed substitution.
`MethodSubstitution.synchronized_inst_fails` concerns the stronger raw
guard law. It substitutes zero for a variable used as a function in an
untyped block.

[The typed example](../guard/Nested/Regressions/NestedMethodTyping.v)
substitutes predecessor written as a local fixpoint for a method applied
to a recursive result. The enclosing guard checks all actuals when the
whole local fixpoint is independent and in scope. Helpers that refer to
the enclosing block still require accessible arguments. In the model,
`checked_actual` justifies the former by the individual argument checks
and the latter by the absence of recursive references in accessible paths.

Replay checks the method prefix with the recursive result abstracted by
a fresh binder. `obligations_preserved` verifies the exact instantiated
obligation list for predecessor. The [annotation checker](../guard/Nested/Model/CandidateTyping.v)
recursively checks the predecessor block in both the body and the
remaining obligation. `replaced_obs` and `replaced_typed` recover the
obligations and typing under the synchronized guard by computation.
`invalid_inner` checks that substituting a looping method fails validation
even when the enclosing guard accepts it. Under the stable policy,
`stable_direct` checks the substituted block and `stable_typed` transports
the source certificate. These are per-block results. The raw Lean
decision alone does not provide a global certificate.

In `partial_preserved` the replacement is a function already applied to
an ambient number. Template moves that number into the argument list.
The [scanner proof](../guard/Nested/Checker/TemplateMethodSubstitution.v)
shows why lifting these captured arguments under the local and mutual
binders preserves scope and prevents references to the recursive block.
Replay recognizes the lambda head, checks the entire prefix and emits
exactly the instantiated obligations. `partial_typed` derives the
substituted fixpoint's typing under the synchronized policy.

### Replay in the direct model

[LeanReplayDirect](../guard/Replay/Instance/LeanReplayDirect.v)
proves semantic typing, consistency for propositional sorts and exclusion
of inhabitants of empty inductives for `replay_guard`. It allows a prefix
of definitions above an axiom-free, structurally well-formed base accepted
by the direct model, with empty retroknowledge. The full environment must
be well formed under replay. The proofs work for arbitrary source hints.
For completed declarations, `from_erasure` reconstructs the source from
PCUIC. `from_stages` can also use a stage with pending arities.
On the nested route with completed declarations and recovered block
metadata, `erased_replay_iff` characterizes replay acceptance as the Lean
decision together with `erased_alignment`. The theorem `erased_replay_fix`
combines those checks with the obligation decision and ordinary fixpoint
premises to derive typing.

For a source whose direct cast view equals the block's erasure,
`lean_replay_view_iff` compares the two guards at the same declaration
stage. It requires uniform relevance after rule instantiation, a
successful major inductive lookup and the independent fixpoint shape
check. Under those conditions, staged PCUIC replay accepts exactly when
Lean accepts and `alignment_at` succeeds at the computed bound. This
covers both structural and replay routes. `lean_replay_guard_view_iff`
gives the equivalence of the two guard decisions on aligned blocks.

`alignment_on_iff` allows any subset of members whose annotated bodies
avoid the recursive binders to be skipped in the alignment proof.
`alignment_visible_iff` uses the annotation skeleton to select that subset.
Its `no_hidden_recursion` premise requires that when a body's skeleton
has no references to recursive binders, its annotated body also has none.
It puts no condition on the caches of a visibly recursive member.

Under the stage, readback, relevance, lookup, shape, signature and visibility
premises, `lean_replay_agreement_iff` states exactly what remains to prove
for guard agreement. Only a Lean success outside the shared structural
route requires further checks. These are the replay path condition, a
nonempty major declaration, the universe arity and successful replay
of each visibly recursive body after stripping its leading lambdas.
`mixed_pair_alignment` uses the theorem on alignment for a pair with one
independent member and one recursive member. Only the latter needs a
proof about the replay visitor.

`alignment_independent` discharges alignment for blocks whose annotated
bodies avoid all recursive binders. It assumes the current stage, kernel
shape, a nonempty major declaration with the right universe arity and
the replay path condition. Each member has explicit lambdas through
its major argument, a major inductive at the common universe instance
and products of the common sort family. Kernel shape supplies the
common inductive key. Erasure and rule instantiation preserve member
positions and the leading lambdas. The generated obligations supply the
entry for each independent body, including bodies using local methods.
This proves presence of the entries. Their typing is a separate check.

Production uses `lean_template_guard` without these additional checks.
For an individual block, `staged_replay_sound` takes production acceptance,
a well-formed local context and successful `supplemental` checks to derive
the PCUIC guard, fixpoint shape and typed obligations. With the usual
definition typing and member lookup, `staged_replay_fix` reconstructs
the `type_Fix` judgment. Neither theorem requires choosing a traversal
depth or typing fuel.

The sufficient hypothesis `covers_stage` of `lean_guard_spec` requires
all accepted blocks with typed definitions to pass `supplemental`.
**This fails in general.** In the regression `no_universal_coverage`,
a constant function matches its input and then its predecessor. Both
structural guards accept the block. The successor branch contains a
match that the first obligation check leaves in `ReplayObligations.pending`.

[ReplayCases](../guard/Replay/Model/ReplayCases.v) uses ordinary definition
typing to discharge such matches. The lemma `abstract_case` shows which
information survives replacement of recursive calls by induction
hypotheses. The proof looks for a match with the same case information,
universe instance, result sort, parameter count and cached contexts
in a typed body. It recovers the inductive declaration and elimination
conditions there. It checks the parameters, indices, motive, scrutinee,
branch bodies and result type again in the new context. This also handles
a change of binder depth when the branch gains an induction hypothesis.

For the replay guard, `lean_guard_spec_iff` characterizes the checker's
`direct_recursive_guard_strong` by `stage_requirements`. Given the matching
stage, each accepted block with typed definitions requires annotated
alignment, PCUIC fixpoint shape and typing of only the entries returned
by `ReplayCases.remaining`. The lemma `ReplayCases.complete` reconstructs
all the obligation judgments. When the remaining list is empty,
`staged_replay_fix_cases` derives fixpoint typing from the other premises.
The regressions `nested_constant_typed` and `nested_recursive_typed` use
this result for the constant example and a recursive call beneath the
inner match. Each has one pending entry after the first pass and none
after the second.

**The strong specification fails for hidden annotations.** The
[annotation counterexample](../guard/Replay/Regressions/LeanGuardBoundary.v)
uses a well-formed environment with one two-constructor type `U`. The
erased function matches its input and returns a constant. In one PCUIC
annotation a branch contains the type `(fun _ : U => U) (f x)`, where
`x` is the original input. The type reduces to `U`, so both the definition
type and body check in the ordinary recursive context. Translation drops
the application and lambda codomain annotations. The executable Lean guard
therefore sees exactly the same block as when the annotation is simply `U`.

The structural obligation generator sees the call on `x` and produces
`annotation_mismatch`. No typing derivation can discharge this obligation.
`Replay.typed_boundary` proves all the other premises, including the
guard decision and the fixpoint shape. `Replay.requirements_false` refutes
the remaining universal premise of `lean_guard_spec_iff`. The obstruction
also applies to the ordinary PCUIC structural guard.
`erased_obstruction` proves that any check on the erased syntax satisfying
this specification must reject even the constant implementation.

The example uses only `Type`. Theorems `Structural.structural_certificate_false`
and `Replay.replay_certificate_false` refute the former
`exact_annotation_certificate` for both Prop and SProp. The current
`direct_kernel_environment_certificate` requires one typed representative
per accepted erased block. `Structural.structural_at_input` and
`Replay.replay_at_input` establish that premise for the constant function.

[TemplateDirectReconstruction](../safechecker/theories/template-typechecker/TemplateDirectReconstruction.v)
gives a proof-only refinement of the structural direct checker.
`DirectReconstruction.cast_free_infer_success` keeps a derivation indexed
by the original input alongside the typed witness inside the squash.
It assumes `cast_free_guard_spec`, which requires the guard obligations
only for reconstructed blocks whose original signatures and bodies are
cast-free. The two recursive passes produce `ej_mfix` before guard
validation. The relation leaves some choices open, including atomic
witnesses with the same inferred Template type.

`cast_free_terms_correct` proves both inference and checking under this
premise. `translated_infer_success` discharges the input condition for
PCUIC-to-Template translation using `translated_term_cast_free`.

[LeanGuardReconstruction](../guard/Replay/Regressions/LeanGuardReconstruction.v) proves
that the original cast-free branch excludes the hidden annotation.
It also exhibits two explicit Template casts. One gives the constant
constructor the type `(fun _ : U => U) (f x)` inside the branch lambda.
The other gives the entire case the type `U`. The branch lambda caches the
cast target, while `direct_cast_view` drops both casts. The resulting block
has a reconstruction derivation and the same guard input as the constant
implementation. `structural_cast_obstruction` refutes the unrestricted
`guard_spec` used by `infer_success`. `reconstruction_domain` proves that
the cast-free premise includes the original block and excludes this
explicitly cast input.

[GuardNonrecursiveBranches](../guard/Replay/Regressions/GuardNonrecursiveBranches.v) checks
a block of two functions with different numbers of fixed arguments. One matches
its sole argument. The other matches its second argument and then its
first. Neither makes a recursive call. The Lean guard accepts the
block, and `trace_pair` reconstructs it from cast-free syntax.
The inner match needs no descent mark for its scrutinee. `bounded_both`
derives both fixpoint typings at the standard replay bound.
`binder_removal_scope` also checks that a recursive reference in a cached
codomain prevents treating the term as independent.

The open variant calls a method from the surrounding context.
`Bidirectional.open_reannotates` constructs its reference derivation,
and `Replay.open_replay_iff` verifies guard agreement on that input.
`Replay.typed_open` discharges the obligations for both members under
bounded staged replay. `Replay.open_alignment` uses
`alignment_independent` to prove the alignment premise.

Bidirectional reannotation and Lean acceptance alone do not ensure
alignment. In the closed two-member block `Bidirectional.cast_input`,
one branch binds a constant and returns a constant cast to the type
`(fun _ : Bit => Bit) (f x)`. This type reduces to `Bit`. The direct
cast view removes the reference to `f`, but reannotation retains it
in the result type of the let body. The argument `x` is the original
major argument. `cast_reannotates` constructs the reference derivation,
`cast_types` and `cast_bodies` verify ordinary signature and body typing,
and `accepted_cast` checks readback, Lean acceptance and kernel shape.
`Replay.cast_alignment_fails` computes the rejection of this particular
annotation by staged replay. In `Replay.reduced_alignment`, replacing
only that cached type by `Bit` preserves the erased input and makes
staged replay accept. `Replay.hidden_recursion_detected` confirms that
the original fails `no_hidden_recursion` and the reduced version passes.

The checker distinguishes the expected type of a body from types inferred
inside it. `TemplateGuardReadback.expected_type_independent` proves the
expected type avoids every recursive binder. For any member of a
bidirectionally reconstructed mutual block, `recovered_body_type`
extracts the inference derivation and a proof that its inferred type is
convertible to this independent expected type. For applications and lets,
`inferred_substitution_independent` proves that a codomain free of recursive
references stays so when the argument avoids the recursive binders or
the codomain ignores the argument.

`Bidirectional.cast_free_reannotates` exhibits the remaining case before
checking the outer guard. A function matches its argument with constant
return type `Bit`. Applying it to `f x` yields the inferred type
`(fun _ : Bit => Bit) (f x)`. This is convertible to `Bit`, but the
lambda stores the unreduced type. `inferred_cache` checks the cast-free
source, the readback and the recursive reference in the stored type.

In [ModelLeanGuardTests](../guard/Replay/Regressions/ModelLeanGuardTests.v),
`mixed_typed` derives fixpoint typing for a function whose inner base
case inspects an unrelated parameter and whose other branch recurses on
the predecessor of the predecessor. `mixed_requires_typing` rejects a
missing typing entry for the base case. `mixed_non_decreasing` rejects
the recursive call when it uses the original argument.

[ReplaySelection](../guard/Replay/Model/ReplaySelection.v) tries shorter depths
on closed blocks, keeping one hint function for the whole environment.
It tests the guard and checks for remaining obligations at each depth
in the empty context. Open blocks and unsuccessful searches keep the
usual depth. `resolved_iff` characterizes success on closed blocks by the
existence of a successful depth up to the bound. `selected_fix` turns
such a witness, ordinary typing and shape evidence into a full fixpoint
typing derivation. At depth zero the two obligations in the example
are exactly the original bodies at their declared types. `typed_both`
proves both members typable under the selected guard.
[LeanReplayDirect](../guard/Replay/Instance/LeanReplayDirect.v)
provides the model solutions for this guard in `selected_at`. Whether
every cast-free reconstructed block accepted by the Lean guard can
be covered remains open. The executable checker is unchanged.

### Coverage of the Lean guard

[ReplayWitness](../guard/Replay/Model/ReplayWitness.v) shares its definitions
with the kernel. A witness supplies a single block with the same erasure
and a typing judgment for every member. Both direct and locally nameless
inference select the requested member of that block. The erasure equality
also preserves its inferred Template type.

[GuardNonrecursiveBranches](../guard/Replay/Regressions/GuardNonrecursiveBranches.v)
proves that the Lean guard has no such certificate under three PCUIC
policies, for either Prop or SProp.

* The structural guard requires matching fixed parameters. Inverting the
  typing of member zero forces the structural check on the original
  erasure. It fails on the pair above, ruling out every reannotation.
* The combined guard types both members via closed replay.
  `Replay.fallback_at_input` uses that pair for every reconstruction.
* Replacing the inner match by a call to an ambient method preserves Lean
  acceptance and ordinary signature and body typing. Every typed
  representative retains the same structural skeleton and its free
  variable. The structural test still fails, and closed replay requires
  a closed skeleton. `Replay.no_open_witness` rules out both closed
  replay alone and the combined guard.

These results limit the PCUIC guards that can justify the executable
checker. General production soundness remains open. The public consistency
theorems still use the structural guard.

The [per-block Nested proof](../guard/README.md#certifying-one-nested-block)
connects the registered callback policy to SafeChecker's recursive inference
rule. [OpenPair.from_annotation](../guard/Nested/Regressions/NestedMethodTyping.v)
uses the bidirectional derivation for the open pair with different arities.
The independent rule certifies both members without callback registration.

The [regressions](../guard/Nested/Regressions/ModelNestedGuardTests.v) cover nested lists,
unit thunks and the unique solution for leftmost depth. A callback test
checks that the head authorizes a recursive proof call and that both
the tail and the accumulator fail the scan.

**The environment model.** A model of an environment is a record of fields
over a `genv`, in `ModelGlobal.v`: `genv_fields Sp Σ g` (27 fields: the
interpretation of each declaration and its properties, with `Sp` a premise
on the valuation taken by the fields `gm_sub` and `gm_rec`) and `genv_model Sp Σ g`
(`genv_fields` plus `gm_ok : genv_ok g`). Two instances:

```
Definition env_model {cf : checker_flags} (Σ : global_env) : Type :=
  genv_fields (fun _ _ _ => True) Σ (genv_of Σ.(declarations)).
```

```
Definition realized_env_model {cf : checker_flags} (Σ : global_env) (g : genv) : Type :=
  genv_model (fun Σ φ v => satisfies v (global_ext_constraints (Σ, φ))) Σ g.
```

What the model needs of positivity is the statement `positivity_sound`
of [`Inductive/ModelBlocks.v`](theories/Inductive/ModelBlocks.v), the
counterpart of `guard_sound`: a supported block that the kernel accepts
(positivity is part of `on_inductive`) over an environment that has a
model gives a model of the extended environment. It is stated for any
generic model `genv_model Sp` whose `Sp` contains the constraints and is
stable under dropping declarations, so one statement serves both chains:
the ordinary one (`Sp` trivial, `genv_of`) and the realized one (`Sp` the
satisfaction of the constraints, any `genv`).

```
Definition positivity_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {gcc : GuardCheckerCorrect} : Type :=
  forall (Sp : global_env -> universes_decl -> valuation -> Prop),
    (forall Σ φ v, satisfies v (global_ext_constraints (Σ, φ)) -> Sp Σ φ v) ->
    (forall univs d rest retro φ v,
       Sp (mk_global_env univs (d :: rest) retro) φ v -> Sp (mk_global_env univs rest retro) φ v) ->
  forall (g : genv) univs retro kn mdecl rest,
    wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
    genv_model Sp (mk_global_env univs rest retro) g ->
    on_udecl univs mdecl.(ind_universes) ->
    on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
    supported_decl kn mdecl -> GMB.shape_decl (g:=g) univs retro kn mdecl rest ->
    genv_model Sp (mk_global_env univs ((kn, InductiveDecl mdecl) :: rest) retro) (block_step g kn mdecl).
```

`GMB.shape_decl` is `plain_positivity` or the semantic `GMB.nested_shape`;
`plain_decl` gives it (`GMB.shape_of_plain`).
`env_model_wf_pos` (same file) takes `positivity_sound` as a hypothesis,
with the model-indexed `shape_env` in place of `only_supported`
(`shape_env_of_supported : only_supported -> shape_env`), and
`comparison_positivity_sound` proves it for every criterion with
`PositivityShape` (below); `env_model_wf_gen` is the instance. On the realized side,
`realized_cons_block_pos` of
[`Inductive/ModelGenericBlocks.v`](theories/Inductive/ModelGenericBlocks.v)
extends a `realized_env_model` by a block under the same hypothesis, and
`realized_cons_block` (statement unchanged) is its instance at
`comparison_positivity_sound`. The environment-level induction of the
realized chain is in the legacy encoding, which calls `realized_cons_block`.

**Generic in the positivity criterion.** As for the guard, the layer is
generic in the positivity criterion `pc` of `wf` and `on_inductive` (with
`PositivityStable`, which `wf` needs), and asks of it the class of
[`Inductive/PositivityShape.v`](theories/Inductive/PositivityShape.v):

```
Class PositivityShape {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} : Type := {
  psh_ctor : forall Σ kn md i body j cd,
    on_inductive (lift_typing typing) Σ kn md ->
    nth_error md.(ind_bodies) i = Some body ->
    nth_error body.(ind_ctors) j = Some cd ->
    comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type) }.
```

It is used once in each chain, where the constructors of an accepted
block are read as positive telescopes (`postel_of_ctor`, in
`GMB.block_ok_of` and `GMRel.ro_hpos`). The production criterion
`pcuic_positivity_criterion` has the shape (`pcuic_positivity_shape`, from
`comparison_positivity_constructor`), so the public statements, which are at
that criterion, are unchanged.

`env_model_wf` (same file)
builds an `env_model` of every well-formed environment with empty
retroknowledge that is `only_supported` and satisfies `safe_axioms_decls`.
`realized_consistency`
([`Inductive/ModelRealizedEnv.v`](theories/Inductive/ModelRealizedEnv.v)) derives
consistency from any realized model:

```
Theorem realized_consistency {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (Σ : global_env_ext) g
 (modeled : realized_env_model Σ.1 g) na s t :
 wf_ext Σ -> Sort.is_propositional s = true ->
 Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
```

**What is assumed of positivity.** The statements are at the kernel's
criterion `pcuic_positivity_criterion` (inside `wf_ext`), and add
`only_plain` ([`Inductive/SupportedSpec.v`](theories/Inductive/SupportedSpec.v),
review surface): every inductive block satisfies `plain_decl`. With typing
this gives `only_supported` (`only_supported_of_wf`): every inductive block is a variant, a block of
propositions or a block in `Type` with functional recursive arguments, and
satisfies `plain_decl` (direct recursive positivity, without reduction or
nested containers). The side conditions are listed
in detail below.

**The concrete instance.** `theories/Inductive/Instance/` holds what is not
generic: [`GuardInst.v`](../guard/Structural/Instance/GuardInst.v) makes the
structural guard and its correctness global instances and proves
`structural_guard_shape : GuardShape.GuardShape`;
[`PositivityInst.v`](theories/Inductive/Instance/PositivityInst.v) proves
`pcuic_positivity_shape` for `pcuic_positivity_criterion` and makes its
`PositivityStable` law a global instance;
[`SupportedDec.v`](theories/Inductive/Instance/SupportedDec.v) decides the side
conditions. No other `Inductive/` file depends on `Instance/` or `Legacy/`
(checked by `design/r220/mutualdep.py.txt`, the check of `design/r221`,
which must stay at 0; with `PositivityShape.v` it covers 24 files, and no
`Inductive/` file outside `Instance/` names `pcuic_positivity_criterion`). The
root files `Consistency.v` and `CheckerConsistency.v` load `GuardInst` and
`PositivityInst` (the latter through
`Consistency`) and specialize the direct proofs built on
`env_model_wf_nestedc`. Both this construction and `env_model_wf` use the
same block interpretation in `env_model_wf_pos`.

### Direct interpretation

The direct route uses the same least fixed point for ordinary and nested
mutual blocks. It does not import the nested-to-mutual compiler.
[`ModelNestedShapeC.v`](theories/Inductive/Instance/ModelNestedShapeC.v)
checks each block as follows; the per-block test is
`plain_positivityb kn md || nested_okcb φ rest kn md` (`direct_blockb`).
It does not test `supported_declb`: `supported_decl` follows from typing
(`SupportedTyped.on_decls_supported`, `wf_supported`), and the soundness
theorems of the gate all have the typing of the declarations as a premise.

- Plain positivity suffices for ordinary blocks, including mutually
  recursive families with different sorts and indexed singletons.
- A block that needs nesting must pass `nested_okcb`. Neither case requires
  `sprop_elim_proofsb`. Typing supplies the elimination condition.

For well-formed environments, `cont_okbA_wf` derives registry freshness
from [`typed_names_ok`](theories/Inductive/TypedNames.v) and the domain check
in `valtC`. The [shape theorems](theories/Inductive/Instance/ContFreshTyped.v)
therefore require only `nested_env_okcb` for direct consistency.

`env_chk` computes freshness, the verdict and the registry in one pass.
`direct_okb` reads the second component. `direct_okb_spec` identifies it
with the recursive check `nested_env_okcb` and `direct_okb_suffix` proves
that the declarations preceding a constant also pass. The latter is what
lets the global proofs interpret the constant in its original environment.

- [`Inductive/Instance/NestedDirectConsistency.v`](theories/Inductive/Instance/NestedDirectConsistency.v),
  `Module NestedDirectConsistencyCore Z C`: `direct_model_ax` (any guard and
  positivity criterion with the shape laws, axioms valid in the model),
  `direct_model`, `direct_consistency_gen` and `direct_empty_inductive`.
  Both the axiom-free and safe-axiom proofs are generic in the guard and
  positivity criterion subject to `GuardShape`, `PositivityShape` and the
  PCUIC correctness laws. At the structural guard and comparison positivity,
  the last three have the hypotheses of `checked_model`, `checked_consistency_gen` and
  `checked_empty_inductive`, with `mvp_env_okb Σ.1.(declarations)` replaced by
  `direct_okb Σ.1 = true`. `Module NestedDirectConsistency (Z : IZFU)`:
  `direct_sprop_consistency`, `direct_prop_consistency`, `direct_empty_inductive`.
- [`ConsistencyDirect.v`](theories/ConsistencyDirect.v) (root): the statements of
  `Consistency.v` with `direct_okb Σ.1 = true` in place of `only_plain Σ.1`, in the modules
  `ConsistencyDirectAxioms`, `ConsistencyDirect` (without axioms), `ConsistencyDirectEM` and
  `ConsistencyDirectAC`. Their assumptions are those of the matching root theorems
  (`design/r291/PA-root-direct.*`).
- [`CheckerConsistency.v`](theories/CheckerConsistency.v) exposes
  `direct_wf_env_no_forall_P_P` and `direct_wf_env_no_empty_constant`
  for global environments in the axiom-free, safe-axiom, classical and
  choice variants. The original `CheckerConsistencySpec.v` signatures
  remain valid.
- [TypingEnvModel.v](tests-long/TypingEnvModel.v) derives
  `typing_env_consistency` and `typing_env_empty_inductive` from `tyenv_chk`
  **assuming** well-formedness and axiom freedom. The current quotation
  fails the structural guard, as [TypingTransparentGuard.v](tests-long/TypingTransparentGuard.v)
  proves in `original_not_wf`.

**Nested recursion on the direct route (run 292).** Definitions may be typed
under a second guard above the inductive blocks checked by the direct route.
- [`Inductive/Instance/NestedGuardDirect.v`](theories/Inductive/Instance/NestedGuardDirect.v):
  `env_model_wf_nestedc_guard other ... top bottom`: `bottom` as in
  `env_model_wf_nestedc`, `top` definitions only, typed under `other`, which
  rejects cofixpoints and solves its fixpoints (`guard_solutions_at other`,
  through `sound_in_guard`). Inductive blocks must all be in `bottom`.
- [`PCUICNestedListGuard.v`](../guard/Nested/Checker/PCUICNestedListGuard.v):
  `list_nested_guard`, the structural guard extended by the decidable class
  `nested_listb` (a fixpoint whose branches call it only through an inner
  fixpoint on a `list`-shaped field, e.g. rose-tree `size`);
  `list_nested_guardb_spec`.
- [`Inductive/Instance/NestedListGuardDirect.v`](../guard/Nested/Instance/NestedListGuardDirect.v):
  `list_nested_solutions` and `env_model_list_nested`, `direct_model_guard`,
  `direct_consistency_guard_gen`, `direct_empty_inductive_guard`; `Module
  NestedListGuardDirect (Z)`: `direct_sprop_consistency_guard`,
  `direct_prop_consistency_guard`, `direct_empty_inductive_guard`. Since run
  308 none of them has a semantic premise: `nested_list_semantics` (the unique
  fixpoint solution on the nested class) is proved,
  `nested_list_semantics_holds`.
- `../guard/Nested/Tests/RoseSizeGuardTests.v`: rose-tree `size` end to end.
- Run 294: `list_nested_guard` now generates guard obligations on the nested
  class (a nil and a cons obligation per inner fixpoint, `nested_obligations`;
  the rose `size` obligations are stated in `size_obligations`);
  [`Inductive/Instance/NestedListSem.v`](../guard/Nested/Instance/NestedListSem.v):
  the abstraction lemmas `calls_only_interp`, `repl_interp`; Section `ListRec`
  of `Guard/ModelNestedListFix.v`: unique solution of list recursion along the
  spine (`list_rec_eq`).
- Run 308: `nested_listb` also checks `outer_sideb` (outer match at the empty
  universe instance, no parameters, one branch per constructor, a single leaf
  domain `tInd lst pu' [T]` with `closedu_instance 0 pu'`);
  `nested_list_semantics_holds` closes the nested class. The accepted class and
  what it does not cover: `design/R308-nested-guard-done.md`.
See `design/R292-guard-connection.md`, `design/R294-nested-guard-proof.md`.

**What the nested field counts mean (run 285).** Counts such as "typing
228/229" or "convSpec0 661/661" in the run notes count only the fields that
pass `tfield_okb`. They do not mean the block is accepted. The block check
`vblock_okbT` also checks `qbody_ok`, the parameter telescope, `npars`, the
sort and the instance. Since run 285 those other parts are true for `typing`
and convSpec0: value parameters are handled by `psmallb`, and let-in
constructor fields by the proved ζ-expansion `zt`. At run 285 the check required
`(true, true, _)` and the `typing` environment returned `(true, false, 28)`
(see `design/R285-block-params-lets.md`).
Run 286 makes the checker accept the β-redexes at typed parameters, so
every field of the virtual-member block `vmd kn 2 convSpec0` passes. It
also proves the block identity between convSpec0 and its virtual member,
and proves that the tagged join is a container. Registering convSpec0 is
still open; see `design/R286-redex-guard.md`.
Run 287 proves that the least tuple lies below `block_lfp`
(`QNT_lfp_iff`), the fibre transport between the tagged nest of the
virtual member and the block (`vnest_eq`, theories/Inductive/ModelVirtualNest.v),
and a container builder from the tagged nest (`vnest_ccomp_of`).
Registration is still open; see `design/R287-transport.md`.
Run 288 proves that the block fibre equals the least tuple (`vblock_fib`)
and transports the parameter guard across `setq` (`vGp_setq`,
theories/Inductive/ModelVirtualReg.v); see `design/R288-heq.md`.
Run 289 registers convSpec0 through its virtual member. `vreg_ccompG` and
`vreg_cont` (theories/Inductive/ModelVirtualReg.v) build its container entry,
and `env_chk` tries this registration only when the existing one fails
(`valtC`, `reg_allA`/`cs_envA` in theories/Inductive/ModelContRedex.v).
`env_chk φ tyenv` now returns `(true, true, 29)` (107 s since run 290, was
1161 s), and `typing_env_model` (tests-long/TypingEnvModel.v, `make
long-test-envmodel`, about 2 min) derives `env_model` under well-formedness
and axiom-validity assumptions. See `design/R289-registration.md` and
`design/R290-envchk-perf.md` for the registration and check time.

## Legacy encoding

The legacy interpretation encodes each nested block as a mutual block. The compiler `mvp_compile`
([`Legacy/NestedMvpCompile.v`](theories/Legacy/NestedMvpCompile.v)) turns a
nested source block into a mutual target block: every source body becomes
an original body, and every distinct nested occurrence `tInd (C,i) u args`
gets one copy of every body of the container `C`, the occurrence becoming
a reference to the copy of body `i`. It does no reduction and no typing. The target is modelled by the
Inductive layer, and the original containers are read back at the completed
target. [`Legacy/ModelNestedEnv.v`](theories/Legacy/ModelNestedEnv.v)
defines the decidable check `mvp_env_okb` (every inductive block is plain,
or nested and accepted by the compiler's checks) and the model
`genv_checked`, and proves

```
Theorem nested_env_model {cf : checker_flags} univs retro decls :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  axiom_free (mk_global_env univs decls retro) ->
  mvp_env_okb decls ->
  realized_env_model (mk_global_env univs decls retro) (genv_checked decls).
```

**Public theorems.** They are in
[`Legacy/NestedEnvConsistency.v`](theories/Legacy/NestedEnvConsistency.v).
`Module NestedEnvConsistencyCore (Import Z : IZFU) (Import C : ChoiceOp Z)`
contains one lemma, `only_supported_mvp_env` (`only_supported Σ ->
mvp_env_okb Σ.(declarations)`, so the nested theorems subsume the plain
ones), and 15 theorems:

- at the gate `mvp_env_okb`: `checked_model`, `checked_consistency_gen`,
  `checked_empty_inductive`, and at the criterion `uniform_positivity` of
  `NestedConsistency.v`: `checked_uniform_consistency_gen`,
  `checked_uniform_empty_inductive`;
- with a universe oracle (`mvp_orc`, `mvp_up_sound`, gate `mvp_env_okb_x`):
  `checked_model_x`, `checked_consistency_gen_x`, `checked_empty_inductive_x`;
- with a certified table of universe pairs (gate `mvp_env_okb_u`):
  `checked_consistency_gen_u`, `checked_empty_inductive_u`;
- with normalisation certificates `ncs` (gate `mvp_env_okb_n`):
  `checked_model_n`, `checked_consistency_gen_n`, `checked_empty_inductive_n`;
- with both (gate `mvp_env_okb_nu`): `checked_consistency_gen_nu`,
  `checked_empty_inductive_nu`.

For example:

```
Theorem checked_consistency_gen {cf : checker_flags} (Σ : global_env_ext) na s t :
  Σ.1.(retroknowledge) = Retroknowledge.empty ->
  @wf_ext (@pcuic_positivity_criterion cf structural_guard_checker) cf structural_guard_checker Σ ->
  axiom_free Σ.1 -> mvp_env_okb Σ.1.(declarations) ->
  Sort.is_propositional s = true ->
  @typing cf structural_guard_checker Σ [] t (tProd na (Sort.super s) s (tSort s) (tRel 0)) -> False.
```

`Module NestedEnvConsistency (Z : IZFU)` instantiates them at `NoChoice Z`
as `checked_sprop_consistency`, `checked_prop_consistency`,
`checked_empty_inductive` and their `_x`, `_u`, `_n`, `_nu` variants, plus
`checked_model_n`, and contains `Module Plain : ConsistencySig`, a second
proof of the root `ConsistencySig` through the nested model.
`design/r185/PA10.v.txt` prints the assumptions of the lemma and the 15
theorems; the expected output is `design/r185/PA10.out.txt`.

[`GateImplication.v`](theories/Legacy/GateImplication.v) proves
`mvp_env_okb_direct_iff` (premise `ind_decls_all supported_decl`, given by
typing: `mvp_env_okb_direct_iff_wf`). For environments accepted by `mvp_env_okb`,
the direct check succeeds exactly when `nested_reg_ok` holds at the
blocks accepted only through nesting. The encoding still covers some
unregistered containers, including `pb1tree_Σ` in
[`GateGapWitnesses.v`](tests/Legacy/GateGapWitnesses.v).

**Layout and imports.** The encoding and its comparison theorem live in
[`theories/Legacy/`](theories/Legacy/). Fully qualified imports now use
`MetaRocq.SetModel.Legacy` in place of `MetaRocq.SetModel.Nested`.
The comparison module is now `MetaRocq.SetModel.Legacy.GateImplication`.
The shared [fixed-point lemmas](theories/Core/NestedFixedPoint.v) live in
`MetaRocq.SetModel.Core.NestedFixedPoint`. The top-level legacy theories
do not import [`Legacy/Pipeline/`](theories/Legacy/Pipeline/), which contains
the experimental compiler passes used by the long tests. The encoding
regressions live in [`tests/Legacy/`](tests/Legacy/).

**Acceptance of real environments (paused).** The long test
`long-test-typing` runs the gate on the environment ending in
`PCUICTyping.typing`. That environment is not accepted yet: the last
recorded native result (run 205) is
`gate {7,12,15,25} | cert {} nkeys=41`, i.e. four blocks still fail the
gate. Runs 206-210 studied routes to close them (semantic container route,
normalisation pre-pass, environment conversion) without changing the gate,
and runs 211-224 reorganised the development. No work on acceptance is in
progress; see [`NESTED_MODEL_HANDOFF.md`](NESTED_MODEL_HANDOFF.md) (the
"RESUME HERE" blocks of runs 205-210) for the state and the open decisions.

## Building and testing

From `setmodel/` (the environment needs the `template` plugin on
`OCAMLPATH`):

- `make` builds `theories/` (the files of `_RocqProject.in`).
- `make tests` builds `tests/` (the files of `_RocqTests.in`).
- `make long-test-cs` and `make long-test-typing` run the long tests of
  `tests-long/` (not part of the default build; the two together took about 34 minutes in earlier runs).
  Their rule does not track `theories/`: remove `tests-long/*.vo` to rerun
  them. `make long-test-envmodel` checks the inductive shapes and the
  conditional model proof for the original quotation (about 2 minutes).
- `make long-test-transparent` quotes the same declaration with opaque proofs
  included. [TypingTransparent.v](tests-long/TypingTransparent.v) compares
  full kernel names with the original quotation. It recovers 26 bodies and
  checks that the only remaining bodyless, non-quotient constants in the
  expanded dependency set are `PrimString.string`, `PrimFloat.float` and
  `PrimInt63.int`.
  [TypingTransparentDirect.v](tests-long/TypingTransparentDirect.v)
  proves `transparent_direct` for the whole environment by computation.
  Elaborating constant bodies matters here. With only declaration types
  elaborated, `typing` and `convSpec0` fail the direct check.
  [TypingTransparentModel.v](tests-long/TypingTransparentModel.v)
  proves that the three remaining declarations have sorts as types and
  that the axiom condition survives annotation and elaboration.
  It derives a model and consistency for well-formed environments that
  pass the direct check and have only abstract types as axioms, with
  empty retroknowledge. This gives no semantics for primitive operations.
  **The current elaboration fails well-formedness.**
  [TypingTransparentGuard.v](tests-long/TypingTransparentGuard.v) proves
  `transparent_not_wf` and `original_not_wf` for the expanded and original
  environments under the structural guard. The outer match of
  `Pos.compare_cont r x y` scrutinizes `x`,
  while the declared decreasing argument is `y`. The guard requires
  that first match to scrutinize `y`. The successful inductive check
  therefore gives no consistency result for this quotation.
  In a separate scan of the expanded, elaborated environment, 83
  constants had a top-level `tFix` body. Of these, 76 passed
  `FixShape.def_shape_lk` for every member and 63 passed the structural
  guard. This count excludes fixpoints nested inside other terms.
- `make check-cs-extracted` runs the extracted test of `tests-extracted/`.
- `python3 tools/check-build-coverage.py` (from the repository root) lists
  the `.v` files registered in no build file.

### Layer checks

From `setmodel/`, each prints a count that must be 0:

```sh
python3 design/r218/coredep.py.txt .     # Core files requiring Inductive/Legacy
python3 design/r220/mutualdep.py.txt .   # Inductive files requiring Instance/Legacy
python3 design/r224/pipelinedep.py.txt . # Direct dependencies on Legacy and legacy dependencies on Pipeline
```

### The side conditions

These are syntactic and decidable: [`theories/Inductive/Instance/SupportedDec.v`](theories/Inductive/Instance/SupportedDec.v)
gives `only_supportedb`, `axiom_freeb`, `safe_axiomsb`, `classical_safe_axiomsb`
and `choice_safe_axiomsb` with reflection lemmas.

- `only_supported` ([`theories/Inductive/SupportedSpec.v`](theories/Inductive/SupportedSpec.v)):
  every inductive block is a `variant_decl` (no constructor mentions the
  block), a `prop_block` (all types propositions, possibly
  recursive, `Finite` allowed, large elimination of singletons allowed) or a
  `rel_block` (all types in `Type`, in any universes, recursive arguments of
  the form `forall Δ, I pars idx` with block-free, possibly non-uniform
  parameters, no later argument depending on a recursive one), and satisfies
  `plain_decl`: direct recursive positivity without reduction or nested containers
  (`plain_positivity`). The direct check additionally handles supported
  nested containers. A strict proposition with non-propositional
  elimination may have data fields, as the kernel asks them to be supplied by
  the result indices (`constructor_indices_cover`, the shape of Lean's `Acc`):
  a match on it reads these fields from the index values of the match
  (`prop_fields` in `Core/ModelInductive.v`). The nested theorems
  (`env_model_wf_nested`, `env_model_wf_nestedc`) and the direct gate no
  longer ask `sprop_elim_proofs` of any block.
  Example: [`tests/Inductive/LeanAccTests.v`](tests/Inductive/LeanAccTests.v).
  `supported_decl` follows from typing
  ([`theories/Inductive/SupportedTyped.v`](theories/Inductive/SupportedTyped.v)):
  the kernel fields `onSortsUniform` and `onRecArgsIndependent` make every
  block of a well-formed environment a `prop_block` or a `rel_block`
  (`wf_supported`). The kernel rule and `rel_block` use the same occurrence
  test, `noccur_plain_idx` (`rec_args_idx_ok`): the computational skeleton,
  plus the two annotation positions that `interp` reads, the `pindices` of
  a `tCase` and the expansion of a `tStr`. That `interp` reads nothing else
  is proved by `interp_noccur_idx` (`Inductive/ModelRel.v`).
  `only_supported_of_wf` gives `only_supported` from `wf` and `only_plain`
  (`plain_decl` of every block); the sealed statements of
  `ConsistencySpec.v` and `CheckerConsistencySpec.v` have `only_plain` as
  their premise on inductive types. The direct gate
  (`nested_env_okcb`, `env_chk`, `nested_env_okb`) does not test
  `supported_declb`.
- `axiom_free`: no constant without a body, but the quotient constants
  (`cst_quot = Some _`). It implies `safe_axioms`.
- Quotients: the four quotient constants (`Quot`, `Quot.mk`, `Quot.lift`,
  `Quot.ind`) are not axioms; the model interprets them genuinely, without
  choice. For `r : α -> α -> Prop`, two elements of `α` are equivalent when
  no subset of `α` saturated for `r` separates them, the least equivalence
  containing `r` (`qeqv` in `ModelSets.v`). `Quot α r` denotes the set of the
  classes (`quotSet`, in the universe of `α` by replacement),
  `Quot.mk α r a` the class of `a`, `Quot.lift α r β f h q` the union of the
  image of `q` under `f`, and `Quot.ind` a proof. Each value is an
  abstraction over the binders of the constant's schema (`quot_val` in
  `ModelSound.v`), so it inhabits the schema (`quot_mem` in
  `ModelBlocks.v`): the equality `h` proves, read through `eq_elim` (the
  schema's `Eq` has `eq_shape`, `quot_eq_shaped` in `ModelAxioms.v`), makes
  `f` constant on the classes, so the union is `f a` on the class of `a`.
  The two quotient reductions hold (`conv_quot_lift`, `conv_quot_ind` in
  `model_sound`). The lift reduction relies on its premise that the stored
  codomain of the node `a` of `Quot.mk r a` is not propositional: the model
  reads annotations directly and would otherwise lose `a`.
- `safe_axioms`: every constant without a body has, read in the declarations
  before it, a type of one of the shapes of `safe_axiom_type`: proof
  irrelevance, UIP, `UIP_refl`, Streicher's K, propositional extensionality,
  functional extensionality, Lean's `Quot.sound` (`quot_sound_type`:
  `forall α r a b, r a b -> Quot.mk α r a = Quot.mk α r b`, its `Quot.mk`
  the quotient constant of kind `QuotMk` and its `Eq` of `eq_shape`; valid
  since `Quot.mk` denotes the class of its argument, `quot_sound_valid` in
  `ModelAxioms.v`), and an equality between two proofs of a proposition
  under propositional hypotheses (`sprop_eq_type`: `Eq` at a type in
  `SProp`, the shape of `Quot.sound` specialised to `α : SProp`;
  `sprop_eq_valid`) (and excluded middle for
  `classical_safe_axioms` and `choice_safe_axioms`; and, for
  `choice_safe_axioms`, the forms of the axiom of choice of
  `choice_axiom_type`: `choice_type`,
  `forall (A : Sort u), Nonempty A -> A`, which is Lean's `Classical.choice`
  at a universe in `Type` or at `SProp` and Rocq's
  `forall A : Type, inhabited A -> A`; `indefinite_description_type`,
  Rocq's `constructive_indefinite_description`
  (`forall A (P : A -> Prop), (exists x, P x) -> {x : A | P x}`); and
  `epsilon_type`, Rocq's `epsilon_statement`
  (`forall A (P : A -> Prop), inhabited A -> {x : A | (exists x, P x) -> P x}`)).
  The inductive types and constants these types mention (`eq`, `and`, `iff`,
  Lean's `Iff`, `or`, `False`, `not`, Lean's `Nonempty`, Rocq's `inhabited`,
  `ex`, `sig`) are recognised by the shape of their declarations, never by
  name.
- An axiom denotes the element a choice operator picks in its type: `∅`,
  the proof of every true proposition, for the propositions, and a choice
  function for the forms of choice, which needs global choice in the set
  theory.
  The model is built over a model `Z` of `IZFU` and a `ChoiceOp Z`
  (`SetTheory.v`, not review surface), provided by `NoChoice Z` (choosing
  `∅`) for `IZFU` and `IZFU_EM`, and by `ChoiceOf Z` for `IZFU_AC`.

Fixpoints over the supported inductive types are covered, including fixpoints
into `Type` over a recursive proposition with singleton elimination (the
recursion of `Acc_rect`; the guard reads non-uniform parameters as indices).

## Trust surface

- The set theory: the module type `IZFU` of
  [`theories/Core/SetTheory.v`](theories/Core/SetTheory.v) (IZF with an ω-sequence of
  Grothendieck universes; their closure under W-types is a theorem,
  `univ_W` of [`theories/Core/UnivW.v`](theories/Core/UnivW.v), not an axiom), resp. `IZFU_EM` (adds
  excluded middle on membership), resp. `IZFU_AC` (`IZFU_EM` with a global
  choice operator `ZFchoice` and `ZFchoice_spec`: every inhabited set
  contains its chosen element; it holds in `V_θ` for ZFC, whose choice
  function on `V_θ \ {∅}` interprets it). These are module types, not
  global axioms; the theorems are functors over them.
- The axioms of Rocq's primitive types (`PrimInt63`, `PrimFloat`,
  `PrimString` and their specifications), which the PCUIC syntax mentions.
- The definition of the guard, `structural_guard_checker` in
  `guard/Structural/Checker/PCUICStructuralGuard.v` (review surface), and the
  definitions the statements use: `wf_ext`/`wf`, `typing`, and the side
  conditions `only_supported` and `plain_decl` of `SupportedSpec.v` and
  `axiom_free` and `safe_axioms` of `ConsistencySpec.v`.

There is no `Admitted`, and no global `Axiom` or `Parameter` in this
subproject outside the module types.

### Reproducing the assumptions

[`theories/Assumptions.v`](theories/Assumptions.v), part of the build,
instantiates the axiom-free and safe-axioms theorems at an arbitrary model
`Z : IZFU`, and the classical and choice variants at `ZE : IZFU_EM` and
`ZA : IZFU_AC`. Compilation does not print their assumptions.

For an interactive audit, start Rocq with the project's load paths:

```sh
cd setmodel
rocq repl $(grep -- '^-R' _RocqProject | tr '\n' ' ')
```

Then inspect the desired theorem, for example:

```coq
From MetaRocq.SetModel Require Import Assumptions.
Print Assumptions C.sprop_consistency.
Print Assumptions K.wf_env_no_forall_P_P.
Print Assumptions K.direct_wf_env_no_forall_P_P.
Print Assumptions K.direct_wf_env_no_empty_constant.
```

The corresponding modules are `CX`/`KX` for safe axioms, `CE`/`KE` for
excluded middle and `CA`/`KA` for choice. The expected assumptions are
only the model parameters and axioms (`Z.*`, `ZE.*`, `ZA.*`) and Rocq's
primitive-type axioms.


The Core corollary and the legacy theorems are audited the same way:

```coq
From MetaRocq.SetModel Require Import SetTheory ModelNoInductives.
Declare Module Z : IZFU.
Module N := ModelNoInductives Z.
Print Assumptions N.consistency_no_inductives.
```

```coq
From MetaRocq.SetModel Require Import SetTheory NestedEnvConsistency.
Declare Module Z : IZFU.
Module ZC := NoChoice Z.
Module N := NestedEnvConsistencyCore Z ZC.
Print Assumptions N.checked_consistency_gen.
```

The expected outputs of the full lists are archived:
`design/r219/PA-no-inductives.out.txt` and `design/r185/PA10.out.txt`.

To inspect the guard results in the same session:

```coq
From MetaRocq.SafeChecker.GuardChecker Require Import
  PCUICStructuralGuardCorrect PCUICFixShapeSkeletonCheck.
Print Assumptions structural_guard_checker_correct.
Print Assumptions fix_obligations_skeleton.
Print Assumptions fix_guard_premises.
```

These guard results depend only on primitive-type axioms.


## Vendored ZF library

`SetLogic.v`, `ZFLibrary.v`, `ZFNat.v`, `ZFAcc.v` and the axioms restated in
`SetTheory.v` are taken from the formalisation accompanying Felicissimo, Leray,
Pujet, Tabareau, Tanter and Winterhalter, "Definitional Proof Irrelevance Made
Accessible" (LICS 2026), distributed under CC-BY-4.0. See [`NOTICE`](NOTICE)
for the source and the changes.

## Known limits

- Rejected by the kernel rule `onSortsUniform`: mutual blocks mixing
  propositions (`Prop` or `SProp`) and types in `Type`.
- Rejected by the kernel rule `onRecArgsIndependent`: a constructor argument
  whose type or let body mentions an earlier recursive argument, and a
  constructor let whose body mentions the block. The test is syntactic, not up
  to reduction.
- The recursor-shaped guard asks the head match of a fixpoint body to have,
  as its `pindices`, the indices of the type of the recursive argument
  (`fs_idxs` in `PCUICFixShape.v`), as it already asks for the parameters.
- Not covered: nested containers, positivity up to reduction;
  cofixpoints (the structural guard rejects them); primitive values (excluded by the
  empty-retroknowledge hypothesis); axioms outside `safe_axiom_type`, in
  particular Rocq's `eq_rect_eq` and `JMeq_eq`.
- Of the choice axioms of Rocq's standard library,
  `constructive_indefinite_description` (`IndefiniteDescription`,
  `ClassicalEpsilon`) and `epsilon_statement` (`Epsilon`) are covered;
  `constructive_definite_description` (`Description`, its premise
  `exists! x, P x` goes through the constant `unique`) and the propositional
  principles `relational_choice` (`RelationalChoice`) and
  `dependent_unique_choice` (`ClassicalUniqueChoice`) are not. All are true
  in a model of `IZFU_AC` (the last two and the definite description in
  every model of `IZFU`); only their shapes are missing.
- The choice examples of `AxiomExamples.v` follow the exporters' annotation
  rules; no exported environment with `Classical.choice` or the Rocq
  statements has been checked against the shapes.
- The theorems are about PCUIC typing at `structural_guard_checker`. The
  executable Lean guard also checks constructor paths and list callbacks.
  Applying the model to every accepted Lean export still requires a general
  typing certificate covering those cases and the recursor rule view.
  Rocq self-checking uses a shape-only guard.
- `funext_type` requires the types of `f` and `g` to carry equal annotations.
- `quot_sound_type` requires the two `Quot.mk` to be the same constant at the
  same universe instance; the annotations and the type argument of `Eq` are
  not matched.

- These limits are those of the root theorems (`only_plain`). The
  direct theorems cover `direct_okb` and the encoding covers `mvp_env_okb`.
  Coverage of real environments with nested blocks remains incomplete
  (see Layer 3).

The previous, historical version of this file (the development log of the
nested model) is in the git history, at commit `725b343d1`.

## Certified nested guards

[AutomaticNested](../guard/Nested/Model/AutomaticNested.v) combines
independent bodies, existing Nested method rules, structural descent
and closed annotated replay. Its `solutions` proof gives a unique joint
solution at each satisfying valuation. The `model`, `consistency` and
`empty_inductive` theorems apply to PCUIC-checked definitions over an
axiom-free structurally checked base satisfying the direct-model conditions.
These results do not require a separate semantic registration for
each callback.

[MutualCalls](../guard/Nested/Regressions/AutomaticNestedTests.v)
proves acceptance for a unary and binary pair with calls in both
directions. Capturing an ambient method in this pair rules out a
representative under that closed policy.

[AmbientMethods](../guard/Nested/Model/AmbientMethods.v) certifies the
open pair under a policy for instances of a fixed source block. Its
`entries_at` lemma interprets the instantiated obligations as the
original obligations in the environment assigning each method its own
substituted value. The `steps_inst` and `steps_su` lemmas transport
the whole typing obligation, including local declarations that refer
to ambient variables. `checked_replay_at` supplies the descent argument
for the original block. Substitution changes the outer valuation while leaving
the recursive table intact, so `fix_inst` and `fix_inst_back` transfer
solutions in both directions. The `solution` theorem uses these maps
to establish existence and uniqueness. `semantic_sound` packages the
guard contract, and `consistency` applies under the same direct-model
assumptions as above.

The [open-pair tests](../guard/Nested/Regressions/AmbientMethodsTests.v)
exercise automatic method detection and typed substitution.

[MultipleBlocks](../guard/Nested/Model/MultipleBlocks.v) extends this
argument to a finite collection of polymorphic sources with open
product signatures and independently substituted methods. The proof
of `replay_plug` tracks the inductive head of the major while permitting
changes to the fixed arguments, indices and result type. The `solution`
theorem uses typing under the combined guard throughout. Once the
source is selected, its obligations agree
with the combined guard's obligations for that block. This lets the
single-source proof establish existence and uniqueness even when a
method contains other fixpoints checked by the combined guard.
`semantic_sound`, `model`, `consistency` and `empty_inductive` apply
to the whole collection under their usual hypotheses.

The registry compares both types and bodies when blocks share a
recursive call path. `fields_match` accounts for the lifted substitution
under recursive binders. `overlap_back` shows that a term compatible with
a specialized field was already compatible before substitution. This
justifies excluding other candidates using the original fields.
`select_prepared` proves that every matching instance selects its own
entry. `common_instance` shows why two distinct entries cannot share an
instance under this policy. The comparison is conservative and may
reject disjoint families. `select_permutation` proves order independence.

The [combined tests](../guard/Nested/Regressions/MultipleBlocksTests.v)
give four mutual blocks the same signatures and different paths to
recursive calls. One block calls a different ambient method in each
member. The guard preserves the joint witness when one method is
instantiated and the other stays open. Ambiguous source keys are rejected.
A fifth registered block uses an ambient type in its signature.
Outside registered paths the same guard uses Structural or closed
Replay. Both Structural and registered Replay certify a definition with
a polymorphic type parameter.

The `valuation_change` example shows that a substituted valuation
can violate the original local constraints. The registered policy uses
`induction_subst` to invoke induction at the satisfying target valuation
with the composed inductive instance. `rec_step_instance` and
`direct_induction_at` transport the step and membership proofs by
agreement on the instance's universe values. The proof of
`checked_replay_at` thus needs no assumption that the new valuation
satisfies unchanged constraints. `fix_su` and `fix_su_back` transport
the solution in both directions. The syntactic `witness_universes`
theorem requires the kernel's consistent instance premise.

Registration requires exact reconstruction of the annotated block
from universe arguments recovered in its signatures and bodies.
`slots_instance` proves that term substitution preserves the positions
used for recovery. When a variable occurs only inside a compound
universe expression, `abstract_block` can parameterize that expression
as a whole. Equal expressions use the same parameter. The resulting
family may include additional instances, so Replay checks the generalized
source. `prepared_matches` proves membership of the original source.

The per-block checker `certified_run` uses previously typed candidates.
The alternative `validated_run` uses
[CandidateTyping](../guard/Nested/Model/CandidateTyping.v) to check
their typings in the current PCUIC environment and local context.
It checks the complete erasure and discharges the guard obligations
for the same candidate. `validated_blocks` supplies the shared witness
for every success. `validated_inference` proves direct inference
correctness for that check. `validated_original_inference` justifies
the original Lean decision given a successful `validates` result for
that input. The inference proofs inherit proof irrelevance from
`ReplayWitness.direct_recursive_correct_at`. The shared witness and
coverage theorems do not require it.

For the unchanged executable, `kernel_blocks_iff` characterizes
`direct_kernel_blocks` by coverage of all nonempty accepted blocks with
typed signatures and bodies. Each needs one representative with the
same erasure, the required shape, guard acceptance and proofs of any
remaining obligations. `environment` packages that condition with the
kernel assumptions. [RegistryBoundary](../guard/Nested/Regressions/RegistryBoundary.v)
proves that this condition fails under those assumptions for every
fixed finite `MultipleBlocks` registry, regardless of search depth.
An open block can have more members than any entry and be rejected
by both fallback routes. The production set-model results for blocks
accepted by the PCUIC guard remain valid.

The pair `NestedStructural.checker` and `NestedStructural.template` in
[PCUICNestedStructural.v](../guard/Nested/Checker/PCUICNestedStructural.v)
tries the structural rule first. The additional rule checks one closed
outer definition with a local helper on a list-shaped field. The outer
inductive must have no parameters and the block must have no free universe
variables. Only the tree and container declarations are looked up.
The guard decides on annotation skeletons. If the annotated block cannot
supply the corresponding steps, the checker emits the untypable
`annotation_mismatch` obligation.

[PCUICNestedStructuralCorrect.v](../guard/Nested/Checker/PCUICNestedStructuralCorrect.v)
proves `nested_structural_correct`, `nested_structural_body_stable` and
`nested_structural_correspondence`. In
[NestedListGuardDirect.v](../guard/Nested/Instance/NestedListGuardDirect.v),
`nested_structural_solutions` uses typing of the nil, cons and outer steps
to obtain a unique solution. `nested_structural_model`,
`nested_structural_consistency` and `nested_structural_empty` apply this
result to definitions above an axiom-free base checked by the structural
guard and `direct_okb`. This still requires well-formedness of the full
environment under the extended guard. The proof does not derive typing
of the steps from a successful Template decision alone.

The pair `OpenStructural.checker` and `OpenStructural.template` preserves
those decisions and obligations and adds
[successive predecessor matches](../guard/Nested/Checker/PCUICNestedMatches.v).
The new rule handles a single function from an informative, monomorphic
type to itself. It checks a nullary zero constructor and a successor with
one recursive field. Each match returns zero on the zero branch. After at
least two matches, the successor branch may call the function on the latest
predecessor, optionally applying a method from the ambient context to that
result. The method is lowered out of the local binders and lifted back to
check that it captures none of them. Substitution can therefore replace a
method variable by a lambda. The generated obligations check zero and, when
present, the method at the endofunction type in the ambient context.

[OpenStructural’s proofs](../guard/Nested/Checker/PCUICNestedMatchesCorrect.v)
establish the guard laws, body stability and typed Template correspondence.
[NestedMatchesDirect.v](../guard/Nested/Instance/NestedMatchesDirect.v)
uses the predecessor's induction hypothesis at each match and the method's
typing obligation at the final call. The direct model and consistency
results retain the same environment requirements as the list extension.

The pair `MethodStructural.checker` and `MethodStructural.template` adds an
[ambient method for a list traversal](../guard/Nested/Checker/PCUICListMethod.v).
It handles a single outer function matching a tree with one constructor
and one list field. In the branch `node xs => m (sizes xs)`, the rule
checks that `m` comes from outside the recursive function, the tree binder
and the branch. Everything else in the block must be closed over the
ambient context and universe variables. The usual list checks apply to
the helper, including descent on the head and tail.

The outer typing obligation uses `let f := m in f` in place of `m`. This
keeps the traversal from treating a fixpoint inside a substituted method
as another list helper. The [guard laws](../guard/Nested/Checker/PCUICListMethodCorrect.v)
give priority to this rule over the closed list rule when both apply, so
closing the method by substitution preserves the obligations. Ordinary
structural calls retain their existing obligations.
[ListMethodDirect.v](../guard/Nested/Instance/ListMethodDirect.v) proves
that the let has the same interpretation as the original method and
transfers the unique solution of the list recursion to the original block.
The model and consistency results require typed obligations, as for the
other certified guards. The [tests](../guard/Nested/Tests/RoseSizeGuardTests.v)
exercise both decisions, substitution by a lambda and a partially applied
recursive addition, and rejection of calls on the original tree or list.

[ModelNestedFix.v](../guard/Nested/Model/ModelNestedFix.v) gives a sufficient condition
for a nested recursive block to have a unique typed solution in the existing
set interpretation. The construction determines answers by induction. At
each argument the step must give a typed answer and depend only on previously
determined answers. `fix_sol_nested` requires agreement of this step with the
interpreted body on total typed assignments. A partial callback need not yet
belong to the domain of the interpreted eliminator. `fix_sol_nested_prop`
gives a separate criterion for erased products. Both use the existing
`fix_sol` and leave the PCUIC typing rule unchanged.

[ModelNestedListFix.v](../guard/Nested/Model/ModelNestedListFix.v) proves coverage and
agreement for folds over lists of children.
[ModelWalkGuard.v](../guard/Tests/Walk/ModelWalkGuard.v) applies them
to a cyclic tree walk with a captured binary operation. For every interpreted
tree `a` and source list `xs`, the proofs give the equations

```text
walk (node [])        = zero
walk (node (a :: xs)) = combine (walk a) (walk (node xs))
```

The example assumes a well-formed modeled environment containing the emitted
Tree/List block, the source List declaration, a small result type, its base
value and the specified monomorphic five-argument fold. It also assumes a
valid valuation and a context satisfying the type of `combine`.
`declared_fold_spec` derives the fold equations from the interpreted declaration.
`walk_headok` proves existence and uniqueness, and `walk_semantics` proves
membership and unfolding for the actual interpretation of `tFix`.
Given successful global translation, `WalkGuard.walk_recursive_guard`
proves acceptance of this same block. `accepted_from_declarations` shows
the dispatcher takes the list eliminator route. Both the original structural
test and the case-only traversal fail.

[ModelGuardedCalls.v](../guard/Nested/Model/ModelGuardedCalls.v) connects the direct
guard to the solution criterion. `fix_sol_guarded_calls` covers computational
mutual blocks. A semantic argument tuple can have several representations
of its major. Each recursive read must correspond to a call path in the
erased block between the represented majors. The guard proves those calls
are well founded. The proof uses the constructor and immediate thunk
forcing relation from `TemplateThunkSoundness`.

A trace describes a computation using typed values, recursive reads and
sequencing. Its two interpretations execute with partial answers and with
a total typed table, respectively. `trace_local` proves that only the
queried answers matter. `trace_total` gives agreement with the interpreted
body when all valid answers are typed. Together they discharge coverage
and agreement for represented inputs. `fix_sol_guarded_proofs` handles
erased products using traces whose result is the empty set.

[ModelListCallback.v](../guard/Nested/Tests/ModelListCallback.v) derives the trace
from annotated syntax for a class of singleton Tree/List traversals.
The callback can use the base constant, the fold induction hypothesis,
recursive reads and nested applications of the captured binary operation.
For example it can combine two reads of the same head or omit recursion
entirely. `ListWalk.recognize` parses the callback and compares the rebuilt
block with the input, including annotations. It permits a recursive argument
to name any of the three callback binders. `CallbackGuard.checked_block`
proves the guard restricts every such read to the head.

For the original scoped guard, `ScopedExamples.tree_solution_stable`
constructs a unique solution and a per-input bound for iteration from
typed tables. It derives a finite representation from mutual induction
and proves semantic membership in the separately declared list type.
`ScopedExamples.data_solution` transfers this result through scoped
transformations for computational inductive outputs. The
[guard proof overview](../guard/README.md#fixpoint-solutions-in-the-set-model)
describes the remaining premises of the general iteration and trace
theorems.

`recognized_semantics` takes successful global translation, recognition
and the full Template recursive guard decision under the environment and
context assumptions above. It proves existence and uniqueness, membership
and unfolding for the input block itself. The caller supplies no trace.
`shapes_cover` represents each completed tree by a finite branching shape.
`program_call` constructs a call path for every visited head when a read
occurs. `independent_run` handles callbacks without reads. `walk_trace`
combines these results with the interpretation of the parsed expression.
The separate `walk_headok` proof by list induction works without translating
the whole global environment.

### Recovering the minor premises before closure

Lean exports the motives and minor premises as arguments to every
recursor in the family. For the [Rose example](../tools/lean-template-import/tests/ListFold.lean)
the common prefix contains six arguments, in the following order.

```text
P     : Rose → Sort u
Q     : List Rose → Sort u
leaf  : P leaf
node  : ∀ xs, Q xs → P (node xs)
nil   : Q []
cons  : ∀ a xs, P a → Q xs → Q (a :: xs)
```

In particular, `Q xs` may differ from `P (node xs)`. The node minor
converts the list result to the tree result. This construction follows
[ConLeche's reading of the exported family](https://github.com/leanprover/con-leche/blob/86cd20a65660d757cedc81561a44579099b565d0/ConLeche/Frontend/InModel/Nested.lean#L263-L354).
Rocq4All keeps its own interpretation of nested inductives.

[RecursorFamily.v](../guard/Nested/Model/RecursorFamily.v) reads the recursor metadata
and translated signatures available before `close_ordered`. The return
type identifies the motive for each member. For example, the members in
`NestedMutual` arrive in motive order 0, 4, 2, 3, 1. `read_permutation`
proves the reordering preserves all the input pairs. `member_at` checks
the shared prefix types and index arguments. `minor_spec` uses each
rule's field count to separate fields from induction hypotheses.
`read_ih_spec` records the destination motive and its arguments, including
the additional binders of a functional field. These are syntactic results.
They do not establish positivity or justify calling through a function.

[RecursorListPlan.v](../guard/Nested/Model/RecursorListPlan.v) checks a specific
two-hypothesis list reduction. `certify_spec` relates the original
contracted branch to the arguments of the lowered `List.rec`. It checks
the shared arguments, universe instance, head and tail calls, selected
motives and callback. It works before the remaining recursive calls are
closed. The four rejection lemmas cover interchanging the calls, dropping
the result application, replacing the callback by a variable and passing
the major as the motive.

[ModelRecursorFamily.v](../guard/Nested/Tests/ModelRecursorFamily.v) compares the
erased PCUIC product prefix with the recovered Template binder types.
`BoundMinors.for_plan` selects the two relevant projections as ordinary
`fix_obligation` records. Under the existing `GuardCheckerCorrect`
weakening assumptions, `plan_typed` derives their typing from the
recursor signature in a well-formed environment. This use of weakening
does not prove those assumptions for a new guard.

In the set model, `apply_bound_minor` uses satisfaction of the prefix
directly. The minor already has the required type and can be applied
to a tuple in its domain. `rose_branch_trace` composes the fold at Q
with the node minor at P for an annotated Rose prefix. `rose_lowered_trace`
gives agreement for an eliminator satisfying the nil and cons equations
on typed total assignments. That trace takes a representation of the
children and call paths as premises.

#### Closed dependent Rose/List recursion

[ModelClosedRecursor.v](../guard/Tests/Rose/ModelClosedRecursor.v) proves a separate
result directly about the closed, annotated PCUIC terms. For this shape
the fixed arguments are `P, Q, leaf, node, nil, cons`. Here `P` ranges over
trees and `Q` ranges over lists of trees. Both are computational motives.
For a recursive assignment `r` with these arguments fixed, the list
traversal in the node branch computes

```text
walk []        = nil
walk (a :: xs) = cons a xs (r a) (walk xs)
step (node xs) = node xs (walk xs)
```

`rose_check` checks the prefix, products, result and both case bodies.
It follows the recursive read under the inlined helper and checks that
the list recursion passes the tail. The proofs of `list_nil`, `list_cons`
and `helper_beta` interpret those terms. `callback_args` proves that the
callback belongs to the domain of the dependent list recursor.
`cover` uses nested induction to show that each child result is available
when the partial step needs it. `agreement` compares that step with the
interpreted body on total typed assignments. Together these give the
unique solution in `rose_hfix` without a call-path premise.

[ModelRoseGuard.v](../guard/Tests/Rose/ModelRoseGuard.v) specializes the result to
a monomorphic two-constructor tree, its emitted list copy, the source list
and a registered singleton list recursor. The ambient environment must
be well formed and modeled. `realized` derives the constructor and branch
equations, nested induction and the typed list recursor from these
declarations. The guard checks registration, including the actual type
and body of the list constant.

The two list judgments are projections of bound arguments. In the
six-binder context the base is variable 1 and the step is variable 0.
`ordinary_obligations` derives both closed lambdas and the sorting of
their products, with their set-model interpretations, from typing the
outer signature and passing the shape check. It uses the ambient
structural checker for weakening and soundness. The local guard requires
no extra terms because satisfaction of the prefix already supplies both
values. `ordinary_pty` derives the semantic typing of the fixpoint from
the guard and ordinary structural typing of its type and open body.
The outer fixpoint itself need not pass the structural guard.

[ModelRosePlan.v](../guard/Tests/Rose/ModelRosePlan.v) connects the projections
to the family recovered before closure. Given two motives, four minors,
alignment and the checked Rose prefix, `unique_slots` proves that every
successful identification uses motives 0 and 1 and minors 2 and 3.
The cons minor is the only one with four arguments. The target motive
distinguishes nil from leaf. Under successful family reading, list plan
certification and closed recognition, `plan_projects` proves that
`for_plan` returns exactly the projections of variables 1 and 0, in that
order. `plan_obligations` supplies both typing judgments with the full
`PtyX` evidence given the sorted signature in a modeled well-formed
environment. This links the selected terms. It assumes both recognition
checks succeed and does not prove that the translator preserves them.

The typing evidence itself is more general. For any successful
`BoundMinors.generate` or `BoundMinors.for_plan`, respectively,
`generated_obligationsX` and `selected_obligationsX` derive the
`on_obligation` judgments for every returned term under the ambient
structural checker. These theorems use `ModelGlobal.sound_in_typingX`
to retain the abstraction, argument and application properties from
the typing induction, in addition to `Pty`. They require a modeled,
well-formed environment and ordinary typing of the signature.
They impose no Rose layout or monomorphic restriction.

[ModelClosedRecursorTests.v](../guard/Tests/Rose/ModelClosedRecursorTests.v)
exercises the matcher and registration. It rejects a wrong fixpoint
binder, a read on the tail, a wrong motive, a discarded accumulator,
a list call on the old major, missing declarations, a wrong constant
reference and a mutual block. A list-first input family checks that the
reader reorders the members and produces exactly the two projections.
Changing the cons field count makes generation fail. These tests use
placeholder annotations.
A typing derivation for the complete exported body remains open.
In particular the emitted node field has the copy type, while the
list recursor expects the source list type. Semantic agreement of the
encodings alone does not give a PCUIC conversion.

The reader and certificates are separate from checker acceptance.
An instrumented list-elimination build recorded the signatures and
successful list plans on the
[selected exports](../tools/benchmarks/optimized-replay-20261214/structural-guard/README.md#targeted-list-elimination-replay).
The extracted reader and comparison ran offline on those records.

| Selected input | Recursor groups read with all minors | List plans matched |
| --- | ---: | ---: |
| CSLib | 52/52 | 53/53 |
| Mathlib | 49/49 | 51/51 |

These counts measure Template syntax coverage. They exclude the PCUIC
alignment check, semantic simulation and full-library verification.
Each plan also rejected four mutated inputs.

### Additional typing judgments for nested calls

The ordinary type and body induction hypotheses already give
`ordinary_fix_headok` and `ordinary_fix_bodies`. Both the structural and
nested proofs reuse these lemmas. In the nested case, assuming all of
`ModelSound.fix_prems` would also assume success of the original guard.
`guarded_calls_of_typing` and `guarded_proofs_of_typing` instead separate
the ordinary premises from the remaining work of representing arguments
and deriving a trace.

For the computational callback grammar, `ListWalk.callback_obligations`
generates one minor. It replaces recursive reads by a head result and
binds the tail result as a second argument. `callback_obligations_typed`
proves the ordinary PCUIC judgments from the declarations of the result
type and base. `callback_hfix` uses their typing induction hypotheses to
prove the unique-solution conclusion of `ModelSound.hfix`. The independent
proof via `recognized_semantics` also derives closure directly from the
capture and base.

For a singleton proof-valued traversal with type `∀ a : Tree, R a`,
`tree_obligations` extracts two minors from the case branch and callback.
Write `P xs = R (node xs)`. The additional open judgments are

```text
Γ                                      ⊢ base : P nil
Γ, a : Tree, xs : List Tree,
   x : R a, y : P xs                   ⊢ step : P (cons a xs)
```

The generator substitutes the field and the major at each constructor.
In the step it replaces applications of the recursive function to the
head by `x` and keeps the accumulator as `y`. It rejects other uses of the
recursive variable. `tree_obligations_typed` closes the sorted judgments
as `on_obligation` using ordinary lambda and product typing. In the model,
`obligation_instance` uses both the closed lambda and its product sorting,
including for the empty telescope at nil. `dependent_fold_trace` derives
the motive instances by substitution and reads the child result type
from the declared product.

`tree_obligations_hfix` proves the unique-solution conclusion for the
extension branch of the full Template guard. It requires the modeled,
well-formed Tree/List environment, ordinary body induction hypotheses
and typing induction hypotheses for the two generated obligations.
`WalkGuard.tree_request_sound` constructs a call path for every visited
head from a syntactic occurrence in the erased callback. Proof erasure
allows the model to use these paths without a computation equation for
the recursor. The positive and negative syntax fixtures test extraction
only. They make no claim that the fixture bodies are well typed.

[ModelSound.v](theories/Core/ModelSound.v) defines `fix_prems` for a
parameterized `GuardChecker`. The lemma `shape_prems` specializes the
obligations to the structural case under `GuardShape`. The local guards in
[ModelWalkGuard.v](../guard/Tests/Walk/ModelWalkGuard.v),
[ModelNestedListFixTests.v](../guard/Tests/Tree/ModelNestedListFixTests.v) and
[ModelRoseGuard.v](../guard/Tests/Rose/ModelRoseGuard.v) exercise both sides of
this interface.

| Restricted guard | Ordinary PCUIC typing | Set model |
| --- | --- | --- |
| `callback_checker` | `callback_type_Fix` derives the extra judgments from the declarations | `callback_checker_hfix` |
| `tree_checker` | `tree_type_Fix` closes the two open minor judgments | `tree_checker_hfix` |
| `ModelRoseGuard.checker` | `checker_type_Fix` uses the bound minors | `checker_hfix`, `checker_pty`, `checker_unfold` |

The typing theorems use the existing `type_Fix` rule and require its
ordinary premises. The model theorems take the corresponding
`fix_prems` with the induction hypotheses for the terms and
obligations. None of the local guards is a global instance. The native checker
is unchanged. The local guards specialize to fixed declaration names,
and `callback_checker` also fixes the capture context. Renaming a global
inductive or weakening that context can therefore leave the recognized
fragment. A checker satisfying the stability laws of `GuardCheckerCorrect`
needs a more general recognition criterion. The dependent computational proof covers the
Rose/List shape above. Arbitrary mutual blocks, other local helpers
and thunk forcing remain open. The tree model identifies
the source list and its emitted copy semantically. Syntactic convertibility
and a PCUIC typing derivation for the entire walk remain open.

#### Global typing and conversion with the mixed guard

[ModelGlobalGuard.v](../guard/Tests/Global/ModelGlobalGuard.v) proves `nested_sound`
for entire PCUIC derivations with the explicitly selected `nested_guard`.
The ambient declarations must be well formed under the structural checker
and have an environment model. The theorem quantifies over ambient universe
declarations, contexts and terms. It covers both sides of fixpoint
conversion and retains universe parametricity and the full `PtyX` result.
`typing_sound` and `conversion_sound` project the two judgments.
`no_empty_inhabitant` excludes a closed inhabitant of a type interpreted
as the empty set at a valid valuation.

The proof uses the following separation of responsibilities.

* [ModelSound.v](theories/Core/ModelSound.v) carries one checker through the
  joint induction. It needs rejection of cofixpoints and unique solutions
  for admitted blocks. The proof of conversion compares both solutions.
* [ModelGlobal.v](theories/Inductive/ModelGlobal.v) supplies the declaration premises
  of the induction through `sound_in_guard`. The structural solution proof
  in [ModelFixSol.v](theories/Inductive/ModelFixSol.v) and
  [ModelFixType.v](theories/Inductive/ModelFixType.v) allows subderivations to use
  the enclosing checker while keeping the structural block's obligations.
* `nested_solutions` discharges the solution premise. If the structural
  skeleton passes, the checker retains the structural obligations, including
  any annotation failure. Otherwise, `nested_path` selects the Rose/List
  checks. Each block can use its own recursor and signature. The bound
  minor arguments supply the values used in the proof. Cofixpoints are
  rejected in both cases.

[ModelGlobalGuardTests.v](../guard/Tests/Global/ModelGlobalGuardTests.v) checks the
nested path, rejection without registration, cofixpoint rejection and
preservation of the two obligations of the structural example.

#### Extending the modeled environment

[ModelGuardEnvironment.v](../guard/Tests/Global/ModelGuardEnvironment.v) extends a
structurally well-formed, modeled base with any finite sequence of
definitions checked under the mixed guard. The universe context and
retroknowledge stay fixed. Each definition may refer to all earlier
entries. The prefix uses the kernel's newest-first order.

* `definition_cons` derives the declaration's semantic obligations from
  its ordinary mixed-guard typing. Freshness preserves interpretation of
  earlier signatures, including the unique solutions in `headok`.
* `build` constructs the environment model and the lookup facts needed
  by the nested proof. `extension_sound` gives typing, conversion and
  parametricity over that model. The only structural well-formedness
  premise concerns the starting environment.
* `from_wf` recovers the sequence from the standard mixed-guard PCUIC
  `wf` judgment on the extended environment when the added entries are
  definitions. `wf_extension_sound` applies the result directly.

New axioms and inductive declarations are outside this extension proof.
The nested path still has the Rose/List scope and the exported-body
typing limitation described above.

#### Skeleton acceptance and typing obligations

`dispatch_spec` proves that the executable test `dispatchb` decides the
fixpoint predicate. The nested candidate is a singleton with recursive
argument 6 and seven lambdas ending in a two-branch case on the last
binder. This test sees the nameless annotation skeleton. `fix_correct`
and `cofix_correct` establish all the `GuardFixCofixCorrect` laws, including
reannotation, substitution, renaming and environment extension.

The typing rule also requires the obligations. On the nested path,
`annotations` checks the two inductive declarations, the recursive
argument's inductive, the callback and the referenced list recursor's
type and body. It reconstructs the motives and minors from the prefix.
Success yields an empty list. Failure yields `annotation_mismatch`,
whose term is an untypable existential variable. `typed_annotations`
and `recover` turn the typing premise into the registered block used
by the unique-solution proof.

`view` strips root universe lifts for recognition. `recognized_solution`
uses ordinary typing of the original definition and transports its
semantic equations. `raise_guard` and `raise_obligations` show that
raising preserves acceptance and the exact obligation list. The checker
is also independent of the local context (`change_context`).

The tests use synthetic syntax. Changing the result application's sort
to Prop erases the application in the model. `erased_skeleton_admitted`
and `erased_result_rejected` prove that the skeleton still passes and
the obligations cannot be typed. `wrong_child` also checks that a
callback reading the tail in place of the child fails the second phase.
`erased_fix_untypable` and `wrong_child_untypable` rule out any PCUIC
typing of these fixpoints in the fixture, for every context and result type.

#### Mutual recursion in the set model

[ModelMutualGuard.v](../guard/Nested/Model/ModelMutualGuard.v) proves
`mutual_sound` for derivations whose recursive blocks use the structural
guard or carry a local proof for a Template constructor path or list
callback. The base environment must have a model and the same universes
as a well-formed environment. The proof uses the existing joint induction
on typing, conversion and parametricity.

A call identifies the target member and its whole argument tuple. The
target may have a different arity and result type from the caller.
For each input, `local_rules` requires a representation of the major,
a checked call edge and a valid target for each requested recursive
answer, and a branch that produces a result from those typed answers.
The branch may request a finite list of calls, including repeated calls.
`covered` uses well-foundedness of the Template call relation to justify
all requests. The proof does not assume a solution to the recursive
equations.

For computational blocks, `equations` relates each branch to the
interpreted body under arbitrary typed recursive functions.
`invoke_fvals` recovers the answer at the callee's own arguments.
`mutual_solution` then proves existence and uniqueness for the entire
block. For proof-valued blocks, each branch proves inhabitedness given
the requested proofs. Erasure supplies the common proof value.

[ModelMutualGuardTests.v](../guard/Nested/Tests/ModelMutualGuardTests.v) uses two
functions that each consume two successors before calling the other.
`checked_pair` computes the constructor-path verdict and
`old_major_rejected` checks the invalid call on the original input.
`pair_rules` and `pair_equations` derive the local obligations from
the natural number case and field laws. `pair_unique` uses them with
the ordinary semantic type and body premises. This synthetic example
does not include a full PCUIC typing derivation.

The certificate is a logical premise of `mutual_guard`. The native
checker establishes the Template route. Deriving these local semantic
premises automatically from the typing of every accepted CSLib block
remains open.

#### Closed callbacks and per-block evidence

The [closed callback rule](../guard/Nested/Checker/PCUICStructuralCallbacks.v)
supplies a well-founded call order on the original Template terms.
The [CSLib regression](../tools/benchmarks/cslib-callbacks/README.md)
checks four exported recursors and rejects a call on the original expression.

There is an obstruction to using this decision on every PCUIC erasure.
In [ModelLeanGuardTests.v](../guard/Replay/Regressions/ModelLeanGuardTests.v),
`callback_coincidence_impossible` proves that no correct PCUIC guard
can coincide with that Template guard on **all** erased blocks.
The substitution sending a variable of type `nat` to zero is typed.
The guard law requires preservation even for an untyped block that uses
that variable as a function. After substitution the application erases
to a constructor spine and the decision changes. The example uses an
open block accepted by the earlier method rule. It leaves the question
of agreement on typed blocks separate.

[Nonrecursive.v](../guard/Nested/Model/Nonrecursive.v) handles mutual blocks
whose bodies do not use the recursive binders. It tests the common syntax
first and verifies binder removal on the full annotations. Each member
produces a typing obligation in the outer context. The check is stable
under term and universe substitution, including substitution of an open
method. A hidden recursive reference causes an annotation mismatch.

In [CertifiedCallbacks.v](../guard/Nested/Model/CertifiedCallbacks.v),
`independent_solution` interprets the lowered bodies in the outer
environment. The typing obligations give membership in the declared
types. Inserting any list of recursive values leaves these interpretations
unchanged, so they give the unique solution. Blocks with recursive
references retain the earlier rules and obligations.

A callback registration proves that the block and its
variants under the guard laws remain outside those rules, pass the
closed scan and have branch evidence. This separation prevents a change
of rule from discarding typing obligations. `template_iff` gives the
typed equivalence with the Template decision **and** registration when
the prior rules fail.

`CallbackModel.certified` requires local branch rules and, for
computational results, equations for every typed recursive table.
`certified_correct`, `certified_stable` and `certified_solutions`
prove the guard laws, body stability and a unique solution for every
accepted typed block. `certified_consistency` and `certified_empty`
use the same direct-model assumptions as the earlier rules.
[The mutual recursion example](../guard/Nested/Tests/ModelMutualGuardTests.v)
proves local rules and equations from a view of natural numbers, then
uses the successful callback scan in `pair_unique`.

Registration is a proof obligation. Constructing it automatically for the
CSLib recursors remains open. Production acceptance is unchanged.

#### Template syntax

[TemplateMixedGuard.v](../guard/Nested/Checker/TemplateMixedGuard.v)
computes the nested candidate directly on Template terms. It strips casts
and empty applications along the outer spine. `template_candidate_spec`
proves equality with the candidate on the reconstructed PCUIC skeleton.
`template_dispatch` and `template_decision` relate the route and the
decision with annotation evidence to the PCUIC guard. They assume the
erased definitions reconstruct the original skeletons, the staged
declarations are translations, and the inductive fields are exact.

`same_template` shows that changing the result sort in the example leaves
the Template block unchanged. `no_template_obligation_recovery` proves
that the erased block alone cannot determine both PCUIC obligation lists.
The Template typing guard `skeleton_guard` accepts structural and nested
candidates, with the separate obligation premise still required.
`template_guard_dispatch` proves agreement with the PCUIC guard under
the hypotheses above. `template_only_spec` shows that without
annotation evidence the original skeleton check can only accept
structural blocks.

The extended Template executable also checks a separate descent argument
for nested blocks. `checked_dispatch` accepts a constructor path or a list
callback only when `DirectList.guard` succeeds for the whole block.
`strict_agreement` proves equality of the executable decisions with the
strict list guard. `recursive_guard_descent` proves that every successful
nonstructural call through the typing entry point has a descent certificate
and a well-founded call relation for unit thunk forcing. This termination
result does not provide PCUIC typing or the set-model equations for
arbitrary mutual recursors. The registered Rose/List proof still requires
its annotation obligations.

#### Environment lookups

The PCUIC law `GuardObligationsLookup` requires equal obligation lists
for guarded blocks with typed source obligations. Its environment premise
`guard_lookup_agree` preserves inductive lookups and constant lookups
whose source declaration already has a body. A bodiless constant can
still gain a body. Both ordinary weakening and body weakening supply
these premises from the original typing derivation.

`nested_obligations_lookup` proves this law for the mixed guard.
`obligations_preserved` derives it even without the guard premise.
`extension_obligations` applies it to the sequence of fresh definitions
above. The structural checker continues to use only inductive lookups.

The two directions of the list recursor test explain the premises.

* Removing the recursor preserves both inductives (`same_inductives`)
  and violates `guard_lookup_agree` (`constant_lookup_required`).
  `mixed_lookup` shows that every permitted extension preserves the
  empty obligation list for the registered example.
  `helper_body_required` rules out a different body under the same name
  and type. `helper_body_may_be_added` permits supplying an absent body.
* Adding it back preserves all previous lookups (`add_rec_agrees`).
  The source still passes the skeleton check, but its untypable
  `[annotation_mismatch]` disappears (`failed_obligations_change`).

A separate law in `GuardObligationsCorrect` requires unconditional
equality when an inductive's arities are replaced by the completed
declaration. `mixed_completion_fails` exhibits the remaining obstruction.
With only the source list's arities visible, the candidate passes but
registration fails. Completing the list restores registration.
`typed_completion` proves equality whenever the source obligations
are typed. `arities_swap` proves unconditional equality when replacing
one arities declaration by another. Neither arities declaration can
supply an eliminator or the helper constant. The structural checker
remains the default.

To inspect the interface proofs with the choice-free implementation,
run `make tests` in `setmodel/` and compile the following file with the
load paths from `_RocqTests`.

```coq
From MetaRocq.SafeChecker.GuardChecker Require TemplateMixedGuard.
From MetaRocq.SetModel Require Import SetTheory ModelNestedListFixTests ModelRoseGuard ModelRosePlan ModelGlobalGuard ModelGlobalGuardTests ModelGuardEnvironment ModelMutualGuard ModelMutualGuardTests.
Module Audit (Z : IZFU).
Module C := NoChoice Z.
Module W := ModelNestedListFixTests.ModelNestedListFixTests Z C.
Print Assumptions W.callback_type_Fix.
Print Assumptions W.callback_checker_hfix.
Print Assumptions W.tree_type_Fix.
Print Assumptions W.tree_checker_hfix.
Module R := ModelRoseGuard.ModelRoseGuard Z C.
Print Assumptions R.ordinary_obligations.
Print Assumptions R.ordinary_pty.
Print Assumptions R.checker_type_Fix.
Print Assumptions R.checker_hfix.
Print Assumptions R.checker_pty.
Print Assumptions R.checker_unfold.
Module P := ModelRosePlan.ModelRosePlan Z C.
Print Assumptions P.generated_obligationsX.
Print Assumptions P.selected_obligationsX.
Print Assumptions P.slot_shape.
Print Assumptions P.unique_slots.
Print Assumptions P.accepted_prefix.
Print Assumptions P.plan_projects.
Print Assumptions P.plan_obligations.
Module U := ModelMutualGuard.ModelMutualGuard Z C.
Print Assumptions U.answers_local.
Print Assumptions U.covered.
Print Assumptions U.invoke_fvals.
Print Assumptions U.curried_table.
Print Assumptions U.agree.
Print Assumptions U.mutual_solution.
Print Assumptions U.mutual_solutions.
Print Assumptions U.mutual_sound.
Module Pair := MutualTests Z.
Print Assumptions Pair.checked_pair.
Print Assumptions Pair.old_major_rejected.
Print Assumptions Pair.cross_edge.
Print Assumptions Pair.pair_rules.
Print Assumptions Pair.pair_equations.
Print Assumptions Pair.pair_unique.
Module G := ModelGlobalGuard.ModelGlobalGuard Z C.
Print Assumptions G.W.Ls.sound_in_guard.
Print Assumptions G.nested_solutions.
Print Assumptions G.nested_sound.
Print Assumptions G.typing_sound.
Print Assumptions G.conversion_sound.
Print Assumptions G.no_empty_inhabitant.
Print Assumptions TemplateMixedGuard.template_candidate_spec.
Print Assumptions TemplateMixedGuard.template_only_spec.
Print Assumptions G.dispatch_spec.
Print Assumptions TemplateMixedGuard.no_cofix.
Print Assumptions TemplateMixedGuard.checked_dispatch_spec.
Print Assumptions TemplateMixedGuard.direct_certificate.
Print Assumptions TemplateMixedGuard.strict_agreement.
Print Assumptions TemplateMixedGuard.recursive_guard_descent.
Print Assumptions G.template_dispatch.
Print Assumptions G.template_guard_dispatch.
Print Assumptions G.template_decision.
Print Assumptions G.same_mono_block_sound.
Print Assumptions G.reannotate.
Print Assumptions G.fix_correct.
Print Assumptions G.cofix_correct.
Print Assumptions G.typed_annotations.
Print Assumptions G.recover.
Print Assumptions G.obligations_preserved.
Print Assumptions G.nested_obligations_lookup.
Print Assumptions G.typed_completion.
Print Assumptions G.arities_swap.
Print Assumptions G.raise_guard.
Print Assumptions G.raise_obligations.
Module T := GlobalTests Z.
Print Assumptions T.erased_result_rejected.
Print Assumptions T.same_template.
Print Assumptions T.template_candidate_found.
Print Assumptions T.template_annotation_decisions.
Print Assumptions T.no_template_obligation_recovery.
Print Assumptions T.wrong_child.
Print Assumptions T.erased_fix_untypable.
Print Assumptions T.wrong_child_untypable.
Print Assumptions T.constant_lookup_required.
Print Assumptions T.same_inductives.
Print Assumptions T.helper_body_required.
Print Assumptions T.helper_body_may_be_added.
Print Assumptions T.add_rec_agrees.
Print Assumptions T.failed_obligations_change.
Print Assumptions T.mixed_lookup.
Print Assumptions T.mixed_completion_fails.
Module E := ModelGuardEnvironment.ModelGuardEnvironment Z C.
Print Assumptions E.extension_obligations.
Print Assumptions E.extension_sound.
Print Assumptions E.wf_extension_sound.
End Audit.
```
