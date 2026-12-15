# Dependent eliminators

This directory separates executable generators from their correctness proofs.
`PCUICEliminators.v` generates annotated PCUIC types and bodies;
`TemplateEliminators.v` generates Template bodies. Their uniform-parameter
helpers determine which leading parameters every recursive call forwards unchanged.

The abstract contract lives in `../../../Specification/EliminatorSpecification.v`.
`PCUICEliminatorsCorrect.v` proves that the generators meet
that contract. Proof helpers describe the existing generators; they do not
replace the implementation or define another specification.

The guard proofs and the final eliminator specification are parameterized by
`deep_subterm : bool`, including the shallow mode `false`. Template regressions
check generated eliminators with `false`; immediate recursive fields suffice
for their generated calls.

## Shared proof representations

Every fixpoint component binds its uniform parameters, one motive per mutual
component, and the constructor methods. Its remaining binders are the
nonuniform parameters, indices, and scrutinee. A recursive call forwards the
shared binders and instantiates the rest from the recursive argument. Context lists use
de Bruijn order, while application arguments follow binder order. Local
definitions occupy context positions but do not consume application arguments.

Generation equations expose parameter splitting, method contexts, component
return types, and mutual definitions. `GenerationLayout` collects this syntax
after successful type and body generation. Its count lemmas and projections
share lengths, selected entries, and decomposition across typing and computation. These are syntactic facts;
typing and inductive-formation assumptions are introduced only where needed.
In particular, structural and guard results must not require type-generation
success merely to obtain a convenient layout representation.

General list, context, substitution, and application-spine results come from
the supporting libraries. Bridges identify generator-specific operations with
standard PCUIC operations. Generator-specific facts remain in this proof file.

## Generation success

Local inductive formation supplies constructor and recursive-field arities.
The proof uses these counts to show that telescope applications have enough
arguments, then constructs motive and method contexts, component return types,
constructor branches, and the mutual definitions. The final generation
theorems provide successful type/body generation and the body's fixpoint shape.
These existence proofs do not require all the universe and elimination
conditions used later for typing.

## Structural fixpoint well-formedness

The generated definitions have the expected lambda prefixes and structural
argument positions. Source component lookup identifies each structural
argument's inductive type. These shape facts establish `wf_fixpoint`, with
the contract's completion and record-eta conditions, independently of body
typing.

## Typing the generated type

`TypeChecking.eliminator_type_checks` assembles three typed contexts: the
source parameters, the mutual motives, and the constructor methods. It then
closes the selected return type under this outer context. Its helpers are
organized by the facts needed to construct those contexts:

| Modules | Proof responsibility |
| --- | --- |
| `MotiveTyping` | Well-formed motive telescopes and typed applications to nonuniform parameters, indices, and the scrutinee. |
| `FieldRenaming`, `SourceApplicationTyping` | Move constructor fields around inserted induction hypotheses and type applications using the source product annotations. |
| `UniformArguments`, `RecursiveInstances` | Establish agreement of uniform parameters and universe instances at recursive fields. |
| `ConstructorMethodTyping` | Build the method context from typed fields, induction hypotheses, and the motive applied to the constructor. |
| `TypeChecking` | Assemble the contexts, type the return type, and close the outer products. |

The field traversal maintains an embedding of the source constructor context
into the generated method context. Adding an ordinary field extends this
embedding; adding an induction hypothesis shifts the remaining references.
This invariant lets each later dependent field retain its source meaning.
For function-valued recursive fields, the hypothesis quantifies over the
field's own telescope and applies the corresponding mutual motive to its
result. Parameter and universe agreement justify that application.

## Typing the generated body

`BodyTyping` proves cases, then component definitions, then the enclosing
mutual fixpoint. Its exported submodules expose the intermediate contracts:

| Submodules | Proof responsibility |
| --- | --- |
| `Contexts`, `Definitions` | Type the mutual signatures and describe generated definition lookup and fixpoint contexts. |
| `Instantiation`, `RecursiveCalls` | Relate inserted contexts and type recursive applications at their return types. |
| `CaseViews`, `BranchContexts` | Expose case syntax and relate working predicate/branch contexts to the contexts required by typing. |
| `FieldSubstitutions`, `RecursiveHypotheses` | Track actual fields and recursive calls, build typed substitutions, and identify instantiated induction hypotheses. |
| `MethodApplications`, `BranchResults` | Type each selected constructor method application and convert its result to the expected branch result. |
| `Cases` | Assemble predicate and branch certificates into typed cases and mutual definitions. |

Typed component signatures first establish the mutual fixpoint context. Each
constructor branch applies its selected method to the actual constructor
fields and recursively generated induction hypotheses. A field trace pairs
source declarations with these arguments; typed substitutions account for
inserted hypotheses and local definitions. Context projections identify the
method's result with the result expected by the case branch.

The final assembly remains explicit: `generated_case_predicate_typing` and
`constructor_branch_typing` establish the predicate and individual branches;
`generated_case_branches_typing` packages the branches; `make_case_typing`
types the case. `generated_definition_typing` closes its component lambdas,
and `generated_definitions_typing` handles the mutual block.
`eliminator_body_checks_with_guard` applies the fixpoint typing rule to the complete components. `eliminator_body_checks` uses the separate `GuardAcceptsEliminators`
contract to supply acceptance and empty auxiliary obligations.

Source-field applications preserve their declared product annotations.
Generated motive and method applications use their generated telescopes.
Keeping this distinction avoids assuming that arbitrary source annotations
are syntactically equal to reconstructed annotations. The generic laws for
context instantiation and unfolding local definitions live in the supporting
PCUIC libraries and serve both typing and computation proofs.

## Coincidence with Template generation

The coincidence proof shows that erasure commutes with each construction
layer: syntax operations, declaration translation, recursive-field handling,
type-related construction, and body assembly. The resulting theorem equates
the erased PCUIC body with the Template generator's body on the translated
declaration. It reuses the same generation and traversal facts as the other
proofs rather than deriving equality from typing.

## Constructor computation

An eliminator applied through its structural argument has a fixpoint at its
head. When that argument is a constructor, unfolding the selected component
exposes its lambdas. Applying them instantiates the shared parameters,
motives, methods, nonuniform parameters, indices and scrutinee. Case reduction
then selects the constructor's method. Recursive calls in that branch already
carry the shared arguments. For a function-valued recursive argument, the
induction hypothesis abstracts over the argument's own telescope.

`Computation.MethodArguments` separates field-list comparison, source
instantiation, typed method applications, and final method conversion into
submodules. Shared spine lookups identify one complete annotated argument;
domain and value lookups are projections of this common result.

## Specification assembly and assumptions

`eliminator_intermediate_specification` collects the generation, coincidence,
structural, guard, typing, and computation theorems.
`eliminator_specification` applies
`eliminator_specification_of_intermediate` to obtain the combined contract.

The assembled results are generic over the guard and its PCUIC correctness
certificate. `GuardAcceptsEliminators` separately requires acceptance of
generated eliminators and empty auxiliary obligations. ElimGuard
proves this contract in `PCUICFixElimGuardEliminators.v`.

`PCUICSyntacticPositivity` checks that all parameters and indices are
assumptions. The correctness proof recovers this property from the positivity
certificate of the completed declaration. Constructor-local lets are still
handled by the generator.
ElimGuard requests no extra typing obligations. The internal
body theorem for an arbitrary guard explicitly requires its obligations to be
typed; the concrete theorem discharges this premise with the empty list.

## Validation

From the repository root, with dependencies available:

```sh
make -C recursion -f Makefile.rocq -j 1 \
  theories/PositivityCondition/SyntacticPositivity/Eliminators/PCUICEliminatorsCorrect.vo \
  theories/PositivityCondition/SyntacticPositivity/Eliminators/PCUICEliminatorsTests.vo \
  theories/PositivityCondition/SyntacticPositivity/Eliminators/TemplateEliminatorsTests.vo
make -j 1
make checktodos
```

The PCUIC regressions cover annotated output and source-field application
behavior; Template regressions exercise generated eliminators. Compilation
checks the general proofs, while assumption inspection verifies that their
contracts have not gained additional premises or axioms.
