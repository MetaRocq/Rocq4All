# PElim

PElim is a variant of PCUIC with primitive eliminators instead of fixpoints,
cofixpoints and matches. Its logical namespace is `MetaRocq.PElim`; file names
start with `PElim`. The goal is to relate it to PCUIC by syntax translations.
There is no planned Template translation or independent executable type checker.

## Current syntax

`theories/PElimAst.v` retains PCUIC’s annotated binders and applications,
saturated inductive and constructor nodes, projections, explicit universe
lifts, native natural literals, and primitive values.
Contexts and global declarations instantiate the shared environment functor.
Primitive payloads reuse the term-parameterized `PCUICPrimitive` library;
they do not embed PCUIC terms.

```coq
tElim (ind : inductive) (u : Instance.t) (s : sort)
```

`ind` selects a component, `u` instantiates its declaration, and `s` is the
elimination sort. This is an unapplied function head. Ordinary annotated `tApp`
nodes represent partial and complete applications, in the chosen generator’s
argument order. No administrative lambda wrapper is needed for partial use.

Lifting, substitution and renaming leave an eliminator head unchanged. Universe
substitution updates its instance and sort. Positivity counts its named block;
occurrences in arguments are visited through ordinary applications.

The `Syntax/` and `utils/` directories follow PCUIC’s organization. PElim
instantiates the block-level positivity interface from Common. The
`EmptyPositivity` instance in `recursion/` accepts declarations with a single
constructor-free component.

## Typing and conversion

`PElimTyping.v` and `PElimCumulativitySpec.v` define the judgments, with no guard
parameter. The former supplies global formation using the selected positivity
criterion. Generic environment support lives in `PElimEnvironmentTyping.v`.

Source metatheory stays in PElim: `Syntax/PElimInduction.v` provides induction
through argument lists and primitive arrays, and `PElimTypingProperties.v`
provides local formation, derivation sizes and bounded induction over nested
typing premises. These results select no PCUIC translation.

The native eliminator layout lives in `PElimEliminators.v`. It provides one
predicate per mutual component and one method per constructor. The scrutinee
follows the uniform parameters, predicates, methods, varying parameters, and
indices. Telescope lets consume no application arguments.

An induction-hypothesis scheme analyzes each original constructor argument
and supplies the type and value of its hypothesis when there is one.
`PElimEliminatorComputation.v` uses the same layout to select and apply the
constructor method. The direct scheme handles recursive arguments and
function-valued arguments. Hypothesis values can contain further eliminator
applications.

The head-typing rule checks declaration lookup, universe consistency, a valid
elimination sort, permissions for the mutual components, successful generation,
and sorting of the generated type. Applications use the ordinary typing rule.
Conversion includes the applicable PCUIC equations, proof irrelevance and eta.
Eliminator computation requires a constructor in the final supplied argument,
a generated constructor-method application, and typing of both endpoints at the same result type.
Further applications follow by congruence. Head congruence compares universe
instances and sorts and requires both heads typed at the common type.
A separate rule compares canonical, fully applied empty eliminators when
their motives differ by a universe lift, with both applications typed at a
common type.

Each scheme must justify that its generated hypotheses are compatible with the
positivity condition.
The syntax translation to PCUIC lives in
`recursion/theories/Translation/PElimToPCUIC.v`, using a supplied eliminator
implementation and completed translated declarations in dependency order.
Common supplies reusable context and environment traversals. The final typing
contract is `PElimToPCUICSpecification.v`. The empty-eliminator instance is
defined in `EmptyPositivityPElimToPCUIC.v` and verified in
`EmptyPositivityPElimToPCUICCorrect.v`. The empty positivity policy accepts completed blocks with one component and
no constructors, so the eliminator expands to an empty match. Typing and conversion preservation are proved together by induction on
their derivations. Empty-head congruence uses syntactic comparison of the generated terms.
The motive-lift rule uses PCUIC’s corresponding case conversion.
The reverse translation maps constructor-free PCUIC matches to applications
of the same native layout.

## Build

Use `make pelim` after local configuration. For targeted compilation use
`make -C pelim -f Makefile.rocq theories/PElimSyntaxTests.vo`. Positivity tests are registered
in the recursion component.
