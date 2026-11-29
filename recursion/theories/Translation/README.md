# Syntax translations

`PElimToPCUIC.v` extends a supplied primitive-eliminator implementation to PElim
terms, local contexts, and global environments. The callback receives the
already translated PCUIC environment, the inductive component, its universe
instance, and its elimination sort, and returns an optional PCUIC term.
The returned target term is used directly, without another translation pass.

Ordinary constructors and every term-bearing annotation are translated
structurally. Translation is partial: a failed callback or failed nested
translation returns `None`. These functions perform no typing or guard checks.

Cross-calculus declaration traversals live in Common's
`EnvironmentTranslation.v`. They preserve non-term metadata and process global
declarations from oldest to newest. The concrete translation first translates
an inductive block's signatures, makes its target arities available while
translating constructors and projection data, then adds the completed block.
Declaration bodies use their own universe declaration.

The public typing-preservation contract lives in
`../Specification/PElimToPCUICSpecification.v`. It states successful translation
of well-formed source environments and typed terms, target environment
formation, and target typing at the translated type.
`PElimToPCUICCorrect.v` proves typing and conversion preservation together for
constructor-free source environments, using the intermediate implementation
contract and declaration correspondence.

`PElimToPCUICTests.v` checks raw syntax, callback failure, annotations, local
declaration metadata, dependency order, and empty environments/inductive blocks.
The fixtures are syntax tests and provide no always-reject correctness instance.

## Empty elimination

The EmptyPositivity instance lives in
`../PositivityCondition/EmptyPositivity/`. It admits exactly one inductive
component with no constructors. The eliminator takes parameters, one dependent
motive over the indices and scrutinee, and then those indices and the scrutinee.
Telescope lets consume no arguments.

`EmptyPositivityPElimToPCUIC.v` expands a primitive eliminator into a function
whose body is an empty match. `EmptyPositivityPCUICToPElim.v` translates empty
matches into eliminator applications and rejects recursive blocks.
