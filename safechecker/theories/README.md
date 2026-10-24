# Direct Template checking

The supported checker operates on raw Template syntax. Structural walks recurse
on syntax and lists; semantic recursion uses rocq-partial's `computational_pfix`.
There is no budget parameter or retry loop over bounded evaluators.

## Environment checking

[`TemplateDirectKernelEnvironment.v`](TemplateDirectKernelEnvironment.v) exports
`check_template_kernel_environment` and its soundness theorem. It checks complete
Template environments, including constants, mutual inductive blocks, constructor
formation, positivity, universe and elimination constraints, and projections.
[`TemplateDirectKernelCompleteness.v`](TemplateDirectKernelCompleteness.v)
proves acceptance of erasures of well-formed environments satisfying
`direct_environment_ordinary_positivity`. PCUIC typing also admits container
nesting, which the executable positivity checker does not yet implement.

[`TemplateDirectInductiveCheck.v`](TemplateDirectInductiveCheck.v) checks
parameters and indices in the completed prefix, checks constructors against
pending signatures, then attaches the checked constructor and projection data.
[`TemplateDirectInductiveCorrectness.v`](TemplateDirectInductiveCorrectness.v)
and [`TemplateDirectInductiveCompleteness.v`](TemplateDirectInductiveCompleteness.v)
provide termination, soundness, and completeness results.

## Terms, conversion, and positivity

[`TemplateDirectCheck.v`](TemplateDirectCheck.v) implements direct inference and
checking. Its companion `TemplateDirectCheck*` files cover casts, global heads,
cases, projections, recursive blocks, and application spines, together with
soundness and completeness proofs. Runtime results are Template terms; PCUIC
annotations and typing witnesses occur in the proofs.

[`TemplateConversionTwoContexts.v`](TemplateConversionTwoContexts.v) runs the
split conversion step with `computational_pfix`. The `TemplateConversionSplit*`
files establish its contracts. [`TemplateStagedConversion.v`](TemplateStagedConversion.v)
and [`TemplateStagedTotality.v`](TemplateStagedTotality.v) extend those contracts
to pending inductive signatures. Structural erasure coherence is proved in
[`TemplateConversionVerdicts.v`](TemplateConversionVerdicts.v).

[`TemplateDirectPositivity.v`](TemplateDirectPositivity.v) implements partial
positivity checking with `computational_pfix`; its correctness, reflection, and
completeness companions characterize ordinary `positive_cstr`. Its embedding
into the container-aware typing condition supplies constructor soundness;
inductive and environment completeness explicitly require ordinary positivity.

The separate [`UntypedSafeChecker`](../../UntypedSafeChecker) development reuses
these conversion libraries for its one-context checker.

## Assumptions and retained support

The proofs retain their normalization, injectivity, comparison, and guard
contracts. Guard implementations are passed explicitly; a concrete certified
guard is still an implementation obligation. Partial computations require the
appropriate domain proofs before they can be observed. Removing bounded
algorithms does not turn arbitrary ill-typed reduction into a terminating
procedure.

The former annotated recovery checker, bounded normalizer and positivity
workers, budget-search wrappers, and their dedicated tests are retired. Some
older filenames remain for shared typing, certificate, and metadata lemmas used
by the direct checker; they no longer provide bounded checking entry points.

## Validation

Build the library with `make safechecker` from the repository root. The project
includes the direct, staged, conversion, and positivity regression modules.
Then run `python3 tools/test-direct-environment.py` to extract the public direct
environment checker and exercise it as OCaml. Use `--switch NAME` when a different
opam switch contains the repository's Rocq compiler.

The `PCUICNativeTyping*` regression modules quote the actual native PCUIC
`typing` declaration, verify constructor-type readback in the Rocq kernel, and
build nested-positivity witnesses for every constructor. The aggregate theorem
`native_typing_all_constructors_positive` ranges over the actual quoted
constructor list, so coverage cannot silently omit an added constructor.
Container witnesses check their original uniform parameters before
instantiation and inspect every instantiated field. `anc_lambda` permits the
required syntactic abstraction underneath higher-order container parameters;
it does not introduce a positivity rule accepting arbitrary lambdas.

## Native annotation recovery

`PCUICNativeTypingAnnotationOracle.v` queries native types without refreshing
universe expressions and head-normalizes only the queried result below its
context telescope. Local definitions are expanded when closing the query and
accounted for when reopening the inferred type.

`PCUICNativeTypingAnnotation.v` produces annotations with an untrusted Ltac
traversal. It handles products, lambdas, lets, applications, global heads and
projections, recursive blocks, primitives, and cases with recovered predicate/branch
contexts. It fails on unsupported forms. Product, identity and let examples
have object-level PCUIC typing proofs. In particular, a let stores the sort of
its bound type, independently of the sort of its body-type annotation.

`PCUICNativeTypingRecoveredTypes.v` recovers all fourteen native typing
constructor types and checks their native readbacks, closedness and universes.
`PCUICNativeTypingRecoveredBlock.v` also recovers parameters, indices, constructor
fields, and arity metadata and checks their universes and constructor coverage.
`PCUICNativeTypingRecoveredBlockChecks.v` proves exact annotated constructor
and arity telescope equalities by reflected term comparison, and checks parameter
and constructor argument counts.
These are annotation-data checks, not yet a proof that the referenced global
declarations form a well-typed PCUIC environment. The earlier complete positivity
certificate remains separate; full environment certification is outside the
current practical annotation-recovery work.


## Executable nested positivity

`TemplateNestedPositivity.v` implements the container criterion on named,
checked Template types. `template_nested_positive_argument`,
`template_nested_positive_constructor`, and `template_nested_positive_block`
return partial Boolean computations. Recursive reduction, original uniform
parameter checks, constructor abstraction, fresh marker search, and nested
inspection use rocq-partial, without execution fuel. The block entry point
names raw constructor types over their mutual block before inspecting them.

The worker checks original recursive arguments before substituting actual
parameters, accepts repeated and higher-order nesting, and checks instantiated
index types and definitions after eliminating parameter lets. It rejects
contravariant fields, hidden nonuniform recursion, recursive index values,
and equality indexed over the recursive carrier. Foreign mutual containers
remain excluded; ordinary mutual recursion remains available.

`TemplateNestedPositivityTests.v` certifies finite positive and negative
executions. `tools/test-nested-positivity.py` also runs the extracted OCaml
worker after proof erasure. `TemplateNestedPositivityNativeTests.v` tests the
actual quoted PCUIC typing constructors, including their nested conversion
premises. These execution certificates show what the algorithm computes;
general soundness, completeness, and totality against the declarative judgment
remain to be proved before replacing the certified ordinary positivity path
in the public environment checker.

`TemplateNestedPositivityFresh.v` proves that every marker search terminates
and returns a name satisfying all freshness checks. Collisions extend the
module path, whose structural depth is unbounded, rather than a primitive
string identifier. Its finite syntactic bound is used only in the termination
proof, never as an execution limit.

`TemplateNestedPositivityUniform.v` proves uniform-parameter checking sound
and complete for the worker's selected head-reduction relation, and terminating
when those reductions are accessible.
`TemplateNestedPositivityUniformReflection.v` connects these executions to
PCUIC reduction on typed original parameters, proving soundness for formal
variable endpoints and completeness for declarative parameter reductions.
Instantiated-field correspondence remains required for the general checker
theorem.

`TemplateNestedPositivityAbstraction.v` proves that accepted constructor
abstractions satisfy an erasure-level structural judgment recording the
original uniform-parameter reductions and all product, lambda, and nested
inductive fields. It also proves that a distinct marker replaces every
occurrence of the original container head. Its PCUIC reflection is described
below; the certified environment checker still uses ordinary positivity.

`PCUICNestedPositivityFreshness.v` and
`TemplateNestedPositivityFreshReflection.v` connect fresh markers to a
well-formed, completely translated PCUIC prefix: neither a well-typed term
nor a declared constant body can contain the generated marker. This also
covers names hidden behind constant unfolding, without scanning all constant
bodies during marker search.

Nested inspection tries every parameter prefix from the minimum containing
recursive occurrences through the declaration's parameter count. Trying only
the minimum is incomplete when a later uniform parameter reduces away an
occurrence of an earlier one. The regression suite includes this case with
both a declarative positivity witness and executable acceptance.
`TemplateNestedPositivityProperties.v` proves that successful prefix search
selects a successful candidate, that it accepts any successful candidate when
all attempts terminate, and that a finite list of terminating attempts
terminates. Candidate enumeration is bounded by declaration metadata, not an
execution budget.

`TemplateNestedPositivityAbstractionReflection.v` reflects successful
abstraction of typed original constructor syntax to PCUIC's
`abstract_nested_constructor`, preserving the source annotations and proving
that its output erases to the computed result. Formal parameter variables,
typed uniformity reductions, nested inductive arguments, products, lambdas,
and head reductions are all covered. This proves the abstraction phase's
correspondence; the subsequent instantiated-field positivity phase and the
whole-checker completeness/totality proofs remain outstanding.

`TemplateNestedPositivityInstantiation.v` proves exact readback of the original
constructor telescope, its formal parameter variables, and substitution of
actual parameters/universes into an accepted abstraction. The executable
index-domain guard is equal to `nested_indices_nonrecursive`, including
parameter lets and local index definitions. Its combined theorem gives a
PCUIC abstraction witness whose instantiated erasure is exactly the term
passed to the field checker. Abstraction and instantiation also preserve
closedness, including cached annotations, without requiring the symbolic
marker to be declared. Positivity of those instantiated fields under
fresh marker heads is still a separate proof obligation.

`PCUICNestedPositivitySourceTyping.v` derives typing of each original container
constructor source from its checked declaration, including completion of the
arities environment and typed elimination of parameter lets.
`TemplateNestedPositivityDeclared.v` discharges the original-source premise of
abstraction/instantiation reflection from that metadata and proves instantiated
fields closed using the declaration arity and closed actual arguments.
`PCUICNestedPositivityAnnotations.v` transports nested argument, container, and
outer-constructor positivity across changes to annotation caches, provided the
new term is closed. Its nesting case checks every instantiated constructor and
preserves the universal fresh-marker obligation. These are components of the
pending general execution correspondence; the certified environment checker
still uses its established ordinary-positivity implementation.

`TemplateNestedPositivityRawSoundness.v` proves that accepted argument,
constructor, and whole-block executions yield independent structural Template
certificates. A nested certificate records the actual checked declaration,
original uniformity/abstraction derivations, fresh marker, selected admissible
prefix, and positivity of every instantiated field. The native typing regression
applies this whole-block theorem to its actual declaration. This establishes
execution soundness for the raw grammar; the interpretation of symbolic fields
into the PCUIC judgment, general completeness/totality, and replacement of the
certified environment-checker path remain to be proved.

`PCUICNestedPositivityRenaming.v` and the `MarkerContexts`, `MarkerReduction`,
`AbstractionAnnotations`, `AbstractionRenaming`, and `MarkerConditions` modules
prove that permutations of undeclared inductive names preserve syntax,
closedness, selected reductions, original constructor abstraction, and nesting
guards, modulo annotation caches where necessary. Environmental invariance
comes from checked declarations, including constant bodies and declared case
contexts; it is not an extra freshness axiom.
`PCUICNestedPositivityMarkerTransport.v` extends this to the complete argument,
container, and outer-constructor judgments, including nested universal marker
callbacks. `MarkerChoice` and `PCUICNestedPositivitySelectedMarker.v` derive the
nesting introduction rule from constructor-field certificates for just one
admissible marker. Thus the executable marker choice is sufficient for the
declarative universal condition once its instantiated fields are interpreted.
The general raw-to-PCUIC field interpretation and checker completeness/totality
remain separate obligations before replacing the certified environment path.

`PCUICNestedPositivitySaturation.v` records full application of every
computational inductive/constructor head using a signature that can contain
symbolic markers. Typing establishes this invariant; signature extensions,
substitution, universe instantiation, selected reduction, and original
constructor abstraction preserve it. The `SaturationContexts`,
`SaturationReduction`, and `SaturationAbstraction` modules derive the required
environment facts from checked declarations. `ConstructorShape` separately
preserves the canonical constructor telescope and its final head.
`TemplateNestedPositivitySaturation.v` uses these invariants for exact head
readback without assigning types to temporary markers.

`TemplateNestedPositivityReduction.v` checks full constructor applications at
the selected fixpoint, projection, and case redexes. Case reduction also checks
parameter and universe reconstruction.
The ordinary reducer relies on typed inputs for those facts; symbolic fields
need explicit checks. Regression pairs retain valid reductions and reject extra
constructor arguments and incompatible case universe instances.
`TemplateNestedPositivityCaseReadback.v` proves reconstruction and substitution
of declared case fields using computational parameter instantiation, including
parameter/field lets and branch binder names, without parameter typing premises.
General guarded-reduction reflection and whole-field interpretation remain to
be composed before certified checker integration.
