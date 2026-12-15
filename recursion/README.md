# Guard conditions and eliminators

This component defines positivity and guard conditions, generates dependent
eliminators, and proves their typing, computation, and guard acceptance.

PCUIC typing and conversion take a guard parameter. Generic specifications
and model theorems keep this parameter explicit. Concrete implementations
provide checker instances; terminal model files select the certified pairs.
This README covers the whole folder, including its implementation subfolders:

| Location | Role |
| --- | --- |
| `theories/Specification/` | Shared recursion contracts and the positivity/guard model interfaces. |
| `theories/PositivityCondition/AlwaysRejectPositivity/` | Rejecting PCUIC/Template positivity, coincidence, and an independent empty-carrier model. |
| `theories/GuardCondition/AlwaysRejectGuard/` | Rejecting guard, PCUIC correctness and semantic correctness for arbitrary inductive operations. |
| `theories/GuardCondition/ElimGuard/` | Checks the shape of generated eliminators and proves their guard acceptance and semantic correctness. |
| `theories/GuardCondition/StructuralGuard/` | Set-model interpretation of the structural guard. The checker and its correctness proofs live in SafeChecker. |
| `theories/PositivityCondition/SyntacticPositivity/Eliminators/` | Dependent eliminator generators, supporting proofs and regressions. |
| `theories/Specification/EliminatorSpecification.v` | Abstract generation, guard acceptance, typing and constructor-computation obligations. |
| `theories/PositivityCondition/SyntacticPositivity/PCUICSyntacticPositivity.v` | Current restricted inductive fragment used by the eliminator development. |

## Semantic model interfaces

The model specifications require semantic evidence rather than agreement with
a particular syntactic positivity condition. Positivity supplies carriers and
an induction-predicate lifting, together with the laws needed by typing,
constructor elimination and induction. The guard supplies unique typed
solutions for accepted recursive definitions over that interpretation.

`setmodel/` proves the generic model theorems. `ModelInterface.v` exports their
common theorem suite, and the terminal `ModelInstantiation.v` selects the
concrete pairs; generic proofs and assumption audits do not import it.
The rejecting pair validates a strict subset of the usual declaration
fragment, while the interface leaves room for future interpretations with
nested recursion. No nested implementation is included.

The `SyntacticStructuralModel` instance combines syntactic positivity with the
structural guard. Its semantic construction and correctness proofs live in
`PCUICSyntacticPositivitySemantics.v` and
`PCUICSyntacticPositivitySemanticsCorrect.v`. The proof proceeds directly from
syntactic acceptance.
Recursive fields must use the block's abstract universe instance: this is an
explicit model restriction, not an additional positivity check.

## Current development restrictions

This is work in progress. The restricted syntactic positivity condition,
absence of nested inductive recursion, parameter/index let restrictions,
no-projection and no-SProp source restrictions belong to the current
eliminator fragment. They are not proposed as necessary restrictions on all
future encodings or on the kernel's general inductive formation predicate.
Completion, record eta, target-sort validity and elimination permissions have
their own explicit premises where required by the contracts.

## Eliminator generation and guard selection

Eliminator implementations, helpers, and tests live in
`theories/PositivityCondition/SyntacticPositivity/Eliminators/`.
The PCUIC and Template implementations manipulate indices directly. The abstract
specification lives in `theories/Specification/`; the syntactic positivity
condition lives in the parent `SyntacticPositivity/` directory.

[`PCUICEliminators.v`](theories/PositivityCondition/SyntacticPositivity/Eliminators/PCUICEliminators.v) constructs eliminator types and fixpoint bodies
directly on annotated PCUIC terms. [`PCUICUniformParameters.v`](theories/PositivityCondition/SyntacticPositivity/Eliminators/PCUICUniformParameters.v) computes their
uniform parameter prefix without reduction. `PCUICSyntacticPositivity.v`
defines the local syntactic fragment and an `on_inductive` record extending
ordinary inductive well-formedness. Parameter and index let restrictions
belong to this record, not to the positivity predicate. The global typing
definition of `on_inductive` is unchanged.

`EliminatorSpecification.v` takes the type and body generators directly.
The intermediate fields state the premises of each guarantee separately.
Generation success supports index lets and applies at any universe instance
and target sort. Template agreement requires completed components and the
equation that instantiating the block's abstract universe instance gives the
supplied instance. The separate `wf_fixpoint` guarantee uses the stored parameter
count, the let restrictions, and a completed, finite block without record eta.
Body typing requires permission to eliminate each component into the target sort.

The constructor-computation rule gives weak-head reduction from an eliminator
applied through its constructor scrutinee to the corresponding method
application. `EliminatorComputation` constructs that application from the
declaration. It supplies the non-uniform parameters and the constructor
arguments with induction hypotheses interleaved at recursive arguments.
Function-valued recursive arguments produce hypotheses over their own
telescopes. Recursive calls carry the uniform parameters, motives, and methods
directly. The rule assumes typing of the initial application and excludes a
selected component in SProp.

[`PCUICEliminatorsCorrect.v`](theories/PositivityCondition/SyntacticPositivity/Eliminators/PCUICEliminatorsCorrect.v)
contains shared helpers followed by generation, fixpoint, and typing
proof modules, all without admissions:

- `Generation.eliminator_type_generation_success_with_lets` proves type-generation
  success for each valid component of a locally well-formed block, at any
  universe instance and target sort. `Generation.eliminator_body_generation_success_with_lets`
  uses this result to recover the constructor context and build the mutual
  fixpoint directly in the context of its shared arguments.
- `FixpointWellformed.gen_elim_term_wf_fixpoint` proves the separate structural
  fixpoint check. Its structural lemma only needs correct parameter counts
  and the restrictions on parameter/index lets, not positivity or typing of
  constructor branches.

The shared helpers describe telescope arities, parameter splitting, constructor
premise positions, recursive-field counts, and the shape of generated terms.
The generation proofs use only arity metadata extracted from local inductive
formation; universe-instance consistency and output-sort validity are not
required. Body typing and computation use the specification’s parameter and index restrictions.
Source-field applications retain the declared product annotations instead of
reconstructing their codomain sorts. Their arity and typing properties are proved, including lets
whose body-type annotations are convertible to sorts. The walk retains the
source product annotations throughout. Canonical telescope applications also have a proved typing lemma
using `ctx_inst`, and closing products preserves the computed sort. Parameter
splitting, saturated inductive applications under arbitrary inserted
contexts, the full motive context, and the return context now have typing
proofs. The final motive application is a typed self-instantiation of its
lifted telescope; declaration-name differences are handled without changing
the generator. The return-type and constructor-method typing lemmas are fully proved.
The method proof uses reusable context insertion, field relocation, telescope
application and uniform-parameter agreement lemmas. Recursive universe-instance
agreement follows from the underlying PCUIC positivity certificate in the
restricted `PCUICSyntacticPositivity.on_inductive` assumption, then from
consistent universe instantiation.
`TypeChecking.eliminator_type_checks` proves the specification's type-typing
property without admitted helpers or universe admissions. It retains the
restricted inductive-formation assumption and requires a consistent instance
and a valid target sort. Direct PCUIC regressions also check the empty-block
generated type at every valid target sort independently of this theorem.
`PCUICFixElimGuardEliminators.v` proves that ElimGuard accepts the generated
blocks under the source restrictions in `GuardAcceptsEliminators`.

[`PCUICGuard.v`](../pcuic/theories/PCUICGuard.v) defines the abstract
`GuardChecker`, `fix_guard`, and `cofix_guard`.
[`PCUICGuardSpecification.v`](../pcuic/theories/PCUICGuardSpecification.v)
defines the per-kind record `GuardFixCofixCorrect b P` and the combined class
`GuardCheckerCorrect`. Typed premises use the ambient guard parameter.

Fix correctness is proved separately from CoFix correctness.

## Dependencies

Arrows mean “is used by”; supporting libraries are omitted.

```mermaid
flowchart TD
  subgraph PCUIC["PCUIC: abstract"]
    guard["PCUICGuard"] --> cumul["PCUICCumulativity<br/>Spec"]
    cumul --> typing["PCUICTyping"]
    guard --> spec["PCUICGuard<br/>Specification"]
    typing --> spec
  end

  spec --> elimCorrect["PCUICFixElimGuardCorrect"]
```

[`PCUICTyping.v`](../pcuic/theories/PCUICTyping.v) precedes the
specification because some preservation laws have typed premises. Dependencies
run from SafeChecker to PCUIC, never from PCUIC to a concrete implementation.

## Where the existing checker paths use guards

There are two environment-checking paths. Both receive Template input, but
they obtain their guard decisions differently. In the diagrams below, solid arrows
show calls or supplied values; dotted arrows show interfaces or proof requirements.
Labels use short names and line breaks for readability. The bounded environment
checker is in [`TemplateIndCheck.v`](../safechecker/theories/TemplateIndCheck.v), its resources are
in `TemplateEnvCheck.v` (a historical module name), and the direct environment
checker and its certificate are in
[`TemplateDirectKernelEnvironment.v`](../safechecker/theories/TemplateDirectKernelEnvironment.v).

```mermaid
flowchart TD
  subgraph Bounded["Bounded checker"]
    quote["Quoted examples<br/>quoted_resources"]
    assumed["Acceptance axiom<br/>assumed_guarded"]
    unchecked["PCUICUncheckedGuard<br/>Always accepts"]
    resources["Checker resources<br/>res_guard"]
    bounded["Bounded environment<br/>checker"]
    assumed -->|"all blocks accepted"| unchecked
    unchecked -->|"decision"| quote
    quote -->|"supplies"| resources
    resources -->|"guard decision"| bounded
    boundedCaller["Importer / plugin<br/>Bounded mode"]
    unchecked -->|"extracted decision"| boundedCaller
    boundedCaller -->|"calls with res_guard"| bounded
  end

  pcuic["PCUICGuard<br/>Abstract predicate"]
  pcuic -.->|"asserted by axiom"| assumed
```

```mermaid
flowchart TD
  subgraph Direct["Direct Template checker"]
    interface["TemplateGuardSpecification<br/>Guard interface"]
    coincidence["TemplateGuardSpecification<br/>PCUIC correspondence"]
    backend["Extract.v<br/>Always-true guard"]
    directCaller["Importer / plugin<br/>Default mode"]
    direct["Direct environment<br/>checker"]
    certificate["Correctness<br/>certificate"]
    completeness["Completeness<br/>theorem"]
    interface -.->|"implemented by"| backend
    backend -->|"guard"| directCaller
    directCaller -->|"calls with guard"| direct
    coincidence -.->|"required by"| certificate
    certificate -.->|"justifies"| direct
    coincidence -.->|"required by"| completeness
  end

  pcuic["PCUICGuard<br/>Abstract predicate"]
  pcuic -.->|"related to Template"| coincidence
```

- [`PCUICUncheckedGuard.v`](../safechecker/theories/GuardChecker/PCUICUncheckedGuard.v) supplies a decision
  procedure that always accepts, given a proof that every block satisfies the
  selected PCUIC guard. `TemplateQuoteCheck.v` (a historical module name)
  supplies that proof through `assumed_guarded`, an axiom. The same unchecked
  procedure is selected by the extracted bounded importer and arena plugin.
  The file also defines `accept_all_guard` (the predicate `True`), which some
  tests select locally; it is not a global default.
- [`TemplateGuardSpecification.v`](../safechecker/theories/TemplateGuardSpecification.v)
  defines the typed soundness and completeness conditions in
  `TemplateGuardCorrespondence`. `TemplateGuardCoincide` implies these
  conditions for guards that agree on all annotations. The executable
  checker decides `wf_fixpoint` and `wf_cofixpoint` separately.
  The `SyntacticPositivity + ElimGuard` checker is assembled in
  [`SyntacticElimGuardSafeChecker.v`](theories/GuardCondition/ElimGuard/SyntacticElimGuardSafeChecker.v).
  After building, run `python3 tools/test-nested-positivity.py --elim-guard`
  from the repository root to exercise the extracted checker.
- The direct importer and arena plugin currently select
  [`unchecked_template_guard`](../tools/lean-arena-pipeline/extraction/Extract.v),
  a separate Template implementation returning `true`. They do not call
  `PCUICUncheckedGuard`. Proof arguments are erased in OCaml extraction;
  running this configuration does not establish the correspondence requirement.

## Use of the declared structural argument in PCUIC

The structural-argument lookup in `check_one_fix`, defined in
[`PCUICCumulativitySpec.v`](../pcuic/theories/PCUICCumulativitySpec.v),
requires `rarg` to select an assumption in the reversed, smashed telescope
returned by `decompose_prod_assum [] dtype`. It also requires that assumption's
type to be syntactically an inductive type. The following table distinguishes
uses of that information from proofs that merely preserve it.

| PCUIC proof | Use of the declared structural argument |
| --- | --- |
| `comparison_wf_fixpoint_domain` in [`PCUICNormalComparisonInduction.v`](../pcuic/theories/Conversion/PCUICNormalComparisonInduction.v) | Extracts both the successful lookup at `rarg` and the equality of the selected domain with `tInd ind u params` from `wf_fixpoint`. |
| `comparison_wf_fixpoint_argument_path` in the same file | Turns the telescope lookup into an `instantiated_telescope_argument` path through the declared type, using `comparison_smashed_telescope_inductive`. Products are instantiated with actual arguments and local definitions are unfolded. |
| `comparison_wf_fixpoint_argument_typing` in the same file | Combines that path with a typed application spine to type the actual recursive argument at the selected inductive type. It also retrieves the finite-inductive and no-eta-record checks. |
| `certified_neutral_whne_bridge` in the same file | Uses this inductive typing in the stuck-fixpoint case to preserve weak-head neutrality across a context bridge. The proof distinguishes relevant and irrelevant inductive arguments. This is a semantic use of the lookup, beyond reconstructing a typing rule. |
| `rename_check_one_fix` / `rename_wf_fixpoint` in [`PCUICRenameTyp.v`](../pcuic/theories/Typing/PCUICRenameTyp.v) | Preserve the lookup and inductive domain under renaming. |
| `inst_check_one_fix` / `inst_wf_fixpoint` in [`PCUICInstConv.v`](../pcuic/theories/Conversion/PCUICInstConv.v) | Preserve the lookup and inductive domain under substitution. |
| `subst_instance_check_one_fix` in [`PCUICUnivSubstitutionConv.v`](../pcuic/theories/Conversion/PCUICUnivSubstitutionConv.v) | Preserves the check under universe substitution. |
| `typing_fix_block` in [`PCUICNormalSound.v`](../pcuic/theories/Conversion/PCUICNormalSound.v) | Extracts the whole `wf_fixpoint` premise from typing a fixpoint; it does not independently establish the lookup from body typing. |

The current comparison proof therefore uses more than a bound on the number of
arguments: it needs a path through the declared telescope to an inductive
domain. `instantiated_telescope_argument` follows syntactic products and lets;
it has no general conversion constructor. Body typing may constrain the declared
type up to conversion, but that alone does not establish this syntactic lookup.
Replacing the check with a consequence of typing would require a corresponding
argument-recovery lemma and adaptations to these proofs; the existing uses do
not establish that the syntactic restriction is logically indispensable.

## Build

From the repository root, run `./configure.sh local` and `make -j 1 recursion`.
This component depends on SafeChecker helpers. Recursion and SetModel share a
generated dependency graph, so their specifications and model proofs can depend
on each other without a cycle between whole-component builds. With the lower
dependencies already built, `make -C recursion -j 1` builds Recursion and its
required SetModel dependencies. A specific file can be requested with
`make -C recursion theories/GuardCondition/ElimGuard/PCUICFixElimGuard.vo`.
Source registration remains in each component's `_RocqProject.in`; the shared
graph is generated by `tools/model-recursion.mk`. The shared build also generates
the standard component `_RocqProject` files so editors can discover local imports.
Imports use `MetaRocq.Recursion`; for example:

```rocq
From MetaRocq.Recursion.GuardCondition.ElimGuard
  Require Import PCUICFixElimGuard.
```

`theories/Specification/RecursionSpecification.v` contains the shared recursion
contracts and the proposed eliminator adequacy specification. Implementations
are grouped under `PositivityCondition/` and `GuardCondition/`. The syntactic condition owns its
`Eliminators/` subfolder.

The public set-model assembly exports `SyntacticStructuralModel`,
`SyntacticElimGuardModel`, `SyntacticAlwaysRejectModel` and `AlwaysRejectModel`.
The first three share the syntactic positivity proof. Each supplies a
`GuardModelSpecification` for the same inductive interpretation operations.
The proof of that contract also applies while a new inductive block is being
constructed, since constructor induction requires completed components.
The supported-model regression examples now live in
`PCUICSyntacticPositivitySupportedTests.v`.
