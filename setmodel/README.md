# A set model of the kernel: consistency

This subproject proves that the kernel of `pcuic/` is consistent, by
interpreting well-formed environments and typed terms in every model of an
intuitionistic set theory with universes. Its generic proofs take positivity
and guard interfaces from `recursion/theories/Specification/`. The terminal assembly selects syntactic positivity with the structural guard
and an independently proved always-reject pair.
Build it with `make setmodel` from the repository root (which builds
`safechecker` first); `make` (`make all`) builds it too. SetModel and Recursion
share a generated Rocq dependency graph, so this builds the Recursion
specifications and concrete model instances required by SetModel without
requiring unrelated Recursion tests. Source registration remains in their
separate `_RocqProject.in` manifests.

## What is proved

The generic results are in
[`ModelSemanticConsistency.v`](theories/ModelSemanticConsistency.v), using
[`ModelSemanticSound.v`](theories/ModelSemanticSound.v) and the recursion
specifications. They prove that a well-formed environment satisfying the
explicit model restrictions and semantic axiom-validity premises has:

- No closed inhabitant of `forall P : Prop, P` or `forall P : SProp, P`.
- No closed inhabitant of a declared inductive type without constructors.
- No declared constant of these impossible types.

Axiom-free corollaries discharge the axiom-validity premise. The generic
axiom interpretation supplies the proofs for the supported axiom shapes;
excluded middle and global choice require the corresponding set-theory
hypotheses. Neither choice of positivity nor choice of guard is fixed by
these results.

### Semantic contracts and final instances

| Contract | Required evidence |
|---|---|
| `PositivityModelSpecification` | PCUIC stability, a monotone lifting of induction predicates, and certified inductive interpretation laws for accepted environments under the explicit restrictions. |
| Inductive interpretation laws | Carrier sorts and universe coherence, constructor introduction/decomposition, case/projection laws, and induction using the supplied predicate lifting. |
| `GuardModelSpecification` | PCUIC guard correctness, CoFix rejection, and unique typed solutions for accepted Fix blocks over the certified interpretation. |

The public contracts do not prescribe a concrete positivity checker, direct recursive
field syntax, or a particular least-fixed-point construction. A future
nested interpretation can supply different carriers and predicate lifting;
no nested instance is implemented here.

[`ModelInterface.v`](theories/ModelInterface.v) describes the inputs to the
model theorem suite: a guard, a positivity criterion, interpretation operations,
and their correctness proofs. Its `Instantiate` functor exports the generic
consistency and empty-inductive theorems once for any certified implementation.

[`ModelInstantiation.v`](theories/ModelInstantiation.v) assembles the certified pairs,
each through one `Include Instantiate` line:

- `SyntacticStructuralModel` selects syntactic positivity and StructuralGuard.
- `SyntacticElimGuardModel` selects syntactic positivity and ElimGuard.
- `SyntacticAlwaysRejectModel` selects syntactic positivity and rejects every
  fixpoint and cofixpoint.
- `AlwaysRejectModel` also rejects every constructor. Empty inductive
  declarations remain admissible.

The same guard certificate is used while building inductive interpretations and
in the final soundness proof. During construction, the current block has only
arities. The guard can use constructor induction on earlier blocks, whose
components have elimination permissions. The completed model supplies these
same guard laws and the other semantic properties used by soundness.

Generic theorem and audit files do not import the terminal assembly.

### The side conditions

The model's explicit declaration restrictions are defined in
`recursion/theories/Specification/PositivityModelSpecification.v` as
`model_inductive_restrictions`. They cover the current supported block/sort
combinations, dependencies between recursive fields, SProp elimination, and
recursive heads using the block's abstract universe instance.
They are separate from the selected positivity criterion and its semantic
correctness proof; there is no caller-chosen `support` premise.

[`SupportedDec.v`](theories/SupportedDec.v) contains generic side-condition
checks. The old plain-constructor checks belong to the concrete positivity
implementation and are not prerequisites of the generic specification.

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
  `PCUICSyntacticPositivitySemanticsCorrect.v`): the equality `h` proves, read through `eq_elim` (the
  schema's `Eq` has `eq_shape`, `quot_eq_shaped` in `ModelSemanticAxioms.v`), makes
  `f` constant on the classes, so the union is `f a` on the class of `a`.
  The two quotient reductions hold (`cumul_quot_lift`, `cumul_quot_ind` in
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
  `ModelSemanticAxioms.v`), and an equality between two proofs of a proposition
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
  [`theories/SetTheory.v`](theories/SetTheory.v) (IZF with an ω-sequence of
  Grothendieck universes, closed under W-types), resp. `IZFU_EM` (adds
  excluded middle on membership), resp. `IZFU_AC` (`IZFU_EM` with a global
  choice operator `ZFchoice` and `ZFchoice_spec`: every inhabited set
  contains its chosen element; it holds in `V_θ` for ZFC, whose choice
  function on `V_θ \ {∅}` interprets it). These are module types, not
  global axioms; the theorems are functors over them.
- The axioms of Rocq's primitive types (`PrimInt63`, `PrimFloat`,
  `PrimString` and their specifications), which the PCUIC syntax mentions.
- The definitions used in the statements: `wf_ext`/`wf`, `typing`, the
  semantic recursion contracts and `model_inductive_restrictions`, and
  `axiom_free`/`safe_axioms` in `ModelAxiomDefinitions.v`. Concrete results
  additionally select the certified implementations in `recursion/`;
  their correctness proofs discharge the generic model contracts.

There is no `Admitted`, and no global `Axiom` or `Parameter` in this
subproject outside the module types.

### Reproducing the assumptions

[`theories/Assumptions.v`](theories/Assumptions.v), part of the build,
exposes the generic consistency theorems over `Z : IZFU`, `ZE : IZFU_EM`
and `ZA : IZFU_AC`. Positivity, the guard and their correctness contracts
remain parameters; no concrete recursion instance is selected. Compilation
does not print their assumptions.

For an interactive audit, start Rocq with the project's load paths:

```sh
cd setmodel
rocq repl $(grep -- '^-R' _RocqProject | tr '\n' ' ')
```

Then inspect the desired theorem, for example:

```coq
From MetaRocq.SetModel Require Import Assumptions.
Check @C.consistency_gen.
Print Assumptions C.consistency_gen.
Check @C.wf_env_no_forall_P_P_gen.
Print Assumptions C.wf_env_no_forall_P_P_gen.
```

The corresponding modules are `CE` over classical set theory and
`CA` with global choice. The signatures expose the recursion contracts
and the hypotheses controlling safe axioms, excluded middle and choice.
`Print Assumptions` reports foundational dependencies, including the set-theory
parameters (`Z.*`, `ZE.*`, `ZA.*`) and Rocq's primitive-type axioms; it does
not list contracts bound as theorem parameters.

To inspect the guard results in the same session:

```coq
From MetaRocq.Recursion.GuardCondition.StructuralGuard Require Import
  PCUICStructuralGuardCorrect PCUICFixShapeSkeletonCheck.
Print Assumptions structural_guard_checker_correct.
Print Assumptions fix_obligations_skeleton.
Print Assumptions fix_guard_premises.
```

These guard results depend only on primitive-type axioms.

## File map

| File | Content |
|---|---|
| `SetLogic.v`, `ZFLibrary.v`, `ZFNat.v`, `ZFAcc.v` | Vendored ZF library (see below), as functors over `IZFU` |
| `SetTheory.v` | The module types `IZFU`, `IZFU_EM`, `IZFU_AC` (review surface); the choice operator `ChoiceOp` of the model, `NoChoice`, `ChoiceOf` |
| `ModelSets.v` | Set-theoretic constructions: graphs, dependent and impredicative products, pairs, lists |
| `ModelPCUICLemmas.v` | PCUIC lemmas the model uses, without selecting a guard instance |
| `ModelInterp.v` | Interpretation of raw terms |
| `ModelQuot.v` | The arities of the values of the quotient constants (the values are `quot_val` in `ModelSound.v`) |
| `ModelTelescope.v`, `ModelCase.v` | Telescopes; the contexts of a match |
| `ModelInductive.v`, `ModelLeastFixedPoint.v`, `ModelW.v`, `ModelRel.v` | Shared inductive interpretation, least-fixed-point, W-type and function-semantics helpers |
| `ModelFix.v` | Shared semantic solution constructions for fixpoints |
| `ModelSyntax.v` | Generic typing and telescope scope lemmas |
| `ModelEnvironment.v` | Declaration interpreter parameterised by inductive operations |
| `ModelSemanticSound.v` | Environment construction and typing/conversion soundness from semantic contracts |
| `ModelSemanticAxioms.v` | Generic correctness proofs for the supported axiom shapes |
| `ModelSemanticConsistency.v` | Generic term and checker-facing consistency results |
| `ModelInterface.v` | Certified implementation interface and shared theorem exports |
| `ModelInstantiation.v` | Terminal assembly of the syntactic/structural and always-reject instances |
| `recursion/theories/GuardCondition/StructuralGuard/` | StructuralGuard interpretation and semantic correctness proof |
| `ModelAxiomDefinitions.v` | Shapes of supported axioms, without selecting positivity or guard instances |
| `SupportedDec.v` | Decision procedures for the side conditions |
| `AxiomExamples.v` | Generic examples of the supported axiom-type predicates |
| `Assumptions.v` | Instantiations for interactive assumption audits |

## Vendored ZF library

`SetLogic.v`, `ZFLibrary.v`, `ZFNat.v`, `ZFAcc.v` and the axioms restated in
`SetTheory.v` are taken from the formalisation accompanying Felicissimo, Leray,
Pujet, Tabareau, Tanter and Winterhalter, "Definitional Proof Irrelevance Made
Accessible" (LICS 2026), distributed under CC-BY-4.0. See [`NOTICE`](NOTICE)
for the source and the changes.

## Known limits

- The current syntactic instance does not cover recursive mutual blocks mixing
  propositions and types in `Type`, nested containers, positivity up to
  reduction, or large elimination of strict propositions with data fields
  determined by indices;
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
  extracted checker runs at `accept_all_guard` (no guard condition), so its
  verdicts are not covered; a corollary for the checker's runs needs a
  structural Template guard coinciding with `structural_guard_checker` and is
  a follow-up.
- `funext_type` requires the types of `f` and `g` to carry equal annotations.
- `quot_sound_type` requires the two `Quot.mk` to be the same constant at the
  same universe instance; the annotations and the type argument of `Eq` are
  not matched.

The former `Model` functor and plain-positivity backend have been removed.
Use `ModelInstantiation.SyntacticStructuralModel` for the structural model;
`AlwaysRejectModel` remains the independent rejecting instance.
