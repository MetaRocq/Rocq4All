# Certified comparison completeness

## General theorem

[PCUICNormalComplete.v](pcuic/theories/Conversion/PCUICNormalComplete.v)
proves:

```coq
deep_normal_comparison_complete :
  wf Σ ->
  DeepNormalizationIn Σ ->
  Property1 Σ ->
  CertifiedNeutralAppComparison Σ ->
  DeepNormalComparisonComplete
```

The statement compares two certified normalizations at a common assigned
type, given declarative conversion of their source terms. Its conclusion is
`normal_form_eqb Σ n m = true`.

`comparison_complete_observe` also permits distinct convertible assigned
types. It handles structural forms directly and uses a neutral observer for
the remaining cases. The observer extends the context by a fresh function of
type `A -> Type₀`, retyped to `B -> Type₀` on the right. Its argument forms
contain the supplied normal forms. The certified application comparison
contract compares these forms, and injective renaming returns that comparison
to the original context. Observer results have a relevant sort, including
when the arguments are proofs.

## Declarative properties

[PCUICNormalInjectivity.v](pcuic/theories/Conversion/PCUICNormalInjectivity.v)
defines:

- `Property1`: constructor injectivity and no-confusion for sorted weak-head
  normal types, with declarative conversion of their components.
- `Property2App`: declarative injectivity for two ordinary neutral
  applications convertible at a universe. Its conclusions are `cumulSpec0`
  conversions of the heads and arguments.
- `CertifiedNeutralAppComparison`: equality of the certified normal forms of
  convertible neutral applications at a universe. This is the contract used
  by the general completeness theorem.

`Property2App` has no normal-form comparison premise or conclusion. It is
weaker than the certified comparison contract. In particular, it assumes both
sources are applications and supplies no no-confusion result for other
neutral heads.

## Comparison proved without the certified contract

[PCUICNormalStructuralComplete.v](pcuic/theories/Conversion/PCUICNormalStructuralComplete.v)
proves `structural_type_comparison_complete` from `wf Σ` and `Property1`.
The supported forms are sorts, products whose domain and codomain forms are
supported, and inductive types without arguments. Only the left certificate
needs this shape: the target certificate may be arbitrary. Codomains are
compared across convertible binder contexts. The accompanying
`structural_type_comparison_iff` gives equivalence with declarative conversion.

`PCUICNormalComplete.v` additionally proves:

- `deep_normal_structural_type`: recover a type certificate from a term
  certificate with a structural type form.
- `deep_normal_typed_at_sort`: recover a type certificate when the source has
  a universe typing, even if the term certificate uses a different assigned
  type.
- `deep_normal_structural_comparison`: compare such type-valued terms at
  arbitrary assigned types.
- `deep_normal_structural_proof_comparison`: compare erased proofs at distinct
  assigned types when the left proposition form is structural.

These comparison lemmas require normalization and type-constructor
injectivity, but not `CertifiedNeutralAppComparison`. The main observer proof uses them
before invoking its certified comparison contract. SafeChecker's inferred
cache comparison also selects structural comparison when either cache has a
supported form.

[PCUICNormalAppInjectivity.v](pcuic/theories/Conversion/PCUICNormalAppInjectivity.v)
proves `neutral_app_structural_comparison` using declarative `Property2App`
for applications with the same head and structural domain, codomain, and
type-valued argument forms. The annotations and target certificates may
differ. `neutral_app_comparison_from_components` describes the general
application step when completeness is available for the child certificates.

## Remaining general proof

Removing `CertifiedNeutralAppComparison` still requires comparison of
arbitrary arguments and heads, including cases, projections, and stuck
fixpoint spines. It also requires declarative no-confusion for neutral heads;
`Property2App` does not state that property. The general theorem has not yet
been proved using only normalization, `Property1`, and declarative
`Property2App`.
