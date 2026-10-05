# Development overview

The current normalization and comparison development is described in:

- [PLAN.md](PLAN.md): proved results and foundational assumptions.
- [COMPLETENESS_PLAN.md](COMPLETENESS_PLAN.md): the completeness theorem,
  observer proof, and transport consequences.
- [SOUNDNESS_COMPLETENESS_PLAN.md](SOUNDNESS_COMPLETENESS_PLAN.md): certified
  comparison soundness, completeness, and their scope.
- [deep-normalization.md](deep-normalization.md): computational and certified
  relations, proof erasure, comparison interfaces, and renaming.

Source comments describe contracts, local proof invariants, and the reasons
for semantic constraints. The public theorem signatures specify the required
assumptions.

## Template annotation recovery

[TemplateGlobalHeadCompleteness.v](safechecker/theories/TemplateGlobalHeadCompleteness.v)
proves executable recovery completeness for saturated inductive and constructor
heads, given completeness of their argument premises. The argument walk allows
convertible reconstructions and transports dependent domains through the two
substitution prefixes, including local definitions. Argument completeness is
proved for the core syntax and can also be assembled from other proved
inference completeness results.

Bare inductive and constructor heads are complete with fuel at least two.
Their proofs use the existing annotation derivation and cover both eta
expansion and direct saturation of telescopes without assumptions. No
independent Template typing or conversion theory is introduced.

These head results are modular. The general application completeness proof
still needs to reconcile saturation with applications of eta-expanded heads
before the core fragment theorem can include global heads throughout its
recursive syntax.
