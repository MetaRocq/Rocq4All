# Safe conversion

[`PCUICSafeConversion.v`](PCUICSafeConversion.v) compares two well-typed PCUIC
terms at a common assigned type, keeping their unannotated Template translations
as the public views. Its proof-producing success/error interface follows
[MetaRocq's safe conversion checker](https://github.com/MetaRocq/metarocq/blob/c8cd46054518193103c3bb33aa6e15c7f489e72c/safechecker/theories/PCUICSafeConversion.v).

## Entry points

- `isconv_normalized` compares supplied computational normalization witnesses.
- `isconv_template` takes two Template terms with checked PCUIC annotation sources
  and a constructive normalization procedure.
- `isconv_term` translates two typed PCUIC terms and calls `isconv_template`.
- `conversion_answer` returns the boolean verdict.

Success contains `cumulSpec0 typing Σ Γ Conv t u A` evidence. Failure contains a
refutation of that conversion, both translated terms, and both comparison forms.
`isconv_term_iff` and `isconv_template_iff` prove the equivalence between acceptance
and conversion. `isconv_term_answer_independent` proves independence from the
normalization procedure and the typing certificates for the same source terms. The input typing certificates are supplied by the caller; this
module does not infer or check their types.

The normalizer must return `normalization_result`: term and type normal forms,
with a `PCUICDeepNormal.normal_derivation` certificate. This computational
inductive relation has no typing premises. The comparator retains relevance,
proposition types, eta information, and universe comparison under the environment
constraints. Comparing raw Template syntax would lose information needed by this
specification.

## Requirements and scope

The typed entry point obtains the type's sort from `annotated_typing_boundary`.
Acceptance requires `wf Σ` and `Property1 Σ`. Certified rejection also uses the
existing completeness assumptions `TypingCertificates.DeepNormalizationIn Σ`
and `Property2App Σ`.

`normalization_function` is an explicit function argument. This module introduces
no normalization axiom and does not implement that procedure. A closed executable
still needs a concrete normalizer that constructs computational derivations.

The verdict concerns the retained, checked PCUIC sources. Template currently has
syntax and translation support, with no independent declarative typing or
conversion theory. This API therefore operates on certified translations;
conversion of arbitrary unannotated Template terms, or independence from distinct
PCUIC sources with the same erasure, is not asserted.

[`PCUICSafeConversionTests.v`](PCUICSafeConversionTests.v) checks sort
normalization, acceptance and rejection through the proof-producing checker, separation of
propositional families, proof propositions and binder relevance, and failed
verdicts. [`PCUICErrors.v`](PCUICErrors.v) provides general checker error types.
