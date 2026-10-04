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
normalization procedure and the typing certificates for the same source terms. The input typing certificates are supplied by the caller;
this module does not infer or check their types.

The normalizer must return `normalization_result`: term and type normal forms,
with a `PCUICDeepNormal.normal_derivation` certificate. This computational
inductive relation has no typing premises. The comparator retains relevance,
proposition types, eta information, and universe comparison under the environment
constraints. Comparing raw Template syntax would lose information needed by this
specification.

## View-based comparison

[`PCUICSafeConversionView.v`](PCUICSafeConversionView.v) provides
`isconv_term_view budget normalize ht hu` and `isconv_template_view`.
`isconv_view_at` additionally accepts the known sort of the common type.

The dependent `conversion_view` selects:

1. Reflexivity of the annotated sources, before sorting or reduction.
2. Proof irrelevance when the common type is sorted at `SProp`.
3. A shallow computational step on the left or right, followed by another view.
4. Sort comparison under the universe constraints, at the canonical right type.
5. Certified deep comparison as fallback.

The implemented head steps are beta, zeta, local-definition unfolding and
transparent-constant unfolding, including steps in application heads and
projection scrutinees. They construct `normal_derivation` evidence. They do not
normalize binder bodies, arguments, domains or codomains. Cases, fixpoints,
constructor projection, structural congruence and transported sort types currently
use the deep fallback when earlier checks do not conclude.

The budget bounds shallow reduction, so this optimization needs no additional
termination assumption. Even at zero budget, reflexivity, proof irrelevance and
sort comparison can succeed directly. Exhaustion invokes deep comparison;
it does not reject. `isconv_term_view_iff` and `isconv_template_view_iff` prove
correctness, `isconv_term_view_agrees` proves agreement with the deep checker, and
`isconv_term_view_budget_independent` proves that changing the budget cannot
change the boolean verdict. Errors retain the original translated input terms.

`isconv_translated_terms_view_iff` states the translated-term specification
explicitly: checking `translate_typed ht` against `translate_typed hu` succeeds
exactly when `cumulSpec0 typing Σ Γ Conv t u A` holds. `isconv_view_at_iff`
gives the same result with a supplied type sort, and
`isconv_term_view_rejection_iff` characterizes rejection as a refutation of
`cumulSpec0`. These use `<~>` (maps in both directions), since declarative
conversion contains evidence in `Type`.

[`PCUICSafeConversionViewTests.v`](PCUICSafeConversionViewTests.v) checks fast
acceptance with an arbitrary normalization backend left unevaluated, shallow
reduction targets, preservation of binder bodies and arguments, the distinction
between `Prop` and `SProp`, and sort comparison under universe constraints.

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
normalization, acceptance and rejection through the proof-producing checker,
separation of
propositional families, proof propositions and binder relevance, and failed
verdicts. [`PCUICErrors.v`](PCUICErrors.v) provides general checker error types.


## Bidirectional annotation recovery

[`TemplateBidirectional.v`](TemplateBidirectional.v) defines inference, checking,
sort exposure and product/inductive exposure on Template terms, following the
judgment structure of
[MetaRocq's bidirectional typing](https://github.com/MetaRocq/metarocq/blob/c8cd46054518193103c3bb33aa6e15c7f489e72c/pcuic/theories/Bidirectional/BDTyping.v).
Auxiliary judgments recover contexts, argument telescopes, branches and recursive
definitions. Rules cover the constructors with active PCUIC typing rules,
including cases, projections, fixpoints and cofixpoints. Casts are checked and
removed. Bare inductive and constructor heads can be eta expanded over their
declaration telescopes; partial applications then use ordinary application
checking. Saturated heads can be recovered directly.

`annotation_recovery` proves that every successful derivation produces a typed
PCUIC term in a well-formed annotated context. The recovered term's typing is a
conclusion, not an input certificate. Relevance is checked against the recovered
sort. The checking rule takes sorting certificates for the inferred and expected
types and uses the existing safe conversion checker. Sort and head exposure use
computational reduction certificates whose typing preservation is proved under
`wf Σ` and `Property1 Σ`.

`annotation_readback` records the input changes in `template_adaptation`: erasing
the recovered term preserves the input syntax up to recursively checked cast
removal and global-head eta expansion. This relation records syntax changes; it
does not assert independent Template declarative conversion.
`recover_annotations` returns the annotated term, its typing proof and its
readback trace. `recover_for_conversion` additionally packages a
`typed_translation` for the safe conversion interface.

These are inductive elaboration judgments, not an executable function searching
for derivations. The module does not prove that independently Template-typed
terms always admit a derivation: an independent Template typing theory is not
present in this repository. It works over an already annotated global environment
and local context. Primitive values have no active PCUIC typing rules here and
are consequently outside this recovery specification. The existing normalization
and comparison dependencies remain explicit parameters.

[`TemplateBidirectionalTests.v`](TemplateBidirectionalTests.v) constructs
annotation recovery derivations for an identity, an application, checked cast
removal and unary inductive eta expansion, and verifies their PCUIC typing.
